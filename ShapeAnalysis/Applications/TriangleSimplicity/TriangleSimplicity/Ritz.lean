import TriangleSimplicity.RitzData
import TriangleSimplicity.Spectrum

/-! Exact semidefinite certificates for two trial directions at once. -/
noncomputable section
namespace TriangleSimplicity.Ritz

def form (M : Sym) (u v : ℝ) := (M.a:ℝ)*u^2 + 2*M.b*u*v + M.c*v^2

theorem positive {M : Sym} (h : psd M = true) (u v : ℝ) : 0 ≤ form M u v := by
  simp only [psd, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha : 0 ≤ (M.a:ℝ) := by exact_mod_cast h.1.1
  have hc : 0 ≤ (M.c:ℝ) := by exact_mod_cast h.1.2
  have hd : (M.b:ℝ)*M.b ≤ (M.a:ℝ)*M.c := by exact_mod_cast h.2
  unfold form
  rcases ha.eq_or_lt with e|e
  · have hz : (M.b:ℝ) = 0 := by rw [← e] at hd; nlinarith
    rw [← e,hz]; simp; positivity
  apply nonneg_of_mul_nonneg_right _ e
  linarith only [sq_nonneg (M.a*u + M.b*v),mul_le_mul_of_nonneg_right hd (sq_nonneg v)]

theorem combine (m n : ℤ) (p q : Sym) (u v : ℝ) :
    form (mix m n p q) u v = (m:ℝ)*form p u v + n*form q u v := by
  simp [form,mix]; ring

def atPoint (f : Cubic) (t u v : ℝ) :=
  form f.a u v + t * form f.b u v + t^2 * form f.c u v + t^3 * form f.d u v

theorem bernstein (f : Cubic) (a b : ℤ) (t u v : ℝ) :
    3*((b:ℝ)-a)^3 * atPoint f t u v =
    ((b:ℝ)-t)^3 * form (polar f a a a) u v +
    3*((b:ℝ)-t)^2*(t-a) * form (polar f a a b) u v +
    3*((b:ℝ)-t)*(t-a)^2 * form (polar f a b b) u v +
    (t-a)^3 * form (polar f b b b) u v := by
  simp only [atPoint,polar,combine]
  push_cast
  ring

theorem positive_on {p : Patch} (h : valid p = true)
    {t : ℝ} (hl : (p.lo:ℝ) ≤ t) (hu : t ≤ p.hi) (u v : ℝ) :
    0 ≤ atPoint (pencil p) t u v := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_,hab⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩ := h
  have hpos : 0 < (p.hi:ℝ) - p.lo := sub_pos.mpr (by exact_mod_cast hab)
  apply nonneg_of_mul_nonneg_right _ (show 0 < 3*((p.hi:ℝ)-p.lo)^3 by positivity)
  rw [bernstein]
  have a := sub_nonneg.mpr hl
  have b := sub_nonneg.mpr hu
  have := positive h₀ u v
  have := positive h₁ u v
  have := positive h₂ u v
  have := positive h₃ u v
  positivity

private theorem find_piece {ps : List Patch} {a : ℤ} (hc : cover a ps = true)
    {t : ℝ} (ha : (a:ℝ) ≤ t) (ht : t < 64) :
    ∃ p ∈ ps, valid p = true ∧ (p.lo:ℝ) ≤ t ∧ t ≤ p.hi := by
  induction ps generalizing a with
  | nil =>
    simp [cover] at hc
    subst a; norm_num at ha; linarith
  | cons p ps ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_total t (p.hi:ℝ) with h|h
    · exact ⟨p,List.mem_cons_self,hc.1.2,by rwa [hc.1.1],h⟩
    obtain ⟨r,hr,hr'⟩ := ih hc.2 h
    exact ⟨r,List.mem_cons_of_mem _ hr,hr'⟩

def excess (p : Pair) (l u v : ℝ) :=
  form (gram stiffness p) u v / l - l * form (gram slack p) u v

theorem identity (p : Patch) {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) (u v : ℝ) :
    atPoint (pencil p) (64*s) u v =
      -64^3*(1+s)*(1-s)*(excess p.left (1+s) u v + excess p.right (1-s) u v) := by
  simp only [atPoint,pencil,combine,excess]
  push_cast
  have hh : 0 < 1-s := by linarith
  field_simp
  ring

/-- All real shape parameters, including the symmetric case. The right
endpoint 1 is excluded by the geometric chart. -/
theorem verified {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) :
    ∃ p ∈ pieces, (p.lo:ℝ) ≤ 64*s ∧ 64*s ≤ p.hi ∧
      ∀ u v, excess p.left (1+s) u v + excess p.right (1-s) u v ≤ 0 := by
  obtain ⟨p,hp,h,a,b⟩ := find_piece checked (t := 64*s) (by simp; linarith) (by linarith)
  refine ⟨p,hp,a,b,fun u v => ?_⟩
  have H := positive_on h a b u v
  rw [identity p hs ht] at H
  have hp' : 0 < 64^3*(1+s)*(1-s) := by have := sub_pos.mpr ht; positivity
  apply nonpos_of_mul_nonpos_right _ hp'
  linarith only [H]

end TriangleSimplicity.Ritz
