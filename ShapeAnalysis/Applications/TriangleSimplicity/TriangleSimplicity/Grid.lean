import TriangleSimplicity.Cells
import TriangleSimplicity.Data

/-! Coverage of the continuous middle region. The endpoint inequalities
are deliberately separate from every arithmetic and coverage check. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle SpectralGeometry
namespace TriangleSimplicity.Grid

def coord (n : ℕ) : ℝ := n / (D:ℝ)
def bound (n : ℕ) : ℝ := n / (E:ℝ)

theorem coord_le {i j : ℕ} (h : i ≤ j) : coord i ≤ coord j := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem coord_pos {i : ℕ} (h : 0 < i) : 0 < coord i := by
  unfold coord D; positivity

def Endpoints (a b x w : ℕ) : Prop :=
  (∀ T : Triangle, AtApex T (coord x) (coord x * coord a) →
    eigenvalue T 2 ≤ bound (upper w)) ∧
  (∀ T : Triangle, AtApex T (coord (right w)) (coord (right w) * coord b) →
    bound (lower w) ≤ eigenvalue T 3)

def RowBounds (a b : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | n+1, x, w => Endpoints a b x w ∧ RowBounds a b n (right w) (w / radix)

def MiddleInputs : Prop :=
  ∀ r ∈ rows, RowBounds r.lo r.hi r.count r.first r.code

private theorem final_edge {a j : ℕ} {x s : ℝ}
    (h : D^4 ≤ j*j*(D*D+a*a)) (hs : coord a ≤ s)
    (hd : x^2 + (x*s)^2 ≤ 1) : x ≤ coord j := by
  have he : (1:ℝ) ≤ (coord j)^2 * (1 + (coord a)^2) := by
    have h' : (D:ℝ)^4 ≤ (j:ℝ)*j*((D:ℝ)*D+(a:ℝ)*a) := by exact_mod_cast h
    have hD : 0 < (D:ℝ) := by norm_num [D]
    unfold coord
    field_simp
    linarith
  have hc : 0 ≤ coord a := by unfold coord; positivity
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (pow_le_pow_left₀ hc hs 2) 1) (sq_nonneg _))
  have hx : x^2 ≤ (coord j)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+s^2 by positivity)
    linarith only [hd,he']
  exact le_of_sq_le_sq hx (by unfold coord; positivity)

private theorem cell {T : Triangle} {x s : ℝ} (p : AtApex T x (x*s))
    {a b i w : ℕ} (ha : 0 < a) (hi : 0 < i)
    (hs : coord a ≤ s) (ht : s ≤ coord b) (hx : coord i ≤ x)
    (hz : x ≤ coord (right w)) (hr : right w ≤ D)
    (hg : upper w + 740 ≤ lower w) (H : Endpoints a b i w) :
    eigenvalue T 2 + 0.000740 ≤ eigenvalue T 3 := by
  have hp := coord_pos hi
  have hp' := hp.trans_le hx
  have ht' := coord_pos ha
  have ht'' := ht'.trans_le hs
  have hD : coord D = 1 := by norm_num [coord,D]
  have hj := (coord_le hr).trans hD.le
  have h₁ := triangle_apex (coord i) _ (mul_pos hp ht')
  have h₂ := triangle_apex (coord (right w)) _ (mul_pos (hp'.trans_le hz) (ht''.trans_le ht))
  have hu := (antitone (nested h₁ p hp hx (hz.trans hj) ht' hs) 2).trans (H.1 _ h₁)
  have hl := (H.2 _ h₂).trans (antitone (nested p h₂ hp' hz hj ht'' ht) 3)
  have H' : (upper w : ℝ) + 740 ≤ (lower w : ℝ) := by exact_mod_cast hg
  unfold bound E at hu hl
  linarith

private theorem row {T : Triangle} {x s : ℝ} (p : AtApex T x (x*s))
    (hd : x^2 + (x*s)^2 ≤ 1) {a b : ℕ} (ha : 0 < a)
    (hs : coord a ≤ s) (ht : s ≤ coord b)
    {n i w : ℕ} (hi : 0 < i) (hx : coord i ≤ x)
    (chk : across a n i w = true) (H : RowBounds a b n i w) :
    x ≤ coord i ∨ eigenvalue T 2 + 0.000740 ≤ eigenvalue T 3 := by
  induction n generalizing i w with
  | zero =>
    simp only [across, Bool.and_eq_true, decide_eq_true_eq] at chk
    exact .inl (final_edge chk.2 hs hd)
  | succ n ih =>
    simp only [across, Bool.and_eq_true, decide_eq_true_eq] at chk
    rw [RowBounds] at H
    obtain ⟨⟨⟨hu,hv⟩,hg⟩,hc⟩ := chk
    rcases le_or_gt x (coord (right w)) with hl|hl
    · exact .inr (cell p ha hi hs ht hx hl hv hg H.1)
    · exact .inr ((ih (hi.trans hu) hl.le hc H.2).resolve_left hl.not_ge)

private theorem row_gap {T : Triangle} {x s : ℝ} (p : AtApex T x (x*s))
    (hd : x^2 + (x*s)^2 ≤ 1) (hx : 1/2 ≤ x) (hy : 0.0262 < x*s)
    {r : Row} (hs : coord r.lo ≤ s) (ht : s ≤ coord r.hi) (chk : valid r = true)
    (H : RowBounds r.lo r.hi r.count r.first r.code) :
    eigenvalue T 2 + 0.000740 ≤ eigenvalue T 3 := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at chk
  obtain ⟨⟨⟨⟨⟨ha,_⟩,hi⟩,hl⟩,hnz⟩,hc⟩ := chk
  have he : coord r.first ≤ x := by
    rcases hl with h|h
    · have h' : 2*(r.first:ℝ) ≤ (D:ℝ) := by exact_mod_cast h
      refine le_trans ?_ hx
      rw [coord,div_le_div_iff₀ (by norm_num [D]) (by norm_num)]
      linarith
    · have h' : 10000*(r.first:ℝ)*r.hi ≤ 262*(D:ℝ)*D := by exact_mod_cast h
      have H' : coord r.first * coord r.hi ≤ 0.0262 := by
        have hD : 0 < (D:ℝ) := by norm_num [D]
        unfold coord
        field_simp
        linarith
      have hn := (mul_le_mul_of_nonneg_left ht (coord_pos hi).le).trans H'
      exact (le_of_mul_le_mul_right (hn.trans hy.le) ((coord_pos ha).trans_le hs))
  cases n : r.count with
  | zero => omega
  | succ n' =>
    rw [n] at hc H
    simp only [across,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [RowBounds] at H
    obtain ⟨⟨⟨hu,hv⟩,hg⟩,Hc⟩ := hc
    rcases le_or_gt x (coord (right r.code)) with h|h
    · exact cell p ha hi hs ht he h hv hg H.1
    exact (row p hd ha hs ht (hi.trans hu) h.le Hc H.2).resolve_left h.not_ge

theorem covered {T : Triangle} {x s : ℝ} (p : AtApex T x (x*s))
    (hd : x^2 + (x*s)^2 ≤ 1) (hx : 1/2 ≤ x) (hy : 0.0262 < x*s)
    (hmax : s < 1.73198) {L : List Row} {i : ℕ} (hs : coord i ≤ s)
    (chk : sweep i L = true) (H : ∀ r ∈ L, coord r.lo ≤ s → RowBounds r.lo r.hi r.count r.first r.code) :
    eigenvalue T 2 + 0.000740 ≤ eigenvalue T 3 := by
  induction L generalizing i with
  | nil =>
    simp only [sweep,decide_eq_true_eq] at chk
    have h' : 173198*(D:ℝ) ≤ 100000*(i:ℝ) := by exact_mod_cast chk
    have h'' : 1.73198 ≤ coord i := by
      rw [coord,le_div_iff₀ (by norm_num [D])]; linarith
    exact (hmax.not_ge (h''.trans hs)).elim
  | cons r L ih =>
    simp only [sweep,Bool.and_eq_true,decide_eq_true_eq] at chk
    rcases le_total s (coord r.hi) with h|h
    · exact row_gap p hd hx hy ((coord_le chk.1.1).trans hs) h chk.1.2 (H r (by simp) ((coord_le chk.1.1).trans hs))
    · exact ih h chk.2 fun u hu => H u (List.mem_cons_of_mem _ hu)

theorem middle (H : MiddleInputs) {T : Triangle} {x y : ℝ} (p : Chart T x y)
    (hy : 0.0262 < y) (hs : y/x < 1.73198) :
    eigenvalue T 2 + 0.000740 ≤ eigenvalue T 3 := by
  have hx : 0 < x := by linarith [p.half]
  have e : x * (y/x) = y := mul_div_cancel₀ _ hx.ne'
  have h : coord start ≤ y/x := by
    rw [show coord start = 0.0262 by norm_num [coord,start,D], le_div_iff₀ hx]
    linarith [p.lt_one]
  exact covered (by rw [e]; exact p.toAtApex) (by rw [e]; exact p.disk)
    p.half (by rwa [e]) hs h checked (fun r hr _ => H r hr)

end TriangleSimplicity.Grid
