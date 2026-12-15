import TriangleSimplicity.Count
import TriangleSimplicity.Certificates

/-! Only strict separation is needed on each retained cell. The candidate
decimal eigenvalue fields play no role in the corner comparisons. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle
namespace TriangleSimplicity.Prune
open Grid

abbrev Check := ℕ → ℕ → ℕ → ℕ → Prop

def Strict (a b i j : ℕ) : Prop :=
  ∃ L R : Triangle, AtApex L (coord i) (coord i * coord a) ∧
    AtApex R (coord j) (coord j * coord b) ∧ eigenvalue L 2 < eigenvalue R 3

def Series (f : Check) (a b : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0,_,_ => True
  | n+1,i,w => (skip a b i (right w) = false → f a b i (right w)) ∧
               Series f a b n (right w) (w / radix)

def Batch (f : Check) : Prop :=
  ∀ r ∈ rows.filter Doublet.retained, Series f r.lo r.hi r.count r.first r.code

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

private theorem cell {T : Triangle} {x s : ℝ} (p : Chart T x (x*s))
    {a b i w : ℕ} (ha : 0 < a) (hi : 0 < i)
    (hs : coord a ≤ s) (ht : s ≤ coord b) (hx : coord i ≤ x)
    (hz : x ≤ coord (right w)) (hr : right w ≤ D)
    (H : skip a b i (right w) = false → Strict a b i (right w)) :
    SimpleSecond T := by
  have hp := coord_pos hi
  have hp' := hp.trans_le hx
  have ht' := coord_pos ha
  have ht'' := ht'.trans_le hs
  have hD : coord D = 1 := by norm_num [coord,D]
  have hj := (coord_le hr).trans hD.le
  cases e : skip a b i (right w) with
  | true => exact skip_sound p hx hz hs ht e
  | false =>
    obtain ⟨L,R,hl,hr,hg⟩ := H e
    apply (simple_iff_upper_gap T).mpr
    exact lt_of_le_of_lt (antitone (nested hl p.toAtApex hp hx (hz.trans hj) ht' hs) 2)
      (lt_of_lt_of_le hg (antitone (nested p.toAtApex hr hp' hz hj ht'' ht) 3))

private theorem row {T : Triangle} {x s : ℝ} (p : Chart T x (x*s))
    (hd : x^2 + (x*s)^2 ≤ 1) {a b : ℕ} (ha : 0 < a)
    (hs : coord a ≤ s) (ht : s ≤ coord b)
    {n i w : ℕ} (hi : 0 < i) (hx : coord i ≤ x)
    (chk : across a n i w = true) (H : Series Strict a b n i w) :
    x ≤ coord i ∨ SimpleSecond T := by
  induction n generalizing i w with
  | zero =>
    simp only [across, Bool.and_eq_true, decide_eq_true_eq] at chk
    exact .inl (final_edge chk.2 hs hd)
  | succ n ih =>
    simp only [across, Bool.and_eq_true, decide_eq_true_eq] at chk
    rw [Series] at H
    obtain ⟨⟨⟨hu,hv⟩,_⟩,hc⟩ := chk
    rcases le_or_gt x (coord (right w)) with hl|hl
    · exact .inr (cell p ha hi hs ht hx hl hv H.1)
    · exact .inr ((ih (hi.trans hu) hl.le hc H.2).resolve_left hl.not_ge)

private theorem row_gap {T : Triangle} {x s : ℝ} (p : Chart T x (x*s))
    (hd : x^2 + (x*s)^2 ≤ 1) (hx : 1/2 ≤ x) (hy : 0.0262 < x*s)
    {r : Row} (hs : coord r.lo ≤ s) (ht : s ≤ coord r.hi) (chk : valid r = true)
    (H : Series Strict r.lo r.hi r.count r.first r.code) :
    SimpleSecond T := by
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
    rw [Series] at H
    obtain ⟨⟨⟨hu,hv⟩,_⟩,Hc⟩ := hc
    rcases le_or_gt x (coord (right r.code)) with h|h
    · exact cell p ha hi hs ht he h hv H.1
    exact (row p hd ha hs ht (hi.trans hu) h.le Hc H.2).resolve_left h.not_ge

theorem covered {T : Triangle} {x s : ℝ} (p : Chart T x (x*s))
    (hd : x^2 + (x*s)^2 ≤ 1) (hx : 1/2 ≤ x) (hy : 0.0262 < x*s)
    (hmax : s < 1.73198) {L : List Row} {i : ℕ} (hs : coord i ≤ s)
    (chk : sweep i L = true) (H : ∀ r ∈ L, coord r.lo ≤ s → Series Strict r.lo r.hi r.count r.first r.code) :
    SimpleSecond T := by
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


theorem middle (H : Batch Strict) {T : Triangle} {x y : ℝ} (p : Chart T x y)
    (hy : 0.0262 < y) (hs : y/x < 1.478) : SimpleSecond T := by
  have hx : 0 < x := by linarith [p.half]
  have e : x * (y/x) = y := mul_div_cancel₀ _ hx.ne'
  have h : coord start ≤ y/x := by
    rw [show coord start = 0.0262 by norm_num [coord,start,D], le_div_iff₀ hx]
    linarith [p.lt_one]
  refine covered (by rw [e]; exact p) (by rw [e]; exact p.disk) p.half (by rwa [e])
    (by linarith) h checked ?_
  intro r hr hr'
  refine H r (List.mem_filter.mpr ⟨hr,decide_eq_true ?_⟩)
  have he := hr'.trans_lt hs
  rw [coord,div_lt_iff₀ (by norm_num [D])] at he
  have hc : 10000*(r.lo:ℝ) < 14780*D := by linarith
  exact_mod_cast hc

theorem main (H : Batch Strict) : MainStatement := by
  intro T h
  obtain ⟨U,x,y,p,transport⟩ := normalize_apex T h
  apply (simple_iff T).mpr
  apply transport
  apply (simple_iff U).mp
  rcases le_or_gt y 0.0262 with ht|ht
  · exact simple_thin p ht
  rcases le_or_gt 1.478 (y/x) with hs|hs
  · exact Equi.simple_near p hs
  exact middle H p ht hs

/-- A certificate may choose its own thresholds, independently for each cell. -/
def Mesh (a b i j : ℕ) : Prop :=
  ∃ (L R : Triangle) (u l : ℝ), AtApex L (coord i) (coord i * coord a) ∧
    AtApex R (coord j) (coord j * coord b) ∧
    Nonempty (Certificates.Upper L u) ∧ Nonempty (Certificates.Lower R l) ∧ u < l

theorem main_of_meshes (H : Batch Mesh) : MainStatement := by
  apply main
  intro r hr
  suffices ∀ n i w, Series Mesh r.lo r.hi n i w → Series Strict r.lo r.hi n i w from
    this _ _ _ (H r hr)
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro i w h
    rw [Series] at h ⊢
    refine ⟨fun e => ?_,ih _ _ h.2⟩
    obtain ⟨L,R,u,l,hl,hr,⟨a⟩,⟨b⟩,he⟩ := h.1 e
    exact ⟨L,R,hl,hr,lt_of_le_of_lt a.sound (he.trans_le b.sound)⟩

end TriangleSimplicity.Prune
