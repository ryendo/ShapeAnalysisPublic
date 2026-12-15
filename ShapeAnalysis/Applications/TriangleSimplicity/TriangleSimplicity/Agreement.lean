import TriangleSimplicity.Support
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Gluing
open Collapse
variable {T : Triangle} {x y : ℝ} {P Q : ℝ → ℝ} {q : Plane}

private theorem sat_at (n : ℕ) {t : ℝ} (h : 2 < rate (n+100)*t) (ht : t < 1) :
    sat n t = t := by rw [sat,step_zero n (by linarith : t-1 ≤ 0),step,ramp_id h.le,sub_zero]

private theorem sat_far (n : ℕ) {t : ℝ} (h : 2 < rate (n+100)*(t-1)) :
    sat n t = 1 := by
  rw [sat,step,step,ramp_id (by linarith [rate_pos (n+100)] : 2 ≤ rate (n+100)*t),
    ramp_id h.le]; ring

private theorem eventually_large {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 2 < rate (n+100)*a :=
  ((tendsto_rate.comp (tendsto_add_atTop_nat 100)).atTop_mul_const ha).eventually
    (eventually_gt_atTop _)

private theorem far {x y : ℝ} (hj : Joined P Q) (q : Plane)
    (h : (1 < L x y q ∧ R x y q < 0) ∨ (1 < R x y q ∧ L x y q < 0)) :
    Stable (approx x y P Q) q (fun _ => 0) := by
  have hl := (smoothL x y).continuous.continuousAt (x := q)
  have hr := (smoothR x y).continuous.continuousAt (x := q)
  rcases h with h|h
  · filter_upwards [eventually_large (sub_pos.mpr h.1)] with n hn
    filter_upwards [hr.eventually (gt_mem_nhds h.2),
      (continuousAt_const (y := rate (n+100)) |>.mul (hl.sub continuousAt_const)).eventually
        (lt_mem_nhds hn)] with z hz hk
    simp [approx,Fibre.wave,Fibre.pack,amplitude,sat_far n hk,sat_zero n hz.le,hj.leftEnd,hj.seam]
  filter_upwards [eventually_large (sub_pos.mpr h.1)] with n hn
  filter_upwards [hl.eventually (gt_mem_nhds h.2),
    (continuousAt_const (y := rate (n+100)) |>.mul (hr.sub continuousAt_const)).eventually
      (lt_mem_nhds hn)] with z hz hk
  simp [approx,Fibre.wave,Fibre.pack,amplitude,sat_far n hk,sat_zero n hz.le,hj.rightEnd]

private theorem local_wave (p : Chart T x y) (hj : Joined P Q)
    {A : Plane → ℝ} {B : ℝ → ℝ} (hA : Continuous A)
    (ht : A q ∈ Ioo (0:ℝ) 1) (hv : Vt y q ∈ Ioo 0 (Ritz.height (width y) (A q)))
    (hs : (A = L x y ∧ B = P ∧ R x y q < 0) ∨
      (A = R x y ∧ B = Q ∧ L x y q < 0)) :
    Stable (approx x y P Q) q (fun z => Ritz.waveTrial B (width y) (A z) (Vt y z)) := by
  let H := fun z => Ritz.height (width y) (A z)
  have hH : Continuous H := by unfold H Ritz.height; fun_prop
  have hV := (smoothV y).continuous
  have he : ∀ᶠ z in 𝓝 q,
      (A = L x y ∧ B = P ∧ R x y z < 0) ∨ (A = R x y ∧ B = Q ∧ L x y z < 0) := by
    rcases hs with ⟨e,f,h⟩|⟨e,f,h⟩
    · filter_upwards [(smoothR x y).continuous.continuousAt.eventually (gt_mem_nhds h)] with z hz
      exact .inl ⟨e,f,hz⟩
    filter_upwards [(smoothL x y).continuous.continuousAt.eventually (gt_mem_nhds h)] with z hz
    exact .inr ⟨e,f,hz⟩
  filter_upwards [eventually_large ht.1,eventually_large hv.1,
    eventually_large (show 0 < H q-Vt y q from sub_pos.mpr hv.2)] with n hn hv' h'
  have c := continuousAt_const (x := q) (y := rate (n+100))
  filter_upwards [he,hA.continuousAt.eventually (gt_mem_nhds ht.2),
    (c.mul hA.continuousAt).eventually (lt_mem_nhds hn),
    (c.mul hV.continuousAt).eventually (lt_mem_nhds hv'),
    (c.mul (hH.continuousAt.sub hV.continuousAt)).eventually (lt_mem_nhds h')]
    with z hz hu h₁ h₂ h₃
  have hh : 1/8 ≤ H z := by
    unfold H Ritz.height
    change A z < 1 at hu
    nlinarith [width_pos p.height,width_bound p.height]
  have twice {w : ℝ} (h : 2 < rate (n+100)*w) : step n (2*w) = 2*w :=
    ramp_id (by linarith)
  have zero {w : ℝ} (h : w < 0) : step n (2*w) = 0 := step_zero n (by linarith)
  have er : roof x y n z = H z ∧ amplitude x y P Q n z = B (A z) := by
    unfold H Ritz.height roof amplitude
    rcases hz with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
    · rw [sat_at n h₁ hu,sat_zero n h.le,zero h,twice h₁,hj.seam]
      constructor <;> ring
    rw [sat_at n h₁ hu,sat_zero n h.le,zero h,twice h₁]
    constructor <;> ring
  have eb : bottom y n z = Vt y z := ramp_id h₂.le
  change 2 < rate (n+100)*(H z - Vt y z) at h₃
  have ew : span x y n z = H z := by
    rw [span,er.1,eb,step,ramp_id h₃.le]; ring
  change approx x y P Q n z = _
  rw [approx,er.2,eb,safe,ew,step_zero n (sub_nonpos.mpr hh),add_zero]
  rfl

def coord (x b : ℝ) (q : Plane) := (q 0-x)/b
def pt (x y b t v : ℝ) := point (x+b*t) (y*v)

theorem coord_pt (x y : ℝ) {b : ℝ} (hb : b ≠ 0) (t v : ℝ) :
    coord x b (pt x y b t v) = t := by
  simp [coord,pt,hb]

theorem v_pt (x b : ℝ) (hy : 0 < y) (t v : ℝ) : Vt y (pt x y b t v) = v := by
  simp [Vt,pt,hy.ne']

theorem left_coord (x y : ℝ) : coord x (-(width y*left x)) = L x y := by
  ext q
  rw [coord,L,div_neg_eq_neg_div,← neg_div,neg_sub]

theorem right_coord (x y : ℝ) : coord x (width y*right x) = R x y := rfl

structure Side (f : Family) (x y b : ℝ) (P : ℝ → ℝ) : Prop where
  nz : b ≠ 0
  interior (t v : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) (Ritz.height (width y) t)) :
    Stable f (pt x y b t v)
      (fun z => Ritz.waveTrial P (width y) (coord x b z) (Vt y z))
  outside (t v : ℝ) (ht : 0 < t) (hv : v ∉ Ioo (0:ℝ) (Ritz.height (width y) t)) :
    Stable f (pt x y b t v) (fun _ => 0)
  distant (t v : ℝ) (ht : 1 < t) : Stable f (pt x y b t v) (fun _ => 0)

private theorem outside_region (p : Chart T x y) {b t v : ℝ} (hb : b ≠ 0)
    (hc : coord x b = L x y ∨ coord x b = R x y)
    (h : pt x y b t v ∈ region T) : v ∈ Ioo (0:ℝ) (Ritz.height (width y) t) := by
  let r := 2*(b*t)/delta y
  have hd := delta_pos p.height
  have hw := width_pos p.height
  have he : Slices.atPoint x y r v = pt x y b t v := by
    unfold Slices.atPoint pt r
    congr 2
    field_simp
  obtain ⟨hv,hu,_⟩ := Slices.inside p (r := r) (v := v) (by rwa [he])
  have ht := coord_pt x y hb t v
  have hz : width y*(2*t) ≤ delta y * Slices.z x r := by
    unfold Slices.z Barrier.weight
    rcases hc with hc|hc
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le)
      rw [hc,L,pt,point_zero] at ht
      rw [← ht]
      unfold r left
      field_simp
      exact le_of_eq (by ring)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le)
    rw [hc,R,pt,point_zero] at ht
    rw [← ht]
    unfold r right
    field_simp
    exact le_of_eq (by ring)
  exact ⟨hv,hu.trans_le (sub_le_sub_left hz _)⟩

theorem sides (p : Chart T x y) (hj : Joined P Q) :
    Side (approx x y P Q) x y (-(width y*left x)) P ∧
    Side (approx x y P Q) x y (width y*right x) Q := by
  have hL := mul_pos (width_pos p.height) (lp p)
  have hR := mul_pos (width_pos p.height) (rp p)
  have one {b : ℝ} {B : ℝ → ℝ} (hb : b ≠ 0)
      (hc : (coord x b = L x y ∧ B = P ∧ b < 0) ∨
        (coord x b = R x y ∧ B = Q ∧ 0 < b)) :
      Side (approx x y P Q) x y b B := by
    have side (t v : ℝ) (ht : 0 < t) :
        (coord x b = L x y ∧ B = P ∧ R x y (pt x y b t v) < 0) ∨
        (coord x b = R x y ∧ B = Q ∧ L x y (pt x y b t v) < 0) := by
      rcases hc with ⟨e,f,h⟩|⟨e,f,h⟩
      · refine .inl ⟨e,f,div_neg_of_neg_of_pos ?_ hR⟩
        rw [pt,point_zero]; linarith only [mul_neg_of_neg_of_pos h ht]
      refine .inr ⟨e,f,div_neg_of_neg_of_pos ?_ hL⟩
      rw [pt,point_zero]; linarith only [mul_pos h ht]
    refine ⟨hb,?_,?_,?_⟩
    · intro t v ht hv
      apply local_wave p hj (by unfold coord; fun_prop) _ _ (side t v ht.1)
      · rwa [coord_pt _ _ hb]
      rwa [coord_pt _ _ hb,v_pt _ _ p.height]
    · intro t v _ hv
      have he : coord x b = L x y ∨ coord x b = R x y := hc.imp And.left And.left
      have hn := mt (outside_region p hb he) hv
      refine Eventually.of_forall fun n => ?_
      exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (supported p hj n h))
    intro t v ht
    apply far hj
    have he := coord_pt x y hb t v
    rcases side t v (zero_lt_one.trans ht) with ⟨e,_,h⟩|⟨e,_,h⟩
    · rw [e] at he; exact .inl ⟨he.symm ▸ ht,h⟩
    rw [e] at he; exact .inr ⟨he.symm ▸ ht,h⟩
  exact ⟨one (neg_ne_zero.mpr hL.ne') (.inl ⟨left_coord x y,rfl,neg_lt_zero.mpr hL⟩),
    one hR.ne' (.inr ⟨right_coord x y,rfl,hR⟩)⟩

end TriangleSimplicity.Gluing
