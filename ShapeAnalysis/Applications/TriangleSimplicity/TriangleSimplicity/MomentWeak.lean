import TriangleSimplicity.MomentTail
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

def dir (e : Plane) : State →L[ℝ] H :=
  ((InnerProductSpace.toDual ℝ Plane e).compLpL 2 Ω.measure).comp (gradZero Ω)
def e0 := axis 0
def e1 := (1/2:ℝ) • axis 0 + h • axis 1
def du := px - (2*h)⁻¹ • py
def dv := h⁻¹ • py

theorem coord (e : Plane) :
    u e = du e ∧ v e = dv e := by
  simp only [u,v,du,dv,sub_apply,smul_apply,
    smul_eq_mul,div_eq_inv_mul]
  exact ⟨rfl,rfl⟩

theorem mon_deriv (i j : ℕ) (p e : Plane) :
    fderiv ℝ (pow2 i j) p e = (i:ℝ)*pow2 (i-1) j p * du e +
      (j:ℝ)*pow2 i (j-1) p * dv e := by
  have eu : u = du := funext fun x => (coord x).1
  have ev : v = dv := funext fun x => (coord x).2
  have h := ((du.hasFDerivAt (x := p)).pow i).mul ((dv.hasFDerivAt (x := p)).pow j)
  simp only [pow2,eu,ev]
  have ee : pow2 i j = (fun x => du x ^ i) * fun x => dv x ^ j := by
    funext x; simp [pow2,eu,ev]
  rw [ee,h.fderiv]
  simp [smul_eq_mul]; ring

theorem dir_ae (e : Plane) (f : State) :
    ⇑(dir e f) =ᵐ[Ω.measure] fun p => inner ℝ (gradZero Ω f p) e := by
  refine ((InnerProductSpace.toDual ℝ Plane e).coeFn_compLpL (gradZero Ω f)).trans ?_
  filter_upwards with p
  simp [InnerProductSpace.toDual_apply_apply,real_inner_comm]

open SpecGeo.Pullback in
theorem by_parts (e : Plane) (i j : ℕ) {q : H}
    (hq : ⇑q =ᵐ[Ω.measure] fun p => fderiv ℝ (pow2 i j) p e) (f : State) :
    inner ℝ (dir e f) (m i j) = -inner ℝ (valueZero Ω f) q := by
  refine (SpecGeo.Pullback.dense Ω).induction_on
    (p := fun f => inner ℝ (dir e f) (m i j) = -inner ℝ (valueZero Ω f) q) f
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro φ
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((ibp_plane (Ω := Ω) e (smooth i j) φ.contDiff φ.hasCompactSupport
    φ.tsupport_subset).trans ?_)
  · apply integral_congr_ae
    filter_upwards [dir_ae e (trialMap Ω φ),gradTest_ae Ω φ e,value i j] with p hd hg hm
    rw [Real.inner_apply,hd,hm,mul_comm]
    exact congrArg (pow2 i j p * ·) hg
  congr 1
  apply integral_congr_ae
  filter_upwards [valTest_ae Ω φ,hq] with p hv h
  rw [Real.inner_apply,h,mul_comm (valueZero Ω (trialMap Ω φ) p)]
  exact congrArg (fderiv ℝ (pow2 i j) p e * ·) hv.symm

theorem weak_x (f : State) (i j : ℕ) :
    inner ℝ (dir e0 f) (m i j) = -inner ℝ (valueZero Ω f) (dx i j) := by
  apply by_parts
  unfold dx
  filter_upwards [value (i-1) j,Lp.coeFn_smul (i:ℝ) (m (i-1) j)] with p hm h
  rw [h,Pi.smul_apply,hm,mon_deriv]
  simp [du,dv,e0,axis,px,py]

theorem weak_y (f : State) (i j : ℕ) :
    inner ℝ (dir e1 f) (m i j) = -inner ℝ (valueZero Ω f) (dy i j) := by
  apply by_parts
  unfold dy
  filter_upwards [value i (j-1),Lp.coeFn_smul (j:ℝ) (m i (j-1))] with p hm h
  rw [h,Pi.smul_apply,hm,mon_deriv]
  have hp := hpos
  have hu : du e1 = 0 := by
    simp [du,e1,axis,px,py]; field_simp; ring
  have hv : dv e1 = 1 := by simp [dv,e1,axis,py,hpos.ne']
  simp [hu,hv]

theorem grad (f : State) : Grad (valueZero Ω f) (dir e0 f) (dir e1 f) :=
  weak (weak_x f) (weak_y f)

end TriangleSimplicity.Moments
