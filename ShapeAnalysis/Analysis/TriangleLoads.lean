import ShapeAnalysis.Analysis.SmoothPoisson
import ShapeAnalysis.Applications.ReferenceTriangle.SineTotal

/-! Smooth potentials on the reference triangle and their constant-coefficient loads. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference
open Sine

/-- A potential from the principal ideal of the positive first mode. -/
def Core (f : Plane → ℝ) := ∃ q : Plane → ℝ, ContDiff ℝ ∞ q ∧ f = p * q

variable {f g : Plane → ℝ}

theorem Core.smooth (hf : Core f) : ContDiff ℝ ∞ f := by
  obtain ⟨q,hq,rfl⟩ := hf
  exact mode.smooth.mul hq

theorem Core.walls (hf : Core f) : Walls f := by
  obtain ⟨q,_,rfl⟩ := hf
  refine ⟨?_,?_,?_⟩
  · intro z
    simp [p,s,t,side]
  · intro z
    simp [p,s,t,side]
  · intro z
    have he : u (point (1-z) z) = v (point (1-z) z) := by
      simp [u,v,t,k,side]
      ring
    simp [ground_factor,he]

theorem Core.add (hf : Core f) (hg : Core g) : Core (f+g) := by
  obtain ⟨q,hq,rfl⟩ := hf
  obtain ⟨r,hr,rfl⟩ := hg
  exact ⟨q+r,hq.add hr,(mul_add _ _ _).symm⟩

theorem Core.smul (hf : Core f) (a : ℝ) : Core (a • f) := by
  obtain ⟨q,hq,rfl⟩ := hf
  refine ⟨a • q,contDiff_const.smul hq,?_⟩
  ext x
  simp [mul_left_comm]

/-- The matrix of the principal part is [[t+u,v],[v,t-u]]. -/
structure Form where
  t : ℝ
  u : ℝ
  v : ℝ

namespace Form
def identity : Form := ⟨1,0,0⟩

variable (A : Form)

def apply (f : Plane → ℝ) (x : Plane) :=
  -(A.t * lap f x + A.u * (dd 0 (dd 0 f) x - dd 1 (dd 1 f) x) +
    A.v * (2 * dd 0 (dd 1 f) x))

@[simp] theorem identity_apply (f : Plane → ℝ) (x : Plane) : identity.apply f x = -lap f x := by
  simp [apply,identity]

theorem continuous (hf : Core f) : Continuous (A.apply f) := by
  have h (i j) := (smooth_dd (smooth_dd hf.smooth j) i).continuous
  have h' := lap_cont hf.smooth
  unfold apply
  fun_prop

theorem add (hf : Core f) (hg : Core g) (x) :
    A.apply (f+g) x = A.apply f x + A.apply g x := by
  simp only [apply,lap,dd_add hf.smooth hg.smooth,
    dd_add (smooth_dd hf.smooth _) (smooth_dd hg.smooth _),Pi.add_apply]
  ring

theorem smul (hf : Core f) (a : ℝ) (x) : A.apply (a • f) x = a * A.apply f x := by
  simp only [apply,lap,dd_smul hf.smooth,dd_smul (smooth_dd hf.smooth _),Pi.smul_apply,smul_eq_mul]
  ring

def loads (Ω : EuclideanDomain 2) (e : Plane → Plane) : Submodule ℝ (EuclideanL2 Ω) where
  carrier := {g | ∃ f, Core f ∧ ⇑g =ᵐ[Ω.measure] A.apply f ∘ e}
  zero_mem' := by
    have hp : Core p := ⟨1,contDiff_const,(mul_one _).symm⟩
    refine ⟨(0:ℝ) • p,hp.smul _,(Lp.coeFn_zero ℝ 2 Ω.measure).trans ?_⟩
    exact Filter.Eventually.of_forall fun x => by simp only [Function.comp_apply,A.smul hp,zero_mul]; rfl
  add_mem' := by
    rintro a b ⟨f,hf,ha⟩ ⟨g,hg,hb⟩
    refine ⟨f+g,hf.add hg,(Lp.coeFn_add a b).trans ?_⟩
    filter_upwards [ha,hb] with x hx hy
    rw [Pi.add_apply,hx,hy,Function.comp_apply,Function.comp_apply,Function.comp_apply,A.add hf hg]
  smul_mem' := by
    rintro a b ⟨f,hf,hb⟩
    refine ⟨a • f,hf.smul a,(Lp.coeFn_smul a b).trans ?_⟩
    filter_upwards [hb] with x hx
    rw [Pi.smul_apply,hx,smul_eq_mul,Function.comp_apply,Function.comp_apply,A.smul hf]

private theorem frequency_mem (m n : ℕ) :
    frequency m n • vec m n ∈ identity.loads domain id := by
  have hf : Core (pair m n) := pair_factor m n
  obtain ⟨q,hq,h⟩ := pair_factor m n
  obtain ⟨w,hw,hg⟩ := mode.toBubble.realization hq
  change ⇑(valueZero domain w) =ᵐ[domain.measure] p * q at hw
  change ⇑(gradZero domain w) =ᵐ[domain.measure] fun x =>
    (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (p*q) x) at hg
  rw [← h] at hw hg
  have he : w = state m n := SpecGeo.Pullback.value_injective _
    (Lp.ext (hw.trans (value_ae m n).symm))
  subst w
  obtain ⟨g,hg'⟩ := continuous_load domain (lap_cont hf.smooth).neg
  have he : g = frequency m n • vec m n := by
    rw [← sub_eq_zero]
    apply valTest_total domain
    intro φ
    rw [inner_sub_left,real_inner_smul_left,sub_eq_zero]
    let v := SpecGeo.Pullback.trialMap domain φ
    change inner ℝ g (valueZero domain v) = _
    rw [← smooth_poisson hf.smooth hg hg' v]
    exact solution m n v
  rw [← he]
  refine ⟨pair m n,hf,?_⟩
  simpa only [Function.comp_id,show identity.apply (pair m n) = _ from
    funext (identity_apply (pair m n))] using! hg'

theorem identity_dense : Dense (identity.loads domain id : Set (EuclideanL2 domain)) := by
  apply dense_loads_of_total
  intro w hw
  apply Sine.total
  intro m n hn hm
  have h := hw _ (frequency_mem m n)
  rw [real_inner_smul_right] at h
  have hp : 0 < frequency m n := by unfold frequency k; positivity
  exact (mul_eq_zero.mp h).resolve_left hp.ne'

end Form
end ShapeAnalysis.FEM.Reference
