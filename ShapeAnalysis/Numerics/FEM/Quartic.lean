import ShapeAnalysis.Numerics.FEM.Bubble
import ShapeAnalysis.Numerics.FEM.QuarticForms

/-! One quartic triangular element with all boundary degrees of freedom removed. -/
noncomputable section
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev Matrix Intval2Lean
open scoped ContDiff
namespace ShapeAnalysis.FEM.Reference.Quartic

private theorem smooth_a : ContDiff ℝ ∞ a := contDiff_const.add px.contDiff
private theorem smooth_b : ContDiff ℝ ∞ b := contDiff_const.add py.contDiff

theorem closure_sides {x : Plane} (hx : x ∈ closure (domain.carrier : Set _)) :
    0 ≤ a x ∧ 0 ≤ b x ∧ 0 ≤ 3-a x-b x := by
  have h : (domain.carrier : Set Plane) ⊆ {y | 0 ≤ a y} ∩ {y | 0 ≤ b y} ∩
      {y | 0 ≤ 3-a y-b y} := by
    intro y hy
    obtain ⟨ha,hb,hc⟩ := positive y hy
    refine ⟨⟨ha.le,hb.le⟩,?_⟩
    change 0 ≤ 3-side 0 y-side 1 y
    unfold side hyp at *
    linarith
  have hh := closure_minimal h (((isClosed_le continuous_const a.continuous).inter
    (isClosed_le continuous_const b.continuous)).inter
      (isClosed_le continuous_const ((continuous_const.sub a.continuous).sub b.continuous))) hx
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem on_boundary (x : Plane) (hx : x ∈ frontier (domain.carrier : Set _)) :
    a x = 0 ∨ b x = 0 ∨ 3-a x-b x = 0 := by
  obtain ⟨ha,hb,hc⟩ := closure_sides hx.1
  by_contra! hn
  apply hx.2
  rw [domain.carrier.isOpen.interior_eq]
  apply (coords x).mpr
  have ha' := ha.lt_of_ne hn.1.symm
  have hb' := hb.lt_of_ne hn.2.1.symm
  have hc' := hc.lt_of_ne hn.2.2.symm
  change 0 < 1+x 0 at ha'
  change 0 < 1+x 1 at hb'
  change 0 < 3-(1+x 0)-(1+x 1) at hc'
  exact ⟨by linarith,by linarith,by linarith⟩

def bubble : Bubble domain where
  p := p
  smooth := (smooth_a.mul smooth_b).mul ((contDiff_const.sub smooth_a).sub smooth_b)
  pos x hx := by
    obtain ⟨ha,hb,hc⟩ := positive x hx
    refine mul_pos (mul_pos ha hb) ?_
    change 0 < 3-(1+x 0)-(1+x 1)
    unfold hyp at hc
    linarith
  boundary x hx := by
    change a x * b x * (3-a x-b x) = 0
    rcases on_boundary x hx with h | h | h <;> rw [h] <;> ring

theorem smooth_q (X Y Z : ℝ) : ContDiff ℝ ∞ (q X Y Z) :=
  (contDiff_const.add ((smooth_a.sub smooth_b).mul contDiff_const)).add
    (((smooth_a.add smooth_b).sub contDiff_const).mul contDiff_const)

def field (v : Fin 3 → ℝ) : Plane → ℝ := bubble.p * ⇑(q (v 0) (v 1) (v 2))

private theorem field_eq (v : Fin 3 → ℝ) (x : Plane) :
    field v x = a x*b x*(3-a x-b x)*
      (v 0+(a x-b x)*v 1+(a x+b x-2)*v 2) := rfl

theorem derivative (v : Fin 3 → ℝ) (x : Plane) :
    ‖fderiv ℝ (field v) x‖^2 =
      (dx (v 0) (v 1) (v 2) ^ 2 + dy (v 0) (v 1) (v 2) ^ 2) x := by
  have ha : HasFDerivAt (⇑a) px x := px.hasFDerivAt.const_add _
  have hb : HasFDerivAt (⇑b) py x := py.hasFDerivAt.const_add _
  have hp := (ha.mul hb).mul ((ha.const_sub 3).sub hb)
  have hq := (((ha.sub hb).mul_const (v 1)).const_add (v 0)).add
    (((ha.add hb).sub_const 2).mul_const (v 2))
  have hd : fderiv ℝ (field v) x = _ := (hp.mul hq).fderiv
  rw [hd, norm_proj]
  simp [dx, dy, p, q, px, py, axis, show (3 : C(Plane,ℝ)) x = 3 from rfl,
    show (2 : C(Plane,ℝ)) x = 2 from rfl]
  congr 2 <;> ring

def pencil : Verified.Pencil 3 where
  A := !![81/10, 0, 81/70; 0, 729/70, 0; 81/70, 0, 162/35]
  B := diagonal ![729/560, 2187/2800, 729/2800]
  symmetric := by
    rw [IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  mass := PosDef.diagonal (by intro i; fin_cases i <;> norm_num)

theorem assembly (v : Fin 3 → ℝ) :
    ∃ u : zeroGraph domain, ⇑(valueZero _ u) =ᵐ[domain.measure] field v ∧
      ‖gradZero _ u‖^2 = v ⬝ᵥ pencil.A.mulVec v ∧ ‖valueZero _ u‖^2 = v ⬝ᵥ pencil.B.mulVec v := by
  obtain ⟨u,hv,hg⟩ := bubble.realization (smooth_q (v 0) (v 1) (v 2))
  refine ⟨u,hv,?_,?_⟩
  · rw [norm_L2_sq _ hg]
    change (∫ x, ‖(InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (field v) x)‖^2
      ∂domain.measure) = _
    simp_rw [LinearIsometryEquiv.norm_map, derivative]
    refine (stiffness (v 0) (v 1) (v 2)).trans ?_
    simp [pencil, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · rw [norm_L2_sq _ hv]
    simp_rw [Real.norm_eq_abs, sq_abs]
    refine (mass (v 0) (v 1) (v 2)).trans ?_
    simp [pencil, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    ring


theorem conforming : Nonempty (Verified.Conforming domain pencil) := by
  choose u hu h using assembly
  let e : (Fin 3 → ℝ) →ₗ[ℝ] zeroGraph domain :=
    { toFun := u
      map_add' := by
        intro v w
        apply SpecGeo.Pullback.value_injective domain
        rw [map_add]
        apply Lp.ext
        filter_upwards [hu (v+w), hu v, hu w,
          Lp.coeFn_add (valueZero domain (u v)) (valueZero domain (u w))] with x hx hy hz ht
        rw [hx, ht, Pi.add_apply, hy, hz, field_eq, field_eq, field_eq]
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c v
        apply SpecGeo.Pullback.value_injective domain
        rw [RingHom.id_apply, map_smul]
        apply Lp.ext
        filter_upwards [hu (c • v), hu v, Lp.coeFn_smul c (valueZero domain (u v))]
          with x hx hy ht
        rw [hx, ht, Pi.smul_apply, hy, field_eq, field_eq]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  exact ⟨⟨e, fun v => (h v).1, fun v => (h v).2⟩⟩

end ShapeAnalysis.FEM.Reference.Quartic
