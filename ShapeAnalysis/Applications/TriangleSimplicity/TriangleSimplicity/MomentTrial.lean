import TriangleSimplicity.MomentIndices
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Moments
open Collapse Equi

def bary (p : Plane) := u p*v p*(1-u p-v p)

theorem in_simplex (p : Plane) :
    p ∈ region E ↔ 0 < u p ∧ 0 < v p ∧ u p+v p < 1 := by
  have e : Integral.chart (u p) (v p) = p := by
    have := hpos
    ext i
    fin_cases i <;> simp [Integral.chart,u,v] <;> field_simp; ring
  have h := Integral.chart_inside (u p) (v p)
  rw [e] at h
  rw [h,mem_Ioo,mem_Ioo]
  constructor
  · rintro ⟨⟨h,_⟩,a,b⟩; exact ⟨a,h,by linarith⟩
  rintro ⟨h,a,b⟩
  exact ⟨⟨a,by linarith⟩,h,by linarith⟩

def polynomialBubble : Bubble Ω where
  p := bary
  smooth := by unfold bary u v; fun_prop
  pos := by
    intro p hp
    obtain ⟨ha,hb,hc⟩ := (in_simplex p).mp hp
    exact mul_pos (mul_pos ha hb) (by linarith)
  boundary := by
    intro p hp
    change p ∈ frontier (region E) at hp
    have hu : Continuous u := by unfold u; fun_prop
    have hv : Continuous v := by unfold v; fun_prop
    have hb : closure (region E) ⊆ {x | 0 ≤ u x ∧ 0 ≤ v x ∧ u x + v x ≤ 1} :=
      closure_minimal (fun _ h => simplex h)
        ((isClosed_le continuous_const hu).inter
          ((isClosed_le continuous_const hv).inter (isClosed_le (hu.add hv) continuous_const)))
    obtain ⟨a,b,c⟩ := hb hp.1
    rcases a.eq_or_lt with e|ea
    · simp [bary,← e]
    rcases b.eq_or_lt with e|eb
    · simp [bary,← e]
    rcases c.eq_or_lt with e|ec
    · simp [bary,show 1-u p-v p = 0 by linarith]
    exact (hp.2 (mem_interior_iff_mem_nhds.mpr
      ((isOpen_interior : IsOpen (region E)).mem_nhds
        ((in_simplex p).mpr ⟨ea,eb,ec⟩)))).elim

def atom (i : Id) : State := (polynomialBubble.realization (smooth i.1 i.2)).choose

def bump (i : Id) := (i.1+1,i.2+1)

def delta {X : Type} [Sub X] (f : Id → X) (i : Id) :=
  f (bump i) - f (dxZ (bump i)) - f (dyZ (bump i))

theorem factor_eq (i : Id) : polynomialBubble.p * pow2 i.1 i.2 =
    delta (fun k => pow2 k.1 k.2) i := by
  funext p
  simp [polynomialBubble,bary,delta,bump,dxZ,dyZ,pow2,pow_succ]; ring

theorem delta_ae {f : Id → H} {g : Id → Plane → ℝ}
    (h : ∀ i, ⇑(f i) =ᵐ[Ω.measure] g i) (i : Id) :
    ⇑(delta f i) =ᵐ[Ω.measure] delta g i := by
  let a := bump i
  filter_upwards [h a,h (dxZ a),h (dyZ a),Lp.coeFn_sub (f a) (f (dxZ a)),
    Lp.coeFn_sub (f a-f (dxZ a)) (f (dyZ a))] with p ha hb hc h₁ h₂
  unfold delta
  rw [h₂,Pi.sub_apply,h₁,Pi.sub_apply,ha,hb,hc]
  rfl

theorem value_atom (i : Id) :
    valueZero Ω (atom i) = delta (fun k => m k.1 k.2) i := by
  have h := (polynomialBubble.realization (smooth i.1 i.2)).choose_spec.1
  change ⇑(valueZero Ω (atom i)) =ᵐ[Ω.measure] polynomialBubble.p * pow2 i.1 i.2 at h
  rw [factor_eq] at h
  exact Lp.ext (h.trans (delta_ae (f := fun k => m k.1 k.2)
    (g := fun k => pow2 k.1 k.2) (fun _ => value _ _) i).symm)

theorem atom_dir (e : Plane) (f : Id → H)
    (hf : ∀ k, ⇑(f k) =ᵐ[Ω.measure] fun p => fderiv ℝ (pow2 k.1 k.2) p e) (i : Id) :
    dir e (atom i) = delta f i := by
  have h := (polynomialBubble.realization (smooth i.1 i.2)).choose_spec.2
  change ⇑(gradZero Ω (atom i)) =ᵐ[Ω.measure] fun x => (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (polynomialBubble.p * pow2 i.1 i.2) x) at h
  rw [factor_eq] at h
  apply Lp.ext
  refine (dir_ae e (atom i)).trans (EventuallyEq.trans ?_ (delta_ae hf i).symm)
  filter_upwards [h] with p hp
  change gradZero Ω (atom i) p = _ at hp
  rw [hp,InnerProductSpace.toDual_symm_apply]
  have hd (k : Id) := (smooth k.1 k.2).differentiable (by simp) p
  let a := bump i
  unfold delta
  rw [fderiv_sub ((hd a).sub (hd (dxZ a))) (hd (dyZ a)),fderiv_sub (hd a) (hd (dxZ a))]
  rfl

theorem dx_atom (i : Id) : dir e0 (atom i) = delta (fun k => dx k.1 k.2) i := by
  apply atom_dir
  rintro ⟨i,j⟩
  unfold dx
  filter_upwards [value (i-1) j,Lp.coeFn_smul (i:ℝ) (m (i-1) j)] with p hm h
  simp only [h,Pi.smul_apply,hm,mon_deriv]
  simp [du,dv,e0,axis,px,py]

theorem dy_atom (i : Id) : dir e1 (atom i) = delta (fun k => dy k.1 k.2) i := by
  apply atom_dir
  rintro ⟨i,j⟩
  unfold dy
  filter_upwards [value i (j-1),Lp.coeFn_smul (j:ℝ) (m i (j-1))] with p hm h
  simp only [h,Pi.smul_apply,hm,mon_deriv]
  have hp := hpos
  have hu : du e1 = 0 := by
    simp [du,e1,axis,px,py]; field_simp; ring
  have hv : dv e1 = 1 := by simp [dv,e1,axis,py,hpos.ne']
  simp [hu,hv]

end TriangleSimplicity.Moments
