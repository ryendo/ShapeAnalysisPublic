import ShapeAnalysis.Schrodinger.WaterMinimum
import ShapeAnalysis.Schrodinger.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! A reflection interchanges the two bond directions. Thus the variational
surface is symmetric even when the electronic infimum is not attained. -/
noncomputable section
open Set Submodule
open scoped InnerProductSpace
namespace ShapeAnalysis.Schrodinger.Water

def exchange (x : Space) : Space := !₂[x 1,x 0,x 2]

theorem exchange_valid {x : Space} (hx : x ∈ shapes) : exchange x ∈ shapes :=
  ⟨hx.2.1,hx.1,hx.2.2.1,fun e => (hx.2.2.2 e).symm⟩

theorem exchange_twice (x : Space) : exchange (exchange x) = x := by
  ext i
  fin_cases i <;> rfl

private def relabel := Equiv.swap (1 : Fin 3) 2

private theorem reflection_exists (x : Space) :
    ∃ O : OrthogonalMap, ∀ i, O ((system (exchange x)).pos i) =
      (system x).pos (relabel i) := by
  let t := x 2 * Real.pi / 180
  let a : Space := !₂[1,0,0]
  let b : Space := !₂[Real.cos t,Real.sin t,0]
  have he : ‖a‖ = ‖b‖ := by
    have hs : ‖a‖^2 = ‖b‖^2 := by
      simp [a,b,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,Fin.sum_univ_succ]
    nlinarith [norm_nonneg a,norm_nonneg b]
  let K := (ℝ ∙ (a-b))ᗮ
  let O := K.reflection
  have ha : O a = b := Submodule.reflection_sub he
  have hb : O b = a := by rw [← ha]; exact K.reflection_reflection _
  have hs (u : ℝ) : (!₂[u,0,0] : Space) = u • a := by
    ext i
    fin_cases i <;> simp [a]
  have ht (u : ℝ) : (!₂[u * Real.cos t,u * Real.sin t,0] : Space) = u • b := by
    ext i
    fin_cases i <;> simp [b]
  refine ⟨O,?_⟩
  intro i
  fin_cases i
  · change O 0 = 0
    exact map_zero _
  · change O (!₂[x 1,0,0]) = !₂[x 1 * Real.cos t,x 1 * Real.sin t,0]
    rw [hs,ht,map_smul,ha]
  · change O (!₂[x 0 * Real.cos t,x 0 * Real.sin t,0]) = !₂[x 0,0,0]
    rw [ht,hs,map_smul,hb]

theorem repulsion_formula (x : Space) :
    (system x).repulsion =
    (8/‖(system x).pos 0 - (system x).pos 1‖ + 8/‖(system x).pos 0 - (system x).pos 2‖) +
      1/‖(system x).pos 1 - (system x).pos 2‖ := by
  unfold Nuclei.repulsion
  rw [Fin.sum_univ_three,show Finset.Ioi (0:Fin 3) = {1,2} by decide,
    show Finset.Ioi (1:Fin 3) = {2} by decide,show Finset.Ioi (2:Fin 3) = ∅ by decide,
    Finset.sum_pair (by decide),Finset.sum_singleton,Finset.sum_empty,
    show (system x).charge 0 = 8 from rfl,show (system x).charge 1 = 1 from rfl,
    show (system x).charge 2 = 1 from rfl]
  ring

private theorem exchange_le {x : Space} (hx : x ∈ shapes) : value (exchange x) ≤ value x := by
  obtain ⟨O,hO⟩ := reflection_exists x
  have hd (i j) : ‖(system (exchange x)).pos i - (system (exchange x)).pos j‖ =
      ‖(system x).pos (relabel i) - (system x).pos (relabel j)‖ := by
    rw [← hO,← hO,← map_sub,O.norm_map]
  have hr : (system (exchange x)).repulsion = (system x).repulsion := by
    rw [repulsion_formula,repulsion_formula,hd,hd 0 2,hd 1 2,
      show relabel 0 = 0 by decide,show relabel 1 = 2 by decide,show relabel 2 = 1 by decide,
      norm_sub_rev ((system x).pos 2) ((system x).pos 1)]
    ring
  have hc : ∀ i, (system (exchange x)).charge i = (system x).charge (relabel i) := by
    intro i
    fin_cases i <;> rfl
  apply (value_spec hx).2.2.2
  rintro _ ⟨u,hu,rfl⟩
  rw [← energy_pull O _ _ relabel hO hc hr hu]
  exact BO.upper _ (value_spec (exchange_valid hx)) (Trial.pull O hu)

theorem exchange_value {x : Space} (hx : x ∈ shapes) : value (exchange x) = value x := by
  have h := exchange_le (exchange_valid hx)
  rw [exchange_twice] at h
  exact le_antisymm (exchange_le hx) h

theorem equal_lengths {x : Space} {v : ℝ} (h : GroundGeometry x v) : x 0 = x 1 := by
  have he := (surface_iff h.1).mp h.2.1
  have hs := (h.2.2 _ (exchange_valid h.1) _ (value_spec (exchange_valid h.1))).2
    ((exchange_value h.1).trans he.symm)
  exact congrArg (fun y : Space => y 1) hs

theorem order_geometry {x : Space} (hx : x ∈ shapes) :
    ∃ y ∈ shapes, y 0 ≤ y 1 ∧ value y = value x ∧ y 2 = x 2 ∧
      max (y 0) (y 1) = max (x 0) (x 1) ∧
      ∀ c : Space, c 0 = c 1 → dist y c = dist x c := by
  rcases le_total (x 0) (x 1) with h|h
  · exact ⟨x,hx,h,rfl,rfl,rfl,fun _ _ => rfl⟩
  refine ⟨exchange x,exchange_valid hx,h,exchange_value hx,rfl,max_comm (x 1) (x 0),?_⟩
  intro c hc
  have he : ‖exchange x - c‖^2 = ‖x - c‖^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,exchange,hc]
    ring
  rw [dist_eq_norm,dist_eq_norm]
  nlinarith [norm_nonneg (exchange x - c),norm_nonneg (x-c)]

/-- For a symmetric search center only the ordered half of the exterior
needs electronic comparisons. -/
theorem ordered_exclusion {c : Space} {r U : ℝ} (hc : c 0 = c 1)
    (test : ∀ y ∈ shapes, y 0 ≤ y 1 → y ∉ Metric.closedBall c r →
      y ∈ separated U → U < value y) :
    ∀ x ∈ shapes, x ∉ Metric.closedBall c r → U < value x := by
  intro x hx hx'
  by_contra! h
  obtain ⟨y,hy,ho,he,_,_,hd⟩ := order_geometry hx
  have hv := he.trans_le h
  have hext : y ∉ Metric.closedBall c r := by
    simpa only [Metric.mem_closedBall,hd c hc] using hx'
  exact hv.not_gt (test y hy ho hext (sublevel_separated hy hv))

end ShapeAnalysis.Schrodinger.Water
