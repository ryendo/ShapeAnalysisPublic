import ShapeAnalysis.Analysis.ConformingHat

/-! Relative Sobolev capacity with open neighborhoods and the full graph norm.
The ambient measure is volume restricted to the hold-all domain. -/
open SpectralGeometry SpectralGeometry.Sobolev Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ShapeAnalysis.Capacity
variable {d : ℕ} (Ω : EuclideanDomain d) (s : Set (Euc d))

def Admissible (u : zeroGraph Ω) : Prop :=
  ∃ G : Set (Euc d), IsOpen G ∧ s ⊆ G ∧
    ∀ᵐ x ∂Ω.measure, x ∈ G → 1 ≤ valueZero Ω u x

def cap : ℝ≥0∞ := ⨅ u : {u // Admissible Ω s u}, ENNReal.ofReal (‖u.val‖^2)

def QuasiOpen : Prop := ∀ ε : ℝ≥0∞, 0 < ε →
  ∃ G : Set (Euc d), IsOpen G ∧ cap Ω G < ε ∧ IsOpen (s ∪ G)

theorem trial {u : zeroGraph Ω} (h : Admissible Ω s u) :
    cap Ω s ≤ ENNReal.ofReal (‖u‖^2) :=
  iInf_le (fun z : {u // Admissible Ω s u} => ENNReal.ofReal (‖z.val‖^2)) ⟨u,h⟩

theorem mono : Monotone (cap Ω) := by
  intro s t h
  apply le_iInf
  rintro ⟨u,G,ho,hs,he⟩
  exact trial Ω s ⟨G,ho,h.trans hs,he⟩

@[simp] theorem empty : cap Ω ∅ = 0 := by
  apply le_antisymm _ zero_le
  simpa using (trial Ω ∅ (u := 0) ⟨∅,isOpen_empty,Subset.rfl,by simp⟩)

theorem quasiOpen_of_open (ho : IsOpen s) : QuasiOpen Ω s :=
  fun _ h => ⟨∅,isOpen_empty,by simpa using h,by simpa using ho⟩

theorem outer : cap Ω s = ⨅ G : {G : Set (Euc d) // IsOpen G ∧ s ⊆ G}, cap Ω G.val := by
  apply le_antisymm (le_iInf fun G => mono Ω G.property.2)
  apply le_iInf
  rintro ⟨u,G,ho,hs,he⟩
  exact le_trans (iInf_le _ (⟨G,ho,hs⟩ : {G : Set (Euc d) // IsOpen G ∧ s ⊆ G}))
    (trial Ω G (u := u) ⟨G,ho,Subset.rfl,he⟩)

theorem volume_le : Ω.measure s ≤ cap Ω s := by
  apply le_iInf
  rintro ⟨u,G,ho,hs,he⟩
  refine (measure_mono hs).trans ?_
  have hG := ho.measurableSet
  let f := valueZero Ω u
  have h1 : Integrable (G.indicator (fun _ => (1:ℝ))) Ω.measure :=
    (integrable_const _).indicator hG
  have h2 : Integrable (fun x => ‖f x‖^2) Ω.measure :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp f) (by decide)
  have hi := integral_mono_ae h1 h2 (by
    filter_upwards [he] with x hx
    by_cases h : x ∈ G
    · rw [indicator_of_mem h]
      have hl : 1 ≤ ‖f x‖ := (hx h).trans (le_abs_self _)
      nlinarith
    · rw [indicator_of_notMem h]
      exact sq_nonneg _)
  rw [integral_indicator hG,setIntegral_const,smul_eq_mul,mul_one,
    ← FEM.norm_L2_sq f (EventuallyEq.refl _ _)] at hi
  have hb : (Ω.measure G).toReal ≤ ‖u‖^2 := by
    rw [SpecGeo.Pullback.norm_sq]
    exact hi.trans (le_add_of_nonneg_right (sq_nonneg _))
  exact (ENNReal.ofReal_toReal (measure_ne_top Ω.measure G)).symm.le.trans
    (ENNReal.ofReal_le_ofReal hb)

theorem negligible (h : cap Ω s = 0) : Ω.measure s = 0 :=
  le_antisymm ((volume_le Ω s).trans_eq h) zero_le

end ShapeAnalysis.Capacity
