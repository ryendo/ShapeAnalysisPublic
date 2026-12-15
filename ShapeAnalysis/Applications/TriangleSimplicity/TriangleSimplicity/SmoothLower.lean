import TriangleSimplicity.Doublet
import TriangleSimplicity.FirstEnergy

/-! A finite-codimension estimate on compactly supported smooth tests
passes to the true ordered levels. The constraints need not be bounded. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle SpectralGeometry SpectralGeometry.Sobolev
open MeasureTheory Topology
namespace TriangleSimplicity

/-- A finite-dimensional supplement on the dense subspace stays a
supplement after taking the closure of the constrained space. -/
theorem close_kernel {D V W : Type} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (J : D →ₗ[ℝ] V) (hd : DenseRange J) (f : D →ₗ[ℝ] W) :
    ∃ (E : Submodule ℝ W) (L : V →ₗ[ℝ] E),
      ∀ x, L x = 0 → x ∈ ((LinearMap.ker f).map J).topologicalClosure := by
  let N := ((LinearMap.ker f).map J).topologicalClosure
  have : IsClosed (N : Set V) := Submodule.isClosed_topologicalClosure _
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨z,y,hy⟩
    exact ⟨y,Subtype.ext hy⟩
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let b := N.mkQ.comp (J.comp g)
  have ha : ∀ v, N.mkQ v ∈ b.range := by
    intro v
    refine hd.induction_on (p := fun x => N.mkQ x ∈ b.range) v ?_ ?_
    · exact b.range.closed_of_finiteDimensional.preimage N.continuous_mkQ
    intro y
    refine ⟨f.rangeRestrict y,?_⟩
    change N.mkQ (J (g (f.rangeRestrict y))) = N.mkQ (J y)
    rw [← sub_eq_zero,← map_sub,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    apply Submodule.le_topologicalClosure
    refine ⟨_,?_,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict y))
  have hb : Function.Surjective b := by
    intro z
    obtain ⟨v,hv⟩ := N.mkQ_surjective z
    rw [← hv]
    exact ha v
  obtain ⟨c,hc⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)
  refine ⟨f.range,c.comp N.mkQ,fun x hx => ?_⟩
  have he := LinearMap.congr_fun hc (N.mkQ x)
  change b (c (N.mkQ x)) = N.mkQ x at he
  change c (N.mkQ x) = 0 at hx
  rw [hx,map_zero] at he
  exact (Submodule.Quotient.mk_eq_zero N).mp he.symm

theorem smooth_lower {T : Triangle} {k : SpectralIndex} {W : Type}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (f : Test (domain T) →ₗ[ℝ] W)
    (hk : Module.finrank ℝ W < k.val) {l : ℝ}
    (h : ∀ φ, f φ = 0 → l * First.total φ ≤ First.dir φ) : l ≤ eigenvalue T k := by
  let J := SpecGeo.Pullback.trialMap (domain T)
  obtain ⟨E,L,hL⟩ := @close_kernel (Test (domain T)) ↥(zeroGraph (domain T)) W _ _
    (inferInstanceAs (NormedAddCommGroup ↥(zeroGraph (domain T))))
    (inferInstanceAs (NormedSpace ℝ ↥(zeroGraph (domain T)))) _ _ _ J (SpecGeo.Pullback.dense (domain T)) f
  refine Doublet.lower_kernel L (lt_of_le_of_lt E.finrank_le hk) ?_
  intro x hx
  have hc : IsClosed {u : Collapse.V T | l * Collapse.mass u ≤ Collapse.energy u} :=
    isClosed_le (continuous_const.mul ((valueZero (domain T)).continuous.norm.pow 2))
      ((gradZero (domain T)).continuous.norm.pow 2)
  refine closure_minimal (s := ((LinearMap.ker f).map J : Set (Collapse.V T))) ?_ hc (hL x hx)
  rintro _ ⟨φ,hφ,rfl⟩
  have ht := h φ hφ
  rw [First.total_eq,First.dir_eq] at ht
  exact ht

end TriangleSimplicity
