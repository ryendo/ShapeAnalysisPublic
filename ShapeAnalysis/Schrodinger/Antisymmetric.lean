import ShapeAnalysis.Schrodinger.Molecule
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.GroupTheory.Perm.Sign

/-! Construction of a nonzero fermionic test state away from every
electron-electron and electron-nucleus collision. -/

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace ShapeAnalysis.Schrodinger
variable {n m : ℕ} (R : Nuclei m)

def safe : Set (Config n) := {x | Injective x ∧ ∀ i j, x i ≠ R.pos j}

structure Core (u : Wave n) : Prop where
  diff : ContDiff ℝ 1 u
  compact : HasCompactSupport u
  away : tsupport u ⊆ safe R
  exchange : ∀ i j, i ≠ j → ∀ x : Config n, u (x ∘ Equiv.swap i j) = -u x

private theorem safe_nhds {x : Config n} (h : x ∈ safe R) : safe R ∈ 𝓝 x := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → y i ≠ y j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · simp [he]
    exact ((isOpen_ne_fun (continuous_apply i) (continuous_apply j)).eventually_mem
      (show x i ≠ x j from h.1.ne he)).mono fun _ hy _ => hy
  have h2 : ∀ᶠ y in 𝓝 x, ∀ i j, y i ≠ R.pos j := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (isOpen_ne_fun (continuous_apply i) continuous_const).eventually_mem (h.2 i j)
  filter_upwards [h1,h2] with y hy h'
  exact ⟨fun {i j} e => by_contra fun hne => hy i j hne e,h'⟩

/-- Localize the antisymmetrization inside a permutation-invariant
neighborhood. This lets one enforce strict bounds on all pair distances. -/
theorem core_near {x : Config n} (hx : x ∈ safe R) {U : Set (Config n)}
    (hu : U ∈ 𝓝 x) (hsymm : ∀ y ∈ U, ∀ σ : Equiv.Perm (Fin n), y ∘ σ ∈ U) :
    ∃ u : Wave n, Core R u ∧ u x = 1 ∧ tsupport u ⊆ U := by
  classical
  let s := {y : Config n | ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → y ≠ x ∘ σ}
  have hs : s ∈ 𝓝 x := by
    apply eventually_all.mpr
    intro σ
    by_cases h : σ = 1
    · simp [h]
    have hne : x ≠ x ∘ σ := by
      intro he
      exact h (Equiv.ext fun i => hx.1 (congrFun he i).symm)
    exact (eventually_ne_nhds hne).mono fun _ hg _ => hg
  obtain ⟨f,hf,hc,hd,_,he⟩ := exists_contDiff_tsupport_subset (n := 1)
    (inter_mem (inter_mem (safe_nhds R hx) hs) hu)
  let perm (σ : Equiv.Perm (Fin n)) : Config n ≃ₜ Config n :=
    (Homeomorph.piCongrLeft (Y := fun _ => Space) σ).symm
  have pe (σ : Equiv.Perm (Fin n)) (y : Config n) : perm σ y = y ∘ σ := by
    simp [perm, Homeomorph.piCongrLeft_symm_apply, Function.comp_def]
  let sign (σ : Equiv.Perm (Fin n)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let u : Wave n := fun y => ∑ σ : Equiv.Perm (Fin n), sign σ * f (y ∘ σ)
  let K := ⋃ σ, perm σ ⁻¹' tsupport f
  have hk : IsCompact K := isCompact_iUnion fun σ =>
    (perm σ).isClosedEmbedding.isCompact_preimage hc
  have sub : tsupport u ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    by_contra h
    apply hy
    exact Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport fun hm => h (mem_iUnion.mpr
        ⟨σ,show perm σ y ∈ tsupport f by rw [pe]; exact hm⟩))
  have hsub : tsupport u ⊆ U := by
    intro y hy
    obtain ⟨σ,hσ⟩ := mem_iUnion.mp (sub hy)
    have ha : perm σ y ∈ U := (hf hσ).2
    rw [pe] at ha
    simpa [Function.comp_def] using hsymm _ ha σ.symm
  refine ⟨u, ⟨?_,hk.of_isClosed_subset (isClosed_tsupport _) sub,?_,?_⟩,?_,hsub⟩
  · apply ContDiff.sum
    intro σ _
    have hp : ContDiff ℝ 1 (fun y : Config n => y ∘ σ) :=
      contDiff_pi.mpr (fun i => contDiff_apply ℝ Space (σ i))
    exact contDiff_const.mul (hd.comp hp)
  · intro y hy
    obtain ⟨σ,hσ⟩ := mem_iUnion.mp (sub hy)
    have ha : perm σ y ∈ safe R := (hf hσ).1.1
    rw [pe] at ha
    have eq : y = (y ∘ σ) ∘ σ.symm := by ext i; simp
    rw [eq]
    exact ⟨ha.1.comp σ.symm.injective,fun i j => ha.2 (σ.symm i) j⟩
  · intro i j hij y
    unfold u
    rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j)) (fun σ => sign σ * f (y ∘ σ)),
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    change sign σ * f _ = -(sign (Equiv.swap i j * σ) * f ((y ∘ Equiv.swap i j) ∘ σ))
    simp [sign,map_mul,Equiv.Perm.sign_swap hij]
  · unfold u
    rw [Finset.sum_eq_single 1]
    · simpa [sign] using he
    · exact fun σ _ h => mul_eq_zero_of_right _
        (image_eq_zero_of_notMem_tsupport (fun ht => (hf ht).1.2 σ h rfl))
    · simp

theorem core_exists (n : ℕ) : ∃ u : Wave n, Core R u ∧ ∃ x, u x = 1 := by
  classical
  let e := (finite_range R.pos).infinite_compl.natEmbedding _
  let x : Config n := fun i => (e i.val).val
  have hx : x ∈ safe R := by
    refine ⟨fun i j h => Fin.ext (e.injective (Subtype.ext h)), ?_⟩
    exact fun i j h => (e i.val).property ⟨j,h.symm⟩
  obtain ⟨u,hu,he,_⟩ := core_near R hx (U := univ) univ_mem (fun _ _ _ => mem_univ _)
  exact ⟨u,hu,x,he⟩

end ShapeAnalysis.Schrodinger
