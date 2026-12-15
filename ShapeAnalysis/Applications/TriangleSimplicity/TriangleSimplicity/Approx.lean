import TriangleSimplicity.Flatten
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Gluing

/-! Uniform bounds for smooth test sequences. At each point the
approximants eventually have the same germ, with a neighbourhood
that is allowed to depend on n. -/
abbrev Family := ℕ → Plane → ℝ
def Stable (f : Family) (q : Plane) (g : Plane → ℝ) :=
  ∀ᶠ n in atTop, f n =ᶠ[𝓝 q] g

structure Good (T : Triangle) (f : Family) : Prop where
  smooth (n) : ContDiff ℝ ∞ (f n)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n q, q ∈ region T →
    ‖f n q‖ ≤ C ∧ ‖fderiv ℝ (f n) q‖ ≤ C
  fixed (q) : ∃ g, Stable f q g

variable {T : Triangle} {f g : Family} {q : Plane} {F G : Plane → ℝ}

theorem Stable.sub (hf : Stable f q F) (hg : Stable g q G) :
    Stable (fun n x => f n x - g n x) q (fun x => F x - G x) := by
  filter_upwards [hf,hg] with n hn hm using hn.sub hm

theorem Stable.add (hf : Stable f q F) (hg : Stable g q G) :
    Stable (fun n x => f n x + g n x) q (fun x => F x + G x) := by
  filter_upwards [hf,hg] with n hn hm using hn.add hm

theorem Stable.mul (hf : Stable f q F) (hg : Stable g q G) :
    Stable (fun n x => f n x * g n x) q (fun x => F x * G x) := by
  filter_upwards [hf,hg] with n hn hm using hn.mul hm

theorem Stable.comp (hf : Stable f q F) (u : ℝ → ℝ) :
    Stable (fun n x => u (f n x)) q (fun x => u (F x)) := by
  filter_upwards [hf] with n hn using hn.fun_comp u

theorem stable_const (F : Plane → ℝ) (q : Plane) : Stable (fun _ => F) q F :=
  Eventually.of_forall fun _ => EventuallyEq.rfl

def step (n : ℕ) (a : ℝ) := ramp (n+100) a

theorem Stable.active (hf : Stable f q F) (hc : ContinuousAt F q) (h : 0 < F q) :
    Stable (fun n x => step n (f n x)) q F := by
  have hk := (tendsto_rate.comp (tendsto_add_atTop_nat 100)).atTop_mul_const h
  filter_upwards [hf,hk.eventually (eventually_gt_atTop 2)] with n hn hm
  have hu := (continuousAt_const (y := rate (n+100)) |>.mul hc)
  filter_upwards [hn,hu.eventually (lt_mem_nhds hm)] with x he hx
  exact (congrArg (step n) he).trans (ramp_id hx.le)

theorem Stable.inactive (hf : Stable f q F) (hc : ContinuousAt F q) (h : F q ≤ 0) :
    Stable (fun n x => step n (f n x)) q (fun _ => 0) := by
  filter_upwards [hf] with n hn
  have ht : rate (n+100) * F q < 1 :=
    (mul_nonpos_of_nonneg_of_nonpos (rate_pos _).le h).trans_lt zero_lt_one
  have hu := (continuousAt_const (y := rate (n+100)) |>.mul hc)
  filter_upwards [hn,hu.eventually (gt_mem_nhds ht)] with x he hx
  exact (congrArg (step n) he).trans (ramp_zero hx.le)

namespace Good

theorem base (T : Triangle) (h : ContDiff ℝ ∞ F) : Good T (fun _ => F) := by
  obtain ⟨a,ha⟩ := (region_bounded T).isCompact_closure.exists_bound_of_continuousOn
    h.continuous.continuousOn
  obtain ⟨b,hb⟩ := (region_bounded T).isCompact_closure.exists_bound_of_continuousOn
    (h.continuous_fderiv (by simp)).continuousOn
  refine ⟨fun _ => h,⟨|a|+|b|,by positivity,fun _ q hq => ?_⟩,fun q => ⟨_,stable_const F q⟩⟩
  exact ⟨(ha q (subset_closure hq)).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))),
    (hb q (subset_closure hq)).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩

theorem const (T : Triangle) (c : ℝ) : Good T (fun _ _ => c) := base T contDiff_const

theorem df (h : Good T f) (n q) : HasFDerivAt (f n) (fderiv ℝ (f n) q) q :=
  ((h.smooth n).differentiable (by simp) q).hasFDerivAt

theorem add (hf : Good T f) (hg : Good T g) : Good T (fun n x => f n x + g n x) := by
  obtain ⟨a,ha,ha'⟩ := hf.bound
  obtain ⟨b,hb,hb'⟩ := hg.bound
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n),⟨a+b,by positivity,?_⟩,?_⟩
  · intro n q hq
    obtain ⟨a₁,a₂⟩ := ha' n q hq
    obtain ⟨b₁,b₂⟩ := hb' n q hq
    refine ⟨(norm_add_le _ _).trans (add_le_add a₁ b₁),?_⟩
    erw [((hf.df n q).add (hg.df n q)).fderiv]
    exact (norm_add_le _ _).trans (add_le_add a₂ b₂)
  · intro q
    obtain ⟨F,hF⟩ := hf.fixed q
    obtain ⟨G,hG⟩ := hg.fixed q
    exact ⟨_,hF.add hG⟩

theorem mul (hf : Good T f) (hg : Good T g) : Good T (fun n x => f n x * g n x) := by
  obtain ⟨a,ha,ha'⟩ := hf.bound
  obtain ⟨b,hb,hb'⟩ := hg.bound
  refine ⟨fun n => (hf.smooth n).mul (hg.smooth n),⟨a*b+b*a,by positivity,?_⟩,?_⟩
  · intro n q hq
    obtain ⟨a₁,a₂⟩ := ha' n q hq
    obtain ⟨b₁,b₂⟩ := hb' n q hq
    constructor
    · rw [norm_mul]
      exact (mul_le_mul a₁ b₁ (norm_nonneg _) ha).trans (le_add_of_nonneg_right (by positivity))
    erw [((hf.df n q).mul (hg.df n q)).fderiv]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul]
    exact add_le_add (mul_le_mul a₁ b₂ (norm_nonneg _) ha) (mul_le_mul b₁ a₂ (norm_nonneg _) hb)
  · intro q
    obtain ⟨F,hF⟩ := hf.fixed q
    obtain ⟨G,hG⟩ := hg.fixed q
    exact ⟨_,hF.mul hG⟩

theorem sub (hf : Good T f) (hg : Good T g) : Good T (fun n x => f n x - g n x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const T (-1)).mul hg)

theorem positive (hf : Good T f) : Good T (fun n x => step n (f n x)) := by
  obtain ⟨a,ha,ha'⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := profile_bound
  refine ⟨fun n => (ramp_smooth _).comp (hf.smooth n),⟨B*a,mul_nonneg (by linarith) ha,?_⟩,?_⟩
  · intro n q hq
    obtain ⟨h₁,h₂⟩ := ha' n q hq
    obtain ⟨hu,hv,_⟩ := ramp_bounds (n+100) (f n q)
    constructor
    · rw [step,Real.norm_of_nonneg hu]
      exact hv.trans ((max_le ((le_abs_self _).trans h₁) ha).trans (le_mul_of_one_le_left ha hB))
    erw [((ramp_deriv (n+100) _).comp_hasFDerivAt q (hf.df n q)).fderiv,norm_smul]
    exact mul_le_mul (hb _) h₂ (norm_nonneg _) (by linarith)
  · intro q
    obtain ⟨F,hF⟩ := hf.fixed q
    obtain ⟨n,hn⟩ := hF.exists
    have hc := (hf.smooth n).continuous.continuousAt.congr hn
    rcases lt_or_ge 0 (F q) with h|h
    · exact ⟨_,hF.active hc h⟩
    exact ⟨_,hF.inactive hc h⟩

theorem post (hf : Good T f) {u : ℝ → ℝ} {S : Set ℝ} (hs : IsClosed S)
    (hl : ∀ n x, f n x ∈ S)
    (hu : ∀ x ∈ S, ContDiffAt ℝ ∞ u x) : Good T (fun n x => u (f n x)) := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  have hK := (isCompact_Icc (a := -C) (b := C)).inter_left hs
  have hcont : ContinuousOn u (S ∩ Icc (-C) C) :=
    fun x hx => (hu x hx.1).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ u) (S ∩ Icc (-C) C) :=
    fun x hx => ((hu x hx.1).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hcont
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hd
  refine ⟨fun n => contDiff_iff_contDiffAt.mpr fun x =>
    (hu _ (hl n x)).comp x (hf.smooth n).contDiffAt,⟨|A|+|B| * C,by positivity,?_⟩,?_⟩
  · intro n x hx
    have hr : f n x ∈ S ∩ Icc (-C) C := ⟨hl n x,abs_le.mp (hc n x hx).1⟩
    refine ⟨(hA _ hr).trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity))),?_⟩
    have he := ((hu _ hr.1).differentiableAt (by simp)).hasFDerivAt.comp x (hf.df n x)
    erw [he.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
      ((hB _ hr).trans (le_abs_self _)) (hc n x hx).2 (norm_nonneg _) (abs_nonneg _)).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  · intro x
    obtain ⟨g,hg⟩ := hf.fixed x
    exact ⟨_,hg.comp u⟩

theorem apply_smooth (hf : Good T f) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    Good T (fun n x => u (f n x)) :=
  hf.post isClosed_univ (fun _ _ => Set.mem_univ _) (fun _ _ => hu.contDiffAt)

end Good
end TriangleSimplicity.Gluing
