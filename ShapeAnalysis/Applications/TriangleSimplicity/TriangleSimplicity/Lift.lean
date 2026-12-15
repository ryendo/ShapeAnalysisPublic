import TriangleSimplicity.Change
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Gluing
open Collapse Ritz
variable {T : Triangle} {x y : ℝ} {P Q : ℝ → ℝ}

private theorem norm_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Lp E 2 (domain T).measure} {g : Plane → E}
    (he : ⇑u =ᵐ[(domain T).measure] g) {F : Plane → ℝ} (ha : ∀ q, ‖g q‖^2 = F q)
    (hs : ∀ q ∉ region T, F q = 0) :
    Integrable F ∧ ‖u‖^2 = ∫ q, F q := by
  have hu : MemLp g (↑(2:ℕ)) (domain T).measure := (Lp.memLp u).ae_eq he
  have hi : IntegrableOn F (region T) :=
    (hu.integrable_norm_pow (by decide)).congr (Eventually.of_forall ha)
  refine ⟨hi.integrable_of_forall_notMem_eq_zero hs,?_⟩
  rw [norm_L2_sq u he,← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  exact integral_congr_ae (Eventually.of_forall ha)

theorem evaluate_wide (p : Chart T x y) (hj : Joined P Q)
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    {u : V T} (h : Represents T (approx x y P Q) u) :
    mass u = wideMass P y (left x) + wideMass Q y (right x) ∧
    energy u = wideEnergy P y (left x) + wideEnergy Q y (right x) := by
  obtain ⟨a,D,hf,ha,hD⟩ := h.data
  have hF : Fields (approx x y P Q) a D := hf
  have hz (q) (hq : q ∉ region T) : a q = 0 ∧ D q = 0 :=
    hF.vanish (Eventually.of_forall fun n => notMem_tsupport_iff_eventuallyEq.mp
      fun he => hq (supported p hj n he))
  obtain ⟨hi,hm⟩ := norm_eq (T := T) ha (F := fun q => a q^2)
    (by intro q; simp) (fun q hq => by simp [(hz q hq).1])
  obtain ⟨hi',he⟩ := norm_eq (T := T) hD (F := fun q => ‖D q‖^2)
    (by intro q; simp) (fun q hq => by simp [(hz q hq).2])
  have hl := mul_pos (width_pos p.height) (lp p)
  have hr := mul_pos (width_pos p.height) (rp p)
  obtain ⟨s₁,s₂⟩ := sides p hj
  have hg := good_approx T x y hP hQ
  constructor
  · rw [mass,hm,split_integral x hl hr p.height hi,side_mass hg hF s₁ p.height,
      side_mass hg hF s₂ p.height]
  rw [energy,he,split_integral x hl hr p.height hi',
    side_energy hg hF s₁ p.height (by rw [abs_neg,abs_of_pos hl] : |-(width y*left x)| = width y*left x)
      (hP.differentiable (by simp)) (hP.continuous_deriv (by simp)),
    side_energy hg hF s₂ p.height (abs_of_pos hr) (hQ.differentiable (by simp))
      (hQ.continuous_deriv (by simp))]

theorem evaluate (p : Chart T x y) (hy : y ≤ 0.0262) (hj : Joined P Q)
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    {u : V T} (h : Represents T (approx x y P Q) u) :
    mass u = wingMass P y (left x) + wingMass Q y (right x) ∧
    energy u = wingEnergy P y (left x) + wingEnergy Q y (right x) := by
  simpa only [wideMass,wideEnergy,width,if_pos hy,wingMass,wingEnergy] using
    evaluate_wide p hj hP hQ h

theorem smooth_series (l : Terms) : ContDiff ℝ ∞ (series l) := by
  induction l with
  | nil => exact contDiff_const
  | cons z l ih =>
    obtain ⟨a,i⟩ := z
    simp only [show series ((a,i)::l) = fun x => a*x^i + series l x by ext; simp]
    exact (contDiff_const.mul (contDiff_id.pow _)).add ih

theorem smooth_trial (a : Pair) (u v : ℝ) : ContDiff ℝ ∞ (trial a u v) :=
  (contDiff_const.mul (smooth_series _)).add (contDiff_const.mul (smooth_series _))

theorem joined_trial {a : Patch} (ha : a ∈ pieces) (u v : ℝ) :
    Joined (trial a.left u v) (trial a.right u v) := by
  have hcheck : ∀ q ∈ pieces, joined q.left.f q.right.f = true ∧
      joined q.left.g q.right.g = true := by
    have he : pieces.all (fun q => joined q.left.f q.right.f && joined q.left.g q.right.g) =
        true := by decide +kernel
    simpa only [List.all_eq_true,Bool.and_eq_true] using he
  obtain ⟨_,_,e₁,d₁,t₁⟩ := joins (hcheck a ha).1
  obtain ⟨_,_,e₂,d₂,t₂⟩ := joins (hcheck a ha).2
  constructor
  · simp [trial_eval,blend,e₁,e₂]
  · simp [trial_eval,blend,d₁,d₂]
  simp only [trial_eval,blend,t₁,t₂]

def sequence (x y : ℝ) (a : Patch) (u v : ℝ) :=
  approx x y (trial a.left u v) (trial a.right u v)

theorem sequence_linear (x y : ℝ) (a : Patch) (u v : ℝ) :
    (fun n q => u*sequence x y a 1 0 n q + v*sequence x y a 0 1 n q) =
      sequence x y a u v := by
  funext n q
  simp only [sequence,approx,amplitude,Fibre.wave,Fibre.pack,Ritz.trial,blend]
  ring

theorem lift (p : Chart T x y) (hy : y ≤ 0.0262) {a : Patch} (ha : a ∈ pieces) :
    Lift T x y a := by
  have hg (u v : ℝ) : Good T (sequence x y a u v) :=
    good_approx T x y (smooth_trial _ _ _) (smooth_trial _ _ _)
  have hm (u v : ℝ) := (hg u v).realize (supported p (joined_trial ha u v))
  obtain ⟨f,hf⟩ := hm 1 0
  obtain ⟨g,hg'⟩ := hm 0 1
  let J : (ℝ × ℝ) →ₗ[ℝ] V T := {
    toFun z := z.1 • f + z.2 • g
    map_add' := by intro z w; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
    map_smul' := by intro c z; simp [smul_add,mul_smul] }
  refine ⟨J,?_⟩
  intro z
  have h := Represents.linear (hg 1 0) (hg 0 1) hf hg' z.1 z.2
  rw [sequence_linear] at h
  exact evaluate p hy (joined_trial ha z.1 z.2) (smooth_trial _ _ _) (smooth_trial _ _ _) h

theorem trials (p : Chart T x y) (hy : y ≤ 0.0262) : TrialInput T x y :=
  trial_input p hy (fun _ ha _ _ => lift p hy ha)

theorem second (p : Chart T x y) (hy : y ≤ 0.0262) :
    eigenvalue T 2 ≤ threshold y 21.1 :=
  upper p hy (trials p hy)

end TriangleSimplicity.Gluing
