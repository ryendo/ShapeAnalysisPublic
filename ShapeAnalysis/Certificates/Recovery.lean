import ShapeAnalysis.Certificates.RatioCondition
import ShapeAnalysis.Inverse.ScaledStability
import ShapeAnalysis.Inverse.RatioBoxes

/-! Rational tests for the parameter radius and both observation radii. -/
open Set Intval2Lean
namespace ShapeAnalysis.Triangle

/-- A rounded observation interval lies in the exact recovery range for
every possible center in the certified enclosure. -/
theorem dist_of_rounded (B : Box) (c ε δ : ℚ) {w x : ℝ} (hx : B.Holds x)
    (h : c+ε-B.lo ≤ δ ∧ B.hi-(c-ε) ≤ δ) (hw : dist w (c:ℝ) ≤ (ε:ℝ)) :
    dist w x ≤ (δ:ℝ) := by
  have h₁ : (c:ℝ)+ε-B.lo ≤ δ := by exact_mod_cast h.1
  have h₂ : (B.hi:ℝ)-(c-ε) ≤ δ := by exact_mod_cast h.2
  rw [Real.dist_eq,abs_le] at hw ⊢
  constructor <;> linarith only [hw.1,hw.2,hx.1,hx.2,h₁,h₂]

/-- An isolating window and a relative gap valid throughout the doubled ball. -/
structure WindowTest where
  left : ℚ
  right : ℚ
  gap : ℚ

def WindowTest.Valid (w : WindowTest) (r C p l u q : ℚ) : Prop :=
  let a := w.left
  let b := w.right
  let κ := w.gap
  0 < r ∧ 2*r < 1 ∧ 12*((1-2*r)⁻¹*(3*r)) ≤ κ ∧ 0 < κ ∧ κ ≤ 1 ∧
    p/(1-2*r)^2 ≤ a ∧ a < l/(1+2*r)^2 ∧ u/(1-2*r)^2 < b ∧ b < q/(1+2*r)^2 ∧
    (1+κ)*a ≤ (1-κ)*(l/(1+2*r)^2) ∧ (1+κ)*(u/(1-2*r)^2) ≤ (1-κ)*b ∧
    (8+72/κ)*((1-2*r)⁻¹)^4 ≤ C

instance (w : WindowTest) (r C p l u q : ℚ) : Decidable (w.Valid r C p l u q) := by
  unfold WindowTest.Valid
  infer_instance

variable {T : Triangle}

theorem WindowTest.estimate (n : ℕ) (w : WindowTest) (r C p l u q : ℚ)
    (hp : ∀ h : 0 < n, T.eigenvalue ⟨n,h⟩ ≤ (p:ℝ))
    (hk : T.eigenvalue ⟨n+1,by omega⟩ ∈ Ioo (l:ℝ) (u:ℝ))
    (hn : (q:ℝ) ≤ T.eigenvalue ⟨n+2,by omega⟩)
    (h : w.Valid r C p l u q) :
    T.LevelEstimate ⟨n+1,by omega⟩ r C := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := h
  have hw : T.ChartGap ⟨n+1,Nat.succ_pos _⟩ r w.left w.right w.gap := by
    apply chartGap_of_bounds n hp (show T.eigenvalue ⟨n+1,Nat.succ_pos _⟩ ∈
      Icc (l:ℝ) (u:ℝ) from ⟨hk.1.le,hk.2.le⟩) hn
    norm_cast
  exact LevelEstimate.of_gap hw (by exact_mod_cast h₁₂)

/-- The level constants apply to the first rank and to both higher ranks,
respectively. The inverse norm concerns the logarithms of the ratios.
The margin is a lower Lipschitz bound for the original ratios. -/
structure RecoveryTest where
  radius : ℚ
  first : ℚ
  higher : ℚ
  inverse : ℚ
  margin : ℚ

namespace RecoveryTest
variable (P : RecoveryTest)

def Valid (B : RatioBox) : Prop :=
  let r := P.radius
  let δ := 3*r
  let t := 7*r
  let m := 1/(2*P.inverse)
  0 ≤ δ ∧ δ < 1 ∧ 0 ≤ t ∧ 2*δ ≤ t*(1-δ) ∧ 2*r+P.first*r^2 ≤ δ ∧
    2*r+P.higher*r^2 ≤ δ ∧
    5*P.higher*r+(1+t)*(5*P.first*r)+2*δ+2*(δ+t) ≤ m*(1-δ) ∧
    0 < P.inverse ∧ 0 < m ∧ m+m ≤ P.inverse⁻¹ ∧
    0 < B.second.lo ∧ B.second.lo ≤ B.third.lo ∧ 0 < P.margin ∧ P.margin ≤ B.second.lo*m

instance (B : RatioBox) : Decidable (P.Valid B) := by
  unfold Valid
  infer_instance

theorem checked {p q s : Reading} {B : RatioBox} {J : Box}
    (hp : p.Holds T 1) (hq : q.Holds T 2) (hs : s.Holds T 3)
    (hd : J.Holds T.logRatioDet) (hb : B.Holds T.ratios)
    (h₁ : T.LevelEstimate 1 P.radius P.first)
    (h₂ : T.LevelEstimate 2 P.radius P.higher)
    (h₃ : T.LevelEstimate 3 P.radius P.higher)
    (hi : Reading.InverseOK p q s J P.inverse) (h : P.Valid B) :
    RecoveryOn T.ratioMap P.radius P.margin := by
  obtain ⟨ha,hb',hc,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩ := h
  let m := 1/(2*P.inverse)
  have hr : RecoveryOn T.normalizedRatios P.radius (m:ℝ) := by
    apply normalized_recovery (δ := ((3*P.radius:ℚ):ℝ)) (t := ((7*P.radius:ℚ):ℝ))
      (ε := (m:ℝ)) h₁ h₂ h₃ (Reading.inverse_norm hp hq hs hd hi)
    norm_cast
    exact ⟨ha,hb',hc,h₄,h₅,h₆,h₇,h₈,h₉,le_of_lt h₉,h₁₀⟩
  exact ratio_recovery hr (by exact_mod_cast h₁₁ : 0 < (B.second.lo:ℝ)) hb.1.1
    (le_trans (by exact_mod_cast h₁₂) hb.2.1) (by exact_mod_cast h₁₃) (by exact_mod_cast h₁₄)

theorem three {B : RatioBox} {l δ : ℚ} (h : RecoveryOn T.ratioMap P.radius P.margin)
    (hb : B.Holds T.ratios) (hl : (l:ℝ) ≤ T.eigenvalue 1)
    (he : B.second.hi ≤ B.third.hi ∧ 0 < l-δ ∧
      (1+B.third.hi)*δ ≤ P.margin*P.radius*(l-δ))
    {w : ℝ × ℝ × ℝ} (hw : dist w T.firstThree ≤ (δ:ℝ)) :
    ∃! p : Plane × Set.Ioi (0 : ℝ), ‖p.1‖ ≤ (P.radius:ℝ) ∧ (T.scaledVary p).firstThree = w :=
  solve_three h hl (le_trans hb.1.2 (by exact_mod_cast he.1)) hb.2.2
    (by exact_mod_cast he.2.1) (by exact_mod_cast he.2.2) hw

theorem stability_three {B : RatioBox} {l u : ℚ} (δ s A Z K : ℚ)
    (h : RecoveryOn T.ratioMap P.radius P.margin)
    (hc : T.LevelEstimate 1 P.radius P.first) (hb : B.Holds T.ratios)
    (h₁ : T.eigenvalue 1 ∈ Ioo (l:ℝ) (u:ℝ))
    (he : B.second.hi ≤ B.third.hi ∧ 0 < l-δ ∧
      (1+B.third.hi)*δ ≤ P.margin*P.radius*(l-δ) ∧
      2*P.radius+P.first*P.radius^2 ≤ 3*P.radius ∧ 3*P.radius ≤ 1 ∧
      0 < s ∧ 0 ≤ A ∧ s^2*(u+δ) ≤ l*(1-3*P.radius) ∧ u*(1+3*P.radius) ≤ A*(l-δ) ∧
      0 ≤ Z ∧ 1+(B.third.hi+P.margin*P.radius) ≤ P.margin*Z*(l-δ) ∧ Z ≤ K ∧
      u*(2+5*P.first*P.radius)*Z+A ≤ 2*s*(l-δ)*K)
    {x y : Parameters} (hx : ‖x.1‖ ≤ (P.radius:ℝ)) (hy : ‖y.1‖ ≤ (P.radius:ℝ))
    (hw : dist (T.scaledVary x).firstThree T.firstThree ≤ (δ:ℝ))
    (hv : dist (T.scaledVary y).firstThree T.firstThree ≤ (δ:ℝ)) :
    dist x y ≤ (K:ℝ) * dist (T.scaledVary x).firstThree (T.scaledVary y).firstThree := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,e₁₀,e₁₁,e₁₂,e₁₃⟩ := he
  apply stable_three (s := (s:ℝ)) (P := (A:ℝ)) (Z := (Z:ℝ)) h hc h₁.1.le h₁.2.le
    (le_trans hb.1.2 (by exact_mod_cast e₁)) hb.2.2 _ _ _ _ _ _ _ _ _ _ _ _ hx hy hw hv
  all_goals norm_cast

end RecoveryTest
end ShapeAnalysis.Triangle
