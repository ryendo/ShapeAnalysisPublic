import ShapeAnalysis.Schrodinger.WaterGap
import ShapeAnalysis.Schrodinger.Cells

/-! Exclusion by radial intervals. A pair of electronic estimates applies
to every common length in the interval and every normalized shape covered
at both endpoints. The trial bound is compared in hartree. -/

noncomputable section
open Set
namespace ShapeAnalysis.Schrodinger.Water

/-- Supply a cell lower bound from the trial, complement and residual.
The finite matrix check is contained in C.estimate and C.check. -/
theorem Cell.of_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : Cell) (hx : c.sample ∈ shapes) (P : Realization c.sample E)
    (v : {w : Wave 10 // Trial spin w}) {μ κ η δ : ℝ} {n : ℕ}
    (ha : energy (system c.sample) v.val = μ) (hk : 0 < κ)
    (C : P.Complement (P.embed v) μ κ n) (hr : ‖P.residual (P.embed v) μ‖ ≤ η)
    (hd : η^2 ≤ δ*κ)
    (hl : (c.lower : ℝ) ≤ μ - δ - (system c.sample).repulsion + 1000) : c.SampleBound := by
  obtain ⟨he,_⟩ := P.enclosure hx v ha hk C hr hd
  refine ⟨hx,?_⟩
  intro u hu
  linarith only [hl,he,BO.upper _ (value_spec hx) hu]

structure Segment where
  a : ℚ
  b : ℚ
  left : Cell
  right : Cell
  L : ℚ
  U : ℚ

namespace Segment

abbrev Check (p : Segment) (K : ℚ) :=
  0 < p.a ∧ p.a < p.b ∧ 0 ≤ K ∧
  K*(p.b-p.a)^2/4 ≤ p.a^2*(p.L+K) ∧ K*(p.b-p.a)^2/4 ≤ p.b^2*(p.U+K) ∧
  p.left.Check p.L ∧ p.right.Check p.U

def Covers (p : Segment) (q : Space) (r : ℝ) :=
  r ∈ Icc (p.a:ℝ) (p.b:ℝ) ∧ p.left.Contains (scale p.a q) ∧ p.right.Contains (scale p.b q)

theorem exclude {p : Segment} {K : ℚ} (hc : p.Check K)
    (hl : p.left.SampleBound) (hu : p.right.SampleBound)
    {q : Space} (hq : q ∈ shapes) {r : ℝ} (hr : p.Covers q r) :
    -(K:ℝ) < value (scale r q) := by
  obtain ⟨ha,hb,hk,ha',hb',cl,cu⟩ := hc
  have haR : 0 < (p.a:ℝ) := by exact_mod_cast ha
  have hbR : (p.a:ℝ) < p.b := by exact_mod_cast hb
  have huR := haR.trans hbR
  have h1 := Cell.exclude cl hl (scale_valid haR hq) hr.2.1
  have h2 := Cell.exclude cu hu (scale_valid huR hq) hr.2.2
  apply scale_interval hq haR hbR (by exact_mod_cast hk) hr.1
  · exact lt_of_le_of_lt (by exact_mod_cast ha')
      (mul_lt_mul_of_pos_left (add_lt_add_left h1 (K:ℝ)) (sq_pos_of_pos haR))
  · exact lt_of_le_of_lt (by exact_mod_cast hb')
      (mul_lt_mul_of_pos_left (add_lt_add_left h2 (K:ℝ)) (sq_pos_of_pos huR))

end Segment

/-- One finite family of two-endpoint tests, a tail comparison and an
actual ten-electron trial. Samples need lower bounds for the continuum. -/
theorem angle_from_segments {N : ℕ} {c : Space} {K : ℚ} {B : ℝ}
    (hc : c ∈ shapes) (upper : ∃ v, Trial spin v ∧ energy (system c) v ≤ -(K:ℝ))
    (p : Fin N → Segment)
    (ok : ∀ i, (p i).Check K)
    (bounds : ∀ i, (p i).left.SampleBound ∧ (p i).right.SampleBound)
    (cover : ∀ q ∈ sectionShapes, q 2 ∉ Ioo 104 105 → ∀ r ∈ Ioc 0 B,
      scale r q ∈ separated (-(K:ℝ)) → ∃ i, (p i).Covers q r)
    (tail : ∀ q ∈ sectionShapes, ∀ r > B, 0 < r → -(K:ℝ) < value (scale r q)) :
    (∃ x ∈ shapes, surface x (value x) ∧ IsMinOn value shapes x) ∧
      ∀ x ∈ shapes, IsMinOn value shapes x → bondAngle x ∈ Ioo 104 105 := by
  obtain ⟨v,hv,he⟩ := upper
  have htop := (BO.upper _ (value_spec hc) hv).trans he
  have h (x : Space) (hx : x ∈ shapes) (hi : value x ≤ value c) :
      (x 0 ≤ B ∧ x 1 ≤ B) ∧ bondAngle x ∈ Ioo 104 105 := by
    obtain ⟨q,hq,r,hr,hy,ha,hm⟩ := normalize_shape hx
    have hl := hy.trans_le (hi.trans htop)
    have hb : r ≤ B := le_of_not_gt fun h' => hl.not_gt (tail q hq r h' hr)
    refine ⟨max_le_iff.mp (hm.symm.trans_le hb),?_⟩
    rw [← ha]
    by_contra hout
    obtain ⟨i,hp⟩ := cover q hq hout r ⟨hr,hb⟩
      (sublevel_separated (scale_valid hr hq.1) hl)
    exact hl.not_gt (Segment.exclude (ok i) (bounds i).1 (bounds i).2 hq.1 hp)
  exact ⟨minimum_of_confinement (B := B) hc (fun x hx hi => (h x hx hi).1),
    fun x hx hm => (h x hx (hm hc)).2⟩

end ShapeAnalysis.Schrodinger.Water
