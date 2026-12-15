import ShapeAnalysis.Schrodinger.WaterData
import Intval2Lean.Interval

/-! Perturbation test at a fixed grid. No bound on the electronic
discretization or many-body truncation error is presumed. -/

noncomputable section
open Set Intval2Lean
namespace ShapeAnalysis.Schrodinger.Water.Fit
open Stencil

/-- Perturb each energy independently by up to 0.1 microhartree. -/
structure Nearby (s : Stencil) : Prop where
  radius : s.r = augmented.r
  center : s.t = augmented.t
  stepR : s.a = augmented.a
  stepT : s.b = augmented.b
  e : |s.e - augmented.e| ≤ 100000
  xp : |s.xp - augmented.xp| ≤ 100000
  xm : |s.xm - augmented.xm| ≤ 100000
  yp : |s.yp - augmented.yp| ≤ 100000
  ym : |s.ym - augmented.ym| ≤ 100000
  pp : |s.pp - augmented.pp| ≤ 100000
  pm : |s.pm - augmented.pm| ≤ 100000
  mp : |s.mp - augmented.mp| ≤ 100000
  mm : |s.mm - augmented.mm| ≤ 100000
  split : |s.split - augmented.split| ≤ 100000

theorem stable {s : Stencil} (h : Nearby s) :
    s.Positive ∧ s.θ s.Y ∈ Ioo 104.16 104.48 := by
  obtain ⟨_,ht,_,hb,he,hxp,hxm,hyp,hym,hpp,hpm,hmp,hmm,hz⟩ := h
  simp only [abs_le,augmented] at *
  have hA : (Box.mk 1732000 2133000).Holds s.A := by
    norm_num [Box.Holds,A]
    constructor <;> linarith only [he,hxp,hxm]
  have hB : (Box.mk 1347000 1748000).Holds s.B := by
    norm_num [Box.Holds,B]
    constructor <;> linarith only [he,hyp,hym]
  have hC : (Box.mk 422000 623000).Holds s.C := by
    norm_num [Box.Holds,C]
    constructor <;> linarith only [hpp,hpm,hmp,hmm]
  have hD : (Box.mk (-10549000) (-10348000)).Holds s.D := by
    norm_num [Box.Holds,D]
    constructor <;> linarith only [hxp,hxm]
  have hE : (Box.mk (-5005000) (-4804000)).Holds s.E := by
    norm_num [Box.Holds,E]
    constructor <;> linarith only [hyp,hym]
  have hF : 0 < s.F := by unfold F; linarith only [he,hz]
  have ab : (Box.mk 2333004000000 3728484000000).Holds (s.A*s.B) :=
    Box.holds_mul hA hB (by decide +kernel)
  have cc : (Box.mk 178084000000 388129000000).Holds (s.C*s.C) :=
    Box.holds_mul hC hC (by decide +kernel)
  have cd : (Box.mk (-6572027000000) (-4366856000000)).Holds (s.C*s.D) :=
    Box.holds_mul hC hD (by decide +kernel)
  have ae : (Box.mk (-10675665000000) (-8320528000000)).Holds (s.A*s.E) :=
    Box.holds_mul hA hE (by decide +kernel)
  norm_num [Box.Holds] at ab cc cd ae hA
  have hd : 0 < s.det := by unfold det; linarith only [ab,cc]
  have hy : s.Y ∈ Ioo 0.64 1.92 := by
    rw [Y,mem_Ioo,lt_div_iff₀ hd,div_lt_iff₀ hd]
    unfold det
    constructor <;> linarith only [ab,cc,cd,ae]
  refine ⟨⟨by linarith only [hA],hd,hF⟩,?_⟩
  rw [θ,ht,hb,mem_Ioo]
  constructor <;> linarith only [hy.1,hy.2]

end ShapeAnalysis.Schrodinger.Water.Fit
