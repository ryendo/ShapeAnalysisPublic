import TriangleSimplicity.Approx
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff
namespace TriangleSimplicity.Gluing
open Collapse
variable {T : Triangle} {f : Family}

/-- The approximation needs to preserve the germ separately at each
point. Nothing is assumed about continuity of the resulting slope. -/
structure Represents (T : Triangle) (f : Family) (u : V T) : Prop where
  data : ∃ (a : Plane → ℝ) (D : Plane → Plane →L[ℝ] ℝ),
    (∀ q g, Stable f q g → a q = g q ∧ D q = fderiv ℝ g q) ∧
    (⇑(valueZero (domain T) u) =ᵐ[(domain T).measure] a) ∧
    (⇑(gradZero (domain T) u) =ᵐ[(domain T).measure] fun q =>
      (InnerProductSpace.toDual ℝ Plane).symm (D q))

theorem Good.realize (h : Good T f) (hs : ∀ n, tsupport (f n) ⊆ region T) :
    ∃ u : V T, Represents T f u := by
  let Ω := domain T
  let φ : ℕ → Test Ω := fun n => {
    toFun := f n
    contDiff' := h.smooth n
    tsupport_subset' := hs n
    hasCompactSupport' := Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_tsupport _,(region_bounded T).subset (hs n)⟩ }
  choose g hg using h.fixed
  let a := fun q => g q q
  let D := fun q => fderiv ℝ (g q) q
  let R := (InnerProductSpace.toDual ℝ Plane).symm
  obtain ⟨C,_,hc⟩ := h.bound
  have hb (n) : ∀ᵐ q ∂Ω.measure, ‖φ n q‖ ≤ C :=
    (ae_inside Ω).mono fun q hq => (hc n q hq).1
  have ht (q) : Tendsto (fun n => φ n q) atTop (𝓝 (a q)) :=
    tendsto_const_nhds.congr' ((hg q).mono fun n hn => hn.self_of_nhds.symm)
  obtain ⟨v,hv,tv⟩ := bounded_limit (fun n => valTest Ω (φ n))
    (fun _ => valTest_ae Ω _) hb (Eventually.of_forall ht)
  have hb' (n) : ∀ᵐ q ∂Ω.measure, ‖R (fderiv ℝ (φ n) q)‖ ≤ C := by
    filter_upwards [ae_inside Ω] with q hq
    rw [R.norm_map]
    exact (hc n q hq).2
  have ht' (q) : Tendsto (fun n => R (fderiv ℝ (φ n) q)) atTop (𝓝 (R (D q))) :=
    tendsto_const_nhds.congr' ((hg q).mono fun n hn => congrArg R hn.fderiv_eq.symm)
  obtain ⟨w,hw,tw⟩ := bounded_limit (fun n => gradTest Ω (φ n))
    (fun _ => Tent.grad_ae _) hb' (Eventually.of_forall ht')
  obtain ⟨u,hu,hw'⟩ := graph_limit φ hv hw tv tw
  refine ⟨u,⟨a,D,?_,hu,hw'⟩⟩
  intro q G hG
  obtain ⟨_,hg',hG'⟩ := ((hg q).and hG).exists
  have he := hg'.symm.trans hG'
  exact ⟨he.self_of_nhds,he.fderiv_eq⟩

theorem Represents.linear {g : Family} {u v : V T} (hf : Good T f) (hg : Good T g)
    (hu : Represents T f u) (hv : Represents T g v) (a b : ℝ) :
    Represents T (fun n q => a*f n q + b*g n q) (a • u + b • v) := by
  obtain ⟨F,D,hF,h₁,h₂⟩ := hu.data
  obtain ⟨G,E,hG,h₃,h₄⟩ := hv.data
  refine ⟨fun q => a*F q + b*G q,fun q => a • D q + b • E q,?_,?_,?_⟩
  · intro q k hk
    obtain ⟨F',hf'⟩ := hf.fixed q
    obtain ⟨G',hg'⟩ := hg.fixed q
    obtain ⟨n,hn,hm,hl⟩ := (hf'.and (hg'.and hk)).exists
    dsimp only
    rw [(hF _ _ hf').1,(hG _ _ hg').1,(hF _ _ hf').2,(hG _ _ hg').2,
      ← hn.self_of_nhds,← hm.self_of_nhds,← hn.fderiv_eq,← hm.fderiv_eq,
      ← hl.self_of_nhds,← hl.fderiv_eq]
    exact ⟨rfl,(((hf.df n q).const_smul a).add ((hg.df n q).const_smul b)).fderiv.symm⟩
  · rw [map_add,map_smul,map_smul]
    filter_upwards [h₁,h₃,Lp.coeFn_add (a • valueZero (domain T) u) (b • valueZero (domain T) v),
      Lp.coeFn_smul a (valueZero (domain T) u),Lp.coeFn_smul b (valueZero (domain T) v)]
      with q ha hb hc hd he
    rw [hc,Pi.add_apply,hd,he,Pi.smul_apply,Pi.smul_apply,ha,hb]; rfl
  · rw [map_add,map_smul,map_smul]
    filter_upwards [h₂,h₄,Lp.coeFn_add (a • gradZero (domain T) u) (b • gradZero (domain T) v),
      Lp.coeFn_smul a (gradZero (domain T) u),Lp.coeFn_smul b (gradZero (domain T) v)]
      with q ha hb hc hd he
    rw [hc,Pi.add_apply,hd,he,Pi.smul_apply,Pi.smul_apply,ha,hb,map_add,map_smul,map_smul]

end TriangleSimplicity.Gluing
