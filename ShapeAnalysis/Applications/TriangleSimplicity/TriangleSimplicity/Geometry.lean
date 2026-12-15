import TriangleSimplicity.Spectrum
import ShapeAnalysis.Applications.ReferenceTriangle.SineSpectrum

/-! Longest-side coordinates and their transport to the physical Dirichlet problem. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM.Reference SpectralGeometry
namespace TriangleSimplicity

structure AtApex (T : Triangle) (x y : ℝ) : Prop where
  right : T.points 0 = point 1 0
  left : T.points 1 = point 0 0
  apex : T.points 2 = point x y

structure Chart (T : Triangle) (x y : ℝ) : Prop extends AtApex T x y where
  half : 1/2 ≤ x
  height : 0 < y
  disk : x^2 + y^2 ≤ 1
  puncture : x ≠ 1/2 ∨ y^2 ≠ 3/4

theorem Chart.lt_one {T x y} (h : Chart T x y) : x < 1 := by
  nlinarith [h.disk, h.height]

theorem norm_plane (v : Plane) : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]

theorem dist_pt (a b c d : ℝ) :
    dist (point a b) (point c d) ^ 2 = (a-c)^2 + (b-d)^2 := by
  rw [dist_eq_norm, norm_plane]
  rfl

/-- The inequality is Heron's polynomial for 16 times squared area,
compared to 4 times the fourth power of the base times the squared
height-to-base cutoff. The arguments are lengths in increasing order. -/
def ThinSides (a b c : ℝ) : Prop :=
  a ≤ b → b ≤ c →
    4*b^2*c^2 - (b^2+c^2-a^2)^2 ≤ 4*0.3247^2*c^4

/-- A scale-independent test with no preferred ordering of the vertices.
Repeated indices contribute only trivial inequalities. -/
def Thin (T : Triangle) : Prop := ∀ i j k : Fin 3,
  ThinSides (dist (T.points i) (T.points k)) (dist (T.points j) (T.points k))
    (dist (T.points i) (T.points j))

theorem ThinSides.scale {a b c r : ℝ} (h : ThinSides a b c) (hr : 0 < r) :
    ThinSides (r*a) (r*b) (r*c) := by
  intro hab hbc
  have he := h ((mul_le_mul_iff_right₀ hr).mp hab) ((mul_le_mul_iff_right₀ hr).mp hbc)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ r^4 by positivity)]

theorem Thin.reindex {T : Triangle} (h : Thin T) (σ : Equiv.Perm (Fin 3)) :
    Thin (T.reindex σ) :=
  fun i j k => h (σ.symm i) (σ.symm j) (σ.symm k)

theorem Thin.not_equilateral {T : Triangle} (h : Thin T) : ¬ T.Equilateral := by
  rintro ⟨r,he⟩
  have ha := he 0 2 (by decide)
  have hb := he 1 2 (by decide)
  have hc := he 0 1 (by decide)
  have hp : 0 < r := hc ▸ dist_pos.mpr (T.independent.injective.ne (by decide : (0:Fin 3) ≠ 1))
  have H := h 0 1 2
  rw [ha,hb,hc] at H
  linarith only [H le_rfl le_rfl,show 0 < r^4 by positivity]

theorem Thin.height {T x y} (h : Thin T) (p : Chart T x y) : y ≤ 0.3247 := by
  have h₁ : dist (T.points 0) (T.points 2) ≤ dist (T.points 1) (T.points 2) := by
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [p.right,p.left,p.apex,dist_pt,dist_pt]
    linarith [p.half]
  have h₂ : dist (T.points 1) (T.points 2) ≤ dist (T.points 0) (T.points 1) := by
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [p.right,p.left,p.apex,dist_pt,dist_pt]
    linarith [p.disk]
  have he := h 0 1 2 h₁ h₂
  rw [p.right,p.left,p.apex,show (4:ℕ) = 2*2 by decide, pow_mul, dist_pt,dist_pt,dist_pt] at he
  nlinarith [p.height]

private def side (T : Triangle) (i j : Fin 3) := dist (T.points i) (T.points j)

private theorem ordered (T : Triangle) : ∃ U : Triangle,
    (Gaps U ↔ Gaps T) ∧ (U.Equilateral ↔ T.Equilateral) ∧
    side U 0 2 ≤ side U 1 2 ∧ side U 1 2 ≤ side U 0 1 ∧ (Thin T → Thin U) := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Equiv.Perm (Fin 3) => side (T.reindex σ) 0 1) Finset.univ_nonempty
  let V := T.reindex σ
  have h₀ : side V 0 2 ≤ side V 0 1 := by
    exact hσ (σ.trans (Equiv.swap 1 2)) (Finset.mem_univ _)
  have h₁ : side V 1 2 ≤ side V 0 1 := by
    unfold side
    rw [dist_comm]
    exact hσ (σ.trans (Equiv.swap 0 2)) (Finset.mem_univ _)
  rcases le_total (side V 0 2) (side V 1 2) with ha|ha
  · exact ⟨V, gaps_reindex T σ, Affine.Simplex.equilateral_reindex_iff σ, ha, h₁,fun h => h.reindex σ⟩
  · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    refine ⟨V.reindex τ, (gaps_reindex V τ).trans (gaps_reindex T σ),
      (Affine.Simplex.equilateral_reindex_iff τ).trans
        (Affine.Simplex.equilateral_reindex_iff σ), ha, ?_,fun h => (h.reindex σ).reindex τ⟩
    change side V 0 2 ≤ dist (V.points 1) (V.points 0)
    rwa [dist_comm]

private def axes (v : Plane) (s : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun u := point (v 0 * u 0 + v 1 * u 1) (s * (v 0 * u 1 - v 1 * u 0))
  map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring

private theorem axes_norm (v : Plane) (s : ℝ) (hs : s^2 = 1) (u : Plane) :
    ‖axes v s u‖ = ‖v‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_plane, mul_pow, norm_plane, norm_plane]
  simp only [axes, LinearMap.coe_mk, AddHom.coe_mk, point_zero, point_one, mul_pow, hs]
  ring

private theorem place (U : Triangle) (h₀ : side U 0 2 ≤ side U 1 2)
    (h₁ : side U 1 2 ≤ side U 0 1) (hne : ¬ U.Equilateral) :
    ∃ T x y, Chart T x y ∧ (Gaps T → Gaps U) ∧ (Thin U → Thin T) := by
  let A := U.points 1
  let v := U.points 0 - A
  let w := U.points 2 - A
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (U.independent.injective.ne (by decide)))
  let s : ℝ := if 0 ≤ v 0 * w 1 - v 1 * w 0 then 1 else -1
  have hs : s^2 = 1 := by unfold s; split <;> norm_num
  have hn := axes_norm v s hs
  have inj : Function.Injective (axes v s) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have H := hn u
    rw [hu, norm_zero] at H
    exact norm_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left hv.ne')
  let L := (LinearEquiv.ofInjectiveEndo _ inj).toContinuousLinearEquiv.toContinuousAffineEquiv
  let c := (‖v‖^2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let e := ((ContinuousAffineEquiv.constVAdd ℝ Plane (-A)).trans L).trans (dilation c hc)
  let T := transform U e
  have ev (z : Plane) : e z = c • axes v s (z - A) := by
    rw [sub_eq_neg_add]
    rfl
  have hm (z : Plane) : ‖e.toAffineEquiv.linear z‖ = c * ‖v‖ * ‖z‖ := by
    change ‖c • axes v s z‖ = _
    rw [norm_smul, Real.norm_of_nonneg hc.le, hn, mul_assoc]
  have hd (i j : Fin 3) : side T i j = c * ‖v‖ * side U i j := by
    unfold side
    change dist (e (U.points i)) (e (U.points j)) = _
    rw [dist_eq_norm, dist_eq_norm]
    rw [ev,ev, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hc.le, hn, mul_assoc]
  have hright : T.points 0 = point 1 0 := by
    change e (U.points 0) = _
    rw [ev]
    change c • axes v s v = _
    ext i
    fin_cases i
    · change (‖v‖^2)⁻¹ * (v 0 * v 0 + v 1 * v 1) = 1
      rw [← sq, ← sq, ← norm_plane, inv_mul_cancel₀ (by positivity)]
    · change c * (s * (v 0 * v 1 - v 1 * v 0)) = 0
      ring
  have hleft : T.points 1 = point 0 0 := by
    change e A = _
    rw [ev, sub_self, map_zero, smul_zero]
    ext i; fin_cases i <;> rfl
  let x := T.points 2 0
  let y := T.points 2 1
  have ht : T.points 2 = point x y := by ext i; fin_cases i <;> rfl
  have hy : 0 ≤ y := by
    change 0 ≤ e (U.points 2) 1
    rw [ev]
    change 0 ≤ c * (s * (v 0 * w 1 - v 1 * w 0))
    apply mul_nonneg hc.le
    unfold s; split <;> linarith
  have hpos : 0 < y := by
    refine hy.lt_of_ne fun h => (affineIndependent_iff_not_collinear.mp T.independent) ?_
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨0,point 1 0,?_⟩
    rintro _ ⟨i,rfl⟩
    refine ⟨T.points i 0, ?_⟩
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [hright, hleft, ht, ← h]
  have hp := mul_pos hc hv
  have a : side T 0 2 ^ 2 ≤ side T 1 2 ^ 2 := by
    rw [hd, hd]
    exact pow_le_pow_left₀ (mul_nonneg hp.le dist_nonneg) (mul_le_mul_of_nonneg_left h₀ hp.le) _
  have b : side T 1 2 ^ 2 ≤ side T 0 1 ^ 2 := by
    rw [hd, hd]
    exact pow_le_pow_left₀ (mul_nonneg hp.le dist_nonneg) (mul_le_mul_of_nonneg_left h₁ hp.le) _
  simp only [side, hright, hleft, ht, dist_pt] at a b
  have keep (hu : Thin U) : Thin T := by
    intro i j k
    change ThinSides (side T i k) (side T j k) (side T i j)
    rw [hd,hd,hd]
    exact (hu i j k).scale hp
  refine ⟨T,x,y,⟨⟨hright,hleft,ht⟩,by linarith,hpos,by linarith,?_⟩,
    gaps_of_proportional (sq_pos_of_pos hp) (fun k =>
      SpecGeo.level_similarity (domain T) (domain U) e (region_transform U e).symm hp hm k),keep⟩
  by_contra! h
  apply hne
  refine ⟨(c * ‖v‖)⁻¹, fun i j hij => ?_⟩
  have he : side T i j ^ 2 = 1 ^ 2 := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | simp [side, hright, hleft, ht, dist_pt] <;> nlinarith only [h.1,h.2,congrArg (fun z : ℝ => z^2) h.1]
  have he' := (sq_eq_sq₀ (show 0 ≤ side T i j from dist_nonneg) zero_le_one).mp he
  rw [hd] at he'
  exact (eq_inv_of_mul_eq_one_right he')

theorem normalize_with_height (T : Triangle) (h : ¬ T.Equilateral) :
    ∃ U x y, Chart U x y ∧ (Gaps U → Gaps T) ∧ (Thin T → y ≤ 0.3247) := by
  obtain ⟨V,hV,he,ha,hb,h₁⟩ := ordered T
  obtain ⟨U,x,y,hc,hg,h₂⟩ := place V ha hb (mt he.mp h)
  exact ⟨U,x,y,hc,hV.mp ∘ hg,fun ht => (h₂ (h₁ ht)).height hc⟩

theorem normalize_apex (T : Triangle) (h : ¬ T.Equilateral) :
    ∃ U x y, Chart U x y ∧ (Gaps U → Gaps T) := by
  obtain ⟨U,x,y,p,hg,_⟩ := normalize_with_height T h
  exact ⟨U,x,y,p,hg⟩

end TriangleSimplicity
