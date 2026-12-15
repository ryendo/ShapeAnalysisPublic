import ShapeAnalysis.Schrodinger.WaterForceForms

/-! Control the response of an arbitrary trial by one reference state
without a derivative in operator norm. -/
noncomputable section
open Filter Set ShapeAnalysis.Schrodinger.Dilation
open scoped Topology
namespace ShapeAnalysis.Schrodinger.Water.Realization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : Space} {P : Realization x E} {K : ℝ}

def difference (u v : State) (t : ℝ) (x : Space) :=
  electronicPart x u - t^2 * electronicPart x v

theorem KineticBound.difference_bound (hk : P.KineticBound K)
    {r s : ℝ} (hr : P.Carries (stretchOH x r)) (hs : P.Carries (stretchOH x s))
    (u v : State) (t : ℝ) :
    |difference u v t (stretchOH x r) - difference u v t (stretchOH x s)| ≤
      |r-s| * (K * ‖P.embed u - t • P.embed v‖ * ‖P.embed u + t • P.embed v‖) := by
  obtain ⟨A,ha,ea⟩ := hr
  obtain ⟨B,hb,eb⟩ := hs
  let C := A - B
  have hc (z w) : C z w = C w z := by
    simp only [C,sub_apply]
    rw [ha z w,hb z w]
  have hd (w : State) : |C (P.embed w) (P.embed w)| ≤ |r-s| * K * ‖P.embed w‖^2 := by
    simp only [C,sub_apply,ea,eb,mul_assoc]
    exact (electronic_part_move x w r s).trans
      (mul_le_mul_of_nonneg_left (hk.2 w) (abs_nonneg _))
  have he : difference u v t (stretchOH x r) - difference u v t (stretchOH x s) =
      C (P.embed u - t • P.embed v) (P.embed u + t • P.embed v) := by
    simp only [map_add,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hc (P.embed v) (P.embed u)]
    simp only [difference,C,sub_apply,ea,eb]
    ring
  rw [he]
  exact (off_diagonal C hc (P.extend_diagonal C _ hd) _ _).trans_eq (by ring)

theorem KineticBound.response_bound (hk : P.KineticBound K)
    {r : ℝ} (hr : stretchOH x r ∈ shapes)
    (hm : ∀ᶠ s in 𝓝 r, P.Carries (stretchOH x s)) (u v : State) (t : ℝ) :
    |response (stretchOH x r) u.val + 8 - t^2 * (response (stretchOH x r) v.val + 8)| ≤
      r^2 * (K * ‖P.embed u - t • P.embed v‖ * ‖P.embed u + t • P.embed v‖) := by
  let F := fun s => difference u v t (stretchOH x s)
  let a := response (stretchOH x r) u.val + 8
  let b := response (stretchOH x r) v.val + 8
  have hf : HasDerivAt F ((a - t^2 * b)/r^2) r := by
    rw [sub_div,mul_div_assoc]
    exact (electronic_part_deriv hr u).sub ((electronic_part_deriv hr v).const_mul (t^2))
  have hp : 0 < r := hr.2.1
  rw [mul_comm (r^2),← div_le_iff₀ (sq_pos_of_pos hp),← abs_of_pos (sq_pos_of_pos hp),← abs_div]
  apply le_of_tendsto hf.tendsto_slope_zero.abs
  have ht : Tendsto (fun h => r+h) (𝓝[≠] 0) (𝓝 r) := by
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := r)).add h0
  filter_upwards [self_mem_nhdsWithin,ht.eventually hm] with h hh hc
  have hv : 0 < |h| := abs_pos.mpr hh
  simp only [smul_eq_mul,abs_mul,abs_inv]
  rw [inv_mul_le_iff₀ hv]
  have he := hk.difference_bound hc hm.self_of_nhds u v t
  rwa [add_sub_cancel_left] at he

end ShapeAnalysis.Schrodinger.Water.Realization
