module

public import Gasull3.Upper.Family

/-! # Limits at `t = 0`; the functions `H` and `Δ` -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper

/-- `P = √2 Z(0, T)`. -/
theorem PP_eq {V Z : ℝ × ℝ → ℝ} {T : ℝ} (hZ : ZeroChart V Z T) :
    ∀ᶠ r in 𝓝 T, PP V r = √2 * Z (0, r) := by
  filter_upwards [(tendsto_vert T).eventually hZ.2.2.eventually_nhds,
    (tendsto_vert T).eventually hZ.1.ev] with r h1 h2
  refine Tendsto.limUnder_eq (tend_zero ?_)
  have h3 := (h2.line).const_mul √2
  refine h3.congr' ?_
  filter_upwards [(tendsto_line r).eventually h1, self_mem_nhdsWithin] with x hx hx0
  have hx0 : 0 < x := hx0
  rw [hx hx0, Real.sqrt_div (by positivity), Real.sqrt_sq hx0.le]
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  field_simp

namespace Family

variable {D B f A : ℝ} {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ} {T t : ℝ}

/-- The chart of `Y` at `t = 0`. -/
theorem Y_zero_chart (F : Family D B f A I Vp Vm) (hT : T ∈ I) {Zp Zm : ℝ × ℝ → ℝ}
    (hp : ZeroChart Vp Zp T) (hm : ZeroChart Vm Zm T) :
    0 < -dy Zp (0, T) ∧ 0 < -dy Zm (0, T) ∧
    Sm (YY Zp Zm) (0, T) ∧ (∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < p.1 →
      YY Vp Vm (p.1 ^ 2 / 2, p.2) = YY Zp Zm p ∧
      dy (YY Vp Vm) (p.1 ^ 2 / 2, p.2) = dy (YY Zp Zm) p) ∧
    ∀ᶠ r in 𝓝 T, HH Vp Vm r = YY Zp Zm (0, r) ∧
      Tendsto (fun t => YY Vp Vm (t, r)) (𝓝[>] 0) (𝓝 (HH Vp Vm r)) := by
  obtain ⟨R, hRp, hRm⟩ := F.tip T hT
  have a0 := F.bp.dyZ_neg hT hRp hp
  have b0 := F.bm.dyZ_neg hT hRm hm
  have a0' : 0 < -dy Zp (0, T) := by linarith
  have b0' : 0 < -dy Zm (0, T) := by linarith
  have sa := hp.1.dy.neg
  have sb := hm.1.dy.neg
  have sY : Sm (YY Zp Zm) (0, T) := ((sb.log b0'.ne').sub (sa.log a0'.ne')).div_const 2
  have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < p.1 → YY Vp Vm (p.1 ^ 2 / 2, p.2) = YY Zp Zm p := by
    filter_upwards [F.bp.q_zero hT hp, F.bm.q_zero hT hm, sa.continuousAt.eventually (lt_mem_nhds a0'),
      sb.continuousAt.eventually (lt_mem_nhds b0')] with p h1 h2 h3 h4 hx
    simp only [YY]
    rw [h1 hx, h2 hx, ← mul_neg, ← mul_neg, Real.log_mul hx.ne' h3.ne', Real.log_mul hx.ne' h4.ne']
    ring
  have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < p.1 →
      dy (YY Vp Vm) (p.1 ^ 2 / 2, p.2) = dy (YY Zp Zm) p := by
    filter_upwards [e1.eventually_nhds, sY.ev, F.bp.ev_zero hT] with p h1 h2 h3 hx
    have hm' := h3 hx
    have hc : Tendsto (fun r => ((p.1, r) : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) := by
      have : ContinuousAt (fun r => ((p.1, r) : ℝ × ℝ)) p.2 := by fun_prop
      exact this.tendsto
    have ev : (fun r => YY Vp Vm (p.1 ^ 2 / 2, r)) =ᶠ[𝓝 p.2] fun r => YY Zp Zm (p.1, r) := by
      filter_upwards [hc.eventually h1] with r a using a hx
    exact (hasDerivAt_y (p := (p.1 ^ 2 / 2, p.2)) (F.smY hm'.1 hm'.2).diff).unique
      ((hasDerivAt_y h2.diff).congr_of_eventuallyEq ev)
  refine ⟨a0', b0', sY, (e1.and e2).mono fun p h hx => ⟨h.1 hx, h.2 hx⟩, ?_⟩
  filter_upwards [(tendsto_vert T).eventually e1.eventually_nhds,
    (tendsto_vert T).eventually sY.ev] with r h1 h2
  have lim : Tendsto (fun t => YY Vp Vm (t, r)) (𝓝[>] 0) (𝓝 (YY Zp Zm (0, r))) := by
    refine tend_zero (h2.line.congr' ?_)
    filter_upwards [(tendsto_line r).eventually h1, self_mem_nhdsWithin] with x hx hx0
      using (hx hx0).symm
  have e : HH Vp Vm r = YY Zp Zm (0, r) := lim.limUnder_eq
  exact ⟨e, by rw [e]; exact lim⟩

/-- `H` is differentiable, with derivative the limit of `Y_T`. -/
theorem H_der (F : Family D B f A I Vp Vm) (hT : T ∈ I) :
    ∃ d, HasDerivAt (HH Vp Vm) d T ∧
      (HH Vp Vm T = 0 → Tendsto (fun t => W Vp Vm (t, T)) (𝓝[>] 0) (𝓝 d)) := by
  obtain ⟨Zp, hp⟩ := F.zp T hT
  obtain ⟨Zm, hm⟩ := F.zm T hT
  obtain ⟨u0, v0, sY, e1, e2⟩ := F.Y_zero_chart hT hp hm
  refine ⟨dy (YY Zp Zm) (0, T),
    (hasDerivAt_y sY.diff).congr_of_eventuallyEq (e2.mono fun r h => h.1), fun h0 => ?_⟩
  -- `H = 0` means `∂Z₊/∂T = ∂Z₋/∂T`
  have heq : dy Zp (0, T) = dy Zm (0, T) := by
    have := e2.self_of_nhds.1
    rw [h0] at this
    simp only [YY] at this
    have h3 : Real.log (-dy Zm (0, T)) = Real.log (-dy Zp (0, T)) := by linarith
    have := Real.log_injOn_pos v0 u0 h3
    linarith
  have hsum : Zp (0, T) + Zm (0, T) ≠ 0 := (add_pos hp.2.1 hm.2.1).ne'
  have l1 := (sY.dy.line).add (((hp.1.dy.line).sub (hm.1.dy.line)).div
    ((hp.1.line).add (hm.1.line)) hsum)
  rw [heq, sub_self, zero_div, add_zero] at l1
  refine tend_zero (l1.congr' ?_)
  have lt := tendsto_line T
  filter_upwards [lt.eventually e1, lt.eventually (F.bp.q_zero hT hp),
    lt.eventually (F.bm.q_zero hT hm), lt.eventually hp.2.2, lt.eventually hm.2.2,
    self_mem_nhdsWithin] with x h1 h2 h3 h4 h5 hx
  have hx : 0 < x := hx
  simp only [W, Pi.div_apply]
  rw [(h1 hx).2, h2 hx, h3 hx, h4 hx, h5 hx]
  rw [← mul_sub, ← mul_add, mul_div_mul_left _ _ hx.ne']

/-- `Δ_T` has the sign of `H`. -/
theorem D_der (F : Family D B f A I Vp Vm) : DerivSign (DD Vp Vm) (HH Vp Vm) I := by
  intro T hT
  obtain ⟨Zp, hp⟩ := F.zp T hT
  obtain ⟨Zm, hm⟩ := F.zm T hT
  obtain ⟨u0, v0, _, _, e2⟩ := F.Y_zero_chart hT hp hm
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hd : HasDerivAt (DD Vp Vm) (√2 * dy Zp (0, T) - √2 * dy Zm (0, T)) T := by
    refine (((hasDerivAt_y hp.1.diff).const_mul √2).sub
      ((hasDerivAt_y hm.1.diff).const_mul √2)).congr_of_eventuallyEq ?_
    filter_upwards [PP_eq hp, PP_eq hm] with r h1 h2
    simp only [DD, h1, h2, Pi.sub_apply]
  have hH : HH Vp Vm T = (Real.log (-dy Zm (0, T)) - Real.log (-dy Zp (0, T))) / 2 :=
    e2.self_of_nhds.1
  set u := -dy Zp (0, T) with hu
  set v := -dy Zm (0, T) with hv
  have hd' : HasDerivAt (DD Vp Vm) (√2 * (v - u)) T := hd.congr_deriv (by rw [hu, hv]; ring)
  rcases lt_trichotomy u v with h | h | h
  · have hl := Real.log_lt_log u0 h
    refine ⟨√2 * (v - u) / HH Vp Vm T, div_pos (mul_pos h2 (by linarith)) (by rw [hH]; linarith), ?_⟩
    rwa [div_mul_cancel₀ _ (by rw [hH]; exact (by linarith : (0 : ℝ) < _).ne')]
  · refine ⟨1, one_pos, hd'.congr_deriv ?_⟩
    rw [hH, h]; ring
  · have hl := Real.log_lt_log v0 h
    refine ⟨√2 * (v - u) / HH Vp Vm T, div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h2 (by linarith))
      (by rw [hH]; linarith), ?_⟩
    rwa [div_mul_cancel₀ _ (by rw [hH]; exact (by linarith : _ < (0 : ℝ)).ne)]

theorem c_aux (F : Family D B f A I Vp Vm) (hT : T ∈ I) :
    Tendsto (fun t => (Vp (t, T) - Vm (t, T)) / 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Zp, hp⟩ := F.zp T hT
  obtain ⟨Zm, hm⟩ := F.zm T hT
  have lV : ∀ {V Z : ℝ × ℝ → ℝ}, ZeroChart V Z T → Tendsto (fun t => V (t, T)) (𝓝[>] 0) (𝓝 0) := by
    intro V Z h
    refine tend_zero ?_
    have h1 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h2 := h1.mul h.1.line
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [(tendsto_line T).eventually h.2.2, self_mem_nhdsWithin] with x hx hx0
      using (hx hx0).symm
  simpa using ((lV hp).sub (lV hm)).div_const 2

lemma cc_eq (t : ℝ) : cc D A Vp Vm (t, T) = (Vp (t, T) - Vm (t, T)) / 2 - D / 3 + A / 3 * t⁻¹ := by
  simp only [cc, LL, div_eq_mul_inv]; ring

/-- `c < 0` near `t = 0` if `A < 0`, or `A = 0` and `D > 0`. -/
theorem c_zero_neg (F : Family D B f A I Vp Vm) (hA : A < 0 ∨ A = 0 ∧ 0 < D) (hT : T ∈ I) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), cc D A Vp Vm (t, T) < 0 := by
  have h1 := F.c_aux hT
  rcases hA with hA | ⟨rfl, hD⟩
  · have h2 : Tendsto (fun t : ℝ => A / 3 * t⁻¹) (𝓝[>] 0) atBot :=
      tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_inv_nhdsGT_zero
    have h3 := (h1.sub_const (D / 3)).add_atBot h2
    filter_upwards [h3.eventually_lt_atBot 0] with t ht
    rw [cc_eq]; exact ht
  · filter_upwards [h1.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < D / 3))] with t ht
    rw [cc_eq]; linarith

/-- `c > 0` near `t = 0`. -/
theorem c_zero (F : Family D B f A I Vp Vm) (hA : 0 < A) (hT : T ∈ I) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < cc D A Vp Vm (t, T) := by
  have h1 := F.c_aux hT
  have h2 : Tendsto (fun t : ℝ => A / 3 * t⁻¹) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.pos_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
  have h3 := (h1.sub_const (D / 3)).add_atTop h2
  filter_upwards [h3.eventually_gt_atTop 0] with t ht
  rw [cc_eq]; exact ht

end Family
end Gasull3.Upper
