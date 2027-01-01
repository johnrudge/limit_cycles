module

public import Gasull3.Upper.Branch
public import Gasull3.Upper.Fixed

/-!
# The facts on the solutions, from the two charts

`Family` collects what is assumed on `V₊, V₋`: the equations and the charts at the tip and at
`t = 0`. Everything in `FixedParam` follows, in particular the sign of `H_T` at zeros of `H`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper

structure Family (D B f A : ℝ) (I : Set ℝ) (Vp Vm : ℝ × ℝ → ℝ) : Prop where
  ord : I.OrdConnected
  bp : Branch 1 D B f A I Vp
  bm : Branch (-1) D B f A I Vm
  /-- One function `R` describes both branches at the tip. -/
  tip : ∀ T ∈ I, ∃ R, TipChart Vp R T ∧ TipChart Vm (fun p => R (-p.1, p.2)) T
  zp : ∀ T ∈ I, ∃ Z, ZeroChart Vp Z T
  zm : ∀ T ∈ I, ∃ Z, ZeroChart Vm Z T

/-- `Y = (ln q₋ - ln q₊) / 2`. -/
noncomputable def YY (Vp Vm : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.log (-dy Vm p) - Real.log (-dy Vp p)) / 2
noncomputable def hh (Vp Vm : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (Vp p + Vm p) / 2
noncomputable def cc (D A : ℝ) (Vp Vm : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Vp p - Vm p) / 2 - LL D A p.1 / 3
noncomputable def kk (D B A : ℝ) (Vp Vm : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  3 * hh Vp Vm p ^ 2 + cc D A Vp Vm p ^ 2 + (bet B p.1 - LL D A p.1 ^ 2 / 3)

/-- `H(T) = Y(0⁺, T)`. -/
noncomputable def HH (Vp Vm : ℝ × ℝ → ℝ) (T : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t => YY Vp Vm (t, T)
/-- `P = lim V / √t`. -/
noncomputable def PP (V : ℝ × ℝ → ℝ) (T : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t => V (t, T) / √t
/-- The closing function `Δ = P₊ - P₋`. -/
noncomputable def DD (Vp Vm : ℝ × ℝ → ℝ) (T : ℝ) : ℝ := PP Vp T - PP Vm T

/-- Limits at the tip can be computed in `σ = √(T - t)`. -/
lemma tend_tip {F : ℝ → ℝ} {T : ℝ} {l : Filter ℝ}
    (h : Tendsto (fun σ => F (T - σ ^ 2)) (𝓝[>] 0) l) : Tendsto F (𝓝[<] T) l := by
  have h1 : Tendsto (fun t => √(T - t)) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun t => √(T - t)) T := by fun_prop
      have := this.tendsto
      simp only [sub_self, Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.sqrt_pos.2 (sub_pos.2 ht)
  refine (h.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t < T := ht
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt (by linarith), sub_sub_cancel]

/-- Limits at `t = 0` can be computed in `x = √(2t)`. -/
lemma tend_zero {F : ℝ → ℝ} {l : Filter ℝ}
    (h : Tendsto (fun x => F (x ^ 2 / 2)) (𝓝[>] 0) l) : Tendsto F (𝓝[>] 0) l := by
  have h1 : Tendsto (fun t : ℝ => √(2 * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun t : ℝ => √(2 * t)) 0 := by fun_prop
      have := this.tendsto
      simp only [mul_zero, Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      exact Real.sqrt_pos.2 (by linarith)
  refine (h.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt (by linarith)]
  congr 1; ring

/-- Continuity along a horizontal line. -/
lemma Sm.line {F : ℝ × ℝ → ℝ} {T : ℝ} (h : Sm F (0, T)) :
    Tendsto (fun s => F (s, T)) (𝓝[>] 0) (𝓝 (F (0, T))) := h.continuousAt.tendsto.comp (tendsto_line T)

lemma tendsto_vert (T : ℝ) : Tendsto (fun s : ℝ => (((0 : ℝ), s) : ℝ × ℝ)) (𝓝 T) (𝓝 (0, T)) := by
  have : ContinuousAt (fun s : ℝ => (((0 : ℝ), s) : ℝ × ℝ)) T := by fun_prop
  exact this.tendsto

namespace Family

variable {D B f A : ℝ} {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ} {T t : ℝ}

theorem qp_pos (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    0 < -dy Vp (t, T) := by
  obtain ⟨R, h1, _⟩ := F.tip T hT; exact F.bp.q_pos hT h1 t ht

theorem qm_pos (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    0 < -dy Vm (t, T) := by
  obtain ⟨R, _, h1⟩ := F.tip T hT; exact F.bm.q_pos hT h1 t ht

theorem smY (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    Sm (YY Vp Vm) (t, T) := by
  have a := (F.bp.sm T hT t ht).dy.neg
  have b := (F.bm.sm T hT t ht).dy.neg
  exact ((b.log (F.qm_pos hT ht).ne').sub (a.log (F.qp_pos hT ht).ne')).div_const 2

/-- `Y' = -6 h c`. -/
theorem dY (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => YY Vp Vm (s, T)) (-6 * (hh Vp Vm (t, T) * cc D A Vp Vm (t, T))) t := by
  have q1 := F.qp_pos hT ht
  have q2 := F.qm_pos hT ht
  refine ((((F.bm.dq hT ht).log q2.ne').sub ((F.bp.dq hT ht).log q1.ne')).div_const 2).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ q1.ne', mul_div_cancel_left₀ _ q2.ne']
  simp only [hh, cc]
  ring

/-- `c' = c k + g`. -/
theorem dc (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => cc D A Vp Vm (s, T))
      (cc D A Vp Vm (t, T) * kk D B A Vp Vm (t, T) + forcing D B f A t) t := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have hL : HasDerivAt (fun s => LL D A s) (A / t ^ 2) t := by
    refine (((hasDerivAt_inv ht0).const_mul A).const_sub D).congr_deriv ?_
    field_simp
  refine ((((F.bp.ode' hT ht).sub (F.bm.ode' hT ht)).div_const 2).sub (hL.div_const 3)).congr_deriv ?_
  simp only [cc, kk, hh, bet, forcing, LL]
  field_simp
  ring

/-- The function `W = Y_T + ρ sinh Y`, with `ρ sinh Y = (q₋ - q₊) / (V₊ + V₋)`. -/
noncomputable def W (Vp Vm : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dy (YY Vp Vm) p + (dy Vp p - dy Vm p) / (Vp p + Vm p)

/-- **Key identity.** `W' = (V₊ + V₋)(q₊ - q₋)`. -/
theorem dW (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => W Vp Vm (s, T))
      ((Vp (t, T) + Vm (t, T)) * (-dy Vp (t, T) - -dy Vm (t, T))) t := by
  have sY := F.smY hT ht
  have sp := F.bp.sm T hT t ht
  have sm := F.bm.sm T hT t ht
  have pp := F.bp.pos T hT t ht
  have pm := F.bm.pos T hT t ht
  have hS : Vp (t, T) + Vm (t, T) ≠ 0 := by positivity
  -- `(Y_T)' = (Y')_T`
  have h1 : HasDerivAt (fun s => dy (YY Vp Vm) (s, T)) (dx (dy (YY Vp Vm)) (t, T)) t :=
    hasDerivAt_x sY.dy.diff
  have h2 : HasDerivAt (fun r => dx (YY Vp Vm) (t, r)) (dy (dx (YY Vp Vm)) (t, T)) T :=
    hasDerivAt_y sY.dx.diff
  have h4 : (fun r => dx (YY Vp Vm) (t, r)) =ᶠ[𝓝 T]
      fun r => -(3 / 2) * (Vp (t, r) ^ 2 - Vm (t, r) ^ 2) + LL D A t * (Vp (t, r) + Vm (t, r)) := by
    have hc : ContinuousAt (fun r : ℝ => ((t, r) : ℝ × ℝ)) T := by fun_prop
    filter_upwards [hc.eventually (F.bp.ev_mem hT ht)] with r hr
    rw [(hasDerivAt_x (p := (t, r)) (F.smY hr.1 hr.2).diff).unique (F.dY hr.1 hr.2)]
    simp only [hh, cc]; ring
  have dp : HasDerivAt (fun r => Vp (t, r)) (dy Vp (t, T)) T := hasDerivAt_y sp.diff
  have dm : HasDerivAt (fun r => Vm (t, r)) (dy Vm (t, T)) T := hasDerivAt_y sm.diff
  have h5 := (((dp.pow 2).sub (dm.pow 2)).const_mul (-(3 / 2) : ℝ)).add
    ((dp.add dm).const_mul (LL D A t))
  rw [dx_dy sY, h2.unique (h5.congr_of_eventuallyEq h4)] at h1
  have e1 := F.bp.dq hT ht
  have e2 := F.bm.dq hT ht
  have h6 := (e2.sub e1).div ((F.bp.ode' hT ht).add (F.bm.ode' hT ht)) hS
  have h7 := h1.add h6
  have ev : (fun s => W Vp Vm (s, T)) = (fun s => dy (YY Vp Vm) (s, T)) +
      ((fun s => -dy Vm (s, T)) - fun s => -dy Vp (s, T)) /
        ((fun s => Vp (s, T)) + fun s => Vm (s, T)) := by
    funext s; simp only [W, Pi.add_apply, Pi.div_apply, Pi.sub_apply]; ring
  rw [ev]
  refine h7.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  field_simp
  norm_num
  ring

end Family
end Gasull3.Upper
