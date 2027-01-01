module

public import Gasull3.Upper.Tip
public import Gasull3.Upper.Zero

/-!
# A family of solutions satisfies `FixedParam`

In particular at a zero of `H` with
`Y < 0` one has `H_T < 0`: with `W = Y_T + ρ sinh Y`, `W' = (V₊ + V₋)(q₊ - q₋) > 0`, `W → 0` at the
tip and `W → H_T` at `t = 0`.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper.Family

variable {D B f A : ℝ} {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ} {T : ℝ}

/-- At a zero of `H` with `Y < 0` on `(0, T)`, `H` is strictly decreasing. -/
theorem H_down (F : Family D B f A I Vp Vm) (hT : T ∈ I) (h0 : HH Vp Vm T = 0)
    (hY : ∀ t ∈ Ioo 0 T, YY Vp Vm (t, T) < 0) : ∃ d < 0, HasDerivAt (HH Vp Vm) d T := by
  obtain ⟨d, hd, hlim⟩ := F.H_der hT
  refine ⟨d, ?_, hd⟩
  have hT0 := F.bp.I_pos T hT
  have mono : StrictMonoOn (fun t => W Vp Vm (t, T)) (Ioo 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 T)
      (fun t ht => (F.dW hT ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht := interior_subset ht
    rw [(F.dW hT ht).deriv]
    have a := F.qp_pos hT ht
    have b := F.qm_pos hT ht
    have : Real.log (-dy Vm (t, T)) < Real.log (-dy Vp (t, T)) := by
      have := hY t ht
      simp only [YY] at this
      linarith
    have := (Real.log_lt_log_iff b a).1 this
    exact mul_pos (add_pos (F.bp.pos T hT t ht) (F.bm.pos T hT t ht)) (by linarith)
  have hm : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have h1 : W Vp Vm (T / 2, T) < 0 := neg_of_strictMono_tendsto
    (N := fun t => W Vp Vm (t, T)) (mono.mono fun t (ht : t ∈ Ico (T / 2) T) => ⟨by linarith [ht.1], ht.2⟩)
    (F.tip_limits hT).2.1 _ ⟨le_rfl, hm.2⟩
  refine lt_of_le_of_lt (le_of_tendsto (hlim h0) ?_) h1
  filter_upwards [Ioo_mem_nhdsGT hm.1] with t ht
  exact (mono ⟨ht.1, ht.2.trans hm.2⟩ hm ht.2).le

/-- The facts at a fixed `T`; `σ = -1` changes the signs of `c, g, Y, H`. -/
theorem tipData_sign (F : Family D B f A I Vp Vm) (hT : T ∈ I) (σ : ℝ)
    (hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < σ * cc D A Vp Vm (t, T)) :
    TipData T (fun t => hh Vp Vm (t, T)) (fun t => σ * cc D A Vp Vm (t, T))
      (fun t => kk D B A Vp Vm (t, T)) (fun t => σ * forcing D B f A t)
      (fun t => σ * YY Vp Vm (t, T)) (σ * HH Vp Vm T) := by
  have hT0 := F.bp.I_pos T hT
  obtain ⟨l1, _, l3, l4⟩ := F.tip_limits hT
  obtain ⟨Zp, hp⟩ := F.zp T hT
  obtain ⟨Zm, hm⟩ := F.zm T hT
  have cE : ContinuousOn (fun t => bet B t - LL D A t ^ 2 / 3) (Ioi 0) := by
    have h0 : ∀ t ∈ Ioi (0 : ℝ), t ≠ 0 := fun t ht => ne_of_gt ht
    have h0' : ∀ t ∈ Ioi (0 : ℝ), 2 * t ≠ 0 := fun t ht => mul_ne_zero two_ne_zero (h0 t ht)
    unfold bet LL
    fun_prop (disch := assumption)
  refine ⟨hT0, fun t ht => ?_, fun t ht => ((F.dc hT ht).const_mul σ).congr_deriv (by ring), ?_, ?_,
    by simpa using l3.const_mul σ, hc, fun t ht => ((F.dY hT ht).const_mul σ).congr_deriv (by ring),
    by simpa using l1.const_mul σ, (F.Y_zero_chart hT hp hm).2.2.2.2.self_of_nhds.2.const_mul σ⟩
  · have := F.bp.pos T hT t ht
    have := F.bm.pos T hT t ht
    simp only [hh]; positivity
  · have ch : ContinuousOn (fun t => hh Vp Vm (t, T)) (Ioo 0 T) := fun t ht =>
      (((F.bp.ode' hT ht).add (F.bm.ode' hT ht)).div_const 2).continuousAt.continuousWithinAt
    have c2 : ContinuousOn (fun t => cc D A Vp Vm (t, T)) (Ioo 0 T) := fun t ht =>
      (F.dc hT ht).continuousAt.continuousWithinAt
    exact (((ch.pow 2).const_mul 3).add (c2.pow 2)).add (cE.mono fun t ht => ht.1)
  · have hE : Tendsto (fun t => bet B t - LL D A t ^ 2 / 3) (𝓝[<] T)
        (𝓝 (bet B T - LL D A T ^ 2 / 3)) :=
      ((cE.continuousAt (Ioi_mem_nhds hT0)).tendsto).mono_left nhdsWithin_le_nhds
    set E₀ := bet B T - LL D A T ^ 2 / 3
    filter_upwards [hE.eventually (lt_mem_nhds (sub_one_lt E₀)),
      l4.eventually_ge_atTop (1 + |E₀ - 1|)] with t h1 h2
    have a := abs_nonneg (E₀ - 1)
    have b := neg_abs_le (E₀ - 1)
    simp only [kk]
    nlinarith [sq_nonneg (cc D A Vp Vm (t, T)), sq_nonneg (hh Vp Vm (t, T) - 1)]

theorem tipData (F : Family D B f A I Vp Vm) (hA : 0 < A) (hT : T ∈ I) :
    TipData T (fun t => hh Vp Vm (t, T)) (fun t => cc D A Vp Vm (t, T))
      (fun t => kk D B A Vp Vm (t, T)) (forcing D B f A) (fun t => YY Vp Vm (t, T))
      (HH Vp Vm T) := by
  simpa using F.tipData_sign hT 1 (by simpa using F.c_zero hA hT)

/-- **All the facts in `FixedParam` hold.** -/
theorem fixedParam (F : Family D B f A I Vp Vm) (hA : 0 < A) :
    FixedParam I (DD Vp Vm) (HH Vp Vm) (forcing D B f A) (fun T t => hh Vp Vm (t, T))
      (fun T t => cc D A Vp Vm (t, T)) (fun T t => kk D B A Vp Vm (t, T))
      (fun T t => YY Vp Vm (t, T)) where
  ord := F.ord
  deriv_sign := F.D_der
  H_cont := fun T hT => by obtain ⟨d, hd, _⟩ := F.H_der hT; exact hd.continuousAt
  tip := fun T hT => F.tipData hA hT
  H_down := fun T hT h0 hY => F.H_down hT h0 hY

end Gasull3.Upper.Family
