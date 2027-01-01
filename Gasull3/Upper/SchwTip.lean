module

public import Gasull3.Upper.Schw
public import Gasull3.Upper.TipSys
public import Gasull3.Upper.Ineq

/-!
# `λ` and `M` at the tip

In the chart `t = T - σ²` one has `M = m(σ) / σ⁴` with `m` analytic and odd. Together with the leading
term from l'Hôpital this gives `M - (24/5) (-g(T)) / λ → 0`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper

/-- An odd analytic function that is `o(σ³)` is `o(σ⁴)`. -/
theorem odd_order {n : ℝ → ℝ} (ha : AnalyticAt ℝ n 0) (hodd : ∀ᶠ s in 𝓝 (0 : ℝ), n (-s) = -n s)
    (h3 : Tendsto (fun s => n s / s ^ 3) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => n s / s ^ 4) (𝓝[>] 0) (𝓝 0) := by
  have id0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  by_cases hz : ∀ᶠ s in 𝓝 (0 : ℝ), n s = 0
  · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hz] with s hs
    rw [hs, zero_div]
  obtain ⟨k, g, hg, hg0, he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.2 hz
  have gl : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he' : ∀ᶠ s in 𝓝 (0 : ℝ), n s = s ^ k * g s := by simpa using he
  rcases lt_trichotomy k 4 with hk | rfl | hk
  · exfalso
    have h1 := h3.mul (id0.pow (3 - k))
    rw [zero_mul] at h1
    refine hg0 (tendsto_nhds_unique (gl.congr' ?_) h1)
    filter_upwards [nhdsWithin_le_nhds he', self_mem_nhdsWithin] with s hs h0
    have h0 : s ≠ 0 := ne_of_gt h0
    rw [hs]
    have : s ^ 3 = s ^ k * s ^ (3 - k) := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  · exfalso
    have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), g (-s) = -g s := by
      filter_upwards [nhdsWithin_le_nhds he', nhdsWithin_le_nhds (hn.eventually he'),
        nhdsWithin_le_nhds hodd, self_mem_nhdsWithin] with s a b c h0
      have h0 : s ≠ 0 := ne_of_gt h0
      rw [a, b] at c
      have : s ^ 4 * (g (-s) + g s) = 0 := by linear_combination c
      linarith [(mul_eq_zero.1 this).resolve_left (pow_ne_zero 4 h0)]
    have gn : Tendsto (fun s => g (-s)) (𝓝[>] 0) (𝓝 (g 0)) :=
      (hg.continuousAt.tendsto.comp hn).mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique (gn.congr' h1) gl.neg
    exact hg0 (by linarith)
  · have h1 := (id0.pow (k - 4)).mul gl
    rw [zero_pow (by omega), zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds he', self_mem_nhdsWithin] with s hs h0
    have h0 : s ≠ 0 := ne_of_gt h0
    have : s ^ k = s ^ (k - 4) * s ^ 4 := by rw [← pow_add]; congr 1; omega
    rw [hs, this]; field_simp

/-- Derivatives through the tip coordinate, at a point. -/
theorem d_tip_at {Φ Ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : 0 < p.1)
    (h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, Φ (q.2 - q.1 ^ 2, q.2) = Ψ q) (h2 : DifferentiableAt ℝ Ψ p)
    (hd : DifferentiableAt ℝ Φ (p.2 - p.1 ^ 2, p.2)) :
    dy Φ (p.2 - p.1 ^ 2, p.2) = dy Ψ p + dx Ψ p / (2 * p.1) := by
  have hp0 : p.1 ≠ 0 := hp.ne'
  have a1 : HasDerivAt (fun s => p.2 - s ^ 2) (-(2 * p.1)) p.1 :=
    ((hasDerivAt_pow 2 p.1).const_sub p.2).congr_deriv (by norm_num)
  have a2 : HasDerivAt (fun r => r - p.1 ^ 2) 1 p.2 := (hasDerivAt_id p.2).sub_const _
  have c1 := chain hd a1 (hasDerivAt_const p.1 p.2) rfl
  have c2 := chain hd a2 (hasDerivAt_id p.2) rfl
  have hc : Tendsto (fun s => ((s, p.2) : ℝ × ℝ)) (𝓝 p.1) (𝓝 p) := by
    have : ContinuousAt (fun s => ((s, p.2) : ℝ × ℝ)) p.1 := by fun_prop
    exact this.tendsto
  have hc' : Tendsto (fun r => ((p.1, r) : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) := by
    have : ContinuousAt (fun r => ((p.1, r) : ℝ × ℝ)) p.2 := by fun_prop
    exact this.tendsto
  have u1 := c1.unique ((hasDerivAt_x h2).congr_of_eventuallyEq (hc.eventually h1))
  have u2 := c2.unique ((hasDerivAt_y h2).congr_of_eventuallyEq (hc'.eventually h1))
  have r1 : dx Φ (p.2 - p.1 ^ 2, p.2) = -(dx Ψ p / (2 * p.1)) := by
    field_simp
    linarith
  rw [r1] at u2
  linarith

/-- Derivatives of a function with a symmetry in `σ`. -/
theorem flip_der {G : ℝ × ℝ → ℝ} {T k : ℝ} (hG : Sm G (0, T))
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), G (-p.1, p.2) = k * G p) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), dx G (-p.1, p.2) = -(k * dx G p) ∧ dy G (-p.1, p.2) = k * dy G p := by
  filter_upwards [h.eventually_nhds, hG.ev, (tendsto_flip T).eventually hG.ev] with p h1 h2 h3
  have hc : Tendsto (fun s => ((s, p.2) : ℝ × ℝ)) (𝓝 p.1) (𝓝 p) := by
    have : ContinuousAt (fun s => ((s, p.2) : ℝ × ℝ)) p.1 := by fun_prop
    exact this.tendsto
  have hc' : Tendsto (fun r => ((p.1, r) : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) := by
    have : ContinuousAt (fun r => ((p.1, r) : ℝ × ℝ)) p.2 := by fun_prop
    exact this.tendsto
  have a := (chain h3.diff (hasDerivAt_neg p.1) (hasDerivAt_const p.1 p.2) rfl).unique
    (((hasDerivAt_x h2.diff).const_mul k).congr_of_eventuallyEq (hc.eventually h1))
  have b := (chain h3.diff (hasDerivAt_const p.2 (-p.1)) (hasDerivAt_id p.2) rfl).unique
    (((hasDerivAt_y h2.diff).const_mul k).congr_of_eventuallyEq (hc'.eventually h1))
  constructor <;> linarith

namespace Family
variable {D B f A : ℝ} {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ} {T : ℝ}

/-- The chart at the tip: `ln K = κ - 2 ln σ` with `κ` even, `W = ζ / σ²` with `ζ` odd, both analytic. -/
theorem tip_chart (F : Family D B f A I Vp Vm) (hT : T ∈ I) : ∃ κ ζ : ℝ × ℝ → ℝ,
    Sm κ (0, T) ∧ Sm ζ (0, T) ∧
    (∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), κ (-p.1, p.2) = 1 * κ p) ∧
    (∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), ζ (-p.1, p.2) = -1 * ζ p) ∧ Real.exp (κ (0, T)) = 1 / 2 ∧
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < p.1 → lK Vp Vm (p.2 - p.1 ^ 2, p.2) = κ p - 2 * Real.log p.1 ∧
      W Vp Vm (p.2 - p.1 ^ 2, p.2) = ζ p / p.1 ^ 2 := by
  obtain ⟨R, hRp, hRm⟩ := F.tip T hT
  set R' : ℝ × ℝ → ℝ := fun p => R (-p.1, p.2) with hR'
  set a := KK R with ha
  set b := KK R' with hb
  have sa : Sm a (0, T) := hRp.1.KK
  have sb : Sm b (0, T) := hRm.1.KK
  have r0 := hRp.2.1
  have r0' := hRm.2.1
  have a0 : 0 < a (0, T) := by simpa [ha, KK] using r0
  have b0 : 0 < b (0, T) := by simpa [hb, KK] using r0'
  set S : ℝ × ℝ → ℝ := fun p => R p + R' p with hS
  have sS : Sm S (0, T) := hRp.1.add hRm.1
  have S0 : 0 < S (0, T) := add_pos r0 r0'
  have eab : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), b p = a (-p.1, p.2) := by
    filter_upwards [(tendsto_flip T).eventually hRp.1.ev] with p hp using KK_flip hp
  have eba : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), b (-p.1, p.2) = a p := by
    filter_upwards [(tendsto_flip T).eventually eab] with p hp
    simpa using hp
  set Ψ : ℝ × ℝ → ℝ := fun p => (Real.log (b p) - Real.log (a p)) / 2 with hΨ
  have sΨ : Sm Ψ (0, T) := ((sb.log b0.ne').sub (sa.log a0.ne')).div_const 2
  set κ : ℝ × ℝ → ℝ := fun p => (Real.log (a p) + Real.log (b p)) / 2 - Real.log (S p) with hκ
  have sκ : Sm κ (0, T) := (((sa.log a0.ne').add (sb.log b0.ne')).div_const 2).sub (sS.log S0.ne')
  set ζ : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 * dy Ψ p + p.1 * dx Ψ p / 2 + (b p - a p) / (2 * S p) with hζ
  have f1 : Sm (fun p : ℝ × ℝ => p.1) (0, T) := contDiffAt_fst
  have sζ : Sm ζ (0, T) := (((f1.pow 2).mul sΨ.dy).add ((f1.mul sΨ.dx).div_const 2)).add
    ((sb.sub sa).div (contDiffAt_const.mul sS) (mul_ne_zero two_ne_zero S0.ne'))
  have Sfl : ∀ p : ℝ × ℝ, S (-p.1, p.2) = S p := fun p => by simp only [hS, hR', neg_neg]; ring
  have Ψfl : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), Ψ (-p.1, p.2) = -1 * Ψ p := by
    filter_upwards [eab, eba] with p h1 h2
    simp only [hΨ]; rw [h2, ← h1]; ring
  have eY : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < p.1 → YY Vp Vm (p.2 - p.1 ^ 2, p.2) = Ψ p := by
    filter_upwards [F.bp.q_tip hT hRp, F.bm.q_tip hT hRm, sa.continuousAt.eventually (lt_mem_nhds a0),
      sb.continuousAt.eventually (lt_mem_nhds b0)] with p h1 h2 h3 h4 hp
    have hp3 : (2 * p.1 ^ 3) ≠ 0 := by positivity
    simp only [YY, hΨ]
    rw [h1 hp, h2 hp, Real.log_div h4.ne' hp3, Real.log_div h3.ne' hp3]
    ring
  have eYd : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < p.1 →
      DifferentiableAt ℝ (YY Vp Vm) (p.2 - p.1 ^ 2, p.2) := by
    filter_upwards [F.bp.ev_tip hT] with p h hp
    exact (F.smY (h hp).1 (h hp).2).diff
  have eD := d_tip eY sΨ eYd
  have hR0 : R' (0, T) = R (0, T) := by simp [hR']
  have hab0 : b (0, T) = a (0, T) := by simpa using eab.self_of_nhds
  have ea0 : a (0, T) = R (0, T) := by simp [ha, KK]
  refine ⟨κ, ζ, sκ, sζ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eab, eba] with p h1 h2
    simp only [hκ]; rw [h2, ← h1, Sfl]; ring
  · filter_upwards [eab, eba, flip_der sΨ Ψfl] with p h1 h2 h3
    simp only [hζ]; rw [h2, ← h1, Sfl, h3.1, h3.2]; ring
  · have : κ (0, T) = -Real.log 2 := by
      simp only [hκ, hS]
      rw [hab0, ea0, hR0, show R (0, T) + R (0, T) = 2 * R (0, T) by ring, Real.log_mul two_ne_zero r0.ne']; ring
    rw [this, Real.exp_neg, Real.exp_log two_pos]; norm_num
  · filter_upwards [F.bp.q_tip hT hRp, F.bm.q_tip hT hRm, sa.continuousAt.eventually (lt_mem_nhds a0),
      sb.continuousAt.eventually (lt_mem_nhds b0), sS.continuousAt.eventually (lt_mem_nhds S0),
      hRp.2.2, hRm.2.2, eD] with p h1 h2 h3 h4 h5 h6 h7 h8 hp
    have hp3 : (2 * p.1 ^ 3) ≠ 0 := by positivity
    constructor
    · simp only [lK, hκ, hh]
      rw [h1 hp, h2 hp, h6 hp, h7 hp, Real.log_div h4.ne' hp3, Real.log_div h3.ne' hp3,
        show (R p / p.1 + R' p / p.1) / 2 = S p / (2 * p.1) by simp only [hS]; field_simp,
        Real.log_div h5.ne' (by positivity), Real.log_mul two_ne_zero (by positivity),
        Real.log_mul two_ne_zero hp.ne', Real.log_pow]
      push_cast; ring
    · simp only [W]
      rw [(h8 hp).2, h6 hp, h7 hp, show dy Vp (p.2 - p.1 ^ 2, p.2) - dy Vm (p.2 - p.1 ^ 2, p.2) =
        -dy Vm (p.2 - p.1 ^ 2, p.2) - -dy Vp (p.2 - p.1 ^ 2, p.2) by ring, h1 hp, h2 hp]
      have h50 : R p + R' p ≠ 0 := h5.ne'
      simp only [hζ, hS, ← ha, ← hb]
      field_simp

lemma ev_lt (F : Family D B f A I Vp Vm) (hT : T ∈ I) : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T :=
  Ioo_mem_nhdsLT (F.bp.I_pos T hT)

/-- `λ` in the tip chart, `h λ → 1`, and the system of `TipSys`. -/
theorem tipSys (F : Family D B f A I Vp Vm) (hT : T ∈ I) :
    TipSys T (fun t => hh Vp Vm (t, T)) (fun t => cc D A Vp Vm (t, T)) (fun t => lam Vp Vm (t, T))
      (fun t => bet B t - LL D A t ^ 2 / 3) (forcing D B f A)
      (bet B T - LL D A T ^ 2 / 3) (forcing D B f A T) := by
  have hT0 := F.bp.I_pos T hT
  obtain ⟨κ, ζ, sκ, -, -, -, k0, hc⟩ := F.tip_chart hT
  have lt := tendsto_line T
  -- `λ = σ exp(-κ/2)`
  have el : ∀ᶠ σ in 𝓝[>] (0 : ℝ), lam Vp Vm (T - σ ^ 2, T) = σ * Real.exp (-κ (σ, T) / 2) := by
    filter_upwards [lt.eventually hc, self_mem_nhdsWithin] with σ h1 hσ
    have hσ : 0 < σ := hσ
    simp only [lam]; rw [(h1 hσ).1]
    conv_rhs => rw [← Real.exp_log hσ, ← Real.exp_add, Real.exp_log hσ]
    congr 1; ring
  have l0 : Tendsto (fun t => lam Vp Vm (t, T)) (𝓝[<] T) (𝓝 0) := by
    refine tend_tip ?_
    have h1 : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h2 := h1.mul ((sκ.line.neg.div_const 2).rexp)
    rw [zero_mul] at h2
    exact h2.congr' (el.mono fun σ h => h.symm)
  -- `h λ` has a positive limit
  obtain ⟨L, L0, hL⟩ : ∃ L, 0 < L ∧ Tendsto (fun t => hh Vp Vm (t, T) * lam Vp Vm (t, T)) (𝓝[<] T) (𝓝 L) := by
    obtain ⟨R, hRp, hRm⟩ := F.tip T hT
    refine ⟨(R (0, T) + R (-0, T)) / 2 * Real.exp (-κ (0, T) / 2), ?_, tend_tip ?_⟩
    · have := hRp.2.1
      rw [neg_zero]; positivity
    · refine (((hRp.1.line.add hRm.1.line).div_const 2).mul ((sκ.line.neg.div_const 2).rexp)).congr' ?_
      filter_upwards [el, lt.eventually hRp.2.2, lt.eventually hRm.2.2, self_mem_nhdsWithin] with σ h1 h2 h3 hσ
      have hσ : 0 < σ := hσ
      simp only [hh]
      rw [h1, h2 hσ, h3 hσ]; field_simp
  have ev : ∀ᶠ t in 𝓝[<] T, 0 < hh Vp Vm (t, T) ∧ 0 < lam Vp Vm (t, T) ∧
      HasDerivAt (fun t => lam Vp Vm (t, T)) (-(hh Vp Vm (t, T) ^ 2 * lam Vp Vm (t, T))) t := by
    filter_upwards [F.ev_lt hT] with t ht using ⟨F.h_pos hT ht, lam_pos _, F.dlam hT ht⟩
  have L1 : L = 1 := by
    have a := lhop (F := fun t => T - t) (F' := fun _ => -1) (L := 1 / (2 * L ^ 2)) 2 two_ne_zero ev l0
      (Eventually.of_forall fun t => by simpa using (hasDerivAt_id t).const_sub T)
      (by
        have : Tendsto (fun t => T - t) (𝓝 T) (𝓝 (T - T)) := (continuous_const.sub continuous_id).tendsto T
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds)
      (by
        have := (tendsto_const_nhds (x := (1 : ℝ))).div ((hL.pow 2).const_mul 2) (by positivity)
        refine this.congr' ?_
        filter_upwards [ev] with t ⟨h1, h2, _⟩
        have := h1.ne'; have := h2.ne'
        simp only [Pi.div_apply]; push_cast; field_simp)
    have b : Tendsto (fun σ => (T - (T - σ ^ 2)) / lam Vp Vm (T - σ ^ 2, T) ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      rw [← k0]
      refine (sκ.line.rexp).congr' ?_
      filter_upwards [el, self_mem_nhdsWithin] with σ h1 hσ
      have hσ : 0 < σ := hσ
      rw [h1, sub_sub_cancel, mul_pow, ← Real.exp_nat_mul]
      push_cast
      rw [show (2 : ℝ) * (-κ (σ, T) / 2) = -κ (σ, T) by ring, Real.exp_neg]
      field_simp
    have h2 : 1 / (2 * L ^ 2) = 1 / 2 := by
      have t2 : Tendsto (fun σ : ℝ => T - σ ^ 2) (𝓝[>] 0) (𝓝[<] T) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : ContinuousAt (fun σ : ℝ => T - σ ^ 2) 0 := by fun_prop
          have := this.tendsto
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with σ hσ
          have : 0 < σ ^ 2 := pow_pos hσ 2
          exact (by linarith : T - σ ^ 2 < T)
      exact tendsto_nhds_unique (a.comp t2) b
    have h3 : L ^ 2 = 1 := by field_simp at h2; linarith
    nlinarith
  rw [L1] at hL
  have cont : ∀ {φ : ℝ → ℝ}, ContinuousAt φ T → Tendsto φ (𝓝[<] T) (𝓝 (φ T)) := fun h =>
    h.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨?_, (F.tip_limits hT).2.2.1, l0, hL, cont ?_, cont (forcing_der D B f A hT0).continuousAt⟩
  · filter_upwards [F.ev_lt hT] with t ht
    exact ⟨F.h_pos hT ht, lam_pos _, F.dh hT ht, (F.dc hT ht).congr_deriv (by simp only [kk]), F.dlam hT ht⟩
  · have h1 : T ≠ 0 := hT0.ne'
    have h2 : 2 * T ≠ 0 := by positivity
    unfold bet LL
    fun_prop (disch := assumption)

/-- **`M` at the tip.** -/
theorem MM_tip (F : Family D B f A I Vp Vm) (hT : T ∈ I) :
    Tendsto (fun t => MM Vp Vm (t, T) - 24 / 5 * -forcing D B f A T / lam Vp Vm (t, T)) (𝓝[<] T) (𝓝 0) := by
  have hT0 := F.bp.I_pos T hT
  obtain ⟨κ, ζ, sκ, sζ, fκ, fζ, k0, hc⟩ := F.tip_chart hT
  have S := F.tipSys hT
  have lt := tendsto_line T
  set C := 24 / 5 * -forcing D B f A T with hC
  -- the leading term
  have lead : Tendsto (fun t => MM Vp Vm (t, T) * lam Vp Vm (t, T)) (𝓝[<] T) (𝓝 C) := by
    refine lhop_top S.ev' S.l0 (F' := fun t => 6 * hh Vp Vm (t, T) ^ 2 *
      Real.sinh (2 * YY Vp Vm (t, T)) / lam Vp Vm (t, T) ^ 4) ?_ ?_
    · filter_upwards [F.ev_lt hT] with t ht using F.dM' hT ht
    · have Y0 := (F.tip_limits hT).1
      have Yl := S.Y_lim (Y := fun t => YY Vp Vm (t, T))
        (by filter_upwards [F.ev_lt hT] with t ht using F.dY hT ht) Y0
      have ds : ContinuousAt (dslope Real.sinh 0) 0 :=
        continuousAt_dslope_same.2 Real.differentiable_sinh.differentiableAt
      have d1 : dslope Real.sinh 0 0 = 1 := by rw [dslope_same, Real.deriv_sinh, Real.cosh_zero]
      have k : Tendsto (fun t => dslope Real.sinh 0 (2 * YY Vp Vm (t, T))) (𝓝[<] T) (𝓝 1) := by
        have := (ds.tendsto).comp (show Tendsto (fun t => 2 * YY Vp Vm (t, T)) (𝓝[<] T) (𝓝 0) by
          simpa using Y0.const_mul 2)
        rw [d1] at this; exact this
      have h1 := (Yl.mul k).const_mul 12
      have e : 12 * (2 * (-forcing D B f A T / 5) * 1) = C := by rw [hC]; ring
      rw [e] at h1
      refine h1.congr' ?_
      filter_upwards [F.ev_lt hT] with t ht
      have h2 := (F.h_pos hT ht).ne'
      have h3 := (lam_pos (Vp := Vp) (Vm := Vm) (t, T)).ne'
      have h4 : Real.sinh (2 * YY Vp Vm (t, T)) = 2 * YY Vp Vm (t, T) * dslope Real.sinh 0 (2 * YY Vp Vm (t, T)) := by
        have := sub_smul_dslope Real.sinh 0 (2 * YY Vp Vm (t, T))
        simpa using this.symm
      rw [h4]; field_simp; ring
  -- the chart of `M`
  set m : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 * dy ζ p + p.1 * dx ζ p / 2 -
    (p.1 ^ 2 * dy κ p + p.1 * dx κ p / 2) * ζ p with hm
  have f1 : Sm (fun p : ℝ × ℝ => p.1) (0, T) := contDiffAt_fst
  have sm : Sm m (0, T) := (((f1.pow 2).mul sζ.dy).add ((f1.mul sζ.dx).div_const 2)).sub
    ((((f1.pow 2).mul sκ.dy).add ((f1.mul sκ.dx).div_const 2)).mul sζ)
  have em : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < p.1 → MM Vp Vm (p.2 - p.1 ^ 2, p.2) = m p / p.1 ^ 4 := by
    filter_upwards [hc.eventually_nhds, sκ.ev, sζ.ev, F.bp.ev_tip hT] with p h1 h2 h3 h4 hp
    obtain ⟨hI, ht⟩ := h4 hp
    have hp0 : p.1 ≠ 0 := hp.ne'
    have pos : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.1 := (continuous_fst.tendsto p).eventually (lt_mem_nhds hp)
    have dp1 : HasDerivAt (fun s : ℝ => s) 1 p.1 := hasDerivAt_id p.1
    -- `ln K`
    have g1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => κ q - 2 * Real.log q.1) p :=
      h2.diff.sub ((differentiableAt_fst.log hp0).const_mul 2)
    have a1 := d_tip_at hp (by filter_upwards [h1, pos] with q a b using (a b).1) g1 (F.smK hI ht).diff
    have b1 := (hasDerivAt_x g1).unique ((hasDerivAt_x h2.diff).sub ((dp1.log hp0).const_mul 2))
    have b2 := (hasDerivAt_y g1).unique ((hasDerivAt_y h2.diff).sub_const (2 * Real.log p.1))
    -- `W`
    have g2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ζ q / q.1 ^ 2) p := by
      have e : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1 ^ 2) p := by fun_prop
      simp only [div_eq_mul_inv]
      exact h3.diff.mul (e.fun_inv (pow_ne_zero 2 hp0))
    have a2 := d_tip_at hp (by filter_upwards [h1, pos] with q a b using (a b).2) g2 (F.smW hI ht).diff
    have c1 := (hasDerivAt_x g2).unique ((hasDerivAt_x h3.diff).div (dp1.pow 2) (pow_ne_zero 2 hp0))
    have c2 := (hasDerivAt_y g2).unique ((hasDerivAt_y h3.diff).div_const (p.1 ^ 2))
    simp only [MM]
    rw [a1, a2, (h1.self_of_nhds hp).2, b1, b2, c1, c2]
    simp only [hm]
    field_simp
    norm_num
    ring
  have fm : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), m (-p.1, p.2) = -m p := by
    filter_upwards [fκ, fζ, flip_der sκ fκ, flip_der sζ fζ] with p h1 h2 h3 h4
    simp only [hm]; rw [h2, h3.1, h3.2, h4.1, h4.2]; ring
  -- `n = σ⁴ (M - C / λ)`
  set n : ℝ → ℝ := fun σ => m (σ, T) - C * σ ^ 3 * Real.exp (κ (σ, T) / 2) with hn
  have line : Tendsto (fun s : ℝ => ((s, T) : ℝ × ℝ)) (𝓝 0) (𝓝 (0, T)) := by
    have : ContinuousAt (fun s : ℝ => ((s, T) : ℝ × ℝ)) 0 := by fun_prop
    exact this.tendsto
  have an : AnalyticAt ℝ n 0 := by
    have l1 : ContDiffAt ℝ ω (fun s : ℝ => ((s, T) : ℝ × ℝ)) 0 := contDiffAt_id.prodMk contDiffAt_const
    have : ContDiffAt ℝ ω n 0 := (ContDiffAt.comp (g := m) (0 : ℝ) sm l1).sub
      ((contDiffAt_const.mul (contDiffAt_id.pow 3)).mul
        (((ContDiffAt.comp (g := κ) (0 : ℝ) sκ l1).div_const 2).exp))
    exact this.analyticAt
  have on : ∀ᶠ s in 𝓝 (0 : ℝ), n (-s) = -n s := by
    filter_upwards [line.eventually fm, line.eventually fκ] with s h1 h2
    have h1 : m (-s, T) = -m (s, T) := h1
    have h2 : κ (-s, T) = 1 * κ (s, T) := h2
    simp only [hn]; rw [h1, h2]; ring_nf
  have rel : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < σ ∧ (lam Vp Vm (T - σ ^ 2, T))⁻¹ = Real.exp (κ (σ, T) / 2) / σ ∧
      MM Vp Vm (T - σ ^ 2, T) = m (σ, T) / σ ^ 4 := by
    filter_upwards [lt.eventually hc, lt.eventually em, self_mem_nhdsWithin] with σ h1 h2 hσ
    have hσ : 0 < σ := hσ
    refine ⟨hσ, ?_, h2 hσ⟩
    simp only [lam]; rw [(h1 hσ).1, ← Real.exp_neg]
    have e : Real.exp (κ (σ, T) / 2) / σ = Real.exp (κ (σ, T) / 2 - Real.log σ) := by
      rw [Real.exp_sub, Real.exp_log hσ]
    rw [e]; congr 1; ring
  have t2 : Tendsto (fun σ : ℝ => T - σ ^ 2) (𝓝[>] 0) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun σ : ℝ => T - σ ^ 2) 0 := by fun_prop
      have := this.tendsto
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have : 0 < σ ^ 2 := pow_pos hσ 2
      exact (by linarith : T - σ ^ 2 < T)
  have h3 : Tendsto (fun s => n s / s ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h := ((lead.comp t2).sub_const C).mul ((sκ.line.div_const 2).rexp)
    rw [sub_self, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [rel] with σ ⟨hσ, h1, h2⟩
    have e : lam Vp Vm (T - σ ^ 2, T) = σ / Real.exp (κ (σ, T) / 2) := by rw [← inv_inj, h1, inv_div]
    simp only [Function.comp_apply, hn]
    rw [h2, e]
    have := (Real.exp_pos (κ (σ, T) / 2)).ne'
    field_simp
  refine tend_tip ((odd_order an on h3).congr' ?_)
  filter_upwards [rel] with σ ⟨hσ, h1, h2⟩
  rw [h2, div_eq_mul_inv C, h1]
  simp only [hn]; field_simp

end Family
end Gasull3.Upper
