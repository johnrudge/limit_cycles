module

public import Gasull3.Upper.Smooth

/-!
# One branch: the derivative `q = -∂V/∂T` of a solution in the half-length

`V(t, T)` solves `V' = V³ + β V + ε (f - L V²)` on `0 < t < T`, `L = D - A/t`, `β = B + 1/(2t)`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper

noncomputable def LL (D A t : ℝ) : ℝ := D - A / t
noncomputable def bet (B t : ℝ) : ℝ := B + 1 / (2 * t)

/-- A branch of solutions, smooth in time and half-length. -/
structure Branch (ε D B f A : ℝ) (I : Set ℝ) (V : ℝ × ℝ → ℝ) : Prop where
  I_open : IsOpen I
  I_pos : ∀ T ∈ I, 0 < T
  sm : ∀ T ∈ I, ∀ t ∈ Ioo 0 T, Sm V (t, T)
  pos : ∀ T ∈ I, ∀ t ∈ Ioo 0 T, 0 < V (t, T)
  ode : ∀ T ∈ I, ∀ t ∈ Ioo 0 T,
    dx V (t, T) = V (t, T) ^ 3 + bet B t * V (t, T) + ε * (f - LL D A t * V (t, T) ^ 2)

/-- `R` describes `V` near the tip `T₀`: `V = R(σ, T) / σ` with `σ = √(T - t)`. -/
def TipChart (V R : ℝ × ℝ → ℝ) (T₀ : ℝ) : Prop :=
  Sm R (0, T₀) ∧ 0 < R (0, T₀) ∧
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.1 → V (p.2 - p.1 ^ 2, p.2) = R p / p.1

/-- `Z` describes `V` near `t = 0`: `V = x Z(x, T)` with `x = √(2t)`. -/
def ZeroChart (V Z : ℝ × ℝ → ℝ) (T₀ : ℝ) : Prop :=
  Sm Z (0, T₀) ∧ 0 < Z (0, T₀) ∧
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.1 → V (p.1 ^ 2 / 2, p.2) = p.1 * Z p

/-- `q = K(σ, T) / (2 σ³)` near the tip. -/
noncomputable def KK (R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := R p - p.1 * dx R p - 2 * p.1 ^ 2 * dy R p

lemma tendsto_line (T₀ : ℝ) : Tendsto (fun s : ℝ => ((s, T₀) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, T₀)) := by
  have : ContinuousAt (fun s : ℝ => ((s, T₀) : ℝ × ℝ)) 0 := by fun_prop
  exact this.tendsto.mono_left nhdsWithin_le_nhds

namespace Branch

variable {ε D B f A : ℝ} {I : Set ℝ} {V R Z : ℝ × ℝ → ℝ} {T T₀ t : ℝ}

theorem ev_mem (b : Branch ε D B f A I V) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t, T), p.2 ∈ I ∧ p.1 ∈ Ioo 0 p.2 := by
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, T), p.2 ∈ I :=
    (continuous_snd.tendsto _).eventually (b.I_open.mem_nhds hT)
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, T), 0 < p.1 :=
    (continuous_fst.tendsto _).eventually (lt_mem_nhds ht.1)
  have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, T), p.1 < p.2 :=
    continuous_fst.continuousAt.eventually_lt continuous_snd.continuousAt ht.2
  filter_upwards [h1, h2, h3] with p a b c using ⟨a, b, c⟩

theorem ode' (b : Branch ε D B f A I V) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => V (s, T))
      (V (t, T) ^ 3 + bet B t * V (t, T) + ε * (f - LL D A t * V (t, T) ^ 2)) t := by
  rw [← b.ode T hT t ht]; exact hasDerivAt_x (b.sm T hT t ht).diff

/-- The linearised equation. -/
theorem dq (b : Branch ε D B f A I V) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => -dy V (s, T))
      (-dy V (t, T) * (3 * V (t, T) ^ 2 + bet B t - 2 * ε * LL D A t * V (t, T))) t := by
  have hs := b.sm T hT t ht
  have h1 := (hasDerivAt_x hs.dy.diff).neg
  refine h1.congr_deriv ?_
  rw [dx_dy hs]
  have h2 : HasDerivAt (fun r => dx V (t, r)) (dy (dx V) (t, T)) T := hasDerivAt_y hs.dx.diff
  have h3 : HasDerivAt (fun r => V (t, r)) (dy V (t, T)) T := hasDerivAt_y hs.diff
  have h4 : (fun r => dx V (t, r)) =ᶠ[𝓝 T]
      fun r => V (t, r) ^ 3 + bet B t * V (t, r) + ε * (f - LL D A t * V (t, r) ^ 2) := by
    have hc : ContinuousAt (fun r : ℝ => ((t, r) : ℝ × ℝ)) T := by fun_prop
    filter_upwards [hc.eventually (b.ev_mem hT ht)] with r hr
    exact b.ode r hr.1 t hr.2
  have h5 := ((h3.pow 3).add (h3.const_mul (bet B t))).add
    ((((h3.pow 2).const_mul (LL D A t)).const_sub f).const_mul ε)
  rw [h2.unique (h5.congr_of_eventuallyEq h4)]
  norm_num
  ring

/-- Points near the tip are in the domain. -/
theorem ev_tip (b : Branch ε D B f A I V) (hT : T₀ ∈ I) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.1 → p.2 ∈ I ∧ p.2 - p.1 ^ 2 ∈ Ioo 0 p.2 := by
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), p.2 ∈ I :=
    (continuous_snd.tendsto _).eventually (b.I_open.mem_nhds hT)
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.2 - p.1 ^ 2 := by
    have : Continuous fun p : ℝ × ℝ => p.2 - p.1 ^ 2 := by fun_prop
    exact (this.tendsto _).eventually (lt_mem_nhds (by simpa using b.I_pos T₀ hT))
  filter_upwards [h1, h2] with p a c hp
  exact ⟨a, c, by have := pow_pos hp 2; linarith⟩

theorem ev_zero (b : Branch ε D B f A I V) (hT : T₀ ∈ I) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.1 → p.2 ∈ I ∧ p.1 ^ 2 / 2 ∈ Ioo 0 p.2 := by
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), p.2 ∈ I :=
    (continuous_snd.tendsto _).eventually (b.I_open.mem_nhds hT)
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.2 - p.1 ^ 2 / 2 := by
    have : Continuous fun p : ℝ × ℝ => p.2 - p.1 ^ 2 / 2 := by fun_prop
    exact (this.tendsto _).eventually (lt_mem_nhds (by simpa using b.I_pos T₀ hT))
  filter_upwards [h1, h2] with p a c hp
  exact ⟨a, by positivity, by linarith⟩

/-- `q` near the tip. -/
theorem q_tip (b : Branch ε D B f A I V) (hT : T₀ ∈ I) (hR : TipChart V R T₀) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.1 →
      -dy V (p.2 - p.1 ^ 2, p.2) = KK R p / (2 * p.1 ^ 3) := by
  obtain ⟨hs, _, he⟩ := hR
  filter_upwards [he.eventually_nhds, hs.ev, b.ev_tip hT] with p h1 h2 h3 hp
  obtain ⟨hpI, hpt⟩ := h3 hp
  set σ := p.1
  set τ := p.2 - σ ^ 2 with hτ
  have e1 : √(p.2 - τ) = σ := by rw [hτ, sub_sub_cancel]; exact Real.sqrt_sq hp.le
  have dσ : HasDerivAt (fun r => √(r - τ)) (1 / (2 * σ)) p.2 := by
    have := ((hasDerivAt_id p.2).sub_const τ).sqrt (by rw [hτ]; simpa using hp.ne')
    simpa [e1] using this
  have hc : ContinuousAt (fun r => ((√(r - τ), r) : ℝ × ℝ)) p.2 :=
    dσ.continuousAt.prodMk continuousAt_id
  have ht : Tendsto (fun r => ((√(r - τ), r) : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) := by
    have := hc.tendsto; rwa [e1] at this
  have ev : (fun r => V (τ, r)) =ᶠ[𝓝 p.2] fun r => R (√(r - τ), r) / √(r - τ) := by
    filter_upwards [ht.eventually h1, lt_mem_nhds hpt.2] with r a c
    have hpos : 0 < √(r - τ) := Real.sqrt_pos.2 (by linarith)
    have := a hpos
    rw [Real.sq_sqrt (by linarith), sub_sub_cancel] at this
    exact this
  have d1 := chain (p := p) h2.diff dσ (hasDerivAt_id p.2) (by rw [e1]; rfl)
  have d2 := (d1.div dσ (by rw [e1]; exact hp.ne')).congr_of_eventuallyEq ev
  have d3 : HasDerivAt (fun r => V (τ, r)) (dy V (τ, p.2)) p.2 :=
    hasDerivAt_y (p := (τ, p.2)) (b.sm _ hpI _ hpt).diff
  rw [d3.unique d2]
  simp only [e1, id]
  unfold KK
  have hσ : σ ≠ 0 := hp.ne'
  have e2 : R (σ, p.2) = R p := rfl
  rw [e2]
  field_simp
  ring

/-- Derivatives through the tip coordinate. -/
theorem _root_.Gasull3.Upper.d_tip {Φ Ψ : ℝ × ℝ → ℝ} {T₀ : ℝ}
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.1 → Φ (p.2 - p.1 ^ 2, p.2) = Ψ p)
    (hΨ : Sm Ψ (0, T₀))
    (hΦ : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.1 → DifferentiableAt ℝ Φ (p.2 - p.1 ^ 2, p.2)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.1 →
      dx Φ (p.2 - p.1 ^ 2, p.2) = -(dx Ψ p / (2 * p.1)) ∧
      dy Φ (p.2 - p.1 ^ 2, p.2) = dy Ψ p + dx Ψ p / (2 * p.1) := by
  filter_upwards [h.eventually_nhds, hΨ.ev, hΦ] with p h1 h2 h3 hp
  have hd := h3 hp
  have hp0 : p.1 ≠ 0 := hp.ne'
  have a1 : HasDerivAt (fun s => p.2 - s ^ 2) (-(2 * p.1)) p.1 :=
    ((hasDerivAt_pow 2 p.1).const_sub p.2).congr_deriv (by norm_num)
  have a2 : HasDerivAt (fun r => r - p.1 ^ 2) 1 p.2 := (hasDerivAt_id p.2).sub_const _
  have c1 := chain hd a1 (hasDerivAt_const p.1 p.2) rfl
  have c2 := chain hd a2 (hasDerivAt_id p.2) rfl
  have e1 : (fun s => Φ (p.2 - s ^ 2, p.2)) =ᶠ[𝓝 p.1] fun s => Ψ (s, p.2) := by
    have hc : Tendsto (fun s => ((s, p.2) : ℝ × ℝ)) (𝓝 p.1) (𝓝 p) := by
      have : ContinuousAt (fun s => ((s, p.2) : ℝ × ℝ)) p.1 := by fun_prop
      exact this.tendsto
    filter_upwards [hc.eventually h1, lt_mem_nhds hp] with s a b using a b
  have e2 : (fun r => Φ (r - p.1 ^ 2, r)) =ᶠ[𝓝 p.2] fun r => Ψ (p.1, r) := by
    have hc : Tendsto (fun r => ((p.1, r) : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) := by
      have : ContinuousAt (fun r => ((p.1, r) : ℝ × ℝ)) p.2 := by fun_prop
      exact this.tendsto
    filter_upwards [hc.eventually h1] with s a using a hp
  have u1 := c1.unique ((hasDerivAt_x h2.diff).congr_of_eventuallyEq e1)
  have u2 := c2.unique ((hasDerivAt_y h2.diff).congr_of_eventuallyEq e2)
  have r1 : dx Φ (p.2 - p.1 ^ 2, p.2) = -(dx Ψ p / (2 * p.1)) := by
    field_simp
    linarith
  refine ⟨r1, ?_⟩
  rw [r1] at u2
  linarith

/-- `q > 0`. -/
theorem q_pos (b : Branch ε D B f A I V) (hT : T ∈ I) (hR : TipChart V R T) :
    ∀ t ∈ Ioo 0 T, 0 < -dy V (t, T) := by
  have hT0 := b.I_pos T hT
  -- positive near the tip
  have hK : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < KK R p := by
    have hc : ContinuousAt (KK R) (0, T) := by
      have a := hR.1.continuousAt
      have a1 := hR.1.dx.continuousAt
      have a2 := hR.1.dy.continuousAt
      unfold KK; fun_prop
    refine hc.eventually (lt_mem_nhds ?_)
    simpa [KK] using hR.2.1
  obtain ⟨σ, ⟨h1, h2⟩, h3, hσ⟩ := ((((tendsto_line T).eventually (b.q_tip hT hR)).and
    ((tendsto_line T).eventually hK)).and (((tendsto_line T).eventually (b.ev_tip hT)).and
      self_mem_nhdsWithin)).exists
  have hσ' : 0 < σ := hσ
  have hs := (h3 hσ').2
  refine linear_pos (fun t ht => b.dq hT ht) ?_ hs ?_
  · have hV : ContinuousOn (fun s => V (s, T)) (Ioo 0 T) := fun t ht =>
      (b.ode' hT ht).continuousAt.continuousWithinAt
    have h0 : ∀ t ∈ Ioo 0 T, t ≠ 0 := fun t ht => ht.1.ne'
    have h0' : ∀ t ∈ Ioo 0 T, 2 * t ≠ 0 := fun t ht => by have := ht.1; positivity
    have key : ∀ z : ℝ → ℝ, ContinuousOn z (Ioo 0 T) → ContinuousOn (fun t => 3 * z t ^ 2 +
        (B + 1 / (2 * t)) - 2 * ε * (D - A / t) * z t) (Ioo 0 T) := fun z hz => by
      fun_prop (disch := assumption)
    exact key _ hV
  · have := h1 hσ'
    rw [this]
    exact div_pos h2 (by positivity)

/-- `q` near `t = 0`. -/
theorem q_zero (b : Branch ε D B f A I V) (hT : T₀ ∈ I) (hZ : ZeroChart V Z T₀) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.1 → dy V (p.1 ^ 2 / 2, p.2) = p.1 * dy Z p := by
  obtain ⟨hs, _, he⟩ := hZ
  filter_upwards [he.eventually_nhds, hs.ev, b.ev_zero hT] with p h1 h2 h3 hp
  obtain ⟨hpI, hpt⟩ := h3 hp
  have hc : Tendsto (fun r => ((p.1, r) : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) := by
    have : ContinuousAt (fun r => ((p.1, r) : ℝ × ℝ)) p.2 := by fun_prop
    exact this.tendsto
  have ev : (fun r => V (p.1 ^ 2 / 2, r)) =ᶠ[𝓝 p.2] fun r => p.1 * Z (p.1, r) := by
    filter_upwards [hc.eventually h1] with r a using a hp
  have d1 := ((hasDerivAt_y h2.diff).const_mul p.1).congr_of_eventuallyEq ev
  exact (hasDerivAt_y (p := (p.1 ^ 2 / 2, p.2)) (b.sm _ hpI _ hpt).diff).unique d1

/-- `∂Z/∂T < 0` also at `x = 0`. -/
theorem dyZ_neg (b : Branch ε D B f A I V) (hT : T ∈ I) (hR : TipChart V R T)
    (hZ : ZeroChart V Z T) : dy Z (0, T) < 0 := by
  set a : ℝ → ℝ := fun x => -dy Z (x, T) with ha
  -- the logarithmic derivative of `a`, a bounded function
  set m : ℝ → ℝ := fun x => 3 * x ^ 3 * Z (x, T) ^ 2 + B * x -
    2 * ε * (D * x ^ 2 * Z (x, T) - 2 * A * Z (x, T)) with hm
  have hl := tendsto_line T
  have hsZ := (hl.eventually hZ.1.ev)
  have cZ : ContinuousAt (fun x => Z (x, T)) 0 := by
    have : ContinuousAt (fun s : ℝ => ((s, T) : ℝ × ℝ)) 0 := by fun_prop
    exact ContinuousAt.comp (f := fun s : ℝ => ((s, T) : ℝ × ℝ)) hZ.1.continuousAt this
  have ca : ContinuousAt a 0 := by
    have : ContinuousAt (fun s : ℝ => ((s, T) : ℝ × ℝ)) 0 := by fun_prop
    exact (ContinuousAt.comp (f := fun s : ℝ => ((s, T) : ℝ × ℝ)) hZ.1.dy.continuousAt this).neg
  have cm : ContinuousAt m 0 := by
    have key : ∀ z : ℝ → ℝ, ContinuousAt z 0 → ContinuousAt (fun x => 3 * x ^ 3 * z x ^ 2 + B * x -
        2 * ε * (D * x ^ 2 * z x - 2 * A * z x)) 0 := fun z hz => by fun_prop
    exact key _ cZ
  -- bound for `m`
  obtain ⟨C, hC0, hC⟩ : ∃ C > 0, ∀ᶠ x in 𝓝 (0 : ℝ), |m x| ≤ C := by
    refine ⟨|m 0| + 1, by positivity, ?_⟩
    filter_upwards [cm.abs.eventually (gt_mem_nhds (lt_add_one |m 0|))] with x hx using hx.le
  have good : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ |m x| ≤ C ∧ 0 < a x ∧ HasDerivAt a (a x * m x) x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hC, hsZ, hl.eventually (b.ev_zero hT),
      hl.eventually (b.q_zero hT hZ), (hl.eventually hZ.2.2.eventually_nhds),
      hl.eventually (b.q_zero hT hZ).eventually_nhds] with x hx h1 h2 h3 h4 h5 h6
    have hx : 0 < x := hx
    obtain ⟨_, ht⟩ := h3 hx
    have q0 := b.q_pos hT hR _ ht
    have e4 := h4 hx
    have eV : V (x ^ 2 / 2, T) = x * Z (x, T) := h5.self_of_nhds hx
    have ax : 0 < a x := by
      rw [e4] at q0
      have : 0 < x * a x := by simp only [ha]; linarith
      exact (mul_pos_iff_of_pos_left hx).1 this
    refine ⟨hx, h1, ax, ?_⟩
    -- `a x = q(x²/2) / x`
    have hc : ContinuousAt (fun s : ℝ => ((s, T) : ℝ × ℝ)) x := by fun_prop
    have ev : a =ᶠ[𝓝 x] fun s => -dy V (s ^ 2 / 2, T) / s := by
      filter_upwards [hc.eventually h6, lt_mem_nhds hx] with s hs hs0
      have := hs hs0
      rw [this]
      have := hs0.ne'
      simp only [ha]; field_simp
    have d0 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) x x := by
      refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
      norm_num
    have d1 := (b.dq hT ht).comp x d0
    have d2 := (d1.div (hasDerivAt_id x) hx.ne').congr_of_eventuallyEq ev
    refine d2.congr_deriv ?_
    simp only [Function.comp_apply, id, e4, eV, bet, LL, ha, hm]
    have := hx.ne'
    field_simp
    ring
  obtain ⟨δ, hδ, hg⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show (0:ℝ) < 1 by norm_num)).1 good
  have hδ : 0 < δ := hδ
  -- `a(x) e^{C x}` is monotone, so `a(x) ≥ a(δ/2) e^{-C δ}`... use the reverse monotonicity
  have mono : AntitoneOn (fun x => a x * Real.exp (-(C * x))) (Ioo 0 δ) := by
    have dd : ∀ x ∈ Ioo 0 δ, HasDerivAt (fun x => a x * Real.exp (-(C * x)))
        (a x * m x * Real.exp (-(C * x)) + a x * (Real.exp (-(C * x)) * -(C * 1))) x := fun x hx =>
      (hg hx).2.2.2.mul (((hasDerivAt_id x).const_mul C).neg.exp)
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 δ)
      (fun x hx => (dd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx := interior_subset hx
    rw [(dd x hx).deriv]
    have h1 := (abs_le.1 (hg hx).2.1).2
    have h2 := mul_pos (hg hx).2.2.1 (Real.exp_pos (-(C * x)))
    nlinarith
  have hmid : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  set κ := a (δ / 2) * Real.exp (-(C * (δ / 2))) with hκ
  have κpos : 0 < κ := mul_pos (hg hmid).2.2.1 (Real.exp_pos _)
  have low : ∀ᶠ x in 𝓝[>] (0 : ℝ), κ ≤ a x := by
    filter_upwards [Ioo_mem_nhdsGT hmid.1] with x hx
    have hx' : x ∈ Ioo 0 δ := ⟨hx.1, hx.2.trans hmid.2⟩
    have h1 := mono hx' hmid hx.2.le
    have h2 : a x * Real.exp (-(C * x)) ≤ a x := by
      have : Real.exp (-(C * x)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_pos hC0 hx.1; linarith)
      nlinarith [(hg hx').2.2.1]
    exact h1.trans h2
  have : κ ≤ a 0 := ge_of_tendsto (ca.tendsto.mono_left nhdsWithin_le_nhds) low
  simp only [ha] at this
  linarith

end Branch
end Gasull3.Upper
