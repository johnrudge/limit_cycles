module

public import Gasull3.Upper.TipFlow

/-! # The chart at the tip, constructed from the planar flow -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper

/-- For every `T₀ > 0` there is an analytic `R` near `(0, T₀)`, positive there, such that
`z(ξ) = R(ς s, T) / (s ξ)`, `s = √(T - ξ²/2)`, solves the equation for `ς = ±1`. -/
theorem exists_tip (D B f A : ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ R : ℝ × ℝ → ℝ, Sm R (0, T₀) ∧ 0 < R (0, T₀) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), ∀ ς : ℝ, (ς = 1 ∨ ς = -1) → ∀ s ξ : ℝ, 0 < s → 0 < ξ →
        p.1 = ς * s → ξ ^ 2 / 2 = p.2 - s ^ 2 →
        HasDerivAt (fun x => R (ς * √(p.2 - x ^ 2 / 2), p.2) / (√(p.2 - x ^ 2 / 2) * x))
          (Prhs ς D B f A ξ (R (ς * s, p.2) / (s * ξ))) ξ := by
  set X₀ := √(2 * T₀) with hX₀
  have X0 : 0 < X₀ := Real.sqrt_pos.2 (by linarith)
  obtain ⟨b, c, sb, sc, b0, c0, hbc⟩ := tip_flow D B f A X₀
  have f1 : Sm (fun p : ℝ × ℝ => p.1) (0, X₀) := contDiffAt_fst
  have f2 : Sm (fun p : ℝ × ℝ => p.2) (0, X₀) := contDiffAt_snd
  set G : ℝ × ℝ → ℝ := fun p => -(p.2 * c p + p.1 ^ 2 * c p ^ 2 / 2) with hG
  have sG : Sm G (0, X₀) := ((f2.mul sc).add (((f1.pow 2).mul (sc.pow 2)).div_const 2)).neg
  have G0 : 0 < G (0, X₀) := by
    simp only [hG, c0]
    have : 0 < X₀ ^ 4 := by positivity
    nlinarith
  set S : ℝ × ℝ → ℝ := fun p => √(G p) with hS
  have sS : Sm S (0, X₀) := sG.sqrt G0.ne'
  have S0 : 0 < S (0, X₀) := Real.sqrt_pos.2 G0
  -- the equation for `η`
  have sX : ContDiffAt ℝ ω (fun p : ℝ × ℝ => √(2 * p.2)) (0, T₀) :=
    (contDiffAt_const.mul contDiffAt_snd).sqrt (by simp only; linarith)
  set F : (ℝ × ℝ) × ℝ → ℝ := fun q => q.2 * S (q.2, √(2 * q.1.2)) - q.1.1 with hF
  have cF : ContDiffAt ℝ ω F ((0, T₀), 0) := by
    have h1 : ContDiffAt ℝ ω (fun q : (ℝ × ℝ) × ℝ => ((q.2, √(2 * q.1.2)) : ℝ × ℝ)) ((0, T₀), 0) :=
      contDiffAt_snd.prodMk (ContDiffAt.comp (g := fun p : ℝ × ℝ => √(2 * p.2)) ((0, T₀), (0 : ℝ)) sX
        contDiffAt_fst)
    have h2 : ContDiffAt ℝ ω (fun q : (ℝ × ℝ) × ℝ => S (q.2, √(2 * q.1.2))) ((0, T₀), 0) :=
      ContDiffAt.comp (g := S) ((0, T₀), (0 : ℝ)) sS h1
    exact (contDiffAt_snd.mul h2).sub (contDiffAt_fst.fst)
  have F0 : F ((0, T₀), 0) = 0 := by simp [hF]
  have inv : (fderiv ℝ F ((0, T₀), 0) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have h1 : HasFDerivAt (fun v => F ((0, T₀), v))
        (fderiv ℝ F ((0, T₀), 0) ∘L .inr ℝ (ℝ × ℝ) ℝ) 0 :=
      (cF.differentiableAt (by simp)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right (0, T₀) 0)
    have h2 : HasDerivAt (fun v : ℝ => F ((0, T₀), v)) (S (0, X₀)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_x sS.diff)).sub_const 0
      refine this.congr_deriv ?_
      simp
    have h3 := h1.unique h2.hasFDerivAt
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ S0.ne'), ?_⟩
    rw [h3]; ext; simp
  set h := cF.implicitFunction (by simp) inv with hh
  have h0 : h (0, T₀) = 0 := cF.implicitFunction_apply_self (by simp) inv
  have sh : Sm h (0, T₀) := cF.contDiffAt_implicitFunction (by simp) inv
  have eh : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), h p * S (h p, √(2 * p.2)) = p.1 := by
    have := cF.eventually_apply_implicitFunction (by simp) inv
    rw [F0] at this
    exact this.mono fun p hp => sub_eq_zero.1 hp
  set κ : ℝ × ℝ → ℝ × ℝ := fun p => (h p, √(2 * p.2)) with hκ
  have κ0 : κ (0, T₀) = (0, X₀) := by simp only [hκ, h0]; rfl
  have sκ : ContDiffAt ℝ ω κ (0, T₀) := sh.prodMk sX
  have tκ : Tendsto κ (𝓝 (0, T₀)) (𝓝 (0, X₀)) := by
    have := sκ.continuousAt.tendsto; rwa [κ0] at this
  set x : ℝ × ℝ → ℝ := fun q => q.2 + q.1 ^ 2 * c q with hx
  have sx : Sm x (0, X₀) := f2.add ((f1.pow 2).mul sc)
  have x0 : x (0, X₀) = X₀ := by simp [hx]
  have b0' : b (0, X₀) < 0 := by rw [b0]; have : 0 < X₀ ^ 3 := by positivity
                                 linarith
  set R' : ℝ × ℝ → ℝ := fun q => -(x q * S q / b q) with hR'
  have sR' : Sm R' (0, X₀) := ((sx.mul sS).div sb b0'.ne).neg
  refine ⟨fun p => R' (κ p), ?_, ?_, ?_⟩
  · exact ContDiffAt.comp (g := R') (0, T₀) (by rw [κ0]; exact sR') sκ
  · change 0 < R' (κ (0, T₀))
    rw [κ0]; simp only [hR', x0]
    rw [← div_neg]; exact div_pos (mul_pos X0 S0) (by linarith)
  -- facts holding near the tip
  have good : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), h p * S (κ p) = p.1 ∧ 0 < x (κ p) ∧ b (κ p) < 0 ∧
      0 < G (κ p) ∧ 0 < p.2 := by
    filter_upwards [eh, tκ.eventually (sx.continuousAt.eventually (lt_mem_nhds (by rw [x0]; exact X0))),
      tκ.eventually (sb.continuousAt.eventually (gt_mem_nhds b0')),
      tκ.eventually (sG.continuousAt.eventually (lt_mem_nhds G0)),
      (continuous_snd.tendsto ((0, T₀) : ℝ × ℝ)).eventually (lt_mem_nhds hT₀)] with p a1 a2 a3 a4 a5
      using ⟨a1, a2, a3, a4, a5⟩
  -- `x² / 2 = T - σ²`
  have xsq : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), x (κ p) ^ 2 / 2 = p.2 - p.1 ^ 2 := by
    filter_upwards [good] with p ⟨a1, _, _, a4, a5⟩
    have e1 : p.1 ^ 2 = h p ^ 2 * G (κ p) := by
      rw [← a1, mul_pow, show S (κ p) = √(G (κ p)) from rfl, Real.sq_sqrt a4.le]
    have e2 : √(2 * p.2) ^ 2 = 2 * p.2 := Real.sq_sqrt (by linarith)
    rw [e1]
    simp only [hx, hG, hκ]
    linear_combination e2 / 2
  filter_upwards [good.eventually_nhds, xsq.eventually_nhds, tκ.eventually hbc, sh.ev] with p g1 g2 g3 g4
  intro ς hς s ξ hs hξ hp hsq
  obtain ⟨σ, T⟩ := p
  simp only at hp hsq g1 g2 g3 g4 ⊢
  have hς2 : ς ^ 2 = 1 := by rcases hς with h | h <;> rw [h] <;> norm_num
  have hς0 : ς ≠ 0 := by rcases hς with h | h <;> rw [h] <;> norm_num
  have hσ0 : σ ≠ 0 := by rw [hp]; exact mul_ne_zero hς0 hs.ne'
  obtain ⟨a1, a2, a3, a4, a5⟩ := g1.self_of_nhds
  simp only at a1
  have hh0 : h (σ, T) ≠ 0 := fun e => hσ0 (by rw [← a1, e, zero_mul])
  have hS0 : S (κ (σ, T)) ≠ 0 := (Real.sqrt_pos.2 a4).ne'
  have hs' : √(T - ξ ^ 2 / 2) = s := by rw [hsq, sub_sub_cancel, Real.sqrt_sq hs.le]
  have hξx : x (κ (σ, T)) = ξ := by
    have := g2.self_of_nhds
    simp only at this
    have h3 : x (κ (σ, T)) ^ 2 = ξ ^ 2 := by
      rw [hp] at this ⊢
      rw [mul_pow, hς2, one_mul] at this; linarith
    exact (sq_eq_sq₀ a2.le hξ.le).1 h3
  obtain ⟨d1, d2⟩ := g3 hh0
  set y := h (σ, T) * b (κ (σ, T)) with hy
  have hy0 : y ≠ 0 := mul_ne_zero hh0 a3.ne
  -- derivative of `h` in `σ`
  set h' := dx h (σ, T)
  have dh : HasDerivAt (fun r => h (r, T)) h' σ := hasDerivAt_x g4.diff
  have dx1 : HasDerivAt (fun r => x (κ (r, T))) (y * h') σ :=
    HasDerivAt.comp (h₂ := fun η => √(2 * T) + η ^ 2 * c (η, √(2 * T))) σ d1 dh
  have dy1 : HasDerivAt (fun r => h (r, T) * b (κ (r, T))) (gg D B f A ξ y * h') σ := by
    have := HasDerivAt.comp (h₂ := fun η => η * b (η, √(2 * T))) σ d2 dh
    rw [show (κ (σ, T)).2 + (κ (σ, T)).1 ^ 2 * c (κ (σ, T)) = ξ from hξx] at this
    exact this
  have hrel : ξ * (y * h') = -(2 * σ) := by
    have u1 := (dx1.pow 2).div_const 2
    have tl : Tendsto (fun r : ℝ => ((r, T) : ℝ × ℝ)) (𝓝 σ) (𝓝 (σ, T)) := by
      have : ContinuousAt (fun r : ℝ => ((r, T) : ℝ × ℝ)) σ := by fun_prop
      exact this.tendsto
    have u2 : HasDerivAt (fun r => T - r ^ 2) (-(2 * σ)) σ :=
      ((hasDerivAt_pow 2 σ).const_sub T).congr_deriv (by norm_num)
    have := u1.unique (u2.congr_of_eventuallyEq (tl.eventually g2))
    rw [hξx] at this
    rw [← this]; norm_num; ring
  -- derivative of `s` in `ξ`
  have ds : HasDerivAt (fun x => ς * √(T - x ^ 2 / 2)) (ς * (-ξ / (2 * s))) ξ := by
    have u := ((((hasDerivAt_pow 2 ξ).div_const 2).const_sub T).sqrt
      (by rw [hsq, sub_sub_cancel]; positivity)).const_mul ς
    refine u.congr_deriv ?_
    rw [hs']; norm_num
  have hσ' : ς * √(T - ξ ^ 2 / 2) = σ := by rw [hs', hp]
  have dyx : HasDerivAt (fun x => h (ς * √(T - x ^ 2 / 2), T) * b (κ (ς * √(T - x ^ 2 / 2), T)))
      (gg D B f A ξ y / y) ξ := by
    have := HasDerivAt.comp (h₂ := fun r => h (r, T) * b (κ (r, T))) ξ (by rw [hσ']; exact dy1) ds
    refine this.congr_deriv ?_
    have : h' = -(2 * σ) / (ξ * y) := by field_simp; linarith
    rw [this, hp]
    field_simp
    linear_combination (gg D B f A ξ y) * hς2
  -- near `ξ` the function is `-ς / y`
  have hform : ∀ s₁ ξ₁ : ℝ, 0 < s₁ → 0 < ξ₁ → h (ς * s₁, T) * S (κ (ς * s₁, T)) = ς * s₁ →
      x (κ (ς * s₁, T)) = ξ₁ → b (κ (ς * s₁, T)) ≠ 0 → h (ς * s₁, T) ≠ 0 →
      R' (κ (ς * s₁, T)) / (s₁ * ξ₁) = -ς / (h (ς * s₁, T) * b (κ (ς * s₁, T))) := by
    intro s₁ ξ₁ k1 k2 k3 k4 k5 k6
    simp only [hR']
    rw [k4]
    have : S (κ (ς * s₁, T)) = ς * s₁ / h (ς * s₁, T) := by rw [eq_div_iff k6]; linarith
    rw [this]
    field_simp
  have ev : (fun x => R' (κ (ς * √(T - x ^ 2 / 2), T)) / (√(T - x ^ 2 / 2) * x)) =ᶠ[𝓝 ξ]
      fun x => -ς / (h (ς * √(T - x ^ 2 / 2), T) * b (κ (ς * √(T - x ^ 2 / 2), T))) := by
    have tl : Tendsto (fun x => ((ς * √(T - x ^ 2 / 2), T) : ℝ × ℝ)) (𝓝 ξ) (𝓝 (σ, T)) := by
      have : ContinuousAt (fun x => ((ς * √(T - x ^ 2 / 2), T) : ℝ × ℝ)) ξ := by fun_prop
      have := this.tendsto
      rwa [hσ'] at this
    have hpos : ∀ᶠ x in 𝓝 ξ, 0 < T - x ^ 2 / 2 := by
      have : ContinuousAt (fun x => T - x ^ 2 / 2) ξ := by fun_prop
      exact this.eventually (lt_mem_nhds (by
        simp only; rw [hsq, sub_sub_cancel]; positivity))
    filter_upwards [tl.eventually g1, tl.eventually g2, hpos, lt_mem_nhds hξ]
      with r ⟨k1, k2, k3, _, _⟩ k4 k5 k6
    have hs1 := Real.sqrt_pos.2 k5
    refine hform _ r hs1 k6 k1 ?_ k3.ne fun e => ?_
    · have h3 : x (κ (ς * √(T - r ^ 2 / 2), T)) ^ 2 = r ^ 2 := by
        rw [mul_pow, hς2, one_mul, Real.sq_sqrt k5.le] at k4; linarith
      exact (sq_eq_sq₀ k2.le k6.le).1 h3
    · rw [e, zero_mul] at k1
      exact mul_ne_zero hς0 hs1.ne' k1.symm
  have val := ev.self_of_nhds
  simp only [hs'] at val
  rw [val, ← hp]
  have dfin := (dyx.inv (by simp only [hσ']; exact hy0)).const_mul (-ς)
  refine (dfin.congr_of_eventuallyEq (ev.trans (Eventually.of_forall fun x => ?_))).congr_deriv ?_
  · simp only [div_eq_mul_inv, Pi.inv_apply]
  · simp only [hσ', ← hy, Prhs, gg]
    have hς3 : ς ^ 3 = ς := by rw [pow_succ, hς2, one_mul]
    rw [div_pow, div_pow, neg_pow ς 3, neg_pow ς 2, hς3, hς2]
    field_simp
    ring

end Gasull3.Upper
