module

public import Gasull3.Upper.Cases

/-!
# Sign changes of cubics, and the sign of `H` for `a ≤ 0`

* `up_of_cubic`: a cubic in `1/t` with `g₀ ≥ 0` has at most two sign changes;
* `H_neg_zero`: `H < 0` for `a = 0`; `H_neg_of_sign`: `H < 0` if `a < 0` and `g` changes sign once;
* `B0_sign`: the case `e = 0`, `d ≥ 0`, `a < 0` of Proposition 3.1.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

variable {D B f A : ℝ}

/-! ### At most two cycles when all zeros of `H` are downward -/

/-- `(w + n)(K w² + b w + c)`, `w = 1/t`, `n ≥ 0`, `K, c > 0`: signs `+` or `+,-,+`. -/
theorem up_core {g : ℝ → ℝ} {n b c K : ℝ} (hn : 0 ≤ n) (c0 : 0 < c) (hK : 0 < K)
    (hg : ∀ t, 0 < t → g t = (1 / t + n) * (K * (1 / t) ^ 2 + b * (1 / t) + c)) :
    FinZeros g ∧ ((∀ t, 0 < t → 0 ≤ g t) ∨ ∃ t₁ s, 0 < t₁ ∧ t₁ < s ∧
      (∀ t ∈ Ioo 0 t₁, 0 ≤ g t) ∧ (∀ t ∈ Ioo t₁ s, g t ≤ 0) ∧ ∀ t, s < t → 0 ≤ g t) := by
  by_cases hd : 0 < b ^ 2 - 4 * K * c ∧ b < 0
  · obtain ⟨hd, bn⟩ := hd
    set δ := √(b ^ 2 - 4 * K * c) with hδ
    have δ2 : δ ^ 2 = b ^ 2 - 4 * K * c := Real.sq_sqrt hd.le
    have δ0 : 0 < δ := Real.sqrt_pos.2 hd
    have δb : δ < -b := by nlinarith [mul_pos hK c0]
    set u := (-b + δ) / (2 * K) with hu
    set v := (-b - δ) / (2 * K) with hv
    have v0 : 0 < v := div_pos (by linarith) (by linarith)
    have vu : v < u := div_lt_div_of_pos_right (by linarith) (by linarith)
    have u0 := v0.trans vu
    have hq : ∀ w, K * w ^ 2 + b * w + c = K * ((w - u) * (w - v)) := fun w => by
      rw [hu, hv]; field_simp; linear_combination δ2
    have G : ∀ t, 0 < t → g t = K * (1 / t + n) * ((1 / t - u) * (1 / t - v)) := fun t ht => by
      rw [hg t ht, hq]; ring
    have P : ∀ t, 0 < t → 0 < K * (1 / t + n) := fun t ht => by positivity
    refine ⟨finZeros_of_roots {u, v} fun t ht h => ?_, Or.inr ⟨1 / u, 1 / v, by positivity,
      one_div_lt_one_div_of_lt v0 vu, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
    · rw [G t ht] at h
      have := (mul_eq_zero.1 h).resolve_left (P t ht).ne'
      simp only [mul_eq_zero, sub_eq_zero] at this
      simpa using this
    · have := (inv_cmp u0 ht.1).1.1 ht.2
      rw [G t ht.1]
      exact mul_nonneg (P t ht.1).le (mul_nonneg (by linarith) (by linarith))
    · have t0 : 0 < t := lt_trans (by positivity) ht.1
      have h1 := (inv_cmp u0 t0).2.1 ht.1
      have h2 := (inv_cmp v0 t0).1.1 ht.2
      rw [G t t0]
      exact mul_nonpos_of_nonneg_of_nonpos (P t t0).le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · have t0 : 0 < t := lt_trans (by positivity) ht
      have h2 := (inv_cmp v0 t0).2.1 ht
      rw [G t t0]
      exact mul_nonneg (P t t0).le (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  · -- the quadratic factor is `≥ 0`; it vanishes at most at one point
    have hq : ∀ w, 0 < w → 0 ≤ K * w ^ 2 + b * w + c ∧ (K * w ^ 2 + b * w + c = 0 → w = -b / (2 * K)) := by
      intro w hw
      rcases le_or_gt 0 b with hb' | hb'
      · have : 0 < K * w ^ 2 + b * w + c := by positivity
        exact ⟨this.le, fun h => absurd h this.ne'⟩
      · have hd' : b ^ 2 - 4 * K * c ≤ 0 := not_lt.1 fun h => hd ⟨h, hb'⟩
        have e1 : 4 * K * (K * w ^ 2 + b * w + c) = (2 * K * w + b) ^ 2 - (b ^ 2 - 4 * K * c) := by ring
        constructor
        · refine nonneg_of_mul_nonneg_right (a := 4 * K) ?_ (by linarith)
          rw [e1]; nlinarith [sq_nonneg (2 * K * w + b)]
        · intro h
          rw [h, mul_zero] at e1
          have : (2 * K * w + b) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
          have := pow_eq_zero_iff (two_ne_zero) |>.1 this
          field_simp; linarith
    refine ⟨finZeros_of_roots {-b / (2 * K)} fun t ht h => ?_, Or.inl fun t ht => ?_⟩
    · have w0 : 0 < 1 / t := by positivity
      rw [hg t ht] at h
      simpa using (hq _ w0).2 ((mul_eq_zero.1 h).resolve_left (by positivity))
    · have w0 : 0 < 1 / t := by positivity
      rw [hg t ht]; exact mul_nonneg (by positivity) (hq _ w0).1

/-- A cubic in `1/t` with positive constant term and leading coefficient: signs `+` or `+,-,+`. -/
theorem up_of_cubic {g : ℝ → ℝ} {p₀ p₁ p₂ K : ℝ} (h0 : 0 < p₀) (hK : 0 < K)
    (hg : ∀ t, 0 < t → g t = p₀ + p₁ * (1 / t) + p₂ * (1 / t) ^ 2 + K * (1 / t) ^ 3) :
    FinZeros g ∧ ((∀ t, 0 < t → 0 ≤ g t) ∨ ∃ t₁ s, 0 < t₁ ∧ t₁ < s ∧
      (∀ t ∈ Ioo 0 t₁, 0 ≤ g t) ∧ (∀ t ∈ Ioo t₁ s, g t ≤ 0) ∧ ∀ t, s < t → 0 ≤ g t) := by
  obtain ⟨n, hn, e⟩ := exists_root (-(p₂ / K)) (p₁ / K) (div_pos h0 hK)
  have e' : K * n ^ 3 - p₂ * n ^ 2 + p₁ * n - p₀ = 0 := by
    have : K * (n ^ 3 + -(p₂ / K) * n ^ 2 + p₁ / K * n - p₀ / K) =
      K * n ^ 3 - p₂ * n ^ 2 + p₁ * n - p₀ := by field_simp; ring
    rw [← this, e, mul_zero]
  set b := p₂ - K * n with hb
  set c := p₁ - b * n with hc
  have ec : c * n = p₀ := by rw [hc, hb]; linarith
  have c0 : 0 < c := pos_of_mul_pos_left (ec ▸ h0) hn.le
  have fac : ∀ w, p₀ + p₁ * w + p₂ * w ^ 2 + K * w ^ 3 = (w + n) * (K * w ^ 2 + b * w + c) := fun w => by
    rw [← ec, show p₁ = c + b * n by rw [hc]; ring, show p₂ = b + K * n by rw [hb]; ring]; ring
  exact up_core hn.le c0 hK fun t ht => by rw [hg t ht, fac]

/-! ### `a ≤ 0` -/

/-- `a = 0`, `D > 0`, `g₀ > 0`: `H < 0`. -/
theorem H_neg_zero (h0 : 0 ≤ g₀ D B f) (hD : 0 < D) {T : ℝ} (hT : T ∈ dom D B f 0) :
    HHH D B f 0 T < 0 := by
  have F := family_dom (D := D) (B := B) (f := f) (A := 0)
  have d := F.tipData_sign hT (-1) (by
    filter_upwards [F.c_zero_neg (Or.inr ⟨rfl, hD⟩) hT] with t ht; linarith)
  have g : ∀ t, 0 < t → 0 < forcing D B f 0 t := fun t ht => by
    rw [forcing_eq _ _ _ _ ht.ne']
    have : 0 < D / 6 * (1 / t) := by positivity
    have e : g₀ D B f + (D / 6 - B * 0 / 3 + 2 * D ^ 2 * 0 / 9) * (1 / t) +
      (-0 / 2 - 2 * D * 0 ^ 2 / 9) * (1 / t) ^ 2 + 2 * 0 ^ 3 / 27 * (1 / t) ^ 3 =
      g₀ D B f + D / 6 * (1 / t) := by ring
    rw [e]; linarith
  have := d.H_pos_of_nonpos (finZeros_of_roots ∅ fun t ht h' => by have := g t ht; linarith)
    fun t ht => by have := g t ht.1; linarith
  change 0 < -1 * HHH D B f 0 T at this
  linarith

/-- If `-g` changes sign once, `H < 0`. -/
theorem H_neg_of_sign (hA : A < 0) {t₁ : ℝ} (hg : GSign1 (fun t => -1 * forcing D B f A t) t₁) {T : ℝ}
    (hT : T ∈ dom D B f A) : HHH D B f A T < 0 := by
  have F := family_dom (D := D) (B := B) (f := f) (A := A)
  have d := F.tipData_sign hT (-1) (by
    filter_upwards [F.c_zero_neg (Or.inl hA) hT] with t ht; linarith)
  have := d.H_pos_of_gSign1 hg
  change 0 < -1 * HHH D B f A T at this
  linarith

/-! ### `D ≤ 0`, `a < 0`, large `d` -/

lemma nine {z : ℝ} (hz : 0 ≤ z) :
    9 * ((z - 3) * Real.exp z + 2 * z + 3) ≤ z * ((z - 1) * Real.exp z + 1) := by
  have d1 : ∀ z, HasDerivAt (fun z => (z ^ 2 - 8 * z + 17) * Real.exp z)
      ((z - 3) ^ 2 * Real.exp z) z := fun z => by
    refine ((((hasDerivAt_pow 2 z).sub ((hasDerivAt_id z).const_mul 8)).add_const 17).mul
      (Real.hasDerivAt_exp z)).congr_deriv ?_
    simp only [Pi.sub_apply, id]; push_cast; ring
  have m1 : Monotone (fun z : ℝ => (z ^ 2 - 8 * z + 17) * Real.exp z) :=
    monotone_of_deriv_nonneg (fun z => (d1 z).differentiableAt) fun z => by
      rw [(d1 z).deriv]; positivity
  have d2 : ∀ z, HasDerivAt (fun z => (z ^ 2 - 10 * z + 27) * Real.exp z - 17 * z)
      ((z ^ 2 - 8 * z + 17) * Real.exp z - 17) z := fun z => by
    refine (((((hasDerivAt_pow 2 z).sub ((hasDerivAt_id z).const_mul 10)).add_const 27).mul
      (Real.hasDerivAt_exp z)).sub ((hasDerivAt_id z).const_mul 17)).congr_deriv ?_
    simp only [Pi.sub_apply, id]; push_cast; ring
  have m2 : MonotoneOn (fun z : ℝ => (z ^ 2 - 10 * z + 27) * Real.exp z - 17 * z) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z _ => (d2 z).continuousAt.continuousWithinAt)
      (fun z _ => (d2 z).differentiableAt.differentiableWithinAt) fun z hz => by
        rw [(d2 z).deriv]
        have := m1 (interior_subset hz : (0 : ℝ) ≤ z)
        simp at this; linarith
  have := m2 (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz
  simp at this; linarith

/-- `B = 0`: the sign of `H` at the zeros of `Δ`. -/
theorem B0_sign (hD : D ≤ 0) (hf : 0 < f) (hA : A < 0) :
    ∀ T ∈ dom D 0 f A, Del D 0 f A T = 0 → HHH D 0 f A T < 0 := by
  set G : ℝ → ℝ → ℝ := fun x y => x ^ 4 - x * y * (2 * A - D * x ^ 2) - f * x * y ^ 3 + 2 * y ^ 2 with hG
  set Gx : ℝ → ℝ → ℝ := fun x y => 4 * x ^ 3 - y * (2 * A - 3 * D * x ^ 2) - f * y ^ 3
  set Gy : ℝ → ℝ → ℝ := fun x y => -(x * (2 * A - D * x ^ 2)) - 3 * f * x * y ^ 2 + 4 * y
  have hc : Continuous fun p : ℝ × ℝ => G p.1 p.2 := by simp only [hG]; fun_prop
  have test : Test G Gx Gy (fun y => 2 * y ^ 2) := by
    refine ⟨fun {ξ η t ξ' η'} h1 h2 _ => ?_, fun X _ => hc.continuousAt, fun y => ?_, fun y => by ring⟩
    · refine ((((h1.pow 4).sub ((h1.mul h2).mul (((h1.pow 2).const_mul D).const_sub (2 * A)))).sub
        ((h1.const_mul f).mul (h2.pow 3))).add ((h2.pow 2).const_mul 2)).congr_deriv ?_
      simp only [Gx, Gy, Pi.pow_apply, Pi.mul_apply]; push_cast; ring
    · refine ((hc.tendsto (0, y)).mono_left nhdsWithin_le_nhds).trans (le_of_eq ?_)
      congr 1; simp [hG]
  have pos : ∀ x y, y ≠ 0 → 0 < Nn D 0 f A 1 G Gx Gy x y := fun x y hy => by
    have e : Nn D 0 f A 1 G Gx Gy x y = y ^ 2 * (-(2 * A) + -D * x ^ 2 + 3 * f * y ^ 2) := by
      simp only [Nn, Sd, hG, Gx, Gy, gg]; push_cast; ring
    have h1 : 0 ≤ -D * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    have h2 : 0 ≤ 3 * f * y ^ 2 := by positivity
    rw [e]; exact mul_pos (by positivity) (by linarith)
  intro T hT hz
  have X0 : 0 < √(2 * T) := Real.sqrt_pos.2 (by linarith [hT.1.1])
  refine H_neg hT hz one_ne_zero test ?_ (fun x _ y hy => (pos x y hy).le) one_pos
    fun x _ _ y hy => pos x y hy
  have : 0 < √(2 * T) ^ 4 := by positivity
  simp only [hG]; linarith

end Gasull3.Upper
