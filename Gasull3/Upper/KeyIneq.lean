module

public import Gasull3.Upper.Wall

/-!
# The inequality `K > 3` for `t > t₂`

Lemma 4.4 of the paper: with `w = A/t`, `v = 1/A`, the forcing term is `-(2/27) ∏ (wᵢ - w)`. The proof uses the
elementary symmetric functions of the `wᵢ - w` at the current point.
-/

@[expose] public section

open Set

namespace Gasull3.Upper

/-- The inequality of the means. -/
lemma amgm3 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  nlinarith [mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (x - z)),
    mul_nonneg hz.le (sq_nonneg (x - y)), mul_nonneg (by positivity : 0 ≤ x + y + z) (sq_nonneg (x - y)),
    mul_nonneg (by positivity : 0 ≤ x + y + z) (sq_nonneg (y - z)),
    mul_nonneg (by positivity : 0 ≤ x + y + z) (sq_nonneg (x - z))]

/-- The algebraic form of the inequality. -/
theorem key_alg {D B f v w x y z α : ℝ} (hD : 0 < D) (hf : 0 < f) (hv : 0 < v) (hw : 0 < w)
    (hx : w < x) (hy : w < y) (hz : w < z) (s1 : x + y + z = 3 * D + 27 / 4 * v)
    (s2 : x * y + x * z + y * z = 3 * D ^ 2 - 9 / 2 * B + 9 / 4 * v * D)
    (s3 : x * y * z = -(27 / 2) * (f + B * D / 3 - 2 * D ^ 3 / 27))
    (hα : 0 < α) (h3 : 2 * α ^ 3 = 2 / 27 * ((x - w) * (y - w) * (z - w))) :
    3 * α ^ 2 < -(B + v * w / 2 - (D - w) ^ 2 / 3) +
      v * w ^ 2 / 3 * (1 / (x - w) + 1 / (y - w) + 1 / (z - w)) := by
  -- the symmetric functions at the current point
  obtain ⟨X, rfl⟩ : ∃ X, x = X + w := ⟨x - w, by ring⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, y = Y + w := ⟨y - w, by ring⟩
  obtain ⟨Z, rfl⟩ : ∃ Z, z = Z + w := ⟨z - w, by ring⟩
  have X0 : 0 < X := by linarith
  have Y0 : 0 < Y := by linarith
  have Z0 : 0 < Z := by linarith
  simp only [add_sub_cancel_right] at h3 ⊢
  set L := D - w with hL
  set m₁ := (X + Y + Z) / 3 with hm1
  set m₂ := (X * Y + X * Z + Y * Z) / 3 with hm2
  set m₃ := X * Y * Z with hm3
  have m10 : 0 < m₁ := by positivity
  have m20 : 0 < m₂ := by positivity
  have m30 : 0 < m₃ := by positivity
  have e1 : m₁ = L + 9 / 4 * v := by rw [hm1, hL]; linarith
  have e2 : m₂ = L ^ 2 + 3 / 4 * v * L - 3 / 2 * (B + v * w / 2) - 3 * v * w := by
    rw [hm2, hL]; linear_combination s2 / 3 - 2 / 3 * w * s1
  have e3 : m₃ = L ^ 3 - 9 / 2 * (B + v * w / 2) * L + 9 / 2 * v * w ^ 2 - 27 / 2 * f := by
    rw [hm3, hL]; linear_combination s3 - w * s2 + w ^ 2 * s1
  have eα : (3 * α) ^ 3 = m₃ := by linear_combination 27 / 2 * h3
  set δ := v * w ^ 2 * m₂ / m₃ with hδ
  have δ0 : 0 < δ := by positivity
  have eδ : v * w ^ 2 / 3 * (1 / X + 1 / Y + 1 / Z) = δ := by
    rw [hδ, hm2, hm3]; field_simp; ring
  rw [eδ]
  -- `m₂ ≥ m₃^(2/3)` and `m₂² ≥ m₁ m₃`
  have a1 : 9 * α ^ 2 ≤ m₂ := by
    have h := amgm3 (mul_pos X0 Y0) (mul_pos X0 Z0) (mul_pos Y0 Z0)
    have h' : (9 * α ^ 2) ^ 3 ≤ m₂ ^ 3 := by
      have : (9 * α ^ 2) ^ 3 = m₃ ^ 2 := by rw [← eα]; ring
      rw [this, hm2, hm3]; linarith
    exact le_of_not_gt fun hc => absurd h' (not_le.2 (pow_lt_pow_left₀ hc m20.le (by norm_num)))
  have a2 : m₁ * m₃ ≤ m₂ ^ 2 := by
    have : m₂ ^ 2 - m₁ * m₃ = ((X * Y - X * Z) ^ 2 + (X * Y - Y * Z) ^ 2 + (X * Z - Y * Z) ^ 2) / 18 := by
      rw [hm1, hm2, hm3]; ring
    have : 0 ≤ ((X * Y - X * Z) ^ 2 + (X * Y - Y * Z) ^ 2 + (X * Z - Y * Z) ^ 2) / 18 := by positivity
    linarith
  have eE : L ^ 2 - 3 * (B + v * w / 2) = 2 * m₂ - L * m₁ + 3 / 4 * v * (D + 7 * w) := by
    rw [e1, e2, hL]; ring
  rcases le_or_gt (9 * α ^ 2) (L ^ 2 - 3 * (B + v * w / 2)) with k | k
  · linarith
  · have k1 : m₂ < L * m₁ := by
      have : 0 < 3 / 4 * v * (D + 7 * w) := by positivity
      linarith
    have L0 : 0 < L := by
      by_contra hc
      exact absurd (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) m10.le) (not_le.2 (m20.trans k1))
    have k2 : m₃ < L * m₂ := by
      have h1 : m₁ * m₃ < m₁ * (L * m₂) := by
        have := mul_lt_mul_of_pos_right k1 m20
        calc m₁ * m₃ ≤ m₂ ^ 2 := a2
          _ = m₂ * m₂ := sq _
          _ < L * m₁ * m₂ := this
          _ = m₁ * (L * m₂) := by ring
      exact lt_of_mul_lt_mul_left h1 m10.le
    have k3 : v * w ^ 2 < δ * L := by
      rw [hδ, div_mul_eq_mul_div, lt_div_iff₀ m30]
      have := mul_lt_mul_of_pos_left k2 (by positivity : 0 < v * w ^ 2)
      linarith
    -- the adjusted cubic is positive at `-L/3`
    have k4 : 0 < -(L / 3) ^ 3 + (δ - (B + v * w / 2 - L ^ 2 / 3)) * (L / 3) - 2 * α ^ 3 := by
      have h27 : 27 * α ^ 3 = m₃ := by rw [← eα]; ring
      have id : -(L / 3) ^ 3 + (δ - (B + v * w / 2 - L ^ 2 / 3)) * (L / 3) - 2 * α ^ 3 =
          f + (δ * L - v * w ^ 2) / 3 := by linear_combination (-(2 / 27)) * (h27.trans e3)
      rw [id]; linarith
    set l := L / 3 with hl
    have l0 : 0 < l := by positivity
    have k5 : 3 * α ^ 2 * l ≤ l ^ 3 + 2 * α ^ 3 := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ l + 2 * α) (sq_nonneg (l - α))]
    have : 3 * α ^ 2 * l < (δ - (B + v * w / 2 - L ^ 2 / 3)) * l := by linarith
    have := lt_of_mul_lt_mul_right this l0.le
    linarith

/-- The three zeros of the forcing term, with Vieta's formulas. -/
theorem forcing_roots {D B f A t₁ s t₂ : ℝ} (hA : 0 < A) (hg : GSign3 (forcing D B f A) t₁ s t₂) :
    ∃ a b, 1 / t₂ < b ∧ b < a ∧
      A * (1 / t₂) + A * b + A * a = 3 * D + 27 / 4 * (1 / A) ∧
      A * (1 / t₂) * (A * b) + A * (1 / t₂) * (A * a) + A * b * (A * a) =
        3 * D ^ 2 - 9 / 2 * B + 9 / 4 * (1 / A) * D ∧
      A * (1 / t₂) * (A * b) * (A * a) = -(27 / 2) * (f + B * D / 3 - 2 * D ^ 3 / 27) := by
  obtain ⟨g2, -, w, w0, w2, gw⟩ := strict_signs hA hg
  obtain ⟨h1, h1s, hs2, -, p1, p2, p3, p4⟩ := hg
  have h0s := h1.trans h1s
  have h02 := h0s.trans hs2
  have cont : ∀ t, 0 < t → ContinuousAt (forcing D B f A) t := fun t ht =>
    (forcing_der D B f A ht).continuousAt
  have z1 : forcing D B f A t₁ = 0 := by
    have l := (cont t₁ h1).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₁))
    have r := (cont t₁ h1).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t₁))
    exact le_antisymm (le_of_tendsto r (by filter_upwards [Ioo_mem_nhdsGT h1s] with q hq using p2 q hq))
      (ge_of_tendsto l (by filter_upwards [Ioo_mem_nhdsLT h1] with q hq using p1 q hq))
  have z2 : forcing D B f A s = 0 := by
    have l := (cont s h0s).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s))
    have r := (cont s h0s).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s))
    exact le_antisymm (le_of_tendsto l (by filter_upwards [Ioo_mem_nhdsLT h1s] with q hq using p2 q hq))
      (ge_of_tendsto r (by filter_upwards [Ioo_mem_nhdsGT hs2] with q hq using p3 q hq))
  have i1 : 1 / s < 1 / t₁ := one_div_lt_one_div_of_lt h1 h1s
  have i2 : 1 / t₂ < 1 / s := one_div_lt_one_div_of_lt h0s hs2
  rw [forcing_eq D B f A h1.ne'] at z1
  rw [forcing_eq D B f A h0s.ne'] at z2
  rw [forcing_eq D B f A h02.ne'] at g2
  set a := 1 / t₁
  set b := 1 / s
  set c := 1 / t₂
  set K := 2 * A ^ 3 / 27 with hK
  obtain ⟨e2, e1, e0⟩ := quad_zero (α := (-A / 2 - 2 * D * A ^ 2 / 9) + K * (a + b + c))
    (β := (D / 6 - B * A / 3 + 2 * D ^ 2 * A / 9) - K * (a * b + b * c + c * a))
    (γ := g₀ D B f + K * (a * b * c)) i1.ne' (i2.trans i1).ne' i2.ne' (by linear_combination z1)
    (by linear_combination z2) (by linear_combination g2)
  refine ⟨a, b, i2, i1, ?_, ?_, ?_⟩
  · have e : A * c + A * b + A * a - (3 * D + 27 / 4 * (1 / A)) =
        27 / (2 * A ^ 2) * (-A / 2 - 2 * D * A ^ 2 / 9 + K * (a + b + c)) := by
      rw [hK]; clear_value a b c; field_simp; ring
    rw [e2, mul_zero] at e; linarith
  · have e : A * c * (A * b) + A * c * (A * a) + A * b * (A * a) -
        (3 * D ^ 2 - 9 / 2 * B + 9 / 4 * (1 / A) * D) =
        -(27 / (2 * A)) * (D / 6 - B * A / 3 + 2 * D ^ 2 * A / 9 - K * (a * b + b * c + c * a)) := by
      rw [hK]; clear_value a b c; field_simp; ring
    rw [e1, mul_zero] at e; linarith
  · rw [hK] at e0; unfold g₀ at e0; linear_combination (27 / 2 : ℝ) * e0

/-- **Lemma 4.4**: the inequality for `t > t₂`, for all parameters with three sign changes. -/
theorem key_sym {D B f A t₁ s t₂ : ℝ} (hA : 0 < A) (hD : 0 < D) (hf : 0 < f)
    (hg : GSign3 (forcing D B f A) t₁ s t₂) : Family.Key D B f A t₂ := by
  intro t α ht hα h3
  have h20 : 0 < t₂ := hg.1.trans (hg.2.1.trans hg.2.2.1)
  have t0 := h20.trans ht
  obtain ⟨a, b, hb, hba, s1, s2, s3⟩ := forcing_roots hA hg
  have hc : 1 / t < 1 / t₂ := one_div_lt_one_div_of_lt h20 ht
  have w0 : 0 < 1 / t := by positivity
  have ew : A / t = A * (1 / t) := by ring
  have x1 : A * (1 / t) < A * (1 / t₂) := mul_lt_mul_of_pos_left hc hA
  have x2 : A * (1 / t) < A * b := mul_lt_mul_of_pos_left (hc.trans hb) hA
  have x3 : A * (1 / t) < A * a := mul_lt_mul_of_pos_left (hc.trans (hb.trans hba)) hA
  have hE : bet B t = B + 1 / A * (A * (1 / t)) / 2 := by unfold bet; field_simp
  have hL : LL D A t = D - A * (1 / t) := by unfold LL; ring
  set x := A * (1 / t₂)
  set y := A * b
  set z := A * a
  set w := A * (1 / t) with hw
  have wp : 0 < w := mul_pos hA w0
  have fac : ∀ u, g₀ D B f + (D / 6 - B * A / 3 + 2 * D ^ 2 * A / 9) * u + (-A / 2 - 2 * D * A ^ 2 / 9) * u ^ 2 +
      2 * A ^ 3 / 27 * u ^ 3 = -(2 / 27) * ((x - A * u) * (y - A * u) * (z - A * u)) := by
    intro u
    have e : (x - A * u) * (y - A * u) * (z - A * u) = x * y * z - (x * y + x * z + y * z) * (A * u) +
      (x + y + z) * (A * u) ^ 2 - (A * u) ^ 3 := by ring
    rw [e, s1, s2, s3]; unfold g₀; field_simp; ring
  have hgt : forcing D B f A t = -(2 / 27) * ((x - w) * (y - w) * (z - w)) := by
    rw [forcing_eq D B f A t0.ne', fac]
  have k := key_alg hD hf (by positivity : 0 < 1 / A) wp x1 x2 x3 s1 s2 s3 hα (by rw [h3, hgt]; ring)
  have q1 : 0 < x - w := by linarith
  have q2 : 0 < y - w := by linarith
  have q3 : 0 < z - w := by linarith
  -- the logarithmic derivative
  have dg : HasDerivAt (forcing D B f A) (-(2 / 27) * (w / t *
      ((y - w) * (z - w) + (x - w) * (z - w) + (x - w) * (y - w)))) t := by
    have hi : HasDerivAt (fun t : ℝ => A * (1 / t)) (-(w / t)) t := by
      have : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / t) ^ 2) t := by
        simpa [one_div, inv_pow] using hasDerivAt_inv t0.ne'
      refine (this.const_mul A).congr_deriv ?_
      rw [hw]; field_simp
    have h := (((hi.const_sub x).mul (hi.const_sub y)).mul (hi.const_sub z)).const_mul (-(2 / 27) : ℝ)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.mul_apply, ← hw]; ring
    · filter_upwards [lt_mem_nhds t0] with u hu
      rw [forcing_eq D B f A hu.ne', fac]; rfl
  have hg' := (forcing_der D B f A t0).unique dg
  have e : forcing' D B A t / (3 * forcing D B f A t) =
      1 / A * w ^ 2 / 3 * (1 / (x - w) + 1 / (y - w) + 1 / (z - w)) := by
    have wt : w / t = 1 / A * w ^ 2 := by rw [hw]; field_simp
    rw [hg', hgt, wt]; field_simp
  rw [e, hE, hL]; exact k

end Gasull3.Upper
