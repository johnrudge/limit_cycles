module

public import Mathlib

/-!
# The first-order integral near the centre

For `a = d = f = 0`, `e = 1` the orbit through `(X, 0)` is `y² = 1 + x² - C exp(x²)`, `C = (1 + X²) exp(-X²)`.
For the perturbation `d = -k f`, `a = γ f` the sign of the displacement is that of
`Mel k γ X = ∫₀ˣ exp(-x²) y (γ - k x² + y²) dx`. This file finds `k, γ` and `X₀ < X₁ < X₂ < X₃` at which it is
positive, negative, positive, negative (proof of Theorem 5.1 of the paper).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Gasull3.Centre

noncomputable def mu (x : ℝ) : ℝ := Real.exp (-x ^ 2)
noncomputable def yh (x : ℝ) : ℝ := √(1 + x ^ 2)
noncomputable def CC (X : ℝ) : ℝ := (1 + X ^ 2) * Real.exp (-X ^ 2)
/-- The upper half of the unperturbed orbit. -/
noncomputable def y₀ (X x : ℝ) : ℝ := √(1 + x ^ 2 - CC X * Real.exp (x ^ 2))
noncomputable def Mel (k γ X : ℝ) : ℝ := ∫ x in (0 : ℝ)..X, mu x * y₀ X x * (γ - k * x ^ 2 + y₀ X x ^ 2)

lemma mu_pos (x : ℝ) : 0 < mu x := Real.exp_pos _
lemma mu_mul (x : ℝ) : mu x * Real.exp (x ^ 2) = 1 := by rw [mu, ← Real.exp_add]; simp
lemma CC_pos (X : ℝ) : 0 < CC X := by unfold CC; positivity
lemma yh_sq (x : ℝ) : yh x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
lemma one_le_yh (x : ℝ) : 1 ≤ yh x := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])
lemma yh_le (x : ℝ) : yh x ≤ 1 + x ^ 2 := by
  have := one_le_yh x; nlinarith [yh_sq x]
lemma cont_mu : Continuous mu := by unfold mu; fun_prop
lemma cont_yh : Continuous yh := by unfold yh; fun_prop
lemma cont_y₀ (X : ℝ) : Continuous (y₀ X) := by unfold y₀; fun_prop
lemma y₀_nonneg (X x : ℝ) : 0 ≤ y₀ X x := Real.sqrt_nonneg _
lemma y₀_le (X x : ℝ) : y₀ X x ≤ yh x := by
  refine Real.sqrt_le_sqrt ?_
  have := mul_pos (CC_pos X) (Real.exp_pos (x ^ 2)); linarith

/-- The radicand is nonnegative on `[-X, X]`, and positive inside. -/
lemma rad_nonneg {X x : ℝ} (h : x ^ 2 ≤ X ^ 2) : 0 ≤ 1 + x ^ 2 - CC X * Real.exp (x ^ 2) := by
  have h1 := Real.add_one_le_exp (X ^ 2 - x ^ 2)
  have e : CC X * Real.exp (x ^ 2) * Real.exp (X ^ 2 - x ^ 2) = 1 + X ^ 2 := by
    rw [CC, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; simp
  have h2 : 1 + X ^ 2 ≤ (1 + x ^ 2) * Real.exp (X ^ 2 - x ^ 2) := by nlinarith [sq_nonneg x]
  have := Real.exp_pos (X ^ 2 - x ^ 2)
  by_contra hc
  nlinarith

lemma rad_pos {X x : ℝ} (h : x ^ 2 < X ^ 2) : 0 < 1 + x ^ 2 - CC X * Real.exp (x ^ 2) := by
  have h1 := Real.add_one_lt_exp (sub_pos.2 h).ne'
  have e : CC X * Real.exp (x ^ 2) * Real.exp (X ^ 2 - x ^ 2) = 1 + X ^ 2 := by
    rw [CC, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; simp
  have h2 : 1 + X ^ 2 < (1 + x ^ 2) * Real.exp (X ^ 2 - x ^ 2) := by nlinarith [sq_nonneg x]
  have := Real.exp_pos (X ^ 2 - x ^ 2)
  by_contra hc
  nlinarith

lemma y₀_sq {X x : ℝ} (h : x ^ 2 ≤ X ^ 2) : y₀ X x ^ 2 = 1 + x ^ 2 - CC X * Real.exp (x ^ 2) :=
  Real.sq_sqrt (rad_nonneg h)

lemma sq_le {X x : ℝ} (h : x ∈ Icc 0 X) : x ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ h.1 h.2 2

/-- `(ŷ - y)(ŷ + y) = C exp(x²)`. -/
lemma diff_eq {X x : ℝ} (h : x ∈ Icc 0 X) : (yh x - y₀ X x) * (yh x + y₀ X x) = CC X * Real.exp (x ^ 2) := by
  have := y₀_sq (sq_le h); have := yh_sq x; nlinarith

/-- `μ (ŷ - y) (ŷ + y) = C`. -/
lemma mu_diff {X x : ℝ} (h : x ∈ Icc 0 X) : mu x * (yh x - y₀ X x) * (yh x + y₀ X x) = CC X := by
  rw [mul_assoc, diff_eq h]; have := mu_mul x; linear_combination CC X * this

lemma mu_diff_le {X x : ℝ} (h : x ∈ Icc 0 X) : mu x * (yh x - y₀ X x) ≤ CC X := by
  have h1 := mu_diff h
  have h2 := one_le_yh x
  have h3 := y₀_nonneg X x
  have h4 : 0 ≤ mu x * (yh x - y₀ X x) := mul_nonneg (mu_pos x).le (by linarith [y₀_le X x])
  nlinarith

/-! ### Moments on the half line -/

lemma int_pow (n : ℕ) : Integrable fun x : ℝ => x ^ (2 * n) * Real.exp (-x ^ 2) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := ((2 * n : ℕ) : ℝ)) (by
    have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [Real.rpow_natCast]; congr 2; ring

lemma int_poly : Integrable fun x : ℝ => (1 + x ^ 2) ^ 2 * Real.exp (-x ^ 2) := by
  refine (((int_pow 0).add ((int_pow 1).const_mul 2)).add (int_pow 2)).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]; ring

lemma int_a : Integrable fun x => mu x * yh x := by
  refine int_poly.mono' (cont_mu.mul cont_yh).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mu_pos x).le (zero_le_one.trans (one_le_yh x)))]
  have := yh_le x; have := mu_pos x
  unfold mu at *; nlinarith [sq_nonneg x, mul_nonneg this.le (sq_nonneg x)]

lemma int_b : Integrable fun x => mu x * yh x * x ^ 2 := by
  refine int_poly.mono' ((cont_mu.mul cont_yh).mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mu_pos x).le (zero_le_one.trans (one_le_yh x))) (sq_nonneg x))]
  have h1 := yh_le x; have h2 := mu_pos x
  have : yh x * x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_right h1 (sq_nonneg x)]
  calc mu x * yh x * x ^ 2 = (yh x * x ^ 2) * mu x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this h2.le

noncomputable def I₀ : ℝ := ∫ x in Ioi (0 : ℝ), mu x * yh x
noncomputable def I₂ : ℝ := ∫ x in Ioi (0 : ℝ), mu x * yh x * x ^ 2
noncomputable def mm : ℝ := I₂ / I₀

lemma pos_int {g : ℝ → ℝ} (hi : IntegrableOn g (Ioi 0)) (h : ∀ x, 0 < x → 0 < g x) :
    0 < ∫ x in Ioi (0 : ℝ), g x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · refine lt_of_lt_of_le ?_ (measure_mono (show Ioo (0 : ℝ) 1 ⊆ _ from fun x hx => ⟨(h x hx.1).ne', hx.1⟩))
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (h x hx).le
  · exact hi

lemma I₀_pos : 0 < I₀ := pos_int int_a.integrableOn fun x _ =>
  mul_pos (mu_pos x) (zero_lt_one.trans_le (one_le_yh x))

lemma I₂_eq : I₂ = mm * I₀ := by unfold mm; field_simp [I₀_pos.ne']

lemma mm_pos : 0 < mm := div_pos (pos_int int_b.integrableOn fun x hx =>
  mul_pos (mul_pos (mu_pos x) (zero_lt_one.trans_le (one_le_yh x))) (by positivity)) I₀_pos

lemma d_mu (x : ℝ) : HasDerivAt mu (-2 * x * mu x) x := by
  have := ((hasDerivAt_pow 2 x).neg).exp
  refine this.congr_deriv ?_
  simp only [mu, Pi.neg_apply]; push_cast; ring

lemma d_yh (x : ℝ) : HasDerivAt yh (x / yh x) x := by
  have := ((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity)
  refine this.congr_deriv ?_
  have : yh x ≠ 0 := (zero_lt_one.trans_le (one_le_yh x)).ne'
  simp only [yh] at this ⊢; push_cast; field_simp

lemma exp_poly_tendsto (n : ℕ) : Tendsto (fun x : ℝ => x ^ n * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
  have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  refine squeeze_zero' ?_ ?_ this
  · filter_upwards [eventually_ge_atTop 0] with x hx; positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have : Real.exp (-x ^ 2) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by nlinarith)
    gcongr

/-- `2m > 1`. -/
lemma mm_gt : 1 < 2 * mm := by
  have int_c : Integrable fun x => mu x * (x ^ 2 / yh x) := by
    refine int_b.mono' (cont_mu.mul ((by fun_prop : Continuous fun x : ℝ => x ^ 2).div cont_yh fun x =>
      (zero_lt_one.trans_le (one_le_yh x)).ne')).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h1 := one_le_yh x; have h2 := mu_pos x
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h2.le
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg x) (by nlinarith : 0 ≤ yh x * yh x - 1)]
  have d : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => x * mu x * yh x)
      (mu x * yh x - 2 * (mu x * yh x * x ^ 2) + mu x * (x ^ 2 / yh x)) x := fun x _ => by
    refine (((hasDerivAt_id x).mul (d_mu x)).mul (d_yh x)).congr_deriv ?_
    simp only [id, Pi.mul_apply]; ring
  have lim : Tendsto (fun x => x * mu x * yh x) atTop (𝓝 0) := by
    have := (exp_poly_tendsto 1).add (exp_poly_tendsto 3)
    rw [add_zero] at this
    refine squeeze_zero' ?_ ?_ this
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact mul_nonneg (mul_nonneg hx (mu_pos x).le) (zero_le_one.trans (one_le_yh x))
    · filter_upwards [eventually_ge_atTop 0] with x hx
      have := mul_le_mul_of_nonneg_left (yh_le x) (mul_nonneg hx (mu_pos x).le)
      refine this.trans (le_of_eq ?_)
      simp only [mu]; ring
  have i := ((int_a.sub (int_b.const_mul 2)).add int_c).integrableOn (s := Ioi (0 : ℝ))
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' d i lim
  have e2 : ∫ x in Ioi (0 : ℝ), (mu x * yh x - 2 * (mu x * yh x * x ^ 2) + mu x * (x ^ 2 / yh x)) =
      I₀ - 2 * I₂ + ∫ x in Ioi (0 : ℝ), mu x * (x ^ 2 / yh x) := by
    have i1 : IntegrableOn (fun x => mu x * yh x - 2 * (mu x * yh x * x ^ 2)) (Ioi 0) :=
      (int_a.sub (int_b.const_mul 2)).integrableOn
    rw [integral_add i1 int_c.integrableOn,
      integral_sub int_a.integrableOn (int_b.const_mul 2).integrableOn, integral_const_mul]; rfl
  have pc : 0 < ∫ x in Ioi (0 : ℝ), mu x * (x ^ 2 / yh x) :=
    pos_int int_c.integrableOn fun x hx =>
      mul_pos (mu_pos x) (div_pos (by positivity) (zero_lt_one.trans_le (one_le_yh x)))
  rw [e2] at e
  simp only [zero_mul, sub_zero] at e
  have := I₂_eq
  have := I₀_pos
  by_contra hc
  nlinarith

/-! ### The displacement in terms of `F` -/

variable {k γ X : ℝ}

noncomputable def Ia (X : ℝ) : ℝ := ∫ x in (0 : ℝ)..X, mu x * y₀ X x
noncomputable def Pa (X : ℝ) : ℝ := ∫ x in (0 : ℝ)..X, mu x * y₀ X x * (x ^ 2 - mm)
/-- `F = I (𝒜 - ℒ)`. -/
noncomputable def F (k X : ℝ) : ℝ := (k - 1) * Pa X + CC X * ∫ x in (0 : ℝ)..X, y₀ X x
noncomputable def Lk (k : ℝ) : ℝ := (k - 1) * mm - 1

lemma cont_a (X : ℝ) : Continuous fun x => mu x * y₀ X x := cont_mu.mul (cont_y₀ X)
lemma cont_b (X : ℝ) : Continuous fun x => mu x * y₀ X x * (x ^ 2 - mm) := (cont_a X).mul (by fun_prop)

lemma mem_of {x : ℝ} (hX : 0 ≤ X) (h : x ∈ uIcc 0 X) : x ∈ Icc 0 X := by rwa [uIcc_of_le hX] at h

lemma Mel_eq (hX : 0 ≤ X) (k γ : ℝ) : Mel k γ X = (γ - Lk k) * Ia X - F k X := by
  have e : Mel k γ X = ∫ x in (0 : ℝ)..X, ((γ - Lk k) * (mu x * y₀ X x) -
      ((k - 1) * (mu x * y₀ X x * (x ^ 2 - mm)) + CC X * y₀ X x)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [y₀_sq (sq_le (mem_of hX hx)), Lk]
    linear_combination (-(CC X) * y₀ X x) * mu_mul x
  have i1 := (cont_a X).const_mul (γ - Lk k) |>.intervalIntegrable (μ := volume) 0 X
  have i2 := (cont_b X).const_mul (k - 1) |>.intervalIntegrable (μ := volume) 0 X
  have i3 := (cont_y₀ X).const_mul (CC X) |>.intervalIntegrable (μ := volume) 0 X
  rw [e, intervalIntegral.integral_sub i1 (i2.add i3), intervalIntegral.integral_add i2 i3]
  simp only [intervalIntegral.integral_const_mul]
  rfl

lemma Ia_pos (hX : 0 < X) : 0 < Ia X := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((cont_a X).intervalIntegrable _ _) (fun x hx => ?_) hX
  exact mul_pos (mu_pos x) (Real.sqrt_pos.2 (rad_pos (pow_lt_pow_left₀ hx.2 hx.1.le two_ne_zero)))

lemma CC_le_one (X : ℝ) : CC X ≤ 1 := by
  have h1 := Real.add_one_le_exp (X ^ 2)
  have h2 : Real.exp (X ^ 2) * Real.exp (-X ^ 2) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-X ^ 2)
  unfold CC; nlinarith

/-- The tail `∫_X^∞ μ ŷ (x² - m)`. -/
noncomputable def Ta (X : ℝ) : ℝ := ∫ x in Ioi X, (mu x * yh x * x ^ 2 - mm * (mu x * yh x))

lemma int_t : Integrable fun x => mu x * yh x * x ^ 2 - mm * (mu x * yh x) := int_b.sub (int_a.const_mul mm)

lemma head (X : ℝ) : ∫ x in (0 : ℝ)..X, (mu x * yh x * x ^ 2 - mm * (mu x * yh x)) = -Ta X := by
  have h0 : ∫ x in Ioi (0 : ℝ), (mu x * yh x * x ^ 2 - mm * (mu x * yh x)) = 0 := by
    rw [integral_sub int_b.integrableOn (int_a.const_mul mm).integrableOn, integral_const_mul]
    change I₂ - mm * I₀ = 0
    rw [I₂_eq, sub_self]
  have := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := X) int_t.integrableOn int_t.integrableOn
  rw [h0] at this
  rw [Ta]; linarith

lemma Ta_nonneg (h0 : 0 ≤ X) (h : mm ≤ X ^ 2) : 0 ≤ Ta X := by
  refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
  have hx : X < x := hx
  have h1 : mm ≤ x ^ 2 := h.trans (pow_le_pow_left₀ h0 hx.le 2)
  have h2 : 0 ≤ mu x * yh x := mul_nonneg (mu_pos x).le (zero_le_one.trans (one_le_yh x))
  nlinarith

lemma Ta_le (h : 1 ≤ X) : Ta X ≤ CC X := by
  have d : ∀ x ∈ Ici X, HasDerivAt (fun x => -((1 + x ^ 2) * mu x)) (2 * (x ^ 3 * Real.exp (-x ^ 2))) x := fun x _ => by
    refine ((((hasDerivAt_pow 2 x).const_add 1).mul (d_mu x)).neg).congr_deriv ?_
    simp only [mu]; push_cast; ring
  have lim : Tendsto (fun x => -((1 + x ^ 2) * mu x)) atTop (𝓝 0) := by
    have := ((exp_poly_tendsto 0).add (exp_poly_tendsto 2)).neg
    simp only [add_zero, neg_zero] at this
    refine this.congr fun x => ?_
    simp only [mu]; ring
  have nn : ∀ x ∈ Ioi X, 0 ≤ 2 * (x ^ 3 * Real.exp (-x ^ 2)) := fun x hx => by
    have : 0 < x := zero_lt_one.trans (h.trans_lt hx)
    positivity
  have i := integrableOn_Ioi_deriv_of_nonneg' d nn lim
  have e := integral_Ioi_of_hasDerivAt_of_nonneg' d nn lim
  have : Ta X ≤ ∫ x in Ioi X, 2 * (x ^ 3 * Real.exp (-x ^ 2)) := by
    refine setIntegral_mono_on int_t.integrableOn i measurableSet_Ioi fun x hx => ?_
    have x1 : 1 ≤ x := h.trans (le_of_lt hx)
    have y2 : yh x ≤ 2 * x := by
      have := yh_sq x; have := one_le_yh x; nlinarith
    have m0 := mu_pos x
    have h1 : 0 ≤ mm * (mu x * yh x) := mul_nonneg mm_pos.le (mul_nonneg m0.le (zero_le_one.trans (one_le_yh x)))
    have h2 : mu x * yh x * x ^ 2 ≤ mu x * (2 * x) * x ^ 2 := by gcongr
    have h3 : mu x * (2 * x) * x ^ 2 = 2 * (x ^ 3 * Real.exp (-x ^ 2)) := by simp only [mu]; ring
    linarith
  rw [e] at this
  simpa [mu, CC] using this

/-- `(x² - m)/(ŷ + y)`. -/
noncomputable def qq (X x : ℝ) : ℝ := (x ^ 2 - mm) / (yh x + y₀ X x)

lemma den_pos (X x : ℝ) : 0 < yh x + y₀ X x := by linarith [one_le_yh x, y₀_nonneg X x]

lemma cont_q (X : ℝ) : Continuous (qq X) :=
  (by fun_prop : Continuous fun x : ℝ => x ^ 2 - mm).div (cont_yh.add (cont_y₀ X)) fun x => (den_pos X x).ne'

lemma Pa_eq (hX : 0 ≤ X) : Pa X = -Ta X - CC X * ∫ x in (0 : ℝ)..X, qq X x := by
  have ct : Continuous fun x => mu x * yh x * x ^ 2 - mm * (mu x * yh x) :=
    ((cont_mu.mul cont_yh).mul (by fun_prop)).sub ((cont_mu.mul cont_yh).const_mul _)
  rw [← head X, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (ct.intervalIntegrable _ _) (((cont_q X).const_mul _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  have h := mu_diff (mem_of hX hx)
  have d := (den_pos X x).ne'
  simp only [qq]
  rw [← h]; field_simp; ring

/-- `F / C` as an integral, up to the tail. -/
lemma F_eq (hX : 0 ≤ X) (k : ℝ) :
    F k X = CC X * (∫ x in (0 : ℝ)..X, (y₀ X x - (k - 1) * qq X x)) - (k - 1) * Ta X := by
  rw [intervalIntegral.integral_sub ((cont_y₀ X).intervalIntegrable _ _)
    (((cont_q X).const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, F, Pa_eq hX]
  ring

/-! ### `k = 3` -/

noncomputable def gK : ℝ := ∫ x in (0 : ℝ)..1, Real.exp (x ^ 2) / yh x

lemma cont_gK : Continuous fun x => Real.exp (x ^ 2) / yh x :=
  (by fun_prop : Continuous fun x : ℝ => Real.exp (x ^ 2)).div cont_yh fun x =>
    (zero_lt_one.trans_le (one_le_yh x)).ne'

lemma g_le (h : 1 ≤ X) : ∫ x in (0 : ℝ)..X, Real.exp (x ^ 2) / yh x ≤ gK + 2 * (Real.exp (X ^ 2) / (1 + X ^ 2)) := by
  have d : ∀ x, HasDerivAt (fun x => 2 * (Real.exp (x ^ 2) / (1 + x ^ 2)))
      (4 * x ^ 3 * Real.exp (x ^ 2) / (1 + x ^ 2) ^ 2) x := fun x => by
    have p : 1 + x ^ 2 ≠ 0 := by positivity
    refine ((((hasDerivAt_pow 2 x).exp).div ((hasDerivAt_pow 2 x).const_add 1) p).const_mul 2).congr_deriv ?_
    push_cast; field_simp; ring
  have cd : Continuous fun x : ℝ => 4 * x ^ 3 * Real.exp (x ^ 2) / (1 + x ^ 2) ^ 2 :=
    (by fun_prop : Continuous fun x : ℝ => 4 * x ^ 3 * Real.exp (x ^ 2)).div (by fun_prop) fun x => by positivity
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (cd.intervalIntegrable 1 X)
  have le : ∫ x in (1 : ℝ)..X, Real.exp (x ^ 2) / yh x ≤ ∫ x in (1 : ℝ)..X, 4 * x ^ 3 * Real.exp (x ^ 2) / (1 + x ^ 2) ^ 2 := by
    refine intervalIntegral.integral_mono_on h (cont_gK.intervalIntegrable _ _) (cd.intervalIntegrable _ _) fun x hx => ?_
    have x1 := hx.1
    have y1 := one_le_yh x
    have y2 : yh x ≤ 2 * x := by have := yh_sq x; nlinarith
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have ee := Real.exp_pos (x ^ 2)
    have h1 : (1 + x ^ 2) ^ 2 ≤ 4 * x ^ 3 * yh x := by
      have : (1 + x ^ 2) ^ 2 = (1 + x ^ 2) * yh x * yh x := by rw [mul_assoc, ← pow_two, yh_sq]; ring
      rw [this]
      have : (1 + x ^ 2) * yh x ≤ (2 * x ^ 2) * (2 * x) := by gcongr; nlinarith
      nlinarith
    nlinarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont_gK.intervalIntegrable 0 1) (cont_gK.intervalIntegrable 1 X)]
  have : 0 < Real.exp ((1 : ℝ) ^ 2) := Real.exp_pos _
  simp only [e] at le
  have : 0 < Real.exp ((1 : ℝ) ^ 2) / (1 + 1 ^ 2) := by positivity
  change gK + _ ≤ _
  linarith

lemma gK_nonneg : 0 ≤ gK := intervalIntegral.integral_nonneg zero_le_one fun x _ =>
  div_nonneg (Real.exp_pos _).le (zero_le_one.trans (one_le_yh x))

/-- `∫ (ŷ - y)` is bounded. -/
lemma diff_int (h : 1 ≤ X) : ∫ x in (0 : ℝ)..X, (yh x - y₀ X x) ≤ gK + 2 := by
  have h0 : 0 ≤ X := zero_le_one.trans h
  have : ∫ x in (0 : ℝ)..X, (yh x - y₀ X x) ≤ ∫ x in (0 : ℝ)..X, CC X * (Real.exp (x ^ 2) / yh x) := by
    refine intervalIntegral.integral_mono_on h0 ((cont_yh.sub (cont_y₀ X)).intervalIntegrable _ _)
      ((cont_gK.const_mul _).intervalIntegrable _ _) fun x hx => ?_
    have y1 := one_le_yh x
    rw [← mul_div_assoc, le_div_iff₀ (by linarith), ← diff_eq hx]
    exact mul_le_mul_of_nonneg_left (by linarith [y₀_nonneg X x]) (by linarith [y₀_le X x])
  rw [intervalIntegral.integral_const_mul] at this
  have h1 := mul_le_mul_of_nonneg_left (g_le h) (CC_pos X).le
  have h2 : CC X * (Real.exp (X ^ 2) / (1 + X ^ 2)) = 1 := by
    have p : 1 + X ^ 2 ≠ 0 := by positivity
    have := mu_mul X
    simp only [mu] at this
    rw [CC]; field_simp; linear_combination this
  have h3 := mul_le_mul_of_nonneg_right (CC_le_one X) gK_nonneg
  nlinarith

lemma log_le (h : 0 ≤ X) : Real.log (1 + X) ≤ ∫ x in (0 : ℝ)..X, 1 / yh x := by
  have d : ∀ x ∈ uIcc 0 X, HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + x)) x := fun x hx => by
    have := (mem_of h hx).1
    exact ((hasDerivAt_id x).const_add 1).log (by simp only [id]; linarith)
  have c : ContinuousOn (fun x : ℝ => 1 / (1 + x)) (uIcc 0 X) := by
    refine continuousOn_const.div (by fun_prop) fun x hx => ?_
    have := (mem_of h hx).1; linarith
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable
  have c2 : Continuous fun x => 1 / yh x := continuous_const.div cont_yh fun x => (zero_lt_one.trans_le (one_le_yh x)).ne'
  simp only [add_zero, Real.log_one, sub_zero] at e
  rw [← e]
  refine intervalIntegral.integral_mono_on h c.intervalIntegrable (c2.intervalIntegrable _ _) fun x hx => ?_
  have := one_le_yh x
  refine one_div_le_one_div_of_le (by linarith) ?_
  have := yh_sq x; nlinarith [hx.1]

/-- `F₃ > 0` for large `X`. -/
lemma F_three : ∃ X, 1 ≤ X ∧ 0 < F 3 X := by
  have lim : Tendsto (fun X => Real.log (1 + X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  obtain ⟨X, h1, h2⟩ := ((lim.eventually (eventually_gt_atTop (2 * (gK + 2) + 2))).and (eventually_ge_atTop 1)).exists
  have h0 : 0 ≤ X := zero_le_one.trans h2
  refine ⟨X, h2, ?_⟩
  have c2 : Continuous fun x => 1 / yh x := continuous_const.div cont_yh fun x => (zero_lt_one.trans_le (one_le_yh x)).ne'
  have cd : Continuous fun x => yh x - y₀ X x := cont_yh.sub (cont_y₀ X)
  have low : ∫ x in (0 : ℝ)..X, ((1 + mm) * (1 / yh x) - 2 * (yh x - y₀ X x)) ≤
      ∫ x in (0 : ℝ)..X, (y₀ X x - (3 - 1) * qq X x) := by
    refine intervalIntegral.integral_mono_on h0 (((c2.const_mul _).sub (cd.const_mul _)).intervalIntegrable _ _)
      (((cont_y₀ X).sub ((cont_q X).const_mul _)).intervalIntegrable _ _) fun x _ => ?_
    have d := den_pos X x
    have y1 := one_le_yh x
    have y2 := y₀_nonneg X x
    have y3 := y₀_le X x
    have e : y₀ X x - (3 - 1) * qq X x =
        2 * (1 + mm) / (yh x + y₀ X x) - (yh x - y₀ X x) * ((2 * yh x + y₀ X x) / (yh x + y₀ X x)) := by
      rw [qq, show x ^ 2 = yh x ^ 2 - 1 by rw [yh_sq]; ring]; field_simp; ring
    have a1 : (1 + mm) * (1 / yh x) ≤ 2 * (1 + mm) / (yh x + y₀ X x) := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) d]
      have := mm_pos; nlinarith
    have a2 : (2 * yh x + y₀ X x) / (yh x + y₀ X x) ≤ 2 := by rw [div_le_iff₀ d]; linarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ yh x - y₀ X x)
    rw [e]; linarith
  rw [intervalIntegral.integral_sub ((c2.const_mul _).intervalIntegrable _ _) ((cd.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at low
  have l1 := log_le h0
  have l2 := diff_int h2
  have l3 := Ta_le h2
  have c0 := CC_pos X
  rw [F_eq h0]
  have m0 := mm_pos
  have pl : 0 ≤ ∫ x in (0 : ℝ)..X, 1 / yh x := (Real.log_nonneg (by linarith)).trans l1
  have l4 : 2 < ∫ x in (0 : ℝ)..X, (y₀ X x - (3 - 1) * qq X x) := by
    have h5 := mul_nonneg m0.le pl
    refine lt_of_lt_of_le ?_ low
    generalize (∫ x in (0 : ℝ)..X, 1 / yh x) = u at *
    generalize (∫ x in (0 : ℝ)..X, (yh x - y₀ X x)) = v at *
    have h6 : (1 + mm) * u = u + mm * u := by ring
    rw [h6]; linarith
  have := mul_lt_mul_of_pos_left l4 c0
  nlinarith

/-! ### `k > 3` -/

/-- `F_k < 0` for large `X`. -/
lemma F_neg (hk : 3 < k) (Y : ℝ) : ∃ X, Y < X ∧ F k X < 0 := by
  set c := 2 + 2 * mm + (k - 3) * mm + (k - 3) / 2 with hc
  have k3 : 0 < k - 3 := by linarith
  have m0 := mm_pos
  obtain ⟨X, h1, h2, h3, h4⟩ := ((eventually_gt_atTop Y).and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (mm + 1)).and (eventually_gt_atTop (4 * c / (k - 3)))))).exists
  have h0 : 0 ≤ X := zero_le_one.trans h2
  refine ⟨X, h1, ?_⟩
  have up : ∫ x in (0 : ℝ)..X, (y₀ X x - (k - 1) * qq X x) ≤ ∫ x in (0 : ℝ)..X, (c - (k - 3) / 2 * x) := by
    refine intervalIntegral.integral_mono_on h0 (((cont_y₀ X).sub ((cont_q X).const_mul _)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => c - (k - 3) / 2 * x).intervalIntegrable _ _) fun x hx => ?_
    have d := den_pos X x
    have y1 := one_le_yh x
    have y2 := y₀_nonneg X x
    have y3 := y₀_le X x
    have y4 := yh_sq x
    have a1 : (x - 1) / 2 ≤ x ^ 2 / (yh x + y₀ X x) := by
      rw [div_le_div_iff₀ two_pos d]
      rcases le_total x 1 with h | h
      · nlinarith [sq_nonneg x]
      · have : yh x ≤ x + 1 := by nlinarith
        nlinarith
    have a2 : (2 + 2 * mm + (k - 3) * mm) / (yh x + y₀ X x) ≤ 2 + 2 * mm + (k - 3) * mm :=
      div_le_self (by positivity) (by linarith)
    have a3 : y₀ X x ≤ (2 + 2 * x ^ 2) / (yh x + y₀ X x) := by
      rw [le_div_iff₀ d]; nlinarith
    have e : y₀ X x - (k - 1) * qq X x = y₀ X x - (2 + 2 * x ^ 2) / (yh x + y₀ X x) +
        (2 + 2 * mm + (k - 3) * mm) / (yh x + y₀ X x) - (k - 3) * (x ^ 2 / (yh x + y₀ X x)) := by
      rw [qq]; field_simp; ring
    have a4 := mul_le_mul_of_nonneg_left a1 k3.le
    rw [e, hc]; linarith
  have ei : ∫ x in (0 : ℝ)..X, (c - (k - 3) / 2 * x) = c * X - (k - 3) / 4 * X ^ 2 := by
    rw [intervalIntegral.integral_sub (by simp) ((by fun_prop : Continuous fun x : ℝ => (k - 3) / 2 * x).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    simp; ring
  rw [ei] at up
  have l3 := Ta_nonneg h0 (by nlinarith)
  rw [div_lt_iff₀ k3] at h4
  rw [F_eq h0]
  have c0 := CC_pos X
  have neg : c * X - (k - 3) / 4 * X ^ 2 < 0 := by nlinarith
  have := mul_neg_of_pos_of_neg c0 (up.trans_lt neg)
  have := mul_nonneg (by linarith : 0 ≤ k - 1) l3
  linarith

/-- `F_k` is bounded below by a function that tends to `0`. -/
lemma F_low (hk : 1 ≤ k) (h : 1 ≤ X) : -((k - 1) * (CC X * (X ^ 3 + 1))) ≤ F k X := by
  have h0 : 0 ≤ X := zero_le_one.trans h
  have up : ∫ x in (0 : ℝ)..X, qq X x ≤ ∫ _ in (0 : ℝ)..X, X ^ 2 := by
    refine intervalIntegral.integral_mono_on h0 ((cont_q X).intervalIntegrable _ _) (by simp) fun x hx => ?_
    have d := den_pos X x
    have y1 := one_le_yh x
    have y2 := y₀_nonneg X x
    have := sq_le hx
    rw [qq, div_le_iff₀ d]
    nlinarith [mm_pos, sq_nonneg X]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at up
  have py : 0 ≤ ∫ x in (0 : ℝ)..X, y₀ X x := intervalIntegral.integral_nonneg h0 fun x _ => y₀_nonneg X x
  have c0 := CC_pos X
  have := mul_nonneg c0.le py
  have t := Ta_le h
  have a1 := mul_le_mul_of_nonneg_left up c0.le
  have a2 : -(CC X * (X ^ 3 + 1)) ≤ Pa X := by rw [Pa_eq h0]; nlinarith
  have := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ k - 1)
  rw [F]; nlinarith

lemma low_tendsto : Tendsto (fun X => CC X * (X ^ 3 + 1)) atTop (𝓝 0) := by
  have := (((exp_poly_tendsto 0).add (exp_poly_tendsto 2)).add (exp_poly_tendsto 3)).add (exp_poly_tendsto 5)
  simp only [add_zero] at this
  refine this.congr fun X => ?_
  simp only [CC]; ring

lemma Ia_low : ∀ᶠ X in atTop, I₀ / 2 < Ia X := by
  have l1 : Tendsto (fun X => ∫ x in (0 : ℝ)..X, mu x * yh x) atTop (𝓝 I₀) :=
    intervalIntegral_tendsto_integral_Ioi 0 int_a.integrableOn tendsto_id
  have l2 := l1.sub low_tendsto
  rw [sub_zero] at l2
  filter_upwards [l2.eventually (lt_mem_nhds (half_lt_self I₀_pos)), eventually_ge_atTop 1] with X h1 h
  have h0 : 0 ≤ X := zero_le_one.trans h
  refine h1.trans_le ?_
  have e : (∫ x in (0 : ℝ)..X, mu x * yh x) - Ia X = ∫ x in (0 : ℝ)..X, mu x * (yh x - y₀ X x) := by
    have c1 : Continuous fun x => mu x * yh x := cont_mu.mul cont_yh
    rw [Ia, ← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) ((cont_a X).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have le : ∫ x in (0 : ℝ)..X, mu x * (yh x - y₀ X x) ≤ ∫ _ in (0 : ℝ)..X, CC X :=
    intervalIntegral.integral_mono_on h0 ((cont_mu.mul (cont_yh.sub (cont_y₀ X))).intervalIntegrable _ _) (by simp)
      fun x hx => mu_diff_le hx
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at le
  have c0 := CC_pos X
  have : CC X * X ≤ CC X * (X ^ 3 + 1) := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h0 h0]) c0.le
  linarith

/-- **The choice of the parameters.** -/
theorem signs : ∃ k γ X₀ X₁ X₂ X₃ : ℝ, 0 < X₀ ∧ X₀ < X₁ ∧ X₁ < X₂ ∧ X₂ < X₃ ∧
    0 < Mel k γ X₀ ∧ Mel k γ X₁ < 0 ∧ 0 < Mel k γ X₂ ∧ Mel k γ X₃ < 0 := by
  obtain ⟨X₁, h1, F1⟩ := F_three
  have X10 : 0 < X₁ := zero_lt_one.trans_le h1
  -- `k` slightly above `3`
  obtain ⟨k, hk, Fk⟩ : ∃ k, 3 < k ∧ 0 < F k X₁ := by
    have c : Continuous fun k => F k X₁ := by unfold F; fun_prop
    obtain ⟨k, h, h'⟩ := (((c.tendsto 3).mono_left (nhdsWithin_le_nhds (s := Ioi 3))).eventually
      (lt_mem_nhds F1) |>.and self_mem_nhdsWithin).exists
    exact ⟨k, h', h⟩
  obtain ⟨X₂, h12, F2⟩ := F_neg hk X₁
  have X20 : 0 < X₂ := X10.trans h12
  have L0 : 0 < Lk k := by have := mm_gt; have := mm_pos; unfold Lk; nlinarith
  have I1 := Ia_pos X10
  have I2 := Ia_pos X20
  obtain ⟨γ, g1, g2⟩ : ∃ γ, max 0 (Lk k + F k X₂ / Ia X₂) < γ ∧ γ < Lk k :=
    exists_between (max_lt L0 (by linarith [div_neg_of_neg_of_pos F2 I2]))
  have g0 : 0 < γ := (le_max_left _ _).trans_lt g1
  have g3 : Lk k + F k X₂ / Ia X₂ < γ := (le_max_right _ _).trans_lt g1
  -- `X₃`
  have lim : Tendsto (fun X => (k - 1) * (CC X * (X ^ 3 + 1))) atTop (𝓝 0) := by
    simpa using low_tendsto.const_mul (k - 1)
  have p3 : 0 < (Lk k - γ) * (I₀ / 2) := mul_pos (by linarith) (by linarith [I₀_pos])
  obtain ⟨X₃, h23, a1, a2, a3⟩ := ((eventually_gt_atTop X₂).and ((eventually_ge_atTop 1).and
    (Ia_low.and (lim.eventually (gt_mem_nhds p3))))).exists
  -- `X₀`
  obtain ⟨X₀, b1, b2, b3⟩ : ∃ X₀, 0 < X₀ ∧ X₀ < X₁ ∧ k * X₀ ^ 2 < γ := by
    have c : Tendsto (fun x : ℝ => k * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => k * x ^ 2 := by fun_prop
      have := this.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨x, h, h'⟩ := ((c.eventually (gt_mem_nhds g0)).and (Ioo_mem_nhdsGT X10)).exists
    exact ⟨x, h'.1, h'.2, h⟩
  refine ⟨k, γ, X₀, X₁, X₂, X₃, b1, b2, h12, h23, ?_, ?_, ?_, ?_⟩
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on (((cont_a X₀).mul (by
      have := cont_y₀ X₀; fun_prop)).intervalIntegrable _ _) (fun x hx => ?_) b1
    refine mul_pos (mul_pos (mu_pos x) (Real.sqrt_pos.2 (rad_pos (pow_lt_pow_left₀ hx.2 hx.1.le two_ne_zero)))) ?_
    have : k * x ^ 2 ≤ k * X₀ ^ 2 := by
      have := pow_le_pow_left₀ hx.1.le hx.2.le 2; nlinarith
    nlinarith [sq_nonneg (y₀ X₀ x)]
  · rw [Mel_eq X10.le]
    have := mul_neg_of_neg_of_pos (by linarith : γ - Lk k < 0) I1
    linarith
  · rw [Mel_eq X20.le]
    have : F k X₂ / Ia X₂ < γ - Lk k := by linarith
    rw [div_lt_iff₀ I2] at this
    linarith
  · rw [Mel_eq (by linarith)]
    have := F_low (k := k) (by linarith) a1
    have : (Lk k - γ) * (I₀ / 2) < (Lk k - γ) * Ia X₃ := mul_lt_mul_of_pos_left a2 (by linarith)
    linarith

end Gasull3.Centre
