module

public import Gasull3.Upper.OneRoot
public import Gasull3.Upper.Cycle

/-!
# Periodic orbits with `a ≤ 0` in sheared coordinates

* `angle_pos` (Lemma 3.2 of the paper): `y² - x y' > 0` on a periodic orbit, so it turns monotonically.
* `shear` (Proposition 3.3): for `q > 0` a periodic orbit needs `p(-q) < 0` or `d + 3q > b (e - 2dq - 3q²)`, by a
  function of `x + q y` and `y` that increases along the orbit.
* `no_orbit_shear` (Proposition 3.5): the choice `q = -d/3`.

Here `D = -d`, `B = -e`, `2A = a = -b`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Gasull3.Upper

/-! ## The function `k₃` -/

/-- `k₃(z) = ∫₀¹ u³ exp(-z u²) du`. -/
noncomputable def k3 (z : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, u ^ 3 * Real.exp (-z * u ^ 2)

/-- `-k₃'`. -/
noncomputable def k5 (z : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, u ^ 5 * Real.exp (-z * u ^ 2)

lemma k3_pos (z : ℝ) : 0 < k3 z :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (fun u hu => mul_pos (pow_pos hu.1 3) (Real.exp_pos _)) one_pos

lemma k3_der (z : ℝ) : HasDerivAt k3 (-k5 z) z := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun z u : ℝ => u ^ 3 * Real.exp (-z * u ^ 2)) (F' := fun z u => -(u ^ 5 * Real.exp (-z * u ^ 2)))
    (x₀ := z) (s := Metric.ball z 1) (bound := fun _ => Real.exp (|z| + 1)) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun x => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).aestronglyMeasurable) ?_ (by simp) ?_).2
  · refine h.congr_deriv ?_
    rw [k5, intervalIntegral.integral_neg]
  · refine Eventually.of_forall fun u hu x hx => ?_
    rw [uIoc_of_le zero_le_one] at hu
    have h1 : u ^ 5 ≤ 1 := pow_le_one₀ hu.1.le hu.2
    have h2 : u ^ 2 ≤ 1 := pow_le_one₀ hu.1.le hu.2
    have h3 : |x| ≤ |z| + 1 := by
      have := abs_sub_abs_le_abs_sub x z
      rw [Metric.mem_ball, Real.dist_eq] at hx; linarith
    have h4 : -x * u ^ 2 ≤ |z| + 1 := by
      have := mul_le_mul_of_nonneg_right (neg_le_abs x) (sq_nonneg u)
      nlinarith [abs_nonneg x]
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu.1.le 5) (Real.exp_pos _).le)]
    calc u ^ 5 * Real.exp (-x * u ^ 2) ≤ 1 * Real.exp (|z| + 1) :=
          mul_le_mul h1 (Real.exp_le_exp.2 h4) (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _
  · refine Eventually.of_forall fun u _ x _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => -x * u ^ 2) (-1 * u ^ 2) x := (hasDerivAt_id x).neg.mul_const _
    exact (h1.exp.const_mul (u ^ 3)).congr_deriv (by ring)

/-- Integration by parts. -/
lemma k5_eq (z : ℝ) : z * k5 z = 2 * k3 z - Real.exp (-z) / 2 := by
  have d : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u ^ 4 * Real.exp (-z * u ^ 2) / 2)
      (2 * (u ^ 3 * Real.exp (-z * u ^ 2)) - z * (u ^ 5 * Real.exp (-z * u ^ 2))) u := fun u => by
    refine (((hasDerivAt_pow 4 u).mul ((hasDerivAt_pow 2 u).const_mul (-z)).exp).div_const 2).congr_deriv ?_
    push_cast; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun u _ => d u)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  change 2 * k3 z - z * k5 z = _ at h
  norm_num at h
  linarith

/-! ## The angular velocity -/

/-- `Θ = y² - x y'`. -/
noncomputable def Th (D B f A : ℝ) (p : ℝ × ℝ) : ℝ := p.2 ^ 2 - p.1 * gg D B f A p.1 p.2

variable {D B f A τ : ℝ} {P : ℝ → ℝ × ℝ}

/-- `x Θ' = 2y² (ax - y)` where `Θ = 0`. -/
lemma Per.dTh (h : Per D B f A P τ) (t : ℝ) : ∃ θ, HasDerivAt (fun t => Th D B f A (P t)) θ t ∧
    (Th D B f A (P t) = 0 → (P t).1 * θ = 2 * (P t).2 ^ 2 * (2 * A * (P t).1 - (P t).2)) := by
  have dx := h.dx t
  have dy := h.dy t
  have d := (dy.pow 2).sub ((((((dx.mul dy).const_mul (2 * A)).sub (dx.pow 4)).sub
    (((dx.pow 3).mul dy).const_mul D)).sub (((dx.pow 2).mul (dy.pow 2)).const_mul B)).add
    ((dx.mul (dy.pow 3)).const_mul f))
  refine ⟨_, d.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_), fun h0 => ?_⟩
  · simp only [Th, gg, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring
  · simp only [Pi.pow_apply]
    simp only [Th, gg] at h0 ⊢
    push_cast
    generalize (P t).1 = x at h0 ⊢
    generalize (P t).2 = y at h0 ⊢
    linear_combination (2 * A * x - D * x ^ 3 - 2 * B * x ^ 2 * y + 3 * f * x * y ^ 2 + 2 * y) * h0

/-- A solution of a linear equation that vanishes once is zero. -/
lemma lin_zero {ψ m : ℝ → ℝ} (cm : Continuous m) (d : ∀ t, HasDerivAt ψ (m t * ψ t) t) {s : ℝ} (h0 : ψ s = 0) (t : ℝ) :
    ψ t = 0 := by
  have dI : ∀ t, HasDerivAt (fun t => ∫ u in s..t, m u) (m t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (cm.intervalIntegrable _ _)
      (cm.stronglyMeasurableAtFilter _ _) cm.continuousAt
  have dE : ∀ t, HasDerivAt (fun t => ψ t * Real.exp (-∫ u in s..t, m u)) 0 t := fun t =>
    ((d t).mul (dI t).neg.exp).congr_deriv (by ring)
  have := is_const_of_deriv_eq_zero (fun t => (dE t).differentiableAt) (fun t => (dE t).deriv) t s
  simp only [h0, zero_mul] at this
  exact (mul_eq_zero.1 this).resolve_right (Real.exp_pos _).ne'

lemma Per.cx (h : Per D B f A P τ) : Continuous fun t => (P t).1 :=
  continuous_iff_continuousAt.2 fun t => (h.dx t).continuousAt

lemma Per.cy (h : Per D B f A P τ) : Continuous fun t => (P t).2 :=
  continuous_iff_continuousAt.2 fun t => (h.dy t).continuousAt

/-- The line `y = ax` is not tangent to the orbit. -/
lemma Per.not_tangent (h : Per D B f A P τ) {s : ℝ} (hy : (P s).2 ≠ 0) (h1 : 2 * A * (P s).1 = (P s).2) 
    (h2 : Th D B f A (P s) = 0) : False := by
  have x0 : (P s).1 ≠ 0 := fun k => hy (by rw [← h1, k, mul_zero])
  -- the cubic part vanishes on the line
  have c0 : -1 - D * (2 * A) - B * (2 * A) ^ 2 + f * (2 * A) ^ 3 = 0 := by
    have : (P s).1 ^ 4 * (-1 - D * (2 * A) - B * (2 * A) ^ 2 + f * (2 * A) ^ 3) = 0 := by
      simp only [Th, gg, ← h1] at h2
      linear_combination -h2
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 4 x0)
  have z := lin_zero (ψ := fun t => 2 * A * (P t).1 - (P t).2)
    (m := fun t => -(D * (P t).1 ^ 2 + B * (P t).1 * ((P t).2 + 2 * A * (P t).1) -
      f * ((P t).2 ^ 2 + (P t).2 * (2 * A * (P t).1) + (2 * A * (P t).1) ^ 2)))
    (by have := h.cx; have := h.cy; fun_prop) (fun t => by
      refine (((h.dx t).const_mul (2 * A)).sub (h.dy t)).congr_deriv ?_
      simp only [gg]; linear_combination (-(P t).1 ^ 3) * c0) (s := s) (by simp only [h1, sub_self])
  obtain ⟨t₀, X, hX, e, -⟩ := h.exists_max
  have := z t₀
  simp only [e, sub_zero] at this
  have : 2 * A = 0 := (mul_eq_zero.1 this).resolve_right hX.ne'
  exact hy (by rw [← h1, this, zero_mul])

/-- Between two zeros of `y`: the upper arc through a point with `y > 0`. -/
lemma Per.upper (h : Per D B f A P τ) {t₀ : ℝ} (hy : 0 < (P t₀).2) : ∃ a b, a < t₀ ∧ t₀ < b ∧ (P a).2 = 0 ∧ (P b).2 = 0 ∧
    ∀ t ∈ Ioo a b, 0 < (P t).2 := by
  obtain ⟨u, X, -, e, -⟩ := h.exists_max
  have e0 : (P u).2 = 0 := by rw [e]
  have per : Function.Periodic (fun t => (P t).2) τ := fun t => by simp only [h.per t]
  obtain ⟨b', hb', eb⟩ := per.exists_mem_Ico h.pos u t₀
  obtain ⟨a', ha', ea⟩ := per.exists_mem_Ico h.pos u (t₀ - τ)
  have hb0 : (P b').2 = 0 := eb.symm.trans e0
  have ha0 : (P a').2 = 0 := ea.symm.trans e0
  have cl : IsClosed {t | (P t).2 = 0} := isClosed_eq h.cy continuous_const
  have ne : ∀ {t}, (P t).2 = 0 → t ≠ t₀ := fun k k' => by rw [k'] at k; exact hy.ne' k
  obtain ⟨b, hb, bl⟩ := (isCompact_Icc.inter_left cl).exists_isLeast (s := {t | (P t).2 = 0} ∩ Icc t₀ b') ⟨b', hb0, hb'.1, le_rfl⟩
  obtain ⟨a, ha, al⟩ := (isCompact_Icc.inter_left cl).exists_isGreatest (s := {t | (P t).2 = 0} ∩ Icc a' t₀)
    ⟨a', ha0, le_rfl, by have := ha'.2; linarith⟩
  have hat : a < t₀ := lt_of_le_of_ne ha.2.2 (ne ha.1)
  have htb : t₀ < b := lt_of_le_of_ne hb.2.1 (ne hb.1).symm
  refine ⟨a, b, hat, htb, ha.1, hb.1, fun t ht => ?_⟩
  have nz : ∀ s ∈ Ioo a b, (P s).2 ≠ 0 := fun s hs k => by
    rcases le_total s t₀ with c | c
    · exact absurd (al ⟨k, ha.2.1.trans hs.1.le, c⟩) (not_le.2 hs.1)
    · exact absurd (bl ⟨k, c, hs.2.le.trans hb.2.2⟩) (not_le.2 hs.2)
  by_contra hc
  have hc := not_lt.1 hc
  obtain ⟨s, hs, es⟩ := (isPreconnected_Ioo (a := a) (b := b)).intermediate_value ht ⟨hat, htb⟩ h.cy.continuousOn ⟨hc, hy.le⟩
  exact nz s hs es

/-- A zero of `Θ` followed by positive values. -/
lemma last_zero {φ : ℝ → ℝ} (c : Continuous φ) {t b : ℝ} (htb : t < b) (h0 : φ t ≤ 0) (hb : 0 < φ b) :
    ∃ s ∈ Ico t b, φ s = 0 ∧ ∀ d, HasDerivAt φ d s → 0 ≤ d := by
  obtain ⟨s, hs, hm⟩ := (isCompact_Icc.inter_left (isClosed_le c continuous_const)).exists_isGreatest
    (s := {t | φ t ≤ 0} ∩ Icc t b) ⟨t, h0, le_rfl, htb.le⟩
  have sb : s < b := lt_of_le_of_ne hs.2.2 fun k => by have := hs.1; rw [k] at this; exact absurd hb (not_lt.2 this)
  have aft : ∀ r ∈ Ioo s b, 0 < φ r := fun r hr => by
    by_contra k
    exact absurd (hm ⟨not_lt.1 k, hs.2.1.trans hr.1.le, hr.2.le⟩) (not_le.2 hr.1)
  have s0 : φ s = 0 := le_antisymm hs.1 (ge_of_tendsto (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT sb] with r hr using (aft r hr).le))
  refine ⟨s, ⟨hs.2.1, sb⟩, s0, fun d hd => ?_⟩
  by_contra k
  obtain ⟨⟨ε, hε, hh⟩, -⟩ := neg_deriv_signs hd s0 (not_le.1 k)
  obtain ⟨r, h1, h2⟩ := exists_between (lt_min sb (by linarith : s < s + ε))
  exact absurd (aft r ⟨h1, h2.trans_le (min_le_left _ _)⟩) (not_lt.2 (hh r h1 (h2.trans_le (min_le_right _ _))).le)

lemma Per.cTh (h : Per D B f A P τ) : Continuous fun t => Th D B f A (P t) :=
  continuous_iff_continuousAt.2 fun t => by obtain ⟨θ, d, -⟩ := h.dTh t; exact d.continuousAt

lemma Per.tip_pos (h : Per D B f A P τ) {t : ℝ} (hy : (P t).2 = 0) : (P t).1 ≠ 0 ∧ 0 < Th D B f A (P t) := by
  have x0 : (P t).1 ≠ 0 := fun k => h.ne_zero t (Prod.ext k hy)
  refine ⟨x0, ?_⟩
  have : Th D B f A (P t) = ((P t).1 ^ 2) ^ 2 := by simp only [Th, gg, hy]; ring
  rw [this]; positivity

/-- **Lemma 3.2**, in `y > 0`. -/
theorem angle_upper (h : Per D B f A P τ) (hA : A ≤ 0) {t₀ : ℝ} (hy : 0 < (P t₀).2) : 0 < Th D B f A (P t₀) := by
  by_contra hc
  have hc := not_lt.1 hc
  obtain ⟨a, b, ha, hb, ya, yb, yp⟩ := h.upper hy
  have xm : MonotoneOn (fun t => (P t).1) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) h.cx.continuousOn
      (fun t _ => (h.dx t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(h.dx t).deriv]; rw [interior_Icc] at ht; exact (yp t ht).le
  have two := two_pos (α := ℝ)
  rcases le_or_gt 0 (P t₀).1 with hx | hx
  · -- the last zero on the right
    obtain ⟨s, hs, s0, sd⟩ := last_zero h.cTh hb hc (h.tip_pos yb).2
    have ys := yp s ⟨ha.trans_le hs.1, hs.2⟩
    have xs : 0 ≤ (P s).1 := hx.trans (xm ⟨ha.le, hb.le⟩ ⟨ha.le.trans hs.1, hs.2.le⟩ hs.1)
    have xs : 0 < (P s).1 := lt_of_le_of_ne xs fun k => by
      simp only [Th, ← k, zero_mul, sub_zero] at s0
      exact (pow_pos ys 2).ne' s0
    obtain ⟨θ, d, e⟩ := h.dTh s
    have e := e s0
    have h1 := mul_nonneg xs.le (sd θ d)
    have h2 : 2 * A * (P s).1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) xs.le
    have h3 : 0 < 2 * (P s).2 ^ 2 * ((P s).2 - 2 * A * (P s).1) := mul_pos (by positivity) (by linarith)
    linarith
  · -- the first zero on the left
    obtain ⟨s', hs', s0, sd⟩ := last_zero (φ := fun t => Th D B f A (P (-t))) (h.cTh.comp continuous_neg)
      (t := -t₀) (b := -a) (by linarith) (by simpa using hc) (by simpa using (h.tip_pos ya).2)
    obtain ⟨s, rfl⟩ : ∃ s, s' = -s := ⟨-s', by ring⟩
    simp only [neg_neg] at s0
    have hs1 : s ≤ t₀ := by linarith [hs'.1]
    have hs2 : a < s := by linarith [hs'.2]
    have sb := hs1.trans_lt hb
    have ys := yp s ⟨hs2, sb⟩
    have xs : (P s).1 < 0 := (xm ⟨hs2.le, sb.le⟩ ⟨ha.le, hb.le⟩ hs1).trans_lt hx
    obtain ⟨θ, d, e⟩ := h.dTh s
    have e := e s0
    have θ0 : θ ≤ 0 := by
      have := sd (θ * -1) (HasDerivAt.comp (-s) (h₂ := fun t => Th D B f A (P t)) (by simpa using d) (hasDerivAt_neg _))
      linarith
    have G0 : 0 < 2 * A * (P s).1 - (P s).2 := by
      have h1 : 0 ≤ 2 * (P s).2 ^ 2 * (2 * A * (P s).1 - (P s).2) := by
        rw [← e]; exact mul_nonneg_of_nonpos_of_nonpos xs.le θ0
      have h2 : 0 ≤ 2 * A * (P s).1 - (P s).2 := nonneg_of_mul_nonneg_right h1 (by positivity)
      exact lt_of_le_of_ne h2 fun k => h.not_tangent ys.ne' (by linarith) s0
    -- the first time after `s` with `ax ≤ y`
    have xb : 0 ≤ (P b).1 := by
      by_contra k
      have k := not_le.1 k
      have dy := h.dy b
      have g0 : 0 < gg D B f A (P b).1 (P b).2 := by
        simp only [gg, yb]
        have : 0 < (-(P b).1) ^ 3 := pow_pos (by linarith) 3
        nlinarith
      obtain ⟨ε, hε, hh⟩ := (neg_deriv_signs (H := fun t => -(P t).2) dy.neg (by simp only [yb, neg_zero]) (by linarith)).2
      have m1 : max s (b - ε / 2) < b := max_lt sb (by linarith)
      have := hh _ ((by linarith : b - ε < b - ε / 2).trans_le (le_max_right _ _)) m1
      have := yp _ ⟨hs2.trans_le (le_max_left _ _), m1⟩
      linarith
    have cG : Continuous fun t => 2 * A * (P t).1 - (P t).2 := (h.cx.const_mul _).sub h.cy
    obtain ⟨r, hr, rl⟩ := (isCompact_Icc.inter_left (isClosed_le cG continuous_const)).exists_isLeast
      (s := {t | 2 * A * (P t).1 - (P t).2 ≤ 0} ∩ Icc s b)
      ⟨b, by simp only [mem_ofPred_eq, yb, sub_zero]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) xb, sb.le, le_rfl⟩
    have bef : ∀ t ∈ Ico s r, 0 < 2 * A * (P t).1 - (P t).2 := fun t ht => by
      by_contra k
      exact absurd (rl ⟨not_lt.1 k, ht.1, ht.2.le.trans hr.2.2⟩) (not_le.2 ht.2)
    have sr : s < r := lt_of_le_of_ne hr.2.1 fun k => by have := hr.1; rw [← k] at this; exact absurd G0 (not_lt.2 this)
    choose θ' dθ eθ using fun t => h.dTh t
    have Tn : ∀ t ∈ Icc s r, Th D B f A (P t) ≤ 0 := fun t ht =>
      image_le_of_deriv_right_lt_deriv_boundary' (B := fun _ => 0) (B' := fun _ => 0)
        (fun t _ => (dθ t).continuousAt.continuousWithinAt) (fun t _ => (dθ t).hasDerivWithinAt)
        s0.le continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
        (fun t ht k => by
          have y0 := yp t ⟨hs2.trans_le ht.1, ht.2.trans_le hr.2.2⟩
          have g := bef t ht
          have e := eθ t k
          have x0 : (P t).1 < 0 := by
            by_contra q
            have := mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * A ≤ 0) (not_lt.1 q)
            linarith
          have : 0 < (P t).1 * θ' t := by rw [e]; exact mul_pos (by positivity) g
          by_contra q
          exact absurd this (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg x0.le (not_lt.1 q)))) ht
    have rb : r < b := lt_of_le_of_ne hr.2.2 fun k => absurd (Tn r ⟨sr.le, le_rfl⟩) (not_le.2 (by rw [k]; exact (h.tip_pos yb).2))
    -- `1 - ax/y` decreases
    have yr : ∀ t ∈ Icc s r, 0 < (P t).2 := fun t ht => yp t ⟨hs2.trans_le ht.1, ht.2.trans_lt rb⟩
    have mono : MonotoneOn (fun t => 2 * A * (P t).1 / (P t).2) (Icc s r) := by
      have dd : ∀ t ∈ Icc s r, HasDerivAt (fun t => 2 * A * (P t).1 / (P t).2) (2 * A * Th D B f A (P t) / (P t).2 ^ 2) t :=
        fun t ht => (((h.dx t).const_mul (2 * A)).div (h.dy t) (yr t ht).ne').congr_deriv (by simp only [Th]; ring)
      refine monotoneOn_of_deriv_nonneg (convex_Icc s r) (fun t ht => (dd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (dd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      have ht := interior_subset ht
      rw [(dd t ht).deriv]
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (Tn t ht)) (sq_nonneg _)
    have h1 := mono ⟨le_rfl, sr.le⟩ ⟨sr.le, le_rfl⟩ sr.le
    have h2 : 1 < 2 * A * (P s).1 / (P s).2 := by rw [lt_div_iff₀ ys]; linarith
    have h3 : 2 * A * (P r).1 / (P r).2 ≤ 1 := by
      rw [div_le_iff₀ (yr r ⟨sr.le, le_rfl⟩)]; have := hr.1; simp only [mem_ofPred_eq] at this; linarith
    simp only at h1
    linarith

/-- **Lemma 3.2**: `y² - x y' > 0` on a periodic orbit with `a ≤ 0`. -/
theorem angle_pos (h : Per D B f A P τ) (hA : A ≤ 0) (t : ℝ) : 0 < Th D B f A (P t) := by
  rcases lt_trichotomy (P t).2 0 with hy | hy | hy
  · have := angle_upper h.neg hA (t₀ := t) (by simpa using hy)
    have e : Th D B f A (-P t) = Th D B f A (P t) := by simp only [Th, gg, Prod.fst_neg, Prod.snd_neg]; ring
    rwa [e] at this
  · exact (h.tip_pos hy).2
  · exact angle_upper h hA hy

/-! ## The function that increases -/

/-- `Ξ`, with `ξ = x + qy`, `C = d + 3q`, `P = p(-q)`, `k₁ = z k₃ + exp(-z)/2`. -/
noncomputable def Xi (b q C M R : ℝ) (x y : ℝ) : ℝ :=
  (x + q * y) * y * ((C * (x + q * y) ^ 2 - R * y ^ 2) * k3 (M * (x + q * y) ^ 2) -
      b * (M * (x + q * y) ^ 2 * k3 (M * (x + q * y) ^ 2) + Real.exp (-(M * (x + q * y) ^ 2)) / 2)) -
    Real.exp (-(M * (x + q * y) ^ 2)) / 2 * y ^ 2 - (x + q * y) ^ 4 * k3 (M * (x + q * y) ^ 2)

/-- The derivative of `Ξ` along the orbit. -/
theorem Per.dXi (h : Per D B f A P τ) (q : ℝ) (t : ℝ) :
    HasDerivAt (fun t => Xi (-(2 * A)) q (-D + 3 * q) (-B + 2 * D * q - 3 * q ^ 2) (-B * q + D * q ^ 2 - q ^ 3 - f) (P t).1 (P t).2)
      (q * Real.exp (-((-B + 2 * D * q - 3 * q ^ 2) * ((P t).1 + q * (P t).2) ^ 2)) * gg D B f A (P t).1 (P t).2 ^ 2 +
        Th D B f A (P t) * (((-(2 * A) * (-B + 2 * D * q - 3 * q ^ 2) - (-D + 3 * q)) * ((P t).1 + q * (P t).2) ^ 2 +
          3 * (-B * q + D * q ^ 2 - q ^ 3 - f) * (P t).2 ^ 2) * k3 ((-B + 2 * D * q - 3 * q ^ 2) * ((P t).1 + q * (P t).2) ^ 2) +
          -(2 * A) / 2 * Real.exp (-((-B + 2 * D * q - 3 * q ^ 2) * ((P t).1 + q * (P t).2) ^ 2)))) t := by
  set M := -B + 2 * D * q - 3 * q ^ 2 with hM
  have dy := h.dy t
  have dξ : HasDerivAt (fun t => (P t).1 + q * (P t).2) _ t := (h.dx t).add (dy.const_mul q)
  have dz : HasDerivAt (fun t => M * ((P t).1 + q * (P t).2) ^ 2) _ t := (dξ.pow 2).const_mul M
  have dk : HasDerivAt (fun t => k3 (M * ((P t).1 + q * (P t).2) ^ 2)) _ t := (k3_der _).comp t dz
  have dE : HasDerivAt (fun t => Real.exp (-(M * ((P t).1 + q * (P t).2) ^ 2))) _ t := dz.neg.exp
  have d := (((dξ.mul dy).mul ((((((dξ.pow 2).const_mul (-D + 3 * q)).sub
    ((dy.pow 2).const_mul (-B * q + D * q ^ 2 - q ^ 3 - f))).mul dk)).sub
    (((dz.mul dk).add (dE.div_const 2)).const_mul (-(2 * A))))).sub ((dE.div_const 2).mul (dy.pow 2))).sub ((dξ.pow 4).mul dk)
  refine (d.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · have r := k5_eq (M * ((P t).1 + q * (P t).2) ^ 2)
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Th]
    push_cast
    generalize k5 (M * ((P t).1 + q * (P t).2) ^ 2) = K5 at r ⊢
    generalize k3 (M * ((P t).1 + q * (P t).2) ^ 2) = K3 at r ⊢
    generalize Real.exp (-(M * ((P t).1 + q * (P t).2) ^ 2)) = E at r ⊢
    simp only [gg]
    generalize (P t).1 = x at r ⊢
    generalize (P t).2 = y at r ⊢
    rw [hM] at r ⊢
    linear_combination (-2 * (y + q * (2 * A * y - x ^ 3 - D * x ^ 2 * y - B * x * y ^ 2 + f * y ^ 3)) *
      (y * ((-D + 3 * q) * (x + q * y) ^ 2 - (-B * q + D * q ^ 2 - q ^ 3 - f) * y ^ 2 +
        2 * A * (-B + 2 * D * q - 3 * q ^ 2) * (x + q * y) ^ 2) - (x + q * y) ^ 3)) * r
  · simp only [Xi, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply]

/-- **Proposition 3.3.** -/
theorem shear (h : Per D B f A P τ) (hA : A ≤ 0) {q : ℝ} (hq : 0 < q) (hP : 0 ≤ -B * q + D * q ^ 2 - q ^ 3 - f)
    (hC : -D + 3 * q ≤ -(2 * A) * (-B + 2 * D * q - 3 * q ^ 2)) : False := by
  have d := h.dXi q
  have rest : ∀ t, 0 ≤ Th D B f A (P t) * (((-(2 * A) * (-B + 2 * D * q - 3 * q ^ 2) - (-D + 3 * q)) * ((P t).1 + q * (P t).2) ^ 2 +
          3 * (-B * q + D * q ^ 2 - q ^ 3 - f) * (P t).2 ^ 2) * k3 ((-B + 2 * D * q - 3 * q ^ 2) * ((P t).1 + q * (P t).2) ^ 2) +
          -(2 * A) / 2 * Real.exp (-((-B + 2 * D * q - 3 * q ^ 2) * ((P t).1 + q * (P t).2) ^ 2))) := fun t => by
    refine mul_nonneg (angle_pos h hA t).le (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _))) (k3_pos _).le) (mul_nonneg (by linarith) (Real.exp_pos _).le))
  have first : ∀ t, 0 ≤ q * Real.exp (-((-B + 2 * D * q - 3 * q ^ 2) * ((P t).1 + q * (P t).2) ^ 2)) *
      gg D B f A (P t).1 (P t).2 ^ 2 := fun t => by positivity
  have mono := monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => by
    rw [(d t).deriv]; exact add_nonneg (first t) (rest t)
  obtain ⟨t₀, X, hX, e, -⟩ := h.exists_max
  have hτ := h.pos
  -- constant around `t₀`
  set φ := fun t => Xi (-(2 * A)) q (-D + 3 * q) (-B + 2 * D * q - 3 * q ^ 2) (-B * q + D * q ^ 2 - q ^ 3 - f) (P t).1 (P t).2 with hφ
  have per : ∀ t, φ (t + τ) = φ t := fun t => by simp only [hφ, h.per t]
  have const : φ =ᶠ[𝓝 t₀] fun _ => φ t₀ := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - τ < t₀) (by linarith : t₀ < t₀ + τ)] with t ht
    refine le_antisymm ((mono ht.2.le).trans (per t₀).le) ?_
    have := mono ht.1.le
    have p := per (t₀ - τ)
    rw [sub_add_cancel] at p
    exact p.le.trans this
  have := (d t₀).deriv
  rw [const.deriv_eq, deriv_const] at this
  have h1 := rest t₀
  have h2 : 0 < q * Real.exp (-((-B + 2 * D * q - 3 * q ^ 2) * ((P t₀).1 + q * (P t₀).2) ^ 2)) *
      gg D B f A (P t₀).1 (P t₀).2 ^ 2 := by
    have : gg D B f A (P t₀).1 (P t₀).2 ^ 2 = (X ^ 3) ^ 2 := by simp only [e, gg]; ring
    rw [this]; positivity
  linarith

/-- **Proposition 3.5**: `d < 0`, `g₀ ≤ 0` and `a ≤ 0` exclude periodic orbits. -/
theorem no_orbit_shear (hD : 0 < D) (hf : 0 < f) (hg : g₀ D B f ≤ 0) (hA : A ≤ 0)
    (O : Set (ℝ × ℝ)) : ¬ IsPeriodicOrbit (fld D B f A) O := by
  intro hO
  obtain ⟨P, τ, h, -⟩ := per_of_orbit hO
  have q0 : 0 < D / 3 := by positivity
  have hP : -B * (D / 3) + D * (D / 3) ^ 2 - (D / 3) ^ 3 - f = -g₀ D B f := by unfold g₀; ring
  have hM : 0 < -B + 2 * D * (D / 3) - 3 * (D / 3) ^ 2 := by
    have : D / 3 * (-B + 2 * D * (D / 3) - 3 * (D / 3) ^ 2 - (D / 3) ^ 2) = f + -g₀ D B f := by unfold g₀; ring
    have h1 := (mul_pos_iff_of_pos_left q0).1 (this.symm ▸ (by linarith : 0 < f + -g₀ D B f))
    nlinarith [sq_nonneg (D / 3)]
  refine shear h hA q0 (by rw [hP]; linarith) ?_
  have : 0 ≤ -(2 * A) * (-B + 2 * D * (D / 3) - 3 * (D / 3) ^ 2) := mul_nonneg (by linarith) hM.le
  linarith

/-- On the ray `x = -qy` the angular velocity gives `b q + q y² p(-q) < 1`. -/
theorem shear_ray (h : Per D B f A P τ) (hA : A ≤ 0) (q : ℝ) :
    ∃ y, y ≠ 0 ∧ 0 < 1 - -(2 * A) * q - q * y ^ 2 * (-B * q + D * q ^ 2 - q ^ 3 - f) := by
  obtain ⟨t₁, X₁, h1, e1, -⟩ := h.exists_max
  obtain ⟨t₂, X₂, h2, e2, -⟩ := h.neg.exists_max
  have c : Continuous fun t => (P t).1 + q * (P t).2 := h.cx.add (h.cy.const_mul q)
  have e2 : P t₂ = (-X₂, 0) := by rw [← neg_neg (P t₂), e2]; simp
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge c (c := 0) ⟨t₂, by simp only [e2]; linarith⟩ ⟨t₁, by simp only [e1]; linarith⟩
  simp only at ht
  have ex : (P t).1 = -(q * (P t).2) := by linarith
  have T := angle_pos h hA t
  have y0 : (P t).2 ≠ 0 := fun k => by simp [Th, ex, k] at T
  refine ⟨(P t).2, y0, ?_⟩
  have e : Th D B f A (P t) = (P t).2 ^ 2 * (1 - -(2 * A) * q - q * (P t).2 ^ 2 * (-B * q + D * q ^ 2 - q ^ 3 - f)) := by
    simp only [Th, gg, ex]; ring
  rw [e] at T
  exact (mul_pos_iff_of_pos_left (by positivity)).1 T

end Gasull3.Upper
