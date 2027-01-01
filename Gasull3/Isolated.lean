module

public import Gasull3.Orbit

/-! # A hyperbolic closed solution gives an isolated periodic orbit -/

@[expose] public section

open Set Function Real Topology

namespace Gasull3
namespace Coef

variable {k : Coef ℝ} {M : ℝ → ℝ}

/-- Divided difference of `F` in its second variable. -/
noncomputable def FK (k : Coef ℝ) (θ m n : ℝ) : ℝ :=
  -2 * (k.pA (cos θ) (sin θ) * k.al (cos θ) (sin θ) * (m * n) +
    k.pA (cos θ) (sin θ) * k.be (cos θ) (sin θ) * (m + n) +
    k.pB (cos θ) (sin θ) * k.be (cos θ) (sin θ)) / (k.aD θ m * k.aD θ n)

lemma F_sub (θ m n : ℝ) (hm : k.aD θ m ≠ 0) (hn : k.aD θ n ≠ 0) :
    k.F θ m - k.F θ n = (m - n) * k.FK θ m n := by
  unfold F FK
  field_simp
  simp only [aD]
  ring

lemma FK_self (θ m : ℝ) : k.FK θ m m = k.FM θ m := by
  unfold FK FM; ring

lemma FK_pi (θ m n : ℝ) : k.FK (θ + π) m n = k.FK θ m n := by
  unfold FK
  rw [aD_pi, aD_pi]
  simp only [cos_add_pi, sin_add_pi, pA, pB, al, be, L, Q]; ring

lemma continuous_trig (k : Coef ℝ) :
    Continuous (fun θ => k.pA (cos θ) (sin θ)) ∧ Continuous (fun θ => k.pB (cos θ) (sin θ)) ∧
    Continuous (fun θ => k.al (cos θ) (sin θ)) ∧ Continuous (fun θ => k.be (cos θ) (sin θ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pA L; fun_prop
  · unfold pB Q; fun_prop
  · unfold al L; fun_prop
  · unfold be Q; fun_prop

lemma AngCycle.continuous_FM (h : k.AngCycle M) : Continuous fun θ => k.FM θ (M θ) := by
  have h0 := h.continuous
  obtain ⟨h1, h2, h3, h4⟩ := k.continuous_trig
  have : ∀ θ, k.aD θ (M θ) ^ 2 ≠ 0 := fun θ => pow_ne_zero 2 (h.neg θ).ne
  unfold FM
  exact Continuous.div (by fun_prop) (h.continuous_aD.pow 2) this

/-- A uniform tube around the closed solution. -/
theorem AngCycle.exists_eps (h : k.AngCycle M) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ θ m, |m - M θ| < ε → 0 < m ∧ k.aD θ m < 0 ∧
      |k.FK θ m (M θ) - k.FM θ (M θ)| < η := by
  set P : ℝ × ℝ → Prop := fun p => 0 < M p.1 + p.2 ∧ k.aD p.1 (M p.1 + p.2) < 0 ∧
    |k.FK p.1 (M p.1 + p.2) (M p.1) - k.FM p.1 (M p.1)| < η with hP
  have hM := h.continuous
  obtain ⟨h1, h2, h3, h4⟩ := k.continuous_trig
  have g1 := h1.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have g2 := h2.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have g3 := h3.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have g4 := h4.comp (continuous_fst (X := ℝ) (Y := ℝ))
  simp only [comp_def] at g1 g2 g3 g4
  have cD : Continuous fun p : ℝ × ℝ => k.aD p.1 (M p.1 + p.2) := by
    unfold aD; fun_prop
  have cD0 : Continuous fun p : ℝ × ℝ => k.aD p.1 (M p.1) := h.continuous_aD.comp continuous_fst
  have ev : ∀ θ, ∀ᶠ p in 𝓝 ((θ, 0) : ℝ × ℝ), P p := by
    intro θ
    have c1 : ContinuousAt (fun p : ℝ × ℝ => M p.1 + p.2) (θ, 0) := by fun_prop
    have c3 : ContinuousAt (fun p : ℝ × ℝ =>
        |k.FK p.1 (M p.1 + p.2) (M p.1) - k.FM p.1 (M p.1)|) (θ, 0) := by
      refine (ContinuousAt.sub ?_ (h.continuous_FM.comp continuous_fst).continuousAt).abs
      unfold FK
      refine ContinuousAt.div (Continuous.continuousAt (by fun_prop)) (cD.mul cD0).continuousAt ?_
      simpa using (h.neg θ).ne
    refine (c1.eventually_const_lt (by simpa using h.pos θ)).and
      ((cD.continuousAt.eventually_lt_const (by simpa using h.neg θ)).and
        (c3.eventually_lt_const ?_))
    simpa [FK_self] using hη
  set W : Set (ℝ × ℝ) := interior {p | P p} with hW
  have hsub : Icc (0 : ℝ) π ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨θ, z⟩ ⟨_, hz⟩
    rw [mem_singleton_iff] at hz
    dsimp only at hz
    subst hz
    exact mem_interior_iff_mem_nhds.2 (ev θ)
  obtain ⟨U, V, _, hV, hU, hV0, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  refine ⟨ε, hε, fun θ m hm => ?_⟩
  -- reduce the angle modulo `π`
  have hr := toIcoMod_mem_Ico pi_pos 0 θ
  set n := toIcoDiv pi_pos 0 θ
  have hθ : toIcoMod pi_pos 0 θ = θ - n • π := rfl
  rw [hθ, zero_add] at hr
  have e1 : M (θ - n • π) = M θ := h.per.sub_zsmul_eq n
  have e2 : ∀ x, k.aD (θ - n • π) x = k.aD θ x := fun x =>
    Periodic.sub_zsmul_eq (f := fun θ => k.aD θ x) (fun y => k.aD_pi y x) n
  have e3 : ∀ x y, k.FK (θ - n • π) x y = k.FK θ x y := fun x y =>
    Periodic.sub_zsmul_eq (f := fun θ => k.FK θ x y) (fun z => FK_pi z x y) n
  have e4 : ∀ x, k.FM (θ - n • π) x = k.FM θ x := fun x =>
    Periodic.sub_zsmul_eq (f := fun θ => k.FM θ x) (fun y => k.FM_pi y x) n
  have : ((θ - n • π, m - M θ) : ℝ × ℝ) ∈ W := by
    refine hUV ⟨hU ⟨hr.1, hr.2.le⟩, hball ?_⟩
    simpa [Real.dist_eq] using hm
  have hPp := interior_subset this
  simp only [hP, mem_ofPred_eq, e1, e2, e3, e4, add_sub_cancel] at hPp
  exact hPp

/-- Periodic weight straightening the linearised return map. -/
theorem AngCycle.exists_weight (h : k.AngCycle M) :
    ∃ (E : ℝ → ℝ) (c : ℝ), c ≠ 0 ∧ (∀ θ, 0 < E θ) ∧ Periodic E π ∧
      ∀ θ, HasDerivAt E (E θ * (c - k.FM θ (M θ))) θ := by
  set κ : ℝ → ℝ := fun θ => k.FM θ (M θ) with hκ
  have cκ : Continuous κ := h.continuous_FM
  have pκ : Periodic κ π := fun θ => by simp only [hκ, h.per θ, FM_pi]
  have hint : ∀ a b, IntervalIntegrable κ MeasureTheory.volume a b := fun a b =>
    cκ.intervalIntegrable a b
  set J : ℝ := ∫ θ in (0 : ℝ)..π, κ θ with hJ
  have hJ0 : J ≠ 0 := by
    have := pκ.intervalIntegral_add_eq 0 (-(π / 2))
    rw [zero_add, show -(π / 2) + π = π / 2 by ring] at this
    rw [hJ, this]; exact h.hyp
  refine ⟨fun θ => exp (J / π * θ - ∫ s in (0 : ℝ)..θ, κ s), J / π, div_ne_zero hJ0 pi_ne_zero,
    fun θ => exp_pos _, fun θ => ?_, fun θ => ?_⟩
  · have e1 : ∫ s in (0 : ℝ)..(θ + π), κ s = (∫ s in (0 : ℝ)..θ, κ s) + J := by
      have := pκ.intervalIntegral_add_eq_add 0 θ hint
      simpa [hJ] using this
    dsimp only
    rw [e1]
    congr 1
    have := pi_ne_zero
    field_simp
    ring
  · have d1 : HasDerivAt (fun θ => ∫ s in (0 : ℝ)..θ, κ s) (κ θ) θ :=
      intervalIntegral.integral_hasDerivAt_right (hint _ _)
        (cκ.stronglyMeasurableAtFilter _ _) cκ.continuousAt
    refine ((((hasDerivAt_id θ).const_mul (J / π)).sub d1).exp).congr_deriv ?_
    simp [hκ]

/-- Polar lift of a curve avoiding the origin. -/
theorem exists_polar_lift {x y x' y' : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (x' t) t)
    (hy : ∀ t, HasDerivAt y (y' t) t) (cx : Continuous x') (cy : Continuous y')
    (h0 : ∀ t, x t ^ 2 + y t ^ 2 ≠ 0) :
    ∃ r θ : ℝ → ℝ, (∀ t, 0 < r t) ∧ (∀ t, x t = r t * cos (θ t)) ∧ (∀ t, y t = r t * sin (θ t)) ∧
      ∀ t, HasDerivAt θ ((x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2)) t := by
  have ccx : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have ccy : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  set N : ℝ → ℝ := fun t => x t ^ 2 + y t ^ 2 with hN
  have hNpos : ∀ t, 0 < N t := fun t => lt_of_le_of_ne (by positivity) (h0 t).symm
  set g : ℝ → ℝ := fun t => (x t * y' t - y t * x' t) / N t with hg
  have cg : Continuous g := Continuous.div (by fun_prop) (by fun_prop) h0
  obtain ⟨θ₀, hc0, hs0⟩ : ∃ θ₀, x 0 = √(N 0) * cos θ₀ ∧ y 0 = √(N 0) * sin θ₀ := by
    refine ⟨Complex.arg ⟨x 0, y 0⟩, ?_, ?_⟩
    · have := Complex.norm_mul_cos_arg ⟨x 0, y 0⟩
      rw [Complex.norm_eq_sqrt_sq_add_sq] at this
      exact this.symm
    · have := Complex.norm_mul_sin_arg ⟨x 0, y 0⟩
      rw [Complex.norm_eq_sqrt_sq_add_sq] at this
      exact this.symm
  set θ : ℝ → ℝ := fun t => θ₀ + ∫ s in (0 : ℝ)..t, g s with hθ
  have dθ : ∀ t, HasDerivAt θ (g t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt).const_add θ₀
  have dN : ∀ t, HasDerivAt N (2 * (x t * x' t + y t * y' t)) t := fun t => by
    refine (((hx t).pow 2).add ((hy t).pow 2)).congr_deriv ?_
    simp; ring
  have dr : ∀ t, HasDerivAt (fun t => √(N t)) ((x t * x' t + y t * y' t) / √(N t)) t := fun t => by
    refine ((dN t).sqrt (hNpos t).ne').congr_deriv ?_
    field_simp
  have hsq : ∀ t, √(N t) ^ 2 = N t := fun t => Real.sq_sqrt (hNpos t).le
  have hsp : ∀ t, 0 < √(N t) := fun t => Real.sqrt_pos.2 (hNpos t)
  -- the two rotated coordinates are constant
  set u : ℝ → ℝ := fun t => (x t * cos (θ t) + y t * sin (θ t)) / √(N t) with hu
  set v : ℝ → ℝ := fun t => (y t * cos (θ t) - x t * sin (θ t)) / √(N t) with hv
  have dc : ∀ t, HasDerivAt (fun t => cos (θ t)) (-sin (θ t) * g t) t := fun t => (dθ t).cos
  have ds : ∀ t, HasDerivAt (fun t => sin (θ t)) (cos (θ t) * g t) t := fun t => (dθ t).sin
  have du : ∀ t, HasDerivAt u 0 t := by
    intro t
    refine ((((hx t).mul (dc t)).add ((hy t).mul (ds t))).div (dr t) (hsp t).ne').congr_deriv ?_
    have a1 := hsq t
    have a2 := (hsp t).ne'
    have a3 := (hNpos t).ne'
    simp only [hg, Pi.mul_apply, Pi.add_apply]
    field_simp
    rw [a1]
    simp only [hN]
    ring
  have dv : ∀ t, HasDerivAt v 0 t := by
    intro t
    refine ((((hy t).mul (dc t)).sub ((hx t).mul (ds t))).div (dr t) (hsp t).ne').congr_deriv ?_
    have a1 := hsq t
    have a2 := (hsp t).ne'
    have a3 := (hNpos t).ne'
    simp only [hg, Pi.mul_apply, Pi.sub_apply]
    field_simp
    rw [a1]
    simp only [hN]
    ring
  have hθ0 : θ 0 = θ₀ := by simp [hθ]
  have cu : ∀ t, u t = 1 := fun t => by
    rw [is_const_of_deriv_eq_zero (fun t => (du t).differentiableAt) (fun t => (du t).deriv) t 0]
    simp only [hu, hθ0]
    rw [div_eq_one_iff_eq (hsp 0).ne', hc0, hs0]
    linear_combination √(N 0) * sin_sq_add_cos_sq θ₀
  have cv : ∀ t, v t = 0 := fun t => by
    rw [is_const_of_deriv_eq_zero (fun t => (dv t).differentiableAt) (fun t => (dv t).deriv) t 0]
    simp only [hv, hθ0]
    rw [div_eq_zero_iff]; left
    rw [hc0, hs0]; ring
  refine ⟨fun t => √(N t), θ, hsp, fun t => ?_, fun t => ?_, dθ⟩
  · have h1 := (div_eq_iff (hsp t).ne').1 (cu t)
    have h2 := (div_eq_iff (hsp t).ne').1 (cv t)
    linear_combination cos (θ t) * h1 - sin (θ t) * h2 - x t * sin_sq_add_cos_sq (θ t)
  · have h1 := (div_eq_iff (hsp t).ne').1 (cu t)
    have h2 := (div_eq_iff (hsp t).ne').1 (cv t)
    linear_combination sin (θ t) * h1 + cos (θ t) * h2 - y t * sin_sq_add_cos_sq (θ t)

/-- **Isolation.** The periodic orbit of a hyperbolic closed solution is a limit cycle. -/
theorem AngCycle.isLimitCycle (h : k.AngCycle M) : IsLimitCycle k.field (range (pt M)) := by
  refine ⟨h.isPeriodicOrbit, ?_⟩
  obtain ⟨E, c, hc, hE, pE, dE⟩ := h.exists_weight
  obtain ⟨ε, hε, tube⟩ := h.exists_eps (abs_pos.2 hc)
  have pM2 : ∀ θ (n : ℤ), M (θ + n * (2 * π)) = M θ := fun θ n => by
    have := h.per.zsmul (2 * n) θ
    rw [← this]; congr 1; push_cast [zsmul_eq_mul]; ring
  have pE2 : ∀ θ (n : ℤ), E (θ + n * (2 * π)) = E θ := fun θ n => by
    have := pE.zsmul (2 * n) θ
    rw [← this]; congr 1; push_cast [zsmul_eq_mul]; ring
  -- the open neighbourhood
  set W : Set ℂ := {w | |exp (-2 * w.re) - M w.im| < ε} with hW
  have oW : IsOpen W := by
    have := h.continuous
    exact isOpen_lt (by fun_prop) continuous_const
  set j : ℝ × ℝ → ℂ := fun p => p.1 + p.2 * Complex.I with hj
  have cj : Continuous j := by fun_prop
  refine ⟨j ⁻¹' (Complex.exp '' W), (Complex.isOpenMap_exp W oW).preimage cj, ?_, ?_⟩
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨hw, hw2⟩ := h.sqrt_facts θ
    refine ⟨((-log (√(M θ)) : ℝ) : ℂ) + (θ : ℂ) * Complex.I, ?_, ?_⟩
    · simp only [hW, mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      have : exp (-2 * -log (√(M θ))) = M θ := by
        rw [show -2 * -log (√(M θ)) = log (√(M θ)) + log (√(M θ)) by ring, exp_add,
          exp_log hw, ← sq, hw2]
      rw [this]; simpa using hε
    · rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, exp_neg, exp_log hw]
      simp only [hj, pt]
      push_cast
      field_simp
  · rintro O' ⟨γ, T, hT, hsol, hper, _, rfl⟩ hsub
    have hx : ∀ t, HasDerivAt (fun t => (γ t).1) (k.field (γ t)).1 t := fun t => (hsol t).fst
    have hy : ∀ t, HasDerivAt (fun t => (γ t).2) (k.field (γ t)).2 t := fun t => (hsol t).snd
    have cγ : Continuous γ := continuous_iff_continuousAt.2 fun t => (hsol t).continuousAt
    have nz : ∀ t, (γ t).1 ^ 2 + (γ t).2 ^ 2 ≠ 0 := by
      intro t h0
      obtain ⟨w, _, hw⟩ := hsub ⟨t, rfl⟩
      have e1 : (γ t).1 = 0 := by nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]
      have e2 : (γ t).2 = 0 := by nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]
      simp only [hj, e1, e2] at hw
      exact Complex.exp_ne_zero w (by simp at hw)
    obtain ⟨r, θ, hr, ex, ey, dθ⟩ := exists_polar_lift hx hy
      (by unfold field family; fun_prop) (by unfold field family; fun_prop) nz
    -- polar form determines `r`, and `θ` modulo `2π`
    have uniq : ∀ (r₁ r₂ a b : ℝ), 0 < r₁ → 0 < r₂ → r₁ * cos a = r₂ * cos b →
        r₁ * sin a = r₂ * sin b → r₁ = r₂ ∧ ∃ n : ℤ, a = b + n * (2 * π) := by
      intro r₁ r₂ a b h1 h2 hc hs
      have : Complex.exp ((log r₁ : ℝ) + a * Complex.I) =
          Complex.exp ((log r₂ : ℝ) + b * Complex.I) := by
        rw [Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_exp, ← Complex.ofReal_exp, exp_log h1, exp_log h2]
        have hc' : (r₁ : ℂ) * Complex.cos a = r₂ * Complex.cos b := by exact_mod_cast hc
        have hs' : (r₁ : ℂ) * Complex.sin a = r₂ * Complex.sin b := by exact_mod_cast hs
        linear_combination hc' + Complex.I * hs'
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
      have re := congrArg Complex.re hn
      have im := congrArg Complex.im hn
      simp at re im
      refine ⟨log_injOn_pos h1 h2 re, n, im⟩
    set m : ℝ → ℝ := fun t => 1 / r t ^ 2 with hm
    have near : ∀ t, |m t - M (θ t)| < ε := by
      intro t
      obtain ⟨w, hwW, hw⟩ := hsub ⟨t, rfl⟩
      have e := congrArg Complex.re hw
      have e' := congrArg Complex.im hw
      simp only [hj, Complex.exp_re, Complex.exp_im, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add, ex t, ey t] at e e'
      obtain ⟨h1, n, h2⟩ := uniq _ _ _ _ (exp_pos _) (hr t) e e'
      have h3 : m t = exp (-2 * w.re) := by
        simp only [hm]
        rw [← h1, one_div, ← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
      have h4 : M (θ t) = M w.im := by rw [h2, pM2]
      rw [h3, h4]; exact hwW
    have hmpos : ∀ t, 0 < m t := fun t => by have := hr t; simp only [hm]; positivity
    have good := fun t => tube (θ t) (m t) (near t)
    have hcs := fun t => sin_sq_add_cos_sq (θ t)
    have hN : ∀ t, (γ t).1 ^ 2 + (γ t).2 ^ 2 = r t ^ 2 := fun t => by
      rw [ex, ey]; linear_combination r t ^ 2 * hcs t
    have dθ' : ∀ t, HasDerivAt θ (k.aD (θ t) (m t) / m t) t := by
      intro t
      refine (dθ t).congr_deriv ?_
      rw [hN]
      have := (hr t).ne'
      simp only [field, family, ex t, ey t, hm, aD, al, be, L, Q]
      field_simp
      ring
    have dm : ∀ t, HasDerivAt m (k.F (θ t) (m t) * (k.aD (θ t) (m t) / m t)) t := by
      intro t
      have hrt := (hr t).ne'
      have hm' : m = fun t => 1 / ((γ t).1 ^ 2 + (γ t).2 ^ 2) := by
        funext s; rw [hN]
      have hD := (good t).2.1.ne
      have := (((hx t).pow 2).add ((hy t).pow 2)).inv (nz t)
      have e1 : k.F (θ t) (m t) * (k.aD (θ t) (m t) / m t) =
          -2 * (k.pA (cos (θ t)) (sin (θ t)) * m t + k.pB (cos (θ t)) (sin (θ t))) := by
        have := (hmpos t).ne'
        unfold F; field_simp
      rw [e1, hm']
      simp only [one_div]
      refine this.congr_deriv ?_
      simp only [Pi.add_apply, Pi.pow_apply]
      rw [hN]
      simp only [field, family, ex t, ey t, pA, pB, L, Q]
      field_simp
      push_cast
      ring
    -- Lyapunov quantity
    set w : ℝ → ℝ := fun t => (m t - M (θ t)) * E (θ t) with hw
    have dw : ∀ t, HasDerivAt w (w t * (k.aD (θ t) (m t) / m t *
        (k.FK (θ t) (m t) (M (θ t)) - k.FM (θ t) (M (θ t)) + c))) t := by
      intro t
      have d1 := (h.sol (θ t)).comp t (dθ' t)
      have d2 := (dE (θ t)).comp t (dθ' t)
      refine (((dm t).sub d1).mul d2).congr_deriv ?_
      have := F_sub (θ t) (m t) (M (θ t)) (good t).2.1.ne (h.neg (θ t)).ne
      simp only [hw, comp_apply, Pi.sub_apply]
      linear_combination (k.aD (θ t) (m t) / m t * E (θ t)) * this
    set lam : ℝ → ℝ := fun t => c * (k.aD (θ t) (m t) / m t *
        (k.FK (θ t) (m t) (M (θ t)) - k.FM (θ t) (M (θ t)) + c)) with hlam
    have hlamneg : ∀ t, lam t < 0 := by
      intro t
      obtain ⟨_, g2, g3⟩ := good t
      have q : k.aD (θ t) (m t) / m t < 0 := div_neg_of_neg_of_pos g2 (hmpos t)
      have s : 0 < c * (k.FK (θ t) (m t) (M (θ t)) - k.FM (θ t) (M (θ t)) + c) := by
        obtain ⟨a1, a2⟩ := abs_lt.1 g3
        rcases lt_or_gt_of_ne hc with hc | hc
        · rw [abs_of_neg hc] at a1 a2
          exact mul_pos_of_neg_of_neg hc (by linarith)
        · rw [abs_of_pos hc] at a1 a2
          exact mul_pos hc (by linarith)
      have := mul_neg_of_neg_of_pos q s
      simp only [hlam]; linarith
    have dv : ∀ t, HasDerivAt (fun t => c * w t ^ 2) (2 * lam t * w t ^ 2) t := by
      intro t
      refine (((dw t).pow 2).const_mul c).congr_deriv ?_
      simp only [hlam]; push_cast; ring
    have anti : Antitone (fun t => c * w t ^ 2) :=
      antitone_of_hasDerivAt_nonpos dv fun t => by
        have h1 : 2 * lam t * w t ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hlamneg t]) (sq_nonneg _)
        simpa using h1
    have wper : Periodic w T := by
      intro t
      have e1 : r (t + T) * cos (θ (t + T)) = r t * cos (θ t) := by rw [← ex, ← ex, hper t]
      have e2 : r (t + T) * sin (θ (t + T)) = r t * sin (θ t) := by rw [← ey, ← ey, hper t]
      obtain ⟨h1, n, h2⟩ := uniq _ _ _ _ (hr _) (hr _) e1 e2
      simp only [hw, hm, h1, h2, pM2, pE2]
    have wz : ∀ t, w t = 0 := by
      intro t
      have const : ∀ s ∈ Icc t (t + T), c * w s ^ 2 = c * w t ^ 2 := fun s hs =>
        le_antisymm (anti hs.1) (by have := anti hs.2; simpa only [wper t] using this)
      have d1 : HasDerivWithinAt (fun t => c * w t ^ 2) 0 (Icc t (t + T)) t :=
        (hasDerivWithinAt_const t _ (c * w t ^ 2)).congr const rfl
      have ud : UniqueDiffWithinAt ℝ (Icc t (t + T)) t :=
        uniqueDiffOn_Icc (by linarith) t ⟨le_rfl, by linarith⟩
      have := ud.eq_deriv _ (dv t).hasDerivWithinAt d1
      rcases mul_eq_zero.1 this with h1 | h1
      · have := hlamneg t; linarith
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
    have mM : ∀ t, m t = M (θ t) := fun t => by
      have := wz t
      simp only [hw] at this
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact absurd h1 (hE _).ne'
    have onO : ∀ t, γ t = pt M (θ t) := by
      intro t
      have : √(M (θ t)) = 1 / r t := by
        rw [← mM t]; simp only [hm]
        rw [show 1 / r t ^ 2 = (1 / r t) ^ 2 by ring, Real.sqrt_sq (by have := hr t; positivity)]
      have hrt := (hr t).ne'
      ext
      · simp only [pt, this, ex t]; field_simp
      · simp only [pt, this, ey t]; field_simp
    -- the angle takes every value
    obtain ⟨H, mono, surj, _, dH, _, _⟩ := h.exists_clock
    have clock : ∀ t, H (θ t) + t = H (θ 0) := by
      have d : ∀ t, HasDerivAt (fun t => H (θ t) + t) 0 t := by
        intro t
        refine (((dH (θ t)).comp t (dθ' t)).add (hasDerivAt_id t)).congr_deriv ?_
        have h1 := (h.neg (θ t)).ne
        have h2 := (h.pos (θ t)).ne'
        rw [mM t]; field_simp; ring
      intro t
      have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
        (fun t => (d t).deriv) t 0
      simpa using this
    ext p
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨θ t, (onO t).symm⟩
    · rintro ⟨φ, rfl⟩
      refine ⟨H (θ 0) - H φ, ?_⟩
      have : θ (H (θ 0) - H φ) = φ := mono.injective (by linarith [clock (H (θ 0) - H φ)])
      rw [onO, this]

end Coef
end Gasull3
