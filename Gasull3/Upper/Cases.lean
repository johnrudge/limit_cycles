module

public import Gasull3.Upper.Dulac
public import Gasull3.Upper.Reduce

/-!
# The case `f = 0`, and the test function `Ψ`

Test functions for `Dulac.lean`. With `μ = e^{Bx²}`, `Φ' = 2x³μ`, `Φ(0) = 0`:
* `y²μ + Φ`, whose derivative is `2y²μ(a - Dx² + fy²)`;
* `μ⁻²(y²μ + Φ - c)` for `f = 0`;
* `κ(-Bx²)(x⁴ - xy(a - Dx²) - fxy³) + y²`, `κ(z) = (e^z - 1 - z)/z²`, for `f > 0`, `a < 0`.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-! ### The function `Φ` -/

noncomputable def Ph (B x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, 2 * s ^ 3 * Real.exp (B * s ^ 2)

lemma Ph_der (B x : ℝ) : HasDerivAt (Ph B) (2 * x ^ 3 * Real.exp (B * x ^ 2)) x := by
  have hc : Continuous fun s : ℝ => 2 * s ^ 3 * Real.exp (B * s ^ 2) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma Ph_zero (B : ℝ) : Ph B 0 = 0 := by simp [Ph]

lemma Ph_cont (B : ℝ) : Continuous (Ph B) :=
  continuous_iff_continuousAt.2 fun x => (Ph_der B x).continuousAt

lemma Ph_mono (B : ℝ) : StrictMonoOn (Ph B) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (Ph_cont B).continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  have hx : 0 < x := hx
  rw [(Ph_der B x).deriv]; positivity

/-- `μⁿ`-weighted energy. -/
noncomputable def Eg (B c m : ℝ) (x y : ℝ) : ℝ :=
  Real.exp (m * B * x ^ 2) * (y ^ 2 * Real.exp (B * x ^ 2) + Ph B x - c)
noncomputable def Egx (B c m : ℝ) (x y : ℝ) : ℝ :=
  2 * m * B * x * Eg B c m x y +
    Real.exp (m * B * x ^ 2) * (2 * B * x * y ^ 2 * Real.exp (B * x ^ 2) + 2 * x ^ 3 * Real.exp (B * x ^ 2))
noncomputable def Egy (B _c m : ℝ) (x y : ℝ) : ℝ :=
  Real.exp (m * B * x ^ 2) * (2 * y * Real.exp (B * x ^ 2))

lemma Eg_test (B c m : ℝ) : Test (Eg B c m) (Egx B c m) (Egy B c m) (fun y => y ^ 2 - c) := by
  have hc : Continuous fun p : ℝ × ℝ => Eg B c m p.1 p.2 := by
    have := Ph_cont B
    unfold Eg; fun_prop
  refine ⟨fun {ξ η t ξ' η'} h1 h2 _ => ?_, fun X _ => hc.continuousAt, fun y => ?_, fun y => by ring⟩
  · have e1 : HasDerivAt (fun s => Real.exp (m * B * ξ s ^ 2))
        (Real.exp (m * B * ξ t ^ 2) * (m * B * (2 * ξ t * ξ'))) t := by
      refine (((h1.pow 2).const_mul (m * B)).exp).congr_deriv ?_
      simp only [Pi.pow_apply]; push_cast; ring
    have e2 : HasDerivAt (fun s => Real.exp (B * ξ s ^ 2))
        (Real.exp (B * ξ t ^ 2) * (B * (2 * ξ t * ξ'))) t := by
      refine (((h1.pow 2).const_mul B).exp).congr_deriv ?_
      simp only [Pi.pow_apply]; push_cast; ring
    have e3 : HasDerivAt (fun s => Ph B (ξ s)) (2 * ξ t ^ 3 * Real.exp (B * ξ t ^ 2) * ξ') t :=
      HasDerivAt.comp t (h₂ := Ph B) (Ph_der B (ξ t)) h1
    refine (e1.mul ((((h2.pow 2).mul e2).add e3).sub_const c)).congr_deriv ?_
    simp only [Egx, Egy, Eg, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; push_cast; ring
  · have := (hc.tendsto (0, y)).mono_left (nhdsWithin_le_nhds (s := {p : ℝ × ℝ | 0 < p.1}))
    refine this.trans (le_of_eq ?_)
    congr 1; simp [Eg, Ph_zero]

lemma Eg_dot (D B f A x y : ℝ) : y * Egx B 0 0 x y + gg D B f A x y * Egy B 0 0 x y =
    2 * y ^ 2 * Real.exp (B * x ^ 2) * (2 * A - D * x ^ 2 + f * y ^ 2) := by
  simp only [Egx, Egy, gg, zero_mul, Real.exp_zero]; ring

/-- No zero of `Δ` when `a - Dx² + fy²` has a sign. -/
theorem no_zero_sign {D B f A T ε : ℝ} (hT : T ∈ dom D B f A)
    (h : ∀ x ∈ Ioo 0 √(2 * T), ∀ y ≠ 0, 0 < ε * (2 * A - D * x ^ 2 + f * y ^ 2)) :
    Del D B f A T ≠ 0 := by
  refine no_zero (ε := ε) hT (Eg_test B 0 0) fun x hx y hy => ?_
  rw [Eg_dot]
  have := h x hx y hy
  have h2 : 0 < 2 * y ^ 2 * Real.exp (B * x ^ 2) := by positivity
  have := mul_pos h2 this
  linarith

/-! ### `f = 0` -/

lemma Nn_f0 (D B A c x y : ℝ) : Nn D B 0 A 2 (Eg B c (-2)) (Egx B c (-2)) (Egy B c (-2)) x y =
    2 * Real.exp (-2 * B * x ^ 2) * (2 * A - D * x ^ 2) * (Ph B x - c) := by
  simp only [Nn, Sd, Egx, Egy, Eg, gg]; push_cast; ring

theorem f_zero_H {D A : ℝ} (B : ℝ) (h : 0 < A / D) :
    (∀ T ∈ dom D B 0 A, Del D B 0 A T = 0 → HHH D B 0 A T < 0) ∨
      ∀ T ∈ dom D B 0 A, Del D B 0 A T = 0 → 0 < HHH D B 0 A T := by
  have hD : D ≠ 0 := fun h0 => by simp [h0] at h
  set x₀ := √(2 * (A / D)) with hx0
  have p0 : 0 < x₀ := Real.sqrt_pos.2 (by linarith)
  have e0 : 2 * A = D * x₀ ^ 2 := by rw [hx0, Real.sq_sqrt (by linarith)]; field_simp
  have fac : ∀ x, 2 * A - D * x ^ 2 = D * (x₀ ^ 2 - x ^ 2) := fun x => by rw [e0]; ring
  have sq1 : ∀ {x}, 0 < x → x < x₀ → 0 < x₀ ^ 2 - x ^ 2 := fun h1 h2 => by nlinarith
  -- amplitudes up to `x₀`
  have small : ∀ T ∈ dom D B 0 A, √(2 * T) ≤ x₀ → Del D B 0 A T ≠ 0 := fun T hT hle => by
    refine no_zero_sign (ε := D) hT fun x hx y _ => ?_
    rw [fac, zero_mul, add_zero, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 hD) (sq1 hx.1 (hx.2.trans_le hle))
  have G0 : ∀ T, x₀ < √(2 * T) → 0 < Eg B (Ph B x₀) (-2) √(2 * T) 0 := fun T h1 => by
    have := Ph_mono B (mem_Ici.2 p0.le) (mem_Ici.2 (p0.le.trans h1.le)) h1
    simp only [Eg]
    refine mul_pos (Real.exp_pos _) ?_
    rw [zero_pow two_ne_zero, zero_mul]; linarith
  have le : ∀ x, 0 < x → (x₀ ^ 2 - x ^ 2) * (Ph B x - Ph B x₀) ≤ 0 := fun x hx => by
    rcases le_total x x₀ with k | k
    · have h1 := (Ph_mono B).monotoneOn (mem_Ici.2 hx.le) (mem_Ici.2 p0.le) k
      have h2 : x ^ 2 ≤ x₀ ^ 2 := pow_le_pow_left₀ hx.le k 2
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · have h1 := (Ph_mono B).monotoneOn (mem_Ici.2 p0.le) (mem_Ici.2 hx.le) k
      have h2 : x₀ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ p0.le k 2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have lt : ∀ x, 0 < x → x < x₀ → (x₀ ^ 2 - x ^ 2) * (Ph B x - Ph B x₀) < 0 := fun x hx k =>
    mul_neg_of_pos_of_neg (sq1 hx k)
      (by linarith [Ph_mono B (mem_Ici.2 hx.le) (mem_Ici.2 p0.le) k])
  have eq : ∀ x y, Nn D B 0 A 2 (Eg B (Ph B x₀) (-2)) (Egx B (Ph B x₀) (-2)) (Egy B (Ph B x₀) (-2)) x y =
      2 * Real.exp (-2 * B * x ^ 2) * (D * ((x₀ ^ 2 - x ^ 2) * (Ph B x - Ph B x₀))) := fun x y => by
    rw [Nn_f0, fac]; ring
  have pe : ∀ x, 0 < 2 * Real.exp (-2 * B * x ^ 2) := fun x => by positivity
  rcases lt_or_gt_of_ne hD with n | n
  · refine Or.inl fun T hT hz => ?_
    have hX : x₀ < √(2 * T) := not_le.1 fun k => small T hT k hz
    refine H_neg hT hz two_ne_zero (Eg_test B _ _) (G0 T hX) (fun x hx y _ => ?_) p0 fun x hx k y _ => ?_
    · rw [eq]; exact mul_nonneg (pe x).le (mul_nonneg_of_nonpos_of_nonpos n.le (le x hx.1))
    · rw [eq]; exact mul_pos (pe x) (mul_pos_of_neg_of_neg n (lt x hx.1 k))
  · refine Or.inr fun T hT hz => ?_
    have hX : x₀ < √(2 * T) := not_le.1 fun k => small T hT k hz
    refine H_pos hT hz two_ne_zero (Eg_test B _ _) (G0 T hX) (fun x hx y _ => ?_) p0 fun x hx k y _ => ?_
    · rw [eq]; exact mul_nonpos_of_nonneg_of_nonpos (pe x).le (mul_nonpos_of_nonneg_of_nonpos n.le (le x hx.1))
    · rw [eq]; exact mul_neg_of_pos_of_neg (pe x) (mul_neg_of_pos_of_neg n (lt x hx.1 k))

theorem f_zero_AD {D A : ℝ} (B : ℝ) (h : 0 < A / D) :
    {O | IsLimitCycle (fld D B 0 A) O}.encard ≤ 1 := le_one_of_sign (f_zero_H B h)

/-- For `a = D = f = 0` the origin is a centre, and there is no limit cycle. -/
theorem f_zero_no_cycle (B : ℝ) (O : Set (ℝ × ℝ)) : ¬ IsLimitCycle (fld 0 B 0 0) O := by
  intro hO
  have F := family_dom (D := 0) (B := B) (f := 0) (A := 0)
  have z : ∀ T ∈ dom 0 B 0 0, Del 0 B 0 0 T = 0 := fun T hT => by
    obtain ⟨u, hu⟩ := hT.1.2
    have hm : Sol (-1) 0 B 0 0 T u := by
      refine ⟨fun x hx => (hu.ode x hx).congr_deriv ?_, hu.pos, hu.tip⟩
      simp only [Prhs]; ring
    rw [Del_eq hT hu hm, sub_self, mul_zero]
  obtain ⟨T, hR⟩ := exists_rel hO.1
  obtain ⟨hT, _, ε, hε, iso⟩ := isolated_of_rel hO hR
  have h1 : ∀ᶠ t in 𝓝[≠] T, t ∈ dom 0 B 0 0 :=
    nhdsWithin_le_nhds (F.bp.I_open.mem_nhds hT)
  have h4 : ∀ᶠ t in 𝓝[≠] T, t ∈ Metric.ball T ε := nhdsWithin_le_nhds (Metric.ball_mem_nhds T hε)
  have h5 : ∀ᶠ t in 𝓝[≠] T, t ≠ T := self_mem_nhdsWithin
  obtain ⟨t, h2, h3⟩ := (h1.and (h4.and h5)).exists
  exact h3.2 (iso t h2 (by simpa [Real.dist_eq] using h3.1) (z t h2))

theorem f_zero_centre (B : ℝ) : {O | IsLimitCycle (fld 0 B 0 0) O}.encard ≤ 1 := by
  rw [eq_empty_of_forall_notMem (s := {O | IsLimitCycle _ O}) fun O hO => f_zero_no_cycle B O hO]; simp

/-- **`f = 0`: at most one limit cycle.** -/
theorem f_zero_le (D B A : ℝ) : {O | IsLimitCycle (fld D B 0 A) O}.encard ≤ 1 := by
  have sgn : ∀ ε : ℝ, (∀ x > 0, 0 < ε * (2 * A - D * x ^ 2)) →
      {O | IsLimitCycle (fld D B 0 A) O}.encard ≤ 1 := fun ε h =>
    no_cycle_of fun T hT => no_zero_sign (ε := ε) hT fun x hx y _ => by
      rw [zero_mul, add_zero]; exact h x hx.1
  rcases lt_trichotomy A 0 with a | rfl | a <;> rcases lt_trichotomy D 0 with d | rfl | d
  · exact f_zero_AD B (div_pos_of_neg_of_neg a d)
  · exact sgn (-1) fun x _ => by linarith
  · exact sgn (-1) fun x hx => by have := mul_pos d (pow_pos hx 2); linarith
  · exact sgn 1 fun x hx => by have := mul_neg_of_neg_of_pos d (pow_pos hx 2); linarith
  · exact f_zero_centre B
  · exact sgn (-1) fun x hx => by have := mul_pos d (pow_pos hx 2); linarith
  · exact sgn 1 fun x hx => by have := mul_neg_of_neg_of_pos d (pow_pos hx 2); linarith
  · exact sgn 1 fun x _ => by linarith
  · exact f_zero_AD B (div_pos a d)

/-! ### The test function `Ψ` of Proposition 3.1 -/

lemma Pd_pos {z : ℝ} (hz : z ≠ 0) : 0 < (z - 1) * Real.exp z + 1 := by
  have h1 := Real.add_one_lt_exp (neg_ne_zero.2 hz)
  have h2 : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_lt_mul_of_pos_left h1 (Real.exp_pos z)]

/-- `κ(-Bx²)`. -/
noncomputable def ka (B x : ℝ) : ℝ := (Real.exp (-B * x ^ 2) - 1 + B * x ^ 2) / (B ^ 2 * x ^ 4)
noncomputable def ka' (B x : ℝ) : ℝ :=
  2 * B * x * (1 - Real.exp (-B * x ^ 2)) / (B ^ 2 * x ^ 4) - 4 * ka B x / x

lemma ka_der {B x : ℝ} (hB : B ≠ 0) (hx : 0 < x) : HasDerivAt (ka B) (ka' B x) x := by
  have e2 : HasDerivAt (fun s => Real.exp (-B * s ^ 2)) (Real.exp (-B * x ^ 2) * (-B * (2 * x))) x := by
    refine (((hasDerivAt_pow 2 x).const_mul (-B)).exp).congr_deriv ?_
    push_cast; ring
  refine (((e2.sub_const 1).add ((hasDerivAt_pow 2 x).const_mul B)).div
    ((hasDerivAt_pow 4 x).const_mul (B ^ 2)) (by positivity)).congr_deriv ?_
  simp only [ka', ka, Pi.add_apply]
  push_cast; field_simp; ring

noncomputable def Ps (D B f A x y : ℝ) : ℝ :=
  ka B x * (x ^ 4 - x * y * (2 * A - D * x ^ 2) - f * x * y ^ 3) + y ^ 2
noncomputable def Psx (D B f A x y : ℝ) : ℝ :=
  ka' B x * (x ^ 4 - x * y * (2 * A - D * x ^ 2) - f * x * y ^ 3) +
    ka B x * (4 * x ^ 3 - y * (2 * A - 3 * D * x ^ 2) - f * y ^ 3)
noncomputable def Psy (D B f A x y : ℝ) : ℝ :=
  ka B x * (-(x * (2 * A - D * x ^ 2)) - 3 * f * x * y ^ 2) + 2 * y

lemma Ps_test {B : ℝ} (hB : B ≠ 0) (D f A : ℝ) :
    Test (Ps D B f A) (Psx D B f A) (Psy D B f A) (fun y => y ^ 2) := by
  refine ⟨fun {ξ η t ξ' η'} h1 h2 h0 => ?_, fun X hX => ?_, fun y => ?_, fun y => by ring⟩
  · have e1 : HasDerivAt (fun s => ka B (ξ s)) (ka' B (ξ t) * ξ') t :=
      HasDerivAt.comp t (h₂ := ka B) (ka_der hB h0) h1
    have e2 := (((h1.pow 4).sub ((h1.mul h2).mul (((h1.pow 2).const_mul D).const_sub (2 * A)))).sub
      ((h1.const_mul f).mul (h2.pow 3)))
    refine ((e1.mul e2).add (h2.pow 2)).congr_deriv ?_
    simp only [Psx, Psy, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]; push_cast; ring
  · have k : ContinuousAt (fun p : ℝ × ℝ => ka B p.1) (X, 0) :=
      ContinuousAt.comp (g := ka B) (f := Prod.fst) (x := ((X, 0) : ℝ × ℝ))
        (ka_der hB hX).continuousAt continuousAt_fst
    have q : ContinuousAt (fun p : ℝ × ℝ =>
        p.1 ^ 4 - p.1 * p.2 * (2 * A - D * p.1 ^ 2) - f * p.1 * p.2 ^ 3) (X, 0) := by fun_prop
    exact (k.mul q).add (continuousAt_snd.pow 2)
  · set l := 𝓝[{p : ℝ × ℝ | 0 < p.1}] ((0 : ℝ), y)
    have q : Tendsto (fun p : ℝ × ℝ =>
        p.1 ^ 4 - p.1 * p.2 * (2 * A - D * p.1 ^ 2) - f * p.1 * p.2 ^ 3) l (𝓝 0) := by
      have : Continuous fun p : ℝ × ℝ =>
        p.1 ^ 4 - p.1 * p.2 * (2 * A - D * p.1 ^ 2) - f * p.1 * p.2 ^ 3 := by fun_prop
      simpa using (this.tendsto (0, y)).mono_left nhdsWithin_le_nhds
    have b : ∀ᶠ p in l, ‖ka B p.1‖ ≤ 1 := by
      have s : ∀ᶠ p : ℝ × ℝ in l, |B| * p.1 ^ 2 < 1 := by
        have : Continuous fun p : ℝ × ℝ => |B| * p.1 ^ 2 := by fun_prop
        have := (this.tendsto (0, y)).mono_left (nhdsWithin_le_nhds (s := {p : ℝ × ℝ | 0 < p.1}))
        exact this.eventually (gt_mem_nhds (by simp))
      filter_upwards [s, self_mem_nhdsWithin] with p h1 h2
      have h2 : 0 < p.1 := h2
      have h4 := Real.abs_exp_sub_one_sub_id_le (x := -B * p.1 ^ 2)
        (by rw [abs_mul, abs_neg, abs_of_pos (pow_pos h2 2)]; exact h1.le)
      rw [ka, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < B ^ 2 * p.1 ^ 4),
        div_le_one (by positivity)]
      calc _ = |Real.exp (-B * p.1 ^ 2) - 1 - -B * p.1 ^ 2| := by congr 1; ring
        _ ≤ _ := h4
        _ = _ := by ring
    have z : Tendsto (fun p : ℝ × ℝ => ka B p.1 *
        (p.1 ^ 4 - p.1 * p.2 * (2 * A - D * p.1 ^ 2) - f * p.1 * p.2 ^ 3)) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using q.norm)
      filter_upwards [b] with p hp
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hp
    have w : Tendsto (fun p : ℝ × ℝ => p.2 ^ 2) l (𝓝 (y ^ 2)) :=
      ((continuous_snd.pow 2).tendsto (0, y)).mono_left nhdsWithin_le_nhds
    have k := z.add w
    rw [zero_add] at k
    exact k

lemma Nn_Ps {B x : ℝ} (hB : B ≠ 0) (hx : 0 < x) (D f A y : ℝ) :
    Nn D B f A 1 (Ps D B f A) (Psx D B f A) (Psy D B f A) x y = y ^ 2 / (B ^ 2 * x ^ 4) *
      (2 * A * ((-B * x ^ 2 - 3) * Real.exp (-B * x ^ 2) + 2 * (-B * x ^ 2) + 3) +
        (-D * x ^ 2 + 3 * f * y ^ 2) * ((-B * x ^ 2 - 1) * Real.exp (-B * x ^ 2) + 1)) := by
  simp only [Nn, Sd, Ps, Psx, Psy, ka', ka, gg]
  push_cast; field_simp; ring

end Gasull3.Upper
