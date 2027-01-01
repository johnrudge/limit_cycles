module

public import Gasull3.Upper.Ref

/-! # The reference arc as functions of `λ` -/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper.Ref

/-- What is used about the reference arc: `ρ = 1/h`, `q = c/h`, `Y`, `M` as functions of `λ`. -/
structure Data (ρ q Y M : ℝ → ℝ) : Prop where
  dρ : ∀ l, 0 < l → HasDerivAt ρ (ρ l * (1 + 3 * q l ^ 2 - 3 * ρ l ^ 2) / l) l
  dq : ∀ l, 0 < l → HasDerivAt q ((-2 * q l + 2 * q l ^ 3 + 2 * ρ l ^ 3) / l) l
  dY : ∀ l, 0 < l → HasDerivAt Y (6 * q l / l) l
  dM : ∀ l, 0 < l → HasDerivAt M (-6 * Real.sinh (2 * Y l) / l ^ 5) l
  pos : ∀ l, 0 < l → 0 < ρ l ∧ 0 < q l ∧ 0 < Y l ∧ 0 < M l
  ρ0 : Tendsto (fun l => ρ l / l) (𝓝[>] 0) (𝓝 1)
  q0 : Tendsto (fun l => q l / l ^ 3) (𝓝[>] 0) (𝓝 (2 / 5))
  Y0 : Tendsto Y (𝓝[>] 0) (𝓝 0)
  M0 : Tendsto (fun l => M l - 48 / 5 / l) (𝓝[>] 0) (𝓝 0)

/-- The two arcs in time `τ > 0` before the tip. -/
structure Arcs (u v : ℝ → ℝ) : Prop where
  u2 : ∀ τ, 0 < τ → 2 < u τ
  v1 : ∀ τ, 0 < τ → 1 < v τ
  du : ∀ τ, 0 < τ → HasDerivAt u (-Fp (u τ)) τ
  dv : ∀ τ, 0 < τ → HasDerivAt v (-Fm (v τ)) τ
  vu : ∀ τ, 0 < τ → v τ < u τ
  top : Tendsto u (𝓝[>] 0) atTop
  sub : Tendsto (fun τ => u τ - v τ) (𝓝[>] 0) (𝓝 0)

lemma F_lt (w : ℝ) : Fp w < Fm w := by unfold Fp Fm; nlinarith

theorem exists_arcs : ∃ u v, Arcs u v := by
  obtain ⟨u, hu, ut, -, -⟩ := inv_fun (G := Gp) (G' := fun u => (Fp u)⁻¹) (a := 2) (fun u h => Gp_der h)
    (fun u h => inv_pos.2 (Fp_pos h)) Gp_top Gp_bot
  obtain ⟨v, hv, -, -, -⟩ := inv_fun (G := Gm) (G' := fun u => (Fm u)⁻¹) (a := 1) (fun u h => Gm_der h)
    (fun u h => inv_pos.2 (Fm_pos h)) Gm_top Gm_bot
  have anti : StrictAntiOn Gm (Ioi 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
      (fun u hu => (Gm_der hu).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Ioi] at hu
    rw [(Gm_der hu).deriv]; exact neg_neg_of_pos (inv_pos.2 (Fm_pos hu))
  have vu : ∀ τ, 0 < τ → v τ < u τ := by
    intro τ hτ
    have key := pos_of_dec (f := fun w => Gp w - Gm w) (N := 2)
      (fun w hw => (Gp_der hw).sub (Gm_der (by linarith)))
      (fun w hw => by
        have := inv_strictAnti₀ (Fp_pos hw) (F_lt w)
        linarith) (by simpa using Gp_bot.sub Gm_bot) (u τ) (hu τ hτ).1
    by_contra hc
    have := anti.antitoneOn (show u τ ∈ Ioi 1 from lt_trans (by norm_num) (hu τ hτ).1)
      (hv τ hτ).1 (not_lt.1 hc)
    rw [(hv τ hτ).2.1] at this
    have e := (hu τ hτ).2.1
    simp only [e] at key
    linarith
  refine ⟨u, v, fun τ h => (hu τ h).1, fun τ h => (hv τ h).1,
    fun τ h => (hu τ h).2.2.congr_deriv (by simp), fun τ h => (hv τ h).2.2.congr_deriv (by simp), vu, ut, ?_⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun ε hε => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    linarith [vu τ hτ]
  · -- `Gm (w - ε) > Gp w` for large `w`
    set N := 3 + ε + (3 + 3 * ε ^ 2 + ε ^ 3) / ε with hN
    have hN1 : 3 + ε ≤ N := by have : 0 ≤ (3 + 3 * ε ^ 2 + ε ^ 3) / ε := by positivity
                               linarith
    have hN2 : 3 + 3 * ε ^ 2 + ε ^ 3 ≤ ε * N := by
      have : ε * N = ε * (3 + ε) + (3 + 3 * ε ^ 2 + ε ^ 3) := by rw [hN]; field_simp
      have : 0 < ε * (3 + ε) := by positivity
      linarith
    have lt : ∀ w, N < w → Fm (w - ε) < Fp w := by
      intro w hw
      have h1 : 3 + 3 * ε ^ 2 + ε ^ 3 < ε * w := hN2.trans_lt (mul_lt_mul_of_pos_left hw hε)
      have h2 : 3 < w := by linarith
      have h3 : 3 * (ε * w) < ε * w * w := by nlinarith [mul_pos hε (by linarith : 0 < w)]
      have e : Fp w - Fm (w - ε) = 3 * ε * w ^ 2 - 3 * ε ^ 2 * w + ε ^ 3 - 3 * ε - 4 := by
        unfold Fp Fm; ring
      have h4 : ε * (ε * w) < w * (ε * w) := by
        refine mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have h5 : 0 < ε ^ 3 := by positivity
      nlinarith
    have key := pos_of_dec (f := fun w => Gm (w - ε) - Gp w) (N := N)
      (fun w hw => ((Gm_der (by linarith : 1 < w - ε)).comp_sub_const w ε).sub (Gp_der (by linarith)))
      (fun w hw => by
        have := inv_strictAnti₀ (Fm_pos (by linarith : 1 < w - ε)) (lt w hw)
        linarith) (by
          have : Tendsto (fun w : ℝ => w - ε) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
          simpa using (Gm_bot.comp this).sub Gp_bot)
    filter_upwards [ut.eventually_gt_atTop N, self_mem_nhdsWithin] with τ h1 hτ
    have k := key _ h1
    by_contra hc
    have := anti.antitoneOn (hv τ hτ).1 (show u τ - ε ∈ Ioi 1 from (by linarith : 1 < u τ - ε))
      (by linarith [not_lt.1 hc] : v τ ≤ u τ - ε)
    rw [(hv τ hτ).2.1] at this
    have e := (hu τ hτ).2.1
    simp only [e] at k
    linarith

namespace Arcs
variable {u v : ℝ → ℝ}

noncomputable def h (u v : ℝ → ℝ) (t : ℝ) : ℝ := (u (-t) + v (-t)) / 2
noncomputable def c (u v : ℝ → ℝ) (t : ℝ) : ℝ := (u (-t) - v (-t)) / 2
noncomputable def P (u v : ℝ → ℝ) (t : ℝ) : ℝ := Fp (u (-t)) * Fm (v (-t))
noncomputable def l (u v : ℝ → ℝ) (t : ℝ) : ℝ := √√(h u v t ^ 2 / P u v t)
noncomputable def Y (u v : ℝ → ℝ) (t : ℝ) : ℝ := (Real.log (Fm (v (-t))) - Real.log (Fp (u (-t)))) / 2
noncomputable def M (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  -6 * h u v t * (c u v t * (h u v t ^ 2 + c u v t ^ 2 - 3) - 2)

lemma sqrt_der {X : ℝ → ℝ} {m t : ℝ} (hX : HasDerivAt X (m * X t) t) (h0 : 0 < X t) :
    HasDerivAt (fun t => √(X t)) (m / 2 * √(X t)) t := by
  refine (hX.sqrt h0.ne').congr_deriv ?_
  have := Real.sqrt_pos.2 h0
  have e := Real.sq_sqrt h0.le
  field_simp; rw [e]

variable (A : Arcs u v) {t : ℝ}
include A

lemma dU (ht : t < 0) : HasDerivAt (fun t => u (-t)) (Fp (u (-t))) t := by
  exact ((A.du (-t) (by linarith)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
lemma dV (ht : t < 0) : HasDerivAt (fun t => v (-t)) (Fm (v (-t))) t := by
  exact ((A.dv (-t) (by linarith)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)

lemma bounds (ht : t < 0) : 3 / 2 < h u v t ∧ 0 < c u v t ∧ 0 < Fp (u (-t)) ∧ 0 < Fm (v (-t)) := by
  have h1 := A.u2 (-t) (by linarith)
  have h2 := A.v1 (-t) (by linarith)
  have h3 := A.vu (-t) (by linarith)
  exact ⟨by unfold h; linarith, by unfold c; linarith, Fp_pos h1, Fm_pos h2⟩

lemma P_pos (ht : t < 0) : 0 < P u v t := mul_pos (A.bounds ht).2.2.1 (A.bounds ht).2.2.2

lemma dh (ht : t < 0) : HasDerivAt (h u v) (h u v t * (h u v t ^ 2 + 3 * c u v t ^ 2 + -3)) t :=
  (((A.dU ht).add (A.dV ht)).div_const 2).congr_deriv (by simp only [h, c, Fp, Fm]; ring)
lemma dc (ht : t < 0) : HasDerivAt (c u v) (c u v t * (3 * h u v t ^ 2 + c u v t ^ 2 + -3) + -2) t :=
  (((A.dU ht).sub (A.dV ht)).div_const 2).congr_deriv (by simp only [h, c, Fp, Fm]; ring)

lemma dFp (ht : t < 0) : HasDerivAt (fun t => Fp (u (-t))) (Fp (u (-t)) * (3 * u (-t) ^ 2 - 3)) t :=
  (((A.dU ht).sub_const 2).mul (((A.dU ht).add_const 1).pow 2)).congr_deriv (by simp [Fp]; ring)
lemma dFm (ht : t < 0) : HasDerivAt (fun t => Fm (v (-t))) (Fm (v (-t)) * (3 * v (-t) ^ 2 - 3)) t :=
  (((A.dV ht).add_const 2).mul (((A.dV ht).sub_const 1).pow 2)).congr_deriv (by simp [Fm]; ring)

lemma l_pos (ht : t < 0) : 0 < l u v t := by
  have := A.P_pos ht
  have := (A.bounds ht).1
  have : 0 < h u v t := by linarith
  unfold l; positivity

lemma l4 (ht : t < 0) : l u v t ^ 4 = h u v t ^ 2 / P u v t := by
  have := A.P_pos ht
  unfold l
  rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 by intro x; ring, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

lemma dl (ht : t < 0) : HasDerivAt (l u v) (-(h u v t ^ 2 * l u v t)) t := by
  have P0 := A.P_pos ht
  have h0 : 0 < h u v t := by linarith [(A.bounds ht).1]
  have d1 : HasDerivAt (fun t => h u v t ^ 2 / P u v t) (-4 * h u v t ^ 2 * (h u v t ^ 2 / P u v t)) t := by
    refine (((A.dh ht).pow 2).div ((A.dFp ht).mul (A.dFm ht)) P0.ne').congr_deriv ?_
    have a := (A.bounds ht).2.2.1.ne'
    have b := (A.bounds ht).2.2.2.ne'
    simp only [Pi.pow_apply, Pi.mul_apply, P]
    field_simp
    simp only [h, c]; push_cast; ring
  have d2 := sqrt_der (sqrt_der d1 (by positivity)) (by positivity)
  exact d2.congr_deriv (by unfold l; ring)

lemma dY (ht : t < 0) : HasDerivAt (Y u v) (-6 * (h u v t * c u v t)) t := by
  have a := (A.bounds ht).2.2.1.ne'
  have b := (A.bounds ht).2.2.2.ne'
  refine ((((A.dFm ht).log b).sub ((A.dFp ht).log a)).div_const 2).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ a, mul_div_cancel_left₀ _ b]
  simp only [h, c]; ring

lemma dM (ht : t < 0) : HasDerivAt (M u v) (3 * (Fm (v (-t)) ^ 2 - Fp (u (-t)) ^ 2)) t := by
  have d := ((A.dh ht).const_mul (-6)).mul
    (((A.dc ht).mul (((A.dh ht).pow 2).add ((A.dc ht).pow 2) |>.sub_const 3)).sub_const 2)
  refine d.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, h, c, Fp, Fm]
  push_cast; ring

lemma cc0 : Tendsto (c u v) (𝓝[<] 0) (𝓝 0) := by
  have n : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
  have := (A.sub.comp n).div_const 2
  rw [zero_div] at this
  exact this

lemma hh0 : Tendsto (h u v) (𝓝[<] 0) atTop := by
  have n : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
  refine tendsto_atTop_mono' _ ?_ ((A.top.comp n).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := A.v1 (-t) (by have : t < 0 := ht; linarith)
  simp only [Function.comp_apply, h]; linarith

lemma ratios : Tendsto (fun t => Fp (u (-t)) / h u v t ^ 3) (𝓝[<] 0) (𝓝 1) ∧
    Tendsto (fun t => Fm (v (-t)) / h u v t ^ 3) (𝓝[<] 0) (𝓝 1) := by
  have i : Tendsto (fun t => (h u v t)⁻¹) (𝓝[<] 0) (𝓝 0) := tendsto_inv_atTop_zero.comp A.hh0
  have k : ∀ a : ℝ, Tendsto (fun t => 1 + (c u v t + a) * (h u v t)⁻¹) (𝓝[<] 0) (𝓝 1) ∧
      Tendsto (fun t => 1 + (-c u v t + a) * (h u v t)⁻¹) (𝓝[<] 0) (𝓝 1) := fun a =>
    ⟨by simpa using ((A.cc0.add_const a).mul i).const_add 1,
      by simpa using ((A.cc0.neg.add_const a).mul i).const_add 1⟩
  constructor
  · have := (k (-2)).1.mul ((k 1).1.pow 2)
    simp only [one_pow, mul_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h0 : h u v t ≠ 0 := by linarith [(A.bounds ht).1]
    have e : u (-t) = h u v t + c u v t := by simp only [h, c]; ring
    rw [e]; unfold Fp; field_simp; ring
  · have := (k 2).2.mul ((k (-1)).2.pow 2)
    simp only [one_pow, mul_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h0 : h u v t ≠ 0 := by linarith [(A.bounds ht).1]
    have e : v (-t) = h u v t - c u v t := by simp only [h, c]; ring
    rw [e]; unfold Fm; field_simp; ring

lemma hl1 : Tendsto (fun t => h u v t * l u v t) (𝓝[<] 0) (𝓝 1) := by
  obtain ⟨r1, r2⟩ := A.ratios
  have := (((r1.mul r2).inv₀ (by norm_num)).sqrt).sqrt
  simp only [mul_one, inv_one, Real.sqrt_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h0 : 0 < h u v t := by linarith [(A.bounds ht).1]
  have P0 := A.P_pos ht
  have e : (Fp (u (-t)) / h u v t ^ 3 * (Fm (v (-t)) / h u v t ^ 3))⁻¹ =
      (h u v t ^ 2) ^ 2 * (h u v t ^ 2 / P u v t) := by
    have a := (A.bounds ht).2.2.1.ne'
    have b := (A.bounds ht).2.2.2.ne'
    unfold P; field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq h0.le]; rfl

lemma tipSys : TipSys 0 (h u v) (c u v) (l u v) (fun _ => -3) (fun _ => -2) (-3) (-2) where
  ev := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨by linarith [(A.bounds ht).1], A.l_pos ht, A.dh ht, A.dc ht, A.dl ht⟩
  c0 := A.cc0
  l0 := by
    have := A.hl1.mul (tendsto_inv_atTop_zero.comp A.hh0)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : h u v t ≠ 0 := by linarith [(A.bounds ht).1]
    simp only [Function.comp_apply]; field_simp
  hl := A.hl1
  E0 := tendsto_const_nhds
  g0 := tendsto_const_nhds

lemma Y00 : Tendsto (Y u v) (𝓝[<] 0) (𝓝 0) := by
  obtain ⟨r1, r2⟩ := A.ratios
  have := ((r2.log one_ne_zero).sub (r1.log one_ne_zero)).div_const 2
  simp only [Real.log_one, sub_zero, zero_div] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h0 : 0 < h u v t := by linarith [(A.bounds ht).1]
  have a := (A.bounds ht).2.2.1.ne'
  have b := (A.bounds ht).2.2.2.ne'
  rw [Real.log_div a (by positivity), Real.log_div b (by positivity)]
  simp only [Y]; ring

lemma Y_pos (ht : t < 0) : 0 < Y u v t := by
  have anti : StrictAntiOn (Y u v) (Iio 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Iio 0)
      (fun s hs => (A.dY hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Iio] at hs
    rw [(A.dY hs).deriv]
    have h0 : 0 < h u v s := by linarith [(A.bounds hs).1]
    have := mul_pos h0 (A.bounds hs).2.1
    linarith
  have h1 : Y u v (t / 2) < Y u v t := anti ht (show t / 2 < 0 by linarith) (by linarith)
  refine lt_of_le_of_lt (le_of_tendsto A.Y00 ?_) h1
  filter_upwards [Ioo_mem_nhdsLT (show t / 2 < 0 by linarith)] with s hs
  exact (anti (show t / 2 < 0 by linarith) hs.2 hs.1).le

lemma M_pos (ht : t < 0) : 0 < M u v t := by
  have hY := A.Y_pos ht
  have b := A.bounds ht
  have hF : Fp (u (-t)) < Fm (v (-t)) := (Real.log_lt_log_iff b.2.2.1 b.2.2.2).1 (by unfold Y at hY; linarith)
  have e : Fp (u (-t)) - Fm (v (-t)) = 2 * (c u v t * (3 * h u v t ^ 2 + c u v t ^ 2 - 3) - 2) := by
    simp only [h, c, Fp, Fm]; ring
  have h0 : 0 < h u v t := by linarith
  have h1 : 0 < h u v t ^ 2 * c u v t := mul_pos (pow_pos h0 2) b.2.1
  have h2 : c u v t * (h u v t ^ 2 + c u v t ^ 2 - 3) - 2 < 0 := by nlinarith
  have := mul_pos h0 (neg_pos.2 h2)
  unfold M; linarith

lemma M_tip : Tendsto (fun t => M u v t - 48 / 5 / l u v t) (𝓝[<] 0) (𝓝 0) := by
  have S := A.tipSys
  have e1 := S.c_lim2
  have e2 := S.hl_lim
  have X := S.hl
  have c0 := S.c0
  have cl : Tendsto (fun t => c u v t / l u v t) (𝓝[<] 0) (𝓝 0) := by
    have := S.c_lim.mul S.l0
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have := (A.l_pos ht).ne'
    field_simp
  have k := ((e2.mul (((X.pow 2).const_mul (-12 / 5)).add ((X.const_mul (-12 / 5)).add_const (48 / 5)))).sub
    (((X.pow 3).mul e1).const_mul 6)).sub (((X.mul cl).mul ((c0.pow 2).sub_const 3)).const_mul 6)
  simp only [zero_mul, mul_zero, sub_zero] at k
  refine k.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := (A.l_pos ht).ne'
  unfold M; field_simp; ring

lemma lam_top : Tendsto (fun τ => (l u v (-τ))⁻¹) atTop (𝓝 0) := by
  have d : ∀ τ, 0 < τ → HasDerivAt (fun τ => (l u v (-τ))⁻¹ * Real.exp τ)
      ((1 - h u v (-τ) ^ 2) * ((l u v (-τ))⁻¹ * Real.exp τ)) τ := by
    intro τ hτ
    have hl := A.l_pos (show -τ < 0 by linarith)
    have h1 := ((A.dl (show -τ < 0 by linarith)).scomp τ (hasDerivAt_neg τ)).inv hl.ne'
    refine (h1.mul (Real.hasDerivAt_exp τ)).congr_deriv ?_
    have := hl.ne'
    simp only [Function.comp_apply, Pi.inv_apply, smul_eq_mul]
    field_simp; ring
  have anti : AntitoneOn (fun τ => (l u v (-τ))⁻¹ * Real.exp τ) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs : 0 < s := interior_subset hs
    rw [(d s hs).deriv]
    have hl := A.l_pos (show -s < 0 by linarith)
    have := (A.bounds (show -s < 0 by linarith)).1
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  set C := (l u v (-1))⁻¹ * Real.exp 1
  have lim : Tendsto (fun τ => C * Real.exp (-τ)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [eventually_gt_atTop 0] with τ hτ
    exact (inv_pos.2 (A.l_pos (show -τ < 0 by linarith))).le
  · filter_upwards [eventually_ge_atTop 1] with τ hτ
    have h1 := anti (show (0:ℝ) < 1 by norm_num) (show 0 < τ by linarith) hτ
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-τ)).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2

/-- Time as a function of `λ`. -/
theorem time : ∃ s : ℝ → ℝ, (∀ x, 0 < x → s x < 0 ∧ l u v (s x) = x ∧
    HasDerivAt s (-(h u v (s x) ^ 2 * x)⁻¹) x) ∧ Tendsto s (𝓝[>] 0) (𝓝[<] 0) := by
  have S := A.tipSys
  have n : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
  obtain ⟨Θ, h1, -, h3, h4⟩ := inv_fun (G := fun τ => (l u v (-τ))⁻¹)
    (G' := fun τ => h u v (-τ) ^ 2 / l u v (-τ)) (a := 0)
    (fun τ hτ => by
      have hl := A.l_pos (show -τ < 0 by linarith)
      refine (((A.dl (show -τ < 0 by linarith)).scomp τ (hasDerivAt_neg τ)).inv hl.ne').congr_deriv ?_
      have := hl.ne'
      simp only [Function.comp_apply, smul_eq_mul]
      field_simp)
    (fun τ hτ => by
      have hl := A.l_pos (show -τ < 0 by linarith)
      have := (A.bounds (show -τ < 0 by linarith)).1
      have : 0 < h u v (-τ) := by linarith
      positivity)
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨S.l0.comp n, by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact A.l_pos (show -τ < 0 by have : 0 < τ := hτ; linarith)⟩)) A.lam_top
  refine ⟨fun x => -Θ x⁻¹, fun x hx => ?_, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
  · obtain ⟨a, b, c⟩ := h1 x⁻¹ (inv_pos.2 hx)
    have b : l u v (-Θ x⁻¹) = x := inv_injective b
    refine ⟨by linarith, b, ?_⟩
    refine ((c.comp x (hasDerivAt_inv hx.ne')).neg).congr_deriv ?_
    rw [b]
    have : h u v (-Θ x⁻¹) ≠ 0 := by linarith [(A.bounds (show -Θ x⁻¹ < 0 by linarith)).1]
    field_simp
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨g1, g2⟩ := h3 (-a) (by linarith)
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 g1)] with x hx
      have := h4 _ _ g1 (inv_pos.2 hx.1) ((lt_inv_comm₀ hx.1 g1).1 hx.2)
      rw [g2] at this
      linarith
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have := (h1 x⁻¹ (inv_pos.2 hx)).1
      linarith
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have := (h1 x⁻¹ (inv_pos.2 hx)).1
    exact (by linarith : -Θ x⁻¹ < 0)

end Arcs

theorem exists_data : ∃ ρ q Y M, Data ρ q Y M := by
  obtain ⟨u, v, A⟩ := exists_arcs
  obtain ⟨s, hs, s0⟩ := A.time
  have S := A.tipSys
  have h0 : ∀ t, t < 0 → 0 < Arcs.h u v t := fun t ht => by linarith [(A.bounds ht).1]
  have L : ∀ {φ : ℝ → ℝ} {a : Filter ℝ}, Tendsto φ (𝓝[<] 0) a → Tendsto (fun x => φ (s x)) (𝓝[>] 0) a :=
    fun h => h.comp s0
  refine ⟨fun x => (Arcs.h u v (s x))⁻¹, fun x => Arcs.c u v (s x) / Arcs.h u v (s x),
    fun x => Arcs.Y u v (s x), fun x => Arcs.M u v (s x), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, L A.Y00, ?_⟩⟩
  · intro x hx
    obtain ⟨a, b, c⟩ := hs x hx
    have n := (h0 _ a).ne'
    refine (((A.dh a).comp x c).inv n).congr_deriv ?_
    simp only [Function.comp_apply]; field_simp; ring
  · intro x hx
    obtain ⟨a, b, c⟩ := hs x hx
    have n := (h0 _ a).ne'
    refine (((A.dc a).comp x c).div ((A.dh a).comp x c) n).congr_deriv ?_
    simp only [Function.comp_apply]; field_simp; ring
  · intro x hx
    obtain ⟨a, b, c⟩ := hs x hx
    have n := (h0 _ a).ne'
    refine ((A.dY a).comp x c).congr_deriv ?_
    field_simp
  · intro x hx
    obtain ⟨a, b, c⟩ := hs x hx
    have n := (h0 _ a).ne'
    refine ((A.dM a).comp x c).congr_deriv ?_
    have p1 := (A.bounds a).2.2.1
    have p2 := (A.bounds a).2.2.2
    have l4 := A.l4 a
    rw [b] at l4
    have sh : Real.sinh (2 * Arcs.Y u v (s x)) =
        (Fm (v (-s x)) / Fp (u (-s x)) - Fp (u (-s x)) / Fm (v (-s x))) / 2 := by
      rw [show 2 * Arcs.Y u v (s x) = Real.log (Fm (v (-s x)) / Fp (u (-s x))) by
        rw [Real.log_div p2.ne' p1.ne']; unfold Arcs.Y; ring, Real.sinh_log (by positivity), inv_div]
    rw [sh, show x ^ 5 = x ^ 4 * x by ring, l4]
    have := p1.ne'; have := p2.ne'
    unfold Arcs.P; field_simp; ring
  · intro x hx
    obtain ⟨a, b, c⟩ := hs x hx
    exact ⟨inv_pos.2 (h0 _ a), div_pos (A.bounds a).2.1 (h0 _ a), A.Y_pos a, A.M_pos a⟩
  · have := L (S.hl.inv₀ one_ne_zero)
    rw [inv_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hs x hx).2.1, mul_inv]; rfl
  · have := L S.q_lim
    norm_num at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hs x hx).2.1]
  · refine (L A.M_tip).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hs x hx).2.1]

end Gasull3.Upper.Ref
