module

public import Gasull3.Upper.CentreOrb
public import Gasull3.Upper.Floquet
public import Gasull3.Upper.Main

/-!
# Theorem 5.1: three limit cycles near a centre

For `a = d = f = 0`, `e = 1` system (S) has a centre at the origin, and every neighbourhood of these parameters
contains parameters with exactly three limit cycles. No numerical computation is used.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace Gasull3

/-- `p` is a centre of `V`: an equilibrium with a neighbourhood in which every other point is on a periodic orbit. -/
def IsCentre (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  V p = 0 ∧ ∃ U ∈ 𝓝 p, ∀ q ∈ U, q ≠ p → ∃ O, IsPeriodicOrbit V O ∧ q ∈ O

namespace Centre

open Gasull3.Upper

/-- Two solutions that agree at one time are equal. -/
lemma flow_unique {D B f A a : ℝ} {P Q : ℝ → ℝ × ℝ} (hP : ∀ t, HasDerivAt P (fld D B f A (P t)) t)
    (hQ : ∀ t, HasDerivAt Q (fld D B f A (Q t)) t) (h : P a = Q a) : P = Q := by
  funext t
  rcases le_total a t with k | k
  · have := plane_unique_left (a := -t) (b := -a) (fun r _ => sol_rev (t := r) (hP (-r)))
      (fun r _ => sol_rev (t := r) (hQ (-r))) (by simp only [neg_neg, h]) (show -t ∈ Icc (-t) (-a) from ⟨le_rfl, neg_le_neg k⟩)
    simp only [neg_neg, Prod.mk.injEq, neg_inj] at this
    exact Prod.ext this.1 this.2
  · exact plane_unique_left (fun r _ => hP r) (fun r _ => hQ r) h ⟨le_rfl, k⟩

/-- The unperturbed orbit up to the first quarter turn `ts`. -/
structure Quarter (X : ℝ) (P : ℝ → ℝ × ℝ) (ts : ℝ) : Prop where
  P0 : P 0 = (X, 0)
  sol : ∀ t, HasDerivAt P (fld 0 (-1) 0 0 (P t)) t
  en : ∀ t, En (P t) = -CC X
  bd : ∀ t, ‖P t‖ ≤ X + 1
  sym : ∀ t, P (-t) = ((P t).1, -(P t).2)
  pos : 0 < ts
  x0 : (P ts).1 = 0
  yn : ∀ t ∈ Ioc 0 ts, (P t).2 < 0
  xp : ∀ t ∈ Ico 0 ts, 0 < (P t).1

theorem exists_quarter {X : ℝ} (hX : 0 < X) : ∃ P ts, Quarter X P ts := by
  obtain ⟨P, P0, sol, en, bd, sym⟩ := base hX
  obtain ⟨a, a0, ha⟩ := base_reach hX P0 sol en
  obtain ⟨ts, h1, z, -, h3, h4, h5⟩ := half_arc a0 (fun t _ => sol t) P0 hX ha
  exact ⟨P, ts, P0, sol, en, bd, sym, h1.1, by rw [h3], h4, h5⟩

variable {X ts : ℝ} {P : ℝ → ℝ × ℝ}

lemma Quarter.cont (h : Quarter X P ts) : Continuous P :=
  continuous_iff_continuousAt.2 fun t => (h.sol t).continuousAt

lemma Quarter.anti (h : Quarter X P ts) (t : ℝ) : P (t - 2 * ts) = -P t := by
  have h1 : ∀ t, HasDerivAt (fun t => P (t - 2 * ts)) (fld 0 (-1) 0 0 (P (t - 2 * ts))) t := fun t =>
    HasDerivAt.comp_sub_const t (2 * ts) (h.sol _)
  have h2 : ∀ t, HasDerivAt (fun t => -P t) (fld 0 (-1) 0 0 (-P t)) t := fun t => sol_neg (h.sol t)
  refine congrFun (flow_unique h1 h2 (a := ts) ?_) t
  rw [show ts - 2 * ts = -ts by ring, h.sym]
  exact Prod.ext (by simp [h.x0]) (by simp)

lemma Quarter.per (h : Quarter X P ts) (hX : 0 < X) : Per 0 (-1) 0 0 P (4 * ts) := by
  refine ⟨by linarith [h.pos], h.sol, fun t => ?_, 0, ts, fun e => ?_⟩
  · have h1 := h.anti (t + 4 * ts)
    have h2 := h.anti (t + 2 * ts)
    rw [show t + 4 * ts - 2 * ts = t + 2 * ts by ring] at h1
    rw [show t + 2 * ts - 2 * ts = t by ring] at h2
    rw [h2, h1, neg_neg]
  · have := h.x0; rw [← e, h.P0] at this; exact hX.ne' this

/-- `x < 0` in the second quarter. -/
lemma Quarter.xneg (h : Quarter X P ts) {t : ℝ} (h1 : ts < t) (h2 : t ≤ 2 * ts) : (P t).1 < 0 := by
  have h3 := h.anti t
  have h4 := h.sym (2 * ts - t)
  rw [show -(2 * ts - t) = t - 2 * ts by ring, h3] at h4
  have h5 := congrArg Prod.fst h4
  simp only [Prod.fst_neg] at h5
  linarith [h.xp (2 * ts - t) ⟨by linarith, by linarith⟩]

/-- **The origin is a centre** for `a = d = f = 0`, `e = 1`. -/
theorem isCentre : IsCentre (sysS 0 0 1 0) 0 := by
  have e : sysS 0 0 1 0 = fld 0 (-1) 0 0 := by rw [sysS_eq]; simp
  rw [e]
  refine ⟨fld_zero _ _ _ _, Metric.ball 0 1, Metric.ball_mem_nhds _ one_pos, fun q hq hq0 => ?_⟩
  have hq2 : q.2 ^ 2 < 1 := by
    have := (norm_snd_le q).trans_lt (mem_ball_zero_iff.1 hq)
    rw [Real.norm_eq_abs] at this
    exact (sq_lt_one_iff_abs_lt_one _).2 this
  -- the level
  have c1 : 0 < -En q := by
    have := mul_pos (mu_pos q.1) (by nlinarith [sq_nonneg q.1] : 0 < 1 + q.1 ^ 2 - q.2 ^ 2)
    unfold En; linarith
  have c2 : -En q < 1 := by
    have m := mu_mul q.1
    have m0 := mu_pos q.1
    have h1 := Real.add_one_le_exp (q.1 ^ 2)
    unfold En
    rcases eq_or_ne q.1 0 with h | h
    · have h2 : q.2 ≠ 0 := fun h' => hq0 (Prod.ext h h')
      have := pow_pos (abs_pos.2 h2) 2
      rw [sq_abs] at this
      have : mu 0 = 1 := by simp [mu]
      rw [h, this]; linarith
    · have h1 := Real.add_one_lt_exp (pow_ne_zero 2 h)
      nlinarith [mul_nonneg m0.le (sq_nonneg q.2)]
  have cC : Continuous CC := by unfold CC; fun_prop
  have lim : Tendsto CC atTop (𝓝 0) := by
    have := (exp_poly_tendsto 0).add (exp_poly_tendsto 2)
    rw [add_zero] at this
    refine this.congr fun x => ?_
    simp only [CC]; ring
  obtain ⟨Y, hY, Y0⟩ := ((lim.eventually (gt_mem_nhds c1)).and (eventually_gt_atTop 0)).exists
  obtain ⟨X, hX, hXe⟩ := intermediate_value_Ioo' Y0.le cC.continuousOn ⟨hY, by simpa [CC] using c2⟩
  obtain ⟨P, ts, h⟩ := exists_quarter hX.1
  have hP := h.per hX.1
  refine ⟨range P, ⟨P, _, hP.pos, hP.sol, hP.per, hP.nc, rfl⟩, ?_⟩
  obtain ⟨b1, b2⟩ := En_bound (X := X) (p := q) (by rw [hXe, neg_neg])
  have b3 := abs_le.1 (abs_le_of_sq_le_sq b1 hX.1.le)
  -- a time with the same `x`
  have m2 : P (0 - 2 * ts) = (-X, 0) := by rw [h.anti, h.P0]; simp
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (f := fun t => (P t).1) (by linarith [h.pos] : 0 - 2 * ts ≤ 0)
    h.cont.fst.continuousOn (show q.1 ∈ Icc _ _ by simp only [m2, h.P0]; exact b3)
  have ht : (P t).1 = q.1 := ht
  obtain ⟨-, b4⟩ := En_bound (h.en t)
  rw [ht, ← b2] at b4
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 b4 with k | k
  · exact ⟨t, Prod.ext ht k⟩
  · exact ⟨-t, by rw [h.sym]; exact Prod.ext ht (by simp [k])⟩

/-- The displacement integral over the first quarter. -/
lemma Quarter.int (h : Quarter X P ts) (k γ : ℝ) : ∫ t in (0 : ℝ)..ts, qf k γ (P t) = Mel k γ X := by
  set g : ℝ → ℝ := fun x => -(mu x * y₀ X x * (γ - k * x ^ 2 + y₀ X x ^ 2)) with hg
  have cg : Continuous g := by have := cont_mu; have := cont_y₀ X; rw [hg]; fun_prop
  have e : ∀ t ∈ uIcc 0 ts, qf k γ (P t) = (g ∘ fun t => (P t).1) t * (P t).2 := fun t ht => by
    rw [uIcc_of_le h.pos.le] at ht
    obtain ⟨b1, b2⟩ : (P t).2 ≤ 0 ∧ (P t).2 ^ 2 = y₀ X (P t).1 ^ 2 := by
      constructor
      · rcases ht.1.eq_or_lt with r | r
        · rw [← r, h.P0]
        · exact (h.yn t ⟨r, ht.2⟩).le
      · obtain ⟨b1, b2⟩ := En_bound (h.en t)
        rw [b2, y₀_sq b1]
    have b3 : (P t).2 = -y₀ X (P t).1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 b2 with r | r
      · have := y₀_nonneg X (P t).1; linarith
      · exact r
    simp only [qf, hg, Function.comp_apply]
    rw [b3]; ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_comp_mul_deriv
    (f := fun t => (P t).1) (f' := fun t => (P t).2) (fun t _ => (h.sol t).fst) h.cont.snd.continuousOn cg, h.x0, h.P0, intervalIntegral.integral_symm, Mel, hg]
  simp only [intervalIntegral.integral_neg, neg_neg]

lemma Quarter.int₂ (h : Quarter X P ts) (k γ : ℝ) : ∫ t in (-ts)..ts, qf k γ (P t) = 2 * Mel k γ X := by
  have c : Continuous fun t => qf k γ (P t) := (cont_qf k γ).comp h.cont
  have e : ∫ t in (-ts)..0, qf k γ (P t) = Mel k γ X := by
    rw [← h.int k γ]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := ts) fun t => qf k γ (P t)
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [h.sym t, qf]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (-ts) 0) (c.intervalIntegrable 0 ts),
    e, h.int]; ring

/-- **The displacement near `(X₀, f = 0)`**: both arcs exist, `Δ = 0` gives a periodic orbit, and
`Δ = -m f I` with `m > 0` and `I` close to `2 Mel k γ X₀`. -/
theorem displacement (k γ : ℝ) {X₀ : ℝ} (hX₀ : 0 < X₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (X₀, 0), q.1 ^ 2 / 2 ∈ dom (k * q.2) (-1) q.2 (γ * q.2 / 2) ∧
      (Del (k * q.2) (-1) q.2 (γ * q.2 / 2) (q.1 ^ 2 / 2) = 0 →
        ∃ O, Rel (k * q.2) (-1) q.2 (γ * q.2 / 2) O (q.1 ^ 2 / 2)) ∧
      ∃ m I : ℝ, 0 < m ∧ |I - 2 * Mel k γ X₀| ≤ ε ∧
        Del (k * q.2) (-1) q.2 (γ * q.2 / 2) (q.1 ^ 2 / 2) = -(m * q.2 * I) := by
  obtain ⟨P, ts, h⟩ := exists_quarter hX₀
  have t0 := h.pos
  -- bounds for the integrand
  have hcomp := isCompact_closedBall (0 : ℝ × ℝ) (X₀ + 2)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (cont_qf k γ).continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp; linarith))
  have uc := hcomp.uniformContinuousOn_of_continuous (cont_qf k γ).continuousOn
  obtain ⟨η₁, h1, huc⟩ := Metric.uniformContinuousOn_iff.1 uc (ε / (8 * ts)) (by positivity)
  set δ := min (ts / 2) (ε / (8 * (B + 1))) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have δ1 : δ ≤ ts / 2 := min_le_left _ _
  have δ2 : 2 * B * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (8 * (B + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set a := ts + δ with ha
  have a0 : 0 < a := by linarith
  have m1 : 0 < (P (ts - δ)).1 := h.xp _ ⟨by linarith, by linarith⟩
  have m2 : (P a).1 < 0 := h.xneg (by linarith) (by linarith)
  set η := min 1 (min (η₁ / 2) (min ((P (ts - δ)).1 / 2) (-(P a).1 / 2))) with hη
  have η0 : 0 < η := by
    refine lt_min one_pos (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have e1 : η ≤ 1 := min_le_left _ _
  have e2 : η ≤ η₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ (P (ts - δ)).1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ -(P a).1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set S := 2 * (a + a) with hS
  have posX : ∀ᶠ q : ℝ × ℝ in 𝓝 (X₀, 0), 0 < q.1 := (continuous_fst.tendsto (X₀, (0 : ℝ))).eventually (lt_mem_nhds hX₀)
  filter_upwards [near k γ hX₀ h.P0 h.sol h.bd S η0 e1, posX] with q ⟨W, K, β, hK, odd, hW, hβ, β0, close, nm⟩ hq
  have cβ : Continuous β := continuous_iff_continuousAt.2 fun t => (hβ t).continuousAt
  have hβf : ∀ t, |t| ≤ S → HasDerivAt β (fc k γ q.2 (β t)) t := fun t ht => by
    rw [← hW _ (nm t ht)]; exact hβ t
  have cx : ∀ t, |t| ≤ S → |(β t).1 - (P t).1| ≤ η := fun t ht => by
    have h1 := (le_max_left _ _).trans ((Prod.dist_eq (x := β t) (y := P t)).ge.trans (close t ht))
    rwa [Real.dist_eq] at h1
  have an := strictAnti_of (x := fun t => (P t).1) (y := fun t => (P t).2) (a := 0) (b := ts)
    (fun t _ => (h.sol t).fst) fun t ht => h.yn t ⟨ht.1, ht.2.le⟩
  have xa : (β a).1 < 0 := by
    have := (abs_le.1 (cx a (by rw [abs_of_pos a0]; linarith))).2; linarith
  have xb : (β (-a)).1 < 0 := by
    have := (abs_le.1 (cx (-a) (by rw [abs_neg, abs_of_pos a0]; linarith))).2
    rw [h.sym] at this; simp only at this; linarith
  have big : ∀ t ∈ Icc 0 (ts - δ), 0 < (β t).1 ∧ 0 < (β (-t)).1 := fun t ht => by
    have p1 : (P (ts - δ)).1 ≤ (P t).1 :=
      an.antitoneOn ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩ ht.2
    have p2 := (abs_le.1 (cx t (by rw [abs_of_nonneg ht.1]; linarith [ht.2]))).1
    have p3 := (abs_le.1 (cx (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; linarith [ht.2]))).1
    rw [h.sym] at p3; simp only at p3
    constructor <;> linarith
  -- the two arcs
  obtain ⟨t₁, ht₁, z, hz, z1, -, -⟩ := half_arc a0 (fun t ht => hβf t (by
    rw [abs_of_nonneg ht.1]; linarith [ht.2])) β0 hq xa
  obtain ⟨s₁, hs₁, w, hw, w1, -, -⟩ := half_arc (P := fun t => ((β (-t)).1, -(β (-t)).2)) a0
    (fun t ht => sol_rev (hβf (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; linarith [ht.2]))) (X := q.1)
    (by simp [β0]) hq xb
  have q2 : 0 < q.1 ^ 2 / 2 := by positivity
  have hw' := sol_flip hw
  have hT : q.1 ^ 2 / 2 ∈ dom (k * q.2) (-1) q.2 (γ * q.2 / 2) := ⟨⟨q2, z, hz⟩, ⟨q2, w, hw'⟩⟩
  refine ⟨hT, fun hΔ => ?_, ?_⟩
  · obtain ⟨τ', hp, -, hm⟩ := per_of_reach hK odd hW hβ hq β0 a0 a0 hS nm xa xb hT hΔ
    exact ⟨range β, β, τ', q.1, hp, rfl, hq, β0, hm, rfl⟩
  have r0 : (0 : ℝ) ∈ Ico 0 √(2 * (q.1 ^ 2 / 2)) := ⟨le_rfl, Real.sqrt_pos.2 (by linarith)⟩
  have zp := hz.pos 0 r0
  have wp := hw'.pos 0 r0
  have w2 : β (-s₁) = (0, 1 / w 0) := by
    simp only [Prod.mk.injEq, neg_inj] at w1
    exact Prod.ext w1.1 w1.2
  -- the energy
  have tS : ∀ t ∈ uIcc (-s₁) t₁, |t| ≤ S := fun t ht => by
    rw [uIcc_of_le (by linarith [ht₁.1, hs₁.1])] at ht
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₁.2, hs₁.2]
  have cq : Continuous fun t => qf k γ (β t) := (cont_qf k γ).comp cβ
  have cp : Continuous fun t => qf k γ (P t) := (cont_qf k γ).comp h.cont
  have en := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => d_En (hβf t (tS t ht)))
    ((cq.const_mul (2 * q.2)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, z1, w2] at en
  set I := ∫ t in (-s₁)..t₁, qf k γ (β t) with hI
  have en' : 2 * q.2 * I = (1 / z 0) ^ 2 - (1 / w 0) ^ 2 := by
    rw [en]; simp only [En, mu]; norm_num
  refine ⟨2 * √2 * (z 0 * w 0) ^ 2 / (z 0 + w 0), I, by positivity, ?_, ?_⟩
  · have lt1 : ts - δ < t₁ := by
      by_contra hc
      have := (big t₁ ⟨ht₁.1.le, not_lt.1 hc⟩).1
      rw [z1] at this; exact lt_irrefl _ this
    have lt2 : ts - δ < s₁ := by
      by_contra hc
      have := (big s₁ ⟨hs₁.1.le, not_lt.1 hc⟩).2
      rw [w2] at this; exact lt_irrefl _ this
    have split : I - 2 * Mel k γ X₀ = (∫ t in (-s₁)..t₁, (qf k γ (β t) - qf k γ (P t))) +
        (∫ t in (-s₁)..(-ts), qf k γ (P t)) + ∫ t in ts..t₁, qf k γ (P t) := by
      rw [intervalIntegral.integral_sub (cq.intervalIntegrable _ _) (cp.intervalIntegrable _ _), ← h.int₂ k γ,
        ← intervalIntegral.integral_add_adjacent_intervals (cp.intervalIntegrable (-s₁) (-ts)) (cp.intervalIntegrable (-ts) t₁),
        ← intervalIntegral.integral_add_adjacent_intervals (cp.intervalIntegrable (-ts) ts) (cp.intervalIntegrable ts t₁)]
      ring
    have b1 : ‖∫ t in (-s₁)..t₁, (qf k γ (β t) - qf k γ (P t))‖ ≤ ε / (8 * ts) * |t₁ - -s₁| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have ht := tS t (uIoc_subset_uIcc ht)
      have := huc (β t) (mem_closedBall_zero_iff.2 (nm t ht)) (P t)
        (mem_closedBall_zero_iff.2 ((h.bd t).trans (by linarith))) ((close t ht).trans_lt (by linarith))
      rw [Real.dist_eq] at this; exact this.le
    have bP : ∀ t, ‖qf k γ (P t)‖ ≤ B := fun t => hB _ (mem_closedBall_zero_iff.2 ((h.bd t).trans (by linarith)))
    have b2 : ‖∫ t in (-s₁)..(-ts), qf k γ (P t)‖ ≤ B * |-ts - -s₁| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => bP t
    have b3 : ‖∫ t in ts..t₁, qf k γ (P t)‖ ≤ B * |t₁ - ts| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => bP t
    have c1 : ε / (8 * ts) * |t₁ - -s₁| ≤ ε / 2 := by
      have : |t₁ - -s₁| ≤ 4 * ts := by rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2, hs₁.1, hs₁.2]
      calc _ ≤ ε / (8 * ts) * (4 * ts) := by gcongr
        _ = ε / 2 := by field_simp; norm_num
    have c2 : B * |-ts - -s₁| ≤ B * δ := by
      refine mul_le_mul_of_nonneg_left ?_ B0
      rw [abs_le]; constructor <;> linarith [hs₁.2]
    have c3 : B * |t₁ - ts| ≤ B * δ := by
      refine mul_le_mul_of_nonneg_left ?_ B0
      rw [abs_le]; constructor <;> linarith [ht₁.2]
    rw [split, ← Real.norm_eq_abs]
    refine (norm_add₃_le).trans ?_
    linarith
  · rw [Del_eq hT hz hw']
    have en'' : 2 * q.2 * I * (z 0 * w 0) ^ 2 = w 0 ^ 2 - z 0 ^ 2 := by
      rw [en']; field_simp
    have s0 : z 0 + w 0 ≠ 0 := by positivity
    have e : z 0 - w 0 = -(2 * q.2 * I * (z 0 * w 0) ^ 2) / (z 0 + w 0) := by
      rw [eq_div_iff s0, en'']; ring
    rw [e]; ring

/-- If a system has finitely many periodic orbits, each of them is a limit cycle. -/
lemma limitCycle_of_finite {D B f A : ℝ} (hfin : {O | IsPeriodicOrbit (fld D B f A) O}.Finite) {O : Set (ℝ × ℝ)}
    (hO : IsPeriodicOrbit (fld D B f A) O) : IsLimitCycle (fld D B f A) O := by
  classical
  have pt : ∀ O', IsPeriodicOrbit (fld D B f A) O' → O' ≠ O → ∃ p, p ∈ O' ∧ p ∉ O := by
    intro O' hO' hne
    obtain ⟨P', τ', h', rfl⟩ := per_of_orbit hO'
    obtain ⟨P, τ, h, rfl⟩ := per_of_orbit hO
    refine ⟨P' 0, mem_range_self 0, fun ⟨s, hs⟩ => hne (range_eq h' h hs.symm)⟩
  set c : Set (ℝ × ℝ) → ℝ × ℝ := fun O' => if h : ∃ p, p ∈ O' ∧ p ∉ O then h.choose else 0
  have hc : ∀ O', IsPeriodicOrbit (fld D B f A) O' → O' ≠ O → c O' ∈ O' ∧ c O' ∉ O := fun O' h1 h2 => by
    have := pt O' h1 h2
    simp only [c, dite_eq_left this]; exact this.choose_spec
  refine ⟨hO, (c '' ({O | IsPeriodicOrbit (fld D B f A) O} \ {O}))ᶜ, ((hfin.sdiff).image c).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro p hp ⟨O', ⟨h1, h2⟩, rfl⟩
    exact (hc O' h1 h2).2 hp
  · intro O' h1 h2
    by_contra hne
    exact h2 (hc O' h1 hne).1 ⟨O', ⟨h1, hne⟩, rfl⟩

/-- **Theorem 5.1.** Every neighbourhood of `(a, d, e, f) = (0, 0, 1, 0)`, where the origin is a centre,
contains parameters for which system (S) has exactly three limit cycles. -/
theorem three_near_centre {U : Set (ℝ × ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 ((0, 0, 1, 0) : ℝ × ℝ × ℝ × ℝ)) :
    ∃ a d e f : ℝ, (a, d, e, f) ∈ U ∧ {O | IsLimitCycle (sysS a d e f) O}.encard = 3 := by
  obtain ⟨k, γ, X₀, X₁, X₂, X₃, h0, h01, h12, h23, s0, s1, s2, s3⟩ := signs
  set T : ℝ → Set ℝ := fun f => dom (k * f) (-1) f (γ * f / 2) with hTdef
  set Δ : ℝ → ℝ → ℝ := fun f X => Del (k * f) (-1) f (γ * f / 2) (X ^ 2 / 2) with hΔdef
  -- uniform existence
  have E : ∀ᶠ f in 𝓝 (0 : ℝ), ∀ X ∈ Icc X₀ X₃, X ^ 2 / 2 ∈ T f ∧
      (Δ f X = 0 → ∃ O, Rel (k * f) (-1) f (γ * f / 2) O (X ^ 2 / 2)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun X hX => ?_
    have := (continuous_swap.tendsto ((0 : ℝ), X)).eventually
      (displacement k γ (h0.trans_le hX.1) one_pos)
    exact this.mono fun z hz => ⟨hz.1, hz.2.1⟩
  -- signs
  have sg : ∀ {X : ℝ}, 0 < X → Mel k γ X ≠ 0 → ∀ᶠ f in 𝓝 (0 : ℝ), 0 < f →
      (0 < Mel k γ X → Δ f X < 0) ∧ (Mel k γ X < 0 → 0 < Δ f X) := by
    intro X hX hne
    have c : Tendsto (fun f : ℝ => (X, f)) (𝓝 0) (𝓝 (X, 0)) := by
      have : Continuous fun f : ℝ => (X, f) := by fun_prop
      exact this.tendsto 0
    filter_upwards [c.eventually (displacement k γ hX (abs_pos.2 hne))] with f ⟨_, _, m, I, m0, hI, e⟩ hf
    have hI := abs_le.1 hI
    have mf : 0 < m * f := mul_pos m0 hf
    refine ⟨fun hM => ?_, fun hM => ?_⟩
    · rw [abs_of_pos hM] at hI
      simp only [hΔdef]; rw [e]
      have := mul_pos mf (by linarith [hI.1] : 0 < I); linarith
    · rw [abs_of_neg hM] at hI
      simp only [hΔdef]; rw [e]
      have := mul_neg_of_pos_of_neg mf (by linarith [hI.2] : I < 0); linarith
  have hU' : ∀ᶠ f in 𝓝 (0 : ℝ), (γ * f, -(k * f), (1 : ℝ), f) ∈ U := by
    have c : Continuous fun f : ℝ => (γ * f, -(k * f), (1 : ℝ), f) := by fun_prop
    have := c.tendsto 0
    simp only [mul_zero, neg_zero] at this
    exact this hU
  have X1 := h0.trans h01
  have X2 := X1.trans h12
  have X3 := X2.trans h23
  obtain ⟨f, ⟨hE, g0, g1, g2, g3, hUf⟩, hf⟩ := (((E.and ((sg h0 s0.ne').and ((sg X1 s1.ne).and ((sg X2 s2.ne').and
    ((sg X3 s3.ne).and hU'))))).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have hf : 0 < f := hf
  have d0 := (g0 hf).1 s0
  have d1 := (g1 hf).2 s1
  have d2 := (g2 hf).1 s2
  have d3 := (g3 hf).2 s3
  have cΔ : ContinuousOn (Δ f) (Icc X₀ X₃) := fun X hX => by
    obtain ⟨m, _, hm⟩ := (family_dom (D := k * f) (B := -1) (f := f) (A := γ * f / 2)).D_der _ (hE X hX).1
    have c : ContinuousAt (fun X : ℝ => X ^ 2 / 2) X := by fun_prop
    exact (ContinuousAt.comp (g := Del (k * f) (-1) f (γ * f / 2)) (f := fun X : ℝ => X ^ 2 / 2) hm.continuousAt c).continuousWithinAt
  obtain ⟨Y₁, y1, z1⟩ := intermediate_value_Ioo h01.le (cΔ.mono (Icc_subset_Icc le_rfl (by linarith))) ⟨d0, d1⟩
  obtain ⟨Y₂, y2, z2⟩ := intermediate_value_Ioo' h12.le (cΔ.mono (Icc_subset_Icc h01.le (by linarith))) ⟨d2, d1⟩
  obtain ⟨Y₃, y3, z3⟩ := intermediate_value_Ioo h23.le (cΔ.mono (Icc_subset_Icc (by linarith) le_rfl)) ⟨d2, d3⟩
  obtain ⟨O₁, r1⟩ := (hE Y₁ ⟨y1.1.le, by linarith [y1.2]⟩).2 z1
  obtain ⟨O₂, r2⟩ := (hE Y₂ ⟨by linarith [y2.1], by linarith [y2.2]⟩).2 z2
  obtain ⟨O₃, r3⟩ := (hE Y₃ ⟨by linarith [y3.1], y3.2.le⟩).2 z3
  -- different amplitudes, different orbits
  have ne : ∀ {O O' : Set (ℝ × ℝ)} {Y Y' : ℝ}, 0 < Y → Y < Y' → Rel (k * f) (-1) f (γ * f / 2) O (Y ^ 2 / 2) →
      Rel (k * f) (-1) f (γ * f / 2) O' (Y' ^ 2 / 2) → O ≠ O' := by
    rintro _ _ Y Y' hY hYY ⟨P, τ, X, p1, rfl, x1, q1, m1, e1⟩ ⟨Q, τ', X', p2, rfl, x2, q2, m2, e2⟩ he
    have hX : Y = X := (sq_eq_sq₀ hY.le x1.le).1 (by linarith)
    have hX' : Y' = X' := (sq_eq_sq₀ (hY.trans hYY).le x2.le).1 (by linarith)
    obtain ⟨t, ht⟩ : Q 0 ∈ range P := he ▸ mem_range_self 0
    have := m1 t
    rw [ht, q2] at this
    simp only at this; linarith
  have n12 := ne (h0.trans y1.1) (y1.2.trans y2.1) r1 r2
  have n13 := ne (h0.trans y1.1) (y1.2.trans (h12.trans y3.1)) r1 r3
  have n23 := ne (X1.trans y2.1) (y2.2.trans y3.1) r2 r3
  have eq : sysS (γ * f) (-(k * f)) 1 f = fld (k * f) (-1) f (γ * f / 2) := by rw [sysS_eq, neg_neg]
  have up := three_orbits (γ * f) (-(k * f)) 1 hf.ne'
  refine ⟨γ * f, -(k * f), 1, f, hUf, le_antisymm ((encard_le_encard fun _ h => h.1).trans up) ?_⟩
  rw [eq] at up ⊢
  have fin : {O | IsPeriodicOrbit (fld (k * f) (-1) f (γ * f / 2)) O}.Finite :=
    finite_of_encard_le_coe (k := 3) (by exact_mod_cast up)
  have sub : ({O₁, O₂, O₃} : Set (Set (ℝ × ℝ))) ⊆ {O | IsLimitCycle (fld (k * f) (-1) f (γ * f / 2)) O} := by
    rintro O (rfl | rfl | rfl)
    · exact limitCycle_of_finite fin r1.orbit
    · exact limitCycle_of_finite fin r2.orbit
    · exact limitCycle_of_finite fin r3.orbit
  have c3 : ({O₁, O₂, O₃} : Set (Set (ℝ × ℝ))).encard = 3 := encard_eq_three.2 ⟨_, _, _, n12, n13, n23, rfl⟩
  rw [← c3]; exact encard_le_encard sub

end Centre
end Gasull3
