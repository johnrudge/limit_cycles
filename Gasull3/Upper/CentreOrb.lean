module

public import Gasull3.Upper.CentreInt
public import Gasull3.Upper.Link

/-!
# The unperturbed orbits, and orbits close to them

For `a = d = f = 0`, `e = 1` the function `En = exp(-x²)(y² - 1 - x²)` is constant along solutions.
`base` gives the orbit through `(X, 0)`, and `near` the orbits of the perturbed system close to it.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace Gasull3.Centre

open Gasull3.Upper

/-- The perturbed system: `d = -k f`, `e = 1`, `a = γ f`. -/
noncomputable abbrev fc (k γ f : ℝ) : ℝ × ℝ → ℝ × ℝ := fld (k * f) (-1) f (γ * f / 2)

noncomputable def En (p : ℝ × ℝ) : ℝ := mu p.1 * (p.2 ^ 2 - 1 - p.1 ^ 2)
/-- The integrand of the displacement. -/
noncomputable def qf (k γ : ℝ) (p : ℝ × ℝ) : ℝ := mu p.1 * p.2 ^ 2 * (γ - k * p.1 ^ 2 + p.2 ^ 2)

lemma cont_qf (k γ : ℝ) : Continuous (qf k γ) := by
  have := cont_mu; unfold qf; fun_prop

lemma d_En {k γ f t : ℝ} {P : ℝ → ℝ × ℝ} (h : HasDerivAt P (fc k γ f (P t)) t) :
    HasDerivAt (fun t => En (P t)) (2 * f * qf k γ (P t)) t := by
  have h1 : HasDerivAt (fun t => (P t).1) (P t).2 t := h.fst
  have h2 : HasDerivAt (fun t => (P t).2) (gg (k * f) (-1) f (γ * f / 2) (P t).1 (P t).2) t := h.snd
  have m : HasDerivAt (fun t => mu (P t).1) (-2 * (P t).1 * mu (P t).1 * (P t).2) t :=
    HasDerivAt.comp t (h₂ := mu) (d_mu _) h1
  refine (m.mul (((h2.pow 2).sub_const 1).sub (h1.pow 2))).congr_deriv ?_
  simp only [qf, gg, Pi.sub_apply, Pi.pow_apply]; push_cast; ring

/-- A bound that improves itself holds for all times. -/
lemma continuation {u : ℝ → ℝ} (hu : Continuous u) {M₀ M : ℝ} (hM : M₀ < M)
    (h : ∀ t, 0 ≤ t → (∀ s ∈ Icc 0 t, u s ≤ M) → u t ≤ M₀) (h0 : u 0 ≤ M₀) : ∀ t, 0 ≤ t → u t ≤ M₀ := by
  have key : ∀ t, 0 ≤ t → u t < M := by
    intro t ht
    by_contra hc
    have hcomp : IsCompact (Icc 0 t ∩ u ⁻¹' Ici M) :=
      isCompact_Icc.inter_right (isClosed_Ici.preimage hu)
    obtain ⟨s, ⟨hs, hs'⟩, hmin⟩ := hcomp.exists_isLeast ⟨t, ⟨ht, le_rfl⟩, not_lt.1 hc⟩
    have hs' : M ≤ u s := hs'
    have lt : ∀ r ∈ Ico 0 s, u r < M := fun r hr => by
      by_contra hr'
      exact absurd (hmin ⟨⟨hr.1, hr.2.le.trans hs.2⟩, not_lt.1 hr'⟩) (not_le.2 hr.2)
    have s0 : 0 < s := lt_of_le_of_ne hs.1 fun e => by rw [← e] at hs'; linarith
    have le : u s ≤ M := le_of_tendsto (hu.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s))) (by
      filter_upwards [Ioo_mem_nhdsLT s0] with r hr using (lt r ⟨hr.1.le, hr.2⟩).le)
    have := h s hs.1 fun r hr => by
      rcases hr.2.eq_or_lt with e | e
      · rw [e]; exact le
      · exact (lt r ⟨hr.1, e⟩).le
    linarith
  exact fun t ht => h t ht fun s hs => (key s hs.1).le

lemma En_bound {X : ℝ} {p : ℝ × ℝ} (h : En p = -CC X) : p.1 ^ 2 ≤ X ^ 2 ∧ p.2 ^ 2 = 1 + p.1 ^ 2 - CC X * Real.exp (p.1 ^ 2) := by
  have e : p.2 ^ 2 = 1 + p.1 ^ 2 - CC X * Real.exp (p.1 ^ 2) := by
    have := mu_mul p.1
    unfold En at h
    linear_combination Real.exp (p.1 ^ 2) * h - (p.2 ^ 2 - 1 - p.1 ^ 2) * this
  refine ⟨?_, e⟩
  by_contra hc
  have := rad_pos (not_le.1 hc)
  have h1 : CC X * Real.exp (p.1 ^ 2) = (1 + X ^ 2) * Real.exp (p.1 ^ 2 - X ^ 2) := by
    rw [CC, mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 := Real.add_one_lt_exp (sub_pos.2 (not_le.1 hc)).ne'
  have := sq_nonneg p.2
  nlinarith [sq_nonneg X]

lemma En_norm {X : ℝ} (hX : 0 < X) {p : ℝ × ℝ} (h : En p = -CC X) : ‖p‖ ≤ X + 1 := by
  obtain ⟨h1, h2⟩ := En_bound h
  have h3 := mul_pos (CC_pos X) (Real.exp_pos (p.1 ^ 2))
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨(abs_le_of_sq_le_sq h1 hX.le).trans (by linarith), abs_le_of_sq_le_sq (by nlinarith) (by linarith)⟩

lemma En_start (X : ℝ) : En (X, 0) = -CC X := by simp only [En, CC, mu]; ring

/-- The unperturbed orbit through `(X, 0)`. -/
theorem base {X : ℝ} (hX : 0 < X) : ∃ P : ℝ → ℝ × ℝ, P 0 = (X, 0) ∧
    (∀ t, HasDerivAt P (fld 0 (-1) 0 0 (P t)) t) ∧ (∀ t, En (P t) = -CC X) ∧ (∀ t, ‖P t‖ ≤ X + 1) ∧
    ∀ t, P (-t) = ((P t).1, -(P t).2) := by
  obtain ⟨W₁, K₁, e₁, hK₁, -, hW₁, gl₁⟩ := exists_mod' 0 (-1) 0 0 (M := X + 2) (by linarith)
  obtain ⟨P, P0, hP⟩ := gl₁ (X, 0)
  have pos₁ : ∀ {β : ℝ → ℝ × ℝ}, β 0 = (X, 0) → (∀ t, HasDerivAt β (W₁ (β t)) t) → ∀ t, 0 ≤ t → ‖β t‖ ≤ X + 1 := by
    intro β β0 hβ
    have cβ : Continuous β := continuous_iff_continuousAt.2 fun t => (hβ t).continuousAt
    refine continuation cβ.norm (by linarith : X + 1 < X + 2) (fun t ht hb => ?_) (En_norm hX (by rw [β0, En_start]))
    refine En_norm hX ?_
    have d : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => En (β s)) 0 s := fun s hs => by
      have h := hβ s
      rw [hW₁ _ (hb s hs)] at h
      have := d_En (k := 0) (γ := 0) (f := 0) (by simpa [fc] using h)
      simpa using this
    have := constant_of_has_deriv_right_zero (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    simp only [β0, En_start] at this; exact this
  have hQ : ∀ t, HasDerivAt (fun t => ((P (-t)).1, -(P (-t)).2)) (W₁ ((P (-t)).1, -(P (-t)).2)) t := fun t => by
    have h := hP (-t)
    have h1 := HasDerivAt.comp (h₂ := fun t => (P t).1) t h.fst (hasDerivAt_neg t)
    have h2 := (HasDerivAt.comp (h₂ := fun t => (P t).2) t h.snd (hasDerivAt_neg t)).neg
    refine (h1.prodMk h2).congr_deriv ?_
    rw [e₁, e₁]
    simp only [clp_neg (by linarith : 0 ≤ X + 2)]
    ext <;> simp only [fld, gg] <;> ring
  have sym : (fun t => ((P (-t)).1, -(P (-t)).2)) = P := global_unique hK₁ hQ hP (a := 0) (by simp [P0])
  have sym' : ∀ t, P (-t) = ((P t).1, -(P t).2) := fun t => by
    have := congrFun sym t
    rw [← this]; simp
  have bd : ∀ t, ‖P t‖ ≤ X + 1 := fun t => by
    rcases le_total 0 t with h | h
    · exact pos₁ P0 hP t h
    · have := pos₁ P0 hP (-t) (by linarith)
      rw [sym'] at this
      simpa [Prod.norm_def] using this
  have sol : ∀ t, HasDerivAt P (fld 0 (-1) 0 0 (P t)) t := fun t => by
    rw [← hW₁ _ ((bd t).trans (by linarith))]; exact hP t
  refine ⟨P, P0, sol, fun t => ?_, bd, sym'⟩
  have d : ∀ s, HasDerivAt (fun s => En (P s)) 0 s := fun s => by
    have := d_En (k := 0) (γ := 0) (f := 0) (by simpa [fc] using sol s)
    simpa using this
  have := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  rw [this, P0, En_start]

/-- The unperturbed orbit reaches the half plane `x < 0`. -/
theorem base_reach {X : ℝ} (hX : 0 < X) {P : ℝ → ℝ × ℝ} (P0 : P 0 = (X, 0))
    (sol : ∀ t, HasDerivAt P (fld 0 (-1) 0 0 (P t)) t) (en : ∀ t, En (P t) = -CC X) :
    ∃ a, 0 < a ∧ (P a).1 < 0 := by
  by_contra hc
  push Not at hc
  have dx : ∀ t, HasDerivAt (fun t => (P t).1) (P t).2 t := fun t => (sol t).fst
  have dy : ∀ t, HasDerivAt (fun t => (P t).2) (gg 0 (-1) 0 0 (P t).1 (P t).2) t := fun t => (sol t).snd
  have cy : Continuous fun t => (P t).2 := continuous_iff_continuousAt.2 fun t => (dy t).continuousAt
  -- `y < 0` just after `0`
  obtain ⟨t₀, t00, hy⟩ : ∃ t₀, 0 < t₀ ∧ (P t₀).2 < 0 := by
    have d := (dy 0).hasDerivWithinAt (s := Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at d
    have neg : gg 0 (-1) 0 0 (P 0).1 (P 0).2 < 0 := by
      rw [P0]; simp only [gg]; have := pow_pos hX 3; nlinarith
    obtain ⟨t, h1, h2⟩ := ((d.eventually (gt_mem_nhds neg)).and self_mem_nhdsWithin).exists
    have h2 : 0 < t := h2
    rw [slope_def_field, sub_zero, P0, sub_zero] at h1
    exact ⟨t, h2, by simpa [h2.not_gt, h2] using (div_neg_iff.1 h1)⟩
  set e₀ := mu (P t₀).1 * (P t₀).2 ^ 2 with he
  have e0 : 0 < e₀ := mul_pos (mu_pos _) (by have := hy.ne; positivity)
  -- `μ y²` grows while `x ≥ 0` decreases
  have grow : ∀ t, 0 ≤ (P t).1 → (P t).1 ≤ (P t₀).1 → e₀ ≤ mu (P t).1 * (P t).2 ^ 2 := fun t h1 h2 => by
    have a1 := en t; have a2 := en t₀
    unfold En at a1 a2
    have h3 : (P t).1 ^ 2 ≤ (P t₀).1 ^ 2 := pow_le_pow_left₀ h1 h2 2
    have h4 : (1 + (P t₀).1 ^ 2) * mu (P t₀).1 ≤ (1 + (P t).1 ^ 2) * mu (P t).1 := by
      have := rad_nonneg h3
      have m := mu_mul (P t).1
      have m0 := mu_pos (P t).1
      have : 0 ≤ mu (P t).1 * (1 + (P t).1 ^ 2 - CC (P t₀).1 * Real.exp ((P t).1 ^ 2)) := mul_nonneg m0.le this
      have e : CC (P t₀).1 = (1 + (P t₀).1 ^ 2) * mu (P t₀).1 := rfl
      rw [← e]
      linear_combination this - CC (P t₀).1 * m
    rw [he]; linarith
  have neg : ∀ t, t₀ ≤ t → (P t).2 < 0 := by
    intro t ht
    by_contra hcon
    have hcomp : IsCompact (Icc t₀ t ∩ (fun t => (P t).2) ⁻¹' Ici 0) :=
      isCompact_Icc.inter_right (isClosed_Ici.preimage cy)
    obtain ⟨s, ⟨hs, hs'⟩, hmin⟩ := hcomp.exists_isLeast ⟨t, ⟨ht, le_rfl⟩, not_lt.1 hcon⟩
    have hs' : 0 ≤ (P s).2 := hs'
    have lt : ∀ r ∈ Ico t₀ s, (P r).2 < 0 := fun r hr => by
      by_contra hr'
      exact absurd (hmin ⟨⟨hr.1, hr.2.le.trans hs.2⟩, not_lt.1 hr'⟩) (not_le.2 hr.2)
    have s0 : t₀ < s := lt_of_le_of_ne hs.1 fun e => by rw [← e] at hs'; linarith
    have le : (P s).2 ≤ 0 := le_of_tendsto (cy.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s))) (by
      filter_upwards [Ioo_mem_nhdsLT s0] with r hr using (lt r ⟨hr.1.le, hr.2⟩).le)
    have an := strictAnti_of (fun r _ => dx r) fun r (hr : r ∈ Ioo t₀ s) => lt r ⟨hr.1.le, hr.2⟩
    have := grow s (hc s (t00.trans s0)) (an ⟨le_rfl, s0.le⟩ ⟨s0.le, le_rfl⟩ s0).le
    rw [le_antisymm le hs'] at this
    simp at this; linarith
  have q0 : 0 < √e₀ := Real.sqrt_pos.2 e0
  have speed : ∀ t, t₀ ≤ t → (P t).2 ≤ -√e₀ := fun t ht => by
    have an := strictAnti_of (a := t₀) (b := t) (fun r _ => dx r) fun r hr => neg r hr.1.le
    have g := grow t (hc t (t00.trans_le ht)) (an.antitoneOn ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
    have m1 : mu (P t).1 ≤ 1 := by unfold mu; exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (P t).1])
    have : e₀ ≤ (P t).2 ^ 2 := g.trans (mul_le_of_le_one_left (sq_nonneg _) m1)
    have n := neg t ht
    have := Real.sqrt_le_sqrt this
    rw [Real.sqrt_sq_eq_abs, abs_of_neg n] at this
    linarith
  set t := t₀ + ((P t₀).1 + 1) / √e₀ with ht
  have x0 := hc t₀ t00
  have tt : t₀ ≤ t := by rw [ht]; have : 0 ≤ ((P t₀).1 + 1) / √e₀ := by positivity
                         linarith
  have := image_le_of_deriv_right_le_deriv_boundary (f := fun t => (P t).1) (f' := fun t => (P t).2)
    (B := fun s => (P t₀).1 - √e₀ * (s - t₀)) (B' := fun _ => -√e₀) (a := t₀) (b := t)
    (fun r _ => (dx r).continuousAt.continuousWithinAt) (fun r _ => (dx r).hasDerivWithinAt) (by simp)
    (by fun_prop) (fun r _ => (((hasDerivAt_id r).sub_const t₀).const_mul √e₀ |>.const_sub (P t₀).1
      |>.congr_deriv (by ring)).hasDerivWithinAt) (fun r hr => speed r hr.1) ⟨tt, le_rfl⟩
  simp only [ht, add_sub_cancel_left] at this
  rw [mul_div_cancel₀ _ q0.ne'] at this
  have := hc t (t00.trans_le tt)
  rw [ht] at this
  linarith

/-- Gronwall's estimate for two different fields. -/
theorem gron₂ {W V : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (hK : LipschitzWith K W) {ε : ℝ} (hε : ∀ p, dist (V p) (W p) ≤ ε)
    {P Q : ℝ → ℝ × ℝ} (hP : ∀ t, HasDerivAt P (W (P t)) t) (hQ : ∀ t, HasDerivAt Q (V (Q t)) t) (t : ℝ) :
    dist (Q t) (P t) ≤ (dist (Q 0) (P 0) + ε) * Real.exp ((K + 1) * |t|) := by
  have e0 : 0 ≤ ε := dist_nonneg.trans (hε 0)
  have fwd : ∀ {W V : ℝ × ℝ → ℝ × ℝ} {P Q : ℝ → ℝ × ℝ}, LipschitzWith K W → (∀ p, dist (V p) (W p) ≤ ε) →
      (∀ t, HasDerivAt P (W (P t)) t) → (∀ t, HasDerivAt Q (V (Q t)) t) → ∀ t, 0 ≤ t →
      dist (Q t) (P t) ≤ (dist (Q 0) (P 0) + ε) * Real.exp ((K + 1) * t) := by
    intro W V P Q hK hε hP hQ t ht
    have := dist_le_of_approx_trajectories_ODE (v := fun _ => W) (K := K + 1) (fun _ => hK.weaken (by simp))
      (a := 0) (b := t) (εf := ε) (εg := 0) (f := Q) (g := P)
      (fun s _ => (hQ s).continuousAt.continuousWithinAt) (fun s _ => (hQ s).hasDerivWithinAt) (fun s _ => hε _)
      (fun s _ => (hP s).continuousAt.continuousWithinAt) (fun s _ => (hP s).hasDerivWithinAt)
      (fun s _ => by simp) le_rfl t ⟨ht, le_rfl⟩
    have k1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    rw [gronwallBound_of_K_ne_0 (by push_cast; exact k1.ne'), sub_zero, add_zero] at this
    push_cast at this
    have ex : 1 ≤ Real.exp ((K + 1) * t) := Real.one_le_exp (by positivity)
    have : ε / (K + 1) ≤ ε := div_le_self e0 (by linarith [K.coe_nonneg])
    nlinarith
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; exact fwd hK hε hP hQ t h
  · have r : ∀ {W : ℝ × ℝ → ℝ × ℝ} {P : ℝ → ℝ × ℝ}, (∀ t, HasDerivAt P (W (P t)) t) →
        ∀ s, HasDerivAt (fun s => P (-s)) (-W (P (-s))) s := fun h s =>
      (HasDerivAt.scomp s (h (-s)) (hasDerivAt_neg s)).congr_deriv (by simp)
    have := fwd (W := fun p => -W p) (V := fun p => -V p) (LipschitzWith.of_dist_le_mul fun p q => by
        rw [dist_neg_neg]; exact hK.dist_le_mul p q) (fun p => by rw [dist_neg_neg]; exact hε p) (r hP) (r hQ)
      (-t) (by linarith)
    simpa [abs_of_nonpos h] using this

/-- **Orbits of the perturbed system** from `(X, 0)`, for `(X, f)` close to `(X₀, 0)`. -/
theorem near (k γ : ℝ) {X₀ : ℝ} (hX₀ : 0 < X₀) {P : ℝ → ℝ × ℝ} (P0 : P 0 = (X₀, 0))
    (sol : ∀ t, HasDerivAt P (fld 0 (-1) 0 0 (P t)) t) (bd : ∀ t, ‖P t‖ ≤ X₀ + 1) (S : ℝ) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) : ∀ᶠ q : ℝ × ℝ in 𝓝 (X₀, 0), ∃ (W : ℝ × ℝ → ℝ × ℝ) (K : ℝ≥0) (β : ℝ → ℝ × ℝ),
      LipschitzWith K W ∧ (∀ p, W (-p) = -W p) ∧ (∀ p, ‖p‖ ≤ X₀ + 2 → W p = fc k γ q.2 p) ∧
      (∀ t, HasDerivAt β (W (β t)) t) ∧ β 0 = (q.1, 0) ∧ (∀ t, |t| ≤ S → dist (β t) (P t) ≤ η) ∧
      ∀ t, |t| ≤ S → ‖β t‖ ≤ X₀ + 2 := by
  have M0 : 0 < X₀ + 2 := by linarith
  obtain ⟨W₀, K, e₀, hK, -, hW₀, -⟩ := exists_mod' 0 (-1) 0 0 M0
  have hP : ∀ t, HasDerivAt P (W₀ (P t)) t := fun t => by
    rw [hW₀ _ ((bd t).trans (by linarith))]; exact sol t
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (X₀ + 2)).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => p.2 * (γ - k * p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
  have lim : Tendsto (fun q : ℝ × ℝ => (|q.1 - X₀| + |q.2| * C) * Real.exp ((K + 1) * |S|)) (𝓝 (X₀, 0)) (𝓝 0) := by
    have : Continuous fun q : ℝ × ℝ => (|q.1 - X₀| + |q.2| * C) * Real.exp ((K + 1) * |S|) := by fun_prop
    simpa using this.tendsto (X₀, 0)
  filter_upwards [lim.eventually (gt_mem_nhds hη)] with q hq
  obtain ⟨W, K', e, hK', odd, hW, gl⟩ := exists_mod' (k * q.2) (-1) q.2 (γ * q.2 / 2) M0
  obtain ⟨β, β0, hβ⟩ := gl (q.1, 0)
  have dW : ∀ p, dist (W p) (W₀ p) ≤ |q.2| * C := fun p => by
    rw [e, e₀]
    set c : ℝ × ℝ := (clp (X₀ + 2) p.1, clp (X₀ + 2) p.2) with hc
    have cm : c ∈ Metric.closedBall (0 : ℝ × ℝ) (X₀ + 2) := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (clp_abs M0.le _) (clp_abs M0.le _)
    have hd : fld (k * q.2) (-1) q.2 (γ * q.2 / 2) c - fld 0 (-1) 0 0 c =
        (0, q.2 * (c.2 * (γ - k * c.1 ^ 2 + c.2 ^ 2))) := by
      ext <;> simp only [fld, gg, Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [dist_eq_norm, hd, Prod.norm_def]
    simp only [norm_zero, norm_mul]
    refine max_le (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hC c cm))) ?_
    have := hC c cm
    simp only [norm_mul] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have C0 : 0 ≤ |q.2| * C := dist_nonneg.trans (dW 0)
  have close : ∀ t, |t| ≤ S → dist (β t) (P t) ≤ η := fun t ht => by
    refine (gron₂ hK dW hP hβ t).trans (le_trans ?_ hq.le)
    have : dist (β 0) (P 0) = |q.1 - X₀| := by rw [β0, P0, Prod.dist_eq]; simp [Real.dist_eq]
    rw [this]
    have : |t| ≤ |S| := ht.trans (le_abs_self S)
    gcongr
  refine ⟨W, K', β, hK', odd, hW, hβ, β0, close, fun t ht => ?_⟩
  have h1 := close t ht
  have h2 := norm_le_norm_add_norm_sub' (β t) (P t)
  rw [← dist_eq_norm] at h2
  linarith [bd t]

end Gasull3.Centre
