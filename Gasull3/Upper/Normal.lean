module

public import Gasull3.Upper.Half
public import Gasull3.Defs

/-! # Change of variables from Gasull's family to `x' = y` -/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- Linear conjugacy carries periodic orbits to periodic orbits. -/
theorem orbit_image {V W : ℝ × ℝ → ℝ × ℝ} (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (hL : ∀ p, W (L p) = L (V p))
    {O : Set (ℝ × ℝ)} (h : IsPeriodicOrbit V O) : IsPeriodicOrbit W (L '' O) := by
  obtain ⟨P, τ, h1, h2, h3, ⟨s, t, h4⟩, rfl⟩ := h
  refine ⟨fun t => L (P t), τ, h1, fun t => ?_, fun t => by simp only [h3 t],
    ⟨s, t, fun e => h4 (L.injective e)⟩, ?_⟩
  · rw [hL]; exact L.hasFDerivAt.comp_hasDerivAt t (h2 t)
  · rw [← range_comp]; rfl

/-- Linear conjugacy carries limit cycles to limit cycles. -/
theorem limitCycle_image {V W : ℝ × ℝ → ℝ × ℝ} (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hL : ∀ p, W (L p) = L (V p)) {O : Set (ℝ × ℝ)} (h : IsLimitCycle V O) :
    IsLimitCycle W (L '' O) := by
  obtain ⟨h1, U, hU, hOU, iso⟩ := h
  have hL' : ∀ p, V (L.symm p) = L.symm (W p) := fun p => by
    apply L.injective; rw [← hL]; simp
  refine ⟨orbit_image L hL h1, L '' U, L.toHomeomorph.isOpenMap U hU, image_mono hOU, ?_⟩
  intro O' h' hU'
  have := iso _ (orbit_image L.symm hL' h') (by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hU' hp
    simpa using hq)
  rw [← this, ← image_comp]
  simp

theorem limitCycles_conj {V W : ℝ × ℝ → ℝ × ℝ} (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hL : ∀ p, W (L p) = L (V p)) :
    {O | IsLimitCycle V O}.encard ≤ {O | IsLimitCycle W O}.encard :=
  encard_le_encard_of_injOn (f := fun O => L '' O) (fun _ h => limitCycle_image L hL h)
    (image_injective.2 L.injective).injOn

/-- The map `(x, y) ↦ (l x, l (a x + b y))`. -/
noncomputable def chg (a b l : ℝ) (hb : b ≠ 0) (hl : l ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (l * p.1, l * (a * p.1 + b * p.2))
      invFun := fun q => (q.1 / l, (q.2 - a * q.1) / (l * b))
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring
      left_inv := fun p => by ext <;> simp <;> field_simp; ring
      right_inv := fun q => by ext <;> simp <;> field_simp; ring }

/-- Minus the coefficient of `x³` after the change of variables. -/
noncomputable def kap (a b c d e f : ℝ) : ℝ := (a ^ 3 * f - a ^ 2 * b * e + a * b ^ 2 * d - b ^ 3 * c) / b ^ 2

/-- Gasull's family with `b ≠ 0` and `kap > 0` is linearly conjugate to its normal form. -/
theorem family_conj {a b c d e f : ℝ} (hb : b ≠ 0) (hk : 0 < kap a b c d e f) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ p, fld (-(d - 2 * a * e / b + 3 * a ^ 2 * f / b ^ 2) / kap a b c d e f)
      (-(e / b - 3 * a * f / b ^ 2) / kap a b c d e f) (f / b ^ 2 / kap a b c d e f) (a / 2) (L p) =
      L (Gasull3.family a b c d e f p) := by
  set k := kap a b c d e f with hkdef
  have hl : 0 < √k := Real.sqrt_pos.2 hk
  have hl2 : √k ^ 2 = k := Real.sq_sqrt hk.le
  refine ⟨chg a b √k hb hl.ne', fun p => ?_⟩
  obtain ⟨x, y⟩ := p
  set l := √k
  have hk' : l ^ 2 * b ^ 2 = a ^ 3 * f - a ^ 2 * b * e + a * b ^ 2 * d - b ^ 3 * c := by
    rw [hl2, hkdef, kap]; field_simp
  have alg : ∀ m : ℝ, 0 < m → m ^ 2 = k → fld (-(d - 2 * a * e / b + 3 * a ^ 2 * f / b ^ 2) / k)
      (-(e / b - 3 * a * f / b ^ 2) / k) (f / b ^ 2 / k) (a / 2) (m * x, m * (a * x + b * y)) =
      (m * (Gasull3.family a b c d e f (x, y)).1, m * (a * (Gasull3.family a b c d e f (x, y)).1 +
        b * (Gasull3.family a b c d e f (x, y)).2)) := by
    intro m hm hm2
    have hk2 : m ^ 2 * b ^ 2 = a ^ 3 * f - a ^ 2 * b * e + a * b ^ 2 * d - b ^ 3 * c := by
      rw [hm2, ← hl2]; exact hk'
    clear_value k
    subst hm2
    simp only [Gasull3.family, fld, gg, Prod.mk.injEq, true_and]
    field_simp
    linear_combination (-(x ^ 3) : ℝ) * hk2
  exact alg _ hl hl2

/-- Gasull's family with `b ≠ 0` and `kap > 0` has at most as many limit cycles as its normal form. -/
theorem family_le_normal {a b c d e f : ℝ} (hb : b ≠ 0) (hk : 0 < kap a b c d e f) :
    {O | IsLimitCycle (Gasull3.family a b c d e f) O}.encard ≤
    {O | IsLimitCycle (fld (-(d - 2 * a * e / b + 3 * a ^ 2 * f / b ^ 2) / kap a b c d e f)
      (-(e / b - 3 * a * f / b ^ 2) / kap a b c d e f) (f / b ^ 2 / kap a b c d e f) (a / 2)) O}.encard := by
  obtain ⟨L, hL⟩ := family_conj hb hk
  exact limitCycles_conj L hL

/-! ### The cases without periodic orbits -/

/-- First and second derivative at a maximum. -/
theorem max_second {u v : ℝ → ℝ} {w t₀ : ℝ} (hu : ∀ t, HasDerivAt u (v t) t) (hv : HasDerivAt v w t₀)
    (hm : ∀ t, u t ≤ u t₀) : v t₀ = 0 ∧ w ≤ 0 := by
  have v0 : v t₀ = 0 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hm) (hu t₀)
  refine ⟨v0, not_lt.1 fun hpos => ?_⟩
  have hs := hv.hasDerivWithinAt (s := Ioi t₀)
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hs
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hs.eventually (lt_mem_nhds hpos))
  have hb : t₀ < b := hb
  have mono : StrictMonoOn u (Icc t₀ b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hu t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have h2 : 0 < slope v t₀ t := hb' ht
    rw [slope_def_field, v0, sub_zero] at h2
    rw [(hu t).deriv]
    exact (div_pos_iff_of_pos_right (sub_pos.2 ht.1)).1 h2
  exact absurd (hm b) (not_le.2 (mono ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb))

/-- A nonconstant periodic solution of a `C¹` field meets no equilibrium. -/
theorem no_equil {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V) {P : ℝ → ℝ × ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hP : IsSolution V P) (per : Function.Periodic P τ) (nc : ∃ s t, P s ≠ P t) (t : ℝ) :
    V (P t) ≠ 0 := by
  intro h0
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (hP t).continuousAt
  have hc : IsCompact (range P) := by rw [← per.image_Icc hτ 0]; exact isCompact_Icc.image cP
  obtain ⟨M, hM⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ := (hV.contDiffOn (s := Metric.closedBall 0 M)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have := ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => Metric.closedBall 0 M) (K := K)
    (fun _ => hK) (f := P) (g := fun _ => P t) (t₀ := t) (fun s => ⟨hP s, hM (mem_range_self s)⟩)
    (fun s => ⟨by rw [h0]; exact hasDerivAt_const _ _, hM (mem_range_self t)⟩) rfl
  obtain ⟨s, u, e⟩ := nc
  exact e (by rw [this])

lemma exists_max_of_periodic {u : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hc : Continuous u)
    (hp : Function.Periodic u τ) : ∃ t₀, ∀ t, u t ≤ u t₀ := by
  obtain ⟨t₀, _, hm⟩ := isCompact_Icc.exists_isMaxOn (s := Icc 0 τ) ⟨0, le_rfl, hτ.le⟩ hc.continuousOn
  refine ⟨t₀, fun t => ?_⟩
  obtain ⟨s, hs, e⟩ := hp.exists_mem_Ico₀ hτ t
  rw [e]; exact hm ⟨hs.1, hs.2.le⟩

/-- **No periodic orbits** if `b = 0` or `kap ≤ 0`. -/
theorem no_orbit {a b c d e f : ℝ} (h : b = 0 ∨ kap a b c d e f ≤ 0) (O : Set (ℝ × ℝ)) :
    ¬ IsPeriodicOrbit (Gasull3.family a b c d e f) O := by
  rintro ⟨P, τ, hτ, hP, per, nc, _⟩
  have hV : ContDiff ℝ 1 (Gasull3.family a b c d e f) := by unfold Gasull3.family; fun_prop
  have ne := no_equil hV hτ hP per nc
  have dx1 : ∀ t, HasDerivAt (fun t => (P t).1) (a * (P t).1 + b * (P t).2) t := fun t => (hP t).fst
  have dy1 : ∀ t, HasDerivAt (fun t => (P t).2) (c * (P t).1 ^ 3 + d * (P t).1 ^ 2 * (P t).2 +
    e * (P t).1 * (P t).2 ^ 2 + f * (P t).2 ^ 3) t := fun t => (hP t).snd
  have cx : Continuous fun t => (P t).1 := continuous_iff_continuousAt.2 fun t => (dx1 t).continuousAt
  have cy : Continuous fun t => (P t).2 := continuous_iff_continuousAt.2 fun t => (dy1 t).continuousAt
  have px : Function.Periodic (fun t => (P t).1) τ := fun t => by simp only [per t]
  have py : Function.Periodic (fun t => (P t).2) τ := fun t => by simp only [per t]
  obtain ⟨t₀, hm⟩ := exists_max_of_periodic hτ cx px
  obtain ⟨t₁, hn⟩ := exists_max_of_periodic hτ cx.neg (fun t => by simp only [Pi.neg_apply, px t])
  by_cases hb : b = 0
  · subst hb
    -- `x' = 0` everywhere
    have x0 : ∀ t, a * (P t).1 = 0 := by
      have e1 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hm) (dx1 t₀)
      have e2 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hn) (dx1 t₁).neg
      simp only [zero_mul, add_zero, neg_eq_zero] at e1 e2
      intro t
      rcases mul_eq_zero.1 e1 with k | k
      · rw [k, zero_mul]
      rcases mul_eq_zero.1 e2 with k' | k'
      · rw [k', zero_mul]
      have h1 := hm t
      have h2 := hn t
      simp only [Pi.neg_apply] at h2
      rw [show (P t).1 = 0 by linarith, mul_zero]
    obtain ⟨t₂, hy⟩ := exists_max_of_periodic hτ cy py
    have e3 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hy) (dy1 t₂)
    exact ne t₂ (Prod.ext (by simp only [Gasull3.family, zero_mul, add_zero]; exact x0 t₂) e3)
  have hk := h.resolve_left hb
  set k := kap a b c d e f with hkd
  have hk' : k * b ^ 2 = a ^ 3 * f - a ^ 2 * b * e + a * b ^ 2 * d - b ^ 3 * c := by
    rw [hkd, kap]; field_simp
  have b2 : 0 < b ^ 2 := by positivity
  -- where `x' = 0`, `x'' = -k x³`
  have sec : ∀ t, a * (P t).1 + b * (P t).2 = 0 →
      a * (a * (P t).1 + b * (P t).2) + b * (c * (P t).1 ^ 3 + d * (P t).1 ^ 2 * (P t).2 +
        e * (P t).1 * (P t).2 ^ 2 + f * (P t).2 ^ 3) = -k * (P t).1 ^ 3 := by
    intro t ht
    have hy : (P t).2 = -(a * (P t).1) / b := by field_simp; linarith
    rw [ht, hy]
    have : k = (a ^ 3 * f - a ^ 2 * b * e + a * b ^ 2 * d - b ^ 3 * c) / b ^ 2 := hkd
    rw [this]; field_simp; ring
  have dv : ∀ t, HasDerivAt (fun t => a * (P t).1 + b * (P t).2) _ t := fun t =>
    ((dx1 t).const_mul a).add ((dy1 t).const_mul b)
  obtain ⟨v0, w0⟩ := max_second dx1 (dv t₀) hm
  obtain ⟨v1, w1⟩ := max_second (fun t => (dx1 t).neg) (dv t₁).neg hn
  simp only [neg_eq_zero] at v1
  have v1' : a * (P t₁).1 + b * (P t₁).2 = 0 := by simpa using v1
  rw [sec t₀ v0] at w0
  rw [sec t₁ v1'] at w1
  -- `x''≠0` would be needed if `x = 0` or `k = 0`
  have van : ∀ t, a * (P t).1 + b * (P t).2 = 0 → k * (P t).1 ^ 3 = 0 → False := fun t h1 h2 => by
    refine ne t (Prod.ext h1 ?_)
    have h3 := sec t h1
    rw [h1, mul_zero, zero_add, neg_mul, h2, neg_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left hb
  have kn : k < 0 := lt_of_le_of_ne hk fun h0 => van t₀ v0 (by rw [h0, zero_mul])
  have p0 : (P t₀).1 ≤ 0 := by
    by_contra hc
    have := pow_pos (not_le.1 hc) 3
    nlinarith
  have p1 : 0 ≤ (P t₁).1 := by
    by_contra hc
    have : 0 < (-(P t₁).1) ^ 3 := pow_pos (by linarith) 3
    nlinarith
  have := hm t₁
  have hz : (P t₁).1 = 0 := le_antisymm (this.trans p0) p1
  exact van t₁ v1' (by rw [hz]; ring)

end Gasull3.Upper
