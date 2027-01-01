module

public import Gasull3.Upper.Floquet

/-!
# Lemma 2.1

`R₊ ∂_X R₊ = X³ exp(J₊)` and `R₋ ∂_X R₋ = X³ exp(-J₋)`, where `(0, -R₊)`, `(0, R₋)` are the first points on `x = 0` of
the forward and the backward orbit of `(X, 0)`, and `J_±` are the integrals of the divergence up to these points.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Gasull3.Upper

variable {D B f A : ℝ}

/-- The forward orbit of `(X, 0)` first meets `x = 0` at `(0, -ρ)`, and `J` is the integral of the divergence. -/
def HitF (D B f A X ρ J : ℝ) : Prop := 0 < X ∧ ∃ (P : ℝ → ℝ × ℝ) (ts t₁ : ℝ), Continuous P ∧ 0 < t₁ ∧ t₁ < ts ∧
  (∀ t ∈ Icc 0 ts, HasDerivAt P (fld D B f A (P t)) t) ∧ P 0 = (X, 0) ∧ P t₁ = (0, -ρ) ∧ (P ts).1 < 0 ∧
  (∀ t ∈ Ico 0 t₁, 0 < (P t).1) ∧ J = ∫ t in (0 : ℝ)..t₁, Sd D B f A (P t).1 (P t).2

/-- The backward orbit of `(X, 0)` first meets `x = 0` at `(0, ρ)`, and `J` is the integral of the divergence. -/
def HitB (D B f A X ρ J : ℝ) : Prop := 0 < X ∧ ∃ (P : ℝ → ℝ × ℝ) (ts t₁ : ℝ), Continuous P ∧ 0 < t₁ ∧ t₁ < ts ∧
  (∀ t ∈ Icc (-ts) 0, HasDerivAt P (fld D B f A (P t)) t) ∧ P 0 = (X, 0) ∧ P (-t₁) = (0, ρ) ∧ (P (-ts)).1 < 0 ∧
  (∀ t ∈ Ioc (-t₁) 0, 0 < (P t).1) ∧ J = ∫ t in (-t₁)..0, Sd D B f A (P t).1 (P t).2

/-- The value of the chart at the tip: `V² · 2(T - t) → 1`. -/
lemma tip_sq {ς : ℝ} {I : Set ℝ} {V R : ℝ × ℝ → ℝ} {T : ℝ} (b : Branch ς D B f A I V) (hT : T ∈ I)
    (hR : TipChart V R T) : R (0, T) ^ 2 = 1 / 2 := by
  have T0 := b.I_pos T hT
  set G : ℝ → ℝ := fun s => s * dx R (s, T) - R (s, T) + 2 * (R (s, T) ^ 3 + bet B (T - s ^ 2) * R (s, T) * s ^ 2 +
    ς * (f * s ^ 3 - LL D A (T - s ^ 2) * R (s, T) ^ 2 * s)) with hG
  have line : ContinuousAt (fun s : ℝ => ((s, T) : ℝ × ℝ)) 0 := by fun_prop
  have cR : ContinuousAt (fun s : ℝ => R (s, T)) 0 := ContinuousAt.comp (g := R) hR.1.continuousAt line
  have cd : ContinuousAt (fun s : ℝ => dx R (s, T)) 0 := ContinuousAt.comp (g := dx R) hR.1.dx.continuousAt line
  have cb : ContinuousAt (fun s : ℝ => bet B (T - s ^ 2)) 0 := by
    unfold bet; exact continuousAt_const.add (continuousAt_const.div (by fun_prop) (by simp; exact T0.ne'))
  have cL : ContinuousAt (fun s : ℝ => LL D A (T - s ^ 2)) 0 := by
    unfold LL; exact continuousAt_const.sub (continuousAt_const.div (by fun_prop) (by simp; exact T0.ne'))
  have cG : ContinuousAt G 0 := by
    have ci : ContinuousAt (fun s : ℝ => s) 0 := continuousAt_id
    exact ((ci.mul cd).sub cR).add (continuousAt_const.mul (((cR.pow 3).add ((cb.mul cR).mul (ci.pow 2))).add
      (continuousAt_const.mul ((continuousAt_const.mul (ci.pow 3)).sub ((cL.mul (cR.pow 2)).mul ci)))))
  have z : ∀ᶠ s in 𝓝[>] (0 : ℝ), G s = 0 := by
    have hev := (line.eventually (hR.2.2.eventually_nhds)).and (line.eventually hR.1.ev)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (Real.sqrt_pos.2 T0)] with s ⟨h1, h2⟩ s0 hs
    have s0 : 0 < s := s0
    have hs2 : s ^ 2 < T := (Real.lt_sqrt s0.le).1 hs.2
    have mem : T - s ^ 2 ∈ Ioo 0 T := ⟨by linarith, by nlinarith⟩
    have hv := h1.self_of_nhds s0
    simp only at hv
    have d1 : HasDerivAt (fun r : ℝ => V (T - r ^ 2, T)) _ s :=
      HasDerivAt.comp s (h₂ := fun t => V (t, T)) (b.ode' hT mem) (((hasDerivAt_pow 2 s).const_sub T))
    have d2 : HasDerivAt (fun r : ℝ => R (r, T) / r) _ s := (hasDerivAt_x (p := (s, T)) h2.diff).div (hasDerivAt_id s) s0.ne'
    have ev : (fun r : ℝ => V (T - r ^ 2, T)) =ᶠ[𝓝 s] fun r => R (r, T) / r := by
      have c : ContinuousAt (fun r : ℝ => ((r, T) : ℝ × ℝ)) s := by fun_prop
      filter_upwards [c.eventually h1, lt_mem_nhds s0] with r hr r0 using hr r0
    have e := d1.unique (d2.congr_of_eventuallyEq ev)
    rw [hv] at e
    simp only at e
    push_cast at e
    simp only [hG]
    field_simp at e
    generalize bet B (T - s ^ 2) = β at *
    generalize LL D A (T - s ^ 2) = L at *
    linear_combination -e
  have l := tendsto_nhds_unique (cG.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (z.mono fun s hs => hs.symm))
  have r0 := hR.2.1
  simp only [hG] at l
  have : R (0, T) * (2 * R (0, T) ^ 2 - 1) = 0 := by linear_combination l
  linarith [(mul_eq_zero.1 this).resolve_left r0.ne']

/-- The chart at `x = 0`, with its relation to all solutions. -/
lemma zero_chart' {ς : ℝ} {T₀ δ : ℝ} {R : ℝ × ℝ → ℝ} (H : Box ς D B f A T₀ δ R) (h : T₀ ∈ arcs ς D B f A) :
    ∃ Z, ZeroChart (VV ς D B f A) Z T₀ ∧ ∀ᶠ T in 𝓝 T₀, ∀ z, Sol ς D B f A T z → z 0 = Z (0, T) := by
  have hX : (0 : ℝ) ∈ Ico 0 √(2 * T₀) := ⟨le_rfl, Real.sqrt_pos.2 (by linarith [h.1])⟩
  obtain ⟨_, Z, sZ, Z0, hZ⟩ := arc_local H (zz_sol h.2) hX
  refine ⟨Z, ⟨sZ, by rw [Z0]; exact (zz_sol h.2).pos _ hX, ?_⟩, ?_⟩
  · filter_upwards [hZ, (continuous_snd.tendsto ((0, T₀) : ℝ × ℝ)).eventually (arcs_nhds H h)] with p h1 h2 hp
    simp only [VV]
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq hp.le, h1 hp.le _ (zz_sol h2.2)]
  · have c : ContinuousAt (fun T : ℝ => ((0, T) : ℝ × ℝ)) T₀ := by fun_prop
    exact (c.eventually hZ).mono fun T h z hz => h le_rfl z hz

/-- **Lemma 2.1**, forward orbit: near an `X₀` whose orbit reaches `x = 0` the distance `R₊(X)` of the hitting
point is a function `r` of `X`, and `R₊ ∂_X R₊ = X³ exp(J₊)`. -/
theorem var_forward {X₀ ρ J : ℝ} (h : HitF D B f A X₀ ρ J) : 0 < ρ ∧ ∃ r : ℝ → ℝ,
    (∀ X ρ' J', HitF D B f A X ρ' J' → r X = ρ') ∧ ∃ r', HasDerivAt r r' X₀ ∧ ρ * r' = X₀ ^ 3 * Real.exp J := by
  have key : ∀ {X ρ J : ℝ}, HitF D B f A X ρ J → ∃ z, Sol 1 D B f A (X ^ 2 / 2) z ∧ ρ = 1 / z 0 ∧
      ∃ (P : ℝ → ℝ × ℝ) (t₁ : ℝ), Continuous P ∧ 0 < t₁ ∧ (∀ t ∈ Icc 0 t₁, HasDerivAt P (fld D B f A (P t)) t) ∧
        P 0 = (X, 0) ∧ (P t₁).1 = 0 ∧ (∀ t ∈ Ioc 0 t₁, (P t).2 < 0) ∧ (∀ t ∈ Ico 0 t₁, 0 < (P t).1) ∧
        (∀ t ∈ Ioc 0 t₁, z (P t).1 = -(1 / (P t).2)) ∧ J = ∫ t in (0 : ℝ)..t₁, Sd D B f A (P t).1 (P t).2 := by
    rintro X ρ J ⟨hX, P, ts, t₁, cP, t0, t1, sol, P0, P1, neg, xp, hJ⟩
    obtain ⟨t₂, h2, z, hz, z1, yn, xp', zy⟩ := half_arc' (t0.trans t1) sol P0 hX neg
    have e : t₂ = t₁ := by
      rcases lt_trichotomy t₂ t₁ with k | k | k
      · have := xp t₂ ⟨h2.1.le, k⟩; rw [z1] at this; exact absurd this (lt_irrefl _)
      · exact k
      · have := xp' t₁ ⟨t0.le, k⟩; rw [P1] at this; exact absurd this (lt_irrefl _)
    subst e
    refine ⟨z, hz, ?_, P, t₂, cP, t0, fun t ht => sol t ⟨ht.1, ht.2.trans t1.le⟩, P0, by rw [P1], yn, xp, zy, hJ⟩
    rw [P1] at z1
    simpa using congrArg Prod.snd z1
  obtain ⟨z, hz, hρ, P, t₁, cP, t0, sol, P0, P1, yn, xp, zy, hJ⟩ := key h
  have hX := h.1
  set T := X₀ ^ 2 / 2 with hTd
  have T0 : 0 < T := by positivity
  have hT : T ∈ arcs 1 D B f A := ⟨T0, z, hz⟩
  have b : Branch 1 D B f A (arcs 1 D B f A) (VV 1 D B f A) :=
    { I_open := arcs_open (Or.inl rfl)
      I_pos := fun T hT => hT.1
      sm := fun T hT t ht => by obtain ⟨R, δ, _, H, _⟩ := exists_box D B f A hT.1; exact VV_sm H hT ht
      pos := fun T hT t ht => VV_pos hT ht
      ode := fun T hT t ht => by
        obtain ⟨R, δ, _, H, _⟩ := exists_box D B f A hT.1
        exact (hasDerivAt_x (p := (t, T)) (VV_sm H hT ht).diff).unique (VV_ode hT ht) }
  obtain ⟨R, δ, sR, H, -⟩ := exists_box D B f A T0
  have hR : TipChart (VV 1 D B f A) R T := by
    refine ⟨sR, H.R_pos, ?_⟩
    filter_upwards [VV_tip H hT] with p hp h0
    rw [hp h0, one_mul]
  obtain ⟨Z, hZ, hZ'⟩ := zero_chart' H hT
  have r0 : (0 : ℝ) ∈ Ico 0 √(2 * T) := ⟨le_rfl, Real.sqrt_pos.2 (by linarith)⟩
  have sX : √(2 * T) = X₀ := by rw [hTd, mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq hX.le]
  have E := arc_exp (Or.inl rfl) b hT hR hZ (x := fun t => (P t).1) (y := fun t => (P t).2) t0 (fun t ht => (sol t ht).fst) cP.snd cP.fst (by rw [P0, sX]) P1 yn xp hz zy
  simp only [one_mul] at E
  rw [← hJ, tip_sq b hT hR] at E
  have Z0 := hZ.2.1
  have zZ : z 0 = Z (0, T) := hZ'.self_of_nhds z hz
  rw [zZ] at hρ
  refine ⟨by rw [hρ]; positivity, fun X => 1 / zz 1 D B f A (X ^ 2 / 2) 0, fun X ρ' J' h' => ?_,
    -(X₀ * dy Z (0, T)) / Z (0, T) ^ 2, ?_, ?_⟩
  · obtain ⟨w, hw, hρ', -⟩ := key h'
    have : 0 < X ^ 2 / 2 := by have := h'.1; positivity
    show 1 / zz 1 D B f A (X ^ 2 / 2) 0 = ρ'
    rw [hρ', sol_unique_all (Or.inl rfl) this (zz_sol ⟨w, hw⟩) hw ⟨le_rfl, Real.sqrt_pos.2 (by linarith)⟩]
  · have c : ContinuousAt (fun X : ℝ => X ^ 2 / 2) X₀ := by fun_prop
    have d1 : HasDerivAt (fun X : ℝ => X ^ 2 / 2) X₀ X₀ :=
      ((hasDerivAt_pow 2 X₀).div_const 2).congr_deriv (by push_cast; ring)
    have d2 : HasDerivAt (fun X : ℝ => Z (0, X ^ 2 / 2)) (dy Z (0, T) * X₀) X₀ :=
      HasDerivAt.comp X₀ (h₂ := fun T => Z (0, T)) (hasDerivAt_y (p := (0, T)) hZ.1.diff) d1
    have d3 : HasDerivAt (fun X : ℝ => (Z (0, X ^ 2 / 2))⁻¹) _ X₀ := d2.inv Z0.ne'
    refine (d3.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [c.eventually hZ', c.eventually ((arcs_open (Or.inl rfl)).mem_nhds hT)] with X h1 h2
    rw [h1 _ (zz_sol h2.2), one_div]
  · rw [E, hρ, show X₀ ^ 3 = X₀ * (2 * T) by rw [hTd]; ring]
    field_simp

lemma HitB.rev {X ρ J : ℝ} (h : HitB D B f A X ρ J) : HitF (-D) B (-f) (-A) X ρ (-J) := by
  obtain ⟨hX, P, ts, t₁, cP, t0, t1, sol, P0, P1, neg, xp, hJ⟩ := h
  refine ⟨hX, fun t => ((P (-t)).1, -(P (-t)).2), ts, t₁, by fun_prop, t0, t1, fun t ht =>
    sol_rev (sol (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩), by simp [P0], by simp [P1], neg,
    fun t ht => xp (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  have e := intervalIntegral.integral_comp_neg (a := 0) (b := t₁) fun t => Sd D B f A (P t).1 (P t).2
  rw [neg_zero] at e
  rw [hJ, ← e, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Sd]; ring

/-- **Lemma 2.1**, backward orbit: `R₋ ∂_X R₋ = X³ exp(-J₋)`. -/
theorem var_backward {X₀ ρ J : ℝ} (h : HitB D B f A X₀ ρ J) : 0 < ρ ∧ ∃ r : ℝ → ℝ,
    (∀ X ρ' J', HitB D B f A X ρ' J' → r X = ρ') ∧ ∃ r', HasDerivAt r r' X₀ ∧ ρ * r' = X₀ ^ 3 * Real.exp (-J) := by
  obtain ⟨h0, r, h1, r', h2, h3⟩ := var_forward h.rev
  exact ⟨h0, r, fun X ρ' J' h' => h1 X ρ' (-J') h'.rev, r', h2, h3⟩

end Gasull3.Upper
