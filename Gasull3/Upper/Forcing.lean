module

public import Gasull3.Upper.Pattern

/-!
# The forcing term `g` has one or three sign changes

`g = f + β L / 3 - 2 L³ / 27 - L' / 3` with `L = D - A / t`, `β = B + 1 / (2t)` is a cubic
polynomial in `1 / t`. For `A > 0` and `g₀ < 0` it changes sign once or three times.
-/

@[expose] public section

open Set

namespace Gasull3.Upper

/-- The forcing term. -/
noncomputable def forcing (D B f A t : ℝ) : ℝ :=
  f + (B + 1 / (2 * t)) * (D - A / t) / 3 - 2 * (D - A / t) ^ 3 / 27 - A / t ^ 2 / 3

/-- Its limit as `t → ∞`. -/
noncomputable def g₀ (D B f : ℝ) : ℝ := f + B * D / 3 - 2 * D ^ 3 / 27

lemma forcing_eq (D B f A : ℝ) {t : ℝ} (ht : t ≠ 0) :
    forcing D B f A t = g₀ D B f + (D / 6 - B * A / 3 + 2 * D ^ 2 * A / 9) * (1 / t) +
      (-A / 2 - 2 * D * A ^ 2 / 9) * (1 / t) ^ 2 + 2 * A ^ 3 / 27 * (1 / t) ^ 3 := by
  unfold forcing g₀; field_simp; ring

/-- For the shape with roots `r, -s, -1`. -/
lemma g₀_shape (r s : ℝ) :
    27 * g₀ (1 + s - r) (-(r * s + r - s)) (r * s) = (r - s + 2) * (r + 2 * s - 1) * (2 * r + s + 1) := by
  unfold g₀; ring

/-- One sign change or three. -/
def GAlt (g : ℝ → ℝ) : Prop := (∃ t₁, GSign1 g t₁) ∨ ∃ t₁ s t₂, GSign3 g t₁ s t₂

lemma finZeros_of_roots {g : ℝ → ℝ} (S : Finset ℝ) (h : ∀ t, 0 < t → g t = 0 → 1 / t ∈ S) :
    FinZeros g := by
  refine (S.finite_toSet.image fun w => 1 / w).subset ?_
  rintro t ⟨ht, h0⟩
  exact ⟨1 / t, h t ht h0, by simp⟩

lemma inv_cmp {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    (t < 1 / w ↔ w < 1 / t) ∧ (1 / w < t ↔ 1 / t < w) := by
  constructor
  · rw [lt_div_iff₀ hw, lt_div_iff₀ ht, mul_comm]
  · rw [div_lt_iff₀ hw, div_lt_iff₀ ht, mul_comm]

/-- Three positive roots, in order. -/
lemma alt_of_three {g : ℝ → ℝ} {K a b c : ℝ} (hK : 0 < K) (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hg : ∀ t, 0 < t → g t = K * ((1 / t - a) * (1 / t - b) * (1 / t - c))) : GAlt g := by
  have hb := hc.trans_le hcb
  have ha := hb.trans_le hba
  have hz : FinZeros g := finZeros_of_roots {a, b, c} fun t ht h0 => by
    rw [hg t ht] at h0
    have := (mul_eq_zero.1 h0).resolve_left hK.ne'
    simp only [mul_eq_zero, sub_eq_zero] at this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rcases hcb.eq_or_lt with rfl | hcb'
  · -- the two smaller roots coincide
    refine Or.inl ⟨1 / a, by positivity, hz, fun t ht => ?_, fun t ht => ?_⟩
    · have := (inv_cmp ha ht.1).1.1 ht.2
      rw [hg t ht.1, mul_assoc]
      exact mul_nonneg hK.le (mul_nonneg (by linarith) (mul_self_nonneg _))
    · have ht0 : 0 < t := lt_trans (by positivity) ht
      have := (inv_cmp ha ht0).2.1 ht
      rw [hg t ht0, mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos hK.le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_self_nonneg _))
  rcases hba.eq_or_lt with rfl | hba'
  · refine Or.inl ⟨1 / c, by positivity, hz, fun t ht => ?_, fun t ht => ?_⟩
    · have := (inv_cmp hc ht.1).1.1 ht.2
      rw [hg t ht.1]
      exact mul_nonneg hK.le (mul_nonneg (mul_self_nonneg _) (by linarith))
    · have ht0 : 0 < t := lt_trans (by positivity) ht
      have := (inv_cmp hc ht0).2.1 ht
      rw [hg t ht0]
      exact mul_nonpos_of_nonneg_of_nonpos hK.le
        (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (by linarith))
  refine Or.inr ⟨1 / a, 1 / b, 1 / c, by positivity, one_div_lt_one_div_of_lt hb hba',
    one_div_lt_one_div_of_lt hc hcb', hz, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have := (inv_cmp ha ht.1).1.1 ht.2
    rw [hg t ht.1]
    exact mul_nonneg hK.le (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  · have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have h1 := (inv_cmp ha ht0).2.1 ht.1
    have h2 := (inv_cmp hb ht0).1.1 ht.2
    rw [hg t ht0]
    exact mul_nonpos_of_nonneg_of_nonpos hK.le (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith))
  · have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have h1 := (inv_cmp hb ht0).2.1 ht.1
    have h2 := (inv_cmp hc ht0).1.1 ht.2
    rw [hg t ht0]
    exact mul_nonneg hK.le (mul_nonneg
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith))
  · have ht0 : 0 < t := lt_trans (by positivity) ht
    have h1 := (inv_cmp hc ht0).2.1 ht
    rw [hg t ht0]
    exact mul_nonpos_of_nonneg_of_nonpos hK.le (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith))

/-- A cubic in `1 / t` with negative constant term and positive leading coefficient. -/
theorem alt_of_cubic {g : ℝ → ℝ} {p₀ p₁ p₂ K : ℝ} (h0 : p₀ < 0) (hK : 0 < K)
    (hg : ∀ t, 0 < t → g t = p₀ + p₁ * (1 / t) + p₂ * (1 / t) ^ 2 + K * (1 / t) ^ 3) : GAlt g := by
  -- a positive root
  obtain ⟨a, ha, hroot⟩ : ∃ a, 0 < a ∧ p₀ + p₁ * a + p₂ * a ^ 2 + K * a ^ 3 = 0 := by
    set M : ℝ := 1 + (|p₀| + |p₁| + |p₂|) / K with hM
    have hM1 : 1 ≤ M := by have : 0 ≤ (|p₀| + |p₁| + |p₂|) / K := by positivity
                           linarith
    have hKM : K * M = K + (|p₀| + |p₁| + |p₂|) := by rw [hM]; field_simp
    have hpos : 0 ≤ p₀ + p₁ * M + p₂ * M ^ 2 + K * M ^ 3 := by
      have e : K * M ^ 3 = (K + (|p₀| + |p₁| + |p₂|)) * M ^ 2 := by rw [← hKM]; ring
      have m2 : M ≤ M ^ 2 := by nlinarith
      have m3 : 1 ≤ M ^ 2 := by nlinarith
      have a0 : -|p₀| * M ^ 2 ≤ p₀ := by nlinarith [neg_abs_le p₀, abs_nonneg p₀]
      have a1 : -|p₁| * M ^ 2 ≤ p₁ * M := by
        nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le p₁) (by linarith : (0 : ℝ) ≤ M),
          mul_le_mul_of_nonneg_left m2 (abs_nonneg p₁)]
      have a2 : -|p₂| * M ^ 2 ≤ p₂ * M ^ 2 :=
        mul_le_mul_of_nonneg_right (neg_abs_le p₂) (by positivity)
      rw [e]
      nlinarith [mul_nonneg hK.le (by positivity : (0 : ℝ) ≤ M ^ 2)]
    have hcont : ContinuousOn (fun x : ℝ => p₀ + p₁ * x + p₂ * x ^ 2 + K * x ^ 3) (Icc 0 M) := by
      fun_prop
    obtain ⟨a, ha, h⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ M) hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using h0.le, hpos⟩)
    refine ⟨a, lt_of_le_of_ne ha.1 ?_, h⟩
    rintro rfl
    simp at h
    exact h0.ne h
  -- the quadratic factor `K w² + β w + γ`
  set β := p₂ + K * a with hβ
  set γ := p₁ + β * a with hγ
  have hp0 : p₀ = -(γ * a) := by rw [hγ, hβ]; linear_combination hroot
  have hγpos : 0 < γ := by
    by_contra hh
    have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hh) (neg_nonpos.2 ha.le)
    linarith
  have hfac : ∀ t, 0 < t → g t = (1 / t - a) * (K * (1 / t) ^ 2 + β * (1 / t) + γ) := by
    intro t ht
    rw [hg t ht, hp0]
    have e2 : p₂ = β - K * a := by rw [hβ]; ring
    have e1 : p₁ = γ - β * a := by rw [hγ]; ring
    rw [e1, e2]; ring
  by_cases hd : 0 < β ^ 2 - 4 * K * γ ∧ β < 0
  · obtain ⟨hd, hβn⟩ := hd
    set δ := √(β ^ 2 - 4 * K * γ) with hδ
    have hδ2 : δ ^ 2 = β ^ 2 - 4 * K * γ := Real.sq_sqrt hd.le
    have hδ0 : 0 < δ := Real.sqrt_pos.2 hd
    have hδβ : δ < -β := by nlinarith [mul_pos hK hγpos]
    set u := (-β + δ) / (2 * K) with hu
    set v := (-β - δ) / (2 * K) with hv
    have hv0 : 0 < v := div_pos (by linarith) (by linarith)
    have hvu : v ≤ u := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hq : ∀ w, K * w ^ 2 + β * w + γ = K * ((w - u) * (w - v)) := by
      intro w
      have hsum : u + v = -β / K := by rw [hu, hv]; field_simp; ring
      have hprod : u * v = γ / K := by
        rw [hu, hv]; field_simp; linear_combination -hδ2
      have : K * ((w - u) * (w - v)) = K * w ^ 2 - K * (u + v) * w + K * (u * v) := by ring
      rw [this, hsum, hprod]; field_simp; ring
    rcases le_total a v with h | h
    · exact alt_of_three hK ha h hvu fun t ht => by rw [hfac t ht, hq]; ring
    · rcases le_total a u with h' | h'
      · exact alt_of_three hK hv0 h h' fun t ht => by rw [hfac t ht, hq]; ring
      · exact alt_of_three hK hv0 hvu h' fun t ht => by rw [hfac t ht, hq]; ring
  · -- the quadratic factor is nonnegative on `w > 0`
    have hq : ∀ w, 0 < w → 0 ≤ K * w ^ 2 + β * w + γ := by
      intro w hw
      rcases le_or_gt 0 β with hb | hb
      · positivity
      · have hd' : β ^ 2 - 4 * K * γ ≤ 0 := by
          by_contra hh; exact hd ⟨not_le.1 hh, hb⟩
        have : 0 ≤ 4 * K * (K * w ^ 2 + β * w + γ) := by nlinarith [sq_nonneg (2 * K * w + β)]
        by_contra hh
        nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < 4 * K) (not_le.1 hh)]
    refine Or.inl ⟨1 / a, by positivity, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · refine finZeros_of_roots {a, -β / (2 * K)} fun t ht h => ?_
      rw [hfac t ht, mul_eq_zero] at h
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h with h | h
      · exact Or.inl (by linarith)
      · right
        have hw : 0 < 1 / t := by positivity
        set w := 1 / t
        have hb : β < 0 := by
          by_contra hh
          nlinarith [mul_nonneg (not_lt.1 hh) hw.le, mul_pos hK (pow_pos hw 2)]
        have hd' : β ^ 2 - 4 * K * γ ≤ 0 := by
          by_contra hh; exact hd ⟨not_le.1 hh, hb⟩
        have hsq : (2 * K * w + β) ^ 2 = 0 := by
          refine le_antisymm ?_ (sq_nonneg _)
          have e : (2 * K * w + β) ^ 2 = 4 * K * (K * w ^ 2 + β * w + γ) + (β ^ 2 - 4 * K * γ) := by
            ring
          rw [e, h]; linarith
        have := pow_eq_zero_iff (two_ne_zero) |>.1 hsq
        field_simp
        linarith
    · have h1 := (inv_cmp ha ht.1).1.1 ht.2
      rw [hfac t ht.1]
      exact mul_nonneg (by linarith) (hq _ (by have := ht.1; positivity))
    · have ht0 : 0 < t := lt_trans (by positivity) ht
      have h1 := (inv_cmp ha ht0).2.1 ht
      rw [hfac t ht0]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hq _ (by positivity))

end Gasull3.Upper
