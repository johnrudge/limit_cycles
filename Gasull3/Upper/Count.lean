module

public import Mathlib

/-!
# Counting at a fixed parameter: the abstract part

`Δ` is the closing function on the interval `I` of half-lengths `T`; periodic orbits are its zeros
and limit cycles are its isolated zeros. `Δ'` has the sign of `H`.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- `T` is a zero of `Δ` in `I` that is isolated among the zeros in `I`. -/
def IsolatedZero (Δ : ℝ → ℝ) (I : Set ℝ) (T : ℝ) : Prop :=
  T ∈ I ∧ Δ T = 0 ∧ ∃ ε > 0, ∀ T' ∈ I, |T' - T| < ε → Δ T' = 0 → T' = T

/-- `Δ' = m H` with `m > 0` on `I`. -/
def DerivSign (Δ H : ℝ → ℝ) (I : Set ℝ) : Prop := ∀ T ∈ I, ∃ m > 0, HasDerivAt Δ (m * H T) T

/-- A function with negative derivative at a zero is negative just after and positive just before. -/
theorem neg_deriv_signs {H : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt H d x) (h0 : H x = 0) (hneg : d < 0) :
    (∃ ε > 0, ∀ y, x < y → y < x + ε → H y < 0) ∧ (∃ ε > 0, ∀ y, x - ε < y → y < x → 0 < H y) := by
  have ev : ∀ᶠ y in 𝓝[≠] x, slope H x y < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hd).eventually_lt_const hneg
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 ev
  have hs : ∀ y, y ≠ x → |y - x| < ε → (y - x)⁻¹ * H y < 0 := by
    intro y hy hyε
    have : slope H x y < 0 := hb ⟨by simpa [Real.dist_eq] using hyε, hy⟩
    simpa [slope_def_field, h0, div_eq_inv_mul] using this
  refine ⟨⟨ε, hε, fun y h1 h2 => ?_⟩, ⟨ε, hε, fun y h1 h2 => ?_⟩⟩
  · have := hs y h1.ne' (by rw [abs_of_pos (by linarith)]; linarith)
    by_contra hc
    have hp : 0 < (y - x)⁻¹ := inv_pos.2 (by linarith)
    nlinarith [mul_nonneg hp.le (not_lt.1 hc)]
  · have := hs y h2.ne (by rw [abs_of_neg (by linarith)]; linarith)
    by_contra hc
    have hp : (y - x)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hp.le (not_lt.1 hc)]

/-- If all zeros of `H` on `S` are strictly downward, `H` stays negative once it is nonpositive. -/
theorem neg_after {H : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected) (hc : ∀ T ∈ S, ContinuousAt H T)
    (hz : ∀ T ∈ S, H T = 0 → ∃ d < 0, HasDerivAt H d T) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x < y) (hHx : H x ≤ 0) : H y < 0 := by
  by_contra hcon
  have hHy : 0 ≤ H y := not_lt.1 hcon
  -- a point `x'` just after `x` where `H < 0`
  obtain ⟨x', hx1, hx2, hx3⟩ : ∃ x', x ≤ x' ∧ x' < y ∧ H x' < 0 := by
    rcases hHx.lt_or_eq with h | h
    · exact ⟨x, le_rfl, hxy, h⟩
    · obtain ⟨d, hd, hdd⟩ := hz x hx h
      obtain ⟨⟨ε, hε, hb⟩, _⟩ := neg_deriv_signs hdd h hd
      refine ⟨min ((x + y) / 2) (x + ε / 2), le_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith), hb _ (lt_min (by linarith) (by linarith))
        ((min_le_right _ _).trans_lt (by linarith))⟩
  have hsub : Icc x' y ⊆ S := fun t ht => hS.out hx hy ⟨hx1.trans ht.1, ht.2⟩
  have hcI : ContinuousOn H (Icc x' y) := fun t ht => (hc t (hsub ht)).continuousWithinAt
  set A : Set ℝ := {t ∈ Icc x' y | 0 ≤ H t} with hA
  have hAc : IsCompact A := by
    have : A = Icc x' y ∩ H ⁻¹' Ici 0 := by ext t; simp [hA]
    rw [this]
    exact isCompact_Icc.of_isClosed_subset (hcI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨s, hsA, hsmin⟩ := hAc.exists_isLeast ⟨y, ⟨hx2.le, le_rfl⟩, hHy⟩
  have hsS := hsub hsA.1
  have hxs : x' < s := lt_of_le_of_ne hsA.1.1 (by rintro rfl; linarith [hsA.2])
  have hbefore : ∀ t, x' ≤ t → t < s → H t < 0 := fun t h1 h2 => by
    by_contra hh
    exact absurd (hsmin ⟨⟨h1, h2.le.trans hsA.1.2⟩, not_lt.1 hh⟩) (not_le.2 h2)
  have hs0 : H s = 0 := by
    refine le_antisymm ?_ hsA.2
    refine le_of_tendsto ((hc s hsS).tendsto.mono_left nhdsWithin_le_nhds : Tendsto H (𝓝[<] s) _) ?_
    filter_upwards [Ioo_mem_nhdsLT hxs] with t ht using (hbefore t ht.1.le ht.2).le
  obtain ⟨d, hd, hdd⟩ := hz s hsS hs0
  obtain ⟨_, ε, hε, hb⟩ := neg_deriv_signs hdd hs0 hd
  have h1 := hb (max ((x' + s) / 2) (s - ε / 2)) (lt_max_of_lt_right (by linarith))
    (max_lt (by linarith) (by linarith))
  have h2 := hbefore (max ((x' + s) / 2) (s - ε / 2)) (le_max_of_le_left (by linarith))
    (max_lt (by linarith) (by linarith))
  linarith

/-- What the sign analysis gives up to `t₂`: every zero of `H` is strictly downward. -/
def DownBefore (H : ℝ → ℝ) (I : Set ℝ) (t₂ : ℝ) : Prop :=
  ∀ T ∈ I, T ≤ t₂ → H T = 0 → ∃ d < 0, HasDerivAt H d T

end Gasull3.Upper
