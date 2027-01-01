module

public import Gasull3.Isolated
public import Gasull3.Data1
public import Gasull3.Data2
public import Gasull3.Data3

/-!
# Gasull's Problem 3(i): two is not the maximum

The system `x' = x + y`, `y' = -6.404 x³ - 6.412 x² y - 0.512 x y² + 0.496 y³`
has at least three limit cycles. In the variables `x`, `x + y` it is
`x' = y`, `y' = y - x³ - 3.9 x² y - 2 x y² + 0.496 y³` (`ex_normal`).
-/

@[expose] public section

open Set Function Real

namespace Gasull3

/-- A checked certificate yields a hyperbolic closed solution starting in the given window. -/
theorem exists_chartCycle_of_chain {k : Coef ℚ} {l h φ : ℚ} {ps : List Piece}
    (hc : chain k (1, l, h, φ) (-1) l h 0 ps = true) (hφ : φ < 0) (hl : 0 < l) (hlh : l ≤ h)
    (hb : 0 < k.b) :
    ∃ μ ψ, k.toReal.ChartCycle μ ψ ∧ μ (-1) ∈ Icc (l : ℝ) h := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hlh' : (l : ℝ) ≤ h := by exact_mod_cast hlh
  have hb' : (0 : ℝ) < k.b := by exact_mod_cast hb
  have hD : ∀ m : ℝ, 0 < m → k.toReal.D ((-1 : ℚ) : ℝ) m < 0 := by
    intro m hm
    have : k.toReal.D ((-1 : ℚ) : ℝ) m = -(4 * (k.b * m)) := by
      simp only [Coef.D, Coef.ta, Coef.tb, Coef.al, Coef.be, Coef.L, Coef.Q, Coef.toReal]
      push_cast; ring
    rw [this]; have := mul_pos hb' hm; linarith
  obtain ⟨lo, hi, Φ, lo', hi', Φ', T, _, a1, a2, a3, a4, a5, a6⟩ :=
    chain_sound ps hc ⟨hl', hlh', hD _ hl', hD _ (hl'.trans_le hlh')⟩
  push_cast at T a1 a2 a3 a4 a5 a6
  have hφ' : (φ : ℝ) < 0 := by exact_mod_cast hφ
  obtain ⟨μ, ψ, hμ, hm⟩ := T.exists_chartCycle (by rw [a1, a4]) (by rw [a2, a5])
    (by rw [a3, a6]; exact hφ')
  exact ⟨μ, ψ, hμ, by rwa [a1, a2] at hm⟩

lemma pt_range_inj {k : Coef ℝ} {M₁ M₂ : ℝ → ℝ} (h₁ : k.AngCycle M₁) (h₂ : k.AngCycle M₂)
    (h : range (Coef.pt M₁) = range (Coef.pt M₂)) : M₁ (π / 2) = M₂ (π / 2) := by
  obtain ⟨θ, hθ⟩ : Coef.pt M₁ (π / 2) ∈ range (Coef.pt M₂) := h ▸ mem_range_self _
  simp only [Coef.pt, Prod.mk.injEq, cos_pi_div_two, sin_pi_div_two, zero_div] at hθ
  obtain ⟨e1, e2⟩ := hθ
  have p1 := (h₁.sqrt_facts (π / 2))
  have p2 := (h₂.sqrt_facts θ)
  have c0 : cos θ = 0 := (div_eq_zero_iff.1 e1).resolve_right p2.1.ne'
  have s1 : sin θ ^ 2 = 1 := by have := sin_sq_add_cos_sq θ; rw [c0] at this; linarith
  have eM : M₂ θ = M₁ (π / 2) := by
    have e3 := congrArg (· ^ 2) e2
    simp only [div_pow, s1, p1.2, p2.2, one_pow] at e3
    exact inv_injective (by simpa only [one_div] using e3)
  obtain ⟨n, hn⟩ := cos_eq_zero_iff.1 c0
  have : M₂ θ = M₂ (π / 2) := by
    rw [hn, ← h₂.per.zsmul n (π / 2)]; congr 1; rw [zsmul_eq_mul]; ring
  rw [← eM, this]

/-- The coefficients of the example. -/
def ex : Coef ℝ := ⟨1, 1, -6.404, -6.412, -0.512, 0.496⟩

/-- The normal form of the example: `Y = x + y` satisfies `Y' = Y - x³ - 3.9 x² Y - 2 x Y² + 0.496 Y³`. -/
theorem ex_normal (x y : ℝ) :
    (x + y) + (-6.404 * x ^ 3 + -6.412 * x ^ 2 * y + -0.512 * x * y ^ 2 + 0.496 * y ^ 3) =
      (x + y) - x ^ 3 - 3.9 * x ^ 2 * (x + y) - 2 * x * (x + y) ^ 2 + 0.496 * (x + y) ^ 3 := by
  ring

theorem exists_three_angCycles : ∃ M₁ M₂ M₃ : ℝ → ℝ,
    ex.AngCycle M₁ ∧ ex.AngCycle M₂ ∧ ex.AngCycle M₃ ∧
    M₃ (π / 2) < M₂ (π / 2) ∧ M₂ (π / 2) < M₁ (π / 2) := by
  have e1 : Coef.toReal ⟨-1, 1, -1601/250, 1603/250, -64/125, -62/125⟩ = ex.refl := by
    simp only [Coef.toReal, Coef.refl, ex, Coef.mk.injEq]; norm_num
  have e2 : Coef.toReal ⟨1, 1, -1601/250, -1603/250, -64/125, 62/125⟩ = ex := by
    simp only [Coef.toReal, ex, Coef.mk.injEq]; norm_num
  obtain ⟨μ₁, ψ₁, h₁, w₁⟩ := exists_chartCycle_of_chain tube1_ok (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨μ₂, ψ₂, h₂, w₂⟩ := exists_chartCycle_of_chain tube2_ok (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨μ₃, ψ₃, h₃, w₃⟩ := exists_chartCycle_of_chain tube3_ok (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [e1] at h₁ h₃
  rw [e2] at h₂
  obtain ⟨M₁, c₁, v₁⟩ := h₁.of_refl.exists_angCycle
  obtain ⟨M₂, c₂, v₂⟩ := h₂.exists_angCycle
  obtain ⟨M₃, c₃, v₃⟩ := h₃.of_refl.exists_angCycle
  rw [← h₂.per] at v₂
  refine ⟨M₁, M₂, M₃, c₁, c₂, c₃, ?_, ?_⟩
  · rw [v₂, v₃]
    have a := w₂.1; have b := w₃.2
    push_cast at a b
    linarith
  · rw [v₁, v₂]
    have a := w₁.1; have b := w₂.2
    push_cast at a b
    linarith

/-- **Main theorem.** An explicit member of Gasull's family with three limit cycles. -/
theorem three_limit_cycles : ∃ O₁ O₂ O₃ : Set (ℝ × ℝ), O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
    IsLimitCycle (family 1 1 (-6.404) (-6.412) (-0.512) 0.496) O₁ ∧
    IsLimitCycle (family 1 1 (-6.404) (-6.412) (-0.512) 0.496) O₂ ∧
    IsLimitCycle (family 1 1 (-6.404) (-6.412) (-0.512) 0.496) O₃ := by
  obtain ⟨M₁, M₂, M₃, c₁, c₂, c₃, h32, h21⟩ := exists_three_angCycles
  exact ⟨_, _, _, fun h => h21.ne' (pt_range_inj c₁ c₂ h),
    fun h => (h32.trans h21).ne' (pt_range_inj c₁ c₃ h), fun h => h32.ne' (pt_range_inj c₂ c₃ h),
    c₁.isLimitCycle, c₂.isLimitCycle, c₃.isLimitCycle⟩

/-- **Gasull's Problem 3(i) has a negative answer**: two is not an upper bound for the number of
limit cycles in the family `x' = a x + b y`, `y' = c x³ + d x² y + e x y² + f y³`. -/
theorem problem_3i_negative :
    ¬ ∀ a b c d e f : ℝ, {O | IsLimitCycle (family a b c d e f) O}.encard ≤ 2 := by
  intro H
  obtain ⟨O₁, O₂, O₃, h12, h13, h23, l1, l2, l3⟩ := three_limit_cycles
  have hsub : ({O₁, O₂, O₃} : Set (Set (ℝ × ℝ))) ⊆
      {O | IsLimitCycle (family 1 1 (-6.404) (-6.412) (-0.512) 0.496) O} := by
    rintro O (rfl | rfl | rfl)
    exacts [l1, l2, l3]
  have h3 : ({O₁, O₂, O₃} : Set (Set (ℝ × ℝ))).encard = 3 :=
    Set.encard_eq_three.2 ⟨O₁, O₂, O₃, h12, h13, h23, rfl⟩
  have := (Set.encard_le_encard hsub).trans (H 1 1 (-6.404) (-6.412) (-0.512) 0.496)
  rw [h3] at this
  exact absurd this (by norm_num)

end Gasull3
