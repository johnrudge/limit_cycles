module

public import Mathlib

/-!
# The maximal number of limit cycles in Gasull's Problem 3(i) is three

The main result of the paper *Three limit cycles in a planar system with homogeneous components of
degrees one and three* (`paper/paper.tex`), with the definitions needed to state it. Only Mathlib
is used. The systems are

  `x' = a x + b y`, `y' = c x³ + d x² y + e x y² + f y³`

with real coefficients `a, …, f`. Gasull asked whether two is the maximal number of limit cycles.
-/

open Set

@[expose] public section

namespace LimitCycles

/-! ## Limit cycles -/

/-- `γ` is a solution, for all time, of the autonomous system `p' = V p` in the plane. -/
def IsSolution (V : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, HasDerivAt γ (V (γ t)) t

/-- `O` is a periodic orbit of `V`: the image of a nonconstant periodic solution. -/
def IsPeriodicOrbit (V : ℝ × ℝ → ℝ × ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ IsSolution V γ ∧ Function.Periodic γ T ∧
    (∃ s t, γ s ≠ γ t) ∧ O = range γ

/-- `O` is a limit cycle of `V`: a periodic orbit which is isolated, that is, some open set
containing `O` contains no other periodic orbit. -/
def IsLimitCycle (V : ℝ × ℝ → ℝ × ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit V O ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ O ⊆ U ∧ ∀ O', IsPeriodicOrbit V O' → O' ⊆ U → O' = O

/-! ## The family -/

/-- The vector field of the system `x' = a x + b y`, `y' = c x³ + d x² y + e x y² + f y³`. -/
def family (a b c d e f : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a * p.1 + b * p.2,
   c * p.1 ^ 3 + d * p.1 ^ 2 * p.2 + e * p.1 * p.2 ^ 2 + f * p.2 ^ 3)

/-! ## The theorem -/

/-- **The maximum is three** (paper, Theorems 1.1 and 1.2). Three is the largest number of limit cycles
in the family: some system has exactly three, and no system has more, for all real coefficients. So the
answer to Gasull's Problem 3(i), whether two is the maximum, is negative. -/
theorem maximum_is_three :
    IsGreatest {n : ℕ∞ | ∃ a b c d e f : ℝ,
      {O | IsLimitCycle (family a b c d e f) O}.encard = n} 3 := by
  sorry

end LimitCycles
