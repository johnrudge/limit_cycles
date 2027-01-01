module

public import Mathlib

/-!
# Limit cycles of planar vector fields, and Gasull's family 3(i)

These are the only definitions needed to read the main theorem in `Gasull3.Main`.
-/

@[expose] public section

namespace Gasull3

/-- `γ : ℝ → ℝ × ℝ` is a solution, for all time, of the autonomous system `p' = V p`. -/
def IsSolution (V : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, HasDerivAt γ (V (γ t)) t

/-- `O` is a periodic orbit of `V`: the image of a nonconstant periodic solution. -/
def IsPeriodicOrbit (V : ℝ × ℝ → ℝ × ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ IsSolution V γ ∧ Function.Periodic γ T ∧
    (∃ s t, γ s ≠ γ t) ∧ O = Set.range γ

/-- `O` is a limit cycle of `V`: a periodic orbit which is isolated, that is, some open set
containing `O` contains no other periodic orbit. -/
def IsLimitCycle (V : ℝ × ℝ → ℝ × ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit V O ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ O ⊆ U ∧ ∀ O', IsPeriodicOrbit V O' → O' ⊆ U → O' = O

/-- Gasull's cubic family of Problem 3(i):
`x' = a x + b y`, `y' = c x³ + d x² y + e x y² + f y³`. -/
def family (a b c d e f : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a * p.1 + b * p.2,
   c * p.1 ^ 3 + d * p.1 ^ 2 * p.2 + e * p.1 * p.2 ^ 2 + f * p.2 ^ 3)

end Gasull3
