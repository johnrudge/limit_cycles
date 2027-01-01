module

public import Gasull3.Upper.Count
public import Gasull3.Upper.Forcing

/-!
# The facts about the solutions at a fixed parameter

`FixedParam` collects the analytic facts on the solutions `V₊, V₋` that are used for counting. They
are proved in `Solutions.lean`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Gasull3.Upper

/-- For a fixed shape and a fixed `a > 0`: the closing function `Δ`, the function `H` and the pairs
of solutions, for the half-lengths `T` in the interval `I`. -/
structure FixedParam (I : Set ℝ) (Δ H g : ℝ → ℝ) (h c k Y : ℝ → ℝ → ℝ) : Prop where
  ord : I.OrdConnected
  /-- `Δ_T` has the sign of `H`. -/
  deriv_sign : DerivSign Δ H I
  H_cont : ∀ T ∈ I, ContinuousAt H T
  tip : ∀ T ∈ I, TipData T (h T) (c T) (k T) g (Y T) (H T)
  /-- At a zero of `H` with `Y < 0` on `(0, T)`, `H` is strictly decreasing. -/
  H_down : ∀ T ∈ I, H T = 0 → (∀ t ∈ Ioo 0 T, Y T t < 0) → ∃ d < 0, HasDerivAt H d T

namespace FixedParam

variable {I : Set ℝ} {Δ H g : ℝ → ℝ} {h c k Y : ℝ → ℝ → ℝ}

/-- Up to `t₂` every zero of `H` is strictly downward. -/
theorem downBefore (P : FixedParam I Δ H g h c k Y) {t₁ s t₂ : ℝ} (hg : GSign3 g t₁ s t₂) :
    DownBefore H I t₂ := by
  intro T hT hle h0
  exact P.H_down T hT h0 ((P.tip T hT).Y_neg_of_gSign3 hg hle h0)

end FixedParam
end Gasull3.Upper
