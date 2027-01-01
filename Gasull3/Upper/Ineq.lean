module

public import Gasull3.Upper.Count
public import Gasull3.Upper.Branch
public import Gasull3.Upper.Forcing

/-!
# The scalar inequality after the last sign change of the forcing

For `t > t₂` and `2 a³ = -g`: `3 a² < -E + g'/(3g)`, `E = β - L²/3`. Here are the preparations; the
inequality is in `KeyIneq.lean`.
-/

@[expose] public section

open Set

namespace Gasull3.Upper

section
variable {a b d z₁ z : ℝ}

end

/-- The derivative of the forcing. -/
noncomputable def forcing' (D B A t : ℝ) : ℝ :=
  -(1 / t) ^ 2 * ((D / 6 - B * A / 3 + 2 * D ^ 2 * A / 9) + 2 * (-A / 2 - 2 * D * A ^ 2 / 9) * (1 / t) +
    3 * (2 * A ^ 3 / 27) * (1 / t) ^ 2)

lemma forcing_der (D B f A : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (forcing D B f A) (forcing' D B A t) t := by
  have h : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / t) ^ 2) t := by
    simpa [one_div, inv_pow] using hasDerivAt_inv ht.ne'
  have h2 := (((h.const_mul (D / 6 - B * A / 3 + 2 * D ^ 2 * A / 9)).const_add (g₀ D B f)).add
    ((h.pow 2).const_mul (-A / 2 - 2 * D * A ^ 2 / 9))).add ((h.pow 3).const_mul (2 * A ^ 3 / 27))
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with u hu using forcing_eq D B f A (ne_of_gt hu)
  · simp [forcing']; ring

end Gasull3.Upper
