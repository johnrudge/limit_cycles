module

public import Gasull3.Upper.Flow

/-! # Solutions of the scalar equation do not cross -/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- The difference of two solutions keeps its sign. -/
theorem compare {ς D B f A a b : ℝ} {z w : ℝ → ℝ} (hab : a ≤ b)
    (hz : ∀ x ∈ Icc a b, HasDerivAt z (Prhs ς D B f A x (z x)) x)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (Prhs ς D B f A x (w x)) x) :
    ∀ x ∈ Icc a b, ∃ k > 0, z x - w x = k * (z a - w a) := by
  have cz : ContinuousOn z (Icc a b) := fun r hr => (hz r hr).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (Icc a b) := fun r hr => (hw r hr).continuousAt.continuousWithinAt
  set m : ℝ → ℝ := fun x => x ^ 3 * (z x ^ 2 + z x * w x + w x ^ 2) + B * x +
    ς * ((2 * A - D * x ^ 2) * (z x + w x)) with hm
  have cm : ContinuousOn m (Icc a b) := by simp only [hm]; fun_prop
  set m' : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict m) with hm'
  have cm' : Continuous m' := (continuousOn_iff_continuous_domRestrict.1 cm).Icc_extend'
  have em : ∀ x ∈ Icc a b, m' x = m x := fun x hx => by rw [hm', IccExtend_of_mem _ _ hx]; rfl
  set M : ℝ → ℝ := fun x => ∫ s in a..x, m' s with hM
  have dM : ∀ x, HasDerivAt M (m' x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (cm'.intervalIntegrable _ _)
      (cm'.stronglyMeasurableAtFilter _ _) cm'.continuousAt
  have d : ∀ x ∈ Icc a b, HasDerivAt (fun x => (z x - w x) * Real.exp (-M x)) 0 x := by
    intro x hx
    refine (((hz x hx).sub (hw x hx)).mul (dM x).neg.exp).congr_deriv ?_
    rw [em x hx]
    simp only [hm, Prhs, Pi.sub_apply, Pi.neg_apply]
    ring
  intro x hx
  have h := constant_of_has_deriv_right_zero (f := fun x => (z x - w x) * Real.exp (-M x))
    (fun r hr => (d r hr).continuousAt.continuousWithinAt)
    (fun r hr => (d r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt) x hx
  have M0 : M a = 0 := by simp [hM]
  simp only [M0, neg_zero, Real.exp_zero, mul_one] at h
  refine ⟨Real.exp (M x), Real.exp_pos _, ?_⟩
  rw [← h, mul_comm, mul_assoc, ← Real.exp_add]; simp

end Gasull3.Upper
