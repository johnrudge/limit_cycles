module

public import Mathlib

/-!
# Integration as an operator on `C([0,1])`, and Volterra equations

Used to prove analytic dependence of solutions of differential equations on initial data.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff unitInterval

namespace Gasull3.Upper

abbrev E := C(I, ℝ)

/-- Extension of `u : [0,1] → ℝ` to `ℝ`, constant outside. -/
noncomputable def ext (u : E) : ℝ → ℝ := IccExtend (zero_le_one' ℝ) u

lemma continuous_ext (u : E) : Continuous (ext u) := u.continuous.Icc_extend'

lemma ext_of_mem (u : E) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : ext u r = u ⟨r, hr⟩ :=
  IccExtend_of_mem _ _ hr

lemma ext_le (u : E) (r : ℝ) : |ext u r| ≤ ‖u‖ := by
  simpa [ext, IccExtend] using u.norm_coe_le_norm (projIcc 0 1 zero_le_one r)

/-- `(J u)(r) = ∫₀ʳ u`. -/
noncomputable def J : E →L[ℝ] E := LinearMap.mkContinuous
  { toFun := fun u => ⟨fun r => ∫ s in (0 : ℝ)..r, ext u s, by
      have : Continuous fun x : ℝ => ∫ s in (0 : ℝ)..x, ext u s :=
        intervalIntegral.continuous_primitive (fun a b => (continuous_ext u).intervalIntegrable a b) 0
      exact this.comp continuous_subtype_val⟩
    map_add' := fun u v => by
      ext r
      simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
      rw [← intervalIntegral.integral_add ((continuous_ext u).intervalIntegrable _ _)
        ((continuous_ext v).intervalIntegrable _ _)]
      rfl
    map_smul' := fun c u => by
      ext r
      simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      rfl } 1 (fun u => by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
    intro r
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
      (f := ext u) (C := ‖u‖) fun x _ => ext_le u x
    refine this.trans ?_
    rw [sub_zero, abs_of_nonneg r.2.1]
    exact mul_le_of_le_one_right (norm_nonneg u) r.2.2)

lemma J_apply (u : E) (r : I) : J u r = ∫ s in (0 : ℝ)..r, ext u s := rfl

lemma hasDerivAt_prim (u : E) (r : ℝ) : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, ext u s) (ext u r) r :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_ext u).intervalIntegrable _ _)
    ((continuous_ext u).stronglyMeasurableAtFilter _ _) (continuous_ext u).continuousAt

/-- A primitive on `[0,1]` vanishing at `0` is `J`. -/
lemma J_eq {n : E} {F : ℝ → ℝ} (h0 : F 0 = 0)
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt F (ext n r) r) (r : I) : J n r = F r := by
  rw [J_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hF x ?_)
    ((continuous_ext n).intervalIntegrable _ _), h0, sub_zero]
  rw [uIcc_of_le r.2.1] at hx
  exact ⟨hx.1, hx.2.trans r.2.2⟩

/-- Multiplication by `m`. -/
noncomputable def Mul (m : E) : E →L[ℝ] E := ContinuousLinearMap.mul ℝ E m
@[simp] lemma Mul_apply (m u : E) : Mul m u = m * u := rfl

/-- The Volterra operator `v ↦ v - J (m v)` is invertible. -/
theorem volterra_invertible (m : E) :
    (ContinuousLinearMap.id ℝ E - J ∘L Mul m).IsInvertible := by
  set M : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, ext m s with hM
  have dM : ∀ r, HasDerivAt M (ext m r) r := hasDerivAt_prim m
  have cM : Continuous M := continuous_iff_continuousAt.2 fun r => (dM r).continuousAt
  have M0 : M 0 = 0 := by simp [hM]
  set e : E := ⟨fun r => Real.exp (M r), by fun_prop⟩ with he
  set e' : E := ⟨fun r => Real.exp (-M r), by fun_prop⟩ with he'
  have xe' : ∀ (w : E) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ext (e' * (m * w)) r = Real.exp (-M r) * (ext m r * ext w r) := fun w r hr => by
    rw [ext_of_mem _ hr, ext_of_mem _ hr, ext_of_mem _ hr]; rfl
  have xm : ∀ (w : E) (r : ℝ), ext (m * w) r = ext m r * ext w r := fun w r => rfl
  set G : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + Mul e ∘L J ∘L Mul e' ∘L Mul m with hG
  refine ⟨ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.id ℝ E - J ∘L Mul m) G ?_ ?_, rfl⟩
  · intro v
    -- `w = v - J (m v)`, show `w + e J (e' m w) = v`
    set w : E := v - J (m * v) with hw
    have key : ∀ r : I, J (e' * (m * w)) r = Real.exp (-M r) * J (m * v) r := by
      intro r
      refine J_eq (F := fun x => Real.exp (-M x) * ∫ s in (0 : ℝ)..x, ext (m * v) s) (by simp) ?_ r
      intro r hr
      refine ((dM r).neg.exp.mul (hasDerivAt_prim (m * v) r)).congr_deriv ?_
      rw [xe' w r hr, xm]
      have : ext w r = ext v r - ∫ s in (0 : ℝ)..r, ext (m * v) s := by
        rw [ext_of_mem _ hr, ext_of_mem _ hr]; rfl
      rw [this]; simp only [Pi.neg_apply]; ring
    ext r
    change w r + Real.exp (M r) * J (e' * (m * w)) r = v r
    rw [key, ← mul_assoc, ← Real.exp_add]
    simp [hw]
  · intro w
    set y : ℝ → ℝ := fun x => Real.exp (M x) * ∫ s in (0 : ℝ)..x, ext (e' * (m * w)) s with hy
    set v : E := w + e * J (e' * (m * w)) with hv
    have key : ∀ r : I, J (m * v) r = y r := by
      refine J_eq (by simp [hy]) ?_
      intro r hr
      refine ((dM r).exp.mul (hasDerivAt_prim (e' * (m * w)) r)).congr_deriv ?_
      rw [xe' w r hr, xm]
      have h1 : ext v r = ext w r + y r := by
        rw [ext_of_mem _ hr, ext_of_mem _ hr]; rfl
      have h2 : Real.exp (M r) * Real.exp (-M r) = 1 := by rw [← Real.exp_add]; simp
      rw [h1]; simp only [hy]
      linear_combination (ext m r * ext w r) * h2
    ext r
    change v r - J (m * v) r = w r
    rw [key]
    change w r + Real.exp (M r) * J (e' * (m * w)) r - y r = w r
    simp only [hy, J_apply]; ring

end Gasull3.Upper
