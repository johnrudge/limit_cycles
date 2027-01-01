module

public import Gasull3.Upper.Normal

/-! # Scaling and reversal of time -/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- A constant nonzero time factor (possibly negative) does not change the periodic orbits. -/
theorem orbit_time {V W : ℝ × ℝ → ℝ × ℝ} {k : ℝ} (hk : k ≠ 0) (hW : ∀ p, W p = k • V p)
    {O : Set (ℝ × ℝ)} (h : IsPeriodicOrbit V O) : IsPeriodicOrbit W O := by
  obtain ⟨P, τ, h1, h2, h3, ⟨s, t, h4⟩, rfl⟩ := h
  have hk' : 0 < |k| := abs_pos.2 hk
  refine ⟨fun t => P (k * t), τ / |k|, by positivity, fun t => ?_, fun t => ?_,
    ⟨s / k, t / k, ?_⟩, ?_⟩
  · have d : HasDerivAt (fun t => k * t) k t := by simpa using (hasDerivAt_id t).const_mul k
    rw [hW]; exact HasDerivAt.scomp t (h2 (k * t)) d
  · simp only
    rcases lt_or_gt_of_ne hk with n | n
    · rw [abs_of_neg n, show k * (t + τ / -k) = k * t - τ by field_simp; ring]
      exact h3.sub_eq _
    · rw [abs_of_pos n, show k * (t + τ / k) = k * t + τ by field_simp]
      exact h3 _
  · simp only [mul_div_cancel₀ _ hk]; exact h4
  · ext q; constructor
    · rintro ⟨u, rfl⟩; exact ⟨u / k, by simp only [mul_div_cancel₀ _ hk]⟩
    · rintro ⟨u, rfl⟩; exact ⟨k * u, rfl⟩

theorem limitCycle_time {V W : ℝ × ℝ → ℝ × ℝ} {k : ℝ} (hk : k ≠ 0) (hW : ∀ p, W p = k • V p)
    {O : Set (ℝ × ℝ)} (h : IsLimitCycle V O) : IsLimitCycle W O := by
  obtain ⟨h1, U, hU, hOU, iso⟩ := h
  exact ⟨orbit_time hk hW h1, U, hU, hOU, fun O' h' hs => iso O' (orbit_time (k := k⁻¹) (inv_ne_zero hk)
    (fun p => by rw [hW, smul_smul, inv_mul_cancel₀ hk, one_smul]) h') hs⟩

/-- `cyc D B f A` is the number of limit cycles of the normal form. -/
noncomputable def cyc (D B f A : ℝ) : ℕ∞ := {O | IsLimitCycle (fld D B f A) O}.encard

/-- **Scaling.** The roots are multiplied by `α`; `α < 0` reverses time. -/
theorem cyc_scale {α : ℝ} (hα : α ≠ 0) (D B f A : ℝ) :
    cyc D B f A ≤ cyc (α * D) (α ^ 2 * B) (α ^ 3 * f) (A / α) := by
  set L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 α⁻¹ (inv_ne_zero hα))).prodCongr
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (α⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hα)))) with hL
  have La : ∀ p : ℝ × ℝ, L p = (p.1 * α⁻¹, p.2 * α⁻¹ ^ 2) := fun p => by
    simp [hL]
  refine (encard_le_encard fun O h => limitCycle_time (V := fld D B f A)
    (W := fun p => α⁻¹ • fld D B f A p) (inv_ne_zero hα) (fun _ => rfl) h).trans
    (limitCycles_conj L fun p => ?_)
  rw [La, La]
  simp only [fld, gg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ext
  · simp only; ring
  · simp only; field_simp

/-- A positive root of `v³ + Dv² + Bv - f` for `f > 0`. -/
lemma exists_root (D B : ℝ) {f : ℝ} (hf : 0 < f) : ∃ r > 0, r ^ 3 + D * r ^ 2 + B * r - f = 0 := by
  set R := 1 + |D| + |B| + f with hR
  have h1 := abs_nonneg D
  have h2 := abs_nonneg B
  have R1 : 1 ≤ R := by linarith
  have R2 : R ≤ R ^ 2 := by nlinarith
  have R3 : 1 ≤ R ^ 2 := R1.trans R2
  have hc : ContinuousOn (fun v : ℝ => v ^ 3 + D * v ^ 2 + B * v - f) (Icc 0 R) := by fun_prop
  have hpos : 0 ≤ R ^ 3 + D * R ^ 2 + B * R - f := by
    have a1 : -|D| * R ^ 2 ≤ D * R ^ 2 := mul_le_mul_of_nonneg_right (neg_abs_le D) (sq_nonneg R)
    have a2 : -|B| * R ^ 2 ≤ B * R := by
      have k1 : -|B| * R ≤ B * R := mul_le_mul_of_nonneg_right (neg_abs_le B) (by linarith)
      have k2 := mul_le_mul_of_nonneg_left R2 h2
      linarith
    have a3 : f ≤ f * R ^ 2 := le_mul_of_one_le_right hf.le R3
    have a4 : R ^ 3 = R ^ 2 + |D| * R ^ 2 + |B| * R ^ 2 + f * R ^ 2 := by
      rw [show R ^ 3 = R * R ^ 2 by ring]; nth_rewrite 1 [hR]; ring
    nlinarith [sq_nonneg R]
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R) hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by nlinarith, hpos⟩)
  refine ⟨r, lt_of_le_of_ne hr.1 fun h0 => ?_, e⟩
  rw [← h0] at e; simp at e; linarith

end Gasull3.Upper
