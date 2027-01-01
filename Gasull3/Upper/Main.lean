module

public import Gasull3.Upper.Zeros
public import Gasull3.Main

/-!
# At most three limit cycles

Theorems 1.1 and 1.3 of the paper, with no hypotheses. `sysS a d e f` is the system (S) of the paper,
`x' = y`, `y' = ay - x³ + dx²y + exy² + fy³`.
-/

@[expose] public section

open Set

namespace Gasull3.Upper

/-- The system (S) of the paper. -/
def sysS (a d e f : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, a * p.2 - p.1 ^ 3 + d * p.1 ^ 2 * p.2 + e * p.1 * p.2 ^ 2 + f * p.2 ^ 3)

lemma sysS_eq (a d e f : ℝ) : sysS a d e f = fld (-d) (-e) f (a / 2) := by
  funext p; simp only [sysS, fld, gg, Prod.mk.injEq, true_and]; ring

/-- **Theorem 1.3 (i)**: `f > 0`, `a ≤ 0`. -/
theorem small_i {a f : ℝ} (d e : ℝ) (hf : 0 < f) (ha : a ≤ 0) :
    {O | IsPeriodicOrbit (sysS a d e f) O}.encard ≤ 1 := by
  rw [sysS_eq]; exact nonpos_le_one _ _ hf (by linarith)

/-- **Theorem 1.3 (ii)**: `f > 0`, `d ≥ 0`, `a ≥ 0`. -/
theorem small_ii {a d f : ℝ} (e : ℝ) (hf : 0 < f) (hd : 0 ≤ d) (ha : 0 ≤ a) (O : Set (ℝ × ℝ)) :
    ¬ IsPeriodicOrbit (sysS a d e f) O := by
  rw [sysS_eq]; exact no_orbit_dpos (by linarith) hf (by linarith) O

/-- **Theorem 1.3 (ii)**: `f > 0`, `d ≥ 0`. -/
theorem small_ii' {d f : ℝ} (a e : ℝ) (hf : 0 < f) (hd : 0 ≤ d) :
    {O | IsPeriodicOrbit (sysS a d e f) O}.encard ≤ 1 := by
  rcases le_total a 0 with ha | ha
  · exact small_i d e hf ha
  · rw [eq_empty_of_forall_notMem (s := {O | IsPeriodicOrbit _ O}) fun O hO => small_ii e hf hd ha O hO]; simp

lemma two_of_g₀ {d e f : ℝ} (a : ℝ) (hf : 0 < f) (h : d < 0 → 0 ≤ g₀ (-d) (-e) f) :
    {O | IsPeriodicOrbit (sysS a d e f) O}.encard ≤ 2 := by
  rcases le_or_gt 0 d with hd | hd
  · exact (small_ii' a e hf hd).trans (by norm_num)
  rcases le_or_gt a 0 with ha | ha
  · exact (small_i d e hf ha).trans (by norm_num)
  · rw [sysS_eq]; exact two_of_nonneg (by linarith) hf (by linarith) (h hd)

/-- **Theorem 1.3 (iii)**: `p(d/3) ≤ 0` for `p(v) = v³ - dv² - ev - f`. -/
theorem small_iii {d e f : ℝ} (a : ℝ) (hf : 0 < f)
    (h : (d / 3) ^ 3 - d * (d / 3) ^ 2 - e * (d / 3) - f ≤ 0) :
    {O | IsPeriodicOrbit (sysS a d e f) O}.encard ≤ 2 :=
  two_of_g₀ a hf fun _ => by unfold g₀; linarith

/-- **Theorem 1.3 (iii)**: `p(v) = v³ - dv² - ev - f` has only one real root. -/
theorem small_iii_one {d e f : ℝ} (a : ℝ) (hf : 0 < f) (h : ∃! v : ℝ, v ^ 3 - d * v ^ 2 - e * v - f = 0) :
    {O | IsPeriodicOrbit (sysS a d e f) O}.encard ≤ 2 := by
  refine two_of_g₀ a hf fun hd => ?_
  obtain ⟨v, -, hv⟩ := h
  obtain ⟨r, hr, er⟩ := exists_root (-d) (-e) hf
  have hr' := hv r (by simp only; linarith)
  by_contra hc
  have hc := not_le.1 hc
  have cont : ContinuousOn (fun v : ℝ => v ^ 3 - d * v ^ 2 - e * v - f) (Icc (d / 3) 0) := by fun_prop
  obtain ⟨u, hu, eu⟩ := intermediate_value_Icc' (by linarith : d / 3 ≤ 0) cont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by norm_num; linarith, by unfold g₀ at hc; nlinarith⟩)
  have := hv u eu
  linarith [hu.2]

/-- **Theorem 1.3 (iii)**: the roots of `p` are `r, -s, -1` with `r + 2s ≥ 1`. -/
theorem small_iii_three {r s : ℝ} (a : ℝ) (hr : 0 < r) (hs : 0 < s) (hs1 : s ≤ 1) (h : 1 ≤ r + 2 * s) :
    {O | IsPeriodicOrbit (sysS a (r - s - 1) (r * s + r - s) (r * s)) O}.encard ≤ 2 := by
  refine two_of_g₀ a (mul_pos hr hs) fun _ => ?_
  have e : -(r - s - 1) = 1 + s - r := by ring
  have := g₀_shape r s
  have h2 : 0 ≤ (r - s + 2) * (r + 2 * s - 1) * (2 * r + s + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [e]; linarith

/-- **Corollary 1.4**: the system of Problem 3(ii) has at most one periodic orbit. -/
theorem problem_ii_le_one (d : ℝ) : {O | IsPeriodicOrbit (sysS 0 d 0 1) O}.encard ≤ 1 :=
  small_i d 0 one_pos le_rfl

/-- **Corollary 1.4**: none if `d ≥ 0` or `d³ ≤ -27/2`, that is, `d ≤ -3/2^(1/3)`. -/
theorem problem_ii_none {d : ℝ} (h : 0 ≤ d ∨ d ^ 3 ≤ -27 / 2) (O : Set (ℝ × ℝ)) :
    ¬ IsPeriodicOrbit (sysS 0 d 0 1) O := by
  rcases le_or_gt 0 d with hd | hd
  · exact small_ii 0 one_pos hd le_rfl O
  · have h3 : d ^ 3 ≤ -27 / 2 := h.resolve_left (not_le.2 hd)
    rw [sysS_eq]
    exact no_orbit_shear (by linarith) one_pos (by unfold g₀; nlinarith) (by norm_num) O

/-- `f ≠ 0`: at most three periodic orbits, isolated or not. -/
theorem three_orbits (a d e : ℝ) {f : ℝ} (hf : f ≠ 0) :
    {O | IsPeriodicOrbit (sysS a d e f) O}.encard ≤ 3 := by
  rw [sysS_eq]
  rcases lt_or_gt_of_ne hf with h | h
  · exact (orb_scale (α := -1) (by norm_num) _ _ f _).trans (orb_le_three _ _ _ (by linarith))
  · exact orb_le_three _ _ _ h

/-- The bound for the normal form. -/
theorem normal_le (D B f A : ℝ) : cyc D B f A ≤ 3 := by
  rcases lt_trichotomy f 0 with h | h | h
  · exact (cyc_scale (α := -1) (by norm_num) D B f A).trans ((cyc_le_orb _ _ _ _).trans (orb_le_three _ _ _ (by linarith)))
  · rw [h]; exact (f_zero_le D B A).trans (by norm_num)
  · exact (cyc_le_orb _ _ _ _).trans (orb_le_three D B A h)

/-- **Gasull's family 3(i) `x' = ax + by`, `y' = cx³ + dx²y + exy² + fy³` has at most three limit
cycles, for all real parameters.** -/
theorem max_three (a b c d e f : ℝ) :
    {O | IsLimitCycle (Gasull3.family a b c d e f) O}.encard ≤ 3 := by
  by_cases h : b = 0 ∨ kap a b c d e f ≤ 0
  · have : {O | IsLimitCycle (Gasull3.family a b c d e f) O} = ∅ :=
      eq_empty_of_forall_notMem fun O hO => no_orbit h O hO.1
    simp [this]
  · rw [not_or, not_le] at h
    exact (family_le_normal h.1 h.2).trans (normal_le _ _ _ _)

/-- The example has exactly three limit cycles. -/
theorem example_eq_three :
    {O | IsLimitCycle (Gasull3.family 1 1 (-6.404) (-6.412) (-0.512) 0.496) O}.encard = 3 := by
  obtain ⟨O₁, O₂, O₃, h12, h13, h23, l1, l2, l3⟩ := three_limit_cycles
  refine le_antisymm (max_three _ _ _ _ _ _) ?_
  rw [← encard_eq_three.2 ⟨O₁, O₂, O₃, h12, h13, h23, rfl⟩]
  refine encard_le_encard ?_
  rintro O (rfl | rfl | rfl)
  exacts [l1, l2, l3]

/-- **The maximal number of limit cycles in the family is exactly three.** -/
theorem maximum_is_three : IsGreatest {n : ℕ∞ | ∃ a b c d e f : ℝ,
    {O | IsLimitCycle (Gasull3.family a b c d e f) O}.encard = n} 3 := by
  refine ⟨⟨1, 1, -6.404, -6.412, -0.512, 0.496, example_eq_three⟩, ?_⟩
  rintro n ⟨a, b, c, d, e, f, rfl⟩
  exact max_three a b c d e f

end Gasull3.Upper
