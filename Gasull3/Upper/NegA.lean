module

public import Gasull3.Upper.Vieta
public import Gasull3.Upper.KeyIneq
public import Gasull3.Upper.Shear
public import Gasull3.Upper.Orbits

/-!
# `f > 0`, `a ≤ 0`: at most one limit cycle

Theorem 1.3 (i), (ii) of the paper. `H < 0` at a zero of `Δ` means `J = -2H > 0`.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- `9 P_a ≤ z P_d` on the whole line. -/
lemma nine_all (z : ℝ) :
    9 * ((z - 3) * Real.exp z + 2 * z + 3) ≤ z * ((z - 1) * Real.exp z + 1) := by
  rcases le_total 0 z with hz | hz
  · exact nine hz
  have d1 : ∀ z, HasDerivAt (fun z => (z ^ 2 - 8 * z + 17) * Real.exp z)
      ((z - 3) ^ 2 * Real.exp z) z := fun z => by
    refine ((((hasDerivAt_pow 2 z).sub ((hasDerivAt_id z).const_mul 8)).add_const 17).mul
      (Real.hasDerivAt_exp z)).congr_deriv ?_
    simp only [Pi.sub_apply, id]; push_cast; ring
  have m1 : Monotone (fun z : ℝ => (z ^ 2 - 8 * z + 17) * Real.exp z) :=
    monotone_of_deriv_nonneg (fun z => (d1 z).differentiableAt) fun z => by
      rw [(d1 z).deriv]; positivity
  have d2 : ∀ z, HasDerivAt (fun z => (z ^ 2 - 10 * z + 27) * Real.exp z - 17 * z)
      ((z ^ 2 - 8 * z + 17) * Real.exp z - 17) z := fun z => by
    refine (((((hasDerivAt_pow 2 z).sub ((hasDerivAt_id z).const_mul 10)).add_const 27).mul
      (Real.hasDerivAt_exp z)).sub ((hasDerivAt_id z).const_mul 17)).congr_deriv ?_
    simp only [Pi.sub_apply, id]; push_cast; ring
  have m2 : AntitoneOn (fun z : ℝ => (z ^ 2 - 10 * z + 27) * Real.exp z - 17 * z) (Iic 0) :=
    antitoneOn_of_deriv_nonpos (convex_Iic 0) (fun z _ => (d2 z).continuousAt.continuousWithinAt)
      (fun z _ => (d2 z).differentiableAt.differentiableWithinAt) fun z hz => by
        rw [(d2 z).deriv]
        have := m1 (show z ≤ (0 : ℝ) from (interior_subset hz : z ∈ Iic (0 : ℝ)))
        simp at this; linarith
  have := m2 (mem_Iic.2 hz) (mem_Iic.2 le_rfl) hz
  simp at this; linarith

/-- **Proposition 3.1**: `a < 0` and `9d + ae ≥ 0`. -/
theorem cert {D B f A : ℝ} (hf : 0 < f) (hA : A < 0) (h : 2 * A * B ≤ -9 * D) :
    ∀ T ∈ dom D B f A, Del D B f A T = 0 → HHH D B f A T < 0 := by
  by_cases hB : B = 0
  · subst hB; exact B0_sign (by linarith) hf hA
  intro T hT hz
  have X0 : 0 < √(2 * T) := Real.sqrt_pos.2 (by linarith [hT.1.1])
  have B2 : 0 < B ^ 2 := by positivity
  have zn : ∀ x, 0 < x → -B * x ^ 2 ≠ 0 := fun x hx =>
    mul_ne_zero (neg_ne_zero.2 hB) (pow_pos hx 2).ne'
  have pos : ∀ x, 0 < x → ∀ y ≠ 0,
      0 < Nn D B f A 1 (Ps D B f A) (Psx D B f A) (Psy D B f A) x y := fun x hx y hy => by
    rw [Nn_Ps hB hx]
    have x2 := pow_pos hx 2
    have h1 := mul_le_mul_of_nonpos_left (nine_all (-B * x ^ 2)) hA.le
    have h2 := Pd_pos (zn x hx)
    have h3 : 0 ≤ x ^ 2 * (-9 * D - 2 * A * B) * ((-B * x ^ 2 - 1) * Real.exp (-B * x ^ 2) + 1) :=
      mul_nonneg (mul_nonneg x2.le (by linarith)) h2.le
    have h4 : 0 < 3 * f * y ^ 2 * ((-B * x ^ 2 - 1) * Real.exp (-B * x ^ 2) + 1) :=
      mul_pos (by positivity) h2
    refine mul_pos (by positivity) ?_
    generalize (-B * x ^ 2 - 1) * Real.exp (-B * x ^ 2) + 1 = P at h1 h2 h3 h4 ⊢
    generalize (-B * x ^ 2 - 3) * Real.exp (-B * x ^ 2) + 2 * (-B * x ^ 2) + 3 = R at h1 ⊢
    nlinarith
  refine H_neg hT hz one_ne_zero (Ps_test hB D f A) ?_ (fun x hx y hy => (pos x hx.1 y hy).le)
    one_pos fun x hx _ y hy => pos x hx.1 y hy
  set X := √(2 * T)
  have := Real.add_one_lt_exp (zn X X0)
  have k : 0 < ka B X := div_pos (by linarith) (by positivity)
  simp only [Ps]
  have : 0 < ka B X * X ^ 4 := by positivity
  linarith

/-- For `a < 0` and `g₀ > 0` the forcing term changes sign once, or `Π` has three zeros above `-d`. -/
theorem neg_alt {D B f A : ℝ} (hA : A < 0) (h0 : 0 < g₀ D B f) :
    (∃ t₁, GSign1 (fun t => -1 * forcing D B f A t) t₁) ∨
      ∃ l m n, Three (-(2 * A)) (-D) (-B) f l m n := by
  have e : ∀ t, 0 < t → -1 * forcing D B f A t = forcing (-D) B (-f) (-A) t := fun t ht => by
    unfold forcing; ring
  have alt := alt_of_cubic (g := forcing (-D) B (-f) (-A)) (p₀ := g₀ (-D) B (-f)) (by unfold g₀ at h0 ⊢; nlinarith)
    (by have : 0 < -A := by linarith
        positivity : 0 < 2 * (-A) ^ 3 / 27) fun t ht => forcing_eq (-D) B (-f) (-A) ht.ne'
  rcases alt with ⟨t₁, a, b, c, d⟩ | ⟨t₁, s, t₂, h⟩
  · left
    refine ⟨t₁, a, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · refine b.subset ?_
      rintro t ⟨ht, h1⟩
      exact ⟨ht, by rw [← e t ht]; exact h1⟩
    · exact (e t ht.1).ge.trans' (c t ht)
    · exact (e t (a.trans ht)).le.trans (d t ht)
  · right
    have h20 : 0 < t₂ := h.1.trans (h.2.1.trans h.2.2.1)
    obtain ⟨a, b, hb, hba, s1, s2, s3⟩ := forcing_roots (by linarith : 0 < -A) h
    have w0 : 0 < 1 / t₂ := by positivity
    have A' : 0 < -A := by linarith
    have p1 : -A * (1 / t₂) < -A * b := mul_lt_mul_of_pos_left hb A'
    have p2 : -A * b < -A * a := mul_lt_mul_of_pos_left hba A'
    have p0 : 0 < -A * (1 / t₂) := mul_pos A' w0
    set x := -A * (1 / t₂)
    set y := -A * b
    set z := -A * a
    have hAn : A ≠ 0 := hA.ne
    refine ⟨D + x, D + y, D + z, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
    · have : 27 / (2 * -(2 * A)) = 27 / 4 * (1 / -A) := by field_simp; ring
      rw [this]; linarith
    · have : 9 / 2 * (-B - 5 * -D / -(2 * A)) = -(9 / 2) * B + 45 / 4 * (1 / -A) * D := by field_simp; ring
      rw [this]; linear_combination 2 * D * s1 + s2
    · have : 9 * (-D) ^ 2 / -(2 * A) = 9 / 2 * (1 / -A) * D ^ 2 := by field_simp
      rw [this]; linear_combination D ^ 2 * s1 + D * s2 + s3

/-- **Three sign changes of `g` exclude periodic orbits.** -/
theorem three_no_orbit {D B f A l m n : ℝ} (hf : 0 < f) (hA : A < 0) (he : 9 * -D < -(2 * A) * -B)
    (h : Three (-(2 * A)) (-D) (-B) f l m n) (O : Set (ℝ × ℝ)) : ¬ IsPeriodicOrbit (fld D B f A) O := by
  intro hO
  obtain ⟨P, τ, h', -⟩ := per_of_orbit hO
  obtain ⟨q, q0, p0, hq⟩ := h.exists_q (by linarith) hf he
  have p1 : 0 < -B * q + D * q ^ 2 - q ^ 3 - f := by linarith
  obtain ⟨y, hy, r⟩ := shear_ray h' hA.le q
  have bq : -(2 * A) * q < 1 := by
    have : 0 < q * y ^ 2 * (-B * q + D * q ^ 2 - q ^ 3 - f) := by positivity
    linarith
  refine shear h' hA.le q0 p1.le ?_
  have := hq bq
  have e : -(2 * A) * (-B - 2 * -D * q - 3 * q ^ 2) = -(2 * A) * (-B + 2 * D * q - 3 * q ^ 2) := by ring
  linarith

/-- **Proposition 3.6**: for `a ≤ 0`, `H < 0` at every zero of `Δ`, or there is no periodic orbit. -/
theorem neg_sign {D B f A : ℝ} (hf : 0 < f) (hA : A ≤ 0) :
    (∀ T ∈ dom D B f A, Del D B f A T = 0 → HHH D B f A T < 0) ∨ ∀ O, ¬ IsPeriodicOrbit (fld D B f A) O := by
  rcases hA.eq_or_lt with rfl | hA
  · rcases lt_or_ge 0 D with hD | hD
    · rcases le_or_gt (g₀ D B f) 0 with k | k
      · exact Or.inr (no_orbit_shear hD hf k le_rfl)
      · exact Or.inl fun T hT _ => H_neg_zero k.le hD hT
    · exact Or.inr (no_orbit_dpos hD hf le_rfl)
  · rcases le_or_gt (2 * A * B) (-9 * D) with h | h
    · exact Or.inl (cert hf hA h)
    rcases le_or_gt (g₀ D B f) 0 with k | k
    · have hD : 0 < D := by
        by_contra hD
        have hD := not_lt.1 hD
        have hB : B < 0 := by by_contra hB; nlinarith [mul_nonneg (neg_nonneg.2 hA.le) (not_lt.1 hB)]
        have a1 := mul_nonneg_of_nonpos_of_nonpos hB.le hD
        have a2 : 0 ≤ (-D) ^ 3 := pow_nonneg (by linarith) 3
        unfold g₀ at k; nlinarith
      exact Or.inr (no_orbit_shear hD hf k hA.le)
    · rcases neg_alt hA k with ⟨t₁, ht⟩ | ⟨l, m, n, h'⟩
      · exact Or.inl fun T hT _ => H_neg_of_sign hA ht hT
      · exact Or.inr (three_no_orbit hf hA (by linarith) h')

/-- `H < 0` for every periodic orbit with `a ≤ 0`; `T` is `X²/2` for its rightmost point `(X, 0)`. -/
theorem negJ {D B f A T : ℝ} {O : Set (ℝ × ℝ)} (hf : 0 < f) (hA : A ≤ 0) (h : Rel D B f A O T) :
    HHH D B f A T < 0 := by
  obtain ⟨hd, hz⟩ := h.zero
  exact (neg_sign hf hA).elim (fun k => k T hd hz) fun k => absurd h.orbit (k O)

/-- **`f > 0`, `a ≤ 0`: at most one periodic orbit.** -/
theorem nonpos_le_one (D B : ℝ) {f A : ℝ} (hf : 0 < f) (hA : A ≤ 0) : orb D B f A ≤ 1 :=
  (neg_sign hf hA).elim orb_le_one fun k => by
    rw [orb, eq_empty_of_forall_notMem (s := {O | IsPeriodicOrbit _ O}) fun O hO => k O hO]; simp

end Gasull3.Upper
