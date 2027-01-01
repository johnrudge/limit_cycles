module

public import Gasull3.Upper.OneRoot

/-!
# Periodic orbits and zeros of `Δ`

The bounds for periodic orbits instead of limit cycles, and Rolle's theorem (Lemma 2.5 of the paper).
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

variable {D B f A T : ℝ} {O : Set (ℝ × ℝ)}

/-- The number of periodic orbits of the normal form. -/
noncomputable def orb (D B f A : ℝ) : ℕ∞ := {O | IsPeriodicOrbit (fld D B f A) O}.encard

lemma cyc_le_orb (D B f A : ℝ) : cyc D B f A ≤ orb D B f A := encard_le_encard fun _ h => h.1

lemma Rel.zero (h : Rel D B f A O T) : T ∈ dom D B f A ∧ Del D B f A T = 0 := by
  obtain ⟨P, τ, X, h, -, hX, h0, hm, rfl⟩ := h
  exact h.zero hX h0 hm

lemma Rel.orbit (h : Rel D B f A O T) : IsPeriodicOrbit (fld D B f A) O := by
  obtain ⟨P, τ, X, h, rfl, -⟩ := h
  exact ⟨P, τ, h.pos, h.sol, h.per, h.nc, rfl⟩

lemma orbit_zero (h : IsPeriodicOrbit (fld D B f A) O) : ∃ T ∈ dom D B f A, Del D B f A T = 0 := by
  obtain ⟨T, hT⟩ := exists_rel h
  exact ⟨T, hT.zero.1, hT.zero.2⟩

/-- There are at most as many periodic orbits as zeros of `Δ`. -/
theorem orb_le_zeros (D B f A : ℝ) : orb D B f A ≤ {T ∈ dom D B f A | Del D B f A T = 0}.encard := by
  classical
  set F : Set (ℝ × ℝ) → ℝ := fun O => if h : IsPeriodicOrbit (fld D B f A) O then (exists_rel h).choose else 0
  have hF : ∀ O, IsPeriodicOrbit (fld D B f A) O → Rel D B f A O (F O) := fun O h => by
    simp only [F, dite_eq_left h]; exact (exists_rel h).choose_spec
  refine encard_le_encard_of_injOn (f := F) (fun O h => (hF O h).zero) ?_
  intro O₁ h1 O₂ h2 e
  obtain ⟨P, τ, X, p1, r1, x1, q1, _, t1⟩ := hF O₁ h1
  obtain ⟨Q, τ', X', p2, r2, x2, q2, _, t2⟩ := hF O₂ h2
  have : X = X' := by
    have : X ^ 2 = X' ^ 2 := by linarith
    exact (sq_eq_sq₀ x1.le x2.le).1 this
  subst this
  rw [r1, r2]; exact range_eq p1 p2 (q1.trans q2.symm)

/-- A scaling carries periodic orbits to periodic orbits. -/
theorem orb_map {α : ℝ} (hα : α ≠ 0) (D B f A : ℝ) : ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ O,
    IsPeriodicOrbit (fld D B f A) O → IsPeriodicOrbit (fld (α * D) (α ^ 2 * B) (α ^ 3 * f) (A / α)) (L '' O) := by
  set L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 α⁻¹ (inv_ne_zero hα))).prodCongr
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (α⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hα)))) with hL
  have La : ∀ p : ℝ × ℝ, L p = (p.1 * α⁻¹, p.2 * α⁻¹ ^ 2) := fun p => by simp [hL]
  refine ⟨L, fun O h => orbit_image L (fun p => ?_) (orbit_time (V := fld D B f A)
    (W := fun p => α⁻¹ • fld D B f A p) (inv_ne_zero hα) (fun _ => rfl) h)⟩
  rw [La, La]
  simp only [fld, gg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ext
  · simp only; ring
  · simp only; field_simp

theorem orb_scale {α : ℝ} (hα : α ≠ 0) (D B f A : ℝ) :
    orb D B f A ≤ orb (α * D) (α ^ 2 * B) (α ^ 3 * f) (A / α) := by
  obtain ⟨L, hL⟩ := orb_map hα D B f A
  exact encard_le_encard_of_injOn (f := fun O => L '' O) (fun O h => hL O h) (image_injective.2 L.injective).injOn

/-- If `H < 0` at all zeros of `Δ`, there is at most one periodic orbit. -/
theorem orb_le_one (h : ∀ T ∈ dom D B f A, Del D B f A T = 0 → HHH D B f A T < 0) : orb D B f A ≤ 1 := by
  refine (orb_le_zeros D B f A).trans (encard_le_one_iff_subsingleton.2 ?_)
  have F := family_dom (D := D) (B := B) (f := f) (A := A)
  have hd : ∀ T ∈ dom D B f A, ∃ m > 0, HasDerivAt (Del D B f A) (m * HHH D B f A T) T := F.D_der
  have key : ∀ x y, x ∈ dom D B f A → y ∈ dom D B f A → Del D B f A x = 0 → Del D B f A y = 0 →
      ¬ x < y := by
    intro x y hx hy zx zy hxy
    have := neg_after F.ord (fun T hT => by obtain ⟨m, _, k⟩ := hd T hT; exact k.continuousAt) (fun T hT hz => by
      obtain ⟨m, hm, k⟩ := hd T hT
      exact ⟨_, mul_neg_of_pos_of_neg hm (h T hT hz), k⟩) hx hy hxy zx.le
    linarith
  rintro x ⟨hx, zx⟩ y ⟨hy, zy⟩
  exact le_antisymm (not_lt.1 (key y x hy hx zy zx)) (not_lt.1 (key x y hx hy zx zy))

lemma no_orbit_of (h : ∀ T ∈ dom D B f A, Del D B f A T ≠ 0) (O : Set (ℝ × ℝ)) :
    ¬ IsPeriodicOrbit (fld D B f A) O := fun hO => by
  obtain ⟨T, h1, h2⟩ := orbit_zero hO; exact h T h1 h2

/-- **`f > 0`, `d ≥ 0`, `a ≥ 0`: no periodic orbit.** -/
theorem no_orbit_dpos (hD : D ≤ 0) (hf : 0 < f) (hA : 0 ≤ A) (O : Set (ℝ × ℝ)) :
    ¬ IsPeriodicOrbit (fld D B f A) O := by
  refine no_orbit_of (fun T hT => no_zero_sign (ε := 1) hT fun x hx y hy => ?_) O
  have h1 : 0 ≤ -D * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  have h2 : 0 < f * y ^ 2 := by positivity
  linarith

/-! ### Rolle's theorem -/

theorem rolle {Δ H : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hΔ : DerivSign Δ H I) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (hab : a < b) (h1 : Δ a = 0) (h2 : Δ b = 0) : ∃ c ∈ I, a < c ∧ c < b ∧ H c = 0 := by
  have hs : Icc a b ⊆ I := fun t ht => hI.out ha hb ht
  obtain ⟨c, hc, e⟩ := exists_deriv_eq_zero hab
    (fun t ht => by obtain ⟨_, _, hd⟩ := hΔ t (hs ht); exact hd.continuousAt.continuousWithinAt) (h1.trans h2.symm)
  have hcI := hs ⟨hc.1.le, hc.2.le⟩
  obtain ⟨m, hm, hd⟩ := hΔ c hcI
  rw [hd.deriv] at e
  exact ⟨c, hcI, hc.1, hc.2, (mul_eq_zero.1 e).resolve_left hm.ne'⟩

/-- A set of reals with more than `n` elements contains `n + 1` of them in increasing order. -/
lemma increasing {S : Set ℝ} {n : ℕ} (h : ¬ S.encard ≤ n) : ∃ e : Fin (n + 1) → ℝ, StrictMono e ∧ ∀ i, e i ∈ S := by
  have hc : ((n + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    have := Order.add_one_le_of_lt (not_le.1 h); exact_mod_cast this
  obtain ⟨S', hS, hcard⟩ := exists_subset_encard_eq hc
  have fin : S'.Finite := finite_of_encard_eq_coe hcard
  have card : fin.toFinset.card = n + 1 := by
    have := fin.encard_eq_coe_toFinset_card
    rw [hcard] at this; exact_mod_cast this.symm
  exact ⟨fin.toFinset.orderEmbOfFin card, (fin.toFinset.orderEmbOfFin card).strictMono, fun i =>
    hS (fin.mem_toFinset.1 (Finset.orderEmbOfFin_mem fin.toFinset card i))⟩

/-- `H` has at most one zero, so `Δ` has at most two. -/
theorem rolle_two {Δ H : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hΔ : DerivSign Δ H I)
    (h : ∀ x ∈ I, ∀ y ∈ I, x < y → H x = 0 → H y ≠ 0) : {T ∈ I | Δ T = 0}.encard ≤ 2 := by
  by_contra hc
  obtain ⟨e, mono, mem⟩ := increasing (n := 2) hc
  obtain ⟨a, ha, a1, a2, a0⟩ := rolle hI hΔ (mem 0).1 (mem 1).1 (mono (by decide)) (mem 0).2 (mem 1).2
  obtain ⟨b, hb, b1, b2, b0⟩ := rolle hI hΔ (mem 1).1 (mem 2).1 (mono (by decide)) (mem 1).2 (mem 2).2
  exact h a ha b hb (a2.trans b1) a0 b0

/-- `H` has at most two zeros, so `Δ` has at most three. -/
theorem rolle_three {Δ H : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hΔ : DerivSign Δ H I)
    (h : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x < y → y < z → H x = 0 → H y = 0 → H z ≠ 0) :
    {T ∈ I | Δ T = 0}.encard ≤ 3 := by
  by_contra hc
  obtain ⟨e, mono, mem⟩ := increasing (n := 3) hc
  obtain ⟨a, ha, a1, a2, a0⟩ := rolle hI hΔ (mem 0).1 (mem 1).1 (mono (by decide)) (mem 0).2 (mem 1).2
  obtain ⟨b, hb, b1, b2, b0⟩ := rolle hI hΔ (mem 1).1 (mem 2).1 (mono (by decide)) (mem 1).2 (mem 2).2
  obtain ⟨c, hc, c1, c2, c0⟩ := rolle hI hΔ (mem 2).1 (mem 3).1 (mono (by decide)) (mem 2).2 (mem 3).2
  exact h a ha b hb c hc (a2.trans b1) (b2.trans c1) a0 b0 c0

/-- If `Δ` has three zeros and `H` at most two, then `H ≠ 0` at the zeros of `Δ`. -/
theorem rolle_simple {Δ H : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hΔ : DerivSign Δ H I)
    (h : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x < y → y < z → H x = 0 → H y = 0 → H z ≠ 0)
    (h3 : 3 ≤ {T ∈ I | Δ T = 0}.encard) {T : ℝ} (hT : T ∈ I) (hz : Δ T = 0) : H T ≠ 0 := by
  intro h0
  obtain ⟨e, mono, mem⟩ := increasing (S := {T ∈ I | Δ T = 0}) (n := 2) fun hc =>
    absurd (h3.trans hc) (by decide)
  obtain ⟨a, ha, a1, a2, a0⟩ := rolle hI hΔ (mem 0).1 (mem 1).1 (mono (by decide)) (mem 0).2 (mem 1).2
  obtain ⟨b, hb, b1, b2, b0⟩ := rolle hI hΔ (mem 1).1 (mem 2).1 (mono (by decide)) (mem 1).2 (mem 2).2
  have card : (range e).encard = 3 := by
    rw [← image_univ, mono.injective.encard_image, encard_univ]; simp
  have eq : range e = {T ∈ I | Δ T = 0} :=
    (finite_range e).eq_of_subset_of_encard_le (range_subset_iff.2 mem) (by rw [card]; exact rolle_three hI hΔ h)
  obtain ⟨i, rfl⟩ : T ∈ range e := by rw [eq]; exact ⟨hT, hz⟩
  fin_cases i
  · exact h _ hT a ha b hb a1 (a2.trans b1) h0 a0 b0
  · exact h a ha _ hT b hb a2 b1 a0 h0 b0
  · exact h a ha b hb _ hT (a2.trans b1) b2 a0 b0 h0

/-- Signs `+` or `+,-,+` of `g`, `a > 0`: every zero of `H` is strictly downward (Lemma 4.1 (i)), so there
is at most one, and at most two periodic orbits. -/
theorem orb_two_of_up (hA : 0 < A) (up : FinZeros (forcing D B f A) ∧ ((∀ t, 0 < t → 0 ≤ forcing D B f A t) ∨
      ∃ t₁ s, 0 < t₁ ∧ t₁ < s ∧ (∀ t ∈ Ioo 0 t₁, 0 ≤ forcing D B f A t) ∧
      (∀ t ∈ Ioo t₁ s, forcing D B f A t ≤ 0) ∧ ∀ t, s < t → 0 ≤ forcing D B f A t)) : orb D B f A ≤ 2 := by
  have P := (family_dom (D := D) (B := B) (f := f) (A := A)).fixedParam hA
  refine (orb_le_zeros D B f A).trans (rolle_two P.ord P.deriv_sign fun x hx y hy hxy h1 => ?_)
  refine (neg_after P.ord P.H_cont (fun T hT hz => P.H_down T hT hz ?_) hx hy hxy h1.le).ne
  have d := P.tip T hT
  obtain ⟨hf, h | ⟨t₁, s, h1, h2, h3, h4, h5⟩⟩ := up
  · exact absurd (d.start d.T_pos hf fun t ht => h t ht.1).1 (lt_irrefl _)
  · exact d.Y_neg_core h1 h2 hf h3 h4 (fun t ht => h5 t ht.1) hz

/-- `a > 0`, `D > 0`, `g₀ ≥ 0`: at most two periodic orbits. -/
theorem two_of_nonneg (hD : 0 < D) (hf : 0 < f) (hA : 0 < A) (h0 : 0 ≤ g₀ D B f) : orb D B f A ≤ 2 := by
  have K : 0 < 2 * A ^ 3 / 27 := by positivity
  rcases h0.eq_or_lt with h | h
  · have h' := h.symm
    unfold g₀ at h'
    have e : D / 6 - B * A / 3 + 2 * D ^ 2 * A / 9 = D / 6 + A * (f + 4 * D ^ 3 / 27) / D := by
      field_simp; linear_combination (-4374 * A) * h'
    refine orb_two_of_up hA (up_core (n := 0) (b := -A / 2 - 2 * D * A ^ 2 / 9) le_rfl
      (by rw [e]; positivity : 0 < D / 6 - B * A / 3 + 2 * D ^ 2 * A / 9) K fun t ht => ?_)
    rw [forcing_eq D B f A ht.ne', ← h]; ring
  · exact orb_two_of_up hA (up_of_cubic h K fun t ht => forcing_eq D B f A ht.ne')

end Gasull3.Upper
