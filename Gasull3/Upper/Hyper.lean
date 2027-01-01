module

public import Gasull3.Upper.Floquet
public import Gasull3.Upper.Main
public import Gasull3.Hyperbolic

/-!
# Hyperbolicity of the limit cycles

The word "hyperbolic" in Theorems 1.1 and 1.3, Corollary 1.4 and Proposition 2.4 of the paper.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Gasull3.Upper

variable {D B f A T τ X : ℝ} {O : Set (ℝ × ℝ)} {P : ℝ → ℝ × ℝ}

lemma differentiable_fld (D B f A : ℝ) : Differentiable ℝ (fld D B f A) :=
  (contDiff_fld D B f A).differentiable one_ne_zero

lemma divergence_fld (D B f A : ℝ) (p : ℝ × ℝ) : divergence (fld D B f A) p = Sd D B f A p.1 p.2 := by
  have h1 : HasDerivAt (fun s => (fld D B f A (s, p.2)).1) 0 p.1 := hasDerivAt_const _ _
  have h2 : HasDerivAt (fun s => (fld D B f A (p.1, s)).2) (Sd D B f A p.1 p.2) p.2 := by
    have i := hasDerivAt_id p.2
    have := ((((i.const_mul (2 * A)).sub_const (p.1 ^ 3)).sub (i.const_mul (D * p.1 ^ 2))).sub
      ((hasDerivAt_pow 2 p.2).const_mul (B * p.1))).add ((hasDerivAt_pow 3 p.2).const_mul f)
    refine this.congr_deriv ?_
    simp only [Sd]; push_cast; ring
  rw [divergence_eq (differentiable_fld D B f A p) h1 h2, zero_add]

/-- A periodic function whose integral over one period is positive has a positive integral over any other. -/
lemma int_pos_of_periods {g : ℝ → ℝ} (hg : Continuous g) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : Function.Periodic g p)
    (h2 : Function.Periodic g q) (h : 0 < ∫ t in (0 : ℝ)..p, g t) : 0 < ∫ t in (0 : ℝ)..q, g t := by
  have lim := (h1.tendsto_atTop_intervalIntegral_of_pos h hp).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hq)
  by_contra hc
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_gt_atTop 0)).exists
  have e := h2.intervalIntegral_add_zsmul_eq n 0 fun _ _ => hg.intervalIntegrable _ _
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at e
  simp only [Function.comp_apply] at hn
  rw [e] at hn
  exact absurd hn (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (not_lt.1 hc)))

/-- The sign of the integral of the divergence over any period, for a periodic solution that starts at its
rightmost point `(X, 0)`. -/
theorem Per.sign_int (h : Per D B f A P τ) (hX : 0 < X) (h0 : P 0 = (X, 0)) (hm : ∀ t, (P t).1 ≤ X) :
    (HHH D B f A (X ^ 2 / 2) < 0 → 0 < ∫ t in (0 : ℝ)..τ, Sd D B f A (P t).1 (P t).2) ∧
    (0 < HHH D B f A (X ^ 2 / 2) → ∫ t in (0 : ℝ)..τ, Sd D B f A (P t).1 (P t).2 < 0) := by
  obtain ⟨s, t, hs, ht, anti, e⟩ := h.J_eq hX h0 hm
  have p1 : Function.Periodic (fun t => Sd D B f A (P t).1 (P t).2) (s + t) := fun r => by
    simp only [anti r, Sd, Prod.fst_neg, Prod.snd_neg]; ring
  have p2 : Function.Periodic (fun t => Sd D B f A (P t).1 (P t).2) τ := fun r => by simp only [h.per r]
  have e' : ∫ r in (0 : ℝ)..(s + t), Sd D B f A (P r).1 (P r).2 = -2 * HHH D B f A (X ^ 2 / 2) := by
    have := p1.intervalIntegral_add_eq (-s) 0
    rw [show -s + (s + t) = t by ring, zero_add] at this
    rw [← this, e]
  have st : 0 < s + t := by linarith
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (h.sol t).continuousAt
  have cS : Continuous fun t => Sd D B f A (P t).1 (P t).2 := by unfold Sd; fun_prop
  constructor
  · intro hH
    exact int_pos_of_periods cS st h.pos p1 p2 (by rw [e']; linarith)
  · intro hH
    have := int_pos_of_periods (g := fun t => -Sd D B f A (P t).1 (P t).2) cS.neg st h.pos (fun r => by
      have := p1 r; simp only at this ⊢; rw [this]) (fun r => by have := p2 r; simp only at this ⊢; rw [this])
      (by rw [intervalIntegral.integral_neg, e']; linarith)
    rw [intervalIntegral.integral_neg] at this
    linarith

/-- The same for an arbitrary parametrisation, if the sign of `H` is known. -/
theorem sign_param (hO : IsPeriodicOrbit (fld D B f A) O) {γ : ℝ → ℝ × ℝ} (hT : 0 < T)
    (h1 : IsSolution (fld D B f A) γ) (h2 : Function.Periodic γ T) (h3 : O = range γ) :
    ((∀ S, Rel D B f A O S → HHH D B f A S < 0) → 0 < ∫ t in (0 : ℝ)..T, divergence (fld D B f A) (γ t)) ∧
    ((∀ S, Rel D B f A O S → 0 < HHH D B f A S) → ∫ t in (0 : ℝ)..T, divergence (fld D B f A) (γ t) < 0) := by
  have h : Per D B f A γ T := by
    refine ⟨hT, h1, h2, ?_⟩
    obtain ⟨P, τ, -, -, -, ⟨s, t, hst⟩, e⟩ := hO
    have a1 : P s ∈ range γ := by rw [← h3, e]; exact mem_range_self s
    have a2 : P t ∈ range γ := by rw [← h3, e]; exact mem_range_self t
    obtain ⟨u, hu⟩ := a1
    obtain ⟨v, hv⟩ := a2
    exact ⟨u, v, by rw [hu, hv]; exact hst⟩
  obtain ⟨t₀, X, hX, e, hm⟩ := h.exists_max
  have h' : Per D B f A (fun t => γ (t + t₀)) T :=
    ⟨h.pos, fun t => HasDerivAt.comp_add_const t t₀ (h.sol _), fun t => by
      rw [show t + T + t₀ = t + t₀ + T by ring, h.per], by
      obtain ⟨s, t, k⟩ := h.nc
      exact ⟨s - t₀, t - t₀, by simpa using k⟩⟩
  have e0 : (fun t => γ (t + t₀)) 0 = (X, 0) := by simpa using e
  have hm' : ∀ t, ((fun t => γ (t + t₀)) t).1 ≤ X := fun t => hm _
  have rel : Rel D B f A O (X ^ 2 / 2) :=
    ⟨_, T, X, h', by rw [h3]; exact range_eq (a := t₀) (b := 0) h h' (by simp), hX, e0, hm', rfl⟩
  have k := h'.sign_int hX e0 hm'
  have p : Function.Periodic (fun t => Sd D B f A (γ t).1 (γ t).2) T := fun t => by simp only [h2 t]
  have i1 : ∫ t in (0 : ℝ)..T, Sd D B f A (γ (t + t₀)).1 (γ (t + t₀)).2 =
      ∫ t in (0 : ℝ)..T, Sd D B f A (γ t).1 (γ t).2 := by
    rw [intervalIntegral.integral_comp_add_right (fun t => Sd D B f A (γ t).1 (γ t).2) t₀, add_comm T t₀, zero_add]
    simpa using p.intervalIntegral_add_eq t₀ 0
  simp only [i1] at k
  simp only [divergence_fld]
  exact ⟨fun hs => k.1 (hs _ rel), fun hs => k.2 (hs _ rel)⟩

theorem repelling_of (hO : IsPeriodicOrbit (fld D B f A) O) (h : ∀ S, Rel D B f A O S → HHH D B f A S < 0) :
    IsRepelling (fld D B f A) O := ⟨hO, fun _ _ hT h1 h2 h3 => (sign_param hO hT h1 h2 h3).1 h⟩

theorem hyperbolic_of (hO : IsPeriodicOrbit (fld D B f A) O) (h : ∀ S, Rel D B f A O S → HHH D B f A S ≠ 0) :
    IsHyperbolic (fld D B f A) O := by
  have uniq : ∀ S S', Rel D B f A O S → Rel D B f A O S' → S = S' := by
    rintro S S' ⟨P, τ, X, p1, r1, x1, q1, m1, rfl⟩ ⟨Q, τ', X', p2, r2, x2, q2, m2, rfl⟩
    have a1 : X ≤ X' := by
      have : P 0 ∈ range Q := by rw [← r2, r1]; exact mem_range_self 0
      obtain ⟨t, ht⟩ := this
      have := m2 t; rwa [ht, q1] at this
    have a2 : X' ≤ X := by
      have : Q 0 ∈ range P := by rw [← r1, r2]; exact mem_range_self 0
      obtain ⟨t, ht⟩ := this
      have := m1 t; rwa [ht, q2] at this
    rw [le_antisymm a1 a2]
  obtain ⟨S, hS⟩ := exists_rel hO
  refine ⟨hO, fun γ T hT h1 h2 h3 => ?_⟩
  have k := sign_param hO hT h1 h2 h3
  rcases lt_or_gt_of_ne (h S hS) with n | n
  · exact (k.1 fun S' h' => by rw [uniq S' S h' hS]; exact n).ne'
  · exact (k.2 fun S' h' => by rw [uniq S' S h' hS]; exact n).ne

/-- **Theorem 1.3 (i)**: for `f > 0`, `a ≤ 0` every periodic orbit is hyperbolic and repelling. -/
theorem small_i_repelling {a d e f : ℝ} (hf : 0 < f) (ha : a ≤ 0) (hO : IsPeriodicOrbit (sysS a d e f) O) :
    IsRepelling (sysS a d e f) O := by
  rw [sysS_eq] at hO ⊢
  exact repelling_of hO fun S hS => negJ hf (by linarith) hS

/-- **Corollary 1.4**: the periodic orbit of the system of Problem 3(ii) is hyperbolic and repelling. -/
theorem problem_ii_repelling {d : ℝ} (hO : IsPeriodicOrbit (sysS 0 d 0 1) O) : IsRepelling (sysS 0 d 0 1) O :=
  small_i_repelling one_pos le_rfl hO

/-- **Proposition 2.4**: for `f = 0` every limit cycle is hyperbolic. -/
theorem f_zero_hyperbolic {D B A : ℝ} (hO : IsLimitCycle (fld D B 0 A) O) : IsHyperbolic (fld D B 0 A) O := by
  have sgn : ∀ ε : ℝ, (∀ x > 0, 0 < ε * (2 * A - D * x ^ 2)) → IsHyperbolic (fld D B 0 A) O := fun ε h => by
    obtain ⟨T, hT⟩ := exists_rel hO.1
    exact absurd hT.zero.2 (no_zero_sign (ε := ε) hT.zero.1 fun x hx y _ => by
      rw [zero_mul, add_zero]; exact h x hx.1)
  have main : 0 < A / D → IsHyperbolic (fld D B 0 A) O := fun h => by
    refine hyperbolic_of hO.1 fun S hS => ?_
    rcases f_zero_H B h with k | k
    · exact (k S hS.zero.1 hS.zero.2).ne
    · exact (k S hS.zero.1 hS.zero.2).ne'
  rcases lt_trichotomy A 0 with a | rfl | a <;> rcases lt_trichotomy D 0 with d | rfl | d
  · exact main (div_pos_of_neg_of_neg a d)
  · exact sgn (-1) fun x _ => by linarith
  · exact sgn (-1) fun x hx => by have := mul_pos d (pow_pos hx 2); linarith
  · exact sgn 1 fun x hx => by have := mul_neg_of_neg_of_pos d (pow_pos hx 2); linarith
  · exact absurd hO (f_zero_no_cycle B O)
  · exact sgn (-1) fun x hx => by have := mul_pos d (pow_pos hx 2); linarith
  · exact sgn 1 fun x hx => by have := mul_neg_of_neg_of_pos d (pow_pos hx 2); linarith
  · exact sgn 1 fun x _ => by linarith
  · exact main (div_pos a d)

/-- Three periodic orbits of the normal form, `f ≠ 0`, are hyperbolic. -/
theorem three_hyperbolic_fld {D B f A : ℝ} (hf : f ≠ 0) (h3 : 3 ≤ orb D B f A) (hO : IsPeriodicOrbit (fld D B f A) O) :
    IsHyperbolic (fld D B f A) O := by
  have pos : ∀ {D B f A : ℝ} {O : Set (ℝ × ℝ)}, 0 < f → 3 ≤ orb D B f A → IsPeriodicOrbit (fld D B f A) O →
      IsHyperbolic (fld D B f A) O := fun hf h3 hO => hyperbolic_of hO fun S hS => three_simple hf h3 hS
  rcases lt_or_gt_of_ne hf with h | h
  · -- `(x, y, t) ↦ (-x, y, -t)`
    set L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) with hL
    have La : ∀ p : ℝ × ℝ, L p = (-p.1, p.2) := fun p => by simp [hL]
    have hc : ∀ p, fld (-1 * D) ((-1) ^ 2 * B) ((-1) ^ 3 * f) (A / -1) (L p) = (-1 : ℝ) • L (fld D B f A p) := fun p => by
      rw [La, La]
      ext <;> simp only [fld, gg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hO' : IsPeriodicOrbit (fld (-1 * D) ((-1) ^ 2 * B) ((-1) ^ 3 * f) (A / -1)) (L '' O) :=
      orbit_image L (V := fun p => (-1 : ℝ) • fld D B f A p) (fun p => by rw [hc, map_smul])
        (orbit_time (V := fld D B f A) (by norm_num) (fun _ => rfl) hO)
    exact IsHyperbolic.of_image L (by norm_num) hc (differentiable_fld D B f A) hO
      (pos (by linarith) (h3.trans (orb_scale (by norm_num) D B f A)) hO')
  · exact pos h h3 hO

/-- **Theorem 1.1, second part.** If a system of Gasull's family has three limit cycles, they are
hyperbolic. -/
theorem three_hyperbolic {a b c d e f : ℝ} (h3 : 3 ≤ {O | IsLimitCycle (Gasull3.family a b c d e f) O}.encard)
    (hO : IsLimitCycle (Gasull3.family a b c d e f) O) : IsHyperbolic (Gasull3.family a b c d e f) O := by
  by_cases h : b = 0 ∨ kap a b c d e f ≤ 0
  · exact absurd hO.1 (no_orbit h O)
  rw [not_or, not_le] at h
  obtain ⟨L, hL⟩ := family_conj h.1 h.2
  have h3' := h3.trans (family_le_normal h.1 h.2)
  set D' := -(d - 2 * a * e / b + 3 * a ^ 2 * f / b ^ 2) / kap a b c d e f
  set B' := -(e / b - 3 * a * f / b ^ 2) / kap a b c d e f
  have hV : Differentiable ℝ (Gasull3.family a b c d e f) := by unfold Gasull3.family; fun_prop
  have hO' := limitCycle_image L hL hO
  refine IsHyperbolic.of_image (W := fld D' B' (f / b ^ 2 / kap a b c d e f) (a / 2)) L one_ne_zero (fun p => by rw [hL, one_smul]) hV hO.1 ?_
  by_cases hf : f / b ^ 2 / kap a b c d e f = 0
  · rw [hf] at h3' ; exact absurd (h3'.trans (f_zero_le D' B' (a / 2))) (by norm_num)
  · exact three_hyperbolic_fld hf (h3'.trans (cyc_le_orb _ _ _ _)) hO'.1

end Gasull3.Upper
