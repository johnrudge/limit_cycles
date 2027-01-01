module

public import Gasull3.Upper.Wall
public import Gasull3.Upper.NegA

/-!
# The zeros of `H`

Proposition 4.3 of the paper: `H` has at most two zeros, hence by Rolle's theorem `Δ` has at most three.
Once `W(·, T) ≥ 0`, `W > 0` for all larger `T` (`stay`, `stay_pos`). So there is no zero of `H` after
one with `H_T ≥ 0`.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- Under the hypotheses of `stay`, `w > 0` for `T > T₀`. -/
theorem stay_pos {w : ℝ × ℝ → ℝ} {x₂ T₀ T₃ : ℝ} (hx₂ : 0 < x₂) (h0 : ∀ x ∈ Ioc 0 x₂, 0 ≤ w (x, T₀))
    (ch : ∀ T ∈ Icc T₀ T₃, ∀ x ∈ Icc 0 x₂, ∃ G, Sm G (x, T) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (x, T), 0 < p.1 → w p = G p) ∧
      ((∀ y ∈ Ioc 0 x₂, 0 ≤ w (y, T)) → G (x, T) = 0 → 0 < dy G (x, T))) :
    ∀ T ∈ Ioc T₀ T₃, ∀ x ∈ Icc 0 x₂, ∃ G, Sm G (x, T) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (x, T), 0 < p.1 → w p = G p) ∧ 0 < G (x, T) := by
  intro T hT x hx
  have st := stay hx₂ h0 ch
  have hT' : T ∈ Icc T₀ T₃ := ⟨hT.1.le, hT.2⟩
  obtain ⟨G, sG, e, hG⟩ := ch T hT' x hx
  refine ⟨G, sG, e, ?_⟩
  -- `G ≥ 0` on the vertical line below `T`
  have low : ∀ᶠ r in 𝓝[<] T, 0 ≤ G (x, r) := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e.and (sG.ev.mono fun p h => h.continuousAt))
    filter_upwards [Ioo_mem_nhdsLT (max_lt hT.1 (by linarith : T - ε < T))] with r hr
    have r1 : T₀ < r := (le_max_left _ _).trans_lt hr.1
    have r2 : T - ε < r := (le_max_right _ _).trans_lt hr.1
    have inb : ((x, r) : ℝ × ℝ) ∈ Metric.ball ((x, T) : ℝ × ℝ) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hε, ?_⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> simp only <;> linarith [hr.2]
    have hr' : r ∈ Icc T₀ T₃ := ⟨r1.le, hr.2.le.trans hT.2⟩
    rcases hx.1.eq_or_lt with h | h
    · subst h
      have l := (hb _ inb).2.tendsto.comp (tendsto_line r)
      refine ge_of_tendsto l ?_
      filter_upwards [(tendsto_line r).eventually (Metric.isOpen_ball.mem_nhds inb), Ioo_mem_nhdsGT hx₂] with s h1 h2
      simp only [Function.comp_apply]
      rw [← (hb _ h1).1 h2.1]; exact st r hr' s ⟨h2.1, h2.2.le⟩
    · rw [← (hb _ inb).1 h]; exact st r hr' x ⟨h, hx.2⟩
  have d := hasDerivAt_y (p := (x, T)) sG.diff
  have G0 : 0 ≤ G (x, T) := ge_of_tendsto (d.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))) low
  refine lt_of_le_of_ne G0 fun h => ?_
  have hd := hG (st T hT') h.symm
  obtain ⟨-, ε, hε, hb⟩ := neg_deriv_signs (H := fun r => -G (x, r)) d.neg (by simp only [← h, neg_zero]) (by linarith)
  obtain ⟨r, h1, h2⟩ := (low.and (Ioo_mem_nhdsLT (by linarith : T - ε < T))).exists
  have := hb r h2.1 h2.2
  linarith

/-- If there is no zero of `H` after one with `H_T ≥ 0`, then `H` has at most two zeros. -/
theorem zeros_le_two {H : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hd : ∀ T ∈ I, ∃ d, HasDerivAt H d T)
    (last : ∀ T₀ ∈ I, H T₀ = 0 → (∀ d, HasDerivAt H d T₀ → 0 ≤ d) → ∀ T ∈ I, T₀ < T → H T ≠ 0) :
    ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x < y → y < z → H x = 0 → H y = 0 → H z ≠ 0 := by
  intro x hx y hy z hz hxy hyz h1 h2 h3
  have dn : ∀ {u v}, u ∈ I → v ∈ I → u < v → H u = 0 → H v = 0 → ∃ d < 0, HasDerivAt H d u := by
    intro u v hu hv huv k1 k2
    by_contra hc
    push Not at hc
    exact last u hu k1 (fun d hdd => by by_contra h; exact hc d (not_le.1 h) hdd) v hv huv k2
  have cont : ∀ t ∈ I, ContinuousAt H t := fun t ht => by obtain ⟨d, h⟩ := hd t ht; exact h.continuousAt
  obtain ⟨d1, n1, k1⟩ := dn hx hy hxy h1 h2
  obtain ⟨d2, n2, k2⟩ := dn hy hz hyz h2 h3
  by_cases hall : ∀ t ∈ Icc x z, H t = 0 → ∃ d < 0, HasDerivAt H d t
  · have hs : Icc x z ⊆ I := fun t ht => hI.out hx hz ht
    exact absurd h2 (neg_after ordConnected_Icc (fun t ht => cont t (hs ht)) hall ⟨le_rfl, (hxy.trans hyz).le⟩
      ⟨hxy.le, hyz.le⟩ hxy h1.le).ne
  · push Not at hall
    obtain ⟨t, ht, t0, htd⟩ := hall
    have htI := hI.out hx hz ht
    have hl := last t htI t0 fun d hdd => by by_contra h; exact htd d (not_le.1 h) hdd
    rcases ht.2.eq_or_lt with e | e
    · -- `t = z`: a zero with nonnegative derivative between `x` and `y`
      by_cases hall2 : ∀ s ∈ Icc x y, H s = 0 → ∃ d < 0, HasDerivAt H d s
      · have hs : Icc x y ⊆ I := fun t ht => hI.out hx hy ht
        exact absurd h2 (neg_after ordConnected_Icc (fun t ht => cont t (hs ht)) hall2 ⟨le_rfl, hxy.le⟩
          ⟨hxy.le, le_rfl⟩ hxy h1.le).ne
      · push Not at hall2
        obtain ⟨s, hs, s0, hsd⟩ := hall2
        exact last s (hI.out hx hy hs) s0 (fun d hdd => by by_contra h; exact hsd d (not_le.1 h) hdd) z hz
          (hs.2.trans_lt hyz) h3
    · exact hl z hz e h3

namespace Family
variable {D B f A : ℝ} {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ}

/-- **After a zero of `H` with `H_T ≥ 0` there is no further zero.** -/
theorem H_last (F : Family D B f A I Vp Vm) (hA : 0 < A) {t₁ u t₂ : ℝ}
    (hg : GSign3 (forcing D B f A) t₁ u t₂) (key : Key D B f A t₂) :
    ∀ T₀ ∈ I, HH Vp Vm T₀ = 0 → (∀ d, HasDerivAt (HH Vp Vm) d T₀ → 0 ≤ d) →
      ∀ T ∈ I, T₀ < T → HH Vp Vm T ≠ 0 := by
  intro T₀ hT0 h0 hd T hT h0T hz
  have hT₂ : t₂ < T₀ := by
    by_contra hc
    obtain ⟨d, h1, h2⟩ := (F.fixedParam hA).downBefore hg T₀ hT0 (not_lt.1 hc) h0
    exact absurd (hd d h2) (not_le.2 h1)
  -- `W(0, T) > 0`
  obtain ⟨x₂, x20, -, tx, hc⟩ := F.W_contact hA hT0 hT hg hT₂ key
  obtain ⟨G, sG, e, Gp⟩ := stay_pos x20 (w := fun p => W Vp Vm (p.1 ^ 2 / 2, p.2))
    (fun x hx => F.W_start hA hT0 hg hT₂ h0 hd _ ⟨(tx x hx).1, (tx x hx).2.trans_lt hT₂⟩) hc T ⟨h0T, le_rfl⟩ 0 ⟨le_rfl, x20.le⟩
  obtain ⟨G', κ, sG', -, e', d, h1, h2⟩ := F.W_zero_chart hT
  have same : G' (0, T) = G (0, T) := by
    refine tendsto_nhds_unique sG'.line (sG.line.congr' ?_)
    filter_upwards [(tendsto_line T).eventually e, (tendsto_line T).eventually e', self_mem_nhdsWithin] with s k1 k2 k3
    rw [← k1 k3, ← (k2 k3).1]
  have dp : 0 < d := (same ▸ Gp).trans_le (h2 hz.le)
  -- but `H ≥ 0` before `T`
  have st := F.H_stay hA hg key T₀ hT0 h0 hd
  obtain ⟨-, ε, hε, hb⟩ := neg_deriv_signs (H := fun r => -HH Vp Vm r) h1.neg (by simp only [hz, neg_zero]) (by linarith)
  have m1 : max ((T₀ + T) / 2) (T - ε / 2) < T := max_lt (by linarith) (by linarith)
  have m2 : T₀ < max ((T₀ + T) / 2) (T - ε / 2) := lt_max_of_lt_left (by linarith)
  have k1 := hb _ ((by linarith : T - ε < T - ε / 2).trans_le (le_max_right _ _)) m1
  have k2 := st _ (F.ord.out hT0 hT ⟨m2.le, m1.le⟩) m2
  linarith

/-- **Proposition 4.3.** `H` has at most two zeros if `g` has three sign changes and the inequality
of Lemma 4.4 holds. -/
theorem zeros_three (F : Family D B f A I Vp Vm) (hA : 0 < A) {t₁ u t₂ : ℝ}
    (hg : GSign3 (forcing D B f A) t₁ u t₂) (key : Key D B f A t₂) :
    ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x < y → y < z → HH Vp Vm x = 0 → HH Vp Vm y = 0 → HH Vp Vm z ≠ 0 :=
  zeros_le_two F.ord (fun T hT => by obtain ⟨d, h, -⟩ := F.H_der hT; exact ⟨d, h⟩) (F.H_last hA hg key)

end Family

/-- `a > 0`, `D > 0`, `g₀ < 0`: at most two zeros of `H`. -/
theorem H_zeros {D B f A : ℝ} (hD : 0 < D) (hf : 0 < f) (hA : 0 < A) (h0 : g₀ D B f < 0) :
    ∀ x ∈ dom D B f A, ∀ y ∈ dom D B f A, ∀ z ∈ dom D B f A, x < y → y < z →
      HHH D B f A x = 0 → HHH D B f A y = 0 → HHH D B f A z ≠ 0 := by
  have F := family_dom (D := D) (B := B) (f := f) (A := A)
  rcases alt_of_cubic h0 (by positivity : 0 < 2 * A ^ 3 / 27) (fun t ht => forcing_eq D B f A ht.ne') with
    ⟨t₁, hg⟩ | ⟨t₁, u, t₂, hg⟩
  · exact fun x hx _ _ _ _ _ _ h1 => absurd h1 (((F.fixedParam hA).tip x hx).H_pos_of_gSign1 hg).ne'
  · exact F.zeros_three hA hg (key_sym hA hD hf hg)

/-- `a > 0`, `D > 0`, `g₀ < 0`: at most three periodic orbits. -/
theorem three_of_neg {D B f A : ℝ} (hD : 0 < D) (hf : 0 < f) (hA : 0 < A) (h0 : g₀ D B f < 0) :
    orb D B f A ≤ 3 := by
  have P := (family_dom (D := D) (B := B) (f := f) (A := A)).fixedParam hA
  exact (orb_le_zeros D B f A).trans (rolle_three P.ord P.deriv_sign (H_zeros hD hf hA h0))

/-- **`f > 0`: at most three periodic orbits.** -/
theorem orb_le_three (D B A : ℝ) {f : ℝ} (hf : 0 < f) : orb D B f A ≤ 3 := by
  rcases le_or_gt A 0 with hA | hA
  · exact (nonpos_le_one D B hf hA).trans (by norm_num)
  rcases le_or_gt D 0 with hD | hD
  · rw [orb, eq_empty_of_forall_notMem (s := {O | IsPeriodicOrbit _ O}) fun O hO => no_orbit_dpos hD hf hA.le O hO]
    simp
  rcases le_or_gt 0 (g₀ D B f) with h | h
  · exact (two_of_nonneg hD hf hA h).trans (by norm_num)
  · exact three_of_neg hD hf hA h

/-- **If there are three periodic orbits, `H ≠ 0` at each of them** (`J = -2H`, so they are hyperbolic). -/
theorem three_simple {D B f A T : ℝ} {O : Set (ℝ × ℝ)} (hf : 0 < f) (h3 : 3 ≤ orb D B f A) (h : Rel D B f A O T) :
    HHH D B f A T ≠ 0 := by
  have no : ∀ {n : ℕ∞}, n < 3 → ¬ orb D B f A ≤ n := fun hn hc => absurd (h3.trans hc) (not_le.2 hn)
  have hA : 0 < A := by
    by_contra hA; exact no (by norm_num) (nonpos_le_one D B hf (not_lt.1 hA))
  have hD : 0 < D := by
    by_contra hD; exact no_orbit_dpos (not_lt.1 hD) hf hA.le O h.orbit
  have h0 : g₀ D B f < 0 := by
    by_contra h0; exact no (by norm_num) (two_of_nonneg hD hf hA (not_lt.1 h0))
  have P := (family_dom (D := D) (B := B) (f := f) (A := A)).fixedParam hA
  obtain ⟨hd, hz⟩ := h.zero
  exact rolle_simple P.ord P.deriv_sign (H_zeros hD hf hA h0) (h3.trans (orb_le_zeros D B f A)) hd hz

end Gasull3.Upper
