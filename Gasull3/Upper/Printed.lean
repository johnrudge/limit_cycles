module

public import Gasull3.Upper.Var
public import Gasull3.Upper.Wall

/-!
# Two lemmas in the form printed in the paper

* `Per.half`: Lemma 2.3, for functions on the plane.
* `Family.second_ii`, `Family.second_iv`: `W(0,T) = H_T + ρ(0,T) sinh H`, and `H_T = 2 ∫₀ᵀ ρ' sinh Y dt` if `H = 0`.

The proof of the upper bound uses the versions for the two arcs (`H_neg`, `H_pos`) and the monotonicity of `W`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Gasull3.Upper

variable {D B f A τ X : ℝ} {P : ℝ → ℝ × ℝ}

/-- **Lemma 2.3.** `s` is the time for half of the orbit, `G` and `k` are even functions on the plane, and `G'` is the
derivative of `G` along the orbit. -/
theorem Per.half (h : Per D B f A P τ) (hX : 0 < X) (h0 : P 0 = (X, 0)) (hm : ∀ t, (P t).1 ≤ X) :
    ∃ s > 0, (∀ t, P (t + s) = -P t) ∧ ∀ (G k : ℝ × ℝ → ℝ) (G' : ℝ → ℝ), Continuous k → (∀ p, G (-p) = G p) →
      (∀ p, k (-p) = k p) → (∀ t, HasDerivAt (fun t => G (P t)) (G' t) t) → 0 < G (X, 0) →
      ((∀ t, 0 ≤ k (P t) * G (P t) - G' t) → (∃ t, k (P t) * G (P t) - G' t ≠ 0) → 0 < ∫ t in (0 : ℝ)..s, k (P t)) ∧
      ((∀ t, k (P t) * G (P t) - G' t ≤ 0) → (∃ t, k (P t) * G (P t) - G' t ≠ 0) → ∫ t in (0 : ℝ)..s, k (P t) < 0) := by
  obtain ⟨s₁, t₁, hs, ht, anti, -⟩ := h.J_eq hX h0 hm
  refine ⟨s₁ + t₁, by linarith, anti, fun G k G' ck eG ek dG G0 => ?_⟩
  set s := s₁ + t₁ with hsd
  have s0 : 0 < s := by linarith
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (h.sol t).continuousAt
  have cg : Continuous fun t => k (P t) := ck.comp cP
  set K : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, k (P r) with hK
  have dK : ∀ t, HasDerivAt K (k (P t)) t := fun t => intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable _ _) (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  have K0 : K 0 = 0 := intervalIntegral.integral_same
  have pk : Function.Periodic (fun t => k (P t)) s := fun t => by simp only [anti t, ek]
  have Ks : ∀ t, K (t + s) = K t + K s := fun t => by
    have e := pk.intervalIntegral_add_eq t 0
    rw [zero_add] at e
    simp only [hK]
    rw [← e, intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
  set φ : ℝ → ℝ := fun t => Real.exp (-K t) * G (P t) with hφ
  have dφ : ∀ t, HasDerivAt φ (-(Real.exp (-K t) * (k (P t) * G (P t) - G' t))) t := fun t =>
    ((dK t).neg.exp.mul (dG t)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have φs : ∀ t, φ (t + s) = Real.exp (-K s) * φ t := fun t => by
    simp only [hφ, Ks, anti t, eG, neg_add, Real.exp_add]; ring
  have φ0 : φ 0 = G (X, 0) := by simp [hφ, K0, h0]
  -- if `K s = 0` then `φ` is periodic
  have fin : K s = 0 → (Monotone φ ∨ Antitone φ) → ∀ t, k (P t) * G (P t) - G' t = 0 := fun z mo t => by
    have pφ : Function.Periodic φ s := fun r => by rw [φs, z]; simp
    have const : ∀ r, φ r = φ 0 := fun r => by
      obtain ⟨n, hn⟩ := exists_nat_gt (|r| / s)
      have hn := (div_lt_iff₀ s0).1 hn
      have hr := abs_lt.1 hn
      have e1 : φ (n * s) = φ 0 := by simpa using (pφ.nat_mul n) 0
      have e2 : φ (-(n * s)) = φ 0 := by simpa using ((pφ.nat_mul n) (-(n * s))).symm
      rcases mo with m | m
      · exact le_antisymm ((m hr.2.le).trans e1.le) (e2.ge.trans (m hr.1.le))
      · exact le_antisymm ((m hr.1.le).trans e2.le) (e1.ge.trans (m hr.2.le))
    have d := (dφ t).unique ((hasDerivAt_const t (φ 0)).congr_of_eventuallyEq (Eventually.of_forall const))
    exact (mul_eq_zero.1 (neg_eq_zero.1 d)).resolve_left (Real.exp_pos _).ne'
  have e := φs 0
  rw [zero_add, φ0] at e
  constructor
  · rintro hs ⟨t, ht⟩
    by_contra hc
    have hc : K s ≤ 0 := not_lt.1 hc
    have m : Antitone φ := antitone_of_deriv_nonpos (fun t => (dφ t).differentiableAt) fun t => by
      rw [(dφ t).deriv]; exact neg_nonpos.2 (mul_nonneg (Real.exp_pos _).le (hs t))
    have le := m s0.le
    rw [e, φ0] at le
    have : Real.exp (-K s) ≤ 1 := by by_contra k; nlinarith
    exact ht (fin (le_antisymm hc (by linarith [Real.exp_le_one_iff.1 this])) (Or.inr m) t)
  · rintro hs ⟨t, ht⟩
    by_contra hc
    have hc : 0 ≤ K s := not_lt.1 hc
    have m : Monotone φ := monotone_of_deriv_nonneg (fun t => (dφ t).differentiableAt) fun t => by
      rw [(dφ t).deriv]; exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hs t))
    have le := m s0.le
    rw [e, φ0] at le
    have : 1 ≤ Real.exp (-K s) := by by_contra k; nlinarith
    exact ht (fin (le_antisymm (by linarith [Real.one_le_exp_iff.1 this]) hc) (Or.inl m) t)

namespace Family

variable {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ} {T t : ℝ}

/-- **Lemma 2.6 (i)**: `W' = -2 ρ' sinh Y` with `ρ = exp (lK)`, `ρ' = 2 h² ρ`. -/
theorem second_i (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => W Vp Vm (s, T)) (-2 * (2 * hh Vp Vm (t, T) ^ 2 * Real.exp (lK Vp Vm (t, T))) *
      Real.sinh (YY Vp Vm (t, T))) t := by
  refine (F.dW hT ht).congr_deriv ?_
  obtain ⟨e1, e2⟩ := F.q_exp hT ht
  have e3 : Vp (t, T) + Vm (t, T) = 2 * hh Vp Vm (t, T) := by simp only [hh]; ring
  rw [e1, e2, e3, Real.sinh_eq]; ring

/-- **Lemma 2.6 (ii)**: `W(0, T) = H_T + ρ(0, T) sinh H`, where the values at `t = 0` are limits. -/
theorem second_ii (F : Family D B f A I Vp Vm) (hT : T ∈ I) : ∃ d ρ₀ : ℝ, HasDerivAt (HH Vp Vm) d T ∧ 0 < ρ₀ ∧
    Tendsto (fun t => Real.exp (lK Vp Vm (t, T))) (𝓝[>] 0) (𝓝 ρ₀) ∧
    Tendsto (fun t => W Vp Vm (t, T)) (𝓝[>] 0) (𝓝 (d + ρ₀ * Real.sinh (HH Vp Vm T))) := by
  obtain ⟨Zp, hp⟩ := F.zp T hT
  obtain ⟨Zm, hm⟩ := F.zm T hT
  obtain ⟨-, -, sY, e1, e2⟩ := F.Y_zero_chart hT hp hm
  obtain ⟨G, κ, sG, sκ, e3, -⟩ := F.W_zero_chart hT
  have T0 := F.bp.I_pos T hT
  have lρ : Tendsto (fun t => Real.exp (lK Vp Vm (t, T))) (𝓝[>] 0) (𝓝 (Real.exp (κ (0, T)))) := by
    refine tend_zero ?_
    refine ((Real.continuous_exp.tendsto _).comp sκ.line).congr' ?_
    filter_upwards [(tendsto_line T).eventually e3, self_mem_nhdsWithin] with x h1 h2
    simp only [Function.comp_apply]; rw [(h1 h2).2]
  refine ⟨dy (YY Zp Zm) (0, T), Real.exp (κ (0, T)),
    (hasDerivAt_y sY.diff).congr_of_eventuallyEq (e2.mono fun r h => h.1), Real.exp_pos _, lρ, ?_⟩
  have lY : Tendsto (fun t => dy (YY Vp Vm) (t, T)) (𝓝[>] 0) (𝓝 (dy (YY Zp Zm) (0, T))) := by
    refine tend_zero ?_
    refine sY.dy.line.congr' ?_
    filter_upwards [(tendsto_line T).eventually e1, self_mem_nhdsWithin] with x h1 h2 using (h1 h2).2.symm
  refine (lY.add (lρ.mul ((Real.continuous_sinh.tendsto _).comp e2.self_of_nhds.2))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT T0] with t ht
  obtain ⟨q1, q2⟩ := F.q_exp hT ht
  have h0 := F.h_pos hT ht
  have e4 : Vp (t, T) + Vm (t, T) = 2 * hh Vp Vm (t, T) := by simp only [hh]; ring
  have e5 : dy Vp (t, T) - dy Vm (t, T) = -dy Vm (t, T) - -dy Vp (t, T) := by ring
  simp only [W, Function.comp_apply]
  rw [e4, e5, q1, q2, Real.sinh_eq]; field_simp

/-- **Lemma 2.6 (iv)**: if `H = 0` then `H_T = 2 ∫₀ᵀ ρ' sinh Y dt`, as an improper integral. -/
theorem second_iv (F : Family D B f A I Vp Vm) (hT : T ∈ I) (hH : HH Vp Vm T = 0) : ∃ d, HasDerivAt (HH Vp Vm) d T ∧
    Tendsto (fun p : ℝ × ℝ => ∫ t in p.1..p.2, 2 * (2 * hh Vp Vm (t, T) ^ 2 * Real.exp (lK Vp Vm (t, T))) *
      Real.sinh (YY Vp Vm (t, T))) (𝓝[>] 0 ×ˢ 𝓝[<] T) (𝓝 d) := by
  obtain ⟨d, ρ₀, h1, -, -, h2⟩ := F.second_ii hT
  rw [hH, Real.sinh_zero, mul_zero, add_zero] at h2
  have T0 := F.bp.I_pos T hT
  refine ⟨d, h1, ?_⟩
  have l := (h2.comp tendsto_fst).sub ((F.tip_limits hT).2.1.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[<] T)))
  rw [sub_zero] at l
  refine l.congr' ?_
  have m1 : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[<] T, p.1 ∈ Ioo 0 T := tendsto_fst.eventually (Ioo_mem_nhdsGT T0)
  have m2 : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[<] T, p.2 ∈ Ioo 0 T := tendsto_snd.eventually (Ioo_mem_nhdsLT T0)
  filter_upwards [m1, m2] with p a b
  have sub : uIcc p.1 p.2 ⊆ Ioo 0 T := ordConnected_Ioo.uIcc_subset a b
  have dv : ∀ t ∈ uIcc p.1 p.2, HasDerivAt (fun s => -W Vp Vm (s, T)) (2 * (2 * hh Vp Vm (t, T) ^ 2 *
      Real.exp (lK Vp Vm (t, T))) * Real.sinh (YY Vp Vm (t, T))) t := fun t ht =>
    (F.second_i hT (sub ht)).neg.congr_deriv (by ring)
  have line : ∀ {Φ : ℝ × ℝ → ℝ} {t : ℝ}, Sm Φ (t, T) → ContinuousAt (fun t => Φ (t, T)) t := fun s =>
    (hasDerivAt_x s.diff).continuousAt
  have c : ContinuousOn (fun t => 2 * (2 * hh Vp Vm (t, T) ^ 2 * Real.exp (lK Vp Vm (t, T))) *
      Real.sinh (YY Vp Vm (t, T))) (uIcc p.1 p.2) := fun t ht => by
    have c1 := line (F.smh hT (sub ht))
    have c2 := line (F.smK hT (sub ht))
    have c3 := line (F.smY hT (sub ht))
    exact ((continuousAt_const.mul ((continuousAt_const.mul (c1.pow 2)).mul c2.rexp)).mul
      (Real.continuous_sinh.continuousAt.comp c3)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dv c.intervalIntegrable]
  simp only [Function.comp_apply]; ring

end Family
end Gasull3.Upper
