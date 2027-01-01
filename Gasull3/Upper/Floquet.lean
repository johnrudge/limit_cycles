module

public import Gasull3.Upper.Zeros

/-!
# `J = -2H`

Equation (2.8) of the paper: on a periodic orbit the integral `J` of the divergence over half of the orbit
is `-2H`. The expansion `ω` transverse to the orbit satisfies `ω̇ = div · ω`, it has the same limit at the
tip on both arcs, and at `x = 0` the quotient of its values on the two arcs is `exp (-2H)`
(this is Lemma 2.1 of the paper).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Gasull3.Upper

variable {ς D B f A T : ℝ}

/-- The arcs are unique. -/
theorem sol_unique_all (hς : ς = 1 ∨ ς = -1) (hT : 0 < T) {z w : ℝ → ℝ}
    (hz : Sol ς D B f A T z) (hw : Sol ς D B f A T w) {x : ℝ} (hx : x ∈ Ico 0 √(2 * T)) : z x = w x := by
  have key : ∀ {δ : ℝ} {R : ℝ × ℝ → ℝ}, Box ς D B f A T δ R → z x = w x := fun H => by
    obtain ⟨_, Z, _, _, hZ⟩ := arc_local H hz hx
    have := hZ.self_of_nhds hx.1
    exact (this z hz).trans (this w hw).symm
  obtain ⟨R, δ, _, H1, H2⟩ := exists_box D B f A hT
  rcases hς with rfl | rfl
  · exact key H1
  · exact key H2

lemma one_test : Test (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) :=
  ⟨fun _ _ _ => by simpa using hasDerivAt_const _ (1 : ℝ), fun _ _ => continuousAt_const,
    fun _ => tendsto_const_nhds, fun _ => rfl⟩

lemma cont_Sd (D B f A : ℝ) : Continuous fun p : ℝ × ℝ => Sd D B f A p.1 p.2 := by unfold Sd; fun_prop

/-- The expansion along one arc, from the tip to the `y`-axis. -/
theorem arc_exp (hς : ς = 1 ∨ ς = -1) {I : Set ℝ} (b : Branch ς D B f A I (VV ς D B f A)) (hT : T ∈ I)
    {R Z : ℝ × ℝ → ℝ} (hR : TipChart (VV ς D B f A) R T) (hZ : ZeroChart (VV ς D B f A) Z T)
    {x y z : ℝ → ℝ} {t₁ : ℝ} (h1 : 0 < t₁) (dx : ∀ t ∈ Icc 0 t₁, HasDerivAt x (y t) t)
    (cy : Continuous y) (cx : Continuous x) (x0 : x 0 = √(2 * T)) (x1 : x t₁ = 0)
    (yn : ∀ t ∈ Ioc 0 t₁, y t < 0) (xp : ∀ t ∈ Ico 0 t₁, 0 < x t)
    (hz : Sol ς D B f A T z) (zy : ∀ t ∈ Ioc 0 t₁, z (x t) = -(1 / y t)) :
    Real.exp (∫ t in (0 : ℝ)..t₁, ς * Sd D B f A (x t) (ς * y t)) =
      (-dy Z (0, T) / (2 * Z (0, T) ^ 3)) / (T / (2 * R (0, T) ^ 2)) := by
  have T0 := b.I_pos T hT
  have a0 := b.dyZ_neg hT hR hZ
  have z0 := hZ.2.1
  have r0 := hR.2.1
  have an := strictAnti_of dx fun t ht => yn t ⟨ht.1, ht.2.le⟩
  set g : ℝ → ℝ := fun t => ς * Sd D B f A (x t) (ς * y t) with hg
  have cg : Continuous g := by
    have := (cont_Sd D B f A).comp (cx.prodMk (cy.const_mul ς))
    exact this.const_mul ς
  have dC : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  have mem : ∀ t ∈ Ioo 0 t₁, x t ^ 2 / 2 ∈ Ioo 0 T := fun t ht => by
    have p := xp t ⟨ht.1.le, ht.2⟩
    have q : x t < √(2 * T) := by rw [← x0]; exact an ⟨le_rfl, h1.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * T)
    constructor <;> nlinarith
  have sq : ∀ t ∈ Ioo 0 t₁, √(2 * (x t ^ 2 / 2)) = x t := fun t ht => by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq (xp t ⟨ht.1.le, ht.2⟩).le]
  have eV : ∀ t ∈ Ioo 0 t₁, VV ς D B f A (x t ^ 2 / 2, T) = x t * -(1 / y t) := fun t ht => by
    have h := mem t ht
    have hx : x t ∈ Ico 0 √(2 * T) := ⟨(xp t ⟨ht.1.le, ht.2⟩).le, by
      rw [← x0]; exact an ⟨le_rfl, h1.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1⟩
    simp only [VV]
    rw [sq t ht, sol_unique_all hς T0 (zz_sol ⟨z, hz⟩) hz hx, zy t ⟨ht.1, ht.2.le⟩]
  set ψ : ℝ → ℝ := fun t => Fa ς 1 (fun _ _ => 1) (VV ς D B f A) T (x t ^ 2 / 2) *
    Real.exp (∫ s in (0 : ℝ)..t, g s) with hψ
  have dψ : ∀ t ∈ Ioo 0 t₁, HasDerivAt ψ 0 t := fun t ht => by
    obtain ⟨w0, d1⟩ := Fa_der (n := 1) hς b hT hR one_test (mem t ht)
    have d2 : HasDerivAt (fun s => x s ^ 2 / 2) (x t * y t) t := by
      refine (((dx t ⟨ht.1.le, ht.2.le⟩).pow 2).div_const 2).congr_deriv ?_
      push_cast; ring
    have d3 := (d1.comp t d2).mul (dC t).exp
    refine d3.congr_deriv ?_
    have xt := (xp t ⟨ht.1.le, ht.2⟩).ne'
    have yt := (yn t ⟨ht.1, ht.2.le⟩).ne
    have hς2 : ς ^ 2 = 1 := by rcases hς with h | h <;> rw [h] <;> norm_num
    simp only [Function.comp_apply, Fa, Nn, sq t ht, eV t ht, hg]
    have e : -ς * x t / (x t * -(1 / y t)) = ς * y t := by field_simp
    rw [e]
    generalize om (VV ς D B f A) T (x t ^ 2 / 2) = o at w0 ⊢
    have := w0.ne'
    field_simp
    ring
  -- constant on `(0, t₁)`
  have const : ∀ s ∈ Ioo 0 t₁, ∀ t ∈ Ioo 0 t₁, ψ s = ψ t := fun s hs t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (dψ u hu).differentiableAt.differentiableWithinAt) (fun u hu => (dψ u hu).deriv) hs ht
  have hm : t₁ / 2 ∈ Ioo 0 t₁ := ⟨by linarith, by linarith⟩
  have cC : Continuous fun t => ∫ s in (0 : ℝ)..t, g s :=
    continuous_iff_continuousAt.2 fun t => (dC t).continuousAt
  have l0 : Tendsto ψ (𝓝[>] 0) (𝓝 (1 / (T / (2 * R (0, T) ^ 2)) ^ 1 * Real.exp 0)) := by
    refine Tendsto.mul ((Fa_tip (n := 1) b hT hR one_test).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)) ?_
    · have : Tendsto (fun t => x t ^ 2 / 2) (𝓝 0) (𝓝 (x 0 ^ 2 / 2)) := by
        have : Continuous fun t => x t ^ 2 / 2 := by fun_prop
        exact this.tendsto 0
      rw [x0, Real.sq_sqrt (by linarith), mul_div_cancel_left₀ _ two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT h1] with t ht using (mem t ht).2
    · have := (Real.continuous_exp.comp cC).tendsto 0
      simp only [Function.comp_apply, intervalIntegral.integral_same] at this
      exact this.mono_left nhdsWithin_le_nhds
  have l1 : Tendsto ψ (𝓝[<] t₁) (𝓝 (1 / (-dy Z (0, T) / (2 * Z (0, T) ^ 3)) ^ 1 *
      Real.exp (∫ s in (0 : ℝ)..t₁, g s))) := by
    refine Tendsto.mul ((Fa_zero (n := 1) b hT hR hZ one_test).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)) ?_
    · have : Tendsto (fun t => x t ^ 2 / 2) (𝓝 t₁) (𝓝 (x t₁ ^ 2 / 2)) := by
        have : Continuous fun t => x t ^ 2 / 2 := by fun_prop
        exact this.tendsto t₁
      rw [x1] at this; norm_num at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT h1] with t ht using (mem t ht).1
    · exact ((Real.continuous_exp.comp cC).tendsto t₁).mono_left nhdsWithin_le_nhds
  have e0 : ψ (t₁ / 2) = 1 / (T / (2 * R (0, T) ^ 2)) ^ 1 * Real.exp 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT h1] with t ht using const _ hm t ht)) l0
  have e1 : ψ (t₁ / 2) = 1 / (-dy Z (0, T) / (2 * Z (0, T) ^ 3)) ^ 1 * Real.exp (∫ s in (0 : ℝ)..t₁, g s) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT h1] with t ht using const _ hm t ht)) l1
  have e2 := e0.symm.trans e1
  rw [Real.exp_zero, mul_one, pow_one, pow_one] at e2
  have p1 : 0 < -dy Z (0, T) / (2 * Z (0, T) ^ 3) := div_pos (by linarith) (by positivity)
  have p2 : 0 < T / (2 * R (0, T) ^ 2) := by positivity
  generalize -dy Z (0, T) / (2 * Z (0, T) ^ 3) = u at e2 p1 ⊢
  generalize T / (2 * R (0, T) ^ 2) = v at e2 p2 ⊢
  field_simp at e2 ⊢
  linarith

variable {τ X : ℝ} {P : ℝ → ℝ × ℝ}

/-- **`J = -2H`** (equation (2.8) of the paper). A periodic solution from its rightmost point `(X, 0)` is
antiperiodic, and the integral of the divergence over the half orbit in `x ≥ 0` is `-2H`. -/
theorem Per.J_eq (h : Per D B f A P τ) (hX : 0 < X) (h0 : P 0 = (X, 0)) (hm : ∀ t, (P t).1 ≤ X) :
    ∃ s₁ t₁, 0 < s₁ ∧ 0 < t₁ ∧ (∀ t, P (t + (s₁ + t₁)) = -P t) ∧
      ∫ t in (-s₁)..t₁, Sd D B f A (P t).1 (P t).2 = -2 * HHH D B f A (X ^ 2 / 2) := by
  obtain ⟨hT, hΔ⟩ := h.zero hX h0 hm
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (h.sol t).continuousAt
  -- times at which `x < 0`
  obtain ⟨u, Xu, hXu, hu, _⟩ := h.neg.exists_max
  have hu1 : (P u).1 < 0 := by
    have := congrArg Prod.fst hu; simp only [Prod.fst_neg] at this; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (|u| / τ)
  have hn' : |u| < n * τ := (div_lt_iff₀ h.pos).1 hn
  have hu' := abs_lt.1 hn'
  have xa : (P (u + n * τ)).1 < 0 := by rw [(h.per.nat_mul n) u]; exact hu1
  have xb : (P (-(-(u - n * τ)))).1 < 0 := by rw [neg_neg, (h.per.nat_mul n).sub_eq u]; exact hu1
  obtain ⟨t₁, ht₁, z, hz, z1, yn, xp, zy⟩ := half_arc' (by linarith [hu'.1] : 0 < u + n * τ)
    (fun t _ => h.sol t) h0 hX xa
  have rs := h.rev.sol
  obtain ⟨s₁, hs₁, w, hw, w1, yn', xp', wy⟩ := half_arc' (P := fun t => ((P (-t)).1, -(P (-t)).2))
    (by linarith [hu'.2] : 0 < -(u - n * τ)) (fun t _ => rs t) (X := X) (by simp [h0]) hX xb
  have hw' := sol_flip hw
  have hzw : z 0 = w 0 := by
    have := Del_eq hT hz hw'
    rw [hΔ] at this
    have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    linarith [(mul_eq_zero.1 this.symm).resolve_left h2]
  refine ⟨s₁, t₁, hs₁.1, ht₁.1, ?_, ?_⟩
  · -- antiperiodicity
    have h1 : ∀ t, HasDerivAt (fun t => P (t + (s₁ + t₁))) (fld D B f A (P (t + (s₁ + t₁)))) t := fun t =>
      HasDerivAt.comp_add_const t _ (h.sol _)
    have h2 : ∀ t, HasDerivAt (fun t => -P t) (fld D B f A (-P t)) t := fun t => sol_neg (h.sol t)
    have e : P (-s₁ + (s₁ + t₁)) = -P (-s₁) := by
      rw [show -s₁ + (s₁ + t₁) = t₁ by ring, z1, hzw]
      simp only [Prod.mk.injEq, neg_inj] at w1
      exact Prod.ext (by simp [w1.1]) (by simp [w1.2])
    have p2 : ∀ k : ℕ, P (-s₁ + k * τ + (s₁ + t₁)) = -P (-s₁ + k * τ) := fun k => by
      rw [show -s₁ + k * τ + (s₁ + t₁) = -s₁ + (s₁ + t₁) + k * τ by ring, (h.per.nat_mul k), e, (h.per.nat_mul k)]
    intro t
    obtain ⟨k, hk⟩ := exists_nat_gt ((t + s₁) / τ)
    have hk : t ≤ -s₁ + k * τ := by have := (div_lt_iff₀ h.pos).1 hk; linarith
    exact plane_unique_left (fun t _ => h1 t) (fun t _ => h2 t) (p2 k) (show t ∈ Icc t _ from ⟨le_rfl, hk⟩)
  · have F := family_dom (D := D) (B := B) (f := f) (A := A)
    set T := X ^ 2 / 2 with hTd
    have sX : √(2 * T) = X := by rw [hTd, mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq hX.le]
    obtain ⟨R, hRp, hRm⟩ := F.tip T hT
    obtain ⟨Zp, hp⟩ := F.zp T hT
    obtain ⟨Zm, hm'⟩ := F.zm T hT
    have T0 := F.bp.I_pos T hT
    obtain ⟨u0, v0, _, _, e2⟩ := F.Y_zero_chart hT hp hm'
    have hH : HHH D B f A T = (Real.log (-Upper.dy Zm (0, T)) - Real.log (-Upper.dy Zp (0, T))) / 2 :=
      e2.self_of_nhds.1
    have hZ : Zp (0, T) = Zm (0, T) := by
      have : Del D B f A T = √2 * Zp (0, T) - √2 * Zm (0, T) := by
        simp only [Del, DD, (PP_eq hp).self_of_nhds, (PP_eq hm').self_of_nhds]
      rw [hΔ] at this
      have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
      have : √2 * (Zp (0, T) - Zm (0, T)) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left h2.ne']
    have E1 := arc_exp (Or.inl rfl) F.bp hT hRp hp ht₁.1 (fun t _ => h.dx t) (by fun_prop) (by fun_prop)
      (by rw [h0, sX]) (by rw [z1]) yn xp hz zy
    have E2 := arc_exp (Or.inr rfl) F.bm hT hRm hm' (x := fun t => (P (-t)).1) (y := fun t => -(P (-t)).2) hs₁.1
      (fun t _ => (rs t).fst) (by fun_prop) (by fun_prop)
      (by simp only [neg_zero, h0, sX]) (congrArg Prod.fst w1) yn' xp' hw' wy
    simp only [neg_zero, one_mul, neg_mul, neg_neg] at E1 E2
    have p3 := hp.2.1
    have r0 := hRp.2.1
    rw [← hZ] at E2
    have E1' := congrArg Real.log E1
    have E2' := congrArg Real.log E2
    have q1 : 0 < 2 * Zp (0, T) ^ 3 := by positivity
    have q2 : 0 < T / (2 * R (0, T) ^ 2) := by positivity
    rw [Real.log_exp, Real.log_div (div_pos u0 q1).ne' q2.ne', Real.log_div u0.ne' q1.ne'] at E1'
    rw [Real.log_exp, Real.log_div (div_pos v0 q1).ne' q2.ne', Real.log_div v0.ne' q1.ne',
      intervalIntegral.integral_neg] at E2'
    have cS : Continuous fun t => Sd D B f A (P t).1 (P t).2 := (cont_Sd D B f A).comp cP
    have E3 : ∫ t in (-s₁)..0, Sd D B f A (P t).1 (P t).2 = ∫ t in (0 : ℝ)..s₁, Sd D B f A (P (-t)).1 (P (-t)).2 := by
      rw [intervalIntegral.integral_comp_neg fun t => Sd D B f A (P t).1 (P t).2, neg_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (cS.intervalIntegrable (-s₁) 0)
      (cS.intervalIntegrable 0 t₁), E3, hH]
    linarith

end Gasull3.Upper
