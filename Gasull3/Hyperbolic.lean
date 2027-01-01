module

public import Gasull3.Defs

/-!
# Hyperbolic periodic orbits of planar fields

A periodic orbit of a planar field is hyperbolic if its nontrivial Floquet multiplier is not `1`. This
multiplier is `exp (∫ div)` over the period, which is taken as the definition here; `floquet` proves the
connection with the variational equation (Liouville's formula).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Gasull3

/-- The divergence of a planar field: the trace of its derivative. -/
noncomputable def divergence (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ V p : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))

/-- `O` is a hyperbolic periodic orbit: the integral of the divergence over a period is not zero, for every
periodic parametrisation of `O`. -/
def IsHyperbolic (V : ℝ × ℝ → ℝ × ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit V O ∧ ∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → IsSolution V γ → Function.Periodic γ T →
    O = range γ → ∫ t in (0 : ℝ)..T, divergence V (γ t) ≠ 0

/-- Hyperbolic and repelling: the integral of the divergence is positive. -/
def IsRepelling (V : ℝ × ℝ → ℝ × ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit V O ∧ ∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → IsSolution V γ → Function.Periodic γ T →
    O = range γ → 0 < ∫ t in (0 : ℝ)..T, divergence V (γ t)

lemma IsRepelling.hyperbolic {V : ℝ × ℝ → ℝ × ℝ} {O : Set (ℝ × ℝ)} (h : IsRepelling V O) : IsHyperbolic V O :=
  ⟨h.1, fun γ T h1 h2 h3 h4 => (h.2 γ T h1 h2 h3 h4).ne'⟩

lemma trace_eq (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.trace ℝ (ℝ × ℝ) L = (L (1, 0)).1 + (L (0, 1)).2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.finTwoProd ℝ), Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma det_eq (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det L = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The divergence in terms of partial derivatives. -/
lemma divergence_eq {V : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hV : DifferentiableAt ℝ V p) {a b : ℝ}
    (ha : HasDerivAt (fun s => (V (s, p.2)).1) a p.1) (hb : HasDerivAt (fun s => (V (p.1, s)).2) b p.2) :
    divergence V p = a + b := by
  have h := hV.hasFDerivAt
  have h1 : HasDerivAt (fun s => V (s, p.2)) (fderiv ℝ V p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 h
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _))
  have h2 : HasDerivAt (fun s => V (p.1, s)) (fderiv ℝ V p (0, 1)) p.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p.1, s)) p.2 h
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2))
  rw [divergence, trace_eq]
  have h1' : HasDerivAt (fun s => (V (s, p.2)).1) (fderiv ℝ V p (1, 0)).1 p.1 := h1.fst
  have h2' : HasDerivAt (fun s => (V (p.1, s)).2) (fderiv ℝ V p (0, 1)).2 p.2 := h2.snd
  exact congrArg₂ _ (h1'.unique ha) (h2'.unique hb)

/-- **Liouville's formula and the Floquet multipliers.** Let `M` be the fundamental matrix of the variational
equation along a periodic solution, `M(0) = id`. The monodromy `M(T)` fixes the vector `V(γ 0)`, and its
determinant is `exp (∫ div)`. So its eigenvalues are `1` and `exp (∫ div)`. -/
theorem floquet {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V) {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : IsSolution V γ) (per : Function.Periodic γ T) {M : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (M0 : M 0 = ContinuousLinearMap.id ℝ _) (hM : ∀ t, HasDerivAt M ((fderiv ℝ V (γ t)).comp (M t)) t) :
    M T (V (γ 0)) = V (γ 0) ∧
      LinearMap.det (M T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = Real.exp (∫ t in (0 : ℝ)..T, divergence V (γ t)) := by
  have cγ : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have cA : Continuous fun t => fderiv ℝ V (γ t) := (hV.continuous_fderiv one_ne_zero).comp cγ
  have col : ∀ v t, HasDerivAt (fun t => M t v) (fderiv ℝ V (γ t) (M t v)) t := fun v t => by
    simpa using (hM t).clm_apply (hasDerivAt_const t v)
  constructor
  · -- `V(γ t)` and `M(t) V(γ 0)` solve the same linear equation
    have h1 : ∀ t, HasDerivAt (fun t => V (γ t)) (fderiv ℝ V (γ t) (V (γ t))) t := fun t =>
      ((hV.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ t)
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn cA.continuousOn
    have lip : ∀ t ∈ Ico (0 : ℝ) T, LipschitzOnWith (Real.toNNReal K) (fun v => fderiv ℝ V (γ t) v) univ := fun t ht =>
      (((fderiv ℝ V (γ t)).lipschitzWith).weaken (by
        rw [← norm_toNNReal]; exact Real.toNNReal_le_toNNReal (hK t ⟨ht.1, ht.2.le⟩))).lipschitzOnWith
    have := ODE_solution_unique_of_mem_Icc_right (v := fun t v => fderiv ℝ V (γ t) v) (s := fun _ => univ)
      (a := 0) (b := T) lip
      (fun t _ => (col (V (γ 0)) t).continuousAt.continuousWithinAt) (fun t _ => (col _ t).hasDerivWithinAt)
      (fun _ _ => trivial)
      (fun t _ => (h1 t).continuousAt.continuousWithinAt) (fun t _ => (h1 t).hasDerivWithinAt)
      (fun _ _ => trivial) (by simp [M0])
      ⟨hT.le, le_rfl⟩
    have e := per 0
    rw [zero_add] at e
    simpa [e] using this
  · set c : ℝ → ℝ := fun t => divergence V (γ t) with hc
    have cc : Continuous c := by
      have : c = fun t => (fderiv ℝ V (γ t) (1, 0)).1 + (fderiv ℝ V (γ t) (0, 1)).2 := by
        funext t; simp only [hc, divergence, trace_eq]; rfl
      rw [this]; fun_prop
    set F : ℝ → ℝ := fun t => LinearMap.det (M t : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) * Real.exp (-∫ s in (0 : ℝ)..t, c s) with hF
    have dF : ∀ t, HasDerivAt F 0 t := fun t => by
      have a := col (1, 0) t
      have b := col (0, 1) t
      have dI : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, c s) (c t) t :=
        intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable _ _)
          (cc.stronglyMeasurableAtFilter _ _) cc.continuousAt
      have a1 : HasDerivAt (fun t => (M t (1, 0)).1) (fderiv ℝ V (γ t) (M t (1, 0))).1 t := a.fst
      have a2 : HasDerivAt (fun t => (M t (1, 0)).2) (fderiv ℝ V (γ t) (M t (1, 0))).2 t := a.snd
      have b1 : HasDerivAt (fun t => (M t (0, 1)).1) (fderiv ℝ V (γ t) (M t (0, 1))).1 t := b.fst
      have b2 : HasDerivAt (fun t => (M t (0, 1)).2) (fderiv ℝ V (γ t) (M t (0, 1))).2 t := b.snd
      have := ((a1.mul b2).sub (b1.mul a2)).mul dI.neg.exp
      have e : F = fun t => ((M t (1, 0)).1 * (M t (0, 1)).2 - (M t (0, 1)).1 * (M t (1, 0)).2) *
          Real.exp (-∫ s in (0 : ℝ)..t, c s) := by
        funext s; simp only [hF, det_eq]; rfl
      rw [e]
      refine this.congr_deriv ?_
      have ex : ∀ v : ℝ × ℝ, fderiv ℝ V (γ t) v = v.1 • fderiv ℝ V (γ t) (1, 0) + v.2 • fderiv ℝ V (γ t) (0, 1) := fun v => by
        rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
      have ct : c t = (fderiv ℝ V (γ t) (1, 0)).1 + (fderiv ℝ V (γ t) (0, 1)).2 := by
        simp only [hc, divergence, trace_eq]; rfl
      rw [ct, ex (M t (1, 0)), ex (M t (0, 1))]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.neg_apply,
        Pi.sub_apply, Pi.mul_apply]
      ring
    have h := is_const_of_deriv_eq_zero (fun t => (dF t).differentiableAt) (fun t => (dF t).deriv) T 0
    simp only [hF, intervalIntegral.integral_same, Real.exp_zero, M0, Real.exp_neg] at h
    have h' : LinearMap.det (((ContinuousLinearMap.id ℝ (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by simp
    rw [h', inv_one, mul_one, mul_inv_eq_one₀ (Real.exp_pos _).ne'] at h
    exact h

/-- A linear change of variables and a change of the unit of time (or of its direction) multiply the
divergence by the factor of time. -/
theorem divergence_conj {V W : ℝ × ℝ → ℝ × ℝ} (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (k : ℝ)
    (hL : ∀ p, W (L p) = k • L (V p)) (hV : Differentiable ℝ V) (p : ℝ × ℝ) :
    divergence W (L p) = k * divergence V p := by
  have e : W = fun q => k • L (V (L.symm q)) := by
    funext q; rw [← hL]; simp
  have h1 : HasFDerivAt W (k • ((L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp ((fderiv ℝ V p).comp
      (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))))) (L p) := by
    rw [e]
    refine HasFDerivAt.const_smul (L.hasFDerivAt.comp (L p) (HasFDerivAt.comp (L p) ?_ L.symm.hasFDerivAt)) k
    have := (hV p).hasFDerivAt
    simpa using this
  have h2 : ((k • ((L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp ((fderiv ℝ V p).comp
      (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      k • L.toLinearEquiv.conj (fderiv ℝ V p : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
    ext <;> simp [LinearEquiv.conj_apply]
  rw [divergence, divergence, h1.fderiv, h2, map_smul, LinearMap.trace_conj', smul_eq_mul]

/-- Hyperbolicity is preserved by linear changes of variables and changes of time. -/
theorem IsHyperbolic.of_image {V W : ℝ × ℝ → ℝ × ℝ} (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) {k : ℝ} (hk : k ≠ 0)
    (hL : ∀ p, W (L p) = k • L (V p)) (hV : Differentiable ℝ V) {O : Set (ℝ × ℝ)} (hO : IsPeriodicOrbit V O)
    (h : IsHyperbolic W (L '' O)) : IsHyperbolic V O := by
  refine ⟨hO, fun γ T hT h1 h2 h3 h0 => ?_⟩
  have hk' : 0 < |k| := abs_pos.2 hk
  have s1 : IsSolution W fun s => L (γ (k * s)) := fun s => by
    have a : HasDerivAt (fun s => γ (k * s)) (k • V (γ (k * s))) s := by
      have d : HasDerivAt (fun s => k * s) k s := by simpa using (hasDerivAt_id s).const_mul k
      exact HasDerivAt.scomp s (h1 (k * s)) d
    rw [hL, ← map_smul]
    exact L.hasFDerivAt.comp_hasDerivAt s a
  have s2 : Function.Periodic (fun s => L (γ (k * s))) (T / |k|) := fun s => by
    have : k * (s + T / |k|) = k * s + T ∨ k * (s + T / |k|) = k * s - T := by
      rcases abs_choice k with e | e <;> rw [e]
      · left; field_simp
      · right; field_simp; ring
    rcases this with e | e <;> simp only [e]
    · rw [h2]
    · rw [h2.sub_eq]
  have s3 : L '' O = range fun s => L (γ (k * s)) := by
    rw [h3, ← range_comp]
    ext p; constructor
    · rintro ⟨t, rfl⟩; exact ⟨t / k, by simp only [Function.comp_apply]; rw [mul_div_cancel₀ _ hk]⟩
    · rintro ⟨t, rfl⟩; exact ⟨k * t, rfl⟩
  refine h.2 _ _ (div_pos hT hk') s1 s2 s3 ?_
  simp only [divergence_conj L k hL hV]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun t => divergence V (γ t)) hk,
    mul_zero]
  rcases abs_choice k with e | e <;> rw [e]
  · rw [mul_div_cancel₀ _ hk, h0]; simp
  · have p : Function.Periodic (fun t => divergence V (γ t)) T := fun t => by simp only [h2 t]
    have := p.intervalIntegral_add_eq (-T) 0
    rw [neg_add_cancel, zero_add, h0] at this
    rw [show k * (T / -k) = -T by field_simp, intervalIntegral.integral_symm, this]; simp

end Gasull3
