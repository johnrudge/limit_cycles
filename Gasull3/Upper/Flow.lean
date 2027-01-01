module

public import Gasull3.Upper.Volterra

/-!
# Analytic dependence on initial data for the equation of `z = 1/|y|` as a function of `x`

`z' = x³ z³ + B x z + ς (f + (2A - D x²) z²)`, `ς = 1` for the arc in `y < 0`, `ς = -1` for `y > 0`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff unitInterval

namespace Gasull3.Upper

/-- Right-hand side of the equation for `z`. -/
def Prhs (ς D B f A x z : ℝ) : ℝ := x ^ 3 * z ^ 3 + B * x * z + ς * (f + (2 * A - D * x ^ 2) * z ^ 2)

/-- The coordinate on `[0,1]`. -/
def iota : E := ⟨fun r => r, continuous_subtype_val⟩

/-- The point `a + (b - a) r`. -/
noncomputable def XX (a b : ℝ) : E := a • (1 : E) + (b - a) • iota

noncomputable def NN (ς D B f A a b : ℝ) (u : E) : E :=
  XX a b ^ 3 * u ^ 3 + B • (XX a b * u) +
    ς • (f • (1 : E) + ((2 * A) • (1 : E) - D • XX a b ^ 2) * u ^ 2)

lemma NN_apply (ς D B f A a b : ℝ) (u : E) (r : I) :
    NN ς D B f A a b u r = Prhs ς D B f A (a + (b - a) * r) (u r) := by
  simp [NN, XX, iota, Prhs]; ring

/-- The integral equation on `[a, b]`, rescaled to `[0,1]`; `θ = (a, ζ, b)`. -/
noncomputable def Phi (ς D B f A : ℝ) (p : (ℝ × ℝ × ℝ) × E) : E :=
  p.2 - p.1.2.1 • (1 : E) - J ((p.1.2.2 - p.1.1) • NN ς D B f A p.1.1 p.1.2.2 p.2)

lemma contDiff_Phi (ς D B f A : ℝ) : ContDiff ℝ ω (Phi ς D B f A) := by
  unfold Phi NN XX
  fun_prop

lemma hasFDerivAt_Phi (ς D B f A a ζ b : ℝ) (u : E) :
    HasFDerivAt (fun v => Phi ς D B f A ((a, ζ, b), v))
      (ContinuousLinearMap.id ℝ E - J ∘L Mul ((b - a) • ((3 : ℝ) • (XX a b ^ 3 * u ^ 2) + B • XX a b +
        (2 * ς) • (((2 * A) • (1 : E) - D • XX a b ^ 2) * u)))) u := by
  have h1 := hasFDerivAt_id (𝕜 := ℝ) u
  have h2 := (((h1.pow 3).const_mul (XX a b ^ 3)).add ((h1.const_mul (XX a b)).const_smul B)).add
    ((((h1.pow 2).const_mul ((2 * A) • (1 : E) - D • XX a b ^ 2)).const_add (f • (1 : E))).const_smul ς)
  have h3 := (h1.sub_const (ζ • (1 : E))).sub (J.hasFDerivAt.comp u (h2.const_smul (b - a)))
  refine h3.congr_fderiv ?_
  ext v : 1
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, Mul_apply]
  congr 2
  ext r
  have e2 : (2 : E) r = 2 := rfl
  have e3 : (3 : E) r = 3 := rfl
  simp [e2, e3]
  ring

/-- **Analytic dependence on initial data.** Near a solution `z₀` on the interval between `a₀` and
`b₀`, the value at `b` of the solution with value `ζ` at `a` is an analytic function of `(a, ζ, b)`;
the solution exists and is close to `z₀`. -/
theorem flow {ς D B f A a₀ b₀ : ℝ} (hab : a₀ ≠ b₀) {z₀ : ℝ → ℝ}
    (hz : ∀ x ∈ uIcc a₀ b₀, HasDerivAt z₀ (Prhs ς D B f A x (z₀ x)) x) :
    ∃ φ : ℝ × ℝ × ℝ → ℝ, ContDiffAt ℝ ω φ (a₀, z₀ a₀, b₀) ∧ φ (a₀, z₀ a₀, b₀) = z₀ b₀ ∧
      ∀ η > 0, ∀ᶠ θ : ℝ × ℝ × ℝ in 𝓝 (a₀, z₀ a₀, b₀), ∃ w : ℝ → ℝ,
        (∀ x ∈ uIcc θ.1 θ.2.2, HasDerivAt w (Prhs ς D B f A x (w x)) x) ∧ w θ.1 = θ.2.1 ∧
        w θ.2.2 = φ θ ∧
        ∀ r ∈ Icc (0 : ℝ) 1, |w (θ.1 + (θ.2.2 - θ.1) * r) - z₀ (a₀ + (b₀ - a₀) * r)| < η := by
  have hmem : ∀ {a b r : ℝ}, r ∈ Icc (0 : ℝ) 1 → a + (b - a) * r ∈ uIcc a b := by
    intro a b r hr
    rw [mem_uIcc]
    rcases le_total a b with h | h
    · left; constructor <;> nlinarith [hr.1, hr.2]
    · right; constructor <;> nlinarith [hr.1, hr.2]
  have daff : ∀ (a b r : ℝ), HasDerivAt (fun r => a + (b - a) * r) (b - a) r := fun a b r => by
    simpa using ((hasDerivAt_id r).const_mul (b - a)).const_add a
  set u₀ : E := ⟨fun r => z₀ (a₀ + (b₀ - a₀) * r), by
    rw [continuous_iff_continuousAt]
    intro r
    exact ContinuousAt.comp (g := z₀) (f := fun r : I => a₀ + (b₀ - a₀) * (r : ℝ))
      (hz _ (hmem r.2)).continuousAt (by fun_prop)⟩ with hu₀
  set θ₀ : ℝ × ℝ × ℝ := (a₀, z₀ a₀, b₀) with hθ₀
  have h0 : Phi ς D B f A (θ₀, u₀) = 0 := by
    ext r
    have := J_eq (n := (b₀ - a₀) • NN ς D B f A a₀ b₀ u₀)
      (F := fun r => z₀ (a₀ + (b₀ - a₀) * r) - z₀ a₀) (by simp) (fun r hr => by
        have := ((hz _ (hmem hr)).comp r (daff a₀ b₀ r)).sub_const (z₀ a₀)
        refine this.congr_deriv ?_
        rw [ext_of_mem _ hr]
        simp only [ContinuousMap.smul_apply, NN_apply, smul_eq_mul]
        rw [mul_comm]; rfl) r
    simp only [Phi, ContinuousMap.sub_apply, hθ₀]
    rw [this]
    simp [hu₀]
  have cd : ContDiffAt ℝ ω (Phi ς D B f A) (θ₀, u₀) := (contDiff_Phi ς D B f A).contDiffAt
  have inv : (fderiv ℝ (Phi ς D B f A) (θ₀, u₀) ∘L .inr ℝ (ℝ × ℝ × ℝ) E).IsInvertible := by
    have h1 : HasFDerivAt (fun v => Phi ς D B f A (θ₀, v))
        (fderiv ℝ (Phi ς D B f A) (θ₀, u₀) ∘L .inr ℝ (ℝ × ℝ × ℝ) E) u₀ :=
      (cd.differentiableAt (by simp)).hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right θ₀ u₀)
    rw [h1.unique (hasFDerivAt_Phi ς D B f A a₀ (z₀ a₀) b₀ u₀)]
    exact volterra_invertible _
  set ψ := cd.implicitFunction (by simp) inv with hψ
  have ψ0 : ψ θ₀ = u₀ := cd.implicitFunction_apply_self (by simp) inv
  have cψ : ContDiffAt ℝ ω ψ θ₀ := cd.contDiffAt_implicitFunction (by simp) inv
  have eψ : ∀ᶠ θ in 𝓝 θ₀, Phi ς D B f A (θ, ψ θ) = 0 := by
    have := cd.eventually_apply_implicitFunction (by simp) inv
    rwa [h0] at this
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun θ => ψ θ ⟨1, one⟩, ?_, ?_, ?_⟩
  · exact (ContinuousMap.evalCLM ℝ (⟨1, one⟩ : I)).contDiff.contDiffAt.comp θ₀ cψ
  · change ψ θ₀ ⟨1, one⟩ = _
    rw [ψ0]; simp [hu₀]
  intro η hη
  have near : ∀ᶠ θ in 𝓝 θ₀, dist (ψ θ) u₀ < η := by
    have := cψ.continuousAt.eventually (Metric.ball_mem_nhds (ψ θ₀) hη)
    rw [ψ0] at this; exact this
  have ne : ∀ᶠ θ : ℝ × ℝ × ℝ in 𝓝 θ₀, θ.2.2 - θ.1 ≠ 0 := by
    have : Continuous fun θ : ℝ × ℝ × ℝ => θ.2.2 - θ.1 := by fun_prop
    exact this.continuousAt.eventually_ne (sub_ne_zero.2 hab.symm)
  filter_upwards [eψ, near, ne] with θ h1 h2 h3
  obtain ⟨a, ζ, b⟩ := θ
  simp only at h3 ⊢
  set u := ψ (a, ζ, b) with hu
  set n : E := (b - a) • NN ς D B f A a b u with hn
  set w : ℝ → ℝ := fun x => ζ + ∫ s in (0 : ℝ)..(x - a) / (b - a), ext n s with hw
  -- `w` at the point with parameter `r` is `u r`
  have wu : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), w (a + (b - a) * r) = u ⟨r, hr⟩ := by
    intro r hr
    have e : (a + (b - a) * r - a) / (b - a) = r := by field_simp; ring
    have h4 := DFunLike.congr_fun h1 (⟨r, hr⟩ : I)
    simp only [Phi, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, ContinuousMap.zero_apply] at h4
    rw [J_apply] at h4
    simp only [hw]
    rw [e]
    linarith
  refine ⟨w, fun x hx => ?_, by simp [hw], ?_, fun r hr => ?_⟩
  · -- write `x = a + (b - a) r`
    set r := (x - a) / (b - a) with hrdef
    have hxr : x = a + (b - a) * r := by rw [hrdef]; field_simp; ring
    have hr : r ∈ Icc (0 : ℝ) 1 := by
      rw [mem_uIcc] at hx
      rcases lt_or_gt_of_ne h3 with h | h
      · rcases hx with hx | hx
        · linarith [hx.1, hx.2]
        · exact ⟨div_nonneg_of_nonpos (by linarith [hx.2]) h.le,
            (div_le_one_of_neg h).2 (by linarith [hx.1])⟩
      · rcases hx with hx | hx
        · exact ⟨div_nonneg (by linarith [hx.1]) h.le, (div_le_one h).2 (by linarith [hx.2])⟩
        · linarith [hx.1, hx.2]
    have d1 : HasDerivAt (fun x => (x - a) / (b - a)) (1 / (b - a)) x :=
      ((hasDerivAt_id x).sub_const a).div_const (b - a)
    have d2 := ((hasDerivAt_prim n r).comp x d1).const_add ζ
    refine d2.congr_deriv ?_
    rw [ext_of_mem _ hr, hn, ContinuousMap.smul_apply, NN_apply, smul_eq_mul]
    simp only
    rw [← wu r hr, ← hxr]
    field_simp
  · have := wu 1 one
    rw [← this]; congr 1; ring
  · rw [wu r hr]
    have h5 := (ContinuousMap.dist_lt_iff hη).1 h2 ⟨r, hr⟩
    rw [Real.dist_eq] at h5
    exact h5

end Gasull3.Upper
