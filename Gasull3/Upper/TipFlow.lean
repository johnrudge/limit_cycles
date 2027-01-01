module

public import Gasull3.Upper.Flow
public import Gasull3.Upper.Smooth

/-!
# The planar flow near a point `(X, 0)`, `X > 0`

The solution of `x' = y, y' = g(x, y)` from `(X, 0)` at time `η` is `(X + η² c, η b)` with `b, c`
analytic in `(η, X)`. The scaled system is regular at `η = 0`, so the implicit function theorem
applies there.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff unitInterval

namespace Gasull3.Upper

/-- `y'` for the planar system. -/
def gg (D B f A x y : ℝ) : ℝ := 2 * A * y - x ^ 3 - D * x ^ 2 * y - B * x * y ^ 2 + f * y ^ 3

def fld (D B f A : ℝ) (P : ℝ × ℝ) : ℝ × ℝ := (P.2, gg D B f A P.1 P.2)

lemma contDiff_fld (D B f A : ℝ) : ContDiff ℝ 1 (fld D B f A) := by
  unfold fld gg; fun_prop

/-- Uniqueness for the planar system. -/
theorem plane_unique {D B f A η : ℝ} {P Q : ℝ → ℝ × ℝ}
    (hP : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt P (η • fld D B f A (P r)) r)
    (hQ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt Q (η • fld D B f A (Q r)) r) (h0 : P 0 = Q 0) :
    EqOn P Q (Icc 0 1) := by
  have cP : ContinuousOn P (Icc 0 1) := fun r hr => (hP r hr).continuousAt.continuousWithinAt
  have cQ : ContinuousOn Q (Icc 0 1) := fun r hr => (hQ r hr).continuousAt.continuousWithinAt
  obtain ⟨M₁, h1⟩ := (isCompact_Icc.image_of_continuousOn cP).isBounded.subset_closedBall 0
  obtain ⟨M₂, h2⟩ := (isCompact_Icc.image_of_continuousOn cQ).isBounded.subset_closedBall 0
  set s := Metric.closedBall (0 : ℝ × ℝ) (max M₁ M₂)
  have hs1 : ∀ r ∈ Icc (0 : ℝ) 1, P r ∈ s := fun r hr =>
    Metric.closedBall_subset_closedBall (le_max_left _ _) (h1 (mem_image_of_mem _ hr))
  have hs2 : ∀ r ∈ Icc (0 : ℝ) 1, Q r ∈ s := fun r hr =>
    Metric.closedBall_subset_closedBall (le_max_right _ _) (h2 (mem_image_of_mem _ hr))
  obtain ⟨K, hK⟩ := (((contDiff_fld D B f A).const_smul η).contDiffOn (s := s)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => η • fld D B f A) (s := fun _ => s)
    (fun t _ => hK) cP
    (fun r hr => (hP r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt) (fun r hr => hs1 r ⟨hr.1, hr.2.le⟩) cQ
    (fun r hr => (hQ r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt) (fun r hr => hs2 r ⟨hr.1, hr.2.le⟩) h0

/-- `g(X + η² J u, η u)` in `C([0,1])`. -/
noncomputable def GG (D B f A : ℝ) (q : ℝ × ℝ) (u : E) : E :=
  (2 * A) • (q.1 • u) - (q.2 • (1 : E) + q.1 ^ 2 • J u) ^ 3
    - D • ((q.2 • (1 : E) + q.1 ^ 2 • J u) ^ 2 * (q.1 • u))
    - B • ((q.2 • (1 : E) + q.1 ^ 2 • J u) * (q.1 • u) ^ 2) + f • (q.1 • u) ^ 3

lemma GG_apply (D B f A : ℝ) (q : ℝ × ℝ) (u : E) (r : I) :
    GG D B f A q u r = gg D B f A (q.2 + q.1 ^ 2 * J u r) (q.1 * u r) := by
  simp [GG, gg]; ring

noncomputable def Psi (D B f A : ℝ) (p : (ℝ × ℝ) × E) : E := p.2 - J (GG D B f A p.1 p.2)

lemma contDiff_Psi (D B f A : ℝ) : ContDiff ℝ ω (Psi D B f A) := by
  unfold Psi GG
  fun_prop

theorem tip_flow (D B f A X₀ : ℝ) : ∃ b c : ℝ × ℝ → ℝ, Sm b (0, X₀) ∧ Sm c (0, X₀) ∧
    b (0, X₀) = -X₀ ^ 3 ∧ c (0, X₀) = -X₀ ^ 3 / 2 ∧
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, X₀), p.1 ≠ 0 →
      HasDerivAt (fun η => p.2 + η ^ 2 * c (η, p.2)) (p.1 * b p) p.1 ∧
      HasDerivAt (fun η => η * b (η, p.2))
        (gg D B f A (p.2 + p.1 ^ 2 * c p) (p.1 * b p)) p.1 := by
  set u₀ : E := (-X₀ ^ 3) • iota with hu₀
  have J1 : ∀ k : ℝ, ∀ r : I, J (k • (1 : E)) r = k * r := fun k r =>
    J_eq (F := fun x => k * x) (by simp) (fun r hr => by
      refine ((hasDerivAt_id r).const_mul k).congr_deriv ?_
      rw [ext_of_mem _ hr]; simp) r
  have J2 : ∀ r : I, J iota r = (r : ℝ) ^ 2 / 2 := fun r =>
    J_eq (F := fun x => x ^ 2 / 2) (by simp) (fun r hr => by
      refine ((hasDerivAt_pow 2 r).div_const 2).congr_deriv ?_
      rw [ext_of_mem _ hr]; simp [iota]) r
  have G0 : ∀ u : E, GG D B f A (0, X₀) u = (-X₀ ^ 3) • (1 : E) := fun u => by
    ext r; rw [GG_apply]; simp [gg]
  have h0 : Psi D B f A ((0, X₀), u₀) = 0 := by
    ext r
    simp only [Psi, G0, ContinuousMap.sub_apply, J1]
    simp [hu₀, iota]
  have cd : ContDiffAt ℝ ω (Psi D B f A) ((0, X₀), u₀) := (contDiff_Psi D B f A).contDiffAt
  have inv : (fderiv ℝ (Psi D B f A) ((0, X₀), u₀) ∘L .inr ℝ (ℝ × ℝ) E).IsInvertible := by
    have h1 : HasFDerivAt (fun v => Psi D B f A ((0, X₀), v))
        (fderiv ℝ (Psi D B f A) ((0, X₀), u₀) ∘L .inr ℝ (ℝ × ℝ) E) u₀ :=
      (cd.differentiableAt (by simp)).hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right (0, X₀) u₀)
    have h2 : HasFDerivAt (fun v => Psi D B f A ((0, X₀), v)) (ContinuousLinearMap.id ℝ E) u₀ := by
      simp only [Psi, G0]
      exact (hasFDerivAt_id u₀).sub_const _
    rw [h1.unique h2]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  set ψ := cd.implicitFunction (by simp) inv with hψ
  have ψ0 : ψ (0, X₀) = u₀ := cd.implicitFunction_apply_self (by simp) inv
  have cψ : ContDiffAt ℝ ω ψ (0, X₀) := cd.contDiffAt_implicitFunction (by simp) inv
  have eψ : ∀ᶠ θ in 𝓝 ((0, X₀) : ℝ × ℝ), Psi D B f A (θ, ψ θ) = 0 := by
    have := cd.eventually_apply_implicitFunction (by simp) inv
    rwa [h0] at this
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set e1 : I := ⟨1, one⟩ with he1
  -- the curve for given `(η, X)`, parametrised by `[0,1]`
  set cx : ℝ × ℝ → ℝ → ℝ := fun q r => q.2 + q.1 ^ 2 * ∫ s in (0 : ℝ)..r, ext (ψ q) s with hcx
  set cy : ℝ × ℝ → ℝ → ℝ := fun q r => q.1 * ∫ s in (0 : ℝ)..r, ext (GG D B f A q (ψ q)) s with hcy
  have dcx : ∀ q, Psi D B f A (q, ψ q) = 0 → ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt (cx q) (q.1 * cy q r) r ∧
      HasDerivAt (cy q) (q.1 * gg D B f A (cx q r) (cy q r)) r := by
    intro q hq r hr
    have hu : ψ q ⟨r, hr⟩ = ∫ s in (0 : ℝ)..r, ext (GG D B f A q (ψ q)) s := by
      have := DFunLike.congr_fun hq (⟨r, hr⟩ : I)
      simp only [Psi, ContinuousMap.sub_apply, ContinuousMap.zero_apply] at this
      rw [J_apply] at this
      linarith
    constructor
    · refine (((hasDerivAt_prim (ψ q) r).const_mul (q.1 ^ 2)).const_add q.2).congr_deriv ?_
      rw [ext_of_mem _ hr, hu]; simp only [hcy]; ring
    · refine ((hasDerivAt_prim (GG D B f A q (ψ q)) r).const_mul q.1).congr_deriv ?_
      rw [ext_of_mem _ hr, GG_apply, hu]
      rfl
  have endp : ∀ q, Psi D B f A (q, ψ q) = 0 →
      cx q 1 = q.2 + q.1 ^ 2 * J (ψ q) e1 ∧ cy q 1 = q.1 * ψ q e1 := by
    intro q hq
    refine ⟨rfl, ?_⟩
    have := DFunLike.congr_fun hq e1
    simp only [Psi, ContinuousMap.sub_apply, ContinuousMap.zero_apply] at this
    rw [J_apply] at this
    simp only [hcy]; rw [← sub_eq_zero.1 this]
  -- consistency between different end times
  have cons : ∀ X η₁ ρ : ℝ, ρ ∈ Icc (0 : ℝ) 1 → Psi D B f A ((η₁, X), ψ (η₁, X)) = 0 →
      Psi D B f A ((ρ * η₁, X), ψ (ρ * η₁, X)) = 0 →
      cx (ρ * η₁, X) 1 = cx (η₁, X) ρ ∧ cy (ρ * η₁, X) 1 = cy (η₁, X) ρ := by
    intro X η₁ ρ hρ h1 h2
    have key := plane_unique (D := D) (B := B) (f := f) (A := A) (η := ρ * η₁)
      (P := fun r => (cx (ρ * η₁, X) r, cy (ρ * η₁, X) r))
      (Q := fun r => (cx (η₁, X) (ρ * r), cy (η₁, X) (ρ * r)))
      (fun r hr => by
        have := dcx _ h2 r hr
        exact this.1.prodMk this.2)
      (fun r hr => by
        have hm : ρ * r ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hρ.1 hr.1, (mul_le_of_le_one_left hr.1 hρ.2).trans hr.2⟩
        have := dcx _ h1 _ hm
        have dl : HasDerivAt (fun r => ρ * r) ρ r := by
          simpa using (hasDerivAt_id r).const_mul ρ
        refine ((this.1.comp r dl).prodMk (this.2.comp r dl)).congr_deriv ?_
        simp only [fld, Prod.smul_mk, smul_eq_mul]
        ext <;> simp only <;> ring)
      (by simp [hcx, hcy]) one
    simp only [mul_one, Prod.mk.injEq] at key
    exact key
  refine ⟨fun p => ψ p e1, fun p => J (ψ p) e1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ContinuousMap.evalCLM ℝ e1).contDiff.contDiffAt.comp (0, X₀) cψ
  · exact ((ContinuousMap.evalCLM ℝ e1) ∘L J).contDiff.contDiffAt.comp (0, X₀) cψ
  · simp only [ψ0, hu₀]; simp [iota, he1]
  · simp only [ψ0, hu₀, map_smul, ContinuousMap.smul_apply, J2]; simp [he1]; ring
  have t1 : Tendsto (fun p : ℝ × ℝ => ((3 / 2 * p.1, p.2) : ℝ × ℝ)) (𝓝 (0, X₀)) (𝓝 (0, X₀)) := by
    have : ContinuousAt (fun p : ℝ × ℝ => ((3 / 2 * p.1, p.2) : ℝ × ℝ)) (0, X₀) := by fun_prop
    simpa using this.tendsto
  filter_upwards [eψ.eventually_nhds, t1.eventually eψ] with p h1 h2 hp
  obtain ⟨η₀, X⟩ := p
  simp only at hp h2 ⊢
  set η₁ := 3 / 2 * η₀ with hη₁
  have hη₁0 : η₁ ≠ 0 := by positivity
  have tl : Tendsto (fun η : ℝ => ((η, X) : ℝ × ℝ)) (𝓝 η₀) (𝓝 (η₀, X)) := by
    have : ContinuousAt (fun η : ℝ => ((η, X) : ℝ × ℝ)) η₀ := by fun_prop
    exact this.tendsto
  have hρ0 : η₀ / η₁ = 2 / 3 := by rw [hη₁]; field_simp
  have dρ : HasDerivAt (fun η => η / η₁) (1 / η₁) η₀ := (hasDerivAt_id η₀).div_const η₁
  have near : ∀ᶠ η in 𝓝 η₀, η / η₁ ∈ Icc (0 : ℝ) 1 := by
    refine dρ.continuousAt.eventually (Icc_mem_nhds ?_ ?_) <;>
      rw [show (fun η => η / η₁) η₀ = 2 / 3 from hρ0] <;> norm_num
  have ev : ∀ᶠ η in 𝓝 η₀, X + η ^ 2 * J (ψ (η, X)) e1 = cx (η₁, X) (η / η₁) ∧
      η * ψ (η, X) e1 = cy (η₁, X) (η / η₁) := by
    filter_upwards [near, tl.eventually h1] with η a b
    have e : η / η₁ * η₁ = η := by field_simp
    have := cons X η₁ (η / η₁) a h2 (by rw [e]; exact b)
    rw [e, (endp _ b).1, (endp _ b).2] at this
    exact this
  have hm : η₀ / η₁ ∈ Icc (0 : ℝ) 1 := near.self_of_nhds
  have dd := dcx _ h2 _ hm
  have ev0 := ev.self_of_nhds
  constructor
  · refine ((dd.1.comp η₀ dρ).congr_of_eventuallyEq (ev.mono fun η h => h.1)).congr_deriv ?_
    rw [← ev0.2]; simp only; field_simp
  · refine ((dd.2.comp η₀ dρ).congr_of_eventuallyEq (ev.mono fun η h => h.2)).congr_deriv ?_
    rw [← ev0.2, ← ev0.1]; simp only; field_simp

end Gasull3.Upper
