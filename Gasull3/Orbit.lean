module

public import Gasull3.Defs
public import Gasull3.Angular

/-! # The planar periodic orbit given by a closed angular solution -/

@[expose] public section

open Set Function Real

namespace Gasull3
namespace Coef

variable (k : Coef ℝ)

/-- The vector field with coefficients `k`. -/
def field : ℝ × ℝ → ℝ × ℝ := family k.a k.b k.c k.d k.e k.f

/-- The point at angle `θ` with `1/r² = M θ`. -/
noncomputable def pt (M : ℝ → ℝ) (θ : ℝ) : ℝ × ℝ := (cos θ / √(M θ), sin θ / √(M θ))

variable {k} {M : ℝ → ℝ}

lemma AngCycle.continuous (h : k.AngCycle M) : Continuous M :=
  continuous_iff_continuousAt.2 fun x => (h.sol x).continuousAt

lemma AngCycle.continuous_aD (h : k.AngCycle M) : Continuous fun θ => k.aD θ (M θ) := by
  have := h.continuous
  unfold aD al be L Q; fun_prop

/-- The clock: time (reversed) as a function of the angle. -/
theorem AngCycle.exists_clock (h : k.AngCycle M) :
    ∃ H : ℝ → ℝ, StrictMono H ∧ Surjective H ∧ Continuous H ∧
      (∀ θ, HasDerivAt H (-(M θ / k.aD θ (M θ))) θ) ∧ (∀ θ, H (θ + π) = H θ + H π) ∧ 0 < H π := by
  set p : ℝ → ℝ := fun θ => -(M θ / k.aD θ (M θ)) with hp
  have hpos : ∀ θ, 0 < p θ := fun θ => neg_pos.2 (div_neg_of_pos_of_neg (h.pos θ) (h.neg θ))
  have hc : Continuous p := (h.continuous.div h.continuous_aD fun θ => (h.neg θ).ne).neg
  have hper : Periodic p π := fun θ => by simp only [hp, h.per θ, aD_pi]
  have hint : ∀ a b, IntervalIntegrable p MeasureTheory.volume a b := fun a b =>
    hc.intervalIntegrable a b
  set H : ℝ → ℝ := fun θ => ∫ s in (0 : ℝ)..θ, p s with hH
  have dH : ∀ θ, HasDerivAt H (p θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hint _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have mono : StrictMono H := strictMono_of_hasDerivAt_pos dH hpos
  have cH : Continuous H := continuous_iff_continuousAt.2 fun x => (dH x).continuousAt
  have h0 : H 0 = 0 := by simp [hH]
  refine ⟨H, mono, ?_, cH, dH, fun θ => ?_, h0 ▸ mono pi_pos⟩
  · exact cH.surjective (hper.tendsto_atTop_intervalIntegral_of_pos' (hint 0 π) hpos pi_pos)
      (hper.tendsto_atBot_intervalIntegral_of_pos' (hint 0 π) hpos pi_pos)
  · have := hper.intervalIntegral_add_eq_add 0 θ hint
    simpa [hH] using this

/-- `√M` along a solution, squared. -/
lemma AngCycle.sqrt_facts (h : k.AngCycle M) (θ : ℝ) : 0 < √(M θ) ∧ √(M θ) ^ 2 = M θ :=
  ⟨Real.sqrt_pos.2 (h.pos θ), Real.sq_sqrt (h.pos θ).le⟩

/-- Moving along the angle with the right speed solves the planar system. -/
lemma AngCycle.hasDerivAt_pt (h : k.AngCycle M) {Θ : ℝ → ℝ} {t : ℝ}
    (hΘ : HasDerivAt Θ (k.aD (Θ t) (M (Θ t)) / M (Θ t)) t) :
    HasDerivAt (fun t => pt M (Θ t)) (k.field (pt M (Θ t))) t := by
  obtain ⟨hw, hw2⟩ := h.sqrt_facts (Θ t)
  have hM := h.pos (Θ t)
  have hD := (h.neg (Θ t)).ne
  have d1 : HasDerivAt (fun t => √(M (Θ t)))
      (-(k.pA (cos (Θ t)) (sin (Θ t)) * M (Θ t) + k.pB (cos (Θ t)) (sin (Θ t))) / √(M (Θ t))) t := by
    refine (((h.sol (Θ t)).comp t hΘ).sqrt hM.ne').congr_deriv ?_
    simp only [F, comp_apply]
    field_simp
  have d2 := (hasDerivAt_cos (Θ t)).comp t hΘ
  have d3 := (hasDerivAt_sin (Θ t)).comp t hΘ
  have hcs := sin_sq_add_cos_sq (Θ t)
  have key := (d2.div d1 hw.ne').prodMk (d3.div d1 hw.ne')
  refine key.congr_deriv ?_
  simp only [pt, field, family, comp_apply, aD, pA, pB, al, be, L, Q]
  set w := √(M (Θ t))
  rw [← hw2]
  set s := sin (Θ t)
  set c := cos (Θ t)
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith
  ext
  · dsimp only
    field_simp
    linear_combination (w ^ 2 * (k.a * c + k.b * s)) * hs
  · dsimp only
    field_simp
    linear_combination (k.c * c ^ 3 + k.d * c ^ 2 * s + k.e * c * s ^ 2 + k.f * s ^ 3) * hs

theorem AngCycle.isPeriodicOrbit (h : k.AngCycle M) :
    IsPeriodicOrbit k.field (range (pt M)) := by
  obtain ⟨H, mono, surj, cH, dH, hπ, hpos⟩ := h.exists_clock
  set e := mono.orderIsoOfSurjective H surj
  have he : ∀ s, H (e.symm s) = s := fun s => e.apply_symm_apply s
  have ce : Continuous e.symm := e.symm.continuous
  set Θ : ℝ → ℝ := fun t => e.symm (-t) with hΘ
  have dΘ : ∀ t, HasDerivAt Θ (k.aD (Θ t) (M (Θ t)) / M (Θ t)) t := by
    intro t
    have hM := (h.pos (Θ t)).ne'
    have hD := (h.neg (Θ t)).ne
    have h1 := HasDerivAt.of_local_left_inverse (a := -t) ce.continuousAt (dH (e.symm (-t)))
      (neg_ne_zero.2 (div_ne_zero hM hD)) (Filter.Eventually.of_forall he)
    refine (h1.comp t (hasDerivAt_neg t)).congr_deriv ?_
    simp only [hΘ] at hM hD ⊢
    field_simp
  have h2 : ∀ θ, H (θ + 2 * π) = H θ + 2 * H π := fun θ => by
    rw [show θ + 2 * π = θ + π + π by ring, hπ, hπ]; ring
  refine ⟨fun t => pt M (Θ t), 2 * H π, by linarith, fun t => h.hasDerivAt_pt (dΘ t), fun t => ?_,
    ⟨-H 0, -H π, ?_⟩, ?_⟩
  · have e1 : Θ (t + 2 * H π) + 2 * π = Θ t := by
      apply mono.injective
      rw [h2]; simp only [hΘ, he]; ring
    have p2 : M (Θ (t + 2 * H π)) = M (Θ t) := by
      rw [← e1, show Θ (t + 2 * H π) + 2 * π = Θ (t + 2 * H π) + π + π by ring, h.per, h.per]
    simp only [pt, p2]
    rw [← e1, cos_add_two_pi, sin_add_two_pi]
  · have e0 : ∀ φ, Θ (-H φ) = φ := fun φ => by
      apply mono.injective; simp only [hΘ, he]; ring
    simp only [e0, pt, ne_eq, Prod.mk.injEq, not_and_or]
    left
    have hM : M π = M 0 := by simpa using h.per 0
    have := (h.sqrt_facts 0).1
    rw [cos_zero, cos_pi, hM]
    intro hh
    field_simp at hh
    norm_num at hh
  · ext p
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨-H θ, by
        have : Θ (-H θ) = θ := by apply mono.injective; simp only [hΘ, he]; ring
        simp only [this]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Θ t, rfl⟩

end Coef
end Gasull3
