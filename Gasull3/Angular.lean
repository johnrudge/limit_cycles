module

public import Gasull3.Closed

/-! # The closed solution as a `π`-periodic function of the polar angle -/

@[expose] public section

open Set Function Real

namespace Gasull3

/-- Periodic extension of a closed solution of a scalar ODE. -/
theorem exists_periodic_extension {f : ℝ → ℝ} {g : ℝ → ℝ} {u T : ℝ} (hT : 0 < T)
    (hg : Periodic g T) (hf : ∀ x ∈ Icc u (u + T), HasDerivWithinAt f (g x) (Icc u (u + T)) x)
    (he : f u = f (u + T)) :
    ∃ M : ℝ → ℝ, Periodic M T ∧ (∀ x, HasDerivAt M (g x) x) ∧
      ∀ x ∈ Icc u (u + T), M x = f x := by
  set M : ℝ → ℝ := fun x => f (toIcoMod hT u x) with hM
  have per : Periodic M T := fun x => by simp only [hM, toIcoMod_add_right]
  have eqIco : ∀ x ∈ Ico u (u + T), M x = f x := fun x hx => by
    simp only [hM, (toIcoMod_eq_self hT).2 hx]
  have eqIcc : ∀ x ∈ Icc u (u + T), M x = f x := fun x hx => by
    rcases hx.2.eq_or_lt with h | h
    · rw [h, per, eqIco u ⟨le_rfl, by linarith⟩, he]
    · exact eqIco x ⟨hx.1, h⟩
  have key : ∀ x ∈ Ico u (u + T), HasDerivAt M (g x) x := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst h
      have hu : u ∈ Icc u (u + T) := ⟨le_rfl, hx.2.le⟩
      have hv : u + T ∈ Icc u (u + T) := ⟨hx.2.le, le_rfl⟩
      have r : HasDerivWithinAt M (g u) (Ici u) u := by
        have := (hf u hu).congr (fun y hy => eqIcc y hy) (eqIcc u hu)
        exact this.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
      have l : HasDerivWithinAt M (g u) (Iic u) u := by
        have h1 := (hf _ hv).congr (fun y hy => eqIcc y hy) (eqIcc _ hv)
        have h2 : HasDerivWithinAt (fun y => M (y + T)) (g (u + T)) (Icc (u - T) u) u := by
          have h3 : HasDerivWithinAt (fun y : ℝ => y + T) 1 (Icc (u - T) u) u :=
            ((hasDerivAt_id u).add_const T).hasDerivWithinAt
          have h5 : MapsTo (fun y : ℝ => y + T) (Icc (u - T) u) (Icc u (u + T)) :=
            fun y hy => ⟨by dsimp only; linarith [hy.1], by dsimp only; linarith [hy.2]⟩
          have h6 := h1.scomp u h3 h5
          rw [one_smul] at h6
          exact h6
        rw [hg u] at h2
        have h4 : (fun y => M (y + T)) = M := funext per
        rw [h4] at h2
        exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith))
      have := l.union r
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · have hx' : x ∈ Icc u (u + T) := ⟨hx.1, hx.2.le⟩
      exact ((hf x hx').congr (fun y hy => eqIcc y hy) (eqIcc x hx')).hasDerivAt
        (Icc_mem_nhds h hx.2)
  refine ⟨M, per, fun x => ?_, eqIcc⟩
  have h1 := key _ (toIcoMod_mem_Ico hT u x)
  set n := toIcoDiv hT u x
  have hx : toIcoMod hT u x = x - n • T := rfl
  rw [hx] at h1
  have h2 := h1.comp x ((hasDerivAt_id x).sub_const (n • T))
  have e1 : M ∘ (fun y => id y - n • T) = M := by
    funext y; simpa using per.sub_zsmul_eq n
  have e2 : g (x - n • T) = g x := hg.sub_zsmul_eq n
  rw [e1, e2, mul_one] at h2
  exact h2

namespace Coef

variable (k : Coef ℝ)

/-- Denominator in the polar angle: `θ' = aD θ M / M`. -/
noncomputable def aD (θ M : ℝ) : ℝ := k.al (cos θ) (sin θ) * M + k.be (cos θ) (sin θ)

/-- The equation for `M = 1 / r²` as a function of `θ`. -/
noncomputable def F (θ M : ℝ) : ℝ :=
  -2 * M * (k.pA (cos θ) (sin θ) * M + k.pB (cos θ) (sin θ)) / k.aD θ M

/-- `∂F/∂M`. -/
noncomputable def FM (θ M : ℝ) : ℝ :=
  -2 * (k.pA (cos θ) (sin θ) * k.al (cos θ) (sin θ) * M ^ 2 +
    2 * k.pA (cos θ) (sin θ) * k.be (cos θ) (sin θ) * M +
    k.pB (cos θ) (sin θ) * k.be (cos θ) (sin θ)) / k.aD θ M ^ 2

/-- A hyperbolic `π`-periodic solution of the angular equation. -/
structure AngCycle (M : ℝ → ℝ) : Prop where
  per : Periodic M π
  sol : ∀ θ, HasDerivAt M (k.F θ (M θ)) θ
  pos : ∀ θ, 0 < M θ
  neg : ∀ θ, k.aD θ (M θ) < 0
  hyp : ∫ θ in (-(π / 2))..(π / 2), k.FM θ (M θ) ≠ 0

lemma aD_pi (θ M : ℝ) : k.aD (θ + π) M = k.aD θ M := by
  simp only [aD, cos_add_pi, sin_add_pi, al, be, L, Q]; ring

lemma F_pi (θ M : ℝ) : k.F (θ + π) M = k.F θ M := by
  unfold F
  rw [aD_pi]
  simp only [cos_add_pi, sin_add_pi, pA, pB, L, Q]; ring

lemma FM_pi (θ M : ℝ) : k.FM (θ + π) M = k.FM θ M := by
  unfold FM
  rw [aD_pi]
  simp only [cos_add_pi, sin_add_pi, pA, pB, al, be, L, Q]; ring

lemma tan_half_mem {θ : ℝ} (h : θ ∈ Icc (-(π / 2)) (π / 2)) :
    0 < cos (θ / 2) ∧ tan (θ / 2) ∈ Icc (-1 : ℝ) 1 := by
  have hp := pi_pos
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨hc, ?_, ?_⟩
  · have := strictMonoOn_tan.monotoneOn (a := -(π / 4)) (b := θ / 2)
      ⟨by linarith, by linarith⟩ ⟨by linarith [h.1], by linarith [h.2]⟩ (by linarith [h.1])
    rwa [tan_neg, tan_pi_div_four] at this
  · have := strictMonoOn_tan.monotoneOn (a := θ / 2) (b := π / 4)
      ⟨by linarith [h.1], by linarith [h.2]⟩ ⟨by linarith, by linarith⟩ (by linarith [h.2])
    rwa [tan_pi_div_four] at this

lemma cos_sin_half {θ : ℝ} (hc : cos (θ / 2) ≠ 0) :
    1 - tan (θ / 2) ^ 2 = (1 + tan (θ / 2) ^ 2) * cos θ ∧
      2 * tan (θ / 2) = (1 + tan (θ / 2) ^ 2) * sin θ := by
  have h1 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; congr 1; ring
  have h3 := sin_sq_add_cos_sq (θ / 2)
  have h4 : 1 + tan (θ / 2) ^ 2 = 1 / cos (θ / 2) ^ 2 := by
    rw [tan_eq_sin_div_cos]; field_simp; linarith
  constructor
  · rw [h4, h1, show 1 - tan (θ / 2) ^ 2 = 2 - (1 + tan (θ / 2) ^ 2) by ring, h4]
    field_simp
  · rw [h4, h2, tan_eq_sin_div_cos]
    field_simp

section hom
variable {k} {S c s m : ℝ}
lemma hom_A : k.pA (S * c) (S * s) = S ^ 2 * k.pA c s := by simp only [pA, L]; ring
lemma hom_B : k.pB (S * c) (S * s) = S ^ 4 * k.pB c s := by simp only [pB, Q]; ring
lemma hom_al : k.al (S * c) (S * s) = S ^ 2 * k.al c s := by simp only [al, L]; ring
lemma hom_be : k.be (S * c) (S * s) = S ^ 4 * k.be c s := by simp only [be, Q]; ring
end hom

theorem ChartCycle.exists_angCycle {k : Coef ℝ} {μ ψ : ℝ → ℝ} (h : k.ChartCycle μ ψ) :
    ∃ M, k.AngCycle M ∧ M (π / 2) = μ 1 / 4 := by
  set τ : ℝ → ℝ := fun θ => tan (θ / 2) with hτ
  set I : Set ℝ := Icc (-(π / 2)) (π / 2) with hI
  have hmem : ∀ θ ∈ I, τ θ ∈ Icc (-1 : ℝ) 1 := fun θ hθ => (tan_half_mem hθ).2
  have dτ : ∀ θ ∈ I, HasDerivAt τ ((1 + τ θ ^ 2) / 2) θ := by
    intro θ hθ
    have hc := (tan_half_mem hθ).1.ne'
    have := (hasDerivAt_tan hc).comp θ ((hasDerivAt_id θ).div_const 2)
    refine this.congr_deriv ?_
    simp only [hτ]
    rw [← inv_one_add_tan_sq hc]
    field_simp
  have hS : ∀ θ, (0 : ℝ) < 1 + τ θ ^ 2 := fun θ => by positivity
  have hX : ∀ θ ∈ I, 1 - τ θ ^ 2 = (1 + τ θ ^ 2) * cos θ ∧ 2 * τ θ = (1 + τ θ ^ 2) * sin θ :=
    fun θ hθ => cos_sin_half (tan_half_mem hθ).1.ne'
  set f : ℝ → ℝ := fun θ => μ (τ θ) / (1 + τ θ ^ 2) ^ 2 with hf
  have hμf : ∀ θ, μ (τ θ) = (1 + τ θ ^ 2) ^ 2 * f θ := fun θ => by
    simp only [hf]; have := (hS θ).ne'; field_simp
  have hA : ∀ θ ∈ I, k.tA (τ θ) = (1 + τ θ ^ 2) ^ 2 * k.pA (cos θ) (sin θ) := fun θ hθ => by
    rw [tA, (hX θ hθ).1, (hX θ hθ).2, hom_A]
  have hB : ∀ θ ∈ I, k.tB (τ θ) = (1 + τ θ ^ 2) ^ 4 * k.pB (cos θ) (sin θ) := fun θ hθ => by
    rw [tB, (hX θ hθ).1, (hX θ hθ).2, hom_B]
  have ha : ∀ θ ∈ I, k.ta (τ θ) = (1 + τ θ ^ 2) ^ 2 * k.al (cos θ) (sin θ) := fun θ hθ => by
    rw [ta, (hX θ hθ).1, (hX θ hθ).2, hom_al]
  have hb : ∀ θ ∈ I, k.tb (τ θ) = (1 + τ θ ^ 2) ^ 4 * k.be (cos θ) (sin θ) := fun θ hθ => by
    rw [tb, (hX θ hθ).1, (hX θ hθ).2, hom_be]
  have hD : ∀ θ ∈ I, k.D (τ θ) (μ (τ θ)) = (1 + τ θ ^ 2) ^ 4 * k.aD θ (f θ) := fun θ hθ => by
    rw [D, ha θ hθ, hb θ hθ, hμf, aD]; ring
  have hneg : ∀ θ ∈ I, k.aD θ (f θ) < 0 := fun θ hθ => by
    have := h.neg _ (hmem θ hθ)
    rw [hD θ hθ] at this
    by_contra hc
    linarith [mul_nonneg (pow_pos (hS θ) 4).le (not_lt.1 hc)]
  have df : ∀ θ ∈ I, HasDerivWithinAt f (k.F θ (f θ)) I θ := by
    intro θ hθ
    have h1 := (h.sol _ (hmem θ hθ)).scomp θ (dτ θ hθ).hasDerivWithinAt hmem
    have h2 : HasDerivWithinAt (fun θ => (1 + τ θ ^ 2) ^ 2)
        (2 * (1 + τ θ ^ 2) * (2 * τ θ * ((1 + τ θ ^ 2) / 2))) I θ := by
      have := ((((dτ θ hθ).pow 2).const_add 1).pow 2).hasDerivWithinAt (s := I)
      refine this.congr_deriv ?_
      simp
    refine (h1.div h2 (pow_pos (hS θ) 2).ne').congr_deriv ?_
    have n1 := (hS θ).ne'
    have n2 := (hneg θ hθ).ne
    simp only [comp_apply, smul_eq_mul]
    rw [G, hD θ hθ, hA θ hθ, hB θ hθ, hμf, F]
    field_simp
    ring
  have hp := pi_pos
  have hI' : Icc (-(π / 2)) (-(π / 2) + π) = I := by rw [hI]; congr 1; ring
  have t1 : τ (π / 2) = 1 := by
    simp only [hτ]; rw [show π / 2 / 2 = π / 4 by ring, tan_pi_div_four]
  have t2 : τ (-(π / 2)) = -1 := by
    simp only [hτ]; rw [show -(π / 2) / 2 = -(π / 4) by ring, tan_neg, tan_pi_div_four]
  have hends : f (-(π / 2)) = f (π / 2) := by
    simp only [hf, t1, t2, h.per]; norm_num
  -- first extend the right-hand side
  obtain ⟨M, per, dM, eM⟩ : ∃ M : ℝ → ℝ, Periodic M π ∧ (∀ x, HasDerivAt M (k.F x (M x)) x) ∧
      ∀ x ∈ I, M x = f x := by
    set u : ℝ := -(π / 2) with hu
    set g : ℝ → ℝ := fun x => k.F x (f (toIcoMod hp u x)) with hg
    have gper : Periodic g π := fun x => by simp only [hg, toIcoMod_add_right, F_pi]
    have gI : ∀ x ∈ Icc u (u + π), g x = k.F x (f x) := fun x hx => by
      rcases hx.2.eq_or_lt with e | e
      · rw [e, gper]
        simp only [hg, (toIcoMod_eq_self hp).2 (⟨le_rfl, by linarith⟩ : u ∈ Ico u (u + π)), F_pi]
        rw [show u + π = π / 2 by rw [hu]; ring, hends]
      · simp only [hg, (toIcoMod_eq_self hp).2 (⟨hx.1, e⟩ : x ∈ Ico u (u + π))]
    obtain ⟨M, a, b, c⟩ := exists_periodic_extension (f := f) (g := g) (u := u) hp gper
      (fun x hx => by
        rw [gI x hx, hI']; exact df x (hI' ▸ hx))
      (by rw [hends]; congr 1; rw [hu]; ring)
    refine ⟨M, a, fun x => (b x).congr_deriv ?_, fun x hx => c x (hI' ▸ hx)⟩
    have hm := toIcoMod_mem_Ico hp u x
    have : M x = M (toIcoMod hp u x) := by
      rw [show toIcoMod hp u x = x - toIcoDiv hp u x • π from rfl]
      exact (a.sub_zsmul_eq _).symm
    rw [this, c _ ⟨hm.1, hm.2.le⟩]
  have red : ∀ θ, ∃ θ' ∈ I, M θ = M θ' ∧ k.aD θ (M θ) = k.aD θ' (M θ') := by
    intro θ
    have hm := toIcoMod_mem_Ico hp (-(π / 2)) θ
    refine ⟨toIcoMod hp (-(π / 2)) θ, by rw [← hI']; exact ⟨hm.1, hm.2.le⟩, ?_⟩
    rw [show toIcoMod hp (-(π / 2)) θ = θ - toIcoDiv hp (-(π / 2)) θ • π from rfl]
    have e1 := per.sub_zsmul_eq (x := θ) (toIcoDiv hp (-(π / 2)) θ)
    have p2 : Periodic (fun x => k.aD x (M θ)) π := fun x => k.aD_pi x _
    exact ⟨e1.symm, by rw [e1]; exact (p2.sub_zsmul_eq _).symm⟩
  refine ⟨M, ⟨per, dM, fun θ => ?_, fun θ => ?_, ?_⟩, ?_⟩
  · obtain ⟨θ', h', e, _⟩ := red θ
    rw [e, eM _ h']
    exact div_pos (h.pos _ (hmem _ h')) (pow_pos (hS θ') 2)
  · obtain ⟨θ', h', _, e⟩ := red θ
    rw [e, eM _ h']
    exact hneg _ h'
  · set Ψ : ℝ → ℝ := fun θ => ψ (τ θ) - 2 * log (1 + τ θ ^ 2) with hΨ
    have dΨ : ∀ θ ∈ I, HasDerivWithinAt Ψ (k.FM θ (M θ)) I θ := by
      intro θ hθ
      have h1 := (h.dpsi _ (hmem θ hθ)).scomp θ (dτ θ hθ).hasDerivWithinAt hmem
      have h2 := ((((dτ θ hθ).pow 2).const_add 1).log (hS θ).ne').const_mul 2
      refine (h1.sub h2.hasDerivWithinAt).congr_deriv ?_
      have n1 := (hS θ).ne'
      have n2 := (hneg θ hθ).ne
      rw [eM θ hθ]
      simp only [smul_eq_mul, Pi.pow_apply]
      rw [Gm, hD θ hθ, hA θ hθ, hB θ hθ, ha θ hθ, hb θ hθ, hμf, FM]
      field_simp
      ring
    have hle : -(π / 2) ≤ π / 2 := by linarith
    have cM : Continuous M := continuous_iff_continuousAt.2 fun x => (dM x).continuousAt
    have cFM : ContinuousOn (fun θ => k.FM θ (M θ)) I := by
      have : ∀ θ ∈ I, k.aD θ (M θ) ^ 2 ≠ 0 := fun θ hθ => by
        rw [eM θ hθ]; exact pow_ne_zero 2 (hneg θ hθ).ne
      unfold FM
      refine ContinuousOn.div ?_ ?_ this
      · unfold pA pB al be L Q; fun_prop
      · unfold aD al be L Q; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (fun θ hθ => (dΨ θ hθ).continuousWithinAt)
      (fun θ hθ => (dΨ θ ⟨hθ.1.le, hθ.2.le⟩).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2))
      (cFM.intervalIntegrable_of_Icc hle)]
    simp only [hΨ, t1, t2]
    have := h.hyp
    norm_num
    exact sub_ne_zero.2 this
  · rw [eM _ ⟨by linarith, le_rfl⟩]
    simp only [hf, t1]; norm_num

end Coef
end Gasull3
