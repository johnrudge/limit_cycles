module

public import Mathlib

/-! # Calculus lemmas for functions of two real variables -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper

/-- Partial derivative in the first variable. -/
noncomputable def dx (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)
/-- Partial derivative in the second variable. -/
noncomputable def dy (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

abbrev Sm (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop := ContDiffAt ℝ ω F p

variable {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

lemma Sm.diff (h : Sm F p) : DifferentiableAt ℝ F p := h.differentiableAt (by simp)

lemma Sm.fd (h : Sm F p) : ContDiffAt ℝ ω (fderiv ℝ F) p := h.fderiv_right (by simp)

lemma Sm.dx (h : Sm F p) : Sm (dx F) p := h.fd.clm_apply contDiffAt_const
lemma Sm.dy (h : Sm F p) : Sm (dy F) p := h.fd.clm_apply contDiffAt_const

lemma Sm.ev (h : Sm F p) : ∀ᶠ q in 𝓝 p, Sm F q := by
  exact h.eventually (by simp)

/-- Chain rule along a curve. -/
lemma chain (h : DifferentiableAt ℝ F p) {u v : ℝ → ℝ} {u' v' s : ℝ} (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) (hp : (u s, v s) = p) :
    HasDerivAt (fun s => F (u s, v s)) (u' * dx F p + v' * dy F p) s := by
  subst hp
  have := h.hasFDerivAt.comp_hasDerivAt s (hu.prodMk hv)
  refine this.congr_deriv ?_
  have e : ((u', v') : ℝ × ℝ) = u' • (1, 0) + v' • (0, 1) := by simp
  rw [e, map_add, map_smul, map_smul]; rfl

lemma hasDerivAt_x (h : DifferentiableAt ℝ F p) : HasDerivAt (fun s => F (s, p.2)) (dx F p) p.1 := by
  simpa using chain h (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2) rfl

lemma hasDerivAt_y (h : DifferentiableAt ℝ F p) : HasDerivAt (fun s => F (p.1, s)) (dy F p) p.2 := by
  simpa using chain h (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2) rfl

lemma dx_dy (h : Sm F p) : dx (dy F) p = dy (dx F) p := by
  have hs : IsSymmSndFDerivAt ℝ F p := h.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p := h.fd.differentiableAt (by simp)
  have e : ∀ v w : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ F q v) p w = fderiv ℝ (fderiv ℝ F) p w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  change fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (1, 0) = fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (0, 1)
  rw [e, e]
  exact hs _ _

/-- A linear scalar equation `y' = y m`: positivity propagates. -/
theorem linear_pos {y m : ℝ → ℝ} {a b s : ℝ} (hd : ∀ t ∈ Ioo a b, HasDerivAt y (y t * m t) t)
    (hm : ContinuousOn m (Ioo a b)) (hs : s ∈ Ioo a b) (h0 : 0 < y s) : ∀ t ∈ Ioo a b, 0 < y t := by
  set K : ℝ → ℝ := fun t => ∫ r in s..t, m r with hK
  have dK : ∀ t ∈ Ioo a b, HasDerivAt K (m t) t := fun t ht => by
    have hsub : uIcc s t ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hs ht
    exact intervalIntegral.integral_hasDerivAt_right ((hm.mono hsub).intervalIntegrable)
      (hm.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hm.continuousAt (isOpen_Ioo.mem_nhds ht))
  have dw : ∀ t ∈ Ioo a b, HasDerivAt (fun t => y t * Real.exp (-K t)) 0 t := fun t ht => by
    refine ((hd t ht).mul (dK t ht).neg.exp).congr_deriv ?_
    ring
  have hc : ∀ t ∈ Ioo a b, y t * Real.exp (-K t) = y s * Real.exp (-K s) := fun t ht =>
    (convex_Ioo a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun r hr => (dw r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hr]
        ext; simp [(dw r hr).deriv]) ht hs
  intro t ht
  have h1 : 0 < y t * Real.exp (-K t) := by rw [hc t ht]; positivity
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 h1

/-- An odd smooth function with vanishing derivative at `0` is `o(σ²)`, and its derivative `o(σ)`. -/
theorem odd_small {g g' : ℝ → ℝ} (hg : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (g' s) s)
    (hg' : DifferentiableAt ℝ g' 0) (h0 : g' 0 = 0) (hodd : ∀ᶠ s in 𝓝 (0 : ℝ), g (-s) = -g s) :
    Tendsto (fun s => g' s / s) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun s => g s / s ^ 2) (𝓝[>] 0) (𝓝 0) := by
  -- `g'` is even
  have heven : ∀ᶠ s in 𝓝 (0 : ℝ), g' (-s) = g' s := by
    have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    filter_upwards [hodd.eventually_nhds, hg, hn.eventually hg] with s h1 h2 h3
    have a : HasDerivAt (fun s => g (-s)) (-g' (-s)) s := by
      exact (h3.scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
    have b : HasDerivAt (fun s => g (-s)) (-g' s) s := h2.neg.congr_of_eventuallyEq h1
    linarith [a.unique b]
  have hd0 : deriv g' 0 = 0 := by
    have a : HasDerivAt g' (deriv g' 0) (-0) := by simpa using hg'.hasDerivAt
    have b : HasDerivAt (fun s => g' (-s)) (-deriv g' 0) 0 := by
      exact (a.scomp (0 : ℝ) (hasDerivAt_neg 0)).congr_deriv (by simp)
    have c : HasDerivAt (fun s => g' (-s)) (deriv g' 0) 0 :=
      hg'.hasDerivAt.congr_of_eventuallyEq heven
    linarith [b.unique c]
  have t1 : Tendsto (fun s => g' s / s) (𝓝[>] 0) (𝓝 0) := by
    have := hasDerivAt_iff_tendsto_slope.1 hg'.hasDerivAt
    rw [hd0] at this
    refine (this.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)).congr fun s => ?_
    simp [slope_def_field, h0]
  refine ⟨t1, ?_⟩
  have hg0 : g 0 = 0 := by have := hodd.self_of_nhds; simp at this; linarith
  have hgc : ContinuousAt g 0 := hg.self_of_nhds.continuousAt
  have h2 : Tendsto (fun s => g' s / (2 * s)) (𝓝[>] 0) (𝓝 0) := by
    have := t1.div_const 2
    rw [zero_div] at this
    exact this.congr fun s => by rw [div_div, mul_comm]
  refine HasDerivAt.lhopital_zero_nhdsGT (f := g) (g := fun s => s ^ 2) (f' := g')
    (g' := fun s => 2 * s) (nhdsWithin_le_nhds hg)
    (Eventually.of_forall fun s => by simpa using hasDerivAt_pow 2 s) ?_ ?_ ?_ h2
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : (0 : ℝ) < s := hs
    positivity
  · have := hgc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)); rwa [hg0] at this
  · have : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2 (M := ℝ)).tendsto 0
    exact this.mono_left nhdsWithin_le_nhds

end Gasull3.Upper
