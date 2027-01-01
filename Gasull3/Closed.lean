module

public import Gasull3.Scalar
public import Gasull3.Chain

/-! # From a tube to a closed solution in the chart, with its Floquet exponent -/

@[expose] public section

open Set Function
open scoped NNReal

namespace Gasull3
namespace Coef

variable (k : Coef ℝ)

/-- A closed, positive, hyperbolic solution of `dm/dt = G t m` on `[-1,1]`. The function `ψ` is an
antiderivative of `∂G/∂m` along the solution. -/
structure ChartCycle (μ ψ : ℝ → ℝ) : Prop where
  sol : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt μ (k.G t (μ t)) (Icc (-1) 1) t
  pos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < μ t
  neg : ∀ t ∈ Icc (-1 : ℝ) 1, k.D t (μ t) < 0
  per : μ (-1) = μ 1
  dpsi : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ψ (k.Gm t (μ t)) (Icc (-1) 1) t
  hyp : ψ 1 ≠ ψ (-1)

theorem Tube.exists_chartCycle {k : Coef ℝ} {lo hi Φ lo' hi' Φ' : ℝ → ℝ}
    (T : k.Tube (-1) 1 lo hi Φ lo' hi' Φ') (elo : lo (-1) ≤ lo 1) (ehi : hi 1 ≤ hi (-1))
    (ePhi : Φ 1 < Φ (-1)) :
    ∃ μ ψ, k.ChartCycle μ ψ ∧ μ (-1) ∈ Icc (lo (-1)) (hi (-1)) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  set R : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} with hR
  have hRD : ∀ p ∈ R, k.D p.1 p.2 ≠ 0 := fun p hp =>
    (k.D_neg (T.pos _ hp.1).2.2.1 (T.pos _ hp.1).2.2.2 hp.2).ne
  have hGc := k.continuousOn_G hRD
  have hGmc := k.continuousOn_Gm hRD
  -- compactness of the tube
  have hRcomp : IsCompact R := by
    have : R = (fun q : ℝ × ℝ => (q.1, lo q.1 + q.2 * (hi q.1 - lo q.1))) ''
        (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      ext ⟨t, m⟩
      constructor
      · rintro ⟨ht, hm⟩
        dsimp only at ht hm
        rcases (hm.1.trans hm.2).eq_or_lt with h | h
        · exact ⟨(t, 0), ⟨ht, by simp⟩, by simp; linarith [hm.1, hm.2]⟩
        · refine ⟨(t, (m - lo t) / (hi t - lo t)), ⟨ht, ?_, ?_⟩, ?_⟩
          · exact div_nonneg (by linarith [hm.1]) (by linarith)
          · rw [div_le_one (by linarith)]; linarith [hm.2]
          · have : hi t - lo t ≠ 0 := by linarith
            simp only [Prod.mk.injEq, true_and]
            field_simp
            ring
      · rintro ⟨⟨t', s⟩, ⟨ht, hs⟩, h⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := (T.pos _ ht).2.1
        dsimp only at ht hs this ⊢
        refine ⟨ht, ?_, ?_⟩ <;> dsimp only <;> nlinarith [hs.1, hs.2]
    rw [this]
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
    have h1 : ContinuousOn (fun q : ℝ × ℝ => lo q.1) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      T.clo.comp continuousOn_fst fun q hq => hq.1
    have h2 : ContinuousOn (fun q : ℝ × ℝ => hi q.1) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      T.chi.comp continuousOn_fst fun q hq => hq.1
    exact continuousOn_fst.prodMk (h1.add (continuousOn_snd.mul (h2.sub h1)))
  obtain ⟨C, hC⟩ := hRcomp.exists_bound_of_continuousOn hGc
  obtain ⟨K, hK⟩ := hRcomp.exists_bound_of_continuousOn hGmc
  have hle : ∀ t ∈ Icc (-1 : ℝ) 1, lo t ≤ hi t := fun t ht => (T.pos t ht).2.1
  obtain ⟨μ, hsol, hmem, hper⟩ := exists_closed_solution (G := k.G) hab T.clo T.chi hle
    T.dlo T.dhi T.blo T.bhi elo ehi hGc C.toNNReal
    (fun t ht m hm => (hC (t, m) ⟨ht, hm⟩).trans (Real.le_coe_toNNReal C)) K.toNNReal
    (fun t ht => (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun m => k.Gm t m)
      (fun m hm => (k.hasDerivAt_G t m (hRD (t, m) ⟨ht, hm⟩)).hasDerivWithinAt)
      (fun m hm => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hK (t, m) ⟨ht, hm⟩).trans (Real.le_coe_toNNReal K)))
  have hμc : ContinuousOn μ (Icc (-1) 1) := fun t ht => (hsol t ht).continuousWithinAt
  have hgc : ContinuousOn (fun t => k.Gm t (μ t)) (Icc (-1) 1) :=
    hGmc.comp (continuousOn_id.prodMk hμc) fun t ht => ⟨ht, hmem t ht⟩
  set ψ : ℝ → ℝ := fun t => ∫ s in (-1 : ℝ)..t, k.Gm s (μ s) with hψ
  have dψ : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ψ (k.Gm t (μ t)) (Icc (-1) 1) t := by
    intro t ht
    have : Fact (t ∈ Icc (-1 : ℝ) 1) := ⟨ht⟩
    refine intervalIntegral.integral_hasDerivWithinAt_right ?_ ?_ (hgc t ht)
    · exact (hgc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    · exact hgc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  refine ⟨μ, ψ, ⟨hsol, fun t ht => (T.pos t ht).1.trans_le (hmem t ht).1,
    fun t ht => k.D_neg (T.pos t ht).2.2.1 (T.pos t ht).2.2.2 (hmem t ht), hper, dψ, ?_⟩,
    hmem _ (left_mem_Icc.2 hab.le)⟩
  have h0 : ψ (-1) = 0 := by simp [hψ]
  have hψc : ContinuousOn ψ (Icc (-1) 1) := fun t ht => (dψ t ht).continuousWithinAt
  have := image_le_of_deriv_right_le_deriv_boundary (f := ψ) (B := fun t => Φ t - Φ (-1))
    (B' := Φ') hψc
    (fun t ht => (dψ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by simp [h0]) (T.cPhi.sub continuousOn_const) (fun t ht => (T.dPhi t ht).sub_const _)
    (fun t ht => T.bPhi t ht _ (hmem t ⟨ht.1, ht.2.le⟩)) (right_mem_Icc.2 hab.le)
  rw [h0]
  linarith

/-- Reversing the chart parameter: `(x, y, t) ↦ (x, -y, -t)`. -/
def refl (k : Coef ℝ) : Coef ℝ := ⟨-k.a, k.b, k.c, -k.d, k.e, -k.f⟩

lemma refl_D (t m : ℝ) : k.refl.D (-t) m = k.D t m := by
  simp only [D, ta, tb, al, be, L, Q, refl]; ring

lemma refl_G (t m : ℝ) : k.refl.G (-t) m = -k.G t m := by
  unfold G
  rw [refl_D]
  have h1 : k.refl.tA (-t) = -k.tA t := by simp only [tA, pA, L, refl]; ring
  have h2 : k.refl.tB (-t) = -k.tB t := by simp only [tB, pB, Q, refl]; ring
  rw [h1, h2]; ring

lemma refl_Gm (t m : ℝ) : k.refl.Gm (-t) m = -k.Gm t m := by
  unfold Gm
  rw [refl_D]
  have h1 : k.refl.tA (-t) = -k.tA t := by simp only [tA, pA, L, refl]; ring
  have h2 : k.refl.tB (-t) = -k.tB t := by simp only [tB, pB, Q, refl]; ring
  have h3 : k.refl.ta (-t) = k.ta t := by simp only [ta, al, L, refl]; ring
  have h4 : k.refl.tb (-t) = k.tb t := by simp only [tb, be, Q, refl]; ring
  rw [h1, h2, h3, h4]; ring

lemma ChartCycle.of_refl {k : Coef ℝ} {μ ψ : ℝ → ℝ} (h : k.refl.ChartCycle μ ψ) :
    k.ChartCycle (fun t => μ (-t)) (fun t => ψ (-t)) := by
  have hm : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hn : ∀ t : ℝ, HasDerivWithinAt (fun t : ℝ => -t) (-1) (Icc (-1) 1) t := fun t =>
    (hasDerivAt_neg t).hasDerivWithinAt
  refine ⟨fun t ht => ?_, fun t ht => h.pos _ (hm t ht), fun t ht => ?_, ?_, fun t ht => ?_, ?_⟩
  · refine ((h.sol _ (hm t ht)).scomp t (hn t) hm).congr_deriv ?_
    rw [refl_G]; simp
  · simpa only [refl_D] using h.neg _ (hm t ht)
  · simpa using h.per.symm
  · refine ((h.dpsi _ (hm t ht)).scomp t (hn t) hm).congr_deriv ?_
    rw [refl_Gm]; simp
  · simpa using h.hyp.symm

end Coef
end Gasull3
