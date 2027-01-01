module

public import Mathlib

/-! # A closed solution of a scalar ODE trapped between two barriers -/

@[expose] public section

open Set Function Metric
open scoped NNReal

namespace Gasull3

variable {G : ℝ → ℝ → ℝ} {lo hi lo' hi' : ℝ → ℝ} {a b : ℝ}

theorem exists_closed_solution (hab : a < b)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hle : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (dlo : ∀ t ∈ Ico a b, HasDerivWithinAt lo (lo' t) (Ici t) t)
    (dhi : ∀ t ∈ Ico a b, HasDerivWithinAt hi (hi' t) (Ici t) t)
    (blo : ∀ t ∈ Ico a b, lo' t < G t (lo t)) (bhi : ∀ t ∈ Ico a b, G t (hi t) < hi' t)
    (elo : lo a ≤ lo b) (ehi : hi b ≤ hi a)
    (hG : ContinuousOn (uncurry G) {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (lo p.1) (hi p.1)})
    (C : ℝ≥0) (hC : ∀ t ∈ Icc a b, ∀ m ∈ Icc (lo t) (hi t), |G t m| ≤ C)
    (K : ℝ≥0) (hK : ∀ t ∈ Icc a b, LipschitzOnWith K (G t) (Icc (lo t) (hi t))) :
    ∃ y : ℝ → ℝ, (∀ t ∈ Icc a b, HasDerivWithinAt y (G t (y t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, y t ∈ Icc (lo t) (hi t)) ∧ y a = y b := by
  set cl : ℝ → ℝ → ℝ := fun t m => max (lo t) (min (hi t) m) with hcl
  have clmem : ∀ t ∈ Icc a b, ∀ m, cl t m ∈ Icc (lo t) (hi t) := fun t ht m =>
    ⟨le_max_left _ _, max_le (hle t ht) (min_le_left _ _)⟩
  have clid : ∀ t, ∀ m ∈ Icc (lo t) (hi t), cl t m = m := fun t m hm => by
    simp only [hcl]; rw [min_eq_right hm.2, max_eq_right hm.1]
  have clLip : ∀ t m m', |cl t m - cl t m'| ≤ |m - m'| := fun t m m' => by
    simp only [hcl]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    refine max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (by simp))
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  -- the truncated field
  set F : ℝ → ℝ → ℝ := fun t m => G t (cl t m) with hF
  set x₀ : ℝ := lo a
  set r : ℝ≥0 := (hi a - lo a).toNNReal
  set A : ℝ≥0 := r + C * (b - a).toNNReal
  have hr : (r : ℝ) = hi a - lo a := Real.coe_toNNReal _ (sub_nonneg.2 (hle a ha))
  have PL : IsPicardLindelof F (⟨a, ha⟩ : Icc a b) x₀ A r C K := by
    constructor
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun m _ m' _ => ?_
      refine ((hK t ht).dist_le_mul _ (clmem t ht m) _ (clmem t ht m')).trans ?_
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using clLip t m m') K.2
    · intro m _
      have h1 : ContinuousOn (fun t => (t, cl t m)) (Icc a b) :=
        continuousOn_id.prodMk (continuous_max.comp_continuousOn (hlo.prodMk
          (continuous_min.comp_continuousOn (hhi.prodMk continuousOn_const))))
      exact hG.comp h1 fun t ht => ⟨ht, clmem t ht m⟩
    · intro t ht m _
      simpa using hC t ht _ (clmem t ht m)
    · simp only [sub_self]
      rw [max_eq_left (by linarith)]
      have : ((b - a).toNNReal : ℝ) = b - a := Real.coe_toNNReal _ (by linarith)
      simp [A, this]
  obtain ⟨α, hα, L', hL⟩ := PL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have sub : Icc (lo a) (hi a) ⊆ closedBall x₀ r := by
    intro x hx
    rw [mem_closedBall, Real.dist_eq, hr, abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  -- trapping
  have trap : ∀ x ∈ Icc (lo a) (hi a), ∀ t ∈ Icc a b, α x t ∈ Icc (lo t) (hi t) := by
    intro x hx t ht
    obtain ⟨h0, hd⟩ := hα x (sub hx)
    have hc : ContinuousOn (α x) (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
    have hd' : ∀ t ∈ Ico a b, HasDerivWithinAt (α x) (F t (α x t)) (Ici t) t := fun t ht =>
      ((hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    constructor
    · refine image_le_of_deriv_right_lt_deriv_boundary' hlo dlo (by simpa [h0] using hx.1) hc hd'
        (fun t ht h => ?_) ht
      have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
      simp only [hF, ← h, clid t (lo t) ⟨le_rfl, hle t ht'⟩]
      exact blo t ht
    · refine image_le_of_deriv_right_lt_deriv_boundary' hc hd' (by simpa [h0] using hx.2) hhi dhi
        (fun t ht h => ?_) ht
      have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
      simp only [hF, h, clid t (hi t) ⟨hle t ht', le_rfl⟩]
      exact bhi t ht
  obtain ⟨x, hx, hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo (f := fun x => α x b)
    ((hL b hb).continuousOn.mono sub) (hle a ha)
    (fun x hx => ⟨elo.trans (trap x hx b hb).1, (trap x hx b hb).2.trans ehi⟩)
  obtain ⟨h0, hd⟩ := hα x (sub hx)
  refine ⟨α x, fun t ht => ?_, trap x hx, ?_⟩
  · have := hd t ht
    simpa only [hF, clid t _ (trap x hx t ht)] using this
  · exact h0.trans hfix.symm

end Gasull3
