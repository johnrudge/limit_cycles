module

public import Gasull3.Upper.Arcs

/-! # From solutions of the planar system to arcs -/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- Uniqueness, from the right end. -/
theorem plane_unique_left {D B f A a b : ℝ} {P Q : ℝ → ℝ × ℝ}
    (hP : ∀ r ∈ Icc a b, HasDerivAt P (fld D B f A (P r)) r)
    (hQ : ∀ r ∈ Icc a b, HasDerivAt Q (fld D B f A (Q r)) r) (h0 : P b = Q b) :
    EqOn P Q (Icc a b) := by
  have cP : ContinuousOn P (Icc a b) := fun r hr => (hP r hr).continuousAt.continuousWithinAt
  have cQ : ContinuousOn Q (Icc a b) := fun r hr => (hQ r hr).continuousAt.continuousWithinAt
  obtain ⟨M₁, h1⟩ := (isCompact_Icc.image_of_continuousOn cP).isBounded.subset_closedBall 0
  obtain ⟨M₂, h2⟩ := (isCompact_Icc.image_of_continuousOn cQ).isBounded.subset_closedBall 0
  set s := Metric.closedBall (0 : ℝ × ℝ) (max M₁ M₂)
  have hs1 : ∀ r ∈ Icc a b, P r ∈ s := fun r hr =>
    Metric.closedBall_subset_closedBall (le_max_left _ _) (h1 (mem_image_of_mem _ hr))
  have hs2 : ∀ r ∈ Icc a b, Q r ∈ s := fun r hr =>
    Metric.closedBall_subset_closedBall (le_max_right _ _) (h2 (mem_image_of_mem _ hr))
  obtain ⟨K, hK⟩ := ((contDiff_fld D B f A).contDiffOn (s := s)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => fld D B f A) (s := fun _ => s)
    (fun t _ => hK) cP
    (fun r hr => (hP r ⟨hr.1.le, hr.2⟩).hasDerivWithinAt) (fun r hr => hs1 r ⟨hr.1.le, hr.2⟩) cQ
    (fun r hr => (hQ r ⟨hr.1.le, hr.2⟩).hasDerivWithinAt) (fun r hr => hs2 r ⟨hr.1.le, hr.2⟩) h0

lemma fld_zero (D B f A : ℝ) : fld D B f A 0 = 0 := by simp [fld, gg]

lemma strictAnti_of {x y : ℝ → ℝ} {a b : ℝ} (d : ∀ t ∈ Icc a b, HasDerivAt x (y t) t)
    (neg : ∀ t ∈ Ioo a b, y t < 0) : StrictAntiOn x (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(d t ⟨ht.1.le, ht.2.le⟩).deriv]; exact neg t ht

/-- The inverse of `x` when `x' = y < 0`. -/
theorem inv_anti {x y : ℝ → ℝ} {a b : ℝ} (hab : a < b) (d : ∀ t ∈ Icc a b, HasDerivAt x (y t) t)
    (neg : ∀ t ∈ Ioc a b, y t < 0) : ∃ τ : ℝ → ℝ, (∀ t ∈ Icc a b, τ (x t) = t) ∧
      (∀ s ∈ Ioo a b, HasDerivAt τ (1 / y s) (x s)) ∧ Tendsto τ (𝓝[<] x a) (𝓝[>] a) ∧
      ∀ ξ ∈ Ioo (x b) (x a), ∃ s ∈ Ioo a b, x s = ξ := by
  have an := strictAnti_of d fun t ht => neg t ⟨ht.1, ht.2.le⟩
  have cx : ContinuousOn x (Icc a b) := fun t ht => (d t ht).continuousAt.continuousWithinAt
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have surj : ∀ ξ ∈ Ioo (x b) (x a), ∃ s ∈ Ioo a b, x s = ξ := fun ξ hξ =>
    intermediate_value_Ioo' hab.le cx hξ
  have li : ∀ t ∈ Icc a b, Function.invFunOn x (Icc a b) (x t) = t := fun t ht =>
    an.injOn.leftInvOn_invFunOn ht
  refine ⟨Function.invFunOn x (Icc a b), li, fun s hs => ?_, ?_, surj⟩
  · have ms : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
    have hc : ContinuousAt (Function.invFunOn x (Icc a b)) (x s) := by
      rw [ContinuousAt, li s ms, (nhds_basis_Ioo' ⟨a, hs.1⟩ ⟨b, hs.2⟩).tendsto_right_iff]
      rintro ⟨c, e⟩ ⟨h1, h2⟩
      simp only at h1 h2
      have hc' : max a c ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (h1.trans hs.2).le⟩
      have he' : min b e ∈ Icc a b := ⟨le_min hab.le (hs.1.trans h2).le, min_le_left _ _⟩
      have k1 : x (min b e) < x s := an ms he' (lt_min hs.2 h2)
      have k2 : x s < x (max a c) := an hc' ms (max_lt hs.1 h1)
      filter_upwards [Ioo_mem_nhds k1 k2] with ξ hξ
      obtain ⟨r, hr, rfl⟩ := surj ξ ⟨(an.antitoneOn he' mb he'.2).trans_lt hξ.1,
        hξ.2.trans_le (an.antitoneOn ma hc' hc'.1)⟩
      have mr : r ∈ Icc a b := ⟨hr.1.le, hr.2.le⟩
      rw [li r mr]
      exact ⟨(le_max_right a c).trans_lt ((an.lt_iff_gt mr hc').1 hξ.2),
        ((an.lt_iff_gt he' mr).1 hξ.1).trans_le (min_le_right b e)⟩
    rw [one_div]
    refine HasDerivAt.of_local_left_inverse hc (by rw [li s ms]; exact d s ms)
      (neg s ⟨hs.1, hs.2.le⟩).ne ?_
    filter_upwards [Ioo_mem_nhds (an ms mb hs.2) (an ma ms hs.1)] with ξ hξ
    obtain ⟨r, hr, rfl⟩ := surj ξ hξ
    rw [li r ⟨hr.1.le, hr.2.le⟩]
  · rw [(nhdsGT_basis_of_exists_gt ⟨b, hab⟩).tendsto_right_iff]
    intro e he
    have he' : min b e ∈ Icc a b := ⟨le_min hab.le he.le, min_le_left _ _⟩
    filter_upwards [Ioo_mem_nhdsLT (an ma he' (lt_min hab he))] with ξ hξ
    obtain ⟨r, hr, rfl⟩ := surj ξ ⟨(an.antitoneOn he' mb he'.2).trans_lt hξ.1, hξ.2⟩
    have mr : r ∈ Icc a b := ⟨hr.1.le, hr.2.le⟩
    rw [li r mr]
    exact ⟨hr.1, ((an.lt_iff_gt he' mr).1 hξ.1).trans_le (min_le_right b e)⟩

/-- **The first half arc.** A solution from `(X, 0)`, `X > 0`, which later has `x < 0`, goes through
`y < 0` to the `y`-axis, along the arc `Sol 1`. -/
theorem half_arc' {D B f A X t₀ ts : ℝ} {P : ℝ → ℝ × ℝ} (hts : t₀ < ts)
    (hP : ∀ t ∈ Icc t₀ ts, HasDerivAt P (fld D B f A (P t)) t) (h0 : P t₀ = (X, 0)) (hX : 0 < X)
    (hneg : (P ts).1 < 0) : ∃ t₁ ∈ Ioo t₀ ts, ∃ z, Sol 1 D B f A (X ^ 2 / 2) z ∧
      P t₁ = (0, -(1 / z 0)) ∧ (∀ t ∈ Ioc t₀ t₁, (P t).2 < 0) ∧ (∀ t ∈ Ico t₀ t₁, 0 < (P t).1) ∧
      ∀ t ∈ Ioc t₀ t₁, z (P t).1 = -(1 / (P t).2) := by
  set x : ℝ → ℝ := fun t => (P t).1 with hx
  set y : ℝ → ℝ := fun t => (P t).2 with hy
  have dx' : ∀ t ∈ Icc t₀ ts, HasDerivAt x (y t) t := fun t ht => (hP t ht).fst
  have dy' : ∀ t ∈ Icc t₀ ts, HasDerivAt y (gg D B f A (x t) (y t)) t := fun t ht => (hP t ht).snd
  have x0 : x t₀ = X := by simp [hx, h0]
  have y0 : y t₀ = 0 := by simp [hy, h0]
  have cx : ContinuousOn x (Icc t₀ ts) := fun t ht => (dx' t ht).continuousAt.continuousWithinAt
  -- first zero of `x`
  have hcl : IsCompact (Icc t₀ ts ∩ x ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset (cx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨t₁, ⟨m1, hx1⟩, hmin⟩ := hcl.exists_isLeast ⟨ts, ⟨hts.le, le_rfl⟩, le_of_lt hneg⟩
  have hx1 : x t₁ ≤ 0 := hx1
  have xpos : ∀ t ∈ Ico t₀ t₁, 0 < x t := fun t ht => by
    by_contra hc
    exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans m1.2⟩, not_lt.1 hc⟩) (not_le.2 ht.2)
  have h01 : t₀ < t₁ := lt_of_le_of_ne m1.1 fun e => by rw [← e, x0] at hx1; linarith
  have x1 : x t₁ = 0 := by
    refine le_antisymm hx1 ?_
    refine ge_of_tendsto ((dx' t₁ m1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio t₁))) ?_
    filter_upwards [Ioo_mem_nhdsLT h01] with t ht using (xpos t ⟨ht.1.le, ht.2⟩).le
  have h1s : t₁ < ts := lt_of_le_of_ne m1.2 fun e => by
    have : x ts < 0 := hneg
    rw [← e, x1] at this; exact lt_irrefl _ this
  have sub : ∀ t ∈ Icc t₀ t₁, t ∈ Icc t₀ ts := fun t ht => ⟨ht.1, ht.2.trans m1.2⟩
  -- `y ≤ 0`
  have gy : ∀ t ∈ Ico t₀ t₁, y t = 0 → gg D B f A (x t) (y t) < 0 := fun t ht h => by
    have := pow_pos (xpos t ht) 3
    rw [h]; simp only [gg]; nlinarith
  have yle : ∀ t ∈ Icc t₀ t₁, y t ≤ 0 := fun t ht =>
    image_le_of_deriv_right_lt_deriv_boundary' (B := fun _ => (0 : ℝ)) (B' := fun _ => 0)
      (fun t ht => (dy' t (sub t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (dy' t (sub t ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt) y0.le continuousOn_const
      (fun t _ => hasDerivWithinAt_const _ _ _) (fun t ht h => gy t ht h) ht
  have yneg' : ∀ t ∈ Ioo t₀ t₁, y t < 0 := fun t ht => by
    refine lt_of_le_of_ne (yle t ⟨ht.1.le, ht.2.le⟩) fun h => ?_
    have hm : IsLocalMax y t := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [h]; exact yle s ⟨hs.1.le, hs.2.le⟩
    have := hm.hasDerivAt_eq_zero (dy' t (sub t ⟨ht.1.le, ht.2.le⟩))
    have := gy t ⟨ht.1.le, ht.2⟩ h
    linarith
  have y1 : y t₁ < 0 := by
    refine lt_of_le_of_ne (yle t₁ ⟨h01.le, le_rfl⟩) fun h => ?_
    have := plane_unique_left (Q := fun _ => 0) (fun t ht => hP t (sub t ht))
      (fun t _ => by simp only [fld_zero]; exact hasDerivAt_const _ _)
      (show P t₁ = 0 from Prod.ext x1 h) (show t₀ ∈ Icc t₀ t₁ from ⟨le_rfl, h01.le⟩)
    simp only [h0] at this
    have := congrArg Prod.fst this
    simp at this; linarith
  have yneg : ∀ t ∈ Ioc t₀ t₁, y t < 0 := fun t ht => by
    rcases ht.2.eq_or_lt with h | h
    · rw [h]; exact y1
    · exact yneg' t ⟨ht.1, h⟩
  -- a little beyond `t₁`
  obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b, t₁ < b ∧ b < ts ∧ ∀ t ∈ Icc t₁ b, y t < 0 := by
    have := (dy' t₁ m1).continuousAt.eventually (gt_mem_nhds y1)
    obtain ⟨l, u, hlu, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 this
    obtain ⟨b, h1, h2⟩ := exists_between (lt_min hlu.2 h1s)
    exact ⟨b, h1, h2.trans_le (min_le_right _ _), fun t ht => hs ⟨hlu.1.trans_le ht.1,
      ht.2.trans_lt (h2.trans_le (min_le_left _ _))⟩⟩
  have sub' : ∀ t ∈ Icc t₀ b, t ∈ Icc t₀ ts := fun t ht => ⟨ht.1, ht.2.trans hb2.le⟩
  have ynb : ∀ t ∈ Ioc t₀ b, y t < 0 := fun t ht => by
    rcases le_total t t₁ with h | h
    · exact yneg t ⟨ht.1, h⟩
    · exact hb3 t ⟨h, ht.2⟩
  have h0b : t₀ < b := h01.trans hb1
  obtain ⟨τ, li, dτ, tτ, sj⟩ := inv_anti h0b (fun t ht => dx' t (sub' t ht)) ynb
  have an := strictAnti_of (fun t ht => dx' t (sub' t ht)) fun t ht => ynb t ⟨ht.1, ht.2.le⟩
  have XX' : √(2 * (X ^ 2 / 2)) = X := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq hX.le]
  have pt : ∀ ξ ∈ Ico 0 X, ∃ s ∈ Ioo t₀ b, x s = ξ := fun ξ hξ => by
    refine sj ξ ⟨?_, by rw [x0]; exact hξ.2⟩
    have : x b < x t₁ := an ⟨h01.le, hb1.le⟩ ⟨h0b.le, le_rfl⟩ hb1
    rw [x1] at this; exact this.trans_le hξ.1
  refine ⟨t₁, ⟨h01, h1s⟩, fun ξ => -(1 / y (τ ξ)), ⟨?_, ?_, ?_⟩, ?_, yneg, xpos, fun t ht => by
    change -(1 / y (τ (x t))) = _; rw [li t ⟨ht.1.le, ht.2.trans hb1.le⟩]⟩
  · rw [XX']
    intro ξ hξ
    obtain ⟨s, hs, rfl⟩ := pt ξ hξ
    have ms : s ∈ Icc t₀ b := ⟨hs.1.le, hs.2.le⟩
    have ys := (ynb s ⟨hs.1, hs.2.le⟩).ne
    have d1 := HasDerivAt.comp (h₂ := y) (x s) (by rw [li s ms]; exact dy' s (sub' s ms)) (dτ s hs)
    have d2 := ((hasDerivAt_const (x s) (1 : ℝ)).div d1 (by simp only [Function.comp_apply, li s ms]; exact ys)).neg
    refine d2.congr_deriv ?_
    simp only [Function.comp_apply, li s ms, Prhs, gg]
    field_simp
    ring
  · rw [XX']
    intro ξ hξ
    obtain ⟨s, hs, rfl⟩ := pt ξ hξ
    simp only [li s ⟨hs.1.le, hs.2.le⟩]
    have := one_div_neg.2 (ynb s ⟨hs.1, hs.2.le⟩)
    linarith
  · rw [XX', ← x0]
    have t1 : Tendsto (fun t => -y t) (𝓝[>] t₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (dy' t₀ ⟨le_rfl, hts.le⟩).neg.continuousAt.tendsto
        simp only [Pi.neg_apply, y0, neg_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT h0b] with t ht
        exact neg_pos.2 (ynb t ⟨ht.1, ht.2.le⟩)
    refine (tendsto_inv_nhdsGT_zero.comp (t1.comp tτ)).congr fun ξ => ?_
    simp only [Function.comp_apply, one_div, inv_neg]
  · have e : τ 0 = t₁ := by rw [← x1]; exact li t₁ ⟨h01.le, hb1.le⟩
    refine Prod.ext x1 ?_
    simp only [e]
    change y t₁ = _
    simp

theorem half_arc {D B f A X t₀ ts : ℝ} {P : ℝ → ℝ × ℝ} (hts : t₀ < ts)
    (hP : ∀ t ∈ Icc t₀ ts, HasDerivAt P (fld D B f A (P t)) t) (h0 : P t₀ = (X, 0)) (hX : 0 < X)
    (hneg : (P ts).1 < 0) : ∃ t₁ ∈ Ioo t₀ ts, ∃ z, Sol 1 D B f A (X ^ 2 / 2) z ∧
      P t₁ = (0, -(1 / z 0)) ∧ (∀ t ∈ Ioc t₀ t₁, (P t).2 < 0) ∧ ∀ t ∈ Ico t₀ t₁, 0 < (P t).1 := by
  obtain ⟨t₁, h1, z, h2, h3, h4, h5, -⟩ := half_arc' hts hP h0 hX hneg
  exact ⟨t₁, h1, z, h2, h3, h4, h5⟩

/-! ### Symmetries -/

lemma sol_flip {D B f A T : ℝ} {z : ℝ → ℝ} (h : Sol 1 (-D) B (-f) (-A) T z) : Sol (-1) D B f A T z := by
  refine ⟨fun x hx => (h.ode x hx).congr_deriv ?_, h.pos, h.tip⟩
  simp only [Prhs]; ring

/-- `(x, y) ↦ (-x, -y)`. -/
lemma sol_neg {D B f A t : ℝ} {P : ℝ → ℝ × ℝ} (h : HasDerivAt P (fld D B f A (P t)) t) :
    HasDerivAt (fun t => -P t) (fld D B f A (-P t)) t := by
  refine h.neg.congr_deriv ?_
  ext <;> simp only [fld, gg, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Time reversal. -/
lemma sol_rev {D B f A t : ℝ} {P : ℝ → ℝ × ℝ} (h : HasDerivAt P (fld D B f A (P (-t))) (-t)) :
    HasDerivAt (fun t => ((P (-t)).1, -(P (-t)).2))
      (fld (-D) B (-f) (-A) ((P (-t)).1, -(P (-t)).2)) t := by
  have h1 := HasDerivAt.comp (h₂ := fun t => (P t).1) t h.fst (hasDerivAt_neg t)
  have h2 := (HasDerivAt.comp (h₂ := fun t => (P t).2) t h.snd (hasDerivAt_neg t)).neg
  refine (h1.prodMk h2).congr_deriv ?_
  ext <;> simp only [fld, gg] <;> ring

/-! ### The arcs: uniqueness and monotonicity -/

theorem sol_unique {ς D B f A T : ℝ} (hς : ς = 1 ∨ ς = -1) (hT : 0 < T) {z w : ℝ → ℝ}
    (hz : Sol ς D B f A T z) (hw : Sol ς D B f A T w) : z 0 = w 0 := by
  have hX : (0 : ℝ) ∈ Ico 0 √(2 * T) := ⟨le_rfl, Real.sqrt_pos.2 (by linarith)⟩
  have key : ∀ {δ : ℝ} {R : ℝ × ℝ → ℝ}, Box ς D B f A T δ R → z 0 = w 0 := fun H => by
    obtain ⟨_, Z, _, _, hZ⟩ := arc_local H hz hX
    have := hZ.self_of_nhds le_rfl
    exact (this z hz).trans (this w hw).symm
  obtain ⟨R, δ, _, H1, H2⟩ := exists_box D B f A hT
  rcases hς with rfl | rfl
  · exact key H1
  · exact key H2

theorem sol_lt {ς D B f A T T' : ℝ} (hT : 0 < T) (h : T < T') {z w : ℝ → ℝ}
    (hz : Sol ς D B f A T z) (hw : Sol ς D B f A T' w) : w 0 < z 0 := by
  have h1 : √(2 * T) < √(2 * T') := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact above hz.ode (fun x hx => hw.ode x ⟨hx.1, hx.2.trans_lt h1⟩) hz.tip 0
    ⟨le_rfl, Real.sqrt_pos.2 (by linarith)⟩

end Gasull3.Upper
