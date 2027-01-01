module

public import Gasull3.Upper.Local
public import Gasull3.Upper.Stay

/-!
# `H ≥ 0` after an upward zero beyond `t₂`

`W ≥ 0` at such a zero; by `MM_pos` and the minimum principle `W ≥ 0` for all larger `T`, and
`W ≥ 0` gives `H_T ≥ 0` where `H ≤ 0`.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- Equal `T`-derivatives from equality on a vertical segment. -/
theorem dy_eq {Φ Ψ : ℝ × ℝ → ℝ} {τ x T : ℝ} (h : ∀ᶠ r in 𝓝 T, Φ (τ, r) = Ψ (x, r))
    (h1 : DifferentiableAt ℝ Φ (τ, T)) (h2 : DifferentiableAt ℝ Ψ (x, T)) : dy Φ (τ, T) = dy Ψ (x, T) :=
  (hasDerivAt_y (p := (τ, T)) h1).unique ((hasDerivAt_y (p := (x, T)) h2).congr_of_eventuallyEq h)

namespace Family
variable {D B f A : ℝ} {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ} {T : ℝ}

/-- `W` and `ln K` in the chart at `t = 0`. -/
theorem W_zero_chart (F : Family D B f A I Vp Vm) (hT : T ∈ I) : ∃ G κ : ℝ × ℝ → ℝ,
    Sm G (0, T) ∧ Sm κ (0, T) ∧
    (∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < p.1 → W Vp Vm (p.1 ^ 2 / 2, p.2) = G p ∧
      lK Vp Vm (p.1 ^ 2 / 2, p.2) = κ p) ∧
    ∃ d, HasDerivAt (HH Vp Vm) d T ∧ (HH Vp Vm T ≤ 0 → G (0, T) ≤ d) := by
  obtain ⟨Zp, hp⟩ := F.zp T hT
  obtain ⟨Zm, hm⟩ := F.zm T hT
  obtain ⟨u0, v0, sY, e1, e2⟩ := F.Y_zero_chart hT hp hm
  have hsum : 0 < Zp (0, T) + Zm (0, T) := add_pos hp.2.1 hm.2.1
  have sS : Sm (fun p => Zp p + Zm p) (0, T) := hp.1.add hm.1
  have sa := hp.1.dy.neg
  have sb := hm.1.dy.neg
  refine ⟨fun p => dy (YY Zp Zm) p + (dy Zp p - dy Zm p) / (Zp p + Zm p),
    fun p => (Real.log (-dy Zp p) + Real.log (-dy Zm p)) / 2 - Real.log ((Zp p + Zm p) / 2),
    sY.dy.add ((hp.1.dy.sub hm.1.dy).div sS hsum.ne'),
    (((sa.log u0.ne').add (sb.log v0.ne')).div_const 2).sub ((sS.div_const 2).log (by positivity)), ?_,
    dy (YY Zp Zm) (0, T), (hasDerivAt_y sY.diff).congr_of_eventuallyEq (e2.mono fun r h => h.1), fun h0 => ?_⟩
  · filter_upwards [e1, F.bp.q_zero hT hp, F.bm.q_zero hT hm, hp.2.2, hm.2.2,
      sa.continuousAt.eventually (lt_mem_nhds u0), sb.continuousAt.eventually (lt_mem_nhds v0),
      sS.continuousAt.eventually (lt_mem_nhds hsum)] with p h1 h2 h3 h4 h5 h6 h7 h8 hx
    constructor
    · simp only [W]
      rw [(h1 hx).2, h2 hx, h3 hx, h4 hx, h5 hx, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hx.ne']
    · simp only [lK, hh]
      rw [h2 hx, h3 hx, h4 hx, h5 hx, ← mul_neg, ← mul_neg, ← mul_add, mul_div_assoc,
        Real.log_mul hx.ne' h6.ne', Real.log_mul hx.ne' h7.ne', Real.log_mul hx.ne' (by positivity)]
      ring
  · rw [e2.self_of_nhds.1] at h0
    simp only [YY] at h0
    have h3 : Real.log (-dy Zm (0, T)) ≤ Real.log (-dy Zp (0, T)) := by linarith
    have h4 := (Real.log_le_log_iff v0 u0).1 h3
    have : (dy Zp (0, T) - dy Zm (0, T)) / (Zp (0, T) + Zm (0, T)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hsum.le
    linarith

/-- `W' = -(positive) · Y`, as signs. -/
theorem dW_sign (F : Family D B f A I Vp Vm) (hT : T ∈ I) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ w, HasDerivAt (fun s => W Vp Vm (s, T)) w t ∧ (0 ≤ YY Vp Vm (t, T) → w ≤ 0) ∧
      (YY Vp Vm (t, T) ≤ 0 → 0 ≤ w) ∧ (0 < YY Vp Vm (t, T) → w < 0) ∧ (w = 0 → YY Vp Vm (t, T) = 0) := by
  have a := F.qp_pos hT ht
  have b := F.qm_pos hT ht
  have s := add_pos (F.bp.pos T hT t ht) (F.bm.pos T hT t ht)
  refine ⟨_, F.dW hT ht, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [YY] at h
    have := (Real.log_le_log_iff a b).1 (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos s.le (by linarith)
  · simp only [YY] at h
    have := (Real.log_le_log_iff b a).1 (by linarith)
    exact mul_nonneg s.le (by linarith)
  · simp only [YY] at h
    have := (Real.log_lt_log_iff a b).1 (by linarith)
    exact mul_neg_of_pos_of_neg s (by linarith)
  · have h1 := (mul_eq_zero.1 h).resolve_left s.ne'
    have h2 : -dy Vp (t, T) = -dy Vm (t, T) := by linarith
    simp only [YY]; rw [h2]; ring

/-- `W` is antitone where `Y ≥ 0` and monotone where `Y ≤ 0`. -/
theorem W_anti (F : Family D B f A I Vp Vm) (hT : T ∈ I) {S : Set ℝ} (hS : S.OrdConnected)
    (hs : S ⊆ Ioo 0 T) (hY : ∀ t ∈ S, 0 ≤ YY Vp Vm (t, T)) : AntitoneOn (fun t => W Vp Vm (t, T)) S := by
  refine antitoneOn_of_deriv_nonpos hS.convex (fun t ht => (F.dW hT (hs ht)).continuousAt.continuousWithinAt)
    (fun t ht => (F.dW hT (hs (interior_subset ht))).differentiableAt.differentiableWithinAt) fun t ht => ?_
  obtain ⟨w, h1, h2, -⟩ := F.dW_sign hT (hs (interior_subset ht))
  rw [h1.deriv]; exact h2 (hY t (interior_subset ht))

theorem W_mono (F : Family D B f A I Vp Vm) (hT : T ∈ I) {S : Set ℝ} (hS : S.OrdConnected)
    (hs : S ⊆ Ioo 0 T) (hY : ∀ t ∈ S, YY Vp Vm (t, T) ≤ 0) : MonotoneOn (fun t => W Vp Vm (t, T)) S := by
  refine monotoneOn_of_deriv_nonneg hS.convex (fun t ht => (F.dW hT (hs ht)).continuousAt.continuousWithinAt)
    (fun t ht => (F.dW hT (hs (interior_subset ht))).differentiableAt.differentiableWithinAt) fun t ht => ?_
  obtain ⟨w, h1, -, h2, -⟩ := F.dW_sign hT (hs (interior_subset ht))
  rw [h1.deriv]; exact h2 (hY t (interior_subset ht))

theorem Y_anti (F : Family D B f A I Vp Vm) (hT : T ∈ I) {S : Set ℝ} (hS : S.OrdConnected)
    (hs : S ⊆ Ioo 0 T) (hc : ∀ t ∈ S, 0 ≤ cc D A Vp Vm (t, T)) : AntitoneOn (fun t => YY Vp Vm (t, T)) S := by
  refine antitoneOn_of_deriv_nonpos hS.convex (fun t ht => (F.dY hT (hs ht)).continuousAt.continuousWithinAt)
    (fun t ht => (F.dY hT (hs (interior_subset ht))).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(F.dY hT (hs (interior_subset ht))).deriv]
  have := mul_nonneg (F.h_pos hT (hs (interior_subset ht))).le (hc t (interior_subset ht))
  linarith

theorem Y_mono (F : Family D B f A I Vp Vm) (hT : T ∈ I) {S : Set ℝ} (hS : S.OrdConnected)
    (hs : S ⊆ Ioo 0 T) (hc : ∀ t ∈ S, cc D A Vp Vm (t, T) ≤ 0) : MonotoneOn (fun t => YY Vp Vm (t, T)) S := by
  refine monotoneOn_of_deriv_nonneg hS.convex (fun t ht => (F.dY hT (hs ht)).continuousAt.continuousWithinAt)
    (fun t ht => (F.dY hT (hs (interior_subset ht))).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(F.dY hT (hs (interior_subset ht))).deriv]
  have := mul_nonpos_of_nonneg_of_nonpos (F.h_pos hT (hs (interior_subset ht))).le (hc t (interior_subset ht))
  linarith

/-- An antitone function on `[t, T)` with limit `0` is `≥ 0`. -/
lemma nonneg_of_anti {φ : ℝ → ℝ} {t T : ℝ} (htT : t < T) (h : AntitoneOn φ (Ico t T))
    (l : Tendsto φ (𝓝[<] T) (𝓝 0)) : 0 ≤ φ t := by
  refine le_of_tendsto l ?_
  filter_upwards [Ioo_mem_nhdsLT htT] with x hx using h ⟨le_rfl, htT⟩ ⟨hx.1.le, hx.2⟩ hx.1.le

/-- Where `c ≥ 0`, it is `≥ 0` on one whole side. -/
theorem c_split (F : Family D B f A I Vp Vm) (hA : 0 < A) (hT : T ∈ I) {t₁ u t₂ : ℝ}
    (hg : GSign3 (forcing D B f A) t₁ u t₂) (hT₂ : t₂ < T) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hc : 0 ≤ cc D A Vp Vm (t, T)) :
    (∀ x ∈ Ioc 0 t, 0 ≤ cc D A Vp Vm (x, T)) ∨ (∀ x ∈ Ico t T, 0 ≤ cc D A Vp Vm (x, T)) := by
  obtain ⟨h1, h1u, hu2, hfin, p1, p2, p3, p4⟩ := hg
  have d := F.tipData hA hT
  have hu0 := h1.trans h1u
  obtain ⟨μ, N, hμ, hN, dN, -⟩ := d.exists_N
  obtain ⟨ht1, c1⟩ := d.start h1 hfin p1
  have c3 := d.finish_pos (hu0.trans hu2) hfin (fun t ht => p4 t ht.1)
  have back : ∀ {x}, x ∈ Ioo 0 T → 0 ≤ N x → 0 ≤ cc D A Vp Vm (x, T) := fun hx h => by
    rw [hN] at h; exact nonneg_of_mul_nonneg_right h (hμ _ hx)
  have hNt : 0 ≤ N t := by rw [hN]; exact mul_nonneg (hμ t ht).le hc
  rcases le_or_gt t u with h | h
  · left
    intro x hx
    have hx0 : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_lt ht.2⟩
    rcases le_or_gt x t₁ with h' | h'
    · exact (c1 x ⟨hx.1, h'⟩).le
    · have hs : Icc t₁ u ⊆ Ioo 0 T := fun x hx => ⟨h1.trans_le hx.1, hx.2.trans_lt (hu2.trans hT₂)⟩
      have an : AntitoneOn N (Icc t₁ u) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x hx => (dN x (hs hx)).continuousAt.continuousWithinAt)
          (fun x hx => (dN x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [(dN x (hs (interior_subset hx))).deriv]
        have hm := (hμ x (hs (interior_subset hx))).le
        rw [interior_Icc] at hx
        exact mul_nonpos_of_nonneg_of_nonpos hm (p2 x hx)
      exact back hx0 (hNt.trans (an ⟨h'.le, hx.2.trans h⟩ ⟨h'.le.trans hx.2, h⟩ hx.2))
  · right
    intro x hx
    have hx0 : x ∈ Ioo 0 T := ⟨ht.1.trans_le hx.1, hx.2⟩
    rcases le_or_gt t₂ x with h' | h'
    · exact (c3 x ⟨h', hx.2⟩).le
    · have hs : Icc u t₂ ⊆ Ioo 0 T := fun x hx => ⟨hu0.trans_le hx.1, hx.2.trans_lt hT₂⟩
      have mo : MonotoneOn N (Icc u t₂) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (dN x (hs hx)).continuousAt.continuousWithinAt)
          (fun x hx => (dN x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [(dN x (hs (interior_subset hx))).deriv]
        have hm := (hμ x (hs (interior_subset hx))).le
        rw [interior_Icc] at hx
        exact mul_nonneg hm (p3 x hx)
      exact back hx0 (hNt.trans (mo ⟨h.le, hx.1.trans h'.le⟩ ⟨h.le.trans hx.1, h'.le⟩ hx.1))

/-- `W ≥ 0` at a zero of `H` where `H_T ≥ 0`. -/
theorem W_start (F : Family D B f A I Vp Vm) (hA : 0 < A) (hT : T ∈ I) {t₁ u t₂ : ℝ}
    (hg : GSign3 (forcing D B f A) t₁ u t₂) (hT₂ : t₂ < T) (h0 : HH Vp Vm T = 0)
    (hd : ∀ d, HasDerivAt (HH Vp Vm) d T → 0 ≤ d) : ∀ t ∈ Ioo 0 T, 0 ≤ W Vp Vm (t, T) := by
  intro t ht
  have d := F.tipData hA hT
  obtain ⟨e, he, hlim⟩ := F.H_der hT
  have he0 := hd e he
  have hlim := hlim h0
  have sl : ∀ {t}, t ∈ Ioo 0 T → Ioc 0 t ⊆ Ioo 0 T := fun ht x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
  have sr : ∀ {t}, t ∈ Ioo 0 T → Ico t T ⊆ Ioo 0 T := fun ht x hx => ⟨ht.1.trans_le hx.1, hx.2⟩
  have left : (∀ x ∈ Ioc 0 t, YY Vp Vm (x, T) ≤ 0) → 0 ≤ W Vp Vm (t, T) := fun h => by
    have m := F.W_mono hT ordConnected_Ioc (sl ht) h
    refine he0.trans (le_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsGT ht.1] with x hx using m ⟨hx.1, hx.2.le⟩ ⟨ht.1, le_rfl⟩ hx.2.le
  have right : (∀ x ∈ Ico t T, 0 ≤ YY Vp Vm (x, T)) → 0 ≤ W Vp Vm (t, T) := fun h =>
    nonneg_of_anti (φ := fun t => W Vp Vm (t, T)) ht.2 (F.W_anti hT ordConnected_Ico (sr ht) h) (F.tip_limits hT).2.1
  -- `c ≥ 0` to the left of `x` gives `Y(x) ≤ 0`; to the right gives `Y(x) ≥ 0`
  have cl : ∀ {x}, x ∈ Ioo 0 T → (∀ y ∈ Ioc 0 x, 0 ≤ cc D A Vp Vm (y, T)) → YY Vp Vm (x, T) ≤ 0 := by
    intro x hx h
    have m := F.Y_anti hT ordConnected_Ioc (sl hx) h
    have l := d.Y_zero
    rw [h0] at l
    refine ge_of_tendsto l ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy using m ⟨hy.1, hy.2.le⟩ ⟨hx.1, le_rfl⟩ hy.2.le
  have cr : ∀ {x}, x ∈ Ioo 0 T → (∀ y ∈ Ico x T, 0 ≤ cc D A Vp Vm (y, T)) → 0 ≤ YY Vp Vm (x, T) :=
    fun hx h => nonneg_of_anti (φ := fun t => YY Vp Vm (t, T)) hx.2 (F.Y_anti hT ordConnected_Ico (sr hx) h) (F.tip_limits hT).1
  rcases le_or_gt 0 (cc D A Vp Vm (t, T)) with hc | hc
  · rcases F.c_split hA hT hg hT₂ ht hc with h | h
    · exact left fun x hx => cl (sl ht hx) fun y hy => h y ⟨hy.1, hy.2.trans hx.2⟩
    · exact right fun x hx => cr (sr ht hx) fun y hy => h y ⟨hx.1.trans hy.1, hy.2⟩
  · -- `c < 0` between two points where `c < 0`
    have mid : ∀ {x z}, x ∈ Ioo 0 T → z ∈ Ioo 0 T → cc D A Vp Vm (x, T) < 0 → cc D A Vp Vm (z, T) < 0 →
        ∀ y ∈ Icc x z, cc D A Vp Vm (y, T) ≤ 0 := by
      intro x z hx hz h1 h2 y hy
      by_contra h3
      have hy0 : y ∈ Ioo 0 T := ⟨hx.1.trans_le hy.1, hy.2.trans_lt hz.2⟩
      rcases F.c_split hA hT hg hT₂ hy0 (not_le.1 h3).le with h | h
      · exact absurd (h x ⟨hx.1, hy.1⟩) (not_le.2 h1)
      · exact absurd (h z ⟨hy.2, hz.2⟩) (not_le.2 h2)
    rcases le_total (YY Vp Vm (t, T)) 0 with hY | hY
    · refine left fun x hx => ?_
      have hx0 := sl ht hx
      rcases le_or_gt 0 (cc D A Vp Vm (x, T)) with h1 | h1
      · rcases F.c_split hA hT hg hT₂ hx0 h1 with h | h
        · exact cl hx0 h
        · exact absurd (h t ⟨hx.2, ht.2⟩) (not_le.2 hc)
      · exact (F.Y_mono hT ordConnected_Icc (fun y hy => ⟨hx.1.trans_le hy.1, hy.2.trans_lt ht.2⟩)
          (mid hx0 ht h1 hc) ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2).trans hY
    · refine right fun x hx => ?_
      have hx0 := sr ht hx
      rcases le_or_gt 0 (cc D A Vp Vm (x, T)) with h1 | h1
      · rcases F.c_split hA hT hg hT₂ hx0 h1 with h | h
        · exact absurd (h t ⟨ht.1, hx.1⟩) (not_le.2 hc)
        · exact cr hx0 h
      · exact hY.trans (F.Y_mono hT ordConnected_Icc (fun y hy => ⟨ht.1.trans_le hy.1, hy.2.trans_lt hx.2⟩)
          (mid ht hx0 hc h1) ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1)

/-- `W ≥ 0` on `[t₂, T)`. -/
theorem W_right (F : Family D B f A I Vp Vm) (hA : 0 < A) (hT : T ∈ I) {t₁ u t₂ : ℝ}
    (hg : GSign3 (forcing D B f A) t₁ u t₂) : ∀ t ∈ Ico t₂ T, 0 ≤ W Vp Vm (t, T) := by
  obtain ⟨h1, h1u, hu2, hfin, -, -, -, p4⟩ := hg
  have h20 := h1.trans (h1u.trans hu2)
  have c3 := (F.tipData hA hT).finish_pos h20 hfin (fun t ht => p4 t ht.1)
  intro t ht
  have hs : ∀ {x}, t₂ ≤ x → Ico x T ⊆ Ioo 0 T := fun h y hy => ⟨h20.trans_le (h.trans hy.1), hy.2⟩
  refine nonneg_of_anti (φ := fun t => W Vp Vm (t, T)) ht.2 (F.W_anti hT ordConnected_Ico (hs ht.1) fun x hx => ?_) (F.tip_limits hT).2.1
  exact nonneg_of_anti (φ := fun t => YY Vp Vm (t, T)) hx.2 (F.Y_anti hT ordConnected_Ico (hs (ht.1.trans hx.1))
    fun y hy => (c3 y ⟨ht.1.trans (hx.1.trans hy.1), hy.2⟩).le) (F.tip_limits hT).1

/-- The hypothesis on `g` behind `MM_pos`. -/
def Key (D B f A t₂ : ℝ) : Prop := ∀ x a, t₂ < x → 0 < a → 2 * a ^ 3 = -forcing D B f A x →
  3 * a ^ 2 < -(bet B x - LL D A x ^ 2 / 3) + forcing' D B A x / (3 * forcing D B f A x)

/-- **At a contact `W = 0` of the minimum of `W`, `W_T > 0`**, also at `t = 0`. -/
theorem W_contact (F : Family D B f A I Vp Vm) (hA : 0 < A) {T₀ T₃ : ℝ} (hT0 : T₀ ∈ I) (hT3 : T₃ ∈ I)
    {t₁ u t₂ : ℝ} (hg : GSign3 (forcing D B f A) t₁ u t₂) (hT₂ : t₂ < T₀) (key : Key D B f A t₂) :
    ∃ x₂ > 0, x₂ ^ 2 / 2 = t₂ ∧ (∀ x ∈ Ioc 0 x₂, x ^ 2 / 2 ∈ Ioc 0 t₂) ∧ ∀ T ∈ Icc T₀ T₃, ∀ x ∈ Icc 0 x₂, ∃ G, Sm G (x, T) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (x, T), 0 < p.1 → W Vp Vm (p.1 ^ 2 / 2, p.2) = G p) ∧
      ((∀ y ∈ Ioc 0 x₂, 0 ≤ W Vp Vm (y ^ 2 / 2, T)) → G (x, T) = 0 → 0 < dy G (x, T)) := by
  have h20 : 0 < t₂ := hg.1.trans (hg.2.1.trans hg.2.2.1)
  set x₂ := √(2 * t₂) with hx₂
  have x20 : 0 < x₂ := Real.sqrt_pos.2 (by linarith)
  have tx : ∀ x ∈ Ioc 0 x₂, x ^ 2 / 2 ∈ Ioc 0 t₂ := by
    intro x hx
    have a : x ^ 2 ≤ x₂ ^ 2 := pow_le_pow_left₀ hx.1.le hx.2 2
    rw [hx₂, Real.sq_sqrt (by linarith)] at a
    exact ⟨by have := hx.1; positivity, by linarith⟩
  have full : ∀ T ∈ Icc T₀ T₃, (∀ y ∈ Ioc 0 x₂, 0 ≤ W Vp Vm (y ^ 2 / 2, T)) →
      ∀ t ∈ Ioo 0 T, 0 ≤ W Vp Vm (t, T) := by
    intro T hT h t ht
    rcases le_or_gt t t₂ with h' | h'
    · have := h √(2 * t) ⟨Real.sqrt_pos.2 (by linarith [ht.1]), Real.sqrt_le_sqrt (by linarith)⟩
      rwa [Real.sq_sqrt (by linarith [ht.1]), mul_div_cancel_left₀ _ two_ne_zero] at this
    · exact F.W_right hA (F.ord.out hT0 hT3 hT) hg t ⟨h'.le, ht.2⟩
  refine ⟨x₂, x20, by rw [hx₂, Real.sq_sqrt (by linarith)]; ring, tx, ?_⟩
  intro T hT x hx
  have hTI := F.ord.out hT0 hT3 hT
  have hT2 : t₂ < T := hT₂.trans_le hT.1
  have Mp : ∀ t ∈ Ioo 0 T, YY Vp Vm (t, T) ≤ 0 → 0 < MM Vp Vm (t, T) := fun t ht hY =>
    F.MM_pos hA hTI hg hT2 key ht hY
  rcases hx.1.eq_or_lt with h | hx0
  · -- the wall
    subst h
    obtain ⟨G, κ, sG, sκ, e, -⟩ := F.W_zero_chart hTI
    refine ⟨G, sG, e.mono fun p h hp => (h hp).1, fun hW hG0 => ?_⟩
    have hW := full T hT hW
    have hT00 := F.bp.I_pos T hTI
    have lt := tendsto_line T
    have d := F.tipData hA hTI
    have lW : Tendsto (fun t => W Vp Vm (t, T)) (𝓝[>] 0) (𝓝 0) := by
      refine tend_zero ?_
      have l := sG.line
      rw [hG0] at l
      refine l.congr' ?_
      filter_upwards [lt.eventually e, self_mem_nhdsWithin] with s h1 h2 using (h1 h2).1.symm
    -- `H ≤ 0`
    have hH : HH Vp Vm T ≤ 0 := by
      by_contra hc
      have hc := not_le.1 hc
      obtain ⟨b, hb0, hb⟩ : ∃ b, 0 < b ∧ ∀ y ∈ Ioo 0 b, y ∈ Ioo 0 T ∧ 0 < YY Vp Vm (y, T) := by
        obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
          ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 T from Ioo_mem_nhdsGT hT00).and (d.Y_zero.eventually (lt_mem_nhds hc)))
        exact ⟨b, hb, h⟩
      have sa : StrictAntiOn (fun t => W Vp Vm (t, T)) (Ioo 0 b) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo 0 b)
          (fun y hy => (F.dW hTI (hb y hy).1).continuousAt.continuousWithinAt) fun y hy => ?_
        rw [interior_Ioo] at hy
        obtain ⟨w, h1, -, -, h2, -⟩ := F.dW_sign hTI (hb y hy).1
        rw [h1.deriv]; exact h2 (hb y hy).2
      have m1 : b / 3 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
      have m2 : b / 2 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
      have h1 := sa m1 m2 (by linarith)
      have h2 : W Vp Vm (b / 3, T) ≤ 0 := ge_of_tendsto lW (by
        filter_upwards [Ioo_mem_nhdsGT m1.1] with y hy using (sa ⟨hy.1, hy.2.trans m1.2⟩ m1 hy.2).le)
      have h3 := hW _ (hb _ m2).1
      simp only at h1
      linarith
    -- `Y ≤ 0` near `0`
    obtain ⟨b, hb0, hb⟩ : ∃ b, 0 < b ∧ ∀ y ∈ Ioo 0 b, y ∈ Ioo 0 T ∧ 0 < cc D A Vp Vm (y, T) := by
      obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 T from Ioo_mem_nhdsGT hT00).and (F.c_zero hA hTI))
      exact ⟨b, hb, h⟩
    have Yn : ∀ y ∈ Ioo 0 b, YY Vp Vm (y, T) ≤ 0 := by
      intro y hy
      have an := F.Y_anti hTI (S := Ioo 0 b) ordConnected_Ioo (fun y hy => (hb y hy).1) fun y hy => (hb y hy).2.le
      refine le_trans (ge_of_tendsto d.Y_zero ?_) hH
      filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz using an ⟨hz.1, hz.2.trans hy.2⟩ hy hz.2.le
    have Ma : AntitoneOn (fun t => MM Vp Vm (t, T)) (Ioo 0 b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 b)
        (fun y hy => (F.dM' hTI (hb y hy).1).continuousAt.continuousWithinAt)
        (fun y hy => (F.dM' hTI (hb y (interior_subset hy)).1).differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      have hy := interior_subset hy
      rw [(F.dM' hTI (hb y hy).1).deriv]
      have l0 := lam_pos (Vp := Vp) (Vm := Vm) (y, T)
      have : Real.sinh (2 * YY Vp Vm (y, T)) ≤ 0 := Real.sinh_nonpos_iff.2 (by linarith [Yn y hy])
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) this) (by positivity)
    have m2 : b / 2 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
    -- `M → G_T(0, T)`
    have lM : Tendsto (fun t => MM Vp Vm (t, T)) (𝓝[>] 0) (𝓝 (dy G (0, T))) := by
      refine tend_zero ?_
      have l := (sG.dy.line).sub ((sκ.dy.line).mul sG.line)
      rw [hG0, mul_zero, sub_zero] at l
      refine l.congr' ?_
      filter_upwards [lt.eventually e.eventually_nhds, lt.eventually sG.ev, lt.eventually sκ.ev,
        lt.eventually (F.bp.ev_zero hTI), self_mem_nhdsWithin] with s h1 h2 h3 h4 hs
      have hs : 0 < s := hs
      have hv : Tendsto (fun r => ((s, r) : ℝ × ℝ)) (𝓝 T) (𝓝 (s, T)) := by
        have : ContinuousAt (fun r => ((s, r) : ℝ × ℝ)) T := by fun_prop
        exact this.tendsto
      have ht := (h4 hs).2
      simp only [MM]
      rw [dy_eq (hv.eventually h1 |>.mono fun r h => (h hs).1) (F.smW hTI ht).diff h2.diff,
        dy_eq (hv.eventually h1 |>.mono fun r h => (h hs).2) (F.smK hTI ht).diff h3.diff,
        (h1.self_of_nhds hs).1]
    refine (Mp _ (hb _ m2).1 (Yn _ m2)).trans_le (ge_of_tendsto lM ?_)
    filter_upwards [Ioo_mem_nhdsGT m2.1] with y hy using Ma ⟨hy.1, hy.2.trans m2.2⟩ m2 hy.2.le
  · -- interior contact
    have ht := tx x ⟨hx0, hx.2⟩
    have ht' : x ^ 2 / 2 ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_lt hT2⟩
    have sW := F.smW hTI ht'
    have sG : Sm (fun p : ℝ × ℝ => W Vp Vm (p.1 ^ 2 / 2, p.2)) (x, T) :=
      ContDiffAt.comp (g := W Vp Vm) (f := fun p : ℝ × ℝ => ((p.1 ^ 2 / 2, p.2) : ℝ × ℝ)) (x, T) sW
        (((contDiffAt_fst.pow 2).div_const 2).prodMk contDiffAt_snd)
    refine ⟨_, sG, Eventually.of_forall fun p _ => rfl, fun hW hG0 => ?_⟩
    have hW := full T hT hW
    have hG0 : W Vp Vm (x ^ 2 / 2, T) = 0 := hG0
    obtain ⟨w, h1, -, -, -, h2⟩ := F.dW_sign hTI ht'
    have mn : IsLocalMin (fun t => W Vp Vm (t, T)) (x ^ 2 / 2) := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with t ht
      simp only [hG0]; exact hW t ht
    have M0 := Mp _ ht' (h2 (mn.hasDerivAt_eq_zero h1)).le
    rw [← dy_eq (Φ := W Vp Vm) (Ψ := fun p : ℝ × ℝ => W Vp Vm (p.1 ^ 2 / 2, p.2)) (τ := x ^ 2 / 2) (Eventually.of_forall fun r => rfl) sW.diff sG.diff]
    simp only [MM, hG0, mul_zero, sub_zero] at M0
    exact M0

/-- **`W ≥ 0` propagates.** -/
theorem W_stay (F : Family D B f A I Vp Vm) (hA : 0 < A) {T₀ T₃ : ℝ} (hT0 : T₀ ∈ I) (hT3 : T₃ ∈ I)
    {t₁ u t₂ : ℝ} (hg : GSign3 (forcing D B f A) t₁ u t₂) (hT₂ : t₂ < T₀) (key : Key D B f A t₂)
    (h0 : ∀ t ∈ Ioo 0 T₀, 0 ≤ W Vp Vm (t, T₀)) :
    ∀ T ∈ Icc T₀ T₃, ∀ t ∈ Ioo 0 T, 0 ≤ W Vp Vm (t, T) := by
  have h20 : 0 < t₂ := hg.1.trans (hg.2.1.trans hg.2.2.1)
  obtain ⟨x₂, x20, xe, tx, hc⟩ := F.W_contact hA hT0 hT3 hg hT₂ key
  intro T hT t ht
  have main := stay (w := fun p => W Vp Vm (p.1 ^ 2 / 2, p.2)) x20
    (fun x hx => h0 _ ⟨(tx x hx).1, (tx x hx).2.trans_lt hT₂⟩) hc T hT
  rcases le_or_gt t (x₂ ^ 2 / 2) with h' | h'
  · have h1 : √(2 * t) ≤ x₂ := by
      rw [← Real.sqrt_sq x20.le]; exact Real.sqrt_le_sqrt (by linarith)
    have := main √(2 * t) ⟨Real.sqrt_pos.2 (by linarith [ht.1]), h1⟩
    simp only at this
    rwa [Real.sq_sqrt (by linarith [ht.1]), mul_div_cancel_left₀ _ two_ne_zero] at this
  · exact F.W_right hA (F.ord.out hT0 hT3 hT) hg t ⟨(xe ▸ h').le, ht.2⟩

/-- **`H ≥ 0` after an upward zero.** -/
theorem H_stay (F : Family D B f A I Vp Vm) (hA : 0 < A) {t₁ u t₂ : ℝ}
    (hg : GSign3 (forcing D B f A) t₁ u t₂) (key : Key D B f A t₂) :
    ∀ T₀ ∈ I, HH Vp Vm T₀ = 0 → (∀ d, HasDerivAt (HH Vp Vm) d T₀ → 0 ≤ d) →
      ∀ T ∈ I, T₀ < T → 0 ≤ HH Vp Vm T := by
  intro T₀ hT0 h0 hd T₃ hT3 h03
  have hT₂ : t₂ < T₀ := by
    by_contra hc
    obtain ⟨d, h1, h2⟩ := (F.fixedParam hA).downBefore hg T₀ hT0 (not_lt.1 hc) h0
    exact absurd (hd d h2) (not_le.2 h1)
  have st := F.W_stay hA hT0 hT3 hg hT₂ key (F.W_start hA hT0 hg hT₂ h0 hd)
  -- `H_T ≥ 0` where `H ≤ 0`
  have dH : ∀ T ∈ Icc T₀ T₃, ∃ d, HasDerivAt (HH Vp Vm) d T ∧ (HH Vp Vm T ≤ 0 → 0 ≤ d) := by
    intro T hT
    obtain ⟨G, κ, sG, -, e, d, h1, h2⟩ := F.W_zero_chart (F.ord.out hT0 hT3 hT)
    refine ⟨d, h1, fun h => le_trans ?_ (h2 h)⟩
    refine ge_of_tendsto sG.line ?_
    filter_upwards [(tendsto_line T).eventually e,
      (tendsto_line T).eventually (F.bp.ev_zero (F.ord.out hT0 hT3 hT)), self_mem_nhdsWithin] with s h3 h4 h5
    rw [← (h3 h5).1]; exact st T hT _ (h4 h5).2
  by_contra hc
  have hc := not_le.1 hc
  have cH : ContinuousOn (HH Vp Vm) (Icc T₀ T₃) := fun T hT => by
    obtain ⟨d, h, -⟩ := dH T hT; exact h.continuousAt.continuousWithinAt
  set S : Set ℝ := {t ∈ Icc T₀ T₃ | 0 ≤ HH Vp Vm t} with hS
  have Sc : IsCompact S := by
    have : S = Icc T₀ T₃ ∩ HH Vp Vm ⁻¹' Ici 0 := by ext t; simp [hS]
    rw [this]
    exact isCompact_Icc.of_isClosed_subset (cH.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨z, hz, hmax⟩ := Sc.exists_isGreatest ⟨T₀, ⟨le_rfl, h03.le⟩, h0.ge⟩
  have hs : Icc z T₃ ⊆ Icc T₀ T₃ := fun t ht => ⟨hz.1.1.trans ht.1, ht.2⟩
  have mono : MonotoneOn (HH Vp Vm) (Icc z T₃) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cH.mono hs) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨d, h, -⟩ := dH t (hs (interior_subset ht)); exact h.differentiableAt.differentiableWithinAt
    · obtain ⟨d, h, h'⟩ := dH t (hs (interior_subset ht))
      rw [h.deriv]
      refine h' ?_
      by_contra hh
      have := hmax ⟨hs (interior_subset ht), (not_le.1 hh).le⟩
      rw [interior_Icc] at ht
      exact absurd ht.1 (not_lt.2 this)
  have := mono ⟨le_rfl, hz.1.2⟩ ⟨hz.1.2, le_rfl⟩ hz.1.2
  linarith [hz.2]

end Family
end Gasull3.Upper
