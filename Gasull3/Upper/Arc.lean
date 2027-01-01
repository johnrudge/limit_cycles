module

public import Gasull3.Upper.TipExists
public import Gasull3.Upper.Compare
public import Gasull3.Upper.Branch

/-!
# Arcs from `(X, 0)` to the `y`-axis: existence is open, dependence is analytic
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper

/-- The arc from the tip `X = √(2T)` to `x = 0`, as `z = 1/|y|`. -/
structure Sol (ς D B f A T : ℝ) (z : ℝ → ℝ) : Prop where
  ode : ∀ x ∈ Ico 0 √(2 * T), HasDerivAt z (Prhs ς D B f A x (z x)) x
  pos : ∀ x ∈ Ico 0 √(2 * T), 0 < z x
  tip : Tendsto z (𝓝[<] √(2 * T)) atTop

/-- The solution given by the chart at the tip. -/
noncomputable def zc (R : ℝ × ℝ → ℝ) (ς T ξ : ℝ) : ℝ :=
  R (ς * √(T - ξ ^ 2 / 2), T) / (√(T - ξ ^ 2 / 2) * ξ)

/-- The chart on a box. -/
theorem tip_box (D B f A : ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀) : ∃ R : ℝ × ℝ → ℝ, ∃ δ > 0, δ ^ 2 < T₀ / 4 ∧
    δ < T₀ / 4 ∧ 0 < R (0, T₀) ∧
    (∀ σ T : ℝ, |σ| < δ → |T - T₀| < δ → Sm R (σ, T) ∧ R (0, T₀) / 2 < R (σ, T)) ∧
    ∀ ς : ℝ, (ς = 1 ∨ ς = -1) → ∀ T s ξ : ℝ, |T - T₀| < δ → 0 < s → s < δ → 0 < ξ →
      ξ ^ 2 / 2 = T - s ^ 2 → HasDerivAt (zc R ς T) (Prhs ς D B f A ξ (zc R ς T ξ)) ξ := by
  obtain ⟨R, sR, R0, hR⟩ := exists_tip D B f A hT₀
  have h1 := (sR.ev.and (sR.continuousAt.eventually (lt_mem_nhds (half_lt_self R0)))).and hR
  obtain ⟨δ₀, hδ₀, hb⟩ := Metric.eventually_nhds_iff.1 h1
  set δ := min δ₀ (min (T₀ / 5) (min 1 (T₀ / 5))) with hδ
  have p0 : 0 < δ := by positivity
  have p1 : δ ≤ δ₀ := min_le_left _ _
  have p2 : δ ≤ T₀ / 5 := (min_le_right _ _).trans (min_le_left _ _)
  have p3 : δ ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have box : ∀ σ T : ℝ, |σ| < δ → |T - T₀| < δ → dist ((σ, T) : ℝ × ℝ) (0, T₀) < δ₀ := by
    intro σ T a b
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨a.trans_le p1, b.trans_le p1⟩
  refine ⟨R, δ, p0, by nlinarith, by linarith, R0, fun σ T a b => (hb (box σ T a b)).1, ?_⟩
  intro ς hς T s ξ hT hs hsδ hξ hsq
  have hς1 : |ς * s| < δ := by
    rcases hς with h | h <;> rw [h] <;> simpa [abs_of_pos hs] using hsδ
  have := (hb (box (ς * s) T hς1 hT)).2 ς hς s ξ hs hξ rfl hsq
  have e : √(T - ξ ^ 2 / 2) = s := by rw [hsq, sub_sub_cancel, Real.sqrt_sq hs.le]
  have e2 : zc R ς T ξ = R (ς * s, T) / (s * ξ) := by simp only [zc, e]
  rw [e2]; exact this

/-- A solution blowing up at `X` lies above a solution regular at `X`. -/
theorem above {ς D B f A a X : ℝ} {z w : ℝ → ℝ}
    (hz : ∀ x ∈ Ico a X, HasDerivAt z (Prhs ς D B f A x (z x)) x)
    (hw : ∀ x ∈ Icc a X, HasDerivAt w (Prhs ς D B f A x (w x)) x)
    (tz : Tendsto z (𝓝[<] X) atTop) : ∀ x ∈ Ico a X, w x < z x := by
  intro x hx
  have cw : Tendsto w (𝓝[<] X) (𝓝 (w X)) :=
    (hw X ⟨hx.1.trans hx.2.le, le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨b, h1, h2, h3⟩ := ((cw.eventually (gt_mem_nhds (lt_add_one (w X)))).and
    ((tz.eventually_gt_atTop (w X + 1)).and (Ioo_mem_nhdsLT hx.2))).exists
  obtain ⟨k, hk, e⟩ := compare h3.1.le (fun r hr => hz r ⟨hx.1.trans hr.1, hr.2.trans_lt h3.2⟩)
    (fun r hr => hw r ⟨hx.1.trans hr.1, hr.2.trans h3.2.le⟩) b ⟨h3.1.le, le_rfl⟩
  have : 0 < k * (z x - w x) := by rw [← e]; linarith
  linarith [(mul_pos_iff_of_pos_left hk).1 this]

section chart

variable {ς D B f A T₀ δ : ℝ} {R : ℝ × ℝ → ℝ}

/-- What `tip_box` gives, for one sign. -/
structure Box (ς D B f A T₀ δ : ℝ) (R : ℝ × ℝ → ℝ) : Prop where
  sgn : ς = 1 ∨ ς = -1
  δ_pos : 0 < δ
  δ_sq : δ ^ 2 < T₀ / 4
  δ_lt : δ < T₀ / 4
  R_pos : 0 < R (0, T₀)
  sm : ∀ σ T : ℝ, |σ| < δ → |T - T₀| < δ → Sm R (σ, T) ∧ R (0, T₀) / 2 < R (σ, T)
  ode : ∀ T s ξ : ℝ, |T - T₀| < δ → 0 < s → s < δ → 0 < ξ →
      ξ ^ 2 / 2 = T - s ^ 2 → HasDerivAt (zc R ς T) (Prhs ς D B f A ξ (zc R ς T ξ)) ξ

namespace Box

lemma ode' (H : Box ς D B f A T₀ δ R) {T ξ : ℝ} (hT : |T - T₀| < δ) (h1 : T - δ ^ 2 < ξ ^ 2 / 2)
    (h2 : ξ ^ 2 / 2 < T) (h3 : 0 < ξ) :
    HasDerivAt (zc R ς T) (Prhs ς D B f A ξ (zc R ς T ξ)) ξ := by
  have hp : 0 < T - ξ ^ 2 / 2 := by linarith
  refine H.ode T √(T - ξ ^ 2 / 2) ξ hT (Real.sqrt_pos.2 hp) ?_ h3 ?_
  · rw [Real.sqrt_lt' H.δ_pos]; linarith
  · rw [Real.sq_sqrt hp.le]; ring

lemma arg (H : Box ς D B f A T₀ δ R) {T ξ : ℝ} (h1 : T - δ ^ 2 < ξ ^ 2 / 2) :
    |ς * √(T - ξ ^ 2 / 2)| < δ := by
  have : √(T - ξ ^ 2 / 2) < δ := by rw [Real.sqrt_lt' H.δ_pos]; linarith
  rcases H.sgn with h | h <;> rw [h] <;> simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using this

/-- Joint smoothness of the chart solution. -/
lemma smz (H : Box ς D B f A T₀ δ R) {T ξ : ℝ} (hT : |T - T₀| < δ) (h1 : T - δ ^ 2 < ξ ^ 2 / 2)
    (h2 : ξ ^ 2 / 2 < T) (h3 : 0 < ξ) :
    ContDiffAt ℝ ω (fun T => zc R ς T ξ) T := by
  have hp : 0 < T - ξ ^ 2 / 2 := by linarith
  have s1 : ContDiffAt ℝ ω (fun T : ℝ => √(T - ξ ^ 2 / 2)) T :=
    (contDiffAt_id.sub contDiffAt_const).sqrt hp.ne'
  have s2 : ContDiffAt ℝ ω (fun T : ℝ => R (ς * √(T - ξ ^ 2 / 2), T)) T :=
    ContDiffAt.comp (g := R) (f := fun T : ℝ => ((ς * √(T - ξ ^ 2 / 2), T) : ℝ × ℝ)) T
      (H.sm _ T (H.arg h1) hT).1 ((contDiffAt_const.mul s1).prodMk contDiffAt_id)
  exact s2.div (s1.mul contDiffAt_const) (mul_ne_zero (Real.sqrt_pos.2 hp).ne' h3.ne')

lemma posz (H : Box ς D B f A T₀ δ R) {T ξ : ℝ} (hT : |T - T₀| < δ) (h1 : T - δ ^ 2 < ξ ^ 2 / 2)
    (h2 : ξ ^ 2 / 2 < T) (h3 : 0 < ξ) : 0 < zc R ς T ξ := by
  have := (H.sm _ T (H.arg h1) hT).2
  have r := H.R_pos
  exact div_pos (by linarith) (mul_pos (Real.sqrt_pos.2 (by linarith)) h3)

lemma Tpos (H : Box ς D B f A T₀ δ R) {T : ℝ} (hT : |T - T₀| < δ) :
    3 * δ < T ∧ 3 * δ ^ 2 < T ∧ 0 < T := by
  have := abs_lt.1 hT
  have := H.δ_lt; have := H.δ_sq; have := H.δ_pos
  exact ⟨by linarith, by linarith, by linarith⟩

lemma tipz (H : Box ς D B f A T₀ δ R) {T : ℝ} (hT : |T - T₀| < δ) :
    Tendsto (zc R ς T) (𝓝[<] √(2 * T)) atTop := by
  obtain ⟨_, _, hT0⟩ := H.Tpos hT
  set X := √(2 * T) with hX
  have X0 : 0 < X := Real.sqrt_pos.2 (by linarith)
  have X2 : X ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  have c1 : Tendsto (fun ξ => √(T - ξ ^ 2 / 2) * ξ) (𝓝[<] X) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun ξ => √(T - ξ ^ 2 / 2) * ξ) X := by fun_prop
      have := this.tendsto
      rw [X2, mul_div_cancel_left₀ _ (two_ne_zero), sub_self, Real.sqrt_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT X0] with ξ hξ
      exact mul_pos (Real.sqrt_pos.2 (by nlinarith [hξ.1, hξ.2])) hξ.1
  have c2 : Tendsto (fun ξ => R (0, T₀) / 2 * (√(T - ξ ^ 2 / 2) * ξ)⁻¹) (𝓝[<] X) atTop :=
    (tendsto_inv_nhdsGT_zero.comp c1).const_mul_atTop (half_pos H.R_pos)
  refine tendsto_atTop_mono' _ ?_ c2
  have e1 : ∀ᶠ ξ in 𝓝[<] X, T - δ ^ 2 < ξ ^ 2 / 2 := by
    have : ContinuousAt (fun ξ : ℝ => ξ ^ 2 / 2) X := by fun_prop
    refine (this.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simp only; rw [X2]; have := H.δ_pos; nlinarith
  filter_upwards [e1, c1.eventually self_mem_nhdsWithin] with ξ h1 h2
  rw [zc, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (H.sm _ T (H.arg h1) hT).2.le (inv_pos.2 h2).le

/-- **Uniqueness at the tip.** -/
theorem uniq (H : Box ς D B f A T₀ δ R) {T a : ℝ} (hT : |T - T₀| < δ) {z : ℝ → ℝ}
    (hz : ∀ x ∈ Ico a √(2 * T), HasDerivAt z (Prhs ς D B f A x (z x)) x)
    (tz : Tendsto z (𝓝[<] √(2 * T)) atTop) {ξ : ℝ} (h0 : a ≤ ξ) (h1 : T - δ ^ 2 < ξ ^ 2 / 2)
    (h2 : ξ ^ 2 / 2 < T) (h3 : 0 < ξ) : z ξ = zc R ς T ξ := by
  have hct := (H.smz hT h1 h2 h3).continuousAt
  have nT : ∀ᶠ T' in 𝓝 T, |T' - T₀| < δ ∧ T' - δ ^ 2 < ξ ^ 2 / 2 ∧ ξ ^ 2 / 2 < T' := by
    have c : ContinuousAt (fun T' => |T' - T₀|) T := by fun_prop
    have c' : ContinuousAt (fun T' => T' - δ ^ 2) T := by fun_prop
    filter_upwards [c.eventually (gt_mem_nhds hT), c'.eventually (gt_mem_nhds h1), lt_mem_nhds h2]
      with T' a b c using ⟨a, b, c⟩
  have hξX : ∀ {T' : ℝ}, ξ ^ 2 / 2 < T' → ξ < √(2 * T') := fun h => Real.lt_sqrt_of_sq_lt (by linarith)
  have sq : ∀ {T' : ℝ}, 0 < T' → √(2 * T') ^ 2 = 2 * T' := fun h => Real.sq_sqrt (by linarith)
  -- the chart solution with tip `T'` on `[ξ, √(2T'))`
  have ch : ∀ T', |T' - T₀| < δ → T' - δ ^ 2 < ξ ^ 2 / 2 → ∀ x ∈ Ico ξ √(2 * T'),
      HasDerivAt (zc R ς T') (Prhs ς D B f A x (zc R ς T' x)) x := by
    intro T' k1 k2 x hx
    have := sq (H.Tpos k1).2.2
    exact H.ode' k1 (by nlinarith [hx.1]) (by nlinarith [hx.1, hx.2]) (h3.trans_le hx.1)
  refine le_antisymm ?_ ?_
  · -- `T' < T`
    refine ge_of_tendsto (hct.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))) ?_
    filter_upwards [nT.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with T' ⟨k1, k2, k3⟩ k4
    have k4 : T' < T := k4
    have hlt : √(2 * T') < √(2 * T) := Real.sqrt_lt_sqrt (by linarith [(H.Tpos k1).2.2]) (by linarith)
    exact (above (ch T' k1 k2) (fun x hx => hz x ⟨h0.trans hx.1, hx.2.trans_lt hlt⟩) (H.tipz k1) ξ
      ⟨le_rfl, hξX k3⟩).le
  · refine le_of_tendsto (hct.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi T))) ?_
    filter_upwards [nT.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with T' ⟨k1, k2, k3⟩ k4
    have k4 : T < T' := k4
    have hlt : √(2 * T) < √(2 * T') := Real.sqrt_lt_sqrt (by linarith [(H.Tpos hT).2.2]) (by linarith)
    exact (above (fun x hx => hz x ⟨h0.trans hx.1, hx.2⟩)
      (fun x hx => ch T' k1 k2 x ⟨hx.1, hx.2.trans_lt hlt⟩) tz ξ ⟨le_rfl, hξX h2⟩).le

end Box
end chart

/-- Two solutions agreeing at `b` agree on `[a, b]`. -/
theorem eq_back {ς D B f A a b : ℝ} {z w : ℝ → ℝ}
    (hz : ∀ x ∈ Icc a b, HasDerivAt z (Prhs ς D B f A x (z x)) x)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (Prhs ς D B f A x (w x)) x) (h : z b = w b) :
    ∀ x ∈ Icc a b, z x = w x := by
  intro x hx
  obtain ⟨k, hk, e⟩ := compare hx.2 (fun r hr => hz r ⟨hx.1.trans hr.1, hr.2⟩)
    (fun r hr => hw r ⟨hx.1.trans hr.1, hr.2⟩) b ⟨hx.2, le_rfl⟩
  rw [h, sub_self] at e
  have := (mul_eq_zero.1 e.symm).resolve_left hk.ne'
  linarith

/-- **Local structure.** Near `T₀` with an arc, and near `x₀ ∈ [0, a)`: arcs exist for all `T` near
`T₀`, and every arc is given by one analytic function. -/
theorem arc_local {ς D B f A T₀ δ : ℝ} {R : ℝ × ℝ → ℝ} (H : Box ς D B f A T₀ δ R) {z₀ : ℝ → ℝ}
    (h₀ : Sol ς D B f A T₀ z₀) {x₀ : ℝ} (hx₀ : x₀ ∈ Ico 0 √(2 * T₀)) :
    (∀ᶠ T in 𝓝 T₀, ∃ z, Sol ς D B f A T z) ∧
    ∃ Z : ℝ × ℝ → ℝ, Sm Z (x₀, T₀) ∧ Z (x₀, T₀) = z₀ x₀ ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, T₀), 0 ≤ p.1 → ∀ z, Sol ς D B f A p.2 z → z p.1 = Z p := by
  have T0 : 0 < T₀ := by have := H.δ_lt; have := H.δ_pos; linarith
  have hd0 : |T₀ - T₀| < δ := by simpa using H.δ_pos
  set X₀ := √(2 * T₀) with hX₀
  have X2 : X₀ ^ 2 = 2 * T₀ := Real.sq_sqrt (by linarith)
  -- the matching point `a`
  obtain ⟨a, ha1, ha2, ha3⟩ : ∃ a, x₀ < a ∧ a < X₀ ∧ T₀ - δ ^ 2 < a ^ 2 / 2 := by
    have : ContinuousAt (fun ξ : ℝ => ξ ^ 2 / 2) X₀ := by fun_prop
    have e1 : ∀ᶠ ξ in 𝓝[<] X₀, T₀ - δ ^ 2 < ξ ^ 2 / 2 := by
      refine (this.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      simp only; rw [X2]; have := H.δ_pos; nlinarith
    obtain ⟨a, h1, h2⟩ := (e1.and (Ioo_mem_nhdsLT hx₀.2)).exists
    exact ⟨a, h2.1, h2.2, h1⟩
  have a0 : 0 < a := hx₀.1.trans_lt ha1
  have ha4 : a ^ 2 / 2 < T₀ := by nlinarith
  have nT : ∀ᶠ T in 𝓝 T₀, |T - T₀| < δ ∧ T - δ ^ 2 < a ^ 2 / 2 ∧ a ^ 2 / 2 < T := by
    have c : ContinuousAt (fun T' => |T' - T₀|) T₀ := by fun_prop
    have c' : ContinuousAt (fun T' => T' - δ ^ 2) T₀ := by fun_prop
    filter_upwards [c.eventually (gt_mem_nhds hd0), c'.eventually (gt_mem_nhds ha3), lt_mem_nhds ha4]
      with T' a b c using ⟨a, b, c⟩
  have aX : ∀ {T : ℝ}, a ^ 2 / 2 < T → a < √(2 * T) := fun h => Real.lt_sqrt_of_sq_lt (by linarith)
  have szc := H.smz hd0 ha3 ha4 a0
  have za : z₀ a = zc R ς T₀ a := H.uniq hd0 h₀.ode h₀.tip a0.le ha3 ha4 a0
  constructor
  · obtain ⟨φ, _, _, hφ⟩ := flow (ς := ς) (D := D) (B := B) (f := f) (A := A) a0.ne' (z₀ := z₀)
      (fun x hx => by
        rw [uIcc_of_ge a0.le] at hx; exact h₀.ode x ⟨hx.1, hx.2.trans_lt ha2⟩)
    -- a positive lower bound of `z₀` on `[0, a]`
    obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc 0 a) ⟨0, le_rfl, a0.le⟩
      (f := z₀) (fun x hx => (h₀.ode x ⟨hx.1, hx.2.trans_lt ha2⟩).continuousAt.continuousWithinAt)
    have hη : 0 < z₀ xm := h₀.pos xm ⟨hxm.1, hxm.2.trans_lt ha2⟩
    have tθ : Tendsto (fun T => ((a, zc R ς T a, 0) : ℝ × ℝ × ℝ)) (𝓝 T₀) (𝓝 (a, z₀ a, 0)) := by
      rw [za]
      exact tendsto_const_nhds.prodMk_nhds (szc.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
    filter_upwards [nT, tθ.eventually (hφ _ hη)] with T ⟨k1, k2, k3⟩ ⟨w, w1, w2, _, w3⟩
    rw [uIcc_of_ge a0.le] at w1
    have wpos : ∀ x ∈ Icc 0 a, 0 < w x := by
      intro x hx
      have := w3 (1 - x / a) ⟨by have := div_le_one_of_le₀ hx.2 a0.le; linarith,
        by have := div_nonneg hx.1 a0.le; linarith⟩
      rw [show a + (0 - a) * (1 - x / a) = x by field_simp; ring] at this
      have h2 := hmin hx
      simp only [mem_ofPred_eq] at h2
      linarith [(abs_lt.1 this).1]
    have Tp := (H.Tpos k1).2.2
    have XT : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
    have hz : ∀ x, a ≤ x → x < √(2 * T) →
        HasDerivAt (zc R ς T) (Prhs ς D B f A x (zc R ς T x)) x ∧ 0 < zc R ς T x := fun x h1 h2 => by
      have e1 : T - δ ^ 2 < x ^ 2 / 2 := by nlinarith
      have e2 : x ^ 2 / 2 < T := by nlinarith
      exact ⟨H.ode' k1 e1 e2 (a0.trans_le h1), H.posz k1 e1 e2 (a0.trans_le h1)⟩
    set z : ℝ → ℝ := fun x => if x ≤ a then w x else zc R ς T x with hzdef
    have zl : ∀ x ≤ a, z x = w x := fun x hx => ite_eq_left hx
    have zr : ∀ x, a ≤ x → z x = zc R ς T x := fun x hx => by
      rcases hx.eq_or_lt with h | h
      · rw [← h, zl a le_rfl, w2]
      · exact ite_eq_right (not_le.2 h)
    refine ⟨z, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rcases lt_trichotomy x a with h | h | h
      · rw [zl x h.le]
        exact (w1 x ⟨hx.1, h.le⟩).congr_of_eventuallyEq
          ((gt_mem_nhds h).mono fun r hr => zl r (le_of_lt hr))
      · subst h
        have d1 : HasDerivWithinAt z (Prhs ς D B f A x (z x)) (Iic x) x := by
          rw [zl x le_rfl]
          exact (w1 x ⟨hx.1, le_rfl⟩).hasDerivWithinAt.congr (fun r hr => zl r hr) (zl x le_rfl)
        have d2 : HasDerivWithinAt z (Prhs ς D B f A x (z x)) (Ici x) x := by
          rw [zr x le_rfl]
          exact (hz x le_rfl hx.2).1.hasDerivWithinAt.congr (fun r hr => zr r hr) (zr x le_rfl)
        have := d1.union d2
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
      · rw [zr x h.le]
        exact (hz x h.le hx.2).1.congr_of_eventuallyEq
          ((lt_mem_nhds h).mono fun r hr => zr r (le_of_lt hr))
    · rcases le_total x a with h | h
      · rw [zl x h]; exact wpos x ⟨hx.1, h⟩
      · rw [zr x h]; exact (hz x h hx.2).2
    · refine (H.tipz k1).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (aX k3)] with x hx using (zr x hx.1.le).symm
  · obtain ⟨φ, c1, c2, hφ⟩ := flow (ς := ς) (D := D) (B := B) (f := f) (A := A) ha1.ne' (z₀ := z₀)
      (fun x hx => by
        rw [uIcc_of_ge ha1.le] at hx; exact h₀.ode x ⟨hx₀.1.trans hx.1, hx.2.trans_lt ha2⟩)
    set θ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (a, zc R ς p.2 a, p.1) with hθ
    have θ0 : θ (x₀, T₀) = (a, z₀ a, x₀) := by simp only [hθ, za]
    have sθ : ContDiffAt ℝ ω θ (x₀, T₀) :=
      contDiffAt_const.prodMk ((ContDiffAt.comp (g := fun T => zc R ς T a) (x₀, T₀) szc
        contDiffAt_snd).prodMk contDiffAt_fst)
    have tθ : Tendsto θ (𝓝 (x₀, T₀)) (𝓝 (a, z₀ a, x₀)) := by
      have := sθ.continuousAt.tendsto; rwa [θ0] at this
    refine ⟨fun p => φ (θ p), ?_, ?_, ?_⟩
    · exact ContDiffAt.comp (g := φ) (x₀, T₀) (by rw [θ0]; exact c1) sθ
    · simp only [θ0, c2]
    filter_upwards [tθ.eventually (hφ 1 one_pos), (continuous_snd.tendsto (x₀, T₀)).eventually nT,
      (continuous_fst.tendsto (x₀, T₀)).eventually (gt_mem_nhds ha1)]
      with p ⟨w, w1, w2, w3, _⟩ ⟨k1, k2, k3⟩ k4 k5 z hz
    simp only [hθ] at w1 w2 w3 k4
    rw [uIcc_of_ge k4.le] at w1
    have e : z a = w a := by
      rw [w2]; exact H.uniq k1 hz.ode hz.tip a0.le k2 k3 a0
    have := eq_back (fun x hx => hz.ode x ⟨k5.trans hx.1, hx.2.trans_lt (aX k3)⟩) w1 e p.1
      ⟨le_rfl, k4.le⟩
    rw [this, w3]

end Gasull3.Upper
