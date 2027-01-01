module

public import Mathlib

/-!
# The sign pattern of `c`, `Y` and `H` for a fixed half-length `T`

On `(0, T)` the functions `h = (V₊ + V₋)/2 > 0` and `c = (V₊ - V₋)/2 - L/3` satisfy
`c' = c k + g`, and `Y(t) = 6 ∫ₜᵀ h c`, `H = Y(0⁺)`. If `g` is `+,-,+` on `(0, T)` (last sign
possibly absent), then `H = 0` forces `Y < 0` on `(0, T)`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Gasull3.Upper

/-- The data of the pair of solutions with tip at `T`. -/
structure TipData (T : ℝ) (h c k g Y : ℝ → ℝ) (H : ℝ) : Prop where
  T_pos : 0 < T
  h_pos : ∀ t ∈ Ioo 0 T, 0 < h t
  c_ode : ∀ t ∈ Ioo 0 T, HasDerivAt c (c t * k t + g t) t
  k_cont : ContinuousOn k (Ioo 0 T)
  /-- `k → +∞` at the tip; only a sign is needed. -/
  k_tip : ∀ᶠ t in 𝓝[<] T, 0 ≤ k t
  c_tip : Tendsto c (𝓝[<] T) (𝓝 0)
  /-- For `a > 0`, `c ∼ -L/3 > 0` as `t → 0`. -/
  c_zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < c t
  Y_der : ∀ t ∈ Ioo 0 T, HasDerivAt Y (-6 * (h t * c t)) t
  Y_tip : Tendsto Y (𝓝[<] T) (𝓝 0)
  Y_zero : Tendsto Y (𝓝[>] (0 : ℝ)) (𝓝 H)

namespace TipData

variable {T H : ℝ} {h c k g Y : ℝ → ℝ}

/-- The integrating factor: `N = μ c` has `N' = μ g`, `N → 0` at the tip, and the sign of `c`. -/
theorem exists_N (d : TipData T h c k g Y H) :
    ∃ μ N : ℝ → ℝ, (∀ t ∈ Ioo 0 T, 0 < μ t) ∧ (∀ t, N t = μ t * c t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt N (μ t * g t) t) ∧ Tendsto N (𝓝[<] T) (𝓝 0) := by
  have hT := d.T_pos
  have hm : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  set K : ℝ → ℝ := fun t => ∫ s in (T / 2)..t, k s with hK
  have dK : ∀ t ∈ Ioo 0 T, HasDerivAt K (k t) t := fun t ht => by
    have hsub : uIcc (T / 2) t ⊆ Ioo 0 T := ordConnected_Ioo.uIcc_subset hm ht
    exact intervalIntegral.integral_hasDerivAt_right
      ((d.k_cont.mono hsub).intervalIntegrable)
      (d.k_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (d.k_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have dμ : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t => Real.exp (-K t)) (Real.exp (-K t) * -k t) t :=
    fun t ht => (dK t ht).neg.exp
  refine ⟨fun t => Real.exp (-K t), fun t => Real.exp (-K t) * c t, fun t _ => Real.exp_pos _,
    fun t => rfl, fun t ht => ?_, ?_⟩
  · refine ((dμ t ht).mul (d.c_ode t ht)).congr_deriv ?_
    ring
  · -- `μ` is bounded near the tip because `k ≥ 0` there
    obtain ⟨l, hl, hlk⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT).1 d.k_tip
    set u := max (T / 2) ((l + T) / 2) with hu
    have hlT : l < T := hl
    have huT : u < T := max_lt (by linarith) (by linarith)
    have hu0 : 0 < u := lt_max_of_lt_left (by linarith)
    have hlu : l < u := lt_max_of_lt_right (by linarith)
    have hanti : AntitoneOn (fun t => Real.exp (-K t)) (Ico u T) := by
      have hsub : ∀ t ∈ Ico u T, t ∈ Ioo 0 T := fun t ht => ⟨hu0.trans_le ht.1, ht.2⟩
      refine antitoneOn_of_deriv_nonpos (convex_Ico u T)
        (fun t ht => (dμ t (hsub t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (dμ t (hsub t (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht' := interior_subset ht
      rw [(dμ t (hsub t ht')).deriv]
      have : 0 ≤ k t := hlk ⟨hlu.trans_le ht'.1, ht'.2⟩
      nlinarith [Real.exp_pos (-K t)]
    have hb : ∀ᶠ t in 𝓝[<] T, ‖Real.exp (-K t)‖ ≤ Real.exp (-K u) := by
      filter_upwards [Ioo_mem_nhdsLT huT] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hanti ⟨le_rfl, huT⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    have := bdd_le_mul_tendsto_zero' (Real.exp (-K u)) hb d.c_tip
    simpa using this

end TipData

/-- Strict monotonicity on `[u, v)` with limit `0` at `v` gives a sign. -/
theorem neg_of_strictMono_tendsto {N : ℝ → ℝ} {u v : ℝ} (hN : StrictMonoOn N (Ico u v))
    (h0 : Tendsto N (𝓝[<] v) (𝓝 0)) : ∀ t ∈ Ico u v, N t < 0 := by
  intro t ht
  have hs : (t + v) / 2 ∈ Ico u v := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  have h1 : N t < N ((t + v) / 2) := hN ht hs (by linarith [ht.2])
  have h2 : N ((t + v) / 2) ≤ 0 := by
    refine ge_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with s hs'
    exact (hN hs ⟨hs.1.trans hs'.1.le, hs'.2⟩ hs'.1).le
  linarith

theorem pos_of_strictAnti_tendsto {N : ℝ → ℝ} {u v : ℝ} (hN : StrictAntiOn N (Ico u v))
    (h0 : Tendsto N (𝓝[<] v) (𝓝 0)) : ∀ t ∈ Ico u v, 0 < N t := by
  intro t ht
  have := neg_of_strictMono_tendsto (N := fun t => -N t) (fun a ha b hb hab => neg_lt_neg (hN ha hb hab))
    (by simpa using h0.neg) t ht
  linarith

/-- Strict monotonicity if the derivative is `≥ 0` with finitely many zeros. -/
theorem strictMonoOn_of_der {N N' : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hd : ∀ t ∈ S, HasDerivAt N (N' t) t) (hp : ∀ t ∈ interior S, 0 ≤ N' t)
    (hf : {t ∈ S | N' t = 0}.Finite) : StrictMonoOn N S := by
  have hm : MonotoneOn N S := monotoneOn_of_deriv_nonneg hS.convex
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hp t ht
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hm hx hy hxy.le) fun he => ?_
  have hsub : Ioo x y ⊆ {t ∈ S | N' t = 0} := fun t ht => by
    have htS := hS.out hx hy ⟨ht.1.le, ht.2.le⟩
    refine ⟨htS, ?_⟩
    have hconst : N =ᶠ[𝓝 t] fun _ => N x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      have hrS := hS.out hx hy ⟨hr.1.le, hr.2.le⟩
      exact le_antisymm (he ▸ hm hrS hy hr.2.le) (hm hx hrS hr.1.le)
    exact (hd t htS).unique ((hasDerivAt_const t (N x)).congr_of_eventuallyEq hconst)
  exact (Ioo_infinite hxy) (hf.subset hsub)

theorem strictAntiOn_of_der {N N' : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hd : ∀ t ∈ S, HasDerivAt N (N' t) t) (hp : ∀ t ∈ interior S, N' t ≤ 0)
    (hf : {t ∈ S | N' t = 0}.Finite) : StrictAntiOn N S := by
  have := strictMonoOn_of_der (N := fun t => -N t) (N' := fun t => -N' t) hS
    (fun t ht => (hd t ht).neg) (fun t ht => neg_nonneg.2 (hp t ht)) (by simpa using hf)
  exact fun a ha b hb hab => neg_lt_neg_iff.1 (this ha hb hab)

theorem finite_zeros_of_ne {N' : ℝ → ℝ} {S : Set ℝ} (h : ∀ t ∈ S, N' t ≠ 0) :
    {t ∈ S | N' t = 0}.Finite := by
  have : {t ∈ S | N' t = 0} = ∅ := by ext t; simpa using h t
  rw [this]; exact finite_empty

/-- `g` has finitely many zeros on `(0, ∞)`. -/
def FinZeros (g : ℝ → ℝ) : Prop := {t | 0 < t ∧ g t = 0}.Finite

/-- `g` changes sign once, from `+` to `-`. This is condition (O). -/
def GSign1 (g : ℝ → ℝ) (t₁ : ℝ) : Prop :=
  0 < t₁ ∧ FinZeros g ∧ (∀ t ∈ Ioo 0 t₁, 0 ≤ g t) ∧ ∀ t, t₁ < t → g t ≤ 0

/-- `g` has the signs `+,-,+,-` with changes at `t₁ < s < t₂`. -/
def GSign3 (g : ℝ → ℝ) (t₁ s t₂ : ℝ) : Prop :=
  0 < t₁ ∧ t₁ < s ∧ s < t₂ ∧ FinZeros g ∧ (∀ t ∈ Ioo 0 t₁, 0 ≤ g t) ∧
    (∀ t ∈ Ioo t₁ s, g t ≤ 0) ∧ (∀ t ∈ Ioo s t₂, 0 ≤ g t) ∧ ∀ t, t₂ < t → g t ≤ 0

namespace TipData

variable {T H : ℝ} {h c k g Y : ℝ → ℝ}

theorem fin_mul {μ g : ℝ → ℝ} {S : Set ℝ} {T : ℝ} (hf : FinZeros g) (hS : S ⊆ Ioo 0 T)
    (hμ : ∀ t ∈ Ioo 0 T, 0 < μ t) : {t ∈ S | μ t * g t = 0}.Finite :=
  hf.subset fun t ht => ⟨(hS ht.1).1, (mul_eq_zero.1 ht.2).resolve_left (hμ t (hS ht.1)).ne'⟩

/-- While `g > 0` from the start, `c > 0`; in particular the tip is not reached. -/
theorem start (d : TipData T h c k g Y H) {t₁ : ℝ} (_ : 0 < t₁) (hf : FinZeros g)
    (hg : ∀ t ∈ Ioo 0 t₁, 0 ≤ g t) : t₁ < T ∧ ∀ t ∈ Ioc 0 t₁, 0 < c t := by
  obtain ⟨μ, N, hμ, hN, dN, N0⟩ := d.exists_N
  have hT := d.T_pos
  have sgn : ∀ t ∈ Ioo 0 T, (0 < N t ↔ 0 < c t) := fun t ht => by
    rw [hN]; exact mul_pos_iff_of_pos_left (hμ t ht)
  have near : ∀ t, 0 < t → t < T → ∃ s, 0 < s ∧ s < t ∧ 0 < N s := fun t ht htT => by
    obtain ⟨s, hs, hs'⟩ := (d.c_zero.and (Ioo_mem_nhdsGT ht)).exists
    exact ⟨s, hs'.1, hs'.2, (sgn s ⟨hs'.1, hs'.2.trans htT⟩).2 hs⟩
  have hlt : t₁ < T := by
    by_contra hcon
    have hle : T ≤ t₁ := not_lt.1 hcon
    obtain ⟨s, hs0, hsT, hNs⟩ := near (T / 2) (by linarith) (by linarith)
    have hsub : ∀ t ∈ Ico s T, t ∈ Ioo 0 T := fun t ht => ⟨hs0.trans_le ht.1, ht.2⟩
    have hm : StrictMonoOn N (Ico s T) := strictMonoOn_of_der ordConnected_Ico
      (fun t ht => dN t (hsub t ht)) (fun t ht => by
        have ht' := hsub t (interior_subset ht)
        exact mul_nonneg (hμ t ht').le (hg t ⟨ht'.1, ht'.2.trans_le hle⟩)) (fin_mul hf hsub hμ)
    have := neg_of_strictMono_tendsto hm N0 s ⟨le_rfl, by linarith⟩
    linarith
  refine ⟨hlt, fun t ht => ?_⟩
  have htT : t < T := ht.2.trans_lt hlt
  obtain ⟨s, hs0, hst, hNs⟩ := near t ht.1 htT
  have hm : StrictMonoOn N (Icc s t) := strictMonoOn_of_der ordConnected_Icc
    (fun u hu => dN u ⟨hs0.trans_le hu.1, hu.2.trans_lt htT⟩) (fun u hu => by
      rw [interior_Icc] at hu
      have hu0 := hs0.trans hu.1
      exact mul_nonneg (hμ u ⟨hu0, hu.2.trans htT⟩).le (hg u ⟨hu0, hu.2.trans_le ht.2⟩))
    (fin_mul hf (fun u hu => ⟨hs0.trans_le hu.1, hu.2.trans_lt htT⟩) hμ)
  have := hm ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst
  exact (sgn t ⟨ht.1, htT⟩).1 (hNs.trans this)

/-- If `g < 0` on `(u, T)`, then `c > 0` on `[u, T)`. -/
theorem finish_pos (d : TipData T h c k g Y H) {u : ℝ} (hu : 0 < u) (hf : FinZeros g)
    (hg : ∀ t ∈ Ioo u T, g t ≤ 0) : ∀ t ∈ Ico u T, 0 < c t := by
  obtain ⟨μ, N, hμ, hN, dN, N0⟩ := d.exists_N
  have hsub : ∀ t ∈ Ico u T, t ∈ Ioo 0 T := fun t ht => ⟨hu.trans_le ht.1, ht.2⟩
  have hm : StrictAntiOn N (Ico u T) := strictAntiOn_of_der ordConnected_Ico
    (fun t ht => dN t (hsub t ht)) (fun t ht => by
      have ht' := hsub t (interior_subset ht)
      rw [interior_Ico] at ht
      exact mul_nonpos_of_nonneg_of_nonpos (hμ t ht').le (hg t ht)) (fin_mul hf hsub hμ)
  intro t ht
  have := pos_of_strictAnti_tendsto hm N0 t ht
  rw [hN] at this
  exact (mul_pos_iff_of_pos_left (hμ t (hsub t ht))).1 this

/-- If `g > 0` on `(u, T)`, then `c < 0` on `[u, T)`. -/
theorem finish_neg (d : TipData T h c k g Y H) {u : ℝ} (hu : 0 < u) (hf : FinZeros g)
    (hg : ∀ t ∈ Ioo u T, 0 ≤ g t) : ∀ t ∈ Ico u T, c t < 0 := by
  obtain ⟨μ, N, hμ, hN, dN, N0⟩ := d.exists_N
  have hsub : ∀ t ∈ Ico u T, t ∈ Ioo 0 T := fun t ht => ⟨hu.trans_le ht.1, ht.2⟩
  have hm : StrictMonoOn N (Ico u T) := strictMonoOn_of_der ordConnected_Ico
    (fun t ht => dN t (hsub t ht)) (fun t ht => by
      have ht' := hsub t (interior_subset ht)
      rw [interior_Ico] at ht
      exact mul_nonneg (hμ t ht').le (hg t ht)) (fin_mul hf hsub hμ)
  intro t ht
  have := neg_of_strictMono_tendsto hm N0 t ht
  rw [hN] at this
  by_contra hh
  exact absurd (mul_nonneg (hμ t (hsub t ht)).le (not_lt.1 hh)) (not_le.2 this)

/-- `c > 0` on all of `(0, T)` gives `H > 0`. -/
theorem H_pos_of_c_pos (d : TipData T h c k g Y H) (hc : ∀ t ∈ Ioo 0 T, 0 < c t) : 0 < H := by
  have hT := d.T_pos
  have hm : StrictAntiOn Y (Ioo 0 T) := strictAntiOn_of_der ordConnected_Ioo d.Y_der
    (fun t ht => by
      have ht' := interior_subset ht
      have := mul_pos (d.h_pos t ht') (hc t ht')
      linarith)
    (finite_zeros_of_ne fun t ht => by
      have := mul_pos (d.h_pos t ht) (hc t ht)
      exact (by linarith : -6 * (h t * c t) < 0).ne)
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have h1 : 0 < Y (T / 2) := pos_of_strictAnti_tendsto
    (hm.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩) d.Y_tip (T / 2) ⟨le_rfl, hmid.2⟩
  refine h1.trans_le (ge_of_tendsto d.Y_zero ?_)
  filter_upwards [Ioo_mem_nhdsGT hmid.1] with t ht
  exact (hm ⟨ht.1, ht.2.trans hmid.2⟩ hmid ht.2).le

/-- Condition (O) gives `H > 0`. -/
theorem H_pos_of_gSign1 (d : TipData T h c k g Y H) {t₁ : ℝ} (hg : GSign1 g t₁) : 0 < H := by
  obtain ⟨h1, hf, hp, hn⟩ := hg
  obtain ⟨hlt, hs⟩ := d.start h1 hf hp
  refine d.H_pos_of_c_pos fun t ht => ?_
  rcases le_or_gt t t₁ with h' | h'
  · exact hs t ⟨ht.1, h'⟩
  · exact d.finish_pos h1 hf (fun t ht => hn t ht.1) t ⟨h'.le, ht.2⟩

/-- If `g` has the signs `+,-,+` on `(0, T)` and `H = 0` then `Y < 0` on `(0, T)`. -/
theorem Y_neg_core (d : TipData T h c k g Y H) {t₁ s : ℝ} (h1 : 0 < t₁) (h1s : t₁ < s)
    (hf : FinZeros g) (hp : ∀ t ∈ Ioo 0 t₁, 0 ≤ g t) (hn : ∀ t ∈ Ioo t₁ s, g t ≤ 0)
    (hp' : ∀ t ∈ Ioo s T, 0 ≤ g t) (hH : H = 0) : ∀ t ∈ Ioo 0 T, Y t < 0 := by
  obtain ⟨hlt, hc1⟩ := d.start h1 hf hp
  -- the tip lies after `s`
  have hsT : s < T := by
    by_contra hcon
    have hle : T ≤ s := not_lt.1 hcon
    have : 0 < H := d.H_pos_of_c_pos fun t ht => by
      rcases le_or_gt t t₁ with h' | h'
      · exact hc1 t ⟨ht.1, h'⟩
      · exact d.finish_pos h1 hf (fun t ht => hn t ⟨ht.1, ht.2.trans_le hle⟩) t ⟨h'.le, ht.2⟩
    linarith
  have hs0 : 0 < s := h1.trans h1s
  have hc3 := d.finish_neg hs0 hf hp'
  -- the zero of `c` in `(t₁, s)`
  obtain ⟨μ, N, hμ, hN, dN, N0⟩ := d.exists_N
  have hsub : ∀ t ∈ Icc t₁ s, t ∈ Ioo 0 T := fun t ht => ⟨h1.trans_le ht.1, ht.2.trans_lt hsT⟩
  have hNa : StrictAntiOn N (Icc t₁ s) := strictAntiOn_of_der ordConnected_Icc
    (fun t ht => dN t (hsub t ht)) (fun t ht => by
      have ht' := hsub t (interior_subset ht)
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonneg_of_nonpos (hμ t ht').le (hn t ht)) (fin_mul hf hsub hμ)
  have hN1 : 0 < N t₁ := by
    rw [hN]; exact mul_pos (hμ _ (hsub _ ⟨le_rfl, h1s.le⟩)) (hc1 t₁ ⟨h1, le_rfl⟩)
  have hNs : N s < 0 := by
    rw [hN]
    exact mul_neg_of_pos_of_neg (hμ _ (hsub _ ⟨h1s.le, le_rfl⟩)) (hc3 s ⟨le_rfl, hsT⟩)
  obtain ⟨u, hu, hNu⟩ : ∃ u ∈ Icc t₁ s, N u = 0 :=
    intermediate_value_Icc' h1s.le
      (fun t ht => (dN t (hsub t ht)).continuousAt.continuousWithinAt) ⟨hNs.le, hN1.le⟩
  have hu' := hsub u hu
  have cpos : ∀ t ∈ Ioo 0 u, 0 < c t := fun t ht => by
    rcases le_or_gt t t₁ with h' | h'
    · exact hc1 t ⟨ht.1, h'⟩
    · have htm : t ∈ Icc t₁ s := ⟨h'.le, ht.2.le.trans hu.2⟩
      have := hNa htm hu ht.2
      rw [hNu, hN] at this
      exact (mul_pos_iff_of_pos_left (hμ t (hsub t htm))).1 this
  have cneg : ∀ t ∈ Ioo u T, c t < 0 := fun t ht => by
    rcases le_or_gt s t with h' | h'
    · exact hc3 t ⟨h', ht.2⟩
    · have htm : t ∈ Icc t₁ s := ⟨hu.1.trans ht.1.le, h'.le⟩
      have := hNa hu htm ht.1
      rw [hNu, hN] at this
      by_contra hh
      exact absurd (mul_nonneg (hμ t (hsub t htm)).le (not_lt.1 hh)) (not_le.2 this)
  have Ym : StrictMonoOn Y (Ico u T) := strictMonoOn_of_der ordConnected_Ico
    (fun t ht => d.Y_der t ⟨hu'.1.trans_le ht.1, ht.2⟩) (fun t ht => by
      rw [interior_Ico] at ht
      have := mul_neg_of_pos_of_neg (d.h_pos t ⟨hu'.1.trans ht.1, ht.2⟩) (cneg t ht)
      linarith) ((finite_singleton u).subset fun t ht => by
      by_contra hne
      have htu : u < t := lt_of_le_of_ne ht.1.1 (Ne.symm hne)
      have := mul_neg_of_pos_of_neg (d.h_pos t ⟨hu'.1.trans htu, ht.1.2⟩) (cneg t ⟨htu, ht.1.2⟩)
      linarith [ht.2])
  have Ya : StrictAntiOn Y (Ioc 0 u) := strictAntiOn_of_der ordConnected_Ioc
    (fun t ht => d.Y_der t ⟨ht.1, ht.2.trans_lt hu'.2⟩) (fun t ht => by
      rw [interior_Ioc] at ht
      have := mul_pos (d.h_pos t ⟨ht.1, ht.2.trans hu'.2⟩) (cpos t ht)
      linarith) ((finite_singleton u).subset fun t ht => by
      by_contra hne
      have htu : t < u := lt_of_le_of_ne ht.1.2 hne
      have := mul_pos (d.h_pos t ⟨ht.1.1, htu.trans hu'.2⟩) (cpos t ⟨ht.1.1, htu⟩)
      linarith [ht.2])
  intro t ht
  rcases le_or_gt u t with h' | h'
  · exact neg_of_strictMono_tendsto Ym d.Y_tip t ⟨h', ht.2⟩
  · have hm : t / 2 ∈ Ioc 0 u := ⟨by linarith [ht.1], by linarith [ht.1]⟩
    have h2 : Y t < Y (t / 2) := Ya hm ⟨ht.1, h'.le⟩ (by linarith [ht.1])
    have h3 : Y (t / 2) ≤ H := ge_of_tendsto d.Y_zero (by
      filter_upwards [Ioo_mem_nhdsGT hm.1] with r hr
      exact (Ya ⟨hr.1, hr.2.le.trans hm.2⟩ hm hr.2).le)
    linarith

/-- If `g ≤ 0` on `(0, T)` then `H > 0`. -/
theorem H_pos_of_nonpos (d : TipData T h c k g Y H) (hf : FinZeros g)
    (hn : ∀ t ∈ Ioo 0 T, g t ≤ 0) : 0 < H :=
  d.H_pos_of_c_pos fun t ht => d.finish_pos (u := t) ht.1 hf
    (fun u hu => hn u ⟨ht.1.trans hu.1, hu.2⟩) t ⟨le_rfl, ht.2⟩

/-- First half of the lemma on patterns: if `T ≤ t₂` and `H = 0` then `Y < 0` on `(0, T)`. -/
theorem Y_neg_of_gSign3 (d : TipData T h c k g Y H) {t₁ s t₂ : ℝ} (hg : GSign3 g t₁ s t₂)
    (hT₂ : T ≤ t₂) (hH : H = 0) : ∀ t ∈ Ioo 0 T, Y t < 0 := by
  obtain ⟨h1, h1s, _, hf, hp, hn, hp', _⟩ := hg
  exact d.Y_neg_core h1 h1s hf hp hn (fun t ht => hp' t ⟨ht.1, ht.2.trans_le hT₂⟩) hH

end TipData

end Gasull3.Upper
