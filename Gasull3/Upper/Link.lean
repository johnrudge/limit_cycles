module

public import Gasull3.Upper.Cycle
public import Gasull3.Upper.Global

/-! # Limit cycles inject into isolated zeros of `Δ` -/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal

namespace Gasull3.Upper

variable {D B f A τ : ℝ} {P : ℝ → ℝ × ℝ}

/-- **Closing up.** A solution from `(X, 0)` that reaches `x < 0` in both directions of time, in the region where
the modified field `W` is the true one, is periodic if `Δ = 0`. -/
theorem per_of_reach {W : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} {M : ℝ} (hK : LipschitzWith K W) (odd : ∀ p, W (-p) = -W p)
    (hW : ∀ p, ‖p‖ ≤ M → W p = fld D B f A p) {β : ℝ → ℝ × ℝ} (hβ : ∀ t, HasDerivAt β (W (β t)) t)
    {a b S X : ℝ} (hX : 0 < X) (β0 : β 0 = (X, 0)) (a0 : 0 < a) (b0 : 0 < b) (hS : S = 2 * (a + b))
    (nm : ∀ t, |t| ≤ S → ‖β t‖ ≤ M) (xa : (β a).1 < 0) (xb : (β (-b)).1 < 0)
    (hT : X ^ 2 / 2 ∈ dom D B f A) (hΔ : Del D B f A (X ^ 2 / 2) = 0) :
    ∃ τ', Per D B f A β τ' ∧ (∀ t, ∃ s, |s| ≤ S ∧ β t = β s) ∧ ∀ t, (β t).1 ≤ X := by
  have hβf : ∀ t, |t| ≤ S → HasDerivAt β (fld D B f A (β t)) t := fun t ht => by
    rw [← hW _ (nm t ht)]; exact hβ t
  have ma : ∀ t ∈ Icc 0 a, |t| ≤ S := fun t ht => by rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have mb : ∀ t ∈ Icc 0 b, |(-t)| ≤ S := fun t ht => by
    rw [abs_neg, abs_of_nonneg ht.1]; linarith [ht.2]
  -- the two arcs
  obtain ⟨t₁, ht₁, z, hz, z1, yn, xp⟩ := half_arc a0 (fun t ht => hβf t (ma t ht)) β0 hX
    xa
  obtain ⟨s₁, hs₁, w, hw, w1, yn', xp'⟩ := half_arc (P := fun t => ((β (-t)).1, -(β (-t)).2)) b0
    (fun t ht => sol_rev (hβf (-t) (mb t ht))) (X := X) (by simp [β0]) hX
    xb
  have hzw : z 0 = w 0 := by
    have := Del_eq hT hz (sol_flip hw)
    rw [hΔ] at this
    have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    linarith [(mul_eq_zero.1 this.symm).resolve_left h2]
  set p := t₁ + s₁ with hp
  have p0 : 0 < p := by linarith [ht₁.1, hs₁.1]
  -- antiperiodicity
  have anti : ∀ t, β (t + p) = -β t := by
    have h1 : ∀ t, HasDerivAt (fun t => β (t + p)) (W (β (t + p))) t := fun t =>
      HasDerivAt.comp_add_const t p (hβ _)
    have h2 : ∀ t, HasDerivAt (fun t => -β t) (W (-β t)) t := fun t => by
      rw [odd]; exact (hβ t).neg
    refine fun t => congrFun (global_unique hK h1 h2 (a := -s₁) ?_) t
    rw [show -s₁ + p = t₁ by rw [hp]; ring, z1, hzw]
    simp only [Prod.mk.injEq, neg_inj] at w1
    exact Prod.ext (by simp [w1.1]) (by simp [w1.2])
  have per : Function.Periodic β (2 * p) := fun t => by
    rw [show t + 2 * p = t + p + p by ring, anti, anti, neg_neg]
  have p20 : 0 < 2 * p := by linarith
  have red : ∀ t, ∃ s ∈ Ico (-s₁) (-s₁ + 2 * p), β t = β s := fun t =>
    per.exists_mem_Ico p20 t _
  have inS : ∀ s ∈ Ico (-s₁) (-s₁ + 2 * p), |s| ≤ S := fun s hs => by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht₁.1, ht₁.2, hs₁.1, hs₁.2]
  -- `0 ≤ x ≤ X` on the right half
  have right : ∀ s ∈ Icc (-s₁) t₁, 0 ≤ (β s).1 ∧ (β s).1 ≤ X := by
    intro s hs
    have b1 : (β 0).1 = X := by rw [β0]
    rcases le_total 0 s with k | k
    · have an := strictAnti_of (x := fun t => (β t).1) (y := fun t => (β t).2) (a := 0) (b := t₁)
        (fun t ht => (hβf t (ma t ⟨ht.1, ht.2.trans ht₁.2.le⟩)).fst) fun t ht => yn t ⟨ht.1, ht.2.le⟩
      constructor
      · rcases hs.2.eq_or_lt with e | e
        · rw [e, z1]
        · exact (xp s ⟨k, e⟩).le
      · rw [← b1]; exact an.antitoneOn ⟨le_rfl, ht₁.1.le⟩ ⟨k, hs.2⟩ k
    · have an := strictAnti_of (x := fun t => (β (-t)).1) (y := fun t => -(β (-t)).2) (a := 0) (b := s₁)
        (fun t ht => (sol_rev (hβf (-t) (mb t ⟨ht.1, ht.2.trans hs₁.2.le⟩))).fst)
        fun t ht => yn' t ⟨ht.1, ht.2.le⟩
      have m : -s ∈ Icc 0 s₁ := ⟨by linarith, by linarith [hs.1]⟩
      constructor
      · rcases m.2.eq_or_lt with e | e
        · have := congrArg Prod.fst w1
          simp only [← e, neg_neg] at this; rw [this]
        · have := xp' (-s) ⟨m.1, e⟩
          simp only [neg_neg] at this; exact this.le
      · have := an.antitoneOn ⟨le_rfl, hs₁.1.le⟩ m m.1
        simp only [neg_neg, neg_zero, b1] at this; exact this
  refine ⟨2 * p, ⟨p20, fun t => ?_, per, 0, t₁, fun e => ?_⟩, fun t => ?_, fun t => ?_⟩
  · obtain ⟨s, hs, e⟩ := red t
    rw [← hW _ (by rw [e]; exact nm s (inS s hs))]; exact hβ t
  · rw [β0, z1] at e; exact hX.ne' (congrArg Prod.fst e)
  · obtain ⟨s, hs, e⟩ := red t
    exact ⟨s, inS s hs, e⟩
  · obtain ⟨s, hs, e⟩ := red t
    rw [e]
    rcases le_total s t₁ with k | k
    · exact (right s ⟨hs.1, k⟩).2
    · have := (right (s - p) ⟨by linarith, by linarith [hs.2]⟩).1
      have e5 := anti (s - p)
      rw [sub_add_cancel] at e5
      rw [e5, Prod.fst_neg]; linarith

/-- **Closing.** Near a periodic orbit, a zero of `Δ` gives a periodic orbit in any given
neighbourhood. -/
theorem closing (h : Per D B f A P τ) {X₀ : ℝ} (hX₀ : 0 < X₀) (h0 : P 0 = (X₀, 0))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hPU : range P ⊆ U) :
    ∀ᶠ X in 𝓝 X₀, X ^ 2 / 2 ∈ dom D B f A → Del D B f A (X ^ 2 / 2) = 0 →
      ∃ Q τ', Per D B f A Q τ' ∧ range Q ⊆ U ∧ Q 0 = (X, 0) ∧ ∀ t, (Q t).1 ≤ X := by
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (h.sol t).continuousAt
  have hcomp : IsCompact (range P) := by
    rw [← h.per.image_Icc h.pos 0]; exact isCompact_Icc.image cP
  obtain ⟨M₀, hM₀⟩ := hcomp.isBounded.exists_norm_le
  have hM₀' : ∀ t, ‖P t‖ ≤ M₀ := fun t => hM₀ _ (mem_range_self t)
  have M0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀' 0)
  obtain ⟨W, K, hK, odd, hW, gl⟩ := exists_mod D B f A (M := M₀ + 1) (by linarith)
  obtain ⟨η, hη, hηU⟩ := hcomp.exists_thickening_subset_open hU hPU
  -- times at which `x < 0`
  obtain ⟨u, Xu, hXu, hu, _⟩ := h.neg.exists_max
  have hu1 : (P u).1 < 0 := by
    have := congrArg Prod.fst hu; simp only [Prod.fst_neg] at this; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (|u| / τ)
  have hn' : |u| < n * τ := (div_lt_iff₀ h.pos).1 hn
  have hu' := abs_lt.1 hn'
  set a := u + n * τ with ha
  set b := -(u - n * τ) with hb
  have a0 : 0 < a := by linarith [hu'.1]
  have b0 : 0 < b := by linarith [hu'.2]
  have xa : (P a).1 < 0 := by rw [ha, (h.per.nat_mul n) u]; exact hu1
  have xb : (P (-b)).1 < 0 := by rw [hb, neg_neg, (h.per.nat_mul n).sub_eq u]; exact hu1
  set S := 2 * (a + b) with hS
  have hPW : ∀ t, HasDerivAt P (W (P t)) t := fun t => by
    rw [hW _ ((hM₀' t).trans (by linarith))]; exact h.sol t
  have lim : Tendsto (fun X : ℝ => |X - X₀| * Real.exp (K * S)) (𝓝 X₀) (𝓝 0) := by
    have : Continuous fun X : ℝ => |X - X₀| * Real.exp (K * S) := by fun_prop
    simpa using this.tendsto X₀
  filter_upwards [lt_mem_nhds hX₀, lim.eventually (gt_mem_nhds hη),
    lim.eventually (gt_mem_nhds one_pos), lim.eventually (gt_mem_nhds (neg_pos.2 xa)),
    lim.eventually (gt_mem_nhds (neg_pos.2 xb))] with X hX e1 e2 e3 e4 hT hΔ
  obtain ⟨β, β0, hβ⟩ := gl (X, 0)
  have close : ∀ t, |t| ≤ S → dist (β t) (P t) ≤ |X - X₀| * Real.exp (K * S) := fun t ht => by
    refine (gron hK hβ hPW t).trans ?_
    have : dist (β 0) (P 0) = |X - X₀| := by
      rw [β0, h0, Prod.dist_eq]; simp [Real.dist_eq]
    rw [this]
    gcongr
  have cx : ∀ t, |t| ≤ S → (β t).1 ≤ (P t).1 + |X - X₀| * Real.exp (K * S) := fun t ht => by
    have h1 := (le_max_left _ _).trans ((Prod.dist_eq (x := β t) (y := P t)).ge.trans (close t ht))
    rw [Real.dist_eq] at h1
    linarith [(abs_le.1 h1).2]
  have nm : ∀ t, |t| ≤ S → ‖β t‖ ≤ M₀ + 1 := fun t ht => by
    have h1 := close t ht
    have h2 := norm_le_norm_add_norm_sub' (β t) (P t)
    rw [← dist_eq_norm] at h2
    linarith [hM₀' t]
  obtain ⟨τ', hp, red, hm⟩ := per_of_reach hK odd hW hβ hX β0 a0 b0 hS nm
    (by linarith [cx a (by rw [abs_of_pos a0]; linarith)])
    (by linarith [cx (-b) (by rw [abs_neg, abs_of_pos b0]; linarith)]) hT hΔ
  refine ⟨β, τ', hp, ?_, β0, hm⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs, e⟩ := red t
  rw [e]
  exact hηU (mem_thickening_iff.2 ⟨P s, mem_range_self s, (close s hs).trans_lt e1⟩)

/-- `O` is a periodic orbit whose rightmost point is `(√(2T), 0)`. -/
def Rel (D B f A : ℝ) (O : Set (ℝ × ℝ)) (T : ℝ) : Prop := ∃ P τ X, Per D B f A P τ ∧ O = range P ∧
  0 < X ∧ P 0 = (X, 0) ∧ (∀ t, (P t).1 ≤ X) ∧ T = X ^ 2 / 2

theorem exists_rel {O : Set (ℝ × ℝ)} (hO : IsPeriodicOrbit (fld D B f A) O) :
    ∃ T, Rel D B f A O T := by
  obtain ⟨P, τ, h, rfl⟩ := per_of_orbit hO
  obtain ⟨t₀, X, hX, e, hm⟩ := h.exists_max
  have h' : Per D B f A (fun t => P (t + t₀)) τ :=
    ⟨h.pos, fun t => HasDerivAt.comp_add_const t t₀ (h.sol _), fun t => by
      rw [show t + τ + t₀ = t + t₀ + τ by ring, h.per], by
      obtain ⟨s, t, k⟩ := h.nc
      exact ⟨s - t₀, t - t₀, by simpa using k⟩⟩
  exact ⟨_, _, τ, X, h', range_eq (a := t₀) (b := 0) h h' (by simp), hX, by simpa using e,
    fun t => hm _, rfl⟩

/-- A limit cycle gives an isolated zero of `Δ`. -/
theorem isolated_of_rel {O : Set (ℝ × ℝ)} {T : ℝ} (hO : IsLimitCycle (fld D B f A) O)
    (hR : Rel D B f A O T) : IsolatedZero (Del D B f A) (dom D B f A) T := by
  obtain ⟨P, τ, X, h, rfl, hX, h0, hm, rfl⟩ := hR
  obtain ⟨hd, hz⟩ := h.zero hX h0 hm
  obtain ⟨_, U, hU, hPU, iso⟩ := hO
  have ev := closing h hX h0 hU hPU
  have c : Tendsto (fun T : ℝ => √(2 * T)) (𝓝 (X ^ 2 / 2)) (𝓝 X) := by
    have : ContinuousAt (fun T : ℝ => √(2 * T)) (X ^ 2 / 2) := by fun_prop
    have := this.tendsto
    rwa [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq hX.le] at this
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (c.eventually ev)
  refine ⟨hd, hz, ε, hε, fun T' hT' hlt hz' => ?_⟩
  have T'0 : 0 < T' := hT'.1.1
  have e2 : √(2 * T') ^ 2 / 2 = T' := by rw [Real.sq_sqrt (by linarith)]; ring
  have := hb (y := T') (by rwa [Real.dist_eq])
  rw [e2] at this
  obtain ⟨Q, τ', hQ, hQU, Q0, Qm⟩ := this hT' hz'
  have e : range Q = range P := iso _ ⟨Q, τ', hQ.pos, hQ.sol, hQ.per, hQ.nc, rfl⟩ hQU
  have k1 : √(2 * T') ≤ X := by
    obtain ⟨s, hs⟩ : Q 0 ∈ range P := e ▸ mem_range_self 0
    have := hm s; rwa [hs, Q0] at this
  have k2 : X ≤ √(2 * T') := by
    obtain ⟨s, hs⟩ : P 0 ∈ range Q := e ▸ mem_range_self 0
    have := Qm s; rwa [hs, h0] at this
  rw [← e2, le_antisymm k1 k2]

/-- **The link.** The system `x' = y, y' = 2Ay - x³ - Dx²y - Bxy² + fy³` has at most as many limit
cycles as `Δ` has isolated zeros. -/
theorem limitCycles_le (D B f A : ℝ) : {O | IsLimitCycle (fld D B f A) O}.encard ≤
    {T | IsolatedZero (Del D B f A) (dom D B f A) T}.encard := by
  classical
  have ch : ∀ O, IsLimitCycle (fld D B f A) O → ∃ T, Rel D B f A O T := fun O h => exists_rel h.1
  set F : Set (ℝ × ℝ) → ℝ := fun O => if h : IsLimitCycle (fld D B f A) O then (ch O h).choose else 0
  have hF : ∀ O, IsLimitCycle (fld D B f A) O → Rel D B f A O (F O) := fun O h => by
    simp only [F, dite_eq_left h]; exact (ch O h).choose_spec
  refine encard_le_encard_of_injOn (f := F) (fun O h => isolated_of_rel h (hF O h)) ?_
  intro O₁ h1 O₂ h2 e
  obtain ⟨P, τ, X, p1, r1, x1, q1, _, t1⟩ := hF O₁ h1
  obtain ⟨Q, τ', X', p2, r2, x2, q2, _, t2⟩ := hF O₂ h2
  have : X = X' := by
    have : X ^ 2 = X' ^ 2 := by linarith
    exact (sq_eq_sq₀ x1.le x2.le).1 this
  subst this
  rw [r1, r2]; exact range_eq p1 p2 (q1.trans q2.symm)

end Gasull3.Upper
