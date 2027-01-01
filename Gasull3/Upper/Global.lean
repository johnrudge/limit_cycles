module

public import Gasull3.Upper.Half

/-! # A bounded Lipschitz modification of the field, with global solutions -/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal

namespace Gasull3.Upper

/-- Global solutions for bounded Lipschitz fields. -/
theorem global_sol {W : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (hK : LipschitzWith K W) {L : ℝ≥0}
    (hL : ∀ p, ‖W p‖ ≤ L) (p : ℝ × ℝ) : ∃ β : ℝ → ℝ × ℝ, β 0 = p ∧ ∀ t, HasDerivAt β (W (β t)) t := by
  have ex : ∀ n : ℕ, ∃ α : ℝ → ℝ × ℝ, α 0 = p ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) (n + 1), HasDerivAt α (W (α t)) t := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have pl : IsPicardLindelof (fun _ => W) (tmin := -((n : ℝ) + 1)) (tmax := n + 1)
        ⟨0, by constructor <;> linarith⟩ p (L * (n + 1)) 0 L K :=
      { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hL x
        mul_max_le := by simp }
    obtain ⟨α, h0, hα⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := p) (by simp)
    exact ⟨α, h0, fun t ht => (hα t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α h0 hα using ex
  have agree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Ioo (-((m : ℝ) + 1)) (m + 1), α m t = α n t := by
    intro m n hmn t ht
    have hc : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hm : (0 : ℝ) < m + 1 := by positivity
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => W) (s := fun _ => univ) (K := K)
      (fun _ _ => hK.lipschitzOnWith) (t₀ := 0) ⟨by linarith, hm⟩
      (fun s hs => ⟨hα m s hs, trivial⟩)
      (fun s hs => ⟨hα n s ⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩)
      ((h0 m).trans (h0 n).symm) ht
  refine ⟨fun t => α ⌈|t|⌉₊ t, by simp [h0], fun t => ?_⟩
  set N := ⌈|t|⌉₊ + 1 with hN
  have hlt : |t| < N := by rw [hN]; push_cast; linarith [Nat.le_ceil |t|]
  have eqv : ∀ s : ℝ, |s| < N → α ⌈|s|⌉₊ s = α N s := fun s hs => by
    have h1 : ⌈|s|⌉₊ ≤ N := Nat.ceil_le.2 hs.le
    have h2 := abs_le.1 (Nat.le_ceil |s|)
    exact agree _ _ h1 s ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have h3 := abs_lt.1 hlt
  have hd := hα N t ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have c : ContinuousAt (fun s : ℝ => |s|) t := by fun_prop
  have := hd.congr_of_eventuallyEq (f₁ := fun t => α ⌈|t|⌉₊ t)
    ((c.eventually (gt_mem_nhds hlt)).mono fun s hs => eqv s hs)
  refine this.congr_deriv ?_
  simp only [eqv t hlt]

/-- Clamping to `[-M, M]`. -/
def clp (M x : ℝ) : ℝ := max (-M) (min M x)

lemma clp_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clp M x| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clp_eq {M x : ℝ} (h : |x| ≤ M) : clp M x = x := by
  have := abs_le.1 h
  rw [clp, min_eq_right this.2, max_eq_right this.1]

lemma clp_neg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : clp M (-x) = -clp M x := by
  simp only [clp]
  rcases le_total M x with h | h <;> rcases le_total (-M) x with h' | h'
  · rw [min_eq_left h, min_eq_right (by linarith : -x ≤ M), max_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_left h, min_eq_right (by linarith : -x ≤ M), max_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith : -x ≤ M), max_eq_right (by linarith), max_eq_right h']
  · rw [min_eq_right h, min_eq_left (by linarith : M ≤ -x), max_eq_right (by linarith), max_eq_left h', neg_neg]

lemma clp_lip (M : ℝ) : LipschitzWith 1 (clp M) := (LipschitzWith.id.const_min M).const_max (-M)

theorem exists_mod' (D B f A : ℝ) {M : ℝ} (hM : 0 < M) : ∃ (W : ℝ × ℝ → ℝ × ℝ) (K : ℝ≥0),
    (∀ p, W p = fld D B f A (clp M p.1, clp M p.2)) ∧
    LipschitzWith K W ∧ (∀ p, W (-p) = -W p) ∧ (∀ p, ‖p‖ ≤ M → W p = fld D B f A p) ∧
    ∀ p, ∃ β : ℝ → ℝ × ℝ, β 0 = p ∧ ∀ t, HasDerivAt β (W (β t)) t := by
  set c : ℝ × ℝ → ℝ × ℝ := fun p => (clp M p.1, clp M p.2) with hc
  have cl : LipschitzWith 1 c := by
    have h1 := (clp_lip M).comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
    have h2 := (clp_lip M).comp (LipschitzWith.prod_snd (α := ℝ) (β := ℝ))
    simpa using h1.prodMk h2
  have cm : ∀ p, c p ∈ closedBall (0 : ℝ × ℝ) M := fun p => by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (clp_abs hM.le _) (clp_abs hM.le _)
  obtain ⟨K, hK⟩ := ((contDiff_fld D B f A).contDiffOn (s := closedBall 0 M)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hW : LipschitzWith K (fld D B f A ∘ c) := by
    have := hK.comp (cl.lipschitzOnWith (s := univ)) (fun p _ => cm p)
    rw [mul_one] at this
    exact lipschitzOnWith_univ.1 this
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℝ × ℝ) M).exists_bound_of_continuousOn
    (contDiff_fld D B f A).continuous.continuousOn
  refine ⟨fld D B f A ∘ c, K, fun _ => rfl, hW, fun p => ?_, fun p hp => ?_, fun p =>
    global_sol hW (L := L.toNNReal) (fun q => (hL _ (cm q)).trans (Real.le_coe_toNNReal L)) p⟩
  · have : c (-p) = -c p := by
      ext <;> simp only [hc, Prod.fst_neg, Prod.snd_neg, clp_neg hM.le]
    simp only [Function.comp_apply, this]
    ext <;> simp only [fld, gg, Prod.fst_neg, Prod.snd_neg]
    ring
  · rw [Prod.norm_def, max_le_iff] at hp
    simp only [Function.comp_apply, hc]
    rw [clp_eq hp.1, clp_eq hp.2]

theorem exists_mod (D B f A : ℝ) {M : ℝ} (hM : 0 < M) : ∃ (W : ℝ × ℝ → ℝ × ℝ) (K : ℝ≥0),
    LipschitzWith K W ∧ (∀ p, W (-p) = -W p) ∧ (∀ p, ‖p‖ ≤ M → W p = fld D B f A p) ∧
    ∀ p, ∃ β : ℝ → ℝ × ℝ, β 0 = p ∧ ∀ t, HasDerivAt β (W (β t)) t := by
  obtain ⟨W, K, -, h⟩ := exists_mod' D B f A hM
  exact ⟨W, K, h⟩

/-- Two-sided Gronwall estimate. -/
theorem gron {W : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (hK : LipschitzWith K W) {P Q : ℝ → ℝ × ℝ}
    (hP : ∀ t, HasDerivAt P (W (P t)) t) (hQ : ∀ t, HasDerivAt Q (W (Q t)) t) (t : ℝ) :
    dist (P t) (Q t) ≤ dist (P 0) (Q 0) * Real.exp (K * |t|) := by
  rcases le_total 0 t with h | h
  · have := dist_le_of_trajectories_ODE (v := fun _ => W) (fun _ => hK) (a := 0) (b := t)
      (fun s _ => (hP s).continuousAt.continuousWithinAt) (fun s _ => (hP s).hasDerivWithinAt)
      (fun s _ => (hQ s).continuousAt.continuousWithinAt) (fun s _ => (hQ s).hasDerivWithinAt)
      le_rfl t ⟨h, le_rfl⟩
    rw [sub_zero] at this
    rwa [abs_of_nonneg h]
  · have r : ∀ {P : ℝ → ℝ × ℝ}, (∀ t, HasDerivAt P (W (P t)) t) →
        ∀ s, HasDerivAt (fun s => P (-s)) (-W (P (-s))) s := fun h s =>
      (HasDerivAt.scomp s (h (-s)) (hasDerivAt_neg s)).congr_deriv (by simp)
    have := dist_le_of_trajectories_ODE (v := fun _ p => -W p) (K := K)
      (fun _ => LipschitzWith.of_dist_le_mul fun p q => by
        rw [dist_neg_neg]; exact hK.dist_le_mul p q) (a := 0) (b := -t)
      (fun s _ => (r hP s).continuousAt.continuousWithinAt) (fun s _ => (r hP s).hasDerivWithinAt)
      (fun s _ => (r hQ s).continuousAt.continuousWithinAt) (fun s _ => (r hQ s).hasDerivWithinAt)
      le_rfl (-t) ⟨by linarith, le_rfl⟩
    simpa [abs_of_nonpos h] using this

theorem global_unique {W : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (hK : LipschitzWith K W) {P Q : ℝ → ℝ × ℝ}
    (hP : ∀ t, HasDerivAt P (W (P t)) t) (hQ : ∀ t, HasDerivAt Q (W (Q t)) t) {a : ℝ}
    (h : P a = Q a) : P = Q :=
  ODE_solution_unique_univ (v := fun _ => W) (s := fun _ => univ) (K := K)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨hP t, trivial⟩) (fun t => ⟨hQ t, trivial⟩) h

end Gasull3.Upper
