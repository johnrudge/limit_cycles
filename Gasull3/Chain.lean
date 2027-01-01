module

public import Gasull3.Cert

/-! # Gluing checked pieces into a tube -/

@[expose] public section

open Set Function

namespace Gasull3

/-- The chain of pieces `ps` starts at time `t` with values `l, h, φ` and ends at `e`. -/
def chain (k : Coef ℚ) (e : ℚ × ℚ × ℚ × ℚ) : ℚ → ℚ → ℚ → ℚ → List Piece → Bool
  | t, l, h, φ, [] => decide (t = e.1) && decide (l = e.2.1) && decide (h = e.2.2.1) &&
      decide (φ = e.2.2.2)
  | t, l, h, φ, p :: ps => p.check k t && decide (evq p.lo 0 = l) && decide (evq p.hi 0 = h) &&
      decide (evq p.Phi 0 = 0) &&
      chain k e (t + p.h) (evq p.lo p.h) (evq p.hi p.h) (φ + evq p.Phi p.h) ps

lemma chain_append {k : Coef ℚ} {e e' : ℚ × ℚ × ℚ × ℚ} {qs : List Piece} (ps : List Piece) :
    ∀ {t l h φ : ℚ}, chain k e' t l h φ ps = true →
      chain k e e'.1 e'.2.1 e'.2.2.1 e'.2.2.2 qs = true → chain k e t l h φ (ps ++ qs) = true := by
  induction ps with
  | nil =>
    intro t l h φ h1 h2
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h1
    exact h2
  | cons p ps ih =>
    intro t l h φ h1 h2
    simp only [chain, List.cons_append, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2 h2⟩

lemma glue {f g f' g' : ℝ → ℝ} {u w v : ℝ} (huw : u ≤ w) (hwv : w ≤ v)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ContinuousOn g (Icc w v))
    (hg' : ∀ x ∈ Ico w v, HasDerivWithinAt g (g' x) (Ici x) x) (he : f w = g w) :
    ContinuousOn (fun x => if x < w then f x else g x) (Icc u v) ∧
    ∀ x ∈ Ico u v, HasDerivWithinAt (fun x => if x < w then f x else g x)
      (if x < w then f' x else g' x) (Ici x) x := by
  constructor
  · rw [← Icc_union_Icc_eq_Icc huw hwv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr (f := f) (fun x _ => (hf x).continuousAt.continuousWithinAt) ?_
      intro x hx
      change (if x < w then f x else g x) = f x
      split_ifs with h
      · rfl
      · rw [le_antisymm hx.2 (not_lt.1 h), he]
    · refine hg.congr fun x hx => ?_
      rw [ite_eq_right (not_lt.2 hx.1)]
  · intro x hx
    split_ifs with h
    · refine ((hf x).congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Iio_mem_nhds h] with y hy
      exact ite_eq_left hy
    · have hw := not_lt.1 h
      refine (hg' x ⟨hw, hx.2⟩).congr (fun y hy => ?_) (ite_eq_right h)
      exact ite_eq_right (not_lt.2 (hw.trans hy))

theorem chain_sound {k : Coef ℚ} {e : ℚ × ℚ × ℚ × ℚ} (ps : List Piece) :
    ∀ {t l h φ : ℚ}, chain k e t l h φ ps = true →
    (0 < (l : ℝ) ∧ (l : ℝ) ≤ h ∧ k.toReal.D t l < 0 ∧ k.toReal.D t h < 0) →
    ∃ lo hi Φ lo' hi' Φ' : ℝ → ℝ, k.toReal.Tube t e.1 lo hi Φ lo' hi' Φ' ∧ (t : ℝ) ≤ e.1 ∧
      lo t = l ∧ hi t = h ∧ Φ t = φ ∧ lo e.1 = e.2.1 ∧ hi e.1 = e.2.2.1 ∧ Φ e.1 = e.2.2.2 := by
  induction ps with
  | nil =>
    intro t l h φ hc h0
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hc
    refine ⟨fun _ => e.2.1, fun _ => e.2.2.1, fun _ => e.2.2.2, 0, 0, 0,
      ⟨continuousOn_const, continuousOn_const, continuousOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals try (intro x hx; rw [Ico_self] at hx; exact hx.elim)
    intro t ht
    rw [Icc_self, mem_singleton_iff] at ht
    subst ht
    exact h0
  | cons p ps ih =>
    intro t l h φ hc h0
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hp, hl⟩, hh⟩, hφ⟩, hr⟩ := hc
    have hpos : (0 : ℝ) < p.h := by
      have := hp
      simp only [Piece.check, Bool.and_eq_true, decide_eq_true_eq] at this
      exact_mod_cast this.1.1.1.1.1.1.1
    have S := fun {s : ℝ} (a : 0 ≤ s) (b : s ≤ p.h) => Piece.check_sound hp a b
    have hend := (S hpos.le le_rfl).1
    rw [ev_cast, ev_cast] at hend
    obtain ⟨lo, hi, Φ, lo', hi', Φ', T, hle, a1, a2, a3, a4, a5, a6⟩ :=
      ih hr (by push_cast; exact hend)
    push_cast at T hle a1 a2 a3
    set w : ℝ := (t : ℝ) + p.h with hw
    have htw : (t : ℝ) ≤ w := by linarith
    have dv : ∀ (q : List ℚ) (c x : ℝ),
        HasDerivAt (fun x => c + ev q (x - t)) (ev (pder q) (x - t)) x := fun q c x => by
      simpa using ((hasDerivAt_ev q (x - t)).comp x ((hasDerivAt_id x).sub_const (t : ℝ))).const_add c
    have hwt : w - t = p.h := by simp [hw]
    have g1 := glue htw hle (dv p.lo 0) T.clo T.dlo (by rw [hwt, ev_cast, a1, zero_add])
    have g2 := glue htw hle (dv p.hi 0) T.chi T.dhi (by rw [hwt, ev_cast, a2, zero_add])
    have g3 := glue htw hle (dv p.Phi φ) T.cPhi T.dPhi (by rw [hwt, ev_cast, a3])
    have hlt : ∀ {x : ℝ}, (t : ℝ) ≤ x → x < w → 0 ≤ x - t ∧ x - t ≤ p.h := fun a b =>
      ⟨by linarith, by linarith⟩
    have htx : ∀ x : ℝ, (t : ℝ) + (x - t) = x := fun x => by ring
    have e0 : ∀ q : List ℚ, ev q 0 = (evq q 0 : ℚ) := fun q => by
      simpa using ev_cast q 0
    have hne : ¬ ((e.1 : ℝ) < w) := not_lt.2 hle
    refine ⟨_, _, _, _, _, _, ⟨g1.1, g2.1, g3.1, g1.2, g2.2, g3.2, ?_, ?_, ?_, ?_⟩,
      htw.trans hle, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      by_cases h : x < w
      · have := (S (hlt hx.1 h).1 (hlt hx.1 h).2).1
        rw [htx] at this
        simpa only [ite_eq_left h, zero_add] using this
      · simpa only [ite_eq_right h] using T.pos x ⟨not_lt.1 h, hx.2⟩
    · intro x hx
      by_cases h : x < w
      · have := (S (hlt hx.1 h).1 (hlt hx.1 h).2).2.1
        rw [htx] at this
        simpa only [ite_eq_left h, zero_add] using this
      · simpa only [ite_eq_right h] using T.blo x ⟨not_lt.1 h, hx.2⟩
    · intro x hx
      by_cases h : x < w
      · have := (S (hlt hx.1 h).1 (hlt hx.1 h).2).2.2.1
        rw [htx] at this
        simpa only [ite_eq_left h, zero_add] using this
      · simpa only [ite_eq_right h] using T.bhi x ⟨not_lt.1 h, hx.2⟩
    · intro x hx
      by_cases h : x < w
      · have := (S (hlt hx.1 h).1 (hlt hx.1 h).2).2.2.2
        rw [htx] at this
        simpa only [ite_eq_left h, zero_add] using this
      · simpa only [ite_eq_right h] using T.bPhi x ⟨not_lt.1 h, hx.2⟩
    · have : (t : ℝ) < w := by linarith
      simp only [ite_eq_left this, sub_self, e0, hl, zero_add]
    · have : (t : ℝ) < w := by linarith
      simp only [ite_eq_left this, sub_self, e0, hh, zero_add]
    · have : (t : ℝ) < w := by linarith
      simp only [ite_eq_left this, sub_self, e0, hφ]; simp
    · simp only [ite_eq_right hne, a4]
    · simp only [ite_eq_right hne, a5]
    · simp only [ite_eq_right hne, a6]

end Gasull3
