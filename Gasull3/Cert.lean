module

public import Gasull3.Poly
public import Gasull3.Chart

/-! # Certificates for tubes: a kernel-computable checker and its soundness -/

@[expose] public section

open Set Function

namespace Gasull3

/-- Real version of rational coefficients. -/
def Coef.toReal (k : Coef ℚ) : Coef ℝ := ⟨k.a, k.b, k.c, k.d, k.e, k.f⟩

/-- One piece of a tube: its length and, as polynomials in the local variable, the lower barrier,
the upper barrier, and the potential `Φ` (up to a constant). -/
structure Piece where
  h : ℚ
  lo : List ℚ
  hi : List ℚ
  Phi : List ℚ

namespace Piece

/-- Chart polynomials re-expanded at `t₀`. -/
structure Base where
  (t S A B al be : List ℚ)

def base (k : Coef ℚ) (t₀ : ℚ) : Base :=
  let t := [t₀, 1]
  let X := [1 - t₀ * t₀, -(2 * t₀), -1]
  let Y := [2 * t₀, 2]
  let S := [1 + t₀ * t₀, 2 * t₀, 1]
  let L := padd (smul k.a X) (smul k.b Y)
  let XX := pmul X X
  let YY := pmul Y Y
  let Q := padd (pmul XX (padd (smul k.c X) (smul k.d Y)))
    (pmul YY (padd (smul k.e X) (smul k.f Y)))
  ⟨t, S, pmul X L, pmul Y Q, smul (-1) (pmul Y L), pmul X Q⟩

def polD (z : Base) (m : List ℚ) : List ℚ := padd (pmul z.al m) z.be

/-- `S m' D - 4 m (t D - (A m + B))`. -/
def polE (z : Base) (m : List ℚ) : List ℚ :=
  let D := polD z m
  padd (pmul z.S (pmul (pder m) D))
    (smul (-4) (pmul m (padd (pmul z.t D) (smul (-1) (padd (pmul z.A m) z.B)))))

def absBd (h : ℚ) (p : List ℚ) : ℚ := max (-(rng h p).1) (rng h p).2

def checkPhi (z : Base) (p : Piece) : Bool :=
  let mid := smul (1/2) (padd p.hi p.lo)
  let w := (rng p.h (smul (1/2) (padd p.hi (smul (-1) p.lo)))).2
  let g := padd (smul 4 z.t) (smul (-1) (pmul (pder p.Phi) z.S))
  let D := polD z mid
  let Aa := pmul z.A z.al
  let Ab := pmul z.A z.be
  let R0 := padd (pmul g (pmul D D))
    (smul (-4) (padd (padd (pmul Aa (pmul mid mid)) (smul 2 (pmul Ab mid))) (pmul z.B z.be)))
  let R1 := padd (smul 2 (pmul g (pmul D z.al)))
    (smul (-4) (padd (smul 2 (pmul Aa mid)) (smul 2 Ab)))
  let R2 := padd (pmul g (pmul z.al z.al)) (smul (-4) Aa)
  decide ((rng p.h R0).2 + w * absBd p.h R1 + w * w * absBd p.h R2 ≤ 0)

def check (k : Coef ℚ) (t₀ : ℚ) (p : Piece) : Bool :=
  let z := base k t₀
  decide (0 < p.h) && decide (0 < (rng p.h p.lo).1) &&
  decide (0 ≤ (rng p.h (padd p.hi (smul (-1) p.lo))).1) &&
  decide ((rng p.h (polD z p.lo)).2 < 0) && decide ((rng p.h (polD z p.hi)).2 < 0) &&
  decide (0 < (rng p.h (polE z p.lo)).1) && decide ((rng p.h (polE z p.hi)).2 < 0) &&
  checkPhi z p

section sound
variable (k : Coef ℚ) (t₀ : ℚ) (s : ℝ)

lemma base_t : ev (base k t₀).t s = t₀ + s := by simp [base]
lemma base_S : ev (base k t₀).S s = 1 + (t₀ + s) ^ 2 := by simp [base]; ring
lemma base_A : ev (base k t₀).A s = k.toReal.tA (t₀ + s) := by
  simp [base, Coef.tA, Coef.pA, Coef.L, Coef.toReal]; ring
lemma base_B : ev (base k t₀).B s = k.toReal.tB (t₀ + s) := by
  simp [base, Coef.tB, Coef.pB, Coef.Q, Coef.toReal]; ring
lemma base_al : ev (base k t₀).al s = k.toReal.ta (t₀ + s) := by
  simp [base, Coef.ta, Coef.al, Coef.L, Coef.toReal]; ring
lemma base_be : ev (base k t₀).be s = k.toReal.tb (t₀ + s) := by
  simp [base, Coef.tb, Coef.be, Coef.Q, Coef.toReal]; ring

lemma ev_polD (m : List ℚ) :
    ev (polD (base k t₀) m) s = k.toReal.D (t₀ + s) (ev m s) := by
  simp [polD, Coef.D, base_al, base_be]

lemma ev_polE (m : List ℚ) (hD : k.toReal.D (t₀ + s) (ev m s) ≠ 0) :
    ev (polE (base k t₀) m) s = (1 + (t₀ + s) ^ 2) * k.toReal.D (t₀ + s) (ev m s) *
      (ev (pder m) s - k.toReal.G (t₀ + s) (ev m s)) := by
  have hS : (1 + ((t₀ : ℝ) + s) ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [polE, ev_padd, ev_pmul, ev_smul, ev_polD, base_t, base_S, base_A, base_B, Coef.G]
  field_simp
  push_cast
  ring

/-- Everything a checked piece says about a point `t₀ + s` of its interval. -/
lemma check_sound {k : Coef ℚ} {t₀ : ℚ} {p : Piece} (hp : p.check k t₀ = true) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ p.h) :
    (0 < ev p.lo s ∧ ev p.lo s ≤ ev p.hi s ∧ k.toReal.D (t₀ + s) (ev p.lo s) < 0 ∧
      k.toReal.D (t₀ + s) (ev p.hi s) < 0) ∧
    ev (pder p.lo) s < k.toReal.G (t₀ + s) (ev p.lo s) ∧
    k.toReal.G (t₀ + s) (ev p.hi s) < ev (pder p.hi) s ∧
    ∀ m ∈ Icc (ev p.lo s) (ev p.hi s), k.toReal.Gm (t₀ + s) m ≤ ev (pder p.Phi) s := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨_, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hp
  have cast0 : ∀ {q : ℚ}, 0 < q → (0 : ℝ) < q := fun h => by exact_mod_cast h
  have cast1 : ∀ {q : ℚ}, 0 ≤ q → (0 : ℝ) ≤ q := fun h => by exact_mod_cast h
  have cast2 : ∀ {q : ℚ}, q < 0 → (q : ℝ) < 0 := fun h => by exact_mod_cast h
  have r1 := (cast0 c1).trans_le (rng_spec _ p.lo h0 h1).1
  have r2 := (cast1 c2).trans (rng_spec _ _ h0 h1).1
  have r3 := (rng_spec _ _ h0 h1).2.trans_lt (cast2 c3)
  have r4 := (rng_spec _ _ h0 h1).2.trans_lt (cast2 c4)
  have r5 := (cast0 c5).trans_le (rng_spec _ _ h0 h1).1
  have r6 := (rng_spec _ _ h0 h1).2.trans_lt (cast2 c6)
  rw [ev_polD] at r3 r4
  rw [ev_polE _ _ _ _ r3.ne] at r5
  rw [ev_polE _ _ _ _ r4.ne] at r6
  have r2' : ev p.lo s ≤ ev p.hi s := by simp at r2; linarith
  have hS : (0 : ℝ) < 1 + (t₀ + s) ^ 2 := by positivity
  refine ⟨⟨r1, r2', r3, r4⟩, ?_, ?_, fun m hm => ?_⟩
  · by_contra h
    have : (1 + (t₀ + s) ^ 2) * k.toReal.D (t₀ + s) (ev p.lo s) < 0 := mul_neg_of_pos_of_neg hS r3
    nlinarith
  · by_contra h
    have : (1 + (t₀ + s) ^ 2) * k.toReal.D (t₀ + s) (ev p.hi s) < 0 := mul_neg_of_pos_of_neg hS r4
    nlinarith
  · have hD := k.toReal.D_neg r3 r4 hm
    simp only [checkPhi, decide_eq_true_eq] at c7
    set mid := smul (1/2) (padd p.hi p.lo) with hmid
    set wp := smul (1/2) (padd p.hi (smul (-1) p.lo)) with hwp
    have c7' := (Rat.cast_le (K := ℝ)).2 c7
    push_cast at c7'
    have w1 : ev wp s ≤ ((rng p.h wp).2 : ℝ) := (rng_spec _ _ h0 h1).2
    set w : ℝ := ((rng p.h wp).2 : ℝ)
    set δ : ℝ := m - ev mid s with hδ
    have hw : |δ| ≤ w := by
      refine le_trans ?_ w1
      simp only [hδ, hmid, hwp, ev_smul, ev_padd, abs_le]
      push_cast
      constructor <;> linarith [hm.1, hm.2]
    have hw0 : 0 ≤ w := (abs_nonneg _).trans hw
    have hδ2 : |δ * δ| ≤ w * w := by
      rw [abs_mul]; exact mul_le_mul hw hw (abs_nonneg _) hw0
    have key : ∀ R0 R1 R2 : List ℚ,
        ((rng p.h R0).2 : ℝ) + w * (absBd p.h R1 : ℚ) + w * w * (absBd p.h R2 : ℚ) ≤ 0 →
        ev R0 s + δ * ev R1 s + δ * δ * ev R2 s ≤ 0 := by
      intro R0 R1 R2 h
      have a0 := (rng_spec p.h R0 h0 h1).2
      have a1 : |ev R1 s| ≤ ((absBd p.h R1 : ℚ) : ℝ) := abs_le_rng p.h R1 h0 h1
      have a2 : |ev R2 s| ≤ ((absBd p.h R2 : ℚ) : ℝ) := abs_le_rng p.h R2 h0 h1
      have b1 : δ * ev R1 s ≤ w * (absBd p.h R1 : ℚ) :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hw a1 (abs_nonneg _) hw0)
      have b2 : δ * δ * ev R2 s ≤ w * w * (absBd p.h R2 : ℚ) :=
        (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul hδ2 a2 (abs_nonneg _) (mul_nonneg hw0 hw0))
      linarith
    have := key _ _ _ c7'
    simp only [ev_padd, ev_pmul, ev_smul, ev_polD, base_t, base_S, base_A, base_B, base_al,
      base_be] at this
    have hmm : m = ev mid s + δ := by simp [hδ]
    have hD2 : 0 < k.toReal.D (t₀ + s) m ^ 2 := by have := hD.ne; positivity
    unfold Coef.Gm
    rw [div_le_iff₀ hS, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hD2]
    rw [hmm]
    simp only [Coef.D] at this ⊢
    push_cast at this
    linarith

end sound
end Piece
end Gasull3
