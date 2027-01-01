module

public import Mathlib

/-!
# The family in the rational angular chart

Points of the half plane `x ≥ 0` are written `(X, Y) / √m` with `X = 1 - t²`, `Y = 2 t`,
`t ∈ [-1, 1]`. Orbits of the family satisfy the scalar equation `dm/dt = G t m`.
-/

@[expose] public section

open Set Function
open scoped NNReal

namespace Gasull3

/-- Coefficients of the family. -/
structure Coef (R : Type*) where
  (a b c d e f : R)

namespace Coef

variable (k : Coef ℝ)

def L (X Y : ℝ) : ℝ := k.a * X + k.b * Y
def Q (X Y : ℝ) : ℝ := k.c * X ^ 3 + k.d * X ^ 2 * Y + k.e * X * Y ^ 2 + k.f * Y ^ 3
def pA (X Y : ℝ) : ℝ := X * k.L X Y
def pB (X Y : ℝ) : ℝ := Y * k.Q X Y
def al (X Y : ℝ) : ℝ := -(Y * k.L X Y)
def be (X Y : ℝ) : ℝ := X * k.Q X Y

def tA (t : ℝ) : ℝ := k.pA (1 - t ^ 2) (2 * t)
def tB (t : ℝ) : ℝ := k.pB (1 - t ^ 2) (2 * t)
def ta (t : ℝ) : ℝ := k.al (1 - t ^ 2) (2 * t)
def tb (t : ℝ) : ℝ := k.be (1 - t ^ 2) (2 * t)

/-- Denominator: a positive multiple of the angular speed. -/
def D (t m : ℝ) : ℝ := k.ta t * m + k.tb t

noncomputable def G (t m : ℝ) : ℝ :=
  m * (4 * t - 4 * (k.tA t * m + k.tB t) / k.D t m) / (1 + t ^ 2)

/-- `∂G/∂m`. -/
noncomputable def Gm (t m : ℝ) : ℝ :=
  (4 * t - 4 * (k.tA t * k.ta t * m ^ 2 + 2 * k.tA t * k.tb t * m + k.tB t * k.tb t)
    / k.D t m ^ 2) / (1 + t ^ 2)

lemma hasDerivAt_G (t m : ℝ) (h : k.D t m ≠ 0) : HasDerivAt (k.G t) (k.Gm t m) m := by
  have hS : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun m => k.tA t * m + k.tB t) (k.tA t) m := by
    simpa using ((hasDerivAt_id m).const_mul (k.tA t)).add_const (k.tB t)
  have h2 : HasDerivAt (fun m => k.D t m) (k.ta t) m := by
    simpa [D] using ((hasDerivAt_id m).const_mul (k.ta t)).add_const (k.tb t)
  have := (((hasDerivAt_id m).mul
    (((h1.const_mul 4).div h2 h).const_sub (4 * t))).div_const (1 + t ^ 2))
  refine this.congr_deriv ?_
  simp only [Gm, id, Pi.div_apply]
  field_simp
  simp only [D]
  ring

/-- The data produced by a certificate on `[u, v]`: barriers `lo < hi`, on which the angular speed
is negative, crossed inwards, and a function `Φ` whose derivative dominates `∂G/∂m` in between. -/
structure Tube (u v : ℝ) (lo hi Φ lo' hi' Φ' : ℝ → ℝ) : Prop where
  clo : ContinuousOn lo (Icc u v)
  chi : ContinuousOn hi (Icc u v)
  cPhi : ContinuousOn Φ (Icc u v)
  dlo : ∀ t ∈ Ico u v, HasDerivWithinAt lo (lo' t) (Ici t) t
  dhi : ∀ t ∈ Ico u v, HasDerivWithinAt hi (hi' t) (Ici t) t
  dPhi : ∀ t ∈ Ico u v, HasDerivWithinAt Φ (Φ' t) (Ici t) t
  pos : ∀ t ∈ Icc u v, 0 < lo t ∧ lo t ≤ hi t ∧ k.D t (lo t) < 0 ∧ k.D t (hi t) < 0
  blo : ∀ t ∈ Ico u v, lo' t < k.G t (lo t)
  bhi : ∀ t ∈ Ico u v, k.G t (hi t) < hi' t
  bPhi : ∀ t ∈ Ico u v, ∀ m ∈ Icc (lo t) (hi t), k.Gm t m ≤ Φ' t

lemma D_neg {t l h m : ℝ} (hl : k.D t l < 0) (hh : k.D t h < 0) (hm : m ∈ Icc l h) :
    k.D t m < 0 := by
  obtain ⟨h1, h2⟩ := hm
  simp only [D] at *
  rcases le_total 0 (k.ta t) with h0 | h0 <;> nlinarith

lemma continuous_coefs : Continuous k.tA ∧ Continuous k.tB ∧ Continuous k.ta ∧ Continuous k.tb := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · first
    | (unfold tA pA L; fun_prop)
    | (unfold tB pB Q; fun_prop)
    | (unfold ta al L; fun_prop)
    | (unfold tb be Q; fun_prop)

lemma continuous_D : Continuous (uncurry k.D) := by
  obtain ⟨_, _, h3, h4⟩ := k.continuous_coefs
  unfold D uncurry; fun_prop

lemma continuousOn_G {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, k.D p.1 p.2 ≠ 0) :
    ContinuousOn (uncurry k.G) s := by
  obtain ⟨h1, h2, h3, h4⟩ := k.continuous_coefs
  have hD := k.continuous_D
  have hS : ∀ p : ℝ × ℝ, (1 + p.1 ^ 2 : ℝ) ≠ 0 := fun p => by positivity
  unfold G uncurry at *
  refine ContinuousOn.div (ContinuousOn.mul (by fun_prop) (ContinuousOn.sub (by fun_prop)
    (ContinuousOn.div (by fun_prop) hD.continuousOn hs))) (by fun_prop) fun p _ => hS p

lemma continuousOn_Gm {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, k.D p.1 p.2 ≠ 0) :
    ContinuousOn (uncurry k.Gm) s := by
  obtain ⟨h1, h2, h3, h4⟩ := k.continuous_coefs
  have hD := k.continuous_D
  have hS : ∀ p : ℝ × ℝ, (1 + p.1 ^ 2 : ℝ) ≠ 0 := fun p => by positivity
  unfold Gm uncurry at *
  refine ContinuousOn.div (ContinuousOn.sub (by fun_prop)
    (ContinuousOn.div (by fun_prop) (hD.pow 2).continuousOn fun p hp => pow_ne_zero 2 (hs p hp)))
    (by fun_prop) fun p _ => hS p

end Coef
end Gasull3
