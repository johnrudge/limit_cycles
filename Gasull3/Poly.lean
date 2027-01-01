module

public import Mathlib

/-! # Rational polynomials as coefficient lists, with a kernel-computable range bound -/

@[expose] public section

namespace Gasull3

/-- Evaluation (Horner), constant coefficient first. -/
def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * ev p x

@[simp] lemma ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] lemma ev_cons (a : ℚ) (p : List ℚ) (x : ℝ) : ev (a :: p) x = a + x * ev p x := rfl

def evq : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: p, x => a + x * evq p x

def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

def smul (k : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => (k * a) :: smul k p

def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => padd (smul a q) (0 :: pmul p q)

def pder : List ℚ → List ℚ
  | [] => []
  | _ :: p => padd p (0 :: pder p)

/-- Lower and upper bounds for the values on `[0,h]`. -/
def rng (h : ℚ) : List ℚ → ℚ × ℚ
  | [] => (0, 0)
  | a :: p =>
    match rng h p with
    | (l, u) => (a + (if l ≤ 0 then h * l else 0), a + (if u ≤ 0 then 0 else h * u))

lemma ev_cast (p : List ℚ) (x : ℚ) : ev p (x : ℝ) = (evq p x : ℚ) := by
  induction p with
  | nil => simp [evq]
  | cons a p ih => simp [evq, ih]

@[simp] lemma ev_padd (p q : List ℚ) (x : ℝ) : ev (padd p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q => simp [padd, ih]; ring

@[simp] lemma ev_smul (k : ℚ) (p : List ℚ) (x : ℝ) : ev (smul k p) x = k * ev p x := by
  induction p with
  | nil => simp [smul]
  | cons a p ih => simp [smul, ih]; ring

@[simp] lemma ev_pmul (p q : List ℚ) (x : ℝ) : ev (pmul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih => simp [pmul, ih]; ring

lemma hasDerivAt_ev (p : List ℚ) (x : ℝ) : HasDerivAt (ev p) (ev (pder p) x) x := by
  induction p with
  | nil =>
    change HasDerivAt (fun _ => (0 : ℝ)) 0 x
    exact hasDerivAt_const x 0
  | cons a p ih =>
    have := ((hasDerivAt_id x).mul ih).const_add (a : ℝ)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
    · simp [pder]
    · simp

lemma rng_spec (h : ℚ) (p : List ℚ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ h) :
    ((rng h p).1 : ℝ) ≤ ev p x ∧ ev p x ≤ ((rng h p).2 : ℝ) := by
  induction p with
  | nil => simp [rng]
  | cons a p ih =>
    obtain ⟨il, iu⟩ := ih
    simp only [rng, ev_cons]
    constructor
    · split_ifs with hl
      · have hl' : ((rng h p).1 : ℝ) ≤ 0 := by exact_mod_cast hl
        push_cast; nlinarith
      · have hl' : (0 : ℝ) < ((rng h p).1 : ℝ) := by exact_mod_cast not_le.1 hl
        push_cast; nlinarith
    · split_ifs with hl
      · have hl' : ((rng h p).2 : ℝ) ≤ 0 := by exact_mod_cast hl
        push_cast; nlinarith
      · have hl' : (0 : ℝ) < ((rng h p).2 : ℝ) := by exact_mod_cast not_le.1 hl
        push_cast; nlinarith

lemma abs_le_rng (h : ℚ) (p : List ℚ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ h) :
    |ev p x| ≤ ((max (-(rng h p).1) (rng h p).2 : ℚ) : ℝ) := by
  obtain ⟨a, b⟩ := rng_spec h p h0 h1
  push_cast
  exact abs_le.2 ⟨by linarith [le_max_left (-((rng h p).1 : ℝ)) (rng h p).2],
    b.trans (le_max_right _ _)⟩

end Gasull3
