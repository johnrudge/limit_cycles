module

public import Gasull3.Upper.OneRoot
public import Gasull3.Upper.Cycle

/-!
# The algebra for `a < 0`

`a = -b`. In the variable `L = D - A/t = 3q` the forcing term is `-(2/27) Π(L)`, so `R(q) = -b g = (2b/27) Π(3q)`. If `Π` has
three zeros above `-d`, it has a positive local maximum. There `p(-q) > 0`, and `bq < 1` implies `d + 3q < b (e - 2dq - 3q²)`.
-/

@[expose] public section

open Set

namespace Gasull3.Upper

/-- `Π`. -/
noncomputable def Pcub (b d e f L : ℝ) : ℝ :=
  L ^ 3 - 27 / (2 * b) * L ^ 2 + 9 / 2 * (e - 5 * d / b) * L - 9 * d ^ 2 / b - 27 / 2 * f

/-- Zeros `l < m < n` of `Π` with Vieta's formulas. -/
structure Three (b d e f l m n : ℝ) : Prop where
  lm : l < m
  mn : m < n
  ld : -d < l
  s1 : l + m + n = 27 / (2 * b)
  s2 : l * m + l * n + m * n = 9 / 2 * (e - 5 * d / b)
  s3 : l * m * n = 9 * d ^ 2 / b + 27 / 2 * f

variable {b d e f l m n : ℝ}

lemma Three.fac (h : Three b d e f l m n) (x : ℝ) : Pcub b d e f x = (x - l) * (x - m) * (x - n) := by
  have : (x - l) * (x - m) * (x - n) =
      x ^ 3 - (l + m + n) * x ^ 2 + (l * m + l * n + m * n) * x - l * m * n := by ring
  rw [this, h.s1, h.s2, h.s3]; unfold Pcub; ring

lemma Three.pos (h : Three b d e f l m n) (hb : 0 < b) (hf : 0 < f) (he : 9 * d < b * e) : 0 < l := by
  rcases le_or_gt d 0 with k | k
  · linarith [h.ld]
  · by_contra hl
    have hl := not_lt.1 hl
    have e1 : Pcub b d e f l = 0 := by rw [h.fac]; ring
    have q : 0 < e - 5 * d / b := by
      have : 5 * d / b < e := by rw [div_lt_iff₀ hb]; linarith
      linarith
    have t1 : l ^ 3 ≤ 0 := by nlinarith [sq_nonneg l]
    have t2 : 0 ≤ 27 / (2 * b) * l ^ 2 := by positivity
    have t3 : 9 / 2 * (e - 5 * d / b) * l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hl
    have t4 : 0 ≤ 9 * d ^ 2 / b := by positivity
    unfold Pcub at e1; linarith

/-- A positive maximum of `Π` between the first two zeros. -/
theorem Three.max (h : Three b d e f l m n) : ∃ x, l < x ∧ 0 < Pcub b d e f x ∧
    3 * x ^ 2 - 2 * (l + m + n) * x + (l * m + l * n + m * n) = 0 ∧ 3 * x < l + m + n := by
  have hlm := h.lm
  have hmn := h.mn
  have c : ContinuousOn (fun x => (x - l) * (x - m) * (x - n)) (Icc l m) := by fun_prop
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨l, le_rfl, hlm.le⟩ c
  have p : 0 < (x - l) * (x - m) * (x - n) := by
    have h1 : ((l + m) / 2 - l) * ((l + m) / 2 - m) * ((l + m) / 2 - n) ≤ (x - l) * (x - m) * (x - n) :=
      hm ⟨by linarith, by linarith⟩
    exact (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)).trans_le h1
  have lx : l < x := lt_of_le_of_ne hx.1 fun k => by rw [← k] at p; simp at p
  have xm : x < m := lt_of_le_of_ne hx.2 fun k => by rw [k] at p; simp at p
  have d1 : HasDerivAt (fun x => (x - l) * (x - m) * (x - n))
      (3 * x ^ 2 - 2 * (l + m + n) * x + (l * m + l * n + m * n)) x :=
    ((((hasDerivAt_id x).sub_const l).mul ((hasDerivAt_id x).sub_const m)).mul
      ((hasDerivAt_id x).sub_const n)).congr_deriv (by simp only [id, Pi.mul_apply]; ring)
  have e := (hm.isLocalMax (Icc_mem_nhds lx xm)).hasDerivAt_eq_zero d1
  refine ⟨x, lx, by rw [h.fac]; exact p, e, ?_⟩
  -- `Π'(m) < 0 = Π'(x)`
  have h1 : (m - l) * (m - n) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have h2 : (m - x) * (3 * (m + x) - 2 * (l + m + n)) = (m - l) * (m - n) := by linear_combination -e
  have h3 := neg_of_mul_neg_right (h2.trans_lt h1) (by linarith : 0 ≤ m - x)
  linarith

/-- **The choice of `q`** in Proposition 3.6: `q = x/3` at the maximum. -/
theorem Three.exists_q (h : Three b d e f l m n) (hb : 0 < b) (hf : 0 < f) (he : 9 * d < b * e) :
    ∃ q, 0 < q ∧ 0 < e * q - d * q ^ 2 - q ^ 3 - f ∧
      (b * q < 1 → d + 3 * q < b * (e - 2 * d * q - 3 * q ^ 2)) := by
  obtain ⟨x, lx, p, e1, e2⟩ := h.max
  have l0 := h.pos hb hf he
  obtain ⟨q, rfl⟩ : ∃ q, x = 3 * q := ⟨x / 3, by ring⟩
  have q0 : 0 < q := by linarith
  have C0 : 0 < d + 3 * q := by linarith [h.ld]
  rw [h.s1, h.s2] at e1
  rw [h.s1] at e2
  -- `R' = 0`, `R'' ≤ 0`
  have be : b * e = 5 * d + 18 * q - 6 * b * q ^ 2 := by field_simp at e1; linarith
  have bq : b * q < 3 / 2 := by rw [lt_div_iff₀ (by linarith)] at e2; linarith
  have R0 : 0 < 2 * b / 27 * Pcub b d e f (3 * q) := by positivity
  have R1 : 2 * b / 27 * Pcub b d e f (3 * q) =
      2 * q * (2 * (d + 3 * q) + 3 * q * (1 - b * q)) - 2 / 3 * (d + 3 * q) ^ 2 - b * f - (3 - 2 * (b * q)) * q ^ 2 := by
    unfold Pcub; field_simp; linear_combination (81 * q) * be
  have R2 : b * (e * q - d * q ^ 2 - q ^ 3 - f) = 2 * b / 27 * Pcub b d e f (3 * q) +
      (d + 3 * q) * (2 * (d + 3 * q) + 3 * q * (1 - b * q)) / 3 := by
    unfold Pcub; field_simp; ring
  have U0 : 0 < 2 * (d + 3 * q) + 3 * q * (1 - b * q) := by
    have h1 : 0 < b * f := mul_pos hb hf
    have h2 : 0 ≤ (3 - 2 * (b * q)) * q ^ 2 := mul_nonneg (by linarith) (sq_nonneg q)
    have h3 := sq_nonneg (d + 3 * q)
    exact (mul_pos_iff_of_pos_left (by linarith : 0 < 2 * q)).1 (by linarith)
  refine ⟨q, q0, (mul_pos_iff_of_pos_left hb).1 (by rw [R2]; positivity), fun k => ?_⟩
  have e3 : b * (e - 2 * d * q - 3 * q ^ 2) - (d + 3 * q) = (4 - 2 * (b * q)) * (d + 3 * q) + 3 * q * (1 - b * q) := by
    linear_combination be
  have h4 : 0 < (4 - 2 * (b * q)) * (d + 3 * q) := mul_pos (by linarith) C0
  have h5 : 0 < 3 * q * (1 - b * q) := mul_pos (by linarith) (by linarith)
  linarith

end Gasull3.Upper
