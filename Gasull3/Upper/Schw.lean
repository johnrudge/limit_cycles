module

public import Gasull3.Upper.Solutions

/-!
# The variable `K` and the Schwarzian-type quantity `M`

`K = √(q₊ q₋) / h`, `K' = 2 h² K`; `M = W_T - (K_T / K) W` satisfies `M' = 3 (q₋² - q₊²)`, which is
`6 h² K² sinh 2Y`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper.Family

/-- `ln K`. -/
noncomputable def lK (Vp Vm : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.log (-dy Vp p) + Real.log (-dy Vm p)) / 2 - Real.log (hh Vp Vm p)
/-- `λ = K^{-1/2}`. -/
noncomputable def lam (Vp Vm : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (-lK Vp Vm p / 2)
noncomputable def MM (Vp Vm : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dy (W Vp Vm) p - dy (lK Vp Vm) p * W Vp Vm p

variable {D B f A : ℝ} {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ} {T t : ℝ}

theorem h_pos (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) : 0 < hh Vp Vm (t, T) := by
  have := F.bp.pos T hT t ht
  have := F.bm.pos T hT t ht
  simp only [hh]; positivity

theorem smh (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) : Sm (hh Vp Vm) (t, T) :=
  ((F.bp.sm T hT t ht).add (F.bm.sm T hT t ht)).div_const 2

theorem smK (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) : Sm (lK Vp Vm) (t, T) := by
  have a := (F.bp.sm T hT t ht).dy.neg
  have b := (F.bm.sm T hT t ht).dy.neg
  exact (((a.log (F.qp_pos hT ht).ne').add (b.log (F.qm_pos hT ht).ne')).div_const 2).sub
    ((F.smh hT ht).log (F.h_pos hT ht).ne')

theorem smW (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) : Sm (W Vp Vm) (t, T) := by
  have a := F.bp.sm T hT t ht
  have b := F.bm.sm T hT t ht
  exact (F.smY hT ht).dy.add ((a.dy.sub b.dy).div (a.add b)
    (add_pos (F.bp.pos T hT t ht) (F.bm.pos T hT t ht)).ne')

/-- `h' = h (h² + 3c² + E)`. -/
theorem dh (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => hh Vp Vm (s, T)) (hh Vp Vm (t, T) * (hh Vp Vm (t, T) ^ 2 +
      3 * cc D A Vp Vm (t, T) ^ 2 + (bet B t - LL D A t ^ 2 / 3))) t := by
  refine (((F.bp.ode' hT ht).add (F.bm.ode' hT ht)).div_const 2).congr_deriv ?_
  simp only [hh, cc]; ring

theorem dK (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => lK Vp Vm (s, T)) (2 * hh Vp Vm (t, T) ^ 2) t := by
  have q1 := F.qp_pos hT ht
  have q2 := F.qm_pos hT ht
  have h0 := F.h_pos hT ht
  refine (((((F.bp.dq hT ht).log q1.ne').add ((F.bm.dq hT ht).log q2.ne')).div_const 2).sub
    ((F.dh hT ht).log h0.ne')).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ q1.ne', mul_div_cancel_left₀ _ q2.ne', mul_div_cancel_left₀ _ h0.ne']
  simp only [hh, cc]; ring

theorem dlam (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => lam Vp Vm (s, T)) (-(hh Vp Vm (t, T) ^ 2 * lam Vp Vm (t, T))) t := by
  refine ((F.dK hT ht).neg.div_const 2).exp.congr_deriv ?_
  simp only [lam, Pi.neg_apply]; ring

/-- `(∂_t Φ)_T` when `∂_t Φ` is known near `(t, T)`. -/
theorem dxdy (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) {Φ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {φ' : ℝ} (sΦ : Sm Φ (t, T)) (h : ∀ r ∈ I, t ∈ Ioo 0 r → HasDerivAt (fun s => Φ (s, r)) (φ r) t)
    (hφ : HasDerivAt φ φ' T) : HasDerivAt (fun s => dy Φ (s, T)) φ' t := by
  have h1 : HasDerivAt (fun s => dy Φ (s, T)) (dx (dy Φ) (t, T)) t := hasDerivAt_x sΦ.dy.diff
  have h2 : HasDerivAt (fun r => dx Φ (t, r)) (dy (dx Φ) (t, T)) T := hasDerivAt_y sΦ.dx.diff
  have hc : ContinuousAt (fun r : ℝ => ((t, r) : ℝ × ℝ)) T := by fun_prop
  have h4 : (fun r => dx Φ (t, r)) =ᶠ[𝓝 T] φ := by
    filter_upwards [hc.eventually (F.bp.ev_mem hT ht), hc.eventually sΦ.ev] with r hr hs
    exact (hasDerivAt_x (p := (t, r)) hs.diff).unique (h r hr.1 hr.2)
  rwa [dx_dy sΦ, h2.unique (hφ.congr_of_eventuallyEq h4)] at h1

/-- **`M' = 3 (q₋² - q₊²)`.** -/
theorem dM (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => MM Vp Vm (s, T)) (3 * (dy Vm (t, T) ^ 2 - dy Vp (t, T) ^ 2)) t := by
  have sp := F.bp.sm T hT t ht
  have sm := F.bm.sm T hT t ht
  have q1 := F.qp_pos hT ht
  have q2 := F.qm_pos hT ht
  have dp : HasDerivAt (fun r => Vp (t, r)) (dy Vp (t, T)) T := hasDerivAt_y sp.diff
  have dm : HasDerivAt (fun r => Vm (t, r)) (dy Vm (t, T)) T := hasDerivAt_y sm.diff
  have ep : HasDerivAt (fun r => dy Vp (t, r)) (dy (dy Vp) (t, T)) T := hasDerivAt_y sp.dy.diff
  have em : HasDerivAt (fun r => dy Vm (t, r)) (dy (dy Vm) (t, T)) T := hasDerivAt_y sm.dy.diff
  have h1 := F.dxdy hT ht (F.smW hT ht) (φ := fun r => (Vp (t, r) + Vm (t, r)) *
    (-dy Vp (t, r) - -dy Vm (t, r))) (fun r hr h => F.dW hr h) ((dp.add dm).mul (ep.neg.sub em.neg))
  have h2 := F.dxdy hT ht (F.smK hT ht) (φ := fun r => 2 * ((Vp (t, r) + Vm (t, r)) / 2) ^ 2)
    (fun r hr h => F.dK hr h) ((((dp.add dm).div_const 2).pow 2).const_mul 2)
  have h3 := h1.sub (h2.mul (F.dW hT ht))
  refine h3.congr_deriv ?_
  -- the derivatives in `T` at `(t, T)`
  have hS : Vp (t, T) + Vm (t, T) ≠ 0 :=
    (add_pos (F.bp.pos T hT t ht) (F.bm.pos T hT t ht)).ne'
  have k1 : dy (YY Vp Vm) (t, T) = (dy (dy Vm) (t, T) / dy Vm (t, T) - dy (dy Vp) (t, T) / dy Vp (t, T)) / 2 := by
    refine (hasDerivAt_y (F.smY hT ht).diff).unique
      ((((em.neg.log q2.ne').sub (ep.neg.log q1.ne')).div_const 2).congr_deriv ?_)
    simp only [Pi.neg_apply, neg_div_neg_eq]
  have k2 : dy (lK Vp Vm) (t, T) = (dy (dy Vp) (t, T) / dy Vp (t, T) + dy (dy Vm) (t, T) / dy Vm (t, T)) / 2 -
      (dy Vp (t, T) + dy Vm (t, T)) / (Vp (t, T) + Vm (t, T)) := by
    have hh0 : (Vp (t, T) + Vm (t, T)) / 2 ≠ 0 := div_ne_zero hS two_ne_zero
    refine (hasDerivAt_y (F.smK hT ht).diff).unique
      ((((ep.neg.log q1.ne').add (em.neg.log q2.ne')).div_const 2).sub
        (((dp.add dm).div_const 2).log hh0) |>.congr_deriv ?_)
    simp only [Pi.neg_apply, neg_div_neg_eq, Pi.add_apply]
    field_simp
  have w : W Vp Vm (t, T) = dy (YY Vp Vm) (t, T) + (dy Vp (t, T) - dy Vm (t, T)) / (Vp (t, T) + Vm (t, T)) := rfl
  rw [k2, w, k1]
  have n1 : dy Vp (t, T) ≠ 0 := by linarith
  have n2 : dy Vm (t, T) ≠ 0 := by linarith
  simp only [Pi.add_apply]
  field_simp
  norm_num
  ring

theorem q_exp (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    -dy Vm (t, T) = hh Vp Vm (t, T) * Real.exp (lK Vp Vm (t, T)) * Real.exp (YY Vp Vm (t, T)) ∧
    -dy Vp (t, T) = hh Vp Vm (t, T) * Real.exp (lK Vp Vm (t, T)) * Real.exp (-YY Vp Vm (t, T)) := by
  have q1 := F.qp_pos hT ht
  have q2 := F.qm_pos hT ht
  have h0 := F.h_pos hT ht
  constructor
  · conv_lhs => rw [← Real.exp_log q2]
    conv_rhs => rw [← Real.exp_log h0, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp only [lK, YY]; ring
  · conv_lhs => rw [← Real.exp_log q1]
    conv_rhs => rw [← Real.exp_log h0, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp only [lK, YY]; ring

lemma lam_pos (p : ℝ × ℝ) : 0 < lam Vp Vm p := Real.exp_pos _

/-- `M' = 6 h² λ⁻⁴ sinh 2Y`. -/
theorem dM' (F : Family D B f A I Vp Vm) (hT : T ∈ I) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => MM Vp Vm (s, T))
      (6 * hh Vp Vm (t, T) ^ 2 * Real.sinh (2 * YY Vp Vm (t, T)) / lam Vp Vm (t, T) ^ 4) t := by
  refine (F.dM hT ht).congr_deriv ?_
  obtain ⟨e1, e2⟩ := F.q_exp hT ht
  have a : dy Vm (t, T) ^ 2 = (-dy Vm (t, T)) ^ 2 := by ring
  have b : dy Vp (t, T) ^ 2 = (-dy Vp (t, T)) ^ 2 := by ring
  have l : lam Vp Vm (t, T) ^ 4 = (Real.exp (lK Vp Vm (t, T)) ^ 2)⁻¹ := by
    rw [lam, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have s : Real.sinh (2 * YY Vp Vm (t, T)) =
      (Real.exp (YY Vp Vm (t, T)) ^ 2 - Real.exp (-YY Vp Vm (t, T)) ^ 2) / 2 := by
    rw [Real.sinh_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
  rw [a, b, e1, e2, l, s]
  field_simp
  ring

end Gasull3.Upper.Family
