module

public import Gasull3.Upper.Schw
public import Gasull3.Upper.Shear

/-!
# The remarks of the paper

* `Ω` is half the difference of two Schwarzian derivatives in `T`, and `{Z, T}' = 6 m Z_T²` for
  `Z' = m Z³ + a Z² + b Z + c`. In particular it is `0` for a Riccati equation (`m = 0`).
* The identity (Xi) comes from an exact differential.
* `Ψ` is the determinant of the vector field and the field of the dilations of the energy.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Gasull3.Upper

/-! ### The Schwarzian derivative -/

/-- `{Z, T} = Z_TTT / Z_T - (3/2) (Z_TT / Z_T)²`. -/
noncomputable def Schw (Z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dy (dy (dy Z)) p / dy Z p - 3 / 2 * (dy (dy Z) p / dy Z p) ^ 2

/-- The form printed in the paper: `{Z, T} = ∂_T (Z_TT / Z_T) - (1/2) (Z_TT / Z_T)²`. -/
theorem Schw_eq {Z : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hs : Sm Z p) (h0 : dy Z p ≠ 0) :
    HasDerivAt (fun r => dy (dy Z) (p.1, r) / dy Z (p.1, r)) (Schw Z p + 1 / 2 * (dy (dy Z) p / dy Z p) ^ 2) p.2 := by
  refine ((hasDerivAt_y hs.dy.dy.diff).div (hasDerivAt_y hs.dy.diff) h0).congr_deriv ?_
  simp only [Schw, Prod.mk.eta]; field_simp; ring

lemma dx_dy_of {Φ G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (sΦ : Sm Φ p) (h : ∀ᶠ q in 𝓝 p, dx Φ q = G q) {g' : ℝ}
    (hg : HasDerivAt (fun r => G (p.1, r)) g' p.2) : dx (dy Φ) p = g' := by
  rw [dx_dy sΦ]
  have c : ContinuousAt (fun r : ℝ => ((p.1, r) : ℝ × ℝ)) p.2 := by fun_prop
  exact (hasDerivAt_y sΦ.dx.diff).unique (hg.congr_of_eventuallyEq (c.eventually h))

/-- **`{Z, T}' = 6 m Z_T²`** for solutions of `Z' = m Z³ + a Z² + b Z + c` with coefficients that depend on `t`. -/
theorem Schw_der {Z : ℝ × ℝ → ℝ} {m a b c : ℝ → ℝ} {p : ℝ × ℝ} (hs : Sm Z p) (h0 : dy Z p ≠ 0)
    (h : ∀ᶠ q in 𝓝 p, dx Z q = m q.1 * Z q ^ 3 + a q.1 * Z q ^ 2 + b q.1 * Z q + c q.1) :
    HasDerivAt (fun s => Schw Z (s, p.2)) (6 * m p.1 * dy Z p ^ 2) p.1 := by
  have e1 : ∀ᶠ q in 𝓝 p, dx (dy Z) q = (3 * m q.1 * Z q ^ 2 + 2 * a q.1 * Z q + b q.1) * dy Z q := by
    filter_upwards [h.eventually_nhds, hs.ev] with q hq sq
    have d := hasDerivAt_y sq.diff
    refine dx_dy_of sq hq ((((((d.pow 3).const_mul (m q.1)).add ((d.pow 2).const_mul (a q.1))).add
      (d.const_mul (b q.1))).add_const (c q.1)).congr_deriv ?_)
    push_cast; ring
  have e2 : ∀ᶠ q in 𝓝 p, dx (dy (dy Z)) q = (3 * m q.1 * Z q ^ 2 + 2 * a q.1 * Z q + b q.1) * dy (dy Z) q +
      (6 * m q.1 * Z q + 2 * a q.1) * dy Z q ^ 2 := by
    filter_upwards [e1.eventually_nhds, hs.ev] with q hq sq
    have d := hasDerivAt_y sq.diff
    have d' := hasDerivAt_y sq.dy.diff
    refine dx_dy_of sq.dy hq (((((((d.pow 2).const_mul (3 * m q.1)).add (d.const_mul (2 * a q.1))).add_const
      (b q.1)).mul d')).congr_deriv ?_)
    simp only [Pi.add_apply, Pi.pow_apply]; push_cast; ring
  have e3 : dx (dy (dy (dy Z))) p = (3 * m p.1 * Z p ^ 2 + 2 * a p.1 * Z p + b p.1) * dy (dy (dy Z)) p +
      3 * (6 * m p.1 * Z p + 2 * a p.1) * dy Z p * dy (dy Z) p + 6 * m p.1 * dy Z p ^ 3 := by
    have d := hasDerivAt_y hs.diff
    have d' := hasDerivAt_y hs.dy.diff
    have d'' := hasDerivAt_y hs.dy.dy.diff
    refine dx_dy_of hs.dy.dy e2 ((((((d.pow 2).const_mul (3 * m p.1)).add (d.const_mul (2 * a p.1))).add_const
      (b p.1)).mul d'').add (((d.const_mul (6 * m p.1)).add_const (2 * a p.1)).mul (d'.pow 2)) |>.congr_deriv ?_)
    simp only [Pi.add_apply, Pi.pow_apply]; push_cast; ring
  have t1 := hasDerivAt_x hs.dy.diff
  have t2 := hasDerivAt_x hs.dy.dy.diff
  have t3 := hasDerivAt_x hs.dy.dy.dy.diff
  rw [e1.self_of_nhds] at t1
  rw [e2.self_of_nhds] at t2
  rw [e3] at t3
  refine ((t3.div t1 h0).sub (((t2.div t1 h0).pow 2).const_mul (3 / 2))).congr_deriv ?_
  simp only [Pi.div_apply, Prod.mk.eta]; push_cast; field_simp; ring

/-- The Schwarzian derivative does not change under `Z ↦ εZ + k(t)`; so `V₊`, `U₊` and `V₋`, `-U₋` can be exchanged. -/
theorem Schw_affine {Z G : ℝ × ℝ → ℝ} {ε : ℝ} {k : ℝ → ℝ} {p : ℝ × ℝ} (hε : ε ≠ 0) (hs : Sm Z p) (hG : Sm G p)
    (h : ∀ᶠ q in 𝓝 p, G q = ε * Z q + k q.1) : Schw G p = Schw Z p := by
  have st : ∀ {F H : ℝ × ℝ → ℝ} {c : ℝ → ℝ}, Sm F p → Sm H p → (∀ᶠ q in 𝓝 p, H q = ε * F q + c q.1) →
      ∀ᶠ q in 𝓝 p, dy H q = ε * dy F q + 0 := fun {F H c} sF sH h => by
    filter_upwards [h.eventually_nhds, sF.ev, sH.ev] with q hq s1 s2
    have cc : ContinuousAt (fun r : ℝ => ((q.1, r) : ℝ × ℝ)) q.2 := by fun_prop
    have := (((hasDerivAt_y s1.diff).const_mul ε).add_const (c q.1)).congr_of_eventuallyEq (cc.eventually hq)
    rw [add_zero]; exact (hasDerivAt_y s2.diff).unique this
  have h1 := st hs hG h
  have h2 := st (c := fun _ => 0) hs.dy hG.dy h1
  have h3 := st (c := fun _ => 0) hs.dy.dy hG.dy.dy h2
  simp only [Schw, h1.self_of_nhds, h2.self_of_nhds, h3.self_of_nhds, add_zero, mul_div_mul_left _ _ hε]

/-- **`Ω = ({Z₂, T} - {Z₁, T}) / 2`.** -/
theorem Family.Om_eq {D B f A : ℝ} {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ} {T t : ℝ} (F : Family D B f A I Vp Vm) (hT : T ∈ I)
    (ht : t ∈ Ioo 0 T) : MM Vp Vm (t, T) = (Schw Vm (t, T) - Schw Vp (t, T)) / 2 := by
  have sp := F.bp.sm T hT t ht
  have sm := F.bm.sm T hT t ht
  have q1 := F.qp_pos hT ht
  have q2 := F.qm_pos hT ht
  have dp : HasDerivAt (fun r => Vp (t, r)) (dy Vp (t, T)) T := hasDerivAt_y sp.diff
  have dm : HasDerivAt (fun r => Vm (t, r)) (dy Vm (t, T)) T := hasDerivAt_y sm.diff
  have ep : HasDerivAt (fun r => dy Vp (t, r)) (dy (dy Vp) (t, T)) T := hasDerivAt_y sp.dy.diff
  have em : HasDerivAt (fun r => dy Vm (t, r)) (dy (dy Vm) (t, T)) T := hasDerivAt_y sm.dy.diff
  have gp : HasDerivAt (fun r => dy (dy Vp) (t, r)) (dy (dy (dy Vp)) (t, T)) T := hasDerivAt_y sp.dy.dy.diff
  have gm : HasDerivAt (fun r => dy (dy Vm) (t, r)) (dy (dy (dy Vm)) (t, T)) T := hasDerivAt_y sm.dy.dy.diff
  have hS : Vp (t, T) + Vm (t, T) ≠ 0 := (add_pos (F.bp.pos T hT t ht) (F.bm.pos T hT t ht)).ne'
  have n1 : dy Vp (t, T) ≠ 0 := by linarith
  have n2 : dy Vm (t, T) ≠ 0 := by linarith
  have w : ∀ r ∈ I, t ∈ Ioo 0 r → W Vp Vm (t, r) = (dy (dy Vm) (t, r) / dy Vm (t, r) - dy (dy Vp) (t, r) / dy Vp (t, r)) / 2 +
      (dy Vp (t, r) - dy Vm (t, r)) / (Vp (t, r) + Vm (t, r)) := fun r hr hs => by
    have k1 : dy (YY Vp Vm) (t, r) = (dy (dy Vm) (t, r) / dy Vm (t, r) - dy (dy Vp) (t, r) / dy Vp (t, r)) / 2 := by
      have ep : HasDerivAt (fun r => dy Vp (t, r)) (dy (dy Vp) (t, r)) r := hasDerivAt_y (F.bp.sm r hr t hs).dy.diff
      have em : HasDerivAt (fun r => dy Vm (t, r)) (dy (dy Vm) (t, r)) r := hasDerivAt_y (F.bm.sm r hr t hs).dy.diff
      refine (hasDerivAt_y (F.smY hr hs).diff).unique
        ((((em.neg.log (F.qm_pos hr hs).ne').sub (ep.neg.log (F.qp_pos hr hs).ne')).div_const 2).congr_deriv ?_)
      simp only [Pi.neg_apply, neg_div_neg_eq]
    rw [← k1]; rfl
  have k2 : dy (lK Vp Vm) (t, T) = (dy (dy Vp) (t, T) / dy Vp (t, T) + dy (dy Vm) (t, T) / dy Vm (t, T)) / 2 -
      (dy Vp (t, T) + dy Vm (t, T)) / (Vp (t, T) + Vm (t, T)) := by
    have hh0 : (Vp (t, T) + Vm (t, T)) / 2 ≠ 0 := div_ne_zero hS two_ne_zero
    refine (hasDerivAt_y (F.smK hT ht).diff).unique
      ((((ep.neg.log q1.ne').add (em.neg.log q2.ne')).div_const 2).sub
        (((dp.add dm).div_const 2).log hh0) |>.congr_deriv ?_)
    simp only [Pi.neg_apply, neg_div_neg_eq, Pi.add_apply]
    field_simp
  have hc : ContinuousAt (fun r : ℝ => ((t, r) : ℝ × ℝ)) T := by fun_prop
  have k3 := (hasDerivAt_y (F.smW hT ht).diff).unique
    (((((gm.div em n2).sub (gp.div ep n1)).div_const 2).add ((ep.sub em).div (dp.add dm) hS)).congr_of_eventuallyEq
      ((hc.eventually (F.bp.ev_mem hT ht)).mono fun r hr => w r hr.1 hr.2))
  simp only [MM, Schw]
  rw [k3, k2, w T hT ht]
  simp only [Pi.add_apply, Pi.sub_apply]
  field_simp
  ring

/-! ### The origin of the identity (Xi) -/

section shear

variable {D B f A τ : ℝ} {P : ℝ → ℝ × ℝ}

/-- `(1/2) exp(-Mξ²) y² + ξ⁴ κ₃(Mξ²)`. -/
noncomputable def pot (M : ℝ) (ξ y : ℝ) : ℝ := Real.exp (-(M * ξ ^ 2)) / 2 * y ^ 2 + ξ ^ 4 * k3 (M * ξ ^ 2)

/-- Its differential is `exp(-ζ) (y dy - Q₁ dξ)`, `Q₁ = ξ (M y² - ξ²)`. -/
theorem d_pot (M : ℝ) {ξ y : ℝ → ℝ} {ξ' y' t : ℝ} (hξ : HasDerivAt ξ ξ' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => pot M (ξ t) (y t))
      (Real.exp (-(M * ξ t ^ 2)) * (y t * y' - ξ t * (M * y t ^ 2 - ξ t ^ 2) * ξ')) t := by
  have dz : HasDerivAt (fun t => M * ξ t ^ 2) _ t := (hξ.pow 2).const_mul M
  have dk : HasDerivAt (fun t => k3 (M * ξ t ^ 2)) _ t := (k3_der _).comp t dz
  have dE : HasDerivAt (fun t => Real.exp (-(M * ξ t ^ 2))) _ t := dz.neg.exp
  refine (((dE.div_const 2).mul (hy.pow 2)).add ((hξ.pow 4).mul dk)).congr_deriv ?_
  have r := k5_eq (M * ξ t ^ 2)
  simp only [Pi.pow_apply]
  push_cast
  linear_combination (-2 * ξ t ^ 3 * ξ') * r

/-- The integral along a ray from the origin of `∂_y (exp(-ζ) Q₂) = exp(-ζ) (a + d̃ ξ² + 3 f̃ y²)`. -/
theorem ray_int (M a c g ξ y : ℝ) : ∫ s in (0 : ℝ)..1, s * (Real.exp (-(M * (s * ξ) ^ 2)) *
    (a + c * (s * ξ) ^ 2 + 3 * g * (s * y) ^ 2)) =
      ((c + a * M) * ξ ^ 2 + 3 * g * y ^ 2) * k3 (M * ξ ^ 2) + a / 2 * Real.exp (-(M * ξ ^ 2)) := by
  set z := M * ξ ^ 2 with hz
  have d : ∀ s : ℝ, HasDerivAt (fun s : ℝ => a / 2 * (s ^ 2 * Real.exp (-z * s ^ 2)))
      (a * s * Real.exp (-z * s ^ 2) - a * z * (s ^ 3 * Real.exp (-z * s ^ 2))) s := fun s => by
    have h2 := hasDerivAt_pow 2 s
    refine ((h2.mul ((h2.const_mul (-z)).exp)).const_mul (a / 2)).congr_deriv ?_
    push_cast; ring
  have c1 : Continuous fun s : ℝ => a * s * Real.exp (-z * s ^ 2) - a * z * (s ^ 3 * Real.exp (-z * s ^ 2)) := by fun_prop
  have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (c1.intervalIntegrable 0 1)
  have c3 : Continuous fun s : ℝ => ((c + a * M) * ξ ^ 2 + 3 * g * y ^ 2) * (s ^ 3 * Real.exp (-z * s ^ 2)) := by fun_prop
  have e2 : ∫ s in (0 : ℝ)..1, s * (Real.exp (-(M * (s * ξ) ^ 2)) * (a + c * (s * ξ) ^ 2 + 3 * g * (s * y) ^ 2)) =
      ∫ s in (0 : ℝ)..1, ((a * s * Real.exp (-z * s ^ 2) - a * z * (s ^ 3 * Real.exp (-z * s ^ 2))) +
        ((c + a * M) * ξ ^ 2 + 3 * g * y ^ 2) * (s ^ 3 * Real.exp (-z * s ^ 2))) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [show -(M * (s * ξ) ^ 2) = -z * s ^ 2 by rw [hz]; ring, hz]; ring
  rw [e2, intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c3.intervalIntegrable _ _), e1,
    intervalIntegral.integral_const_mul]
  simp only [k3]
  norm_num
  ring

/-- On a periodic orbit `q ∮ exp(-ζ) ẏ² dτ = ∮ exp(-ζ) Q₂ dξ`, and this equals the integral of `Θ = y ξ̇ - ξ ẏ` times
the integral along the ray from the origin of `∂_y (exp(-ζ) Q₂)`. -/
theorem Per.shear_origin (h : Per D B f A P τ) (q : ℝ) :
    let M := -B + 2 * D * q - 3 * q ^ 2
    let c := -D + 3 * q
    let g := -(-B * q + D * q ^ 2 - q ^ 3 - f)
    let ξ := fun t => (P t).1 + q * (P t).2
    let y' := fun t => gg D B f A (P t).1 (P t).2
    q * ∫ t in (0 : ℝ)..τ, Real.exp (-(M * ξ t ^ 2)) * y' t ^ 2 =
      ∫ t in (0 : ℝ)..τ, Real.exp (-(M * ξ t ^ 2)) * ((P t).2 * (2 * A + c * ξ t ^ 2 + g * (P t).2 ^ 2)) * ((P t).2 + q * y' t) ∧
    q * ∫ t in (0 : ℝ)..τ, Real.exp (-(M * ξ t ^ 2)) * y' t ^ 2 =
      ∫ t in (0 : ℝ)..τ, ((P t).2 * ((P t).2 + q * y' t) - ξ t * y' t) * ∫ s in (0 : ℝ)..1,
        s * (Real.exp (-(M * (s * ξ t) ^ 2)) * (2 * A + c * (s * ξ t) ^ 2 + 3 * g * (s * (P t).2) ^ 2)) := by
  intro M c g ξ y'
  have cx := h.cx
  have cy := h.cy
  have cξ : Continuous ξ := cx.add (cy.const_mul q)
  have cy' : Continuous y' := by simp only [y', gg]; fun_prop
  have ck : Continuous k3 := continuous_iff_continuousAt.2 fun z => (k3_der z).continuousAt
  have c1 : Continuous fun t => q * (Real.exp (-(M * ξ t ^ 2)) * y' t ^ 2) := by fun_prop
  have P1 : P τ = P 0 := by simpa using h.per 0
  constructor
  · have c2 : Continuous fun t => Real.exp (-(M * ξ t ^ 2)) * ((P t).2 * (2 * A + c * ξ t ^ 2 + g * (P t).2 ^ 2)) *
        ((P t).2 + q * y' t) := by fun_prop
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ) (f := fun t => pot M (ξ t) (P t).2)
      (f' := fun t => Real.exp (-(M * ξ t ^ 2)) * ((P t).2 * (2 * A + c * ξ t ^ 2 + g * (P t).2 ^ 2)) *
        ((P t).2 + q * y' t) - q * (Real.exp (-(M * ξ t ^ 2)) * y' t ^ 2))
      (fun t _ => (d_pot M ((h.dx t).add ((h.dy t).const_mul q)) (h.dy t)).congr_deriv (by
        simp only [ξ, y', M, c, g, gg, Pi.add_apply]; ring)) ((c2.sub c1).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at e
    simp only [ξ, P1, sub_self] at e ⊢
    linarith
  · have c3 : Continuous fun t => ((P t).2 * ((P t).2 + q * y' t) - ξ t * y' t) *
        (((c + 2 * A * M) * ξ t ^ 2 + 3 * g * (P t).2 ^ 2) * k3 (M * ξ t ^ 2) + 2 * A / 2 * Real.exp (-(M * ξ t ^ 2))) := by
      fun_prop
    simp only [ray_int]
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
      (f' := fun t => q * (Real.exp (-(M * ξ t ^ 2)) * y' t ^ 2) - ((P t).2 * ((P t).2 + q * y' t) - ξ t * y' t) *
        (((c + 2 * A * M) * ξ t ^ 2 + 3 * g * (P t).2 ^ 2) * k3 (M * ξ t ^ 2) + 2 * A / 2 * Real.exp (-(M * ξ t ^ 2))))
      (fun t _ => (h.dXi q t).congr_deriv (by simp only [ξ, y', M, c, g, Th]; ring)) ((c1.sub c3).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at e
    simp only [P1, sub_self] at e
    linarith

end shear

/-! ### The function `Ψ` -/

/-- `κ(ζ) = ∫₀¹ (1 - v) exp(vζ) dv`. -/
noncomputable def kap0 (ζ : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, (1 - v) * Real.exp (v * ζ)

lemma kap0_sq (ζ : ℝ) : ζ ^ 2 * kap0 ζ = Real.exp ζ - 1 - ζ := by
  have d : ∀ v : ℝ, HasDerivAt (fun v : ℝ => (ζ * (1 - v) + 1) * Real.exp (v * ζ))
      (ζ ^ 2 * ((1 - v) * Real.exp (v * ζ))) v := fun v => by
    refine (((((hasDerivAt_id v).const_sub 1).const_mul ζ).add_const 1).mul
      (((hasDerivAt_id v).mul_const ζ).exp)).congr_deriv ?_
    simp only [id]; ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun v _ => d v)
    ((by fun_prop : Continuous fun v : ℝ => ζ ^ 2 * ((1 - v) * Real.exp (v * ζ))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at e
  rw [kap0, e]; simp; ring

/-- The energy `exp(-ex²) y² + ∫₀ˣ 2v³ exp(-ev²) dv`. -/
noncomputable def Eng (e x y : ℝ) : ℝ := Real.exp (-e * x ^ 2) * y ^ 2 + ∫ v in (0 : ℝ)..x, 2 * v ^ 3 * Real.exp (-e * v ^ 2)

lemma Eng_int (e x : ℝ) : ∫ v in (0 : ℝ)..x, 2 * v ^ 3 * Real.exp (-e * v ^ 2) =
    kap0 (e * x ^ 2) * x ^ 4 * Real.exp (-e * x ^ 2) := by
  rcases eq_or_ne e 0 with rfl | he
  · have : kap0 0 = 1 / 2 := by
      simp only [kap0, mul_zero, Real.exp_zero, mul_one]
      rw [intervalIntegral.integral_sub (by simp) (by simp)]; simp; norm_num
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, this]
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  · have d : ∀ v : ℝ, HasDerivAt (fun v : ℝ => -((1 + e * v ^ 2) * Real.exp (-e * v ^ 2)))
        (e ^ 2 * (2 * v ^ 3 * Real.exp (-e * v ^ 2))) v := fun v => by
      have h2 := hasDerivAt_pow 2 v
      refine ((((h2.const_mul e).const_add 1).mul ((h2.const_mul (-e)).exp)).neg).congr_deriv ?_
      push_cast; ring
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun v _ => d v)
      ((by fun_prop : Continuous fun v : ℝ => e ^ 2 * (2 * v ^ 3 * Real.exp (-e * v ^ 2))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at i
    have k := kap0_sq (e * x ^ 2)
    have ex : Real.exp (e * x ^ 2) * Real.exp (-e * x ^ 2) = 1 := by rw [← Real.exp_add]; simp
    refine mul_left_cancel₀ (pow_ne_zero 2 he) ?_
    rw [i]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
    linear_combination (-Real.exp (-e * x ^ 2)) * k - ex

/-- The field `(κx, (1 + ζκ)y)`, `ζ = ex²`, generates dilations of the energy: its derivative of `Eng` is `2 Eng`. -/
theorem Eng_dilation (e x y : ℝ) : ∃ Ex Ey : ℝ, HasDerivAt (fun x => Eng e x y) Ex x ∧ HasDerivAt (Eng e x) Ey y ∧
    kap0 (e * x ^ 2) * x * Ex + (1 + e * x ^ 2 * kap0 (e * x ^ 2)) * y * Ey = 2 * Eng e x y := by
  have c : Continuous fun v : ℝ => 2 * v ^ 3 * Real.exp (-e * v ^ 2) := by fun_prop
  have d1 := ((((hasDerivAt_pow 2 x).const_mul (-e)).exp).mul_const (y ^ 2)).add
    (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x) (c.stronglyMeasurableAtFilter _ _) c.continuousAt)
  have d2 := ((hasDerivAt_pow 2 y).const_mul (Real.exp (-e * x ^ 2))).add_const
    (∫ v in (0 : ℝ)..x, 2 * v ^ 3 * Real.exp (-e * v ^ 2))
  refine ⟨_, _, d1, d2, ?_⟩
  rw [Eng, Eng_int]; push_cast; ring

/-- `Ψ` is the determinant of the field of system (S) and this field. -/
theorem Psi_det (a d e f x y : ℝ) :
    y * ((1 + e * x ^ 2 * kap0 (e * x ^ 2)) * y) - (a * y - x ^ 3 + d * x ^ 2 * y + e * x * y ^ 2 + f * y ^ 3) *
      (kap0 (e * x ^ 2) * x) =
    kap0 (e * x ^ 2) * (x ^ 4 - x * y * (a + d * x ^ 2 + f * y ^ 2)) + y ^ 2 := by ring

end Gasull3.Upper
