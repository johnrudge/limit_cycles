module

public import Gasull3.Upper.Link

/-!
# A Dulac-type test at a zero of `Δ`

`S` is the divergence of the planar field. If `n S G - Ġ` has a sign for some function `G(x, y)`, then
`G / ωⁿ` is monotone along the orbit, where `ω = q t / V³` measures the expansion transverse to the
orbit. This gives the sign of `H` at zeros of `Δ`, or excludes them (`n = 0`).
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper

/-- Divergence. -/
def Sd (D B f A x y : ℝ) : ℝ := 2 * A - D * x ^ 2 - 2 * B * x * y + 3 * f * y ^ 2

/-- What is needed of a test function `G` with partial derivatives `Gx`, `Gy` in `x > 0`. -/
structure Test (G Gx Gy : ℝ → ℝ → ℝ) (g₀ : ℝ → ℝ) : Prop where
  der : ∀ {ξ η : ℝ → ℝ} {t ξ' η' : ℝ}, HasDerivAt ξ ξ' t → HasDerivAt η η' t → 0 < ξ t →
    HasDerivAt (fun s => G (ξ s) (η s)) (Gx (ξ t) (η t) * ξ' + Gy (ξ t) (η t) * η') t
  cont : ∀ X > 0, ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) (X, 0)
  lim : ∀ y, Tendsto (fun p : ℝ × ℝ => G p.1 p.2) (𝓝[{p | 0 < p.1}] (0, y)) (𝓝 (g₀ y))
  even : ∀ y, g₀ (-y) = g₀ y

/-- `n S G - Ġ`. -/
def Nn (D B f A : ℝ) (n : ℕ) (G Gx Gy : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  n * Sd D B f A x y * G x y - (y * Gx x y + gg D B f A x y * Gy x y)

noncomputable def om (V : ℝ × ℝ → ℝ) (T t : ℝ) : ℝ := -dy V (t, T) * t / V (t, T) ^ 3

/-- `G / ωⁿ` along an arc. -/
noncomputable def Fa (ς : ℝ) (n : ℕ) (G : ℝ → ℝ → ℝ) (V : ℝ × ℝ → ℝ) (T t : ℝ) : ℝ :=
  G √(2 * t) (-ς * √(2 * t) / V (t, T)) / om V T t ^ n

section
variable {ς D B f A T : ℝ} {I : Set ℝ} {V R Z : ℝ × ℝ → ℝ} {n : ℕ} {G Gx Gy : ℝ → ℝ → ℝ} {g₀ : ℝ → ℝ}

lemma hasDerivAt_pow' {w : ℝ → ℝ} {l t : ℝ} (h : HasDerivAt w (w t * l) t) (n : ℕ) :
    HasDerivAt (fun s => w s ^ n) (n * w t ^ n * l) t := by
  refine (h.pow n).congr_deriv ?_
  cases n with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring

theorem Fa_der (hς : ς = 1 ∨ ς = -1) (b : Branch ς D B f A I V) (hT : T ∈ I) (hR : TipChart V R T)
    (hG : Test G Gx Gy g₀) {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 < om V T t ∧
    HasDerivAt (Fa ς n G V T) (ς * (Nn D B f A n G Gx Gy √(2 * t) (-ς * √(2 * t) / V (t, T)) *
      (V (t, T) / (2 * t * om V T t ^ n)))) t := by
  have t0 := ht.1
  have ht0 : 0 < 2 * t := by linarith
  have hx : 0 < √(2 * t) := Real.sqrt_pos.2 ht0
  have hq := b.q_pos hT hR t ht
  have hv := b.pos T hT t ht
  have w0 : 0 < om V T t := div_pos (mul_pos hq t0) (pow_pos hv 3)
  refine ⟨w0, ?_⟩
  have d1 : HasDerivAt (fun s => √(2 * s)) (1 / √(2 * t)) t := by
    refine (((hasDerivAt_id t).const_mul 2).sqrt ht0.ne').congr_deriv ?_
    simp only [id]; field_simp
  have dV := b.ode' hT ht
  have dq := b.dq hT ht
  have hς2 : ς ^ 2 = 1 := by rcases hς with h | h <;> rw [h] <;> norm_num
  have e : t = √(2 * t) ^ 2 / 2 := by rw [Real.sq_sqrt ht0.le]; ring
  set x := √(2 * t) with hxd
  set v := V (t, T) with hvd
  set y := -ς * x / v with hy
  have ex : 1 / x = -ς * v / (2 * t) * y := by
    rw [hy, show 2 * t = x ^ 2 by linarith]; field_simp; linear_combination -hς2
  have dyy : HasDerivAt (fun s => -ς * √(2 * s) / V (s, T)) (-ς * v / (2 * t) * gg D B f A x y) t := by
    refine ((d1.const_mul (-ς)).div dV hv.ne').congr_deriv ?_
    simp only [← hxd, ← hvd]
    rw [hy, show 2 * t = x ^ 2 by linarith]
    simp only [gg, bet, LL]
    rw [show B + 1 / (2 * t) = B + 1 / x ^ 2 by rw [show 2 * t = x ^ 2 by linarith],
      show D - A / t = D - 2 * A / x ^ 2 by rw [e]; field_simp]
    rcases hς with h | h <;> rw [h] <;> field_simp <;> ring
  have dw : HasDerivAt (om V T) (om V T t * (-ς * v / (2 * t) * Sd D B f A x y)) t := by
    refine ((dq.mul (hasDerivAt_id t)).div (dV.pow 3) (pow_ne_zero 3 hv.ne')).congr_deriv ?_
    simp only [om, id, ← hvd, Pi.mul_apply, Pi.pow_apply]
    rw [hy, show 2 * t = x ^ 2 by linarith]
    simp only [Sd, bet, LL]
    rw [show B + 1 / (2 * t) = B + 1 / x ^ 2 by rw [show 2 * t = x ^ 2 by linarith],
      show D - A / t = D - 2 * A / x ^ 2 by rw [e]; field_simp]
    have e' : t = x ^ 2 / 2 := e
    generalize dy V (t, T) = q
    rw [e']
    rcases hς with h | h <;> rw [h] <;> push_cast <;> field_simp <;> ring
  have dG := hG.der d1 dyy hx
  have wn : om V T t ^ n ≠ 0 := pow_ne_zero n w0.ne'
  refine (dG.div (hasDerivAt_pow' dw n) wn).congr_deriv ?_
  simp only [← hxd, ← hvd, ← hy, Nn]
  rw [ex]
  field_simp
  ring

theorem Fa_tip (b : Branch ς D B f A I V) (hT : T ∈ I) (hR : TipChart V R T) (hG : Test G Gx Gy g₀) :
    Tendsto (Fa ς n G V T) (𝓝[<] T) (𝓝 (G √(2 * T) 0 / (T / (2 * R (0, T) ^ 2)) ^ n)) := by
  have T0 := b.I_pos T hT
  have r0 := hR.2.1
  have lt := tendsto_line T
  have lR := hR.1.line
  have lK := hR.1.KK.line
  have K0 : KK R (0, T) = R (0, T) := by simp [KK]
  rw [K0] at lK
  have ls : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lT : Tendsto (fun s : ℝ => T - s ^ 2) (𝓝[>] 0) (𝓝 T) := by
    simpa using tendsto_const_nhds (x := T) |>.sub (ls.pow 2)
  have lx : Tendsto (fun s : ℝ => √(2 * (T - s ^ 2))) (𝓝[>] 0) (𝓝 √(2 * T)) :=
    (Real.continuous_sqrt.tendsto _).comp (lT.const_mul 2)
  have lw : Tendsto (fun s => KK R (s, T) * (T - s ^ 2) / (2 * R (s, T) ^ 3)) (𝓝[>] 0)
      (𝓝 (T / (2 * R (0, T) ^ 2))) := by
    have := (lK.mul lT).div ((lR.pow 3).const_mul 2) (by positivity)
    refine this.trans (le_of_eq ?_)
    congr 1; field_simp
  have ly : Tendsto (fun s => -ς * √(2 * (T - s ^ 2)) * s / R (s, T)) (𝓝[>] 0) (𝓝 0) := by
    have := ((lx.const_mul (-ς)).mul ls).div lR r0.ne'
    rw [mul_zero, zero_div] at this
    exact this
  have lG := (hG.cont √(2 * T) (Real.sqrt_pos.2 (by linarith))).tendsto.comp (lx.prodMk_nhds ly)
  refine tend_tip ((lG.div (lw.pow n) (by positivity)).congr' ?_)
  filter_upwards [lt.eventually hR.2.2, lt.eventually (b.q_tip hT hR), self_mem_nhdsWithin,
    lR.eventually (lt_mem_nhds r0)] with s h1 h2 hs h3
  have hs : 0 < s := hs
  have h2 := h2 hs
  have h1 := h1 hs
  simp only [Fa, om, Function.comp_apply, Pi.div_apply]
  rw [h1, h2]
  congr 2
  · field_simp
  · field_simp

theorem Fa_zero (b : Branch ς D B f A I V) (hT : T ∈ I) (hR : TipChart V R T) (hZ : ZeroChart V Z T)
    (hG : Test G Gx Gy g₀) :
    Tendsto (Fa ς n G V T) (𝓝[>] 0)
      (𝓝 (g₀ (-ς / Z (0, T)) / (-dy Z (0, T) / (2 * Z (0, T) ^ 3)) ^ n)) := by
  have z0 := hZ.2.1
  have a0 := b.dyZ_neg hT hR hZ
  have lt := tendsto_line T
  have lZ := hZ.1.line
  have lD := hZ.1.dy.line
  have ls : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lG : Tendsto (fun s => G s (-ς / Z (s, T))) (𝓝[>] 0) (𝓝 (g₀ (-ς / Z (0, T)))) := by
    refine (hG.lim (-ς / Z (0, T))).comp (tendsto_nhdsWithin_iff.2
      ⟨ls.prodMk_nhds (tendsto_const_nhds.div lZ z0.ne'), ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with s hs using hs
  have lw := (lD.neg.div ((lZ.pow 3).const_mul 2) (by positivity)).pow n
  have w0 : -dy Z (0, T) / (2 * Z (0, T) ^ 3) ≠ 0 := (div_pos (by linarith) (by positivity)).ne'
  refine tend_zero ((lG.div lw (pow_ne_zero n w0)).congr' ?_)
  filter_upwards [lt.eventually hZ.2.2, lt.eventually (b.q_zero hT hZ), self_mem_nhdsWithin,
    lZ.eventually (lt_mem_nhds z0)] with s h1 h2 hs h3
  have hs : 0 < s := hs
  have h2 := h2 hs
  have h1 := h1 hs
  simp only [Fa, om, Pi.div_apply]
  rw [h1, h2, mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq hs.le]
  congr 2
  · field_simp
  · field_simp

end

/-- Limits of a decreasing function, strict because it decreases strictly near `0`. -/
lemma lim_lt {F F' : ℝ → ℝ} {T ρ l₀ l₁ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt F (F' t) t) (h1 : ∀ t ∈ Ioo 0 T, F' t ≤ 0)
    (h2 : ∀ t ∈ Ioo 0 T, t < ρ → F' t < 0) (a0 : Tendsto F (𝓝[>] 0) (𝓝 l₀))
    (a1 : Tendsto F (𝓝[<] T) (𝓝 l₁)) : l₁ < l₀ := by
  have cF : ContinuousOn F (Ioo 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have an : AntitoneOn F (Ioo 0 T) := antitoneOn_of_deriv_nonpos (convex_Ioo _ _) cF
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact h1 t (interior_subset ht))
  set m := min T ρ
  have m0 : 0 < m := lt_min hT hρ
  have sa : StrictAntiOn F (Ioo 0 m) := strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (cF.mono (Ioo_subset_Ioo_right (min_le_left _ _))) fun t ht => by
      have ht := interior_subset ht
      have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      rw [(hd t ht').deriv]; exact h2 t ht' (ht.2.trans_le (min_le_right _ _))
  have m1 : m / 3 ∈ Ioo 0 m := ⟨by linarith, by linarith⟩
  have m2 : m / 2 ∈ Ioo 0 m := ⟨by linarith, by linarith⟩
  have mT : ∀ {t}, t ∈ Ioo 0 m → t ∈ Ioo 0 T := fun ht => ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have k1 : l₁ ≤ F (m / 2) := le_of_tendsto a1 (by
    filter_upwards [Ioo_mem_nhdsLT (mT m2).2] with t ht
    exact an (mT m2) ⟨(mT m2).1.trans ht.1, ht.2⟩ ht.1.le)
  have k2 : F (m / 3) ≤ l₀ := ge_of_tendsto a0 (by
    filter_upwards [Ioo_mem_nhdsGT m1.1] with t ht
    exact an ⟨ht.1, ht.2.trans (mT m1).2⟩ (mT m1) ht.2.le)
  linarith [sa m1 m2 (by linarith)]

/-- **The test.** At a zero of `Δ`, `ε = ±1` being the sign of `n S G - Ġ`. -/
theorem dulac {D B f A T ε : ℝ} (hT : T ∈ dom D B f A) (hz : Del D B f A T = 0) {n : ℕ}
    {G Gx Gy : ℝ → ℝ → ℝ} {g₀ : ℝ → ℝ} (hG : Test G Gx Gy g₀)
    (hN : ∀ x ∈ Ioo 0 √(2 * T), ∀ y ≠ 0, 0 ≤ ε * Nn D B f A n G Gx Gy x y)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hN1 : ∀ x ∈ Ioo 0 √(2 * T), x < ρ → ∀ y ≠ 0, 0 < ε * Nn D B f A n G Gx Gy x y) :
    ∃ g a b m : ℝ, 0 < a ∧ 0 < b ∧ 0 < m ∧ (a < b → HHH D B f A T < 0) ∧ (b < a → 0 < HHH D B f A T) ∧
      ε * (G √(2 * T) 0 / m ^ n) < ε * (g / a ^ n) ∧ ε * (g / b ^ n) < ε * (G √(2 * T) 0 / m ^ n) := by
  have F := family_dom (D := D) (B := B) (f := f) (A := A)
  obtain ⟨R, hRp, hRm⟩ := F.tip T hT
  obtain ⟨Zp, hp⟩ := F.zp T hT
  obtain ⟨Zm, hm⟩ := F.zm T hT
  have T0 := F.bp.I_pos T hT
  obtain ⟨u0, v0, _, _, e2⟩ := F.Y_zero_chart hT hp hm
  have hH : HHH D B f A T = (Real.log (-dy Zm (0, T)) - Real.log (-dy Zp (0, T))) / 2 :=
    e2.self_of_nhds.1
  have hZ : Zp (0, T) = Zm (0, T) := by
    have : Del D B f A T = √2 * Zp (0, T) - √2 * Zm (0, T) := by
      simp only [Del, DD, (PP_eq hp).self_of_nhds, (PP_eq hm).self_of_nhds]
    rw [hz] at this
    have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    have : √2 * (Zp (0, T) - Zm (0, T)) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left h2.ne']
  have zp := hp.2.1
  have rp := hRp.2.1
  have hx : ∀ t ∈ Ioo 0 T, √(2 * t) ∈ Ioo 0 √(2 * T) := fun t ht =>
    ⟨Real.sqrt_pos.2 (by linarith [ht.1]), Real.sqrt_lt_sqrt (by linarith [ht.1]) (by linarith [ht.2])⟩
  have hxρ : ∀ t ∈ Ioo 0 T, t < ρ ^ 2 / 2 → √(2 * t) < ρ := fun t _ h => by
    rw [Real.sqrt_lt' hρ]; linarith
  have tm := Fa_tip (n := n) F.bm hT hRm hG
  have tp := Fa_tip (n := n) F.bp hT hRp hG
  have zm' := Fa_zero (n := n) F.bm hT hRm hm hG
  have zp' := Fa_zero (n := n) F.bp hT hRp hp hG
  simp only [neg_zero] at tm
  rw [neg_neg, ← hZ] at zm'
  rw [neg_div, hG.even] at zp'
  have ypos : ∀ (ς : ℝ) (V : ℝ × ℝ → ℝ), ς ≠ 0 → (∀ t ∈ Ioo 0 T, 0 < V (t, T)) → ∀ t ∈ Ioo 0 T,
      -ς * √(2 * t) / V (t, T) ≠ 0 := fun ς V hς hV t ht =>
    div_ne_zero (mul_ne_zero (neg_ne_zero.2 hς) (hx t ht).1.ne') (hV t ht).ne'
  have ym := ypos (-1) _ (by norm_num) (F.bm.pos T hT)
  have yp := ypos 1 _ (by norm_num) (F.bp.pos T hT)
  have fac : ∀ (V : ℝ × ℝ → ℝ), (∀ t ∈ Ioo 0 T, 0 < V (t, T)) → ∀ t ∈ Ioo 0 T, 0 < om V T t →
      0 < V (t, T) / (2 * t * om V T t ^ n) := fun V hV t ht hw =>
    div_pos (hV t ht) (mul_pos (by linarith [ht.1]) (pow_pos hw n))
  refine ⟨g₀ (1 / Zp (0, T)), -dy Zm (0, T) / (2 * Zp (0, T) ^ 3), -dy Zp (0, T) / (2 * Zp (0, T) ^ 3),
    T / (2 * R (0, T) ^ 2), by positivity, by positivity, by positivity, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have := (div_lt_div_iff_of_pos_right (by positivity)).1 h
    rw [hH]; linarith [Real.log_lt_log v0 this]
  · have := (div_lt_div_iff_of_pos_right (by positivity)).1 h
    rw [hH]; linarith [Real.log_lt_log u0 this]
  · refine lim_lt T0 (ρ := ρ ^ 2 / 2) (by positivity) (fun t ht =>
      ((Fa_der (n := n) (Or.inr rfl) F.bm hT hRm hG ht).2).const_mul ε) (fun t ht => ?_) (fun t ht h => ?_)
      (zm'.const_mul ε) (tm.const_mul ε)
    · have k := mul_nonneg (hN _ (hx t ht) _ (ym t ht))
        (fac _ (F.bm.pos T hT) t ht (Fa_der (n := n) (Or.inr rfl) F.bm hT hRm hG ht).1).le
      linarith
    · have k := mul_pos (hN1 _ (hx t ht) (hxρ t ht h) _ (ym t ht))
        (fac _ (F.bm.pos T hT) t ht (Fa_der (n := n) (Or.inr rfl) F.bm hT hRm hG ht).1)
      linarith
  · have := lim_lt T0 (ρ := ρ ^ 2 / 2) (by positivity) (fun t ht =>
      ((Fa_der (n := n) (Or.inl rfl) F.bp hT hRp hG ht).2).const_mul (-ε)) (fun t ht => ?_)
      (fun t ht h => ?_) (zp'.const_mul (-ε)) (tp.const_mul (-ε))
    · linarith
    · have k := mul_nonneg (hN _ (hx t ht) _ (yp t ht))
        (fac _ (F.bp.pos T hT) t ht (Fa_der (n := n) (Or.inl rfl) F.bp hT hRp hG ht).1).le
      linarith
    · have k := mul_pos (hN1 _ (hx t ht) (hxρ t ht h) _ (yp t ht))
        (fac _ (F.bp.pos T hT) t ht (Fa_der (n := n) (Or.inl rfl) F.bp hT hRp hG ht).1)
      linarith

/-- **Excluding zeros of `Δ`** (`n = 0`): `G` is monotone along solutions. -/
theorem no_zero {D B f A T ε : ℝ} (hT : T ∈ dom D B f A) {G Gx Gy : ℝ → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (hG : Test G Gx Gy g₀)
    (hN : ∀ x ∈ Ioo 0 √(2 * T), ∀ y ≠ 0, 0 < ε * (y * Gx x y + gg D B f A x y * Gy x y)) :
    Del D B f A T ≠ 0 := by
  intro hz
  have k : ∀ x ∈ Ioo 0 √(2 * T), ∀ y ≠ 0, 0 < -ε * Nn D B f A 0 G Gx Gy x y := fun x hx y hy => by
    have := hN x hx y hy
    simp only [Nn, Nat.cast_zero, zero_mul, zero_sub]; linarith
  obtain ⟨g, a, b, m, _, _, _, _, _, h1, h2⟩ :=
    dulac hT hz (n := 0) hG (fun x hx y hy => (k x hx y hy).le) one_pos fun x hx _ y hy => k x hx y hy
  simp only [pow_zero, div_one] at h1 h2
  linarith

/-- `H < 0` at zeros of `Δ`. -/
theorem H_neg {D B f A T : ℝ} (hT : T ∈ dom D B f A) (hz : Del D B f A T = 0) {n : ℕ} (hn : n ≠ 0)
    {G Gx Gy : ℝ → ℝ → ℝ} {g₀ : ℝ → ℝ} (hG : Test G Gx Gy g₀) (hG0 : 0 < G √(2 * T) 0)
    (hN : ∀ x ∈ Ioo 0 √(2 * T), ∀ y ≠ 0, 0 ≤ Nn D B f A n G Gx Gy x y) {ρ : ℝ} (hρ : 0 < ρ)
    (hN1 : ∀ x ∈ Ioo 0 √(2 * T), x < ρ → ∀ y ≠ 0, 0 < Nn D B f A n G Gx Gy x y) :
    HHH D B f A T < 0 := by
  obtain ⟨g, a, b, m, a0, b0, m0, h3, _, h1, h2⟩ := dulac (ε := 1) hT hz hG
    (fun x hx y hy => by rw [one_mul]; exact hN x hx y hy) hρ
    (fun x hx h y hy => by rw [one_mul]; exact hN1 x hx h y hy)
  rw [one_mul, one_mul] at h1 h2
  have g0 : 0 < g := by
    have := (div_pos hG0 (pow_pos m0 n)).trans h1
    exact (div_pos_iff_of_pos_right (pow_pos a0 n)).1 this
  have := (div_lt_div_iff_of_pos_left g0 (pow_pos b0 n) (pow_pos a0 n)).1 (h2.trans h1)
  exact h3 ((pow_lt_pow_iff_left₀ a0.le b0.le hn).1 this)

/-- `H > 0` at zeros of `Δ`. -/
theorem H_pos {D B f A T : ℝ} (hT : T ∈ dom D B f A) (hz : Del D B f A T = 0) {n : ℕ} (hn : n ≠ 0)
    {G Gx Gy : ℝ → ℝ → ℝ} {g₀ : ℝ → ℝ} (hG : Test G Gx Gy g₀) (hG0 : 0 < G √(2 * T) 0)
    (hN : ∀ x ∈ Ioo 0 √(2 * T), ∀ y ≠ 0, Nn D B f A n G Gx Gy x y ≤ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hN1 : ∀ x ∈ Ioo 0 √(2 * T), x < ρ → ∀ y ≠ 0, Nn D B f A n G Gx Gy x y < 0) :
    0 < HHH D B f A T := by
  obtain ⟨g, a, b, m, a0, b0, m0, _, h3, h1, h2⟩ := dulac (ε := -1) hT hz hG
    (fun x hx y hy => by linarith [hN x hx y hy]) hρ
    (fun x hx h y hy => by linarith [hN1 x hx h y hy])
  have g0 : 0 < g := by
    have : 0 < g / b ^ n := by linarith [div_pos hG0 (pow_pos m0 n)]
    exact (div_pos_iff_of_pos_right (pow_pos b0 n)).1 this
  have := (div_lt_div_iff_of_pos_left g0 (pow_pos a0 n) (pow_pos b0 n)).1 (by linarith)
  exact h3 ((pow_lt_pow_iff_left₀ b0.le a0.le hn).1 this)

/-- If `H` has one strict sign at all zeros of `Δ`, there is at most one limit cycle. -/
theorem le_one_of_sign {D B f A : ℝ} (h : (∀ T ∈ dom D B f A, Del D B f A T = 0 → HHH D B f A T < 0) ∨
    ∀ T ∈ dom D B f A, Del D B f A T = 0 → 0 < HHH D B f A T) :
    {O | IsLimitCycle (fld D B f A) O}.encard ≤ 1 := by
  refine (limitCycles_le D B f A).trans (encard_le_one_iff_subsingleton.2 ?_)
  have F := family_dom (D := D) (B := B) (f := f) (A := A)
  have hd : ∀ T ∈ dom D B f A, ∃ m > 0, HasDerivAt (Del D B f A) (m * HHH D B f A T) T := F.D_der
  have hc : ∀ T ∈ dom D B f A, ContinuousAt (Del D B f A) T := fun T hT => by
    obtain ⟨m, _, k⟩ := hd T hT; exact k.continuousAt
  have key : ∀ x y, x ∈ dom D B f A → y ∈ dom D B f A → Del D B f A x = 0 → Del D B f A y = 0 →
      ¬ x < y := by
    intro x y hx hy zx zy hxy
    rcases h with h | h
    · have := neg_after F.ord hc (fun T hT hz => by
        obtain ⟨m, hm, k⟩ := hd T hT
        exact ⟨_, mul_neg_of_pos_of_neg hm (h T hT hz), k⟩) hx hy hxy zx.le
      linarith
    · have := neg_after (H := fun T => -Del D B f A T) F.ord (fun T hT => (hc T hT).neg)
        (fun T hT hz => by
          obtain ⟨m, hm, k⟩ := hd T hT
          exact ⟨_, neg_lt_zero.2 (mul_pos hm (h T hT (neg_eq_zero.1 hz))), k.neg⟩) hx hy hxy
        (by simp only [zx, neg_zero, le_refl])
      linarith
  intro x hx y hy
  exact le_antisymm (not_lt.1 (key y x hy.1 hx.1 hy.2.1 hx.2.1)) (not_lt.1 (key x y hx.1 hy.1 hx.2.1 hy.2.1))

/-- If `Δ` has no zero there is no limit cycle. -/
theorem no_cycle_of {D B f A : ℝ} (h : ∀ T ∈ dom D B f A, Del D B f A T ≠ 0) :
    {O | IsLimitCycle (fld D B f A) O}.encard ≤ 1 :=
  le_one_of_sign (Or.inl fun T hT hz => absurd hz (h T hT))

end Gasull3.Upper
