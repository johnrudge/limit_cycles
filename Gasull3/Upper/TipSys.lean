module

public import Mathlib

/-!
# Asymptotics at the tip for `h' = h (h² + 3c² + E)`, `c' = c (3h² + c² + E) + g`, `λ' = -h² λ`

`λ = K^{-1/2}`. All limits follow from `h → ∞`, `c → 0`, `h λ → 1` by l'Hôpital's rule.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

structure TipSys (T : ℝ) (h c l E g : ℝ → ℝ) (E₀ g₀ : ℝ) : Prop where
  ev : ∀ᶠ t in 𝓝[<] T, 0 < h t ∧ 0 < l t ∧ HasDerivAt h (h t * (h t ^ 2 + 3 * c t ^ 2 + E t)) t ∧
    HasDerivAt c (c t * (3 * h t ^ 2 + c t ^ 2 + E t) + g t) t ∧ HasDerivAt l (-(h t ^ 2 * l t)) t
  c0 : Tendsto c (𝓝[<] T) (𝓝 0)
  l0 : Tendsto l (𝓝[<] T) (𝓝 0)
  hl : Tendsto (fun t => h t * l t) (𝓝[<] T) (𝓝 1)
  E0 : Tendsto E (𝓝[<] T) (𝓝 E₀)
  g0 : Tendsto g (𝓝[<] T) (𝓝 g₀)

/-- l'Hôpital with denominator a power of `l`. -/
theorem lhop {T : ℝ} {h l F F' : ℝ → ℝ} {L : ℝ} (n : ℕ) (hn : n ≠ 0)
    (ev : ∀ᶠ t in 𝓝[<] T, 0 < h t ∧ 0 < l t ∧ HasDerivAt l (-(h t ^ 2 * l t)) t)
    (l0 : Tendsto l (𝓝[<] T) (𝓝 0)) (hF : ∀ᶠ t in 𝓝[<] T, HasDerivAt F (F' t) t)
    (F0 : Tendsto F (𝓝[<] T) (𝓝 0))
    (hL : Tendsto (fun t => F' t / (-(n * h t ^ 2 * l t ^ n))) (𝓝[<] T) (𝓝 L)) :
    Tendsto (fun t => F t / l t ^ n) (𝓝[<] T) (𝓝 L) := by
  refine HasDerivAt.lhopital_zero_nhdsLT (f' := F') (g' := fun t => -(n * h t ^ 2 * l t ^ n)) hF ?_ ?_ F0 ?_ hL
  · filter_upwards [ev] with t ⟨h1, h2, h3⟩
    refine (h3.pow n).congr_deriv ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [pow_succ]; ring
  · filter_upwards [ev] with t ⟨h1, h2, h3⟩
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have : 0 < n * h t ^ 2 * l t ^ n := by positivity
    linarith
  · simpa [hn] using l0.pow n

/-- l'Hôpital `∞/∞` against `1 / l`. -/
theorem lhop_top {T : ℝ} {h l F F' : ℝ → ℝ} {L : ℝ}
    (ev : ∀ᶠ t in 𝓝[<] T, 0 < h t ∧ 0 < l t ∧ HasDerivAt l (-(h t ^ 2 * l t)) t)
    (l0 : Tendsto l (𝓝[<] T) (𝓝 0)) (hF : ∀ᶠ t in 𝓝[<] T, HasDerivAt F (F' t) t)
    (hL : Tendsto (fun t => F' t / (h t ^ 2 / l t)) (𝓝[<] T) (𝓝 L)) :
    Tendsto (fun t => F t * l t) (𝓝[<] T) (𝓝 L) := by
  -- one-sided statement
  have one : ∀ {F F' : ℝ → ℝ} {L : ℝ}, (∀ᶠ t in 𝓝[<] T, HasDerivAt F (F' t) t) →
      Tendsto (fun t => F' t / (h t ^ 2 / l t)) (𝓝[<] T) (𝓝 L) →
      ∀ M, M < L → ∀ᶠ t in 𝓝[<] T, M < F t * l t := by
    intro F F' L hF hL M hM
    obtain ⟨M', hM1, hM2⟩ := exists_between hM
    have good := (hF.and ev).and (hL.eventually (lt_mem_nhds hM2))
    obtain ⟨u, hu, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (sub_one_lt T)).1 good
    have hu : u < T := hu
    have dd : ∀ t ∈ Ioo u T, HasDerivAt (fun t => F t - M' * (l t)⁻¹)
        (F' t - M' * (h t ^ 2 / l t)) t := fun t ht => by
      obtain ⟨⟨a, b, c, d⟩, _⟩ := hs ht
      refine (a.sub ((d.inv c.ne').const_mul M')).congr_deriv ?_
      have := c.ne'
      field_simp
    have mono : MonotoneOn (fun t => F t - M' * (l t)⁻¹) (Ioo u T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo u T)
        (fun t ht => (dd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (dd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      have ht := interior_subset ht
      rw [(dd t ht).deriv]
      obtain ⟨⟨a, b, c, d⟩, e⟩ := hs ht
      have e : M' < F' t / (h t ^ 2 / l t) := e
      rw [lt_div_iff₀ (by positivity)] at e
      linarith
    set v := (u + T) / 2
    have hv : v ∈ Ioo u T := ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩
    set C := F v - M' * (l v)⁻¹
    have lim : Tendsto (fun t => C * l t + M') (𝓝[<] T) (𝓝 M') := by
      simpa using (l0.const_mul C).add_const M'
    filter_upwards [lim.eventually (lt_mem_nhds hM1), Ioo_mem_nhdsLT hv.2] with t h1 h2
    have ht : t ∈ Ioo u T := ⟨hv.1.trans h2.1, h2.2⟩
    have h3 : C ≤ F t - M' * (l t)⁻¹ := mono hv ht h2.1.le
    have hl := (hs ht).1.2.2.1
    have h4 := mul_le_mul_of_nonneg_right h3 hl.le
    have e : (F t - M' * (l t)⁻¹) * l t = F t * l t - M' := by have := hl.ne'; field_simp
    linarith
  refine tendsto_order.2 ⟨one hF hL, fun M hM => ?_⟩
  have := one (F := fun t => -F t) (F' := fun t => -F' t) (L := -L) (hF.mono fun t h => h.neg)
    (by simpa [neg_div] using hL.neg) (-M) (by linarith)
  filter_upwards [this] with t ht
  linarith

namespace TipSys
variable {T : ℝ} {h c l E g : ℝ → ℝ} {E₀ g₀ : ℝ}

theorem ev' (S : TipSys T h c l E g E₀ g₀) :
    ∀ᶠ t in 𝓝[<] T, 0 < h t ∧ 0 < l t ∧ HasDerivAt l (-(h t ^ 2 * l t)) t :=
  S.ev.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- `c ∼ -g(T) λ² / 5`. -/
theorem c_lim (S : TipSys T h c l E g E₀ g₀) :
    Tendsto (fun t => c t / l t ^ 2) (𝓝[<] T) (𝓝 (-g₀ / 5)) := by
  have key := lhop (F := fun t => c t * l t ^ 3) (F' := fun t => l t ^ 3 * (c t * (c t ^ 2 + E t) + g t))
    (L := -g₀ / 5) 5 (by norm_num) S.ev' S.l0
    (S.ev.mono fun t ⟨_, _, _, hc, hl⟩ => (hc.mul (hl.pow 3)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring))
    (by simpa using S.c0.mul (S.l0.pow 3)) ?_
  · refine key.congr' ?_
    filter_upwards [S.ev] with t ⟨_, hl, _⟩
    have := hl.ne'; field_simp
  · have h1 := ((S.c0.mul ((S.c0.pow 2).add S.E0)).add S.g0).neg.div ((S.hl.pow 2).const_mul 5) (by norm_num)
    simp only [zero_mul, zero_add, one_pow, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [S.ev] with t ⟨hh, hl, _⟩
    have := hl.ne'; have := hh.ne'
    simp only [Pi.div_apply]; push_cast; field_simp

/-- `c / h ∼ -g(T) λ³ / 5`. -/
theorem q_lim (S : TipSys T h c l E g E₀ g₀) :
    Tendsto (fun t => c t / h t / l t ^ 3) (𝓝[<] T) (𝓝 (-g₀ / 5)) := by
  have h1 := S.c_lim.div S.hl one_ne_zero
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [S.ev] with t ⟨hh, hl, _⟩
  have := hl.ne'; have := hh.ne'
  simp only [Pi.div_apply]; field_simp

/-- `Y ∼ -2 g(T) λ³ / 5`. -/
theorem Y_lim (S : TipSys T h c l E g E₀ g₀) {Y : ℝ → ℝ}
    (hY : ∀ᶠ t in 𝓝[<] T, HasDerivAt Y (-6 * (h t * c t)) t) (Y0 : Tendsto Y (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t => Y t / l t ^ 3) (𝓝[<] T) (𝓝 (2 * (-g₀ / 5))) := by
  refine lhop 3 (by norm_num) S.ev' S.l0 hY Y0 ((S.q_lim.const_mul 2).congr' ?_)
  filter_upwards [S.ev] with t ⟨hh, hl, _⟩
  have := hl.ne'; have := hh.ne'
  push_cast; field_simp; ring

/-- `h λ - 1 = o(λ)`. -/
theorem hl_lim (S : TipSys T h c l E g E₀ g₀) :
    Tendsto (fun t => (h t * l t - 1) / l t) (𝓝[<] T) (𝓝 0) := by
  have key := lhop (F := fun t => h t * l t - 1) (F' := fun t => h t * l t * (3 * c t ^ 2 + E t))
    (L := 0) 1 one_ne_zero S.ev' S.l0
    (S.ev.mono fun t ⟨_, _, hh, _, hl⟩ => ((hh.mul hl).sub_const 1).congr_deriv (by ring))
    (by simpa using S.hl.sub_const 1) ?_
  · simpa using key
  · have h1 := ((((S.c0.pow 2).const_mul 3).add S.E0).mul S.l0).neg.div S.hl one_ne_zero
    simp only [mul_zero, neg_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [S.ev] with t ⟨hh, hl, _⟩
    have := hl.ne'; have := hh.ne'
    simp only [Pi.div_apply]; push_cast; field_simp

/-- Second order for constant coefficients: `c = -g λ²/5 + o(λ³)`. -/
theorem c_lim2 {e₀ : ℝ} (S : TipSys T h c l (fun _ => e₀) (fun _ => g₀) e₀ g₀) :
    Tendsto (fun t => (c t - -g₀ / 5 * l t ^ 2) / l t ^ 3) (𝓝[<] T) (𝓝 0) := by
  have key := lhop (F := fun t => c t * l t ^ 3 - -g₀ / 5 * l t ^ 5)
    (F' := fun t => l t ^ 3 * (c t * (c t ^ 2 + e₀) + g₀ * (1 - (h t * l t) ^ 2)))
    (L := 0) 6 (by norm_num) S.ev' S.l0
    (S.ev.mono fun t ⟨_, _, _, hc, hl⟩ => ((hc.mul (hl.pow 3)).sub ((hl.pow 5).const_mul (-g₀ / 5))).congr_deriv
      (by simp only [Pi.pow_apply]; push_cast; ring))
    (by simpa using (S.c0.mul (S.l0.pow 3)).sub ((S.l0.pow 5).const_mul (-g₀ / 5))) ?_
  · refine key.congr' ?_
    filter_upwards [S.ev] with t ⟨_, hl, _⟩
    have := hl.ne'; field_simp
  · have c1 : Tendsto (fun t => c t / l t) (𝓝[<] T) (𝓝 0) := by
      have := S.c_lim.mul S.l0
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [S.ev] with t ⟨_, hl, _⟩
      have := hl.ne'; field_simp
    have h2 := (((c1.mul ((S.c0.pow 2).add_const e₀)).add ((S.hl_lim.mul (S.hl.add_const 1)).const_mul (-g₀))).neg.div
      ((S.hl.pow 2).const_mul 6) (by norm_num))
    simp only [zero_mul, mul_zero, add_zero, neg_zero, zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [S.ev] with t ⟨hh, hl, _⟩
    have := hl.ne'; have := hh.ne'
    simp only [Pi.div_apply]; push_cast; field_simp; ring_nf

end TipSys
end Gasull3.Upper
