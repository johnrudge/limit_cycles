module

public import Gasull3.Upper.TipSys

/-!
# The reference arc: `U' = (U - 2)(U + 1)²`, `V' = (V + 2)(V - 1)²`

Both start from infinity at time `0` and are followed backwards for all time (`τ = -t > 0`).
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper.Ref

/-- A decreasing function from `+∞` to `0` has a differentiable inverse. -/
theorem inv_fun {G G' : ℝ → ℝ} {a : ℝ} (hd : ∀ u, a < u → HasDerivAt G (-G' u) u) (hp : ∀ u, a < u → 0 < G' u)
    (top : Tendsto G (𝓝[>] a) atTop) (bot : Tendsto G atTop (𝓝 0)) :
    ∃ U : ℝ → ℝ, (∀ τ, 0 < τ → a < U τ ∧ G (U τ) = τ ∧ HasDerivAt U (-(G' (U τ))⁻¹) τ) ∧
      Tendsto U (𝓝[>] 0) atTop ∧ (∀ u, a < u → 0 < G u ∧ U (G u) = u) ∧
      ∀ x y, 0 < x → 0 < y → x < y → U y < U x := by
  have anti : StrictAntiOn G (Ioi a) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi a)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Ioi] at hu
    rw [(hd u hu).deriv]; exact neg_neg_of_pos (hp u hu)
  have ex : ∀ τ : ℝ, 0 < τ → ∃ u, a < u ∧ G u = τ := by
    intro τ hτ
    obtain ⟨u, hu1, hu2⟩ := ((top.eventually_gt_atTop τ).and self_mem_nhdsWithin).exists
    obtain ⟨v, hv1, hv2⟩ := ((bot.eventually (gt_mem_nhds hτ)).and (eventually_gt_atTop u)).exists
    have hu2 : a < u := hu2
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc' hv2.le
      (fun x hx => (hd x (hu2.trans_le hx.1)).continuousAt.continuousWithinAt) ⟨hv1.le, hu1.le⟩
    exact ⟨w, hu2.trans_le hw.1, e⟩
  choose! U hU1 hU2 using ex
  have Uanti : ∀ x y, 0 < x → 0 < y → x < y → U y < U x := by
    intro x y hx hy h
    by_contra hc
    have := anti.antitoneOn (hU1 x hx) (hU1 y hy) (not_lt.1 hc)
    rw [hU2 x hx, hU2 y hy] at this
    linarith
  have Gpos : ∀ u, a < u → 0 < G u := by
    intro u hu
    have h1 : G (u + 1) < G u := anti hu (show a < u + 1 by linarith) (by linarith)
    refine lt_of_le_of_lt (le_of_tendsto bot ?_) h1
    filter_upwards [eventually_gt_atTop (u + 1)] with v hv
    exact (anti (show a < u + 1 by linarith) (show a < v by linarith) hv).le
  have UG : ∀ u, a < u → U (G u) = u := fun u hu =>
    anti.injOn (hU1 _ (Gpos u hu)) hu (hU2 _ (Gpos u hu))
  have cont : ∀ τ, 0 < τ → ContinuousAt U τ := by
    intro τ hτ
    have hm : StrictMonoOn (fun x => -U x) (Ioi 0) := fun x hx y hy h => neg_lt_neg (Uanti x y hx hy h)
    have im : (fun x => -U x) '' Ioi 0 = Iio (-a) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact neg_lt_neg (hU1 x hx)
      · intro hy
        have hy : a < -y := by have : y < -a := hy; linarith
        exact ⟨G (-y), Gpos _ hy, by simp only [UG _ hy, neg_neg]⟩
    have := hm.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hτ)
      (by rw [im]; exact Iio_mem_nhds (neg_lt_neg (hU1 τ hτ)))
    have h2 := this.neg
    simp only [Pi.neg_def, neg_neg] at h2
    exact h2
  refine ⟨U, fun τ hτ => ⟨hU1 τ hτ, hU2 τ hτ, ?_⟩, ?_, fun u hu => ⟨Gpos u hu, UG u hu⟩, Uanti⟩
  · have := HasDerivAt.of_local_left_inverse (cont τ hτ) (hd _ (hU1 τ hτ)) (neg_ne_zero.2 (hp _ (hU1 τ hτ)).ne')
      (by filter_upwards [lt_mem_nhds hτ] with y hy using hU2 y hy)
    exact this.congr_deriv (by rw [inv_neg])
  · refine tendsto_atTop.2 fun N => ?_
    set u := max N (a + 1)
    have hu : a < u := lt_max_of_lt_right (by linarith)
    filter_upwards [Ioo_mem_nhdsGT (Gpos u hu)] with τ hτ
    have := Uanti τ (G u) hτ.1 (Gpos u hu) hτ.2
    rw [UG u hu] at this
    exact (le_max_left _ _).trans this.le

/-- Positive if decreasing to `0`. -/
lemma pos_of_dec {f f' : ℝ → ℝ} {N : ℝ} (hd : ∀ u, N < u → HasDerivAt f (f' u) u) (hn : ∀ u, N < u → f' u < 0)
    (h0 : Tendsto f atTop (𝓝 0)) : ∀ u, N < u → 0 < f u := by
  have anti : StrictAntiOn f (Ioi N) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi N)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Ioi] at hu
    rw [(hd u hu).deriv]; exact hn u hu
  intro u hu
  have h1 : f (u + 1) < f u := anti hu (show N < u + 1 by linarith) (by linarith)
  refine lt_of_le_of_lt (le_of_tendsto h0 ?_) h1
  filter_upwards [eventually_gt_atTop (u + 1)] with v hv
  exact (anti (show N < u + 1 by linarith) (show N < v by linarith) hv).le

def Fp (u : ℝ) : ℝ := (u - 2) * (u + 1) ^ 2
def Fm (v : ℝ) : ℝ := (v + 2) * (v - 1) ^ 2

noncomputable def Gp (u : ℝ) : ℝ := (Real.log (u + 1) - Real.log (u - 2)) / 9 - (u + 1)⁻¹ / 3
noncomputable def Gm (v : ℝ) : ℝ := (Real.log (v - 1) - Real.log (v + 2)) / 9 + (v - 1)⁻¹ / 3

lemma Fp_pos {u : ℝ} (h : 2 < u) : 0 < Fp u := by
  have : 0 < u - 2 := by linarith
  have : 0 < u + 1 := by linarith
  unfold Fp; positivity
lemma Fm_pos {v : ℝ} (h : 1 < v) : 0 < Fm v := by
  have : 0 < v - 1 := by linarith
  have : 0 < v + 2 := by linarith
  unfold Fm; positivity

lemma Gp_der {u : ℝ} (h : 2 < u) : HasDerivAt Gp (-(Fp u)⁻¹) u := by
  have h1 : u + 1 ≠ 0 := by linarith
  have h2 : u - 2 ≠ 0 := by linarith
  have i := hasDerivAt_id u
  refine (((((i.add_const 1).log h1).sub ((i.sub_const 2).log h2)).div_const 9).sub
    (((i.add_const 1).inv h1).div_const 3)).congr_deriv ?_
  simp only [id, Fp]; field_simp; ring

lemma Gm_der {v : ℝ} (h : 1 < v) : HasDerivAt Gm (-(Fm v)⁻¹) v := by
  have h1 : v + 2 ≠ 0 := by linarith
  have h2 : v - 1 ≠ 0 := by linarith
  have i := hasDerivAt_id v
  refine (((((i.sub_const 1).log h2).sub ((i.add_const 2).log h1)).div_const 9).add
    (((i.sub_const 1).inv h2).div_const 3)).congr_deriv ?_
  simp only [id, Fm]; field_simp; ring

lemma log_diff (a b : ℝ) : Tendsto (fun u : ℝ => Real.log (u + a) - Real.log (u + b)) atTop (𝓝 0) := by
  have h : ∀ a : ℝ, Tendsto (fun u : ℝ => 1 + a * u⁻¹) atTop (𝓝 1) := fun a => by
    simpa using (tendsto_inv_atTop_zero.const_mul a).const_add 1
  have h2 : Tendsto (fun u : ℝ => Real.log (1 + a * u⁻¹) - Real.log (1 + b * u⁻¹)) atTop (𝓝 0) := by
    simpa using ((h a).log one_ne_zero).sub ((h b).log one_ne_zero)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0, (h a).eventually (lt_mem_nhds one_pos),
    (h b).eventually (lt_mem_nhds one_pos)] with u hu h3 h4
  have e : ∀ a : ℝ, u + a = u * (1 + a * u⁻¹) := fun a => by field_simp
  rw [e a, e b, Real.log_mul hu.ne' h3.ne', Real.log_mul hu.ne' h4.ne']; ring

lemma Gp_bot : Tendsto Gp atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => (u + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h2 := ((log_diff 1 (-2)).div_const 9).sub (h1.div_const 3)
  simp only [zero_div, sub_zero] at h2
  exact h2.congr fun u => by simp only [Gp, sub_eq_add_neg]

lemma Gm_bot : Tendsto Gm atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => (u + -1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h2 := ((log_diff (-1) 2).div_const 9).add (h1.div_const 3)
  simp only [zero_div, add_zero] at h2
  exact h2.congr fun u => by simp only [Gm, sub_eq_add_neg]

lemma shift (a : ℝ) : Tendsto (fun u : ℝ => u - a) (𝓝[>] a) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : ContinuousAt (fun u : ℝ => u - a) a := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 (show a < u from hu)

lemma Gp_top : Tendsto Gp (𝓝[>] 2) atTop := by
  have h1 : Tendsto (fun u : ℝ => -Real.log (u - 2)) (𝓝[>] 2) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (shift 2))
  have h2 : Tendsto (fun u : ℝ => Real.log (u + 1) - 3 * (u + 1)⁻¹) (𝓝[>] 2) (𝓝 (Real.log 3 - 3 * 3⁻¹)) := by
    have : ContinuousAt (fun u : ℝ => Real.log (u + 1) - 3 * (u + 1)⁻¹) 2 := by
      have : (2 : ℝ) + 1 ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 2))
    norm_num at this ⊢; exact this
  refine ((h2.add_atTop h1).atTop_div_const (by norm_num : (0 : ℝ) < 9)).congr fun u => ?_
  simp only [Gp]; ring

lemma Gm_top : Tendsto Gm (𝓝[>] 1) atTop := by
  have h1 : Tendsto (fun u : ℝ => 2 * (u - 1)⁻¹) (𝓝[>] 1) atTop :=
    (tendsto_inv_nhdsGT_zero.comp (shift 1)).const_mul_atTop (by norm_num)
  have h2 : Tendsto (fun u : ℝ => 1 - Real.log (u + 2)) (𝓝[>] 1) (𝓝 (1 - Real.log (1 + 2))) := by
    have : ContinuousAt (fun u : ℝ => 1 - Real.log (u + 2)) 1 := by
      have : (1 : ℝ) + 2 ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_atTop_mono' _ ?_ ((h2.add_atTop h1).atTop_div_const (by norm_num : (0 : ℝ) < 9))
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu : 0 < u - 1 := sub_pos.2 hu
  have := Real.one_sub_inv_le_log_of_pos hu
  simp only [Gm]; linarith

end Gasull3.Upper.Ref
