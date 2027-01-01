module

public import Gasull3.Upper.SchwTip
public import Gasull3.Upper.RefArc

/-!
# The sign of `M` where `Y ≤ 0`

Comparison with the reference arc at equal `λ`: for `T > t₂`, `Y(t) ≤ 0` implies `M(t) > 0`.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- Two linear differential inequalities, integrated backwards from `T`. -/
theorem two_pos_back {u T : ℝ} {d e d' e' m₁ m₂ : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo u T, HasDerivAt d (d' t) t) (he : ∀ t ∈ Ioo u T, HasDerivAt e (e' t) t)
    (c1 : ContinuousOn m₁ (Ioo u T)) (c2 : ContinuousOn m₂ (Ioo u T))
    (h1 : ∀ t ∈ Ioo u T, 0 < d t → 0 < e t → d' t ≤ m₁ t * d t)
    (h2 : ∀ t ∈ Ioo u T, 0 < d t → 0 < e t → e' t ≤ m₂ t * e t)
    (ev : ∀ᶠ t in 𝓝[<] T, 0 < d t ∧ 0 < e t) : ∀ t ∈ Ioo u T, 0 < d t ∧ 0 < e t := by
  intro t₀ ht₀
  by_contra hcon
  obtain ⟨v, hv1, hv2⟩ := (ev.and (Ioo_mem_nhdsLT ht₀.2)).exists
  have hsub : Icc t₀ v ⊆ Ioo u T := fun t ht => ⟨ht₀.1.trans_le ht.1, ht.2.trans_lt hv2.2⟩
  set S : Set ℝ := {t ∈ Icc t₀ v | min (d t) (e t) ≤ 0} with hS
  have cd : ContinuousOn d (Icc t₀ v) := fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
  have ce : ContinuousOn e (Icc t₀ v) := fun t ht => (he t (hsub ht)).continuousAt.continuousWithinAt
  have Sc : IsCompact S := by
    have : S = Icc t₀ v ∩ (fun t => min (d t) (e t)) ⁻¹' Iic 0 := by ext t; simp [hS]
    rw [this]
    exact isCompact_Icc.of_isClosed_subset
      ((continuous_min.comp_continuousOn (cd.prodMk ce)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨x, hx, hmax⟩ := Sc.exists_isGreatest ⟨t₀, ⟨le_rfl, hv2.1.le⟩, by
    by_contra h; exact hcon (lt_min_iff.1 (not_le.1 h))⟩
  have hxv : x < v := lt_of_le_of_ne hx.1.2 (by
    rintro rfl; exact absurd hx.2 (not_le.2 (lt_min hv1.1 hv1.2)))
  have after : ∀ t ∈ Ioc x v, 0 < d t ∧ 0 < e t := fun t ht => by
    by_contra h
    have : t ∈ S := ⟨⟨hx.1.1.trans ht.1.le, ht.2⟩, by
      by_contra h'; exact h (lt_min_iff.1 (not_le.1 h'))⟩
    exact absurd (hmax this) (not_le.2 ht.1)
  have hsub2 : Icc x v ⊆ Ioo u T := fun t ht => hsub ⟨hx.1.1.trans ht.1, ht.2⟩
  have key : ∀ {y y' m : ℝ → ℝ}, (∀ t ∈ Ioo u T, HasDerivAt y (y' t) t) → ContinuousOn m (Ioo u T) →
      (∀ t ∈ Ioo x v, 0 < y t ∧ y' t ≤ m t * y t) → 0 < y v → 0 < y x := by
    intro y y' m hy cm hle hyv
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (cm.mono hsub2)).bddAbove
    have dd : ∀ t ∈ Icc x v, HasDerivAt (fun t => y t * Real.exp (-(C * t)))
        (y' t * Real.exp (-(C * t)) + y t * (Real.exp (-(C * t)) * -(C * 1))) t := fun t ht =>
      (hy t (hsub2 ht)).mul (((hasDerivAt_id t).const_mul C).neg.exp)
    have anti : AntitoneOn (fun t => y t * Real.exp (-(C * t))) (Icc x v) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x v)
        (fun t ht => (dd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (dd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(dd t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      obtain ⟨a, b⟩ := hle t ht
      have h3 : m t ≤ C := hC (mem_image_of_mem _ ⟨ht.1.le, ht.2.le⟩)
      have h4 : y' t - C * y t ≤ 0 := by nlinarith
      have := mul_nonpos_of_nonpos_of_nonneg h4 (Real.exp_pos (-(C * t))).le
      linarith
    have h5 := anti ⟨le_rfl, hxv.le⟩ ⟨hxv.le, le_rfl⟩ hxv.le
    have h6 : 0 < y v * Real.exp (-(C * v)) := by positivity
    exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (h6.trans_le h5)
  have p1 := key hd c1 (fun t ht => ⟨(after t ⟨ht.1, ht.2.le⟩).1,
    h1 t (hsub2 ⟨ht.1.le, ht.2.le⟩) (after t ⟨ht.1, ht.2.le⟩).1 (after t ⟨ht.1, ht.2.le⟩).2⟩) hv1.1
  have p2 := key he c2 (fun t ht => ⟨(after t ⟨ht.1, ht.2.le⟩).2,
    h2 t (hsub2 ⟨ht.1.le, ht.2.le⟩) (after t ⟨ht.1, ht.2.le⟩).1 (after t ⟨ht.1, ht.2.le⟩).2⟩) hv1.2
  exact absurd hx.2 (not_le.2 (lt_min p1 p2))

/-! ## Strict signs of the forcing -/

lemma quad_zero {α β γ a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : α * a ^ 2 + β * a + γ = 0)
    (h2 : α * b ^ 2 + β * b + γ = 0) (h3 : α * c ^ 2 + β * c + γ = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have e1 : (a - b) * (α * (a + b) + β) = 0 := by linear_combination h1 - h2
  have e2 : (a - c) * (α * (a + c) + β) = 0 := by linear_combination h1 - h3
  have e1 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hab)
  have e2 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 hac)
  have e3 : (b - c) * α = 0 := by linear_combination e1 - e2
  have hα := (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hbc)
  subst hα
  have hβ : β = 0 := by linarith
  subst hβ
  exact ⟨rfl, rfl, by linarith⟩

theorem strict_signs {D B f A t₁ s t₂ : ℝ} (hA : 0 < A) (hg : GSign3 (forcing D B f A) t₁ s t₂) :
    forcing D B f A t₂ = 0 ∧ (∀ u, t₂ < u → forcing D B f A u < 0) ∧
      ∃ u, 0 < u ∧ u < t₂ ∧ forcing D B f A u < 0 := by
  obtain ⟨h1, h1s, hs2, -, p1, p2, p3, p4⟩ := hg
  have h0s := h1.trans h1s
  have h02 := h0s.trans hs2
  have cont : ∀ t, 0 < t → ContinuousAt (forcing D B f A) t := fun t ht =>
    (forcing_der D B f A ht).continuousAt
  have zero : ∀ t, 0 < t → ∀ {a b}, a < t → t < b →
      ((∀ r ∈ Ioo a t, 0 ≤ forcing D B f A r) ∧ (∀ r ∈ Ioo t b, forcing D B f A r ≤ 0) ∨
       (∀ r ∈ Ioo a t, forcing D B f A r ≤ 0) ∧ (∀ r ∈ Ioo t b, 0 ≤ forcing D B f A r)) →
      forcing D B f A t = 0 := by
    intro t ht a b ha hb h
    have l := (cont t ht).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))
    have r := (cont t ht).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))
    rcases h with ⟨x, y⟩ | ⟨x, y⟩
    · exact le_antisymm (le_of_tendsto r (by filter_upwards [Ioo_mem_nhdsGT hb] with q hq using y q hq))
        (ge_of_tendsto l (by filter_upwards [Ioo_mem_nhdsLT ha] with q hq using x q hq))
    · exact le_antisymm (le_of_tendsto l (by filter_upwards [Ioo_mem_nhdsLT ha] with q hq using x q hq))
        (ge_of_tendsto r (by filter_upwards [Ioo_mem_nhdsGT hb] with q hq using y q hq))
  have z1 := zero t₁ h1 h1 h1s (Or.inl ⟨p1, p2⟩)
  have z2 := zero s h0s h1s hs2 (Or.inr ⟨p2, p3⟩)
  have z3 := zero t₂ h02 hs2 (lt_add_one t₂) (Or.inl ⟨p3, fun r hr => p4 r hr.1⟩)
  have i1 : 1 / s < 1 / t₁ := one_div_lt_one_div_of_lt h1 h1s
  have i2 : 1 / t₂ < 1 / s := one_div_lt_one_div_of_lt h0s hs2
  have hK : 0 < 2 * A ^ 3 / 27 := by positivity
  set K := 2 * A ^ 3 / 27 with hKd
  set a := 1 / t₁
  set b := 1 / s
  set c := 1 / t₂
  have F := fun t ht => forcing_eq D B f A (t := t) ht
  rw [F t₁ h1.ne'] at z1
  rw [F s h0s.ne'] at z2
  have z3' := z3
  rw [F t₂ h02.ne'] at z3'
  set P0 := g₀ D B f
  set P1 := D / 6 - B * A / 3 + 2 * D ^ 2 * A / 9
  set P2 := -A / 2 - 2 * D * A ^ 2 / 9
  obtain ⟨e2, e1, e0⟩ := quad_zero (α := P2 + K * (a + b + c)) (β := P1 - K * (a * b + b * c + c * a))
    (γ := P0 + K * (a * b * c)) i1.ne' (i2.trans i1).ne' i2.ne' (by linear_combination z1)
    (by linear_combination z2) (by linear_combination z3')
  have fac : ∀ t, 0 < t → forcing D B f A t = K * ((a - 1 / t) * (b - 1 / t) * (1 / t - c)) := by
    intro t ht
    rw [F t ht.ne']
    linear_combination e0 + (1 / t) * e1 + (1 / t) ^ 2 * e2
  refine ⟨z3, fun u hu => ?_, (t₁ + s) / 2, by linarith, by linarith, ?_⟩
  · have u0 := h02.trans hu
    have : 1 / u < c := one_div_lt_one_div_of_lt h02 hu
    rw [fac u u0]
    exact mul_neg_of_pos_of_neg hK (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith))
  · have u0 : 0 < (t₁ + s) / 2 := by linarith
    have k1 : 1 / ((t₁ + s) / 2) < a := one_div_lt_one_div_of_lt h1 (by linarith)
    have k2 : b < 1 / ((t₁ + s) / 2) := one_div_lt_one_div_of_lt u0 (by linarith)
    rw [fac _ u0]
    exact mul_neg_of_pos_of_neg hK (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
      (by linarith))

namespace Family
variable {r s A : ℝ} {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ} {T : ℝ}

section
variable {D B f : ℝ}

/-- `(c/h)' = 2h² q (1 - q²) + g / h`. -/
theorem dq' (F : Family D B f A I Vp Vm) (hT : T ∈ I) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun t => cc D A Vp Vm (t, T) / hh Vp Vm (t, T))
      (2 * hh Vp Vm (t, T) ^ 2 * (cc D A Vp Vm (t, T) / hh Vp Vm (t, T)) *
        (1 - (cc D A Vp Vm (t, T) / hh Vp Vm (t, T)) ^ 2) + forcing D B f A t / hh Vp Vm (t, T)) t := by
  have h0 := (F.h_pos hT ht).ne'
  refine ((F.dc hT ht).div (F.dh hT ht) h0).congr_deriv ?_
  simp only [kk]
  field_simp; ring

/-- Along the arc, a function of `β λ`. -/
theorem comp_lam (F : Family D B f A I Vp Vm) (hT : T ∈ I) {t β : ℝ} (ht : t ∈ Ioo 0 T) (hβ : 0 < β)
    {φ : ℝ → ℝ} {φ' : ℝ} (h : HasDerivAt φ (φ' / (β * lam Vp Vm (t, T))) (β * lam Vp Vm (t, T))) :
    HasDerivAt (fun t => φ (β * lam Vp Vm (t, T))) (-hh Vp Vm (t, T) ^ 2 * φ') t := by
  have l0 := (lam_pos (Vp := Vp) (Vm := Vm) (t, T)).ne'
  refine (h.comp t ((F.dlam hT ht).const_mul β)).congr_deriv ?_
  field_simp

theorem lam_tip (F : Family D B f A I Vp Vm) (hT : T ∈ I) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t => β * lam Vp Vm (t, T)) (𝓝[<] T) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (F.tipSys hT).l0.const_mul β, ?_⟩
  exact Eventually.of_forall fun t => mul_pos hβ (lam_pos _)

/-- **Comparison of `Y`** on `(u, T)`, for the reference with the constant `α = α(T)`. -/
theorem Y_lt {ρ q Y M : ℝ → ℝ} (F : Family D B f A I Vp Vm) (R : Ref.Data ρ q Y M) (hA : 0 < A) (hT : T ∈ I)
    {t₁ u t₂ α : ℝ} (hg : GSign3 (forcing D B f A) t₁ u t₂) (hT₂ : t₂ < T)
    (g2 : forcing D B f A t₂ = 0) (gn : ∀ x, t₂ < x → forcing D B f A x < 0) (hfin : FinZeros (forcing D B f A))
    (key : ∀ x a, t₂ < x → 0 < a → 2 * a ^ 3 = -forcing D B f A x →
      3 * a ^ 2 < -(bet B x - LL D A x ^ 2 / 3) + forcing' D B A x / (3 * forcing D B f A x))
    (hα : 0 < α) (hα3 : 2 * α ^ 3 = -forcing D B f A T) :
    ∀ t ∈ Ioo u T, YY Vp Vm (t, T) < Y (α * lam Vp Vm (t, T)) := by
  obtain ⟨h1, h1u, hu2, -, -, -, p3, -⟩ := hg
  have hu0 := h1.trans h1u
  have h20 := hu0.trans hu2
  have S := F.tipSys hT
  have bl := F.lam_tip hT hα
  have lp : ∀ t, 0 < α * lam Vp Vm (t, T) := fun t => mul_pos hα (lam_pos _)
  -- the cube root of `-g/2`
  set a : ℝ → ℝ := fun t => (-forcing D B f A t / 2) ^ ((1 : ℝ) / 3) with ha
  have a3 : ∀ t, t₂ < t → 0 < a t ∧ 2 * a t ^ 3 = -forcing D B f A t := by
    intro t ht
    have h0 : 0 < -forcing D B f A t / 2 := by linarith [gn t ht]
    refine ⟨Real.rpow_pos_of_pos h0 _, ?_⟩
    simp only [ha]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
    ring
  have da : ∀ t, t₂ < t → HasDerivAt a (a t * (forcing' D B A t / (3 * forcing D B f A t))) t := by
    intro t ht
    have h0 : 0 < -forcing D B f A t / 2 := by linarith [gn t ht]
    refine (((forcing_der D B f A (h20.trans ht)).neg.div_const 2).rpow_const (p := 1 / 3)
      (Or.inl h0.ne')).congr_deriv ?_
    simp only [ha]
    simp only [Pi.neg_apply]
    rw [Real.rpow_sub_one h0.ne']
    have := (gn t ht).ne
    field_simp
  have aT : a T = α := by
    have h3 := a3 T hT₂
    have h4 : (a T - α) * (a T ^ 2 + a T * α + α ^ 2) = 0 := by linear_combination (h3.2 - hα3) / 2
    have h5 : 0 < a T ^ 2 + a T * α + α ^ 2 := by have := h3.1; positivity
    linarith [(mul_eq_zero.1 h4).resolve_right h5.ne']
  set H : ℝ → ℝ := fun t => hh Vp Vm (t, T) with hH
  set qq : ℝ → ℝ := fun t => cc D A Vp Vm (t, T) / hh Vp Vm (t, T) with hqq
  set q' : ℝ → ℝ := fun t => q (α * lam Vp Vm (t, T)) with hq'
  set ρ' : ℝ → ℝ := fun t => ρ (α * lam Vp Vm (t, T)) with hρ'
  have H0 : ∀ t ∈ Ioo 0 T, 0 < H t := fun t ht => F.h_pos hT ht
  have dqh : ∀ t ∈ Ioo 0 T, HasDerivAt q' (-H t ^ 2 * (-2 * q' t + 2 * q' t ^ 3 + 2 * ρ' t ^ 3)) t :=
    fun t ht => F.comp_lam hT ht hα (R.dq _ (lp t))
  have dρh : ∀ t ∈ Ioo 0 T, HasDerivAt ρ' (-H t ^ 2 * (ρ' t * (1 + 3 * q' t ^ 2 - 3 * ρ' t ^ 2))) t :=
    fun t ht => F.comp_lam hT ht hα (R.dρ _ (lp t))
  have dqq : ∀ t ∈ Ioo 0 T, HasDerivAt qq (2 * H t ^ 2 * qq t * (1 - qq t ^ 2) + forcing D B f A t / H t) t :=
    fun t ht => F.dq' hT ht
  have cH : ContinuousOn H (Ioo 0 T) := fun t ht => (F.dh hT ht).continuousAt.continuousWithinAt
  have cqq : ContinuousOn qq (Ioo 0 T) := fun t ht => (dqq t ht).continuousAt.continuousWithinAt
  have cq' : ContinuousOn q' (Ioo 0 T) := fun t ht => (dqh t ht).continuousAt.continuousWithinAt
  have cρ' : ContinuousOn ρ' (Ioo 0 T) := fun t ht => (dρh t ht).continuousAt.continuousWithinAt
  have ppos : ∀ t, 0 < ρ' t ∧ 0 < q' t := fun t => ⟨(R.pos _ (lp t)).1, (R.pos _ (lp t)).2.1⟩
  have sub2 : Ioo t₂ T ⊆ Ioo 0 T := fun t ht => ⟨h20.trans ht.1, ht.2⟩
  have subu : Ioo u T ⊆ Ioo 0 T := fun t ht => ⟨hu0.trans ht.1, ht.2⟩
  set m₁ : ℝ → ℝ := fun t => 2 * H t ^ 2 * (1 - (q' t ^ 2 + q' t * qq t + qq t ^ 2)) with hm₁
  have cm₁ : ContinuousOn m₁ (Ioo 0 T) :=
    ((cH.pow 2).const_mul 2).mul (continuousOn_const.sub (((cq'.pow 2).add (cq'.mul cqq)).add (cqq.pow 2)))
  -- near the tip
  have l0 : ∀ t, 0 < lam Vp Vm (t, T) := fun t => lam_pos _
  have L0 := S.l0
  set l : ℝ → ℝ := fun t => lam Vp Vm (t, T) with hl
  set r : ℝ → ℝ := fun t => a t / H t with hr
  set k : ℝ → ℝ := fun t => -(bet B t - LL D A t ^ 2 / 3) + forcing' D B A t / (3 * forcing D B f A t) with hk
  have evT : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo t₂ T := Ioo_mem_nhdsLT hT₂
  have dr : ∀ t ∈ Ioo t₂ T, HasDerivAt r (-H t ^ 2 * (r t * (1 + 3 * qq t ^ 2) - r t * k t / H t ^ 2)) t := by
    intro t ht
    have hH0 := H0 t (sub2 ht)
    refine ((da t ht.1).div (F.dh hT (sub2 ht)) hH0.ne').congr_deriv ?_
    have hc2 : cc D A Vp Vm (t, T) = qq t * H t := (div_mul_cancel₀ _ hH0.ne').symm
    rw [hc2]
    change (a t * _ * H t - a t * (H t * (H t ^ 2 + _ + _))) / H t ^ 2 = _
    simp only [hr, hk]
    field_simp; ring
  have ca : Tendsto a (𝓝[<] T) (𝓝 α) := by
    rw [← aT]; exact (da T hT₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have rl : Tendsto (fun t => r t / l t) (𝓝[<] T) (𝓝 α) := by
    have h := ca.div S.hl one_ne_zero
    rw [div_one] at h
    refine h.congr fun t => ?_
    simp only [hr, Pi.div_apply]; rw [div_div]
  have ρl : Tendsto (fun t => ρ' t / l t) (𝓝[<] T) (𝓝 α) := by
    have h := (R.ρ0.comp bl).const_mul α
    rw [mul_one] at h
    refine h.congr fun t => ?_
    have := (l0 t).ne'
    simp only [Function.comp_apply, hρ', hl] at this ⊢
    field_simp
  have q3 : Tendsto (fun t => qq t / l t ^ 3) (𝓝[<] T) (𝓝 (-forcing D B f A T / 5)) := S.q_lim
  have q3' : Tendsto (fun t => q' t / l t ^ 3) (𝓝[<] T) (𝓝 (-forcing D B f A T / 5)) := by
    have h := (R.q0.comp bl).const_mul (α ^ 3)
    rw [show α ^ 3 * (2 / 5) = -forcing D B f A T / 5 by linarith] at h
    refine h.congr fun t => ?_
    have := (l0 t).ne'
    simp only [Function.comp_apply, hq', hl] at this ⊢
    field_simp
  have ck : Tendsto k (𝓝[<] T) (𝓝 (k T)) := by
    have hT0 : T ≠ 0 := (h20.trans hT₂).ne'
    have hg0 : 3 * forcing D B f A T ≠ 0 := mul_ne_zero three_ne_zero (gn T hT₂).ne
    have c1 : ContinuousAt (forcing D B f A) T := (forcing_der D B f A (h20.trans hT₂)).continuousAt
    have c2 : ContinuousAt (forcing' D B A) T := by unfold forcing'; fun_prop (disch := simp [hT0])
    have c3 : ContinuousAt (bet B) T := by unfold bet; fun_prop (disch := simp [hT0])
    have c4 : ContinuousAt (LL D A) T := by unfold LL; fun_prop (disch := simp [hT0])
    exact ((c3.sub ((c4.pow 2).div_const 3)).neg.add (c2.div (c1.const_mul 3) hg0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have kT : 0 < k T - 3 * α ^ 2 := sub_pos.2 (key T α hT₂ hα hα3)
  -- `ψ̂ - ψ` has the order `λ³`
  have ev0 : ∀ᶠ t in 𝓝[<] T, 0 < H t ∧ 0 < l t ∧ HasDerivAt l (-(H t ^ 2 * l t)) t :=
    S.ev.mono fun t h => ⟨h.1, h.2.1, h.2.2.2.2⟩
  have G2 : Tendsto (fun t => (ρ' t / l t - r t / l t) / l t ^ 2) (𝓝[<] T) (𝓝 (α * (k T - 3 * α ^ 2) / 2)) := by
    refine lhop (F' := fun t => -H t ^ 2 * (ρ' t / l t * (3 * q' t ^ 2 - 3 * ρ' t ^ 2) -
      (r t / l t * (3 * qq t ^ 2) - r t / l t * k t / H t ^ 2))) 2 two_ne_zero ev0 L0 ?_
      (by simpa using ρl.sub rl) ?_
    · filter_upwards [evT, ev0] with t ht h
      have hH0 := h.1.ne'
      have hl0 := h.2.1.ne'
      refine (((dρh t (sub2 ht)).div h.2.2 hl0).sub ((dr t ht).div h.2.2 hl0)).congr_deriv ?_
      field_simp; ring
    · have q1 : ∀ {x : ℝ → ℝ} {c : ℝ}, Tendsto (fun t => x t / l t ^ 3) (𝓝[<] T) (𝓝 c) →
          Tendsto (fun t => (x t / l t ^ 3 * l t ^ 2) ^ 2) (𝓝[<] T) (𝓝 0) := fun h => by
        simpa using (h.mul (L0.pow 2)).pow 2
      have h := ((ρl.mul (((q1 q3').const_mul 3).sub ((ρl.pow 2).const_mul 3))).sub
        ((rl.mul ((q1 q3).const_mul 3)).sub ((rl.mul ck).div (S.hl.pow 2) (by norm_num)))).div_const 2
      refine (h.congr' ?_).trans (le_of_eq (congrArg 𝓝 (by ring)))
      filter_upwards [ev0] with t h
      have hH0 := h.1.ne'
      have hl0 := h.2.1.ne'
      simp only [Pi.div_apply]
      change (_ - (_ - r t / l t * k t / (H t * l t) ^ 2)) / 2 = _
      push_cast
      field_simp
  have eve : ∀ᶠ t in 𝓝[<] T, 0 < ρ' t - r t := by
    have hlt : 0 < α * (k T - 3 * α ^ 2) / 2 := by positivity
    filter_upwards [G2.eventually (lt_mem_nhds hlt)] with t ht
    rw [← sub_div] at ht
    exact (div_pos_iff_of_pos_right (l0 t)).1 ((div_pos_iff_of_pos_right (pow_pos (l0 t) 2)).1 ht)
  -- `ẑ - z` has the order `λ⁵`
  have Q : Tendsto (fun t => (q' t - qq t) * l t ^ 2 / l t ^ 7) (𝓝[<] T)
      (𝓝 (6 * α ^ 2 * (α * (k T - 3 * α ^ 2) / 2) / 7)) := by
    have q0 : ∀ {x : ℝ → ℝ} {c : ℝ}, Tendsto (fun t => x t / l t ^ 3) (𝓝[<] T) (𝓝 c) →
        Tendsto (fun t => x t / l t ^ 3 * l t ^ 3) (𝓝[<] T) (𝓝 0) := fun h => by
      simpa using h.mul (L0.pow 3)
    refine lhop (F' := fun t => -H t ^ 2 * l t ^ 2 * (2 * (q' t ^ 3 - qq t ^ 3) + 2 * (ρ' t ^ 3 - r t ^ 3)))
      7 (by norm_num) ev0 L0 ?_ ?_ ?_
    · filter_upwards [evT, ev0] with t ht h
      have hH0 := h.1.ne'
      have e1 : forcing D B f A t / H t = -2 * H t ^ 2 * r t ^ 3 := by
        have := (a3 t ht.1).2
        simp only [hr]; field_simp; linarith
      refine (((dqh t (sub2 ht)).sub (dqq t (sub2 ht))).mul (h.2.2.pow 2)).congr_deriv ?_
      rw [e1]
      simp only [Pi.sub_apply, Pi.pow_apply]
      push_cast; ring
    · have h := ((q0 q3').sub (q0 q3)).mul (L0.pow 2)
      simp only [sub_zero, zero_mul] at h
      refine h.congr fun t => ?_
      have := (l0 t).ne'
      change (_ / l t ^ 3 * l t ^ 3 - _ / l t ^ 3 * l t ^ 3) * l t ^ 2 = _
      have : l t ≠ 0 := this
      field_simp
    · have h := ((((q3'.pow 3).sub (q3.pow 3)).mul (L0.pow 4)).const_mul 2 |>.add
        ((G2.mul (((ρl.pow 2).add (ρl.mul rl)).add (rl.pow 2))).const_mul 2)).div_const 7
      refine (h.congr' ?_).trans (le_of_eq (congrArg 𝓝 (by ring)))
      filter_upwards [ev0] with t h
      have hH0 := h.1.ne'
      have hl0 := h.2.1.ne'
      change (2 * (_ * l t ^ 4) + _) / 7 = _
      push_cast
      field_simp
      try ring
  have evd : ∀ᶠ t in 𝓝[<] T, 0 < q' t - qq t := by
    have hlt : 0 < 6 * α ^ 2 * (α * (k T - 3 * α ^ 2) / 2) / 7 := by positivity
    filter_upwards [Q.eventually (lt_mem_nhds hlt)] with t ht
    exact (mul_pos_iff_of_pos_right (pow_pos (l0 t) 2)).1 ((div_pos_iff_of_pos_right (pow_pos (l0 t) 7)).1 ht)
  have cpos := (F.tipData hA hT).finish_pos h20 hfin (fun t ht => (gn t ht.1).le)
  -- first on `(t₂, T)`
  have step1 : ∀ t ∈ Ioo t₂ T, 0 < q' t - qq t ∧ 0 < ρ' t - a t / H t := by
    refine two_pos_back (m₁ := m₁)
      (m₂ := fun t => -H t ^ 2 * (1 + 3 * q' t ^ 2 - 3 * (ρ' t ^ 2 + ρ' t * (a t / H t) + (a t / H t) ^ 2)))
      (fun t ht => (dqh t (sub2 ht)).sub (dqq t (sub2 ht)))
      (fun t ht => (dρh t (sub2 ht)).sub ((da t ht.1).div (F.dh hT (sub2 ht)) (H0 t (sub2 ht)).ne'))
      (cm₁.mono sub2) ?_ ?_ ?_ (evd.and eve)
    · have ca : ContinuousOn (fun t => a t / H t) (Ioo t₂ T) := fun t ht =>
        ((da t ht.1).div (F.dh hT (sub2 ht)) (H0 t (sub2 ht)).ne').continuousAt.continuousWithinAt
      have b1 := cH.mono sub2
      have b2 := cq'.mono sub2
      have b3 := cρ'.mono sub2
      exact (b1.pow 2).neg.mul ((((b2.pow 2).const_mul 3).const_add 1).sub
        ((((b3.pow 2).add (b3.mul ca)).add (ca.pow 2)).const_mul 3))
    · intro t ht _ he
      have hH0 := H0 t (sub2 ht)
      have e1 : forcing D B f A t / H t = -2 * H t ^ 2 * (a t / H t) ^ 3 := by
        have := (a3 t ht.1).2
        field_simp; linarith
      have h3 : (a t / H t) ^ 3 ≤ ρ' t ^ 3 :=
        pow_le_pow_left₀ (div_pos (a3 t ht.1).1 hH0).le (by linarith) 3
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * H t ^ 2)
      rw [e1]
      simp only [hm₁]
      linarith
    · intro t ht hd _
      have hH0 := H0 t (sub2 ht)
      have hc : 0 < qq t := div_pos (cpos t ⟨ht.1.le, ht.2⟩) hH0
      have hr := div_pos (a3 t ht.1).1 hH0
      have k := (key t (a t) ht.1 (a3 t ht.1).1 (a3 t ht.1).2).le
      have hc2 : cc D A Vp Vm (t, T) = qq t * H t := (div_mul_cancel₀ _ hH0.ne').symm
      have ha2 : a t = a t / H t * H t := by field_simp
      have e1 : (a t * (forcing' D B A t / (3 * forcing D B f A t)) * hh Vp Vm (t, T) - a t * (hh Vp Vm (t, T) *
          (hh Vp Vm (t, T) ^ 2 + 3 * cc D A Vp Vm (t, T) ^ 2 + (bet B t - LL D A t ^ 2 / 3)))) / hh Vp Vm (t, T) ^ 2 =
          a t / H t * (-(bet B t - LL D A t ^ 2 / 3) + forcing' D B A t / (3 * forcing D B f A t)) -
            H t ^ 2 * (a t / H t) * (1 + 3 * qq t ^ 2) := by
        rw [hc2]
        change (a t * _ * H t - a t * (H t * (H t ^ 2 + _ + _))) / H t ^ 2 = _
        field_simp; ring
      rw [e1]
      have k2 := mul_le_mul_of_nonneg_left k hr.le
      have e2 : a t / H t * (3 * a t ^ 2) = 3 * H t ^ 2 * (a t / H t) ^ 3 := by field_simp
      rw [e2] at k2
      have k3 : 0 ≤ 3 * H t ^ 2 * (a t / H t) * (q' t ^ 2 - qq t ^ 2) := by
        have : 0 ≤ q' t ^ 2 - qq t ^ 2 := by nlinarith [(ppos t).2]
        positivity
      set w := a t / H t
      linarith
  -- then on `(u, T)`
  have step2 : ∀ t ∈ Ioo u T, 0 < q' t - qq t := by
    refine fun t ht => (two_pos_back (m₁ := m₁) (m₂ := fun _ => 0) (e := fun _ => 1) (e' := fun _ => 0)
      (fun t ht => (dqh t (subu ht)).sub (dqq t (subu ht))) (fun t _ => hasDerivAt_const t 1)
      (cm₁.mono subu) continuousOn_const ?_ (fun t _ _ _ => by simp) (evd.mono fun t h => ⟨h, one_pos⟩) t ht).1
    intro t ht _ _
    have hH0 := H0 t (subu ht)
    have k : -(2 * H t ^ 2 * ρ' t ^ 3) - forcing D B f A t / H t ≤ 0 := by
      rcases lt_or_ge t₂ t with h | h
      · have e1 : forcing D B f A t / H t = -2 * H t ^ 2 * (a t / H t) ^ 3 := by
          have := (a3 t h).2
          field_simp; linarith
        have h3 : (a t / H t) ^ 3 ≤ ρ' t ^ 3 :=
          pow_le_pow_left₀ (div_pos (a3 t h).1 hH0).le (by linarith [(step1 t ⟨h, ht.2⟩).2]) 3
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * H t ^ 2)
        rw [e1]; linarith
      · have h5 : 0 ≤ forcing D B f A t := by
          rcases h.eq_or_lt with e | e
          · rw [e, g2]
          · exact p3 t ⟨ht.1, e⟩
        have h6 : 0 ≤ forcing D B f A t / H t := div_nonneg h5 hH0.le
        have h7 : 0 ≤ 2 * H t ^ 2 * ρ' t ^ 3 := by have := (ppos t).1; positivity
        linarith
    simp only [hm₁, Pi.sub_apply]
    linarith
  -- integrate
  have dZ : ∀ t ∈ Ioo u T, HasDerivAt (fun t => Y (α * lam Vp Vm (t, T)) - YY Vp Vm (t, T))
      (-6 * H t ^ 2 * (q' t - qq t)) t := by
    intro t ht
    refine ((F.comp_lam hT (subu ht) hα (R.dY _ (lp t))).sub (F.dY hT (subu ht))).congr_deriv ?_
    have := (H0 t (subu ht)).ne'
    simp only [hqq, hq', hH] at this ⊢
    field_simp; ring
  have anti : StrictAntiOn (fun t => Y (α * lam Vp Vm (t, T)) - YY Vp Vm (t, T)) (Ioo u T) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo u T) (fun t ht => (dZ t ht).continuousAt.continuousWithinAt)
      fun t ht => ?_
    rw [interior_Ioo] at ht
    rw [(dZ t ht).deriv]
    have : 0 < H t ^ 2 * (q' t - qq t) := mul_pos (pow_pos (H0 t (subu ht)) 2) (step2 t ht)
    linarith
  intro t ht
  have := pos_of_strictAnti_tendsto (u := t) (anti.mono fun x hx => ⟨ht.1.trans_le hx.1, hx.2⟩)
    (by simpa using (R.Y0.comp bl).sub (F.tip_limits hT).1) t ⟨le_rfl, ht.2⟩
  linarith

/-- **`Y(t) ≤ 0` implies `M(t) > 0`** if `T > t₂`. -/
theorem MM_pos (F : Family D B f A I Vp Vm) (hA : 0 < A) (hT : T ∈ I)
    {t₁ u t₂ : ℝ} (hg : GSign3 (forcing D B f A) t₁ u t₂) (hT₂ : t₂ < T)
    (key : ∀ x a, t₂ < x → 0 < a → 2 * a ^ 3 = -forcing D B f A x →
      3 * a ^ 2 < -(bet B x - LL D A x ^ 2 / 3) + forcing' D B A x / (3 * forcing D B f A x))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hY : YY Vp Vm (t, T) ≤ 0) : 0 < MM Vp Vm (t, T) := by
  obtain ⟨ρ, q, Y, M, R⟩ := Ref.exists_data
  obtain ⟨g2, gn, -⟩ := strict_signs hA hg
  have hg' := hg
  obtain ⟨h1, h1u, hu2, hfin, p1, p2, p3, -⟩ := hg'
  have hu0 := h1.trans h1u
  have huT := hu2.trans hT₂
  have d := F.tipData hA hT
  obtain ⟨α, hα, hα3⟩ : ∃ α, 0 < α ∧ 2 * α ^ 3 = -forcing D B f A T := by
    have h0 : 0 < -forcing D B f A T / 2 := by linarith [gn T hT₂]
    refine ⟨(-forcing D B f A T / 2) ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos h0 _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num; ring
  have cY : ∀ {β r}, 0 < β → ContinuousAt Y (β * lam Vp Vm (r, T)) := fun hβ =>
    (R.dY _ (mul_pos hβ (lam_pos _))).continuousAt
  have lamc : ∀ {r}, r ∈ Ioo 0 T → ContinuousAt (fun t => lam Vp Vm (t, T)) r := fun hr =>
    (F.dlam hT hr).continuousAt
  have Ypos : ∀ {β r}, 0 < β → 0 < Y (β * lam Vp Vm (r, T)) := fun hβ =>
    (R.pos _ (mul_pos hβ (lam_pos _))).2.2.1
  -- `Y ≤ Ŷ` on `[t, T)`
  have le2 : ∀ r ∈ Ico t T, YY Vp Vm (r, T) ≤ Y (α * lam Vp Vm (r, T)) := by
    have L := F.Y_lt R hA hT hg hT₂ g2 gn hfin key hα hα3
    have Lu : YY Vp Vm (u, T) ≤ Y (α * lam Vp Vm (u, T)) := by
      have m : u ∈ Ioo 0 T := ⟨hu0, huT⟩
      refine le_of_tendsto_of_tendsto ((F.dY hT m).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi u)))
        ((((cY hα).comp (f := fun t => α * lam Vp Vm (t, T)) ((lamc m).const_mul α)).tendsto).mono_left
          (nhdsWithin_le_nhds (s := Ioi u))) ?_
      filter_upwards [Ioo_mem_nhdsGT huT] with r hr using (L r hr).le
    intro r hr
    have hr0 : r ∈ Ioo 0 T := ⟨ht.1.trans_le hr.1, hr.2⟩
    rcases lt_or_ge u r with h | h
    · exact (L r ⟨h, hr.2⟩).le
    obtain ⟨μ, N, hμ, hN, dN, -⟩ := d.exists_N
    obtain ⟨ht1, c1⟩ := d.start h1 hfin p1
    have Nanti : AntitoneOn N (Icc t₁ u) := by
      have hs : Icc t₁ u ⊆ Ioo 0 T := fun x hx => ⟨h1.trans_le hx.1, hx.2.trans_lt huT⟩
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ u) (fun x hx => (dN x (hs hx)).continuousAt.continuousWithinAt)
        (fun x hx => (dN x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(dN x (hs (interior_subset hx))).deriv]
      have hm := (hμ x (hs (interior_subset hx))).le
      rw [interior_Icc] at hx
      exact mul_nonpos_of_nonneg_of_nonpos hm (p2 x hx)
    rcases le_or_gt 0 (cc D A Vp Vm (r, T)) with hc | hc
    · -- `c ≥ 0` on `(0, r]`
      have cp : ∀ x ∈ Ioc 0 r, 0 ≤ cc D A Vp Vm (x, T) := by
        intro x hx
        have hx0 : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_lt hr.2⟩
        rcases le_or_gt x t₁ with h' | h'
        · exact (c1 x ⟨hx.1, h'⟩).le
        · have := Nanti ⟨h'.le, hx.2.trans h⟩ ⟨h'.le.trans hx.2, h⟩ hx.2
          rw [hN, hN] at this
          have h2 := mul_nonneg (hμ r hr0).le hc
          exact nonneg_of_mul_nonneg_right (h2.trans this) (hμ x hx0)
      have an : AntitoneOn (fun x => YY Vp Vm (x, T)) (Icc t r) := by
        have hs : Icc t r ⊆ Ioo 0 T := fun x hx => ⟨ht.1.trans_le hx.1, hx.2.trans_lt hr.2⟩
        refine antitoneOn_of_deriv_nonpos (convex_Icc t r) (fun x hx => (F.dY hT (hs hx)).continuousAt.continuousWithinAt)
          (fun x hx => (F.dY hT (hs (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
        have hx := interior_subset hx
        rw [(F.dY hT (hs hx)).deriv]
        have := mul_nonneg (F.h_pos hT (hs hx)).le (cp x ⟨ht.1.trans_le hx.1, hx.2⟩)
        linarith
      exact ((an ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1).trans hY).trans (Ypos hα).le
    · -- `c < 0` on `[r, u]`
      have hr1 : t₁ < r := by
        by_contra h'
        exact absurd (c1 r ⟨hr0.1, not_lt.1 h'⟩) (not_lt.2 hc.le)
      have hs : Icc r u ⊆ Ioo 0 T := fun x hx => ⟨hr0.1.trans_le hx.1, hx.2.trans_lt huT⟩
      have cn : ∀ x ∈ Icc r u, cc D A Vp Vm (x, T) ≤ 0 := by
        intro x hx
        have := Nanti ⟨hr1.le, h⟩ ⟨hr1.le.trans hx.1, hx.2⟩ hx.1
        rw [hN, hN] at this
        have h2 := mul_nonpos_of_nonneg_of_nonpos (hμ r hr0).le hc.le
        by_contra h3
        exact absurd (this.trans h2) (not_le.2 (mul_pos (hμ x (hs hx)) (not_le.1 h3)))
      have mo : MonotoneOn (fun x => YY Vp Vm (x, T)) (Icc r u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc r u) (fun x hx => (F.dY hT (hs hx)).continuousAt.continuousWithinAt)
          (fun x hx => (F.dY hT (hs (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
        have hx := interior_subset hx
        rw [(F.dY hT (hs hx)).deriv]
        have := mul_nonpos_of_nonneg_of_nonpos (F.h_pos hT (hs hx)).le (cn x hx)
        linarith
      have an : AntitoneOn (fun x => Y (α * lam Vp Vm (x, T))) (Icc r u) := by
        have dd := fun x (hx : x ∈ Icc r u) =>
          F.comp_lam hT (hs hx) hα (R.dY _ (mul_pos hα (lam_pos (Vp := Vp) (Vm := Vm) (x, T))))
        refine antitoneOn_of_deriv_nonpos (convex_Icc r u) (fun x hx => (dd x hx).continuousAt.continuousWithinAt)
          (fun x hx => (dd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [(dd x (interior_subset hx)).deriv]
        have h2 := (R.pos _ (mul_pos hα (lam_pos (Vp := Vp) (Vm := Vm) (x, T)))).2.1
        have : 0 ≤ hh Vp Vm (x, T) ^ 2 * (6 * q (α * lam Vp Vm (x, T))) := by positivity
        linarith
      exact ((mo ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h).trans Lu).trans (an ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h)
  -- `M - M̂` decreases to `0`
  have hs : Ico t T ⊆ Ioo 0 T := fun x hx => ⟨ht.1.trans_le hx.1, hx.2⟩
  have dΔ : ∀ x ∈ Ico t T, HasDerivAt (fun x => MM Vp Vm (x, T) - α ^ 4 * M (α * lam Vp Vm (x, T)))
      (6 * hh Vp Vm (x, T) ^ 2 / lam Vp Vm (x, T) ^ 4 *
        (Real.sinh (2 * YY Vp Vm (x, T)) - Real.sinh (2 * Y (α * lam Vp Vm (x, T))))) x := by
    intro x hx
    have l0 := (lam_pos (Vp := Vp) (Vm := Vm) (x, T)).ne'
    have hm := R.dM _ (mul_pos hα (lam_pos (Vp := Vp) (Vm := Vm) (x, T)))
    refine ((F.dM' hT (hs hx)).sub (((hm.comp x ((F.dlam hT (hs hx)).const_mul α))).const_mul (α ^ 4))).congr_deriv ?_
    field_simp
  have an : AntitoneOn (fun x => MM Vp Vm (x, T) - α ^ 4 * M (α * lam Vp Vm (x, T))) (Ico t T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico t T) (fun x hx => (dΔ x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dΔ x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx := interior_subset hx
    rw [(dΔ x hx).deriv]
    have h2 : Real.sinh (2 * YY Vp Vm (x, T)) ≤ Real.sinh (2 * Y (α * lam Vp Vm (x, T))) :=
      Real.sinh_le_sinh.2 (by linarith [le2 x hx])
    have := lam_pos (Vp := Vp) (Vm := Vm) (x, T)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have lim : Tendsto (fun x => MM Vp Vm (x, T) - α ^ 4 * M (α * lam Vp Vm (x, T))) (𝓝[<] T) (𝓝 0) := by
    have h2 := (F.MM_tip hT).sub ((R.M0.comp (F.lam_tip hT hα)).const_mul (α ^ 4))
    rw [mul_zero, sub_zero] at h2
    refine h2.congr' (Eventually.of_forall fun x => ?_)
    have l0 := (lam_pos (Vp := Vp) (Vm := Vm) (x, T)).ne'
    simp only [Function.comp_apply]
    rw [← hα3]
    field_simp
    ring
  have h0 : 0 ≤ MM Vp Vm (t, T) - α ^ 4 * M (α * lam Vp Vm (t, T)) := by
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with x hx
    exact an ⟨le_rfl, ht.2⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
  have := mul_pos (pow_pos hα 4) (R.pos _ (mul_pos hα (lam_pos (Vp := Vp) (Vm := Vm) (t, T)))).2.2.2
  linarith

end
end Family
end Gasull3.Upper
