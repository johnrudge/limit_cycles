module

public import Gasull3.Upper.Half
public import Gasull3.Defs

/-! # Periodic orbits give zeros of `Δ` -/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- A nonconstant periodic solution. -/
structure Per (D B f A : ℝ) (P : ℝ → ℝ × ℝ) (τ : ℝ) : Prop where
  pos : 0 < τ
  sol : ∀ t, HasDerivAt P (fld D B f A (P t)) t
  per : Function.Periodic P τ
  nc : ∃ s t, P s ≠ P t

variable {D B f A τ : ℝ} {P : ℝ → ℝ × ℝ}

lemma Per.neg (h : Per D B f A P τ) : Per D B f A (fun t => -P t) τ :=
  ⟨h.pos, fun t => sol_neg (h.sol t), fun t => by simp only [h.per t], by
    obtain ⟨s, t, e⟩ := h.nc; exact ⟨s, t, fun k => e (neg_injective k)⟩⟩

lemma Per.rev (h : Per D B f A P τ) :
    Per (-D) B (-f) (-A) (fun t => ((P (-t)).1, -(P (-t)).2)) τ :=
  ⟨h.pos, fun t => sol_rev (h.sol (-t)), fun t => by
    have := h.per (-(t + τ))
    rw [show -(t + τ) + τ = -t by ring] at this
    simp only [this], by
    obtain ⟨s, t, e⟩ := h.nc
    refine ⟨-s, -t, fun k => e ?_⟩
    simp only [neg_neg, Prod.mk.injEq, neg_inj] at k
    exact Prod.ext k.1 k.2⟩

lemma Per.dx (h : Per D B f A P τ) (t : ℝ) : HasDerivAt (fun t => (P t).1) (P t).2 t := (h.sol t).fst
lemma Per.dy (h : Per D B f A P τ) (t : ℝ) :
    HasDerivAt (fun t => (P t).2) (gg D B f A (P t).1 (P t).2) t := (h.sol t).snd

/-- A periodic solution never vanishes. -/
lemma Per.ne_zero (h : Per D B f A P τ) (t : ℝ) : P t ≠ 0 := by
  intro h0
  have hz : ∀ r, P r = 0 := fun r => by
    -- move `t` to the right of `r`
    obtain ⟨n, hn⟩ := exists_nat_gt ((r - t) / τ)
    have hr : r ≤ t + n * τ := by
      have := (div_lt_iff₀ h.pos).1 hn; linarith
    have e : P (t + n * τ) = 0 := by rw [(h.per.nat_mul n) t]; exact h0
    exact plane_unique_left (Q := fun _ => 0) (fun s _ => h.sol s)
      (fun s _ => by simp only [fld_zero]; exact hasDerivAt_const _ _) e ⟨le_rfl, hr⟩
  obtain ⟨s, u, e⟩ := h.nc
  exact e ((hz s).trans (hz u).symm)

/-- The rightmost point is `(X, 0)` with `X > 0`. -/
theorem Per.exists_max (h : Per D B f A P τ) : ∃ t₀ X, 0 < X ∧ P t₀ = (X, 0) ∧ ∀ t, (P t).1 ≤ X := by
  have cx : Continuous fun t => (P t).1 := continuous_iff_continuousAt.2 fun t => (h.dx t).continuousAt
  obtain ⟨t₀, _, hm⟩ := isCompact_Icc.exists_isMaxOn (s := Icc 0 τ) ⟨0, le_rfl, h.pos.le⟩ cx.continuousOn
  have hmax : ∀ t, (P t).1 ≤ (P t₀).1 := fun t => by
    obtain ⟨s, hs, e⟩ := h.per.exists_mem_Ico₀ h.pos t
    rw [e]; exact hm ⟨hs.1, hs.2.le⟩
  have y0 : (P t₀).2 = 0 :=
    (IsLocalMax.hasDerivAt_eq_zero (f := fun t => (P t).1) (Eventually.of_forall hmax) (h.dx t₀))
  refine ⟨t₀, (P t₀).1, ?_, Prod.ext rfl y0, hmax⟩
  by_contra hc
  rcases (not_lt.1 hc).eq_or_lt with h1 | h1
  · exact h.ne_zero t₀ (Prod.ext h1 y0)
  -- `y' > 0`, so `x` increases after `t₀`
  have hd := h.dy t₀
  have hpos : 0 < gg D B f A (P t₀).1 (P t₀).2 := by
    rw [y0]; simp only [gg]
    have : 0 < (-(P t₀).1) ^ 3 := pow_pos (by linarith) 3
    nlinarith
  have hs := hd.hasDerivWithinAt (s := Ioi t₀)
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hs
  have hev := hs.eventually (lt_mem_nhds hpos)
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hb : t₀ < b := hb
  have ypos : ∀ t ∈ Ioo t₀ b, 0 < (P t).2 := fun t ht => by
    have h2 : 0 < slope (fun t => (P t).2) t₀ t := hb' ht
    rw [slope_def_field, y0, sub_zero] at h2
    exact (div_pos_iff_of_pos_right (sub_pos.2 ht.1)).1 h2
  have mono : StrictMonoOn (fun t => (P t).1) (Icc t₀ b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cx.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(h.dx t).deriv]; exact ypos t ht
  have := mono ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb
  exact absurd (hmax b) (not_le.2 this)

/-- **Half a turn.** From `(X, 0)`, `X > 0`, the orbit reaches some `(-X', 0)`, and the two arcs meet
on the `y`-axis. -/
theorem Per.turn (h : Per D B f A P τ) {t₀ X X₂ : ℝ} (hX : 0 < X) (h0 : P t₀ = (X, 0))
    (hmin : ∀ t, -X₂ ≤ (P t).1) : ∃ X', 0 < X' ∧ X' ≤ X₂ ∧ ∃ z w, Sol 1 D B f A (X ^ 2 / 2) z ∧
      Sol (-1) D B f A (X' ^ 2 / 2) w ∧ z 0 = w 0 := by
  -- a later time with `x < 0`
  obtain ⟨u, Xu, hXu, hu, _⟩ := h.neg.exists_max
  have hu1 : (P u).1 < 0 := by
    have := congrArg Prod.fst hu; simp only [Prod.fst_neg] at this; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ - u) / τ)
  have hlt : t₀ < u + n * τ := by have := (div_lt_iff₀ h.pos).1 hn; linarith
  obtain ⟨t₁, ht₁, z, hz, e1, _, xp⟩ := half_arc hlt (fun t _ => h.sol t) h0 hX
    (by rw [(h.per.nat_mul n) u]; exact hu1)
  have x1 : (P t₁).1 = 0 := by rw [e1]
  have zp : 0 < z 0 := hz.pos 0 ⟨le_rfl, Real.sqrt_pos.2 (by positivity)⟩
  have y1 : (P t₁).2 < 0 := by
    rw [e1]; have := one_div_pos.2 zp; simp only; linarith
  have cy : Continuous fun t => (P t).2 := continuous_iff_continuousAt.2 fun t => (h.dy t).continuousAt
  -- the next time with `y = 0`
  have hne : (Icc t₁ (t₁ + τ) ∩ (fun t => (P t).2) ⁻¹' Ici 0).Nonempty := by
    by_contra hc
    have an := strictAnti_of (fun t _ => h.dx t) (a := t₁) (b := t₁ + τ) fun t ht => by
      by_contra h2
      exact hc ⟨t, ⟨ht.1.le, ht.2.le⟩, not_lt.1 h2⟩
    have hl : t₁ < t₁ + τ := by linarith [h.pos]
    have := an ⟨le_rfl, hl.le⟩ ⟨hl.le, le_rfl⟩ hl
    simp only [h.per t₁] at this
    exact lt_irrefl _ this
  obtain ⟨t₂, ⟨m2, y2⟩, hl⟩ :=
    (isCompact_Icc.inter_right (isClosed_Ici.preimage cy)).exists_isLeast hne
  have y2 : 0 ≤ (P t₂).2 := y2
  have h12 : t₁ < t₂ := lt_of_le_of_ne m2.1 fun e => by rw [← e] at y2; linarith
  have yn : ∀ t ∈ Ico t₁ t₂, (P t).2 < 0 := fun t ht => by
    by_contra hc
    exact absurd (hl ⟨⟨ht.1, ht.2.le.trans m2.2⟩, not_lt.1 hc⟩) (not_le.2 ht.2)
  have y20 : (P t₂).2 = 0 := by
    refine le_antisymm ?_ y2
    refine le_of_tendsto (cy.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₂))) ?_
    filter_upwards [Ioo_mem_nhdsLT h12] with t ht using (yn t ⟨ht.1.le, ht.2⟩).le
  have an := strictAnti_of (fun t _ => h.dx t) (a := t₁) (b := t₂) fun t ht => yn t ⟨ht.1.le, ht.2⟩
  have xn : ∀ t ∈ Ioc t₁ t₂, (P t).1 < 0 := fun t ht => by
    have := an ⟨le_rfl, h12.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    simp only [x1] at this; exact this
  have hX' : 0 < -(P t₂).1 := by linarith [xn t₂ ⟨h12, le_rfl⟩]
  refine ⟨-(P t₂).1, hX', by linarith [hmin t₂], z, ?_⟩
  -- the second arc, reversed
  have hr := h.neg.rev
  obtain ⟨s₁, hs₁, w, hw, e2, _, xq⟩ := half_arc (t₀ := -t₂) (ts := -t₀) (X := -(P t₂).1)
    (by linarith [ht₁.1]) (fun t _ => hr.sol t)
    (by simp only [neg_neg, Prod.fst_neg, Prod.snd_neg, y20]) hX'
    (by simp only [neg_neg, Prod.fst_neg, h0]; linarith)
  simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, Prod.mk.injEq] at e2 xq
  have es : -s₁ = t₁ := by
    rcases lt_trichotomy (-s₁) t₁ with k | k | k
    · have := xp (-s₁) ⟨by linarith [hs₁.2], k⟩
      linarith [e2.1]
    · exact k
    · have := xn (-s₁) ⟨k, by linarith [hs₁.1]⟩
      linarith [e2.1]
  refine ⟨w, hz, sol_flip hw, ?_⟩
  have h3 := e2.2
  rw [es, e1] at h3
  simp only [neg_inj, one_div, inv_inj] at h3
  exact h3

/-- **Periodic orbits give zeros of `Δ`**, and are symmetric. -/
theorem Per.zero (h : Per D B f A P τ) {t₀ X : ℝ} (hX : 0 < X) (h0 : P t₀ = (X, 0))
    (hmax : ∀ t, (P t).1 ≤ X) :
    X ^ 2 / 2 ∈ dom D B f A ∧ Del D B f A (X ^ 2 / 2) = 0 := by
  obtain ⟨t₂, X₂, hX₂, h2, hmax2⟩ := h.neg.exists_max
  have a1 : ∀ t, -X₂ ≤ (P t).1 := fun t => by have := hmax2 t; simp only [Prod.fst_neg] at this; linarith
  have a2 : ∀ t, -X ≤ (-P t).1 := fun t => by simp only [Prod.fst_neg]; linarith [hmax t]
  have r1 : (fun t => ((P (-t)).1, -(P (-t)).2)) (-t₀) = (X, 0) := by simp [h0]
  have r2 : (fun t => ((-P (-t)).1, -(-P (-t)).2)) (-t₂) = (X₂, 0) := by
    have : -P t₂ = (X₂, 0) := h2
    simp [this]
  obtain ⟨X3, p3, l3, z1, w3, s1, s3, e13⟩ := h.turn hX h0 a1
  obtain ⟨X4, p4, l4, z2, w4, s2, s4, e24⟩ := h.neg.turn hX₂ h2 a2
  obtain ⟨X5, p5, l5, w1, z5, s1', s5, e15⟩ := h.rev.turn hX r1 (fun t => a1 (-t))
  obtain ⟨X6, p6, l6, w2, z6, s2', s6, e26⟩ := h.neg.rev.turn hX₂ r2 (fun t => a2 (-t))
  have f1 : ∀ {T : ℝ} {z}, Sol (-1) (-D) B (-f) (-A) T z → Sol 1 D B f A T z := fun {T z} h => by
    refine ⟨fun x hx => (h.ode x hx).congr_deriv ?_, h.pos, h.tip⟩
    simp only [Prhs]; ring
  have s1' := sol_flip s1'
  have s2' := sol_flip s2'
  have s5 := f1 s5
  have s6 := f1 s6
  -- comparison: smaller tips give larger values
  have cmp : ∀ {ς a b : ℝ} {z w : ℝ → ℝ}, (ς = 1 ∨ ς = -1) → 0 < a → a ≤ b →
      Sol ς D B f A (a ^ 2 / 2) z → Sol ς D B f A (b ^ 2 / 2) w → w 0 ≤ z 0 := by
    intro ς a b z w hς ha hab hz hw
    rcases hab.eq_or_lt with rfl | hab
    · exact (sol_unique hς (by positivity) hw hz).le
    · exact (sol_lt (by positivity) (by nlinarith) hz hw).le
  have cl : ∀ {ς a b : ℝ} {z w : ℝ → ℝ}, 0 < a → a < b →
      Sol ς D B f A (a ^ 2 / 2) z → Sol ς D B f A (b ^ 2 / 2) w → w 0 < z 0 :=
    fun ha hab hz hw => sol_lt (by positivity) (by nlinarith) hz hw
  have i1 := cmp (Or.inr rfl) p3 l3 s3 s2'
  have i2 := cmp (Or.inl rfl) p6 l6 s6 s1
  have i3 := cmp (Or.inr rfl) p4 l4 s4 s1'
  have i4 := cmp (Or.inl rfl) p5 l5 s5 s2
  have E1 : z1 0 = w2 0 := by linarith
  have E2 : z2 0 = w1 0 := by linarith
  have hXX : X = X₂ := by
    rcases lt_trichotomy X X₂ with k | k | k
    · have := cl hX k s1 s2; have := cl hX k s1' s2'; linarith
    · exact k
    · have := cl hX₂ k s2 s1; have := cl hX₂ k s2' s1'; linarith
  subst hXX
  have hT : X ^ 2 / 2 ∈ dom D B f A := ⟨⟨by positivity, z1, s1⟩, ⟨by positivity, w1, s1'⟩⟩
  refine ⟨hT, ?_⟩
  rw [Del_eq hT s1 s1', E1, sol_unique (Or.inr rfl) (by positivity) s2' s1']
  simp

/-- `fld` is the vector field; a periodic orbit gives `Per`. -/
lemma per_of_orbit {O : Set (ℝ × ℝ)} (h : IsPeriodicOrbit (fld D B f A) O) :
    ∃ P τ, Per D B f A P τ ∧ O = range P := by
  obtain ⟨P, τ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨P, τ, ⟨h1, h2, h3, h4⟩, h5⟩

/-- Two periodic orbits with a common point are equal. -/
theorem range_eq {Q : ℝ → ℝ × ℝ} {τ' a b : ℝ} (h : Per D B f A P τ) (h' : Per D B f A Q τ')
    (e : P a = Q b) : range P = range Q := by
  have key : ∀ {P Q : ℝ → ℝ × ℝ} {τ τ' a b : ℝ}, Per D B f A P τ → Per D B f A Q τ' → P a = Q b →
      range P ⊆ range Q := by
    rintro P Q τ τ' a b h h' e _ ⟨r, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((r - a) / τ)
    have hr : r ≤ a + n * τ := by have := (div_lt_iff₀ h.pos).1 hn; linarith
    have hs : ∀ t, HasDerivAt (fun t => Q (t + (b - (a + n * τ))))
        (fld D B f A (Q (t + (b - (a + n * τ))))) t := fun t =>
      HasDerivAt.comp_add_const t (b - (a + n * τ)) (h'.sol _)
    have := plane_unique_left (fun s _ => h.sol s) (fun s _ => hs s)
      (show P (a + n * τ) = Q (a + n * τ + (b - (a + n * τ))) by
        rw [(h.per.nat_mul n) a, e]; congr 1; ring) (show r ∈ Icc r (a + n * τ) from ⟨le_rfl, hr⟩)
    exact ⟨_, this.symm⟩
  exact (key h h' e).antisymm (key h' h e.symm)

end Gasull3.Upper
