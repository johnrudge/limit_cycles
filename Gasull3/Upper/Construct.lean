module

public import Gasull3.Upper.Arc
public import Gasull3.Upper.Solutions

/-! # The two branches, constructed from the planar flow -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper

/-- The `T > 0` for which the arc from the tip `√(2T)` reaches the `y`-axis. -/
def arcs (ς D B f A : ℝ) : Set ℝ := {T | 0 < T ∧ ∃ z, Sol ς D B f A T z}

open Classical in
/-- The arc with tip `√(2T)`. -/
noncomputable def zz (ς D B f A T : ℝ) : ℝ → ℝ :=
  if h : ∃ z, Sol ς D B f A T z then h.choose else 0

lemma zz_sol {ς D B f A T : ℝ} (h : ∃ z, Sol ς D B f A T z) : Sol ς D B f A T (zz ς D B f A T) := by
  unfold zz; rw [dite_eq_left h]; exact h.choose_spec

/-- `V(t, T) = x z(x)` with `x = √(2t)`. -/
noncomputable def VV (ς D B f A : ℝ) (p : ℝ × ℝ) : ℝ := √(2 * p.1) * zz ς D B f A p.2 √(2 * p.1)

lemma exists_box (D B f A : ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀) : ∃ R δ, Sm R (0, T₀) ∧
    Box 1 D B f A T₀ δ R ∧ Box (-1) D B f A T₀ δ R := by
  obtain ⟨R, δ, h1, h2, h3, h4, h5, h6⟩ := tip_box D B f A hT₀
  exact ⟨R, δ, (h5 0 T₀ (by simpa using h1) (by simpa using h1)).1,
    ⟨Or.inl rfl, h1, h2, h3, h4, h5, h6 1 (Or.inl rfl)⟩,
    ⟨Or.inr rfl, h1, h2, h3, h4, h5, h6 (-1) (Or.inr rfl)⟩⟩

section
variable {ς D B f A T₀ δ : ℝ} {R : ℝ × ℝ → ℝ}

lemma arcs_nhds (H : Box ς D B f A T₀ δ R) (h : T₀ ∈ arcs ς D B f A) :
    ∀ᶠ T in 𝓝 T₀, T ∈ arcs ς D B f A := by
  have hX : (0 : ℝ) ∈ Ico 0 √(2 * T₀) := ⟨le_rfl, Real.sqrt_pos.2 (by linarith [h.1])⟩
  filter_upwards [(arc_local H (zz_sol h.2) hX).1, lt_mem_nhds h.1] with T a b using ⟨b, a⟩

lemma rt_mem {t T : ℝ} (ht : t ∈ Ioo 0 T) : √(2 * t) ∈ Ico 0 √(2 * T) :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt (by linarith [ht.1]) (by linarith [ht.2])⟩

lemma VV_sm (H : Box ς D B f A T₀ δ R) (h : T₀ ∈ arcs ς D B f A) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    Sm (VV ς D B f A) (t, T₀) := by
  obtain ⟨_, Z, sZ, _, hZ⟩ := arc_local H (zz_sol h.2) (rt_mem ht)
  have s1 : ContDiffAt ℝ ω (fun p : ℝ × ℝ => √(2 * p.1)) (t, T₀) :=
    (contDiffAt_const.mul contDiffAt_fst).sqrt (by have := ht.1; simp only; positivity)
  have sκ : ContDiffAt ℝ ω (fun p : ℝ × ℝ => ((√(2 * p.1), p.2) : ℝ × ℝ)) (t, T₀) :=
    s1.prodMk contDiffAt_snd
  refine (s1.mul (ContDiffAt.comp (g := Z) (t, T₀) sZ sκ)).congr_of_eventuallyEq ?_
  filter_upwards [sκ.continuousAt.tendsto.eventually hZ,
    (continuous_snd.tendsto ((t, T₀) : ℝ × ℝ)).eventually (arcs_nhds H h)] with p h1 h2
  simp only [VV, Function.comp_apply]
  rw [h1 (Real.sqrt_nonneg _) _ (zz_sol h2.2)]

lemma VV_pos (h : T₀ ∈ arcs ς D B f A) {t : ℝ} (ht : t ∈ Ioo 0 T₀) : 0 < VV ς D B f A (t, T₀) :=
  mul_pos (Real.sqrt_pos.2 (by linarith [ht.1])) ((zz_sol h.2).pos _ (rt_mem ht))

lemma VV_ode (h : T₀ ∈ arcs ς D B f A) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (fun s => VV ς D B f A (s, T₀)) (VV ς D B f A (t, T₀) ^ 3 +
      bet B t * VV ς D B f A (t, T₀) + ς * (f - LL D A t * VV ς D B f A (t, T₀) ^ 2)) t := by
  have ht0 : 0 < 2 * t := by linarith [ht.1]
  have hx : 0 < √(2 * t) := Real.sqrt_pos.2 ht0
  have d1 : HasDerivAt (fun s => √(2 * s)) (1 / √(2 * t)) t := by
    refine (((hasDerivAt_id t).const_mul 2).sqrt ht0.ne').congr_deriv ?_
    simp only [id]; field_simp
  have d2 := (zz_sol h.2).ode _ (rt_mem ht)
  refine (d1.mul (HasDerivAt.comp (h₂ := zz ς D B f A T₀) t d2 d1)).congr_deriv ?_
  have e : t = √(2 * t) ^ 2 / 2 := by rw [Real.sq_sqrt ht0.le]; ring
  simp only [VV, Function.comp_apply, Prhs, bet, LL]
  set x := √(2 * t)
  rw [show B + 1 / (2 * t) = B + 1 / x ^ 2 by rw [e]; congr 2; ring,
    show D - A / t = D - 2 * A / x ^ 2 by rw [e]; field_simp]
  field_simp
  ring

lemma VV_tip (H : Box ς D B f A T₀ δ R) (h : T₀ ∈ arcs ς D B f A) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T₀), 0 < p.1 →
      VV ς D B f A (p.2 - p.1 ^ 2, p.2) = R (ς * p.1, p.2) / p.1 := by
  have c : ContinuousAt (fun T' => |T' - T₀|) T₀ := by fun_prop
  filter_upwards [(continuous_fst.tendsto ((0, T₀) : ℝ × ℝ)).eventually (gt_mem_nhds H.δ_pos),
    (continuous_snd.tendsto ((0, T₀) : ℝ × ℝ)).eventually (arcs_nhds H h),
    (continuous_snd.tendsto ((0, T₀) : ℝ × ℝ)).eventually
      (c.eventually (gt_mem_nhds (by simpa using H.δ_pos)))] with p h1 h2 h3 hp
  obtain ⟨s, T⟩ := p
  simp only at h1 h2 h3 hp ⊢
  have hs2 : s ^ 2 < δ ^ 2 := by nlinarith
  have hT := (H.Tpos h3).2.1
  have hpos : 0 < 2 * (T - s ^ 2) := by nlinarith [sq_nonneg δ]
  have hξ := Real.sqrt_pos.2 hpos
  have e : √(2 * (T - s ^ 2)) ^ 2 / 2 = T - s ^ 2 := by rw [Real.sq_sqrt hpos.le]; ring
  have sl := zz_sol h2.2
  have := H.uniq h3 sl.ode sl.tip hξ.le (by rw [e]; linarith) (by rw [e]; nlinarith) hξ
  simp only [VV]
  rw [this, zc, e, sub_sub_cancel, Real.sqrt_sq hp.le]
  field_simp

lemma VV_zero (H : Box ς D B f A T₀ δ R) (h : T₀ ∈ arcs ς D B f A) :
    ∃ Z, ZeroChart (VV ς D B f A) Z T₀ := by
  have hX : (0 : ℝ) ∈ Ico 0 √(2 * T₀) := ⟨le_rfl, Real.sqrt_pos.2 (by linarith [h.1])⟩
  obtain ⟨_, Z, sZ, Z0, hZ⟩ := arc_local H (zz_sol h.2) hX
  refine ⟨Z, sZ, by rw [Z0]; exact (zz_sol h.2).pos _ hX, ?_⟩
  filter_upwards [hZ, (continuous_snd.tendsto ((0, T₀) : ℝ × ℝ)).eventually (arcs_nhds H h)]
    with p h1 h2 hp
  simp only [VV]
  rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq hp.le, h1 hp.le _ (zz_sol h2.2)]

end

/-- **The branches form a `Family`**, on any open interval `I` of `T` for which both arcs exist. -/
theorem family {D B f A : ℝ} {I : Set ℝ} (hI : IsOpen I) (ho : I.OrdConnected)
    (h1 : I ⊆ arcs 1 D B f A) (h2 : I ⊆ arcs (-1) D B f A) :
    Family D B f A I (VV 1 D B f A) (VV (-1) D B f A) := by
  have br : ∀ ς, I ⊆ arcs ς D B f A → (∀ T ∈ I, ∃ R δ, Box ς D B f A T δ R) →
      Branch ς D B f A I (VV ς D B f A) := fun ς h hb =>
    { I_open := hI
      I_pos := fun T hT => (h hT).1
      sm := fun T hT t ht => by obtain ⟨R, δ, H⟩ := hb T hT; exact VV_sm H (h hT) ht
      pos := fun T hT t ht => VV_pos (h hT) ht
      ode := fun T hT t ht => by
        obtain ⟨R, δ, H⟩ := hb T hT
        exact (hasDerivAt_x (p := (t, T)) (VV_sm H (h hT) ht).diff).unique (VV_ode (h hT) ht) }
  refine ⟨ho, br 1 h1 fun T hT => ?_, br (-1) h2 fun T hT => ?_, fun T hT => ?_, fun T hT => ?_,
    fun T hT => ?_⟩ <;> obtain ⟨R, δ, sR, H1, H2⟩ := exists_box D B f A (h1 hT).1
  · exact ⟨R, δ, H1⟩
  · exact ⟨R, δ, H2⟩
  · refine ⟨R, ⟨sR, H1.R_pos, ?_⟩, ⟨?_, by simpa using H1.R_pos, ?_⟩⟩
    · filter_upwards [VV_tip H1 (h1 hT)] with p hp h0
      rw [hp h0, one_mul]
    · exact ContDiffAt.comp (g := R) (f := fun p : ℝ × ℝ => ((-p.1, p.2) : ℝ × ℝ)) (0, T)
        (by simpa using sR) (contDiffAt_fst.neg.prodMk contDiffAt_snd)
    · filter_upwards [VV_tip H2 (h2 hT)] with p hp h0
      rw [hp h0, neg_one_mul]
  · exact VV_zero H1 (h1 hT)
  · exact VV_zero H2 (h2 hT)

end Gasull3.Upper
