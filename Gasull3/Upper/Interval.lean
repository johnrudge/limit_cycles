module

public import Gasull3.Upper.Arc

/-!
# The set of `T` with an arc is an interval

An arc with tip `T ∈ (T₁, T₃)` lies between the arcs with tips `T₁` and `T₃`, so it can be continued
to the `y`-axis.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

/-- Uniform local existence for the scalar equation. -/
theorem local_exists (ς D B f A x₀ z₀ : ℝ) : ∃ ε > 0, ∃ r > 0, ∀ x₁ z₁ : ℝ, |x₁ - x₀| < r →
    |z₁ - z₀| < r → ∃ w : ℝ → ℝ, w x₁ = z₁ ∧
      ∀ x ∈ Ioo (x₁ - ε) (x₁ + ε), HasDerivAt w (Prhs ς D B f A x (w x)) x := by
  have cd : ContDiffAt ℝ 1 (fun P : ℝ × ℝ => ((1, Prhs ς D B f A P.1 P.2) : ℝ × ℝ)) (x₀, z₀) := by
    unfold Prhs; fun_prop
  obtain ⟨ε, hε, a, r, L, K, hr, h⟩ := IsPicardLindelof.of_contDiffAt_one cd
  refine ⟨ε, hε, r, hr, fun x₁ z₁ h1 h2 => ?_⟩
  obtain ⟨α, α0, hα⟩ := (h x₁).exists_eq_forall_mem_Icc_hasDerivWithinAt (x := (x₁, z₁)) (by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨h1.le, h2.le⟩)
  have d : ∀ x ∈ Ioo (x₁ - ε) (x₁ + ε),
      HasDerivAt α (1, Prhs ς D B f A (α x).1 (α x).2) x := fun x hx =>
    (hα x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hm : x₁ ∈ Ioo (x₁ - ε) (x₁ + ε) := ⟨by linarith, by linarith⟩
  have d1 : ∀ x ∈ Ioo (x₁ - ε) (x₁ + ε), HasDerivAt (fun x => (α x).1 - x) 0 x := fun x hx => by
    have h3 : HasDerivAt (fun x => (α x).1) 1 x := (d x hx).fst
    exact (h3.sub (hasDerivAt_id x)).congr_deriv (sub_self 1)
  have e : ∀ x ∈ Ioo (x₁ - ε) (x₁ + ε), (α x).1 = x := by
    intro x hx
    have := (convex_Ioo (x₁ - ε) (x₁ + ε)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun x => (α x).1 - x)
      (fun s hs => (d1 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hs]
        ext; simp [(d1 s hs).deriv]) hx hm
    simp only [show α x₁ = (x₁, z₁) from α0, sub_self] at this
    linarith
  refine ⟨fun x => (α x).2, by simp only [show α x₁ = (x₁, z₁) from α0], fun x hx => ?_⟩
  have : HasDerivAt (fun x => (α x).2) (Prhs ς D B f A (α x).1 (α x).2) x := (d x hx).snd
  rwa [e x hx] at this

/-- Gluing at `c`. -/
theorem glue {ς D B f A c a X : ℝ} {w z : ℝ → ℝ} (hcX : c < X)
    (hw : ∀ x ∈ Icc a c, HasDerivAt w (Prhs ς D B f A x (w x)) x)
    (hz : ∀ x ∈ Ico c X, HasDerivAt z (Prhs ς D B f A x (z x)) x) (h : w c = z c) :
    ∃ u : ℝ → ℝ, (∀ x ∈ Ico a X, HasDerivAt u (Prhs ς D B f A x (u x)) x) ∧ ∀ x, c ≤ x → u x = z x := by
  set u : ℝ → ℝ := fun x => if x ≤ c then w x else z x with hu
  have zl : ∀ x ≤ c, u x = w x := fun x hx => ite_eq_left hx
  have zr : ∀ x, c ≤ x → u x = z x := fun x hx => by
    rcases hx.eq_or_lt with h' | h'
    · rw [← h', zl c le_rfl, h]
    · exact ite_eq_right (not_le.2 h')
  refine ⟨u, fun x hx => ?_, zr⟩
  rcases lt_trichotomy x c with h' | h' | h'
  · rw [zl x h'.le]
    exact (hw x ⟨hx.1, h'.le⟩).congr_of_eventuallyEq ((gt_mem_nhds h').mono fun r hr => zl r (le_of_lt hr))
  · subst h'
    have d1 : HasDerivWithinAt u (Prhs ς D B f A x (u x)) (Iic x) x := by
      rw [zl x le_rfl]
      exact (hw x ⟨hx.1, le_rfl⟩).hasDerivWithinAt.congr (fun r hr => zl r hr) (zl x le_rfl)
    have d2 : HasDerivWithinAt u (Prhs ς D B f A x (u x)) (Ici x) x := by
      rw [zr x le_rfl]
      exact (hz x ⟨le_rfl, hcX⟩).hasDerivWithinAt.congr (fun r hr => zr r hr) (zr x le_rfl)
    have := d1.union d2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [zr x h'.le]
    exact (hz x ⟨h'.le, hx.2⟩).congr_of_eventuallyEq ((lt_mem_nhds h').mono fun r hr => zr r (le_of_lt hr))

/-- If `z' > 0` wherever `z ≥ M`, then `z < M` at the right end gives `z ≤ M`. -/
theorem barrier {ς D B f A a b M : ℝ} {z : ℝ → ℝ}
    (hz : ∀ x ∈ Icc a b, HasDerivAt z (Prhs ς D B f A x (z x)) x) (hb : z b < M)
    (hM : ∀ x ∈ Icc a b, ∀ v, M ≤ v → 0 < Prhs ς D B f A x v) : ∀ x ∈ Icc a b, z x ≤ M := by
  intro x hx
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc x b) ⟨x, le_rfl, hx.2⟩
    (f := z) (fun r hr => (hz r ⟨hx.1.trans hr.1, hr.2⟩).continuousAt.continuousWithinAt)
  have hyM : M < z y := hcon.trans_le (hmax ⟨le_rfl, hx.2⟩)
  have hyb : y < b := lt_of_le_of_ne hy.2 fun e => by rw [e] at hyM; linarith
  have hm : y ∈ Icc a b := ⟨hx.1.trans hy.1, hy.2⟩
  have hd := (hz y hm).hasDerivWithinAt (s := Ioi y)
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hd
  obtain ⟨s, h1, h2⟩ := ((hd.eventually (lt_mem_nhds (hM y hm _ hyM.le))).and (Ioo_mem_nhdsGT hyb)).exists
  rw [slope_def_field] at h1
  have h3 := (div_pos_iff_of_pos_right (sub_pos.2 h2.1)).1 h1
  have := hmax (a := s) ⟨hy.1.trans h2.1.le, h2.2.le⟩
  simp only [mem_ofPred_eq] at this
  linarith

/-- For `x` bounded below, `z' > 0` for large `z`. -/
theorem large (ς D B f A : ℝ) (hς : ς = 1 ∨ ς = -1) {c X : ℝ} (hc : 0 < c) : ∃ M₀, ∀ x ∈ Icc c X, ∀ v,
    M₀ ≤ v → 0 < Prhs ς D B f A x v := by
  set N := |2 * A| + |D| * X ^ 2 + |B| * X + |f| + 1 with hN
  refine ⟨max 1 (N / c ^ 3), fun x hx v hv => ?_⟩
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hv
  have hx0 : 0 < x := hc.trans_le hx.1
  have h1 : N ≤ x ^ 3 * v := by
    have h2 : N / c ^ 3 ≤ v := (le_max_right _ _).trans hv
    have h3 : c ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hc.le hx.1 3
    calc N ≤ c ^ 3 * v := by rw [div_le_iff₀ (by positivity)] at h2; linarith
      _ ≤ x ^ 3 * v := mul_le_mul_of_nonneg_right h3 (by linarith)
  have hv2 : v ≤ v ^ 2 := by nlinarith
  have hv3 : 1 ≤ v ^ 2 := by nlinarith
  have a1 : -(|2 * A| + |D| * X ^ 2) * v ^ 2 ≤ ς * ((2 * A - D * x ^ 2) * v ^ 2) := by
    have hD : |D * x ^ 2| ≤ |D| * X ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hx.2]) (abs_nonneg _)
    have h2 : |2 * A - D * x ^ 2| ≤ |2 * A| + |D| * X ^ 2 := (abs_sub _ _).trans (by linarith)
    have h3 := abs_le.1 h2
    rcases hς with h | h <;> rw [h] <;> nlinarith [h3.1, h3.2]
  have a2 : -(|B| * X) * v ^ 2 ≤ B * x * v := by
    have h2 : |B * x * v| ≤ |B| * X * v ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos (by linarith : 0 < v)]
      have : |B| * x ≤ |B| * X := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
      have : 0 ≤ |B| * x := by positivity
      nlinarith
    linarith [(abs_le.1 h2).1]
  have a3 : -|f| * v ^ 2 ≤ ς * f := by
    have := abs_nonneg f
    have h1 := le_abs_self f
    have h2 := neg_abs_le f
    rcases hς with h | h <;> rw [h] <;> nlinarith
  have a4 : N * v ^ 2 ≤ x ^ 3 * v ^ 3 := by nlinarith [sq_nonneg v]
  have : Prhs ς D B f A x v = x ^ 3 * v ^ 3 + B * x * v + ς * f + ς * ((2 * A - D * x ^ 2) * v ^ 2) := by
    unfold Prhs; ring
  rw [this]
  have : N * v ^ 2 = |2 * A| * v ^ 2 + |D| * X ^ 2 * v ^ 2 + |B| * X * v ^ 2 + |f| * v ^ 2 + v ^ 2 := by
    rw [hN]; ring
  nlinarith

/-- **Between two arcs there is an arc.** -/
theorem arc_between {ς D B f A T₁ T T₃ δ : ℝ} {R : ℝ × ℝ → ℝ} (H : Box ς D B f A T δ R)
    (h0 : 0 < T₁) (h1 : T₁ < T) (h3 : T < T₃) {z₁ z₃ : ℝ → ℝ} (s₁ : Sol ς D B f A T₁ z₁)
    (s₃ : Sol ς D B f A T₃ z₃) : ∃ z, Sol ς D B f A T z := by
  have hd0 : |T - T| < δ := by simpa using H.δ_pos
  have T0 : 0 < T := h0.trans h1
  set X := √(2 * T) with hX
  set X₁ := √(2 * T₁) with hX₁
  have X10 : 0 < X₁ := Real.sqrt_pos.2 (by linarith)
  have hX1 : X₁ < X := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hX3 : X < √(2 * T₃) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have X2 : X ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  -- start in the chart
  obtain ⟨a, ha1, ha2, ha3⟩ : ∃ a, X₁ < a ∧ a < X ∧ T - δ ^ 2 < a ^ 2 / 2 := by
    have : ContinuousAt (fun ξ : ℝ => ξ ^ 2 / 2) X := by fun_prop
    have e1 : ∀ᶠ ξ in 𝓝[<] X, T - δ ^ 2 < ξ ^ 2 / 2 := by
      refine (this.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      simp only; rw [X2]; have := H.δ_pos; nlinarith
    obtain ⟨a, h1, h2⟩ := (e1.and (Ioo_mem_nhdsLT hX1)).exists
    exact ⟨a, h2.1, h2.2, h1⟩
  have a0 : 0 < a := X10.trans ha1
  set P : ℝ → (ℝ → ℝ) → Prop := fun x z =>
    (∀ s ∈ Ico x X, HasDerivAt z (Prhs ς D B f A s (z s)) s) ∧ Tendsto z (𝓝[<] X) atTop with hP
  set S : Set ℝ := {x | x ∈ Icc 0 a ∧ ∃ z, P x z} with hS
  have haS : a ∈ S := ⟨⟨a0.le, le_rfl⟩, zc R ς T, fun s hs =>
    H.ode' hd0 (by nlinarith [hs.1]) (by nlinarith [hs.1, hs.2]) (a0.trans_le hs.1), H.tipz hd0⟩
  -- bounds
  obtain ⟨M₀, hM₀⟩ := large ς D B f A H.sgn (c := X₁ / 2) (X := a) (by linarith)
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc 0 (X₁ / 2)) ⟨0, le_rfl, by linarith⟩
    (f := z₁) (fun x hx => (s₁.ode x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
  set M := max (max M₀ (zc R ς T a + 1)) (z₁ xm) with hM
  have low : ∀ x ∈ Icc 0 a, ∀ z, P x z → ∀ s ∈ Ico x X, 0 < z s := by
    intro x hx z hz s hs
    have := above hz.1 (fun r hr => s₃.ode r ⟨hx.1.trans hr.1, hr.2.trans_lt hX3⟩) hz.2 s hs
    exact (s₃.pos s ⟨hx.1.trans hs.1, hs.2.trans hX3⟩).trans this
  have up : ∀ x ∈ Icc 0 a, ∀ z, P x z → z x ≤ M := by
    intro x hx z hz
    rcases le_total (X₁ / 2) x with h | h
    · have za : z a = zc R ς T a := H.uniq hd0 hz.1 hz.2 hx.2 ha3 (by nlinarith) a0
      refine (barrier (M := max M₀ (zc R ς T a + 1))
        (fun r hr => hz.1 r ⟨hr.1, hr.2.trans_lt ha2⟩) ?_ ?_ x ⟨le_rfl, hx.2⟩).trans (le_max_left _ _)
      · rw [za]; exact (lt_add_one _).trans_le (le_max_right _ _)
      · intro r hr v hv
        exact hM₀ r ⟨h.trans hr.1, hr.2⟩ v ((le_max_left _ _).trans hv)
    · have := above (a := x) (fun r hr => s₁.ode r ⟨hx.1.trans hr.1, hr.2⟩)
        (fun r hr => hz.1 r ⟨hr.1, hr.2.trans_lt hX1⟩) s₁.tip x ⟨le_rfl, by linarith⟩
      exact (this.le.trans (hmax ⟨hx.1, h⟩)).trans (le_max_right _ _)
  -- the infimum of `S`
  have bdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  set xs := sInf S with hxs
  obtain ⟨x, _, xt, xS⟩ := exists_seq_tendsto_sInf ⟨a, haS⟩ bdd
  choose zn hzn using fun n => (xS n).2
  have bd : ∀ n, zn n (x n) ∈ Icc 0 M := fun n =>
    ⟨(low _ (xS n).1 _ (hzn n) _ ⟨le_rfl, (xS n).1.2.trans_lt ha2⟩).le, up _ (xS n).1 _ (hzn n)⟩
  obtain ⟨zs, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq bd
  obtain ⟨ε, hε, r, hr, hloc⟩ := local_exists ς D B f A xs zs
  have e1 := (Metric.tendsto_nhds.1 (xt.comp hφ.tendsto_atTop) (min r (ε / 2)) (by positivity))
  have e2 := Metric.tendsto_nhds.1 hlim r hr
  obtain ⟨n, h4, h5⟩ := (e1.and e2).exists
  simp only [Function.comp_apply, Real.dist_eq] at h4 h5
  set m := φ n
  obtain ⟨w, w0, hw⟩ := hloc (x m) (zn m (x m)) (h4.trans_le (min_le_left _ _)) h5
  set x' := max 0 (x m - ε / 2) with hx'
  have hxm' : x' ≤ x m := max_le (xS m).1.1 (by linarith)
  obtain ⟨u, hu1, hu2⟩ := glue (a := x') ((xS m).1.2.trans_lt ha2)
    (fun s hs => hw s ⟨by linarith [(le_max_right 0 (x m - ε / 2)).trans hs.1], by linarith [hs.2]⟩)
    (hzn m).1 w0
  have hPu : P x' u := ⟨hu1, (hzn m).2.congr' (by
    filter_upwards [Ioo_mem_nhdsLT ((xS m).1.2.trans_lt ha2)] with s hs using (hu2 s hs.1.le).symm)⟩
  have hx'S : x' ∈ S := ⟨⟨le_max_left _ _, hxm'.trans (xS m).1.2⟩, u, hPu⟩
  have hx'0 : x' = 0 := by
    have a1 : xs ≤ x' := csInf_le bdd hx'S
    have a2 := (abs_lt.1 (h4.trans_le (min_le_right _ _))).2
    rcases max_choice 0 (x m - ε / 2) with h | h
    · exact h
    · rw [hx', h] at a1; linarith
  rw [hx'0] at hPu hx'S
  exact ⟨u, hPu.1, low 0 hx'S.1 u hPu, hPu.2⟩

end Gasull3.Upper
