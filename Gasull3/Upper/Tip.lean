module

public import Gasull3.Upper.Family

/-! # Limits at the tip -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace Gasull3.Upper

lemma tendsto_flip (T : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ((-p.1, p.2) : ℝ × ℝ)) (𝓝 (0, T)) (𝓝 (0, T)) := by
  have : ContinuousAt (fun p : ℝ × ℝ => ((-p.1, p.2) : ℝ × ℝ)) (0, T) := by fun_prop
  simpa using this.tendsto

lemma KK_flip {R : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : Sm R (-p.1, p.2)) :
    KK (fun p => R (-p.1, p.2)) p = KK R (-p.1, p.2) := by
  have h' : DifferentiableAt ℝ (fun p : ℝ × ℝ => R (-p.1, p.2)) p :=
    DifferentiableAt.comp (g := R) (f := fun p : ℝ × ℝ => ((-p.1, p.2) : ℝ × ℝ)) p h.diff
      (by fun_prop)
  have a := (hasDerivAt_x h').unique (chain h.diff (hasDerivAt_neg p.1) (hasDerivAt_const p.1 p.2) rfl)
  have b := (hasDerivAt_y h').unique (chain h.diff (hasDerivAt_const p.2 (-p.1)) (hasDerivAt_id p.2) rfl)
  unfold KK
  rw [a, b]; ring

lemma Sm.KK {R : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : Sm R p) : Sm (KK R) p := by
  have h1 := h.dx
  have h2 := h.dy
  have f1 : Sm (fun p : ℝ × ℝ => p.1) p := contDiffAt_fst
  exact (h.sub (f1.mul h1)).sub ((contDiffAt_const.mul (f1.pow 2)).mul h2)

lemma dx_KK_zero {R : ℝ × ℝ → ℝ} {T : ℝ} (h : Sm R (0, T)) : dx (KK R) (0, T) = 0 := by
  have d0 := hasDerivAt_x h.diff
  have d1 := hasDerivAt_x h.dx.diff
  have d2 := hasDerivAt_x h.dy.diff
  have e := (d0.sub ((hasDerivAt_id (0 : ℝ)).mul d1)).sub
    (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2).mul d2)
  have := (hasDerivAt_x h.KK.diff).unique e
  rw [this]; simp

namespace Family

variable {D B f A : ℝ} {I : Set ℝ} {Vp Vm : ℝ × ℝ → ℝ} {T t : ℝ}

theorem tip_limits (F : Family D B f A I Vp Vm) (hT : T ∈ I) :
    Tendsto (fun t => YY Vp Vm (t, T)) (𝓝[<] T) (𝓝 0) ∧
    Tendsto (fun t => W Vp Vm (t, T)) (𝓝[<] T) (𝓝 0) ∧
    Tendsto (fun t => cc D A Vp Vm (t, T)) (𝓝[<] T) (𝓝 0) ∧
    Tendsto (fun t => hh Vp Vm (t, T)) (𝓝[<] T) atTop := by
  obtain ⟨R, hRp, hRm⟩ := F.tip T hT
  set R' : ℝ × ℝ → ℝ := fun p => R (-p.1, p.2) with hR'
  set a := KK R with ha
  set b := KK R' with hb
  have sa : Sm a (0, T) := hRp.1.KK
  have sb : Sm b (0, T) := hRm.1.KK
  have r0 := hRp.2.1
  have r0' := hRm.2.1
  have a0 : 0 < a (0, T) := by simpa [ha, KK] using r0
  have b0 : 0 < b (0, T) := by simpa [hb, KK] using r0'
  have eab : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), b p = a (-p.1, p.2) := by
    filter_upwards [(tendsto_flip T).eventually hRp.1.ev] with p hp using KK_flip hp
  set Ψ : ℝ × ℝ → ℝ := fun p => (Real.log (b p) - Real.log (a p)) / 2 with hΨ
  have sΨ : Sm Ψ (0, T) := ((sb.log b0.ne').sub (sa.log a0.ne')).div_const 2
  have eY : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < p.1 → YY Vp Vm (p.2 - p.1 ^ 2, p.2) = Ψ p := by
    filter_upwards [F.bp.q_tip hT hRp, F.bm.q_tip hT hRm, sa.continuousAt.eventually (lt_mem_nhds a0),
      sb.continuousAt.eventually (lt_mem_nhds b0)] with p h1 h2 h3 h4 hp
    have hp3 : (2 * p.1 ^ 3) ≠ 0 := by positivity
    simp only [YY, hΨ]
    rw [h1 hp, h2 hp, Real.log_div h4.ne' hp3, Real.log_div h3.ne' hp3]
    ring
  have eYd : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, T), 0 < p.1 →
      DifferentiableAt ℝ (YY Vp Vm) (p.2 - p.1 ^ 2, p.2) := by
    filter_upwards [F.bp.ev_tip hT] with p h hp
    exact (F.smY (h hp).1 (h hp).2).diff
  have eD := d_tip eY sΨ eYd
  -- derivatives of `Ψ` at `(0, T)`
  have dxΨ0 : dx Ψ (0, T) = 0 := by
    have d1 := (((hasDerivAt_x sb.diff).log b0.ne').sub ((hasDerivAt_x sa.diff).log a0.ne')).div_const 2
    rw [(hasDerivAt_x sΨ.diff).unique d1, ha, hb, dx_KK_zero hRp.1, dx_KK_zero hRm.1]; simp
  have dyΨ0 : dy Ψ (0, T) = 0 := by
    have ev : (fun r => Ψ (0, r)) =ᶠ[𝓝 T] fun _ => 0 := by
      filter_upwards [(tendsto_vert T).eventually eab] with r hr
      simp only [hΨ]; rw [hr]; simp
    exact (hasDerivAt_y sΨ.diff).unique ((hasDerivAt_const T (0 : ℝ)).congr_of_eventuallyEq ev)
  -- symmetry in `σ`
  have line : Tendsto (fun s : ℝ => ((s, T) : ℝ × ℝ)) (𝓝 0) (𝓝 (0, T)) := by
    have : ContinuousAt (fun s : ℝ => ((s, T) : ℝ × ℝ)) 0 := by fun_prop
    exact this.tendsto
  have nline : Tendsto (fun s : ℝ => ((-s, T) : ℝ × ℝ)) (𝓝 0) (𝓝 (0, T)) := by
    have : ContinuousAt (fun s : ℝ => ((-s, T) : ℝ × ℝ)) 0 := by fun_prop
    simpa using this.tendsto
  have sym : ∀ᶠ s in 𝓝 (0 : ℝ), b (-s, T) = a (s, T) ∧ b (s, T) = a (-s, T) := by
    filter_upwards [line.eventually eab, nline.eventually eab] with s h1 h2
    exact ⟨by simpa using h2, h1⟩
  have oddΨ : ∀ᶠ s in 𝓝 (0 : ℝ), Ψ (-s, T) = -Ψ (s, T) := by
    filter_upwards [sym] with s hs
    simp only [hΨ]; rw [hs.1, hs.2]; ring
  have oddφ : ∀ᶠ s in 𝓝 (0 : ℝ), b (-s, T) - a (-s, T) = -(b (s, T) - a (s, T)) := by
    filter_upwards [sym] with s hs
    rw [hs.1, hs.2]; ring
  have dline : ∀ {G : ℝ × ℝ → ℝ}, Sm G (0, T) → DifferentiableAt ℝ (fun s => G (s, T)) 0 :=
    fun h => (hasDerivAt_x h.diff).differentiableAt
  obtain ⟨l1, _⟩ := odd_small (g := fun s => Ψ (s, T)) (g' := fun s => dx Ψ (s, T))
    ((line.eventually sΨ.ev).mono fun s hs => hasDerivAt_x hs.diff) (dline sΨ.dx) dxΨ0 oddΨ
  obtain ⟨_, l2⟩ := odd_small (g := fun s => b (s, T) - a (s, T))
    (g' := fun s => dx b (s, T) - dx a (s, T))
    (((line.eventually sb.ev).and (line.eventually sa.ev)).mono fun s hs =>
      (hasDerivAt_x hs.1.diff).sub (hasDerivAt_x hs.2.diff))
    ((dline sb.dx).sub (dline sa.dx))
    (by simp only [ha, hb]; rw [dx_KK_zero hRp.1, dx_KK_zero hRm.1]; simp) oddφ
  have lt := tendsto_line T
  have lR := hRp.1.line
  have lR' := hRm.1.line
  have hsum : R (0, T) + R' (0, T) ≠ 0 := (add_pos r0 r0').ne'
  have good := ((lt.eventually eY).and (lt.eventually eD)).and
    (((lt.eventually hRp.2.2).and (lt.eventually hRm.2.2)).and
      (((lt.eventually (F.bp.q_tip hT hRp)).and (lt.eventually (F.bm.q_tip hT hRm))).and
        (((lt.eventually (F.bp.ev_tip hT))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))))
  -- `h → ∞`
  have lh : Tendsto (fun σ => hh Vp Vm (T - σ ^ 2, T)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun σ : ℝ => (R (σ, T) + R' (σ, T)) / 2 * σ⁻¹) (𝓝[>] 0) atTop :=
      ((lR.add lR').div_const 2).pos_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
    refine h1.congr' ?_
    filter_upwards [good] with σ ⟨_, ⟨e1, e2⟩, _, _, hσ⟩
    have hσ : 0 < σ := hσ
    simp only [hh]
    rw [e1 hσ, e2 hσ]
    field_simp
  refine ⟨tend_tip ?_, tend_tip ?_, tend_tip ?_, tend_tip lh⟩
  · have h1 := sΨ.line
    have : Ψ (0, T) = 0 := by
      have := oddΨ.self_of_nhds; simp at this; linarith
    rw [this] at h1
    refine h1.congr' ?_
    filter_upwards [good] with σ ⟨⟨e, _⟩, _, _, _, hσ⟩ using (e hσ).symm
  · have h1 := (sΨ.dy.line).add (l1.div_const 2)
    have h2 := l2.mul (((lR.add lR').const_mul 2).inv₀ (mul_ne_zero two_ne_zero hsum))
    have h3 := h1.add h2
    rw [dyΨ0] at h3
    simp only [zero_div, zero_mul, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [good, (lR.add lR').eventually (lt_mem_nhds (add_pos r0 r0'))] with σ
      ⟨⟨_, e⟩, ⟨e1, e2⟩, ⟨e3, e4⟩, _, hσ⟩ hpos
    have hσ : 0 < σ := hσ
    have q1 := e3 hσ
    have q2 := e4 hσ
    simp only [W]
    rw [(e hσ).2, e1 hσ, e2 hσ, show dy Vp (T - σ ^ 2, T) - dy Vm (T - σ ^ 2, T) =
      -dy Vm (T - σ ^ 2, T) - -dy Vp (T - σ ^ 2, T) by ring, q1, q2]
    have h0 : R (σ, T) + R' (σ, T) ≠ 0 := hpos.ne'
    simp only [← ha, ← hb]
    field_simp
  · -- `c = Ψ_σ / (6 (R₊ + R₋))`
    have h1 := (sΨ.dx.line).mul (((lR.add lR').const_mul 6).inv₀ (mul_ne_zero (by norm_num) hsum))
    rw [dxΨ0, zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [good, (lR.add lR').eventually (lt_mem_nhds (add_pos r0 r0'))] with σ
      ⟨⟨_, e⟩, ⟨e1, e2⟩, _, e5, hσ⟩ hpos
    have hσ : 0 < σ := hσ
    have h0 : R (σ, T) + R' (σ, T) ≠ 0 := hpos.ne'
    have hm := e5 hσ
    have u := (hasDerivAt_x (p := (T - σ ^ 2, T)) (F.smY hm.1 hm.2).diff).unique (F.dY hm.1 hm.2)
    rw [(e hσ).1] at u
    have eh : hh Vp Vm (T - σ ^ 2, T) = (R (σ, T) + R' (σ, T)) / (2 * σ) := by
      simp only [hh]; rw [e1 hσ, e2 hσ]; field_simp
    rw [eh] at u
    field_simp at u ⊢
    linarith

end Family
end Gasull3.Upper
