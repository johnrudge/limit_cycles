module

public import Gasull3.Upper.Smooth
public import Gasull3.Upper.Count

/-!
# Persistence of a sign

* `stay`: a function that is `≥ 0` at `T₀` stays `≥ 0` if its `T`-derivative is positive at every contact.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

theorem stay {w : ℝ × ℝ → ℝ} {x₂ T₀ T₃ : ℝ} (hx₂ : 0 < x₂) (h0 : ∀ x ∈ Ioc 0 x₂, 0 ≤ w (x, T₀))
    (ch : ∀ T ∈ Icc T₀ T₃, ∀ x ∈ Icc 0 x₂, ∃ G, Sm G (x, T) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (x, T), 0 < p.1 → w p = G p) ∧
      ((∀ y ∈ Ioc 0 x₂, 0 ≤ w (y, T)) → G (x, T) = 0 → 0 < dy G (x, T))) :
    ∀ T ∈ Icc T₀ T₃, ∀ x ∈ Ioc 0 x₂, 0 ≤ w (x, T) := by
  intro T hT
  have h03 : T₀ ≤ T₃ := hT.1.trans hT.2
  set S : Set ℝ := {T | ∀ x ∈ Ioc 0 x₂, 0 ≤ w (x, T)} with hS
  have vert : ∀ x T : ℝ, Tendsto (fun r => ((x, r) : ℝ × ℝ)) (𝓝 T) (𝓝 (x, T)) := fun x T => by
    have : ContinuousAt (fun r => ((x, r) : ℝ × ℝ)) T := by fun_prop
    exact this.tendsto
  have cw : ∀ x ∈ Ioc 0 x₂, ContinuousOn (fun T => w (x, T)) (Icc T₀ T₃) := by
    intro x hx T hT
    obtain ⟨G, sG, e, -⟩ := ch T hT x ⟨hx.1.le, hx.2⟩
    have c : ContinuousAt (fun r => G (x, r)) T :=
      ContinuousAt.comp (g := G) (f := fun r : ℝ => ((x, r) : ℝ × ℝ)) sG.continuousAt (by fun_prop)
    refine (c.congr ?_).continuousWithinAt
    filter_upwards [(vert x T).eventually e] with r hr using (hr hx.1).symm
  have cS : IsClosed (S ∩ Icc T₀ T₃) := by
    have e : S ∩ Icc T₀ T₃ = Icc T₀ T₃ ∩ ⋂ x ∈ Ioc 0 x₂, (Icc T₀ T₃ ∩ (fun T => w (x, T)) ⁻¹' Ici 0) := by
      ext T
      simp only [hS, mem_inter_iff, mem_iInter, mem_preimage, mem_Ici]
      exact ⟨fun h => ⟨h.2, fun x hx => ⟨h.2, h.1 x hx⟩⟩, fun h => ⟨fun x hx => (h.2 x hx).2, h.1⟩⟩
    rw [e]
    exact isClosed_Icc.inter (isClosed_biInter fun x hx =>
      (cw x hx).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have sub : Icc T₀ T₃ ⊆ S := by
    refine cS.Icc_subset_of_forall_mem_nhdsWithin h0 ?_
    rintro T ⟨hTS, hT1⟩
    have loc : ∀ x ∈ Icc 0 x₂, ∀ᶠ p : ℝ × ℝ in 𝓝 (x, T), p.1 ∈ Ioc 0 x₂ → T < p.2 → 0 ≤ w p := by
      intro x hx
      obtain ⟨G, sG, e, hG⟩ := ch T ⟨hT1.1, hT1.2.le⟩ x hx
      have G0 : 0 ≤ G (x, T) := by
        rcases hx.1.eq_or_lt with h | h
        · subst h
          · have h2 := hx₂
            have l : Tendsto (fun s : ℝ => ((s, T) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, T)) := by
              have : ContinuousAt (fun s : ℝ => ((s, T) : ℝ × ℝ)) 0 := by fun_prop
              exact this.tendsto.mono_left nhdsWithin_le_nhds
            refine ge_of_tendsto (sG.continuousAt.tendsto.comp l) ?_
            filter_upwards [l.eventually e, Ioo_mem_nhdsGT h2] with s h1 hs
            simp only [Function.comp_apply]
            rw [← h1 hs.1]; exact hTS s ⟨hs.1, hs.2.le⟩
        · rw [← e.self_of_nhds h]; exact hTS x ⟨h, hx.2⟩
      rcases G0.eq_or_lt with h | h
      · have d := hG hTS h.symm
        obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
          ((e.and sG.ev).and (sG.dy.continuousAt.eventually (lt_mem_nhds d)))
        filter_upwards [Metric.ball_mem_nhds (x, T) hε] with p hp hp1 hp2
        have hp' : dist p.1 x < ε ∧ dist p.2 T < ε := by
          have := Metric.mem_ball.1 hp
          rwa [Prod.dist_eq, max_lt_iff] at this
        have inb : ∀ r ∈ Icc T p.2, ((p.1, r) : ℝ × ℝ) ∈ Metric.ball (x, T) ε := by
          intro r hr
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨hp'.1, ?_⟩
          have := hp'.2
          rw [Real.dist_eq, abs_of_pos (by linarith)] at this
          simp only [Real.dist_eq]
          rw [abs_of_nonneg (by linarith [hr.1])]
          linarith [hr.2]
        have mono : MonotoneOn (fun r => G (p.1, r)) (Icc T p.2) := by
          have dd : ∀ r ∈ Icc T p.2, HasDerivAt (fun r => G (p.1, r)) (dy G (p.1, r)) r := fun r hr =>
            hasDerivAt_y (p := (p.1, r)) (hb _ (inb r hr)).1.2.diff
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun r hr => (dd r hr).continuousAt.continuousWithinAt)
            (fun r hr => (dd r (interior_subset hr)).differentiableAt.differentiableWithinAt) fun r hr => ?_
          rw [(dd r (interior_subset hr)).deriv]
          exact (hb _ (inb r (interior_subset hr))).2.le
        have m := mono ⟨le_rfl, hp2.le⟩ ⟨hp2.le, le_rfl⟩ hp2.le
        have a := (hb _ (inb T ⟨le_rfl, hp2.le⟩)).1.1 hp1.1
        have b := (hb _ (inb p.2 ⟨hp2.le, le_rfl⟩)).1.1 hp1.1
        have c := hTS p.1 hp1
        rw [a] at c
        have e3 : w p = G (p.1, p.2) := b
        rw [e3]; exact c.trans m
      · filter_upwards [e, sG.continuousAt.eventually (lt_mem_nhds h)] with p h1 h2 h3 _
        rw [h1 h3.1]; exact h2.le
    have key := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := T)
      (P := fun r x => x ∈ Ioc 0 x₂ → T < r → 0 ≤ w (x, r)) (K := Icc 0 x₂) (by
        intro x hx
        have := loc x hx
        exact (continuous_swap.tendsto (T, x)).eventually this)
    filter_upwards [nhdsWithin_le_nhds key, self_mem_nhdsWithin] with r h1 h2 x hx
    exact h1 x ⟨hx.1.le, hx.2⟩ hx h2
  exact sub hT

end Gasull3.Upper
