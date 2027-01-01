module

public import Gasull3.Upper.Construct
public import Gasull3.Upper.Interval

/-!
# The family of arcs

`dom` is the set of `T = X²/2` for which both arcs from `(X, 0)` reach the `y`-axis. It is an open
interval, and all the facts on the solutions hold there.
-/

@[expose] public section

open Set Filter Topology

namespace Gasull3.Upper

variable {D B f A : ℝ}

theorem arcs_open {ς : ℝ} (hς : ς = 1 ∨ ς = -1) : IsOpen (arcs ς D B f A) := by
  rw [isOpen_iff_mem_nhds]
  intro T hT
  obtain ⟨R, δ, _, H1, H2⟩ := exists_box D B f A hT.1
  rcases hς with rfl | rfl
  · exact arcs_nhds H1 hT
  · exact arcs_nhds H2 hT

theorem arcs_ord {ς : ℝ} (hς : ς = 1 ∨ ς = -1) : (arcs ς D B f A).OrdConnected := by
  refine ⟨fun T₁ h1 T₃ h3 T hT => ?_⟩
  rcases hT.1.eq_or_lt with rfl | a
  · exact h1
  rcases hT.2.eq_or_lt with rfl | b
  · exact h3
  have h0 : 0 < T := h1.1.trans a
  obtain ⟨R, δ, _, H1, H2⟩ := exists_box D B f A h0
  obtain ⟨z₁, s₁⟩ := h1.2
  obtain ⟨z₃, s₃⟩ := h3.2
  rcases hς with rfl | rfl
  · exact ⟨h0, arc_between H1 h1.1 a b s₁ s₃⟩
  · exact ⟨h0, arc_between H2 h1.1 a b s₁ s₃⟩

/-- The `T` for which both arcs reach the `y`-axis. -/
def dom (D B f A : ℝ) : Set ℝ := arcs 1 D B f A ∩ arcs (-1) D B f A

/-- The closing function: `√2 (1/|y₋(0)| - 1/|y₊(0)|)`. -/
noncomputable def Del (D B f A T : ℝ) : ℝ := DD (VV 1 D B f A) (VV (-1) D B f A) T

/-- `H(T)`. -/
noncomputable def HHH (D B f A T : ℝ) : ℝ := HH (VV 1 D B f A) (VV (-1) D B f A) T

theorem family_dom :
    Family D B f A (dom D B f A) (VV 1 D B f A) (VV (-1) D B f A) :=
  family ((arcs_open (Or.inl rfl)).inter (arcs_open (Or.inr rfl)))
    ((arcs_ord (Or.inl rfl)).inter (arcs_ord (Or.inr rfl))) inter_subset_left inter_subset_right

/-- `Δ` in terms of the arcs. -/
theorem Del_eq {T : ℝ} (hT : T ∈ dom D B f A) {zp zm : ℝ → ℝ} (hp : Sol 1 D B f A T zp)
    (hm : Sol (-1) D B f A T zm) : Del D B f A T = √2 * (zp 0 - zm 0) := by
  have key : ∀ {ς δ : ℝ} {R : ℝ × ℝ → ℝ}, Box ς D B f A T δ R → T ∈ arcs ς D B f A →
      ∀ z, Sol ς D B f A T z → PP (VV ς D B f A) T = √2 * z 0 := by
    intro ς δ R H h z hz
    have hX : (0 : ℝ) ∈ Ico 0 √(2 * T) := ⟨le_rfl, Real.sqrt_pos.2 (by linarith [h.1])⟩
    obtain ⟨_, Z, sZ, Z0, hZ⟩ := arc_local H (zz_sol h.2) hX
    have e0 : z 0 = Z (0, T) := hZ.self_of_nhds le_rfl z hz
    refine Tendsto.limUnder_eq ?_
    have c : Tendsto (zz ς D B f A T) (𝓝 0) (𝓝 (z 0)) := by
      rw [e0, Z0]; exact ((zz_sol h.2).ode 0 hX).continuousAt.tendsto
    have r : Tendsto (fun t : ℝ => √(2 * t)) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun t : ℝ => √(2 * t)) 0 := by fun_prop
      have := this.tendsto
      rw [mul_zero, Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ((c.comp r).const_mul √2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < √t := Real.sqrt_pos.2 ht
    simp only [VV, Function.comp_apply]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  obtain ⟨R, δ, _, H1, H2⟩ := exists_box D B f A hT.1.1
  simp only [Del, DD]
  rw [key H1 hT.1 zp hp, key H2 hT.2 zm hm]; ring

end Gasull3.Upper
