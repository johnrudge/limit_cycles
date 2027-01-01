module

public import Gasull3.Main
public import Gasull3.Upper.Main
public import Gasull3.Upper.Hyper
public import Gasull3.Upper.Centre
public import Gasull3.Upper.Var
public import Gasull3.Upper.Printed
public import Gasull3.Upper.Remarks

/-!
# Index of the results of the paper, with its numbering

Every name `Gasull3.Paper.x_i_j` is the result `i.j` of the paper in `paper/`, or a part of it. The
statements and their documentation are at the original declarations.

Notation. `sysS a d e f` is system (1.4) of the paper, and `fld D B f A` is the same system with
`D = -d`, `B = -e`, `A = a/2`. `Del` is `Δ`, `HHH` and `HH` are `H`, `MM` is `Ω`, `YY` is `Y`, and `dom` is the interval `I`. Appendix A of
the paper lists the places where the formal statements and proofs differ from the written ones.
-/

@[expose] public section

namespace Gasull3.Paper

/-! ## Section 1: the results -/

alias thm_1_1 := Gasull3.Upper.max_three
alias thm_1_1_hyperbolic := Gasull3.Upper.three_hyperbolic
alias thm_1_1_orbits := Gasull3.Upper.three_orbits
alias thm_1_2 := Gasull3.three_limit_cycles
alias thm_1_2_exactly := Gasull3.Upper.example_eq_three
alias problem_3i := Gasull3.problem_3i_negative
alias maximum := Gasull3.Upper.maximum_is_three
alias thm_1_3_i := Gasull3.Upper.small_i
alias thm_1_3_i_repelling := Gasull3.Upper.small_i_repelling
alias thm_1_3_ii := Gasull3.Upper.small_ii
alias thm_1_3_ii_one := Gasull3.Upper.small_ii'
alias thm_1_3_iii := Gasull3.Upper.small_iii
alias thm_1_3_iii_one_root := Gasull3.Upper.small_iii_one
alias thm_1_3_iii_three_roots := Gasull3.Upper.small_iii_three
alias cor_1_4 := Gasull3.Upper.problem_ii_le_one
alias cor_1_4_repelling := Gasull3.Upper.problem_ii_repelling
alias cor_1_4_none := Gasull3.Upper.problem_ii_none

/-! ## Section 2: preliminaries -/

alias floquet := Gasull3.floquet
alias lem_2_1_backward := Gasull3.Upper.var_backward
alias lem_2_1_forward := Gasull3.Upper.var_forward
alias lem_2_2 := Gasull3.Upper.no_orbit_dpos
alias lem_2_3 := Gasull3.Upper.Per.half
alias lem_2_3_H_neg := Gasull3.Upper.H_neg
alias lem_2_3_H_pos := Gasull3.Upper.H_pos
alias prop_2_4 := Gasull3.Upper.f_zero_le
alias prop_2_4_hyperbolic := Gasull3.Upper.f_zero_hyperbolic
alias eq_2_7 := Gasull3.Upper.Family.D_der
alias eq_2_8 := Gasull3.Upper.Per.J_eq
alias lem_2_5_zero := Gasull3.Upper.orb_le_one
alias lem_2_5_one := Gasull3.Upper.rolle_two
alias lem_2_5_two := Gasull3.Upper.rolle_three
alias lem_2_6_i := Gasull3.Upper.Family.second_i
alias lem_2_6_i_Omega := Gasull3.Upper.Family.dM'
alias lem_2_6_ii := Gasull3.Upper.Family.second_ii
alias lem_2_6_iv := Gasull3.Upper.Family.second_iv
alias rem_2_7_difference := Gasull3.Upper.Family.Om_eq
alias rem_2_7_derivative := Gasull3.Upper.Schw_der
alias lem_2_8_exists := Gasull3.Upper.TipData.exists_N
alias lem_2_8_one := Gasull3.Upper.TipData.H_pos_of_gSign1

/-! ## Section 3: the case `a ≤ 0` -/

alias prop_3_1 := Gasull3.Upper.cert
alias prop_3_1_remark := Gasull3.Upper.Psi_det
alias lem_3_2 := Gasull3.Upper.angle_pos
alias prop_3_3 := Gasull3.Upper.shear
alias eq_3_4 := Gasull3.Upper.Per.dXi
alias rem_3_4 := Gasull3.Upper.Per.shear_origin
alias prop_3_5 := Gasull3.Upper.no_orbit_shear
alias prop_3_6 := Gasull3.Upper.negJ

/-! ## Section 4: the case `a > 0` -/

alias lem_4_1_i := Gasull3.Upper.TipData.Y_neg_of_gSign3
alias lem_4_1_i_H := Gasull3.Upper.Family.H_down
/-- The sign pattern of `Y` in Lemma 4.1 (ii) is found inside this proof, whose conclusion is the start of Step 2 of
the proof of Proposition 4.3: `W ≥ 0` at a zero of `H` with `H_T ≥ 0`. -/
alias lem_4_1_ii_W := Gasull3.Upper.Family.W_start
alias prop_4_2 := Gasull3.Upper.Family.MM_pos
alias prop_4_3 := Gasull3.Upper.Family.zeros_three
alias lem_4_4 := Gasull3.Upper.key_sym
alias lem_4_4_cubic := Gasull3.Upper.key_alg
alias lem_4_5 := Gasull3.Upper.Ref.exists_data
alias lem_4_6_Y := Gasull3.Upper.Family.Y_lt
alias lem_4_6_Omega := Gasull3.Upper.Family.MM_tip

/-! ## Section 5: three limit cycles near a centre -/

alias thm_5_1_centre := Gasull3.Centre.isCentre
alias thm_5_1 := Gasull3.Centre.three_near_centre

end Gasull3.Paper
