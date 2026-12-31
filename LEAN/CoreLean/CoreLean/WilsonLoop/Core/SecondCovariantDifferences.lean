module

public import CoreLean.CurrentRemainder
public import CoreLean.LatticeKappa

/-!
# Second covariant differences

For a gauge field the operators `D^*D` and `DD^*` on forms are bounded by the second forward differences
`D_{U,κ}D_{U,μ}c_ν`, the second one up to the plaquettes of the field. In the proof of Core,
`lem:collar-response`, the sources of the affine field are bounded in this way.

## Main statements

* `CoreLean.WilsonLoop.norm_Dbw_eq_norm_Dfw`: the backward difference has the norm of the forward one.
* `CoreLean.WilsonLoop.norm_Ds2_D1_le_of_Dfw_Dfw`: `‖(D^*Dc)_μ(x)‖ ≤ 6m`.
* `CoreLean.WilsonLoop.norm_Dfw_Dbw_le`: the mixed second difference, with the defect of the transports.

## References

* Core, `def:differences`, `lem:collar-response`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {a : ℂ} {U : Config N n}

/-- The backward difference of a gauge field at `x` has the norm of the forward difference at the
neighbour `x - e_ν`. -/
theorem norm_Dbw_eq_norm_Dfw (hU : LatticeKappa.IsGField G U) (ν : Fin 4) (f : Form0 N n) (x : Site n) :
    ‖Dbw a U ν f x‖ = ‖Dfw a U ν f (x - unit n ν)‖ := by
  rw [Dbw_eq_neg_Ad_Dfw, norm_neg, G.opNorm_Ad (hU.val_mem ⟨x, ν, false⟩)]

/-- `‖(D^*_U D_U c)_μ(x)‖ ≤ 6m`, if the second forward differences of the components of `c` are at most `m` at
the neighbours `x - e_ν`. -/
theorem norm_Ds2_D1_le_of_Dfw_Dfw (hU : LatticeKappa.IsGField G U) {c : Form1 N n} {m : ℝ} {μ : Fin 4} {x : Site n}
    (h : ∀ ν κ i : Fin 4, ‖Dfw a U ν (Dfw a U κ (c i)) (x - unit n ν)‖ ≤ m) :
    ‖Ds2 a U (D1 a U c) μ x‖ ≤ 6 * m := by
  have hm : 0 ≤ m := (norm_nonneg _).trans (h 0 0 0)
  have hterm : ∀ ν : Fin 4, ‖if ν ≠ μ then Dbw a U ν (D1 a U c ν μ) x else 0‖ ≤
      if ν ≠ μ then 2 * m else 0 := fun ν ↦ by
    split_ifs with hν
    · have hsub : D1 a U c ν μ = fun y ↦ Dfw a U ν (c μ) y - Dfw a U μ (c ν) y := rfl
      rw [hsub, Dbw_fun_sub]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_Dbw_eq_norm_Dfw hU, norm_Dbw_eq_norm_Dfw hU]
      linarith only [h ν ν μ, h ν μ ν]
    · exact norm_zero.le
  calc ‖Ds2 a U (D1 a U c) μ x‖ ≤ ∑ ν : Fin 4, ‖if ν ≠ μ then Dbw a U ν (D1 a U c ν μ) x else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ν : Fin 4, if ν ≠ μ then 2 * m else 0 := sum_le_sum fun ν _ ↦ hterm ν
    _ = 6 * m := by
        rw [← sum_filter, sum_const, filter_ne' univ μ, card_erase_of_mem (mem_univ μ), card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The mixed second difference** `D_{U,ν}D^*_{U,μ}f`: it is bounded by the second forward difference at
`x - e_μ`, and by the first difference times the defect `d` of the two transports from `x` to
`x + e_ν - e_μ`, which is the plaquette. -/
theorem norm_Dfw_Dbw_le (hU : LatticeKappa.IsGField G U) (ν μ : Fin 4) (f : Form0 N n) (x : Site n) {d : ℝ}
    (hd : ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (U ν x) (Ad (U.val ⟨x + unit n ν, μ, false⟩) Z) -
      Ad (U.val ⟨x, μ, false⟩) (Ad (U ν (x - unit n μ)) Z)‖ ≤ d * ‖Z‖) :
    ‖Dfw a U ν (Dbw a U μ f) x‖ ≤ ‖Dfw a U ν (Dfw a U μ f) (x - unit n μ)‖ +
      ‖a‖⁻¹ * (d * ‖Dfw a U μ f (x + unit n ν - unit n μ)‖) := by
  have hsite : x - unit n μ + unit n ν = x + unit n ν - unit n μ := by abel
  have hsplit : Dfw a U ν (Dbw a U μ f) x =
      -Ad (U.val ⟨x, μ, false⟩) (Dfw a U ν (Dfw a U μ f) (x - unit n μ)) -
        a⁻¹ • (Ad (U ν x) (Ad (U.val ⟨x + unit n ν, μ, false⟩) (Dfw a U μ f (x + unit n ν - unit n μ))) -
          Ad (U.val ⟨x, μ, false⟩) (Ad (U ν (x - unit n μ)) (Dfw a U μ f (x + unit n ν - unit n μ)))) := by
    rw [Dfw, Dbw_eq_neg_Ad_Dfw, Dbw_eq_neg_Ad_Dfw, Dfw.eq_1 a U ν (Dfw a U μ f), hsite, Ad_smul, Ad_sub,
      Ad_neg]
    simp only [smul_sub, smul_neg]
    abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, G.opNorm_Ad (hU.val_mem ⟨x, μ, false⟩)]
  · rw [norm_smul, norm_inv]
    exact mul_le_mul_of_nonneg_left (hd _) (inv_nonneg.2 (norm_nonneg a))

end CoreLean.WilsonLoop
