module

public import CoreLean.DW2a
public import CoreLean.KindSeminorm
public import CoreLean.KindsBlockNorm
public import CoreLean.WilsonLoop.Core.DeterminingSet
public import CoreLean.WilsonLoop.Core.HessianContinuous
public import CoreLean.WilsonLoop.ForMathlib.Topology.Order.SSupImage

/-!
# The parts of the block norms: seminorms continuous in the configuration — `def:block-bounds`

The block norms of `def:block-bounds` and `def:divergence-kinds` (upstream's
`CoreLean/WalkLemmaStatements.lean`, `CoreLean/RetainedBlockComposition.lean`) are sums of three
kinds of parts, each a supremum over a finite set: the norms `‖F‖_{∞,X}` of the values on a set of
sites (`supSet`), the local Hölder moduli `[F]_{β;y}` formed with the transports of the
configuration (`localHolder`), and the norm of a field `N_y(u)`, which combines the values, the
covariant differences and their Hölder modulus (`WalkLocal.retainedBlockNorm` of the kind
`field k`).  Each part is subadditive and homogeneous in the object and continuous in the
configuration.  For `supSet` and `localHolder` this is upstream's (`CoreLean/KindSeminorm.lean`:
`supSet_add_le`, `continuous_supSet`, `localHolder_add_le`, `continuous_localHolder`; `supSet_smul`,
`localHolder_smul`).  This file proves it for `N_y(u)`, and that `N_y(u)` bounds the values of `u`
on the block `Δ(y)` times the spacing `a₀a_y`.

## Main statements

* `retainedBlockNorm_field_nonneg`, `retainedBlockNorm_field_add_le`,
  `retainedBlockNorm_field_smul`, `continuous_retainedBlockNorm_field`: `N_y` is a seminorm,
  continuous in the configuration.
* `norm_le_retainedBlockNorm_field`: `‖u(x)‖ ≤ a₀a_y N_y(u)` for `x ∈ Δ(y)`.

## References

* Core, `def:block-bounds`, `def:divergence-kinds`, `eq:local-holder-norm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceOperators

section Differences

variable {N n : ℕ} (a : ℂ)

theorem Lap_add (U : Config N n) (l l' : Form0 N n) : Lap a U (l + l') = Lap a U l + Lap a U l' :=
  (Ds1L a U ∘ₗ D0L a U).map_add l l'

theorem Lap_smul (U : Config N n) (c : ℂ) (l : Form0 N n) : Lap a U (c • l) = c • Lap a U l :=
  (Ds1L a U ∘ₗ D0L a U).map_smul c l

end Differences

namespace WalkFamilies

open SeqDom SequenceAverages WalkLocal Transports SmallFieldBlocks SFBounds

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-! ### The norms of the fields -/

section Field

variable (U : Config N (SequenceAverages.N0 S)) (β : ℝ) {k : ℕ}

/-- **The norm `N_y(u)` of a field** (`def:block-bounds`(ii)) as the supremum over `Δ(y)` of
`a_y⁻¹‖u(x)‖ + ‖(∇u)(x)‖` plus the local Hölder modulus of the covariant differences. -/
theorem retainedBlockNorm_field_eq (u : Fin k → Fine → Mat) (y : Bp S) :
    retainedBlockNorm U β (.field k) u y =
      sSup ((fun x ↦ (a0 S * aB S y)⁻¹ * ‖fun i ↦ u i x‖ +
        ‖fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) x‖) '' (blockOf y : Set Fine)) +
      localHolder U β (fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u j.1)) y := by
  rw [← Set.setOf_exists_mem_and_eq]
  rfl

theorem retainedBlockNorm_field_nonneg [NeZero N] (u : Fin k → Fine → Mat) (y : Bp S) :
    0 ≤ retainedBlockNorm U β (.field k) u y := by
  rw [retainedBlockNorm_field_eq]
  refine add_nonneg (Real.sSup_nonneg (Set.forall_mem_image.2 fun x _ ↦ ?_))
    (localHolder_nonneg U β _ y)
  exact add_nonneg (mul_nonneg (inv_nonneg.2 (mul_pos (a0_pos S) (aB_pos S y)).le)
    (norm_nonneg _)) (norm_nonneg _)

/-- `N_y(u + u') ≤ N_y(u) + N_y(u')`. -/
theorem retainedBlockNorm_field_add_le (u u' : Fin k → Fine → Mat) (y : Bp S) :
    retainedBlockNorm U β (.field k) (u + u') y ≤
      retainedBlockNorm U β (.field k) u y + retainedBlockNorm U β (.field k) u' y := by
  have hD : (fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 ((u + u') j.1)) =
      (fun j ↦ Dfw (a0 S : ℂ) U j.2 (u j.1)) + fun j ↦ Dfw (a0 S : ℂ) U j.2 (u' j.1) :=
    funext fun j ↦ Dfw_add U j.2 (u j.1) (u' j.1)
  have hsp : 0 ≤ (a0 S * aB S y)⁻¹ := inv_nonneg.2 (mul_pos (a0_pos S) (aB_pos S y)).le
  have hnn (v : Fin k → Fine → Mat) (x : Fine) : 0 ≤ (a0 S * aB S y)⁻¹ * ‖fun i ↦ v i x‖ +
      ‖fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (v j.1) x‖ :=
    add_nonneg (mul_nonneg hsp (norm_nonneg _)) (norm_nonneg _)
  rw [retainedBlockNorm_field_eq, retainedBlockNorm_field_eq, retainedBlockNorm_field_eq, hD,
    add_add_add_comm]
  refine add_le_add (Real.sSup_image_le_add ((Finset.finite_toSet _).image _).bddAbove
    ((Finset.finite_toSet _).image _).bddAbove (fun x _ ↦ hnn u x) (fun x _ ↦ hnn u' x)
    fun x _ ↦ ?_) (localHolder_add_le U β _ _ y)
  rw [add_add_add_comm, ← mul_add, show (fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2
    ((u + u') j.1) x) = (fun j ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) x) +
      fun j ↦ Dfw (a0 S : ℂ) U j.2 (u' j.1) x from funext fun j ↦ congrFun (congrFun hD j) x]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_add_le (fun i ↦ u i x) fun i ↦ u' i x) hsp)
    (norm_add_le _ _)

/-- `N_y(cu) = |c| N_y(u)`. -/
theorem retainedBlockNorm_field_smul (c : ℂ) (u : Fin k → Fine → Mat) (y : Bp S) :
    retainedBlockNorm U β (.field k) (c • u) y = ‖c‖ * retainedBlockNorm U β (.field k) u y := by
  have hD : (fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 ((c • u) j.1)) =
      c • fun j ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) :=
    funext fun j ↦ Dfw_smul _ U j.2 c (u j.1)
  rw [retainedBlockNorm_field_eq, retainedBlockNorm_field_eq, hD, localHolder_smul, mul_add,
    ← Real.sSup_image_const_mul (norm_nonneg c)]
  refine congrArg (· + _) (congrArg sSup (Set.image_congr fun x _ ↦ ?_))
  have e1 : (fun i ↦ (c • u) i x) = c • fun i ↦ u i x := rfl
  have e2 : (fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 ((c • u) j.1) x) =
      c • fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) x :=
    funext fun j ↦ congrFun (congrFun hD j) x
  rw [e1, e2, norm_smul, norm_smul]
  ring

/-- **`N_y(u)` is continuous in the configuration.** -/
theorem continuous_retainedBlockNorm_field (u : Fin k → Fine → Mat) (y : Bp S) :
    Continuous fun U ↦ retainedBlockNorm U β (.field k) u y := by
  have hD (j : Fin k × Fin 4) (x : Fine) :
      Continuous fun U : Config N (SequenceAverages.N0 S) ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) x :=
    continuous_Dfw _ j.2 (u j.1) x
  simp only [retainedBlockNorm_field_eq]
  exact ((Finset.finite_toSet (blockOf y)).continuous_sSup_image
    (g := fun x U ↦ (a0 S * aB S y)⁻¹ * ‖fun i ↦ u i x‖ +
      ‖fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) x‖)
    fun x _ ↦ continuous_const.add (continuous_pi fun j ↦ hD j x).norm).add
    (continuous_localHolder β y _ continuous_id _ hD)

/-- **`N_y(u)` bounds the values of `u` on the block**: `‖u(x)‖ ≤ a₀a_y N_y(u)` for `x ∈ Δ(y)`. -/
theorem norm_le_retainedBlockNorm_field [NeZero N] (u : Fin k → Fine → Mat) {y : Bp S} {x : Fine}
    (hx : x ∈ blockOf y) :
    ‖fun i ↦ u i x‖ ≤ a0 S * aB S y * retainedBlockNorm U β (.field k) u y := by
  rw [← inv_mul_le_iff₀ (mul_pos (a0_pos S) (aB_pos S y)), retainedBlockNorm_field_eq]
  calc (a0 S * aB S y)⁻¹ * ‖fun i ↦ u i x‖
      ≤ (a0 S * aB S y)⁻¹ * ‖fun i ↦ u i x‖ +
        ‖fun j : Fin k × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (u j.1) x‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
    _ ≤ _ := le_csSup ((Finset.finite_toSet _).image _).bddAbove ⟨x, hx, rfl⟩
    _ ≤ _ := le_add_of_nonneg_right (localHolder_nonneg U β _ y)

end Field

end WalkFamilies

end CoreLean
