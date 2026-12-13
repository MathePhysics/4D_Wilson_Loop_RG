import CoreLean.AverageHoloLogRel
import CoreLean.DW2a
import CoreLean.KindsBlockNorm
import CoreLean.LocalUnitsSource
import CoreLean.WilsonLoop.ForMathlib.Topology.Order.SSupImage

/-!
# The parts of the block norms: seminorms continuous in the configuration — `def:block-bounds`

The block norms of `def:block-bounds` and `def:divergence-kinds` (upstream's
`CoreLean/WalkLemmaStatements.lean`, `CoreLean/RetainedBlockComposition.lean`) are sums of three
kinds of parts, each a supremum over a finite set: the norms `‖F‖_{∞,X}` of the values on a set of
sites (`supSet`), the local Hölder moduli `[F]_{β;y}` formed with the transports of the
configuration (`localHolder`), and the norm of a field `N_y(u)`, which combines the values, the
covariant differences and their Hölder modulus (`WalkLocal.retainedBlockNorm` of the kind
`field k`).  This file proves that each part is subadditive and homogeneous in the object and
continuous in the configuration, and that `N_y(u)` bounds the values of `u` on the block `Δ(y)`
times the spacing `a₀a_y`.

## Main definitions

* `blockPoint`: the point of `𝐁` whose block contains a site.
* `holderTriples`: the index set of the local Hölder modulus.

## Main statements

* `mem_blockOf_blockPoint`, `mem_blockTilde_blockPoint`: a site lies in the block and in the
  enlarged block of its point of `𝐁`.
* `Continuous.Ad`, `CoreLean.continuous_Dfw`, `CoreLean.continuous_Lap`: the adjoint action, the
  forward differences and the covariant Laplacian are continuous in the configuration.
* `supSet_add_le`, `continuous_supSet` (the homogeneity is upstream's `supSet_smul`).
* `localHolder_eq_sSup_image`: the local Hölder modulus as the supremum of a finite family;
  `localHolder_add_le`, `continuous_localHolder` (the homogeneity is upstream's
  `localHolder_smul`).
* `retainedBlockNorm_field_nonneg`, `retainedBlockNorm_field_add_le`,
  `retainedBlockNorm_field_smul`, `continuous_retainedBlockNorm_field`: `N_y` is a seminorm,
  continuous in the configuration.
* `norm_le_retainedBlockNorm_field`: `‖u(x)‖ ≤ a₀a_y N_y(u)` for `x ∈ Δ(y)`.

## References

* Core, `def:block-bounds`, `def:divergence-kinds`, `eq:local-holder-norm`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **The adjoint action `Ad_W X = WXW⁻¹` is continuous** in the invertible matrix and the
matrix. -/
theorem Continuous.Ad {X : Type*} [TopologicalSpace X] {N : ℕ}
    {W : X → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : X → Matrix (Fin N) (Fin N) ℂ} (hW : Continuous W)
    (hA : Continuous A) : Continuous fun x ↦ CoreLean.Ad (W x) (A x) :=
  ((Units.continuous_val.comp hW).mul hA).mul (Units.continuous_coe_inv.comp hW)

namespace CoreLean

open Lattices SequenceOperators

section Differences

variable {N n : ℕ} (a : ℂ)

theorem Dfw_add (U : Config N n) (μ : Fin 4) (l l' : Form0 N n) :
    Dfw a U μ (l + l') = Dfw a U μ l + Dfw a U μ l' :=
  congrFun ((D0L a U).map_add l l') μ

theorem Lap_add (U : Config N n) (l l' : Form0 N n) : Lap a U (l + l') = Lap a U l + Lap a U l' :=
  (Ds1L a U ∘ₗ D0L a U).map_add l l'

theorem Lap_smul (U : Config N n) (c : ℂ) (l : Form0 N n) : Lap a U (c • l) = c • Lap a U l :=
  (Ds1L a U ∘ₗ D0L a U).map_smul c l

/-- **The forward difference `(D_{U,μ}λ)(x)` is continuous in the configuration.** -/
theorem continuous_Dfw (μ : Fin 4) (l : Form0 N n) (x : Site n) :
    Continuous fun U : Config N n ↦ Dfw a U μ l x := by
  have hU : Continuous fun U : Config N n ↦ U μ x := (continuous_apply x).comp (continuous_apply μ)
  unfold Dfw
  exact ((hU.Ad continuous_const).sub continuous_const).const_smul a⁻¹

/-- **The covariant Laplacian `(Δ_Uλ)(x)` is continuous in the configuration.** -/
theorem continuous_Lap (l : Form0 N n) (x : Site n) :
    Continuous fun U : Config N n ↦ Lap a U l x := by
  unfold Lap Dbw
  exact continuous_finsetSum _ fun μ _ ↦ (((RetainedUnit.continuous_val _).Ad
    (continuous_Dfw a μ l _)).sub (continuous_Dfw a μ l x)).const_smul a⁻¹

end Differences

namespace WalkFamilies

open SeqDom SequenceAverages WalkLocal Transports SmallFieldBlocks SFBounds

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-! ### The block of a site -/

/-- **The point of `𝐁` whose block contains a site** (Core, the remark after `def:sequence`: the
point `y(x)` of `𝐁` with `x ∈ Δ(y(x))`, the blocks `Δ(y)` of `eq:cells`): its block centre
`bc(x)`. -/
def blockPoint (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩

@[simp]
theorem blockPoint_coe (x : Fine) : (blockPoint x).1 = bc S.toDomSeq x :=
  rfl

/-- A site lies in the block `Δ(y)` of its point `y` of `𝐁`. -/
theorem mem_blockOf_blockPoint (x : Fine) : x ∈ blockOf (blockPoint x) :=
  mem_blk_bc S x

/-- A site lies in the enlarged block `Δ̃(y)` of its point `y` of `𝐁`. -/
theorem mem_blockTilde_blockPoint (x : Fine) : x ∈ blockTilde (blockPoint x) := by
  change Blocks.dinf x (bc S.toDomSeq x) < S.L ^ S.toDomSeq.sc (bc S.toDomSeq x)
  rw [sc_bc]
  exact dinf_bc_lt x

/-! ### The norms of the values on a set -/

section SupSet

variable {ι : Type*} [Fintype ι]

theorem supSet_eq_sSup_image (F : ι → Fine → Mat) (X : Set Fine) :
    supSet F X = sSup ((fun x ↦ ‖fun i ↦ F i x‖) '' X) :=
  congrArg sSup (Set.setOf_exists_mem_and_eq X _)

/-- `‖F + F'‖_{∞,X} ≤ ‖F‖_{∞,X} + ‖F'‖_{∞,X}`. -/
theorem supSet_add_le (F F' : ι → Fine → Mat) (X : Set Fine) :
    supSet (F + F') X ≤ supSet F X + supSet F' X := by
  simp only [supSet_eq_sSup_image]
  exact Real.sSup_image_le_add ((Set.toFinite _).image _).bddAbove
    ((Set.toFinite _).image _).bddAbove (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    fun x _ ↦ norm_add_le (fun i ↦ F i x) (fun i ↦ F' i x)

/-- **`‖F‖_{∞,X}` is continuous in a parameter** in which the values are continuous. -/
theorem continuous_supSet {X' : Type*} [TopologicalSpace X'] {F : X' → ι → Fine → Mat}
    (hF : ∀ i x, Continuous fun p ↦ F p i x) (X : Set Fine) :
    Continuous fun p ↦ supSet (F p) X := by
  simp only [supSet_eq_sSup_image]
  exact (Set.toFinite X).continuous_sSup_image fun x _ ↦ (continuous_pi fun i ↦ hF i x).norm

end SupSet

/-! ### The local Hölder moduli -/

section LocalHolder

/-- The pairs of distinct sites `x, x'` of `Δ̃(y)` with a shortest path `γ` from `x` to `x'`: the
index set of the local Hölder modulus `[F]_{β;y}`. -/
def holderTriples (y : Bp S) : Set (Fine × Fine × List (Bond (SequenceAverages.N0 S))) :=
  {q | q.1 ∈ blockTilde y ∧ q.2.1 ∈ blockTilde y ∧ q.1 ≠ q.2.1 ∧ IsShortest q.1 q.2.1 q.2.2}

/-- There are finitely many triples: the shortest paths have the length `|x - x'|₁`. -/
theorem holderTriples_finite (y : Bp S) : (holderTriples y).Finite := by
  classical
  let B : ℕ := (Finset.univ : Finset (Fine × Fine)).sup fun p ↦ Blocks.d1 p.1 p.2
  refine ((Set.finite_univ (α := Fine)).prod ((Set.finite_univ (α := Fine)).prod
    (List.finite_length_le (Bond (SequenceAverages.N0 S)) B))).subset ?_
  rintro ⟨x, x', γ⟩ ⟨-, -, -, hγ⟩
  refine ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩
  change γ.length ≤ B
  rw [hγ.2.2]
  exact Finset.le_sup (f := fun p : Fine × Fine ↦ Blocks.d1 p.1 p.2) (Finset.mem_univ (x, x'))

variable {ι : Type*}

/-- **The local Hölder modulus as the supremum of a finite family**, indexed by the components and
the `holderTriples`. -/
theorem localHolder_eq_sSup_image (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (F : ι → Fine → Mat) (y : Bp S) :
    localHolder U β F y = sSup ((fun q : ι × Fine × Fine × List (Bond (SequenceAverages.N0 S)) ↦
      ((Blocks.d1 q.2.1 q.2.2.1 : ℝ) / aB S y) ^ (-β) *
        ‖Ad (U.hol q.2.2.2) (F q.1 q.2.2.1) - F q.1 q.2.1‖) '' (Set.univ ×ˢ holderTriples y)) := by
  refine congrArg sSup (Set.ext fun t ↦ ⟨?_, ?_⟩)
  · rintro ⟨j, x, x', γ, hx, hx', hne, hγ, rfl⟩
    exact ⟨(j, x, x', γ), ⟨Set.mem_univ _, hx, hx', hne, hγ⟩, rfl⟩
  · rintro ⟨⟨j, x, x', γ⟩, ⟨-, hx, hx', hne, hγ⟩, rfl⟩
    exact ⟨j, x, x', γ, hx, hx', hne, hγ, rfl⟩

/-- **The local Hölder modulus is subadditive**: `[F + F']_{β;y} ≤ [F]_{β;y} + [F']_{β;y}`. -/
theorem localHolder_add_le [Finite ι] (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (F F' : ι → Fine → Mat) (y : Bp S) :
    localHolder U β (F + F') y ≤ localHolder U β F y + localHolder U β F' y := by
  have hfin := (Set.finite_univ (α := ι)).prod (holderTriples_finite y)
  simp only [localHolder_eq_sSup_image]
  refine Real.sSup_image_le_add (hfin.image _).bddAbove (hfin.image _).bddAbove
    (fun q _ ↦ mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _)
      (norm_nonneg _))
    (fun q _ ↦ mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _)
      (norm_nonneg _)) fun q _ ↦ ?_
  have e : Ad (U.hol q.2.2.2) ((F + F') q.1 q.2.2.1) - (F + F') q.1 q.2.1 =
      (Ad (U.hol q.2.2.2) (F q.1 q.2.2.1) - F q.1 q.2.1) +
        (Ad (U.hol q.2.2.2) (F' q.1 q.2.2.1) - F' q.1 q.2.1) := by
    simp only [Pi.add_apply, Ad_add]; abel
  rw [e, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _)

/-- **The local Hölder modulus is continuous in the configuration**, the components depending
continuously on it. -/
theorem continuous_localHolder [Finite ι] (β : ℝ)
    {F : Config N (SequenceAverages.N0 S) → ι → Fine → Mat} (hF : ∀ j x, Continuous fun U ↦ F U j x)
    (y : Bp S) : Continuous fun U ↦ localHolder U β (F U) y := by
  simp only [localHolder_eq_sSup_image]
  exact ((Set.finite_univ (α := ι)).prod (holderTriples_finite y)).continuous_sSup_image
    fun q _ ↦ continuous_const.mul
      (((RetainedUnit.continuous_hol q.2.2.2).Ad (hF _ _)).sub (hF _ _)).norm

end LocalHolder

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
    funext fun j ↦ Dfw_add _ U j.2 (u j.1) (u' j.1)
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
    (continuous_localHolder β hD y)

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
