module

public import CoreLean.KindsBlockNorm
public import CoreLean.LocalUnitsIIIFamily
public import CoreLean.WilsonLoop.Core.BlockNormParts
public import CoreLean.WilsonLoop.Core.BlockSeminorm
public import CoreLean.WilsonLoop.Core.DeterminingSet
public import CoreLean.WilsonLoop.Core.StepData

@[expose] public section

/-!
# The block norms of the sources, the fields and the data — `def:block-bounds`

Upstream's concrete kinds of objects (`CoreLean/WalkLemmaStatements.lean`,
`CoreLean/UnitWalksStatement.lean`): the data on the layers (`dataKind`, `def:block-bounds`(iii)),
the sources (`sourceKind`, `sourceKind1`, `def:block-bounds`(i)), the fields (`fieldKind`,
`fieldKind1`, `def:block-bounds`(ii)), the sources in divergence form (`divKind`,
`def:divergence-kinds`(iv)), the fields with their Laplacians (`fieldLapKind`,
`def:divergence-kinds`(v)) and the data on `𝐁` (`pointDataKind`).  This file proves for them the
properties of `Core/BlockSeminorm.lean` which the statements on operators with parameters
(`lem:walk-expansion-parameters`) take.

* Every kind is a family of matrices at sites (`ObjKind.IsPointwise`), so that its restrictions
  are compatible with the inclusions (`RestCompat`) and the gauge transformations act by
  continuous linear maps (`IsLinearAction`) and by a group action (`IsMulAction`).
* The block norms of `dataKind`, `sourceKind`, `sourceKind1`, `fieldKind`, `fieldKind1`,
  `fieldLapKind` and `divKind` are continuous seminorms (`IsContinuousBlockSeminorm`) with
  constants which are locally uniform in the configuration (`IsLocallyUniform`): those of the data
  and the sources do not depend on it, and those of the fields and of the sources in divergence
  form are continuous in it, with a dominating constant which does not depend on it
  (`IsUniformlyDominating`).
* The block norm `‖μ(y)‖` of `pointDataKind` sees the values at the points of `𝐁` only, and
  `pointDataKind` is a family of matrices at all the sites: its block norms dominate the norm, and
  have locally uniform constants, if and only if every site is a point of `𝐁`
  (`pointDataKind_isBlockNorm_iff`, `pointDataKind_isLocallyUniform_iff`), that is, if and only if
  every block is a single site (`pointDataKind_isBlockNorm_iff_sc_eq_zero`): they fail as soon as
  the domain `Ω_1` contains a site of the fine lattice.

## Main statements

* `fieldKind1_isLocallyUniform`, `fieldKind_isLocallyUniform`, `fieldLapKind_isLocallyUniform`,
  `divKind_isLocallyUniform`, and the same for `dataKind`, `sourceKind`, `sourceKind1`.
* `fieldKind_isBlockSeminorm`, `fieldLapKind_isBlockSeminorm`, `divKind_isBlockSeminorm`,
  `sourceKind_isBlockSeminorm`: the block norms which upstream does not treat are seminorms which
  dominate the norm.
* `*_isContinuousBlockSeminorm`, `*_restCompat`, `*_isLinearAction`, `*_isMulAction` for every
  kind (except the first for `pointDataKind`).
* `pointDataKind_isBlockNorm_iff`, `pointDataKind_isLocallyUniform_iff`,
  `pointDataKind_isBlockNorm_iff_sc_eq_zero`, `pointDataKind_isLocallyUniform_iff_sc_eq_zero`.

## References

* Core, `def:block-bounds`, `def:divergence-kinds`, `lem:walk-expansion-parameters`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkLocal SmallFieldBlocks

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-! ### Families of matrices at sites -/

/-- The data on the layers are families of matrices at the sites of the layers. -/
theorem dataKind_isPointwise :
    (dataKind (N := N) S).IsPointwise (BlockFormDirichlet.LayerBump.initialFine S) LinearMap.id :=
  ⟨Function.injective_id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The values of a `1`-form at the pairs `(μ, x)`. -/
abbrev form1Values : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Fin 4 × Fine → Mat :=
  (LinearEquiv.curry ℂ Mat (Fin 4) Fine).symm.toLinearMap

/-- The sources (`1`-forms) are families of matrices at the pairs `(μ, x)`. -/
theorem sourceKind1_isPointwise :
    (sourceKind1 (N := N) (S := S)).IsPointwise Prod.snd form1Values :=
  ⟨(LinearEquiv.curry ℂ Mat (Fin 4) Fine).symm.injective, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The fields (`1`-forms) are families of matrices at the pairs `(μ, x)`. -/
theorem fieldKind1_isPointwise (β : ℝ) :
    (fieldKind1 (N := N) (S := S) β).IsPointwise Prod.snd form1Values :=
  ⟨(LinearEquiv.curry ℂ Mat (Fin 4) Fine).symm.injective, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The sources (`0`-forms) are families of matrices at the sites. -/
theorem sourceKind_isPointwise : (sourceKind (N := N) (S := S)).IsPointwise id LinearMap.id :=
  ⟨Function.injective_id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The fields (`0`-forms) are families of matrices at the sites. -/
theorem fieldKind_isPointwise (β : ℝ) :
    (fieldKind (N := N) (S := S) β).IsPointwise id LinearMap.id :=
  ⟨Function.injective_id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The fields with their Laplacians are families of matrices at the sites. -/
theorem fieldLapKind_isPointwise (β : ℝ) :
    (fieldLapKind (N := N) (S := S) β).IsPointwise id LinearMap.id :=
  ⟨Function.injective_id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The data on `𝐁`, in upstream's form, are families of matrices at all the sites. -/
theorem pointDataKind_isPointwise : (pointDataKind (N := N) (S := S)).IsPointwise id LinearMap.id :=
  ⟨Function.injective_id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The positions of the values of a source in divergence form `(K', ψ', p')`: the triples
`(μ, ν, x)` of `K'`, the sites of `ψ'` and the pairs `(μ, x)` of `p'`. -/
abbrev DivPos (S : SeqDom) := (Fin 4 × Fin 4 × Site (SequenceAverages.N0 S)) ⊕
  Site (SequenceAverages.N0 S) ⊕ (Fin 4 × Site (SequenceAverages.N0 S))

/-- The site of a position of `DivPos`. -/
def DivPos.site : DivPos S → Fine
  | .inl c => c.2.2
  | .inr (.inl x) => x
  | .inr (.inr c) => c.2

/-- The values of a source in divergence form `(K', ψ', p')` at the positions `DivPos`. -/
def divValues :
    (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →ₗ[ℂ] DivPos S → Mat where
  toFun s
    | .inl c => s.1 c.1 c.2.1 c.2.2
    | .inr (.inl x) => s.2.1 x
    | .inr (.inr c) => s.2.2 c.1 c.2
  map_add' _ _ := funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
  map_smul' _ _ := funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl

/-- The sources in divergence form are families of matrices at the positions `DivPos`. -/
theorem divKind_isPointwise (β : ℝ) :
    (divKind (N := N) (S := S) β).IsPointwise DivPos.site divValues where
  injective _ _ h := Prod.ext (funext₃ fun μ ν x ↦ congrFun h (.inl (μ, ν, x)))
    (Prod.ext (funext fun x ↦ congrFun h (.inr (.inl x)))
      (funext₂ fun μ x ↦ congrFun h (.inr (.inr (μ, x)))))
  rest_apply _ _ := funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
  act_apply _ _ := fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl

/-! ### The restrictions and the gauge actions -/

theorem dataKind_restCompat : (dataKind (N := N) S).RestCompat := dataKind_isPointwise.restCompat

theorem sourceKind1_restCompat : (sourceKind1 (N := N) (S := S)).RestCompat :=
  sourceKind1_isPointwise.restCompat

theorem fieldKind1_restCompat (β : ℝ) : (fieldKind1 (N := N) (S := S) β).RestCompat :=
  (fieldKind1_isPointwise β).restCompat

theorem sourceKind_restCompat : (sourceKind (N := N) (S := S)).RestCompat :=
  sourceKind_isPointwise.restCompat

theorem fieldKind_restCompat (β : ℝ) : (fieldKind (N := N) (S := S) β).RestCompat :=
  (fieldKind_isPointwise β).restCompat

theorem pointDataKind_restCompat : (pointDataKind (N := N) (S := S)).RestCompat :=
  pointDataKind_isPointwise.restCompat

theorem fieldLapKind_restCompat (β : ℝ) : (fieldLapKind (N := N) (S := S) β).RestCompat :=
  (fieldLapKind_isPointwise β).restCompat

theorem divKind_restCompat (β : ℝ) : (divKind (N := N) (S := S) β).RestCompat :=
  (divKind_isPointwise β).restCompat

theorem dataKind_isLinearAction : (dataKind (N := N) S).IsLinearAction :=
  dataKind_isPointwise.isLinearAction

theorem sourceKind1_isLinearAction : (sourceKind1 (N := N) (S := S)).IsLinearAction :=
  sourceKind1_isPointwise.isLinearAction

theorem fieldKind1_isLinearAction (β : ℝ) : (fieldKind1 (N := N) (S := S) β).IsLinearAction :=
  (fieldKind1_isPointwise β).isLinearAction

theorem sourceKind_isLinearAction : (sourceKind (N := N) (S := S)).IsLinearAction :=
  sourceKind_isPointwise.isLinearAction

theorem fieldKind_isLinearAction (β : ℝ) : (fieldKind (N := N) (S := S) β).IsLinearAction :=
  (fieldKind_isPointwise β).isLinearAction

theorem pointDataKind_isLinearAction : (pointDataKind (N := N) (S := S)).IsLinearAction :=
  pointDataKind_isPointwise.isLinearAction

theorem fieldLapKind_isLinearAction (β : ℝ) :
    (fieldLapKind (N := N) (S := S) β).IsLinearAction :=
  (fieldLapKind_isPointwise β).isLinearAction

theorem divKind_isLinearAction (β : ℝ) : (divKind (N := N) (S := S) β).IsLinearAction :=
  (divKind_isPointwise β).isLinearAction

theorem dataKind_isMulAction : (dataKind (N := N) S).IsMulAction :=
  dataKind_isPointwise.isMulAction

theorem sourceKind1_isMulAction : (sourceKind1 (N := N) (S := S)).IsMulAction :=
  sourceKind1_isPointwise.isMulAction

theorem fieldKind1_isMulAction (β : ℝ) : (fieldKind1 (N := N) (S := S) β).IsMulAction :=
  (fieldKind1_isPointwise β).isMulAction

theorem sourceKind_isMulAction : (sourceKind (N := N) (S := S)).IsMulAction :=
  sourceKind_isPointwise.isMulAction

theorem fieldKind_isMulAction (β : ℝ) : (fieldKind (N := N) (S := S) β).IsMulAction :=
  (fieldKind_isPointwise β).isMulAction

theorem pointDataKind_isMulAction : (pointDataKind (N := N) (S := S)).IsMulAction :=
  pointDataKind_isPointwise.isMulAction

theorem fieldLapKind_isMulAction (β : ℝ) : (fieldLapKind (N := N) (S := S) β).IsMulAction :=
  (fieldLapKind_isPointwise β).isMulAction

theorem divKind_isMulAction (β : ℝ) : (divKind (N := N) (S := S) β).IsMulAction :=
  (divKind_isPointwise β).isMulAction

variable [NeZero N]

/-! ### Seminorms -/

/-- **The block norms of the data are continuous seminorms.** -/
theorem dataKind_isContinuousBlockSeminorm :
    (dataKind (N := N) S).IsContinuousBlockSeminorm :=
  (WilsonLoop.dataKind_isBlockSeminorm S).isContinuousBlockSeminorm

/-- **The block norms of the sources are seminorms** (`def:block-bounds`(i):
`max_{x ∈ Δ(y)}|f(x)|`). -/
theorem sourceKind1_isBlockSeminorm : (sourceKind1 (N := N) (S := S)).IsBlockSeminorm where
  toIsBlockNorm := sourceKind1_isBlockNorm
  add_le _ f g y := supSet_add_le_add f g (blockOf y)

theorem sourceKind1_isContinuousBlockSeminorm :
    (sourceKind1 (N := N) (S := S)).IsContinuousBlockSeminorm :=
  sourceKind1_isBlockSeminorm.isContinuousBlockSeminorm

/-- **The block norms of the sources (`0`-forms) are seminorms which dominate the norm**
(`def:block-bounds`(i): `max_{x ∈ Δ(y)}|f(x)|`). -/
theorem sourceKind_isBlockSeminorm : (sourceKind (N := N) (S := S)).IsBlockSeminorm where
  nonneg _ f y := supSet_nonneg' _ _
  smul _ c f y := supSet_smul (fun _ : Unit ↦ f) _ c
  dominates _ := (sourceKind_isPointwise.isUniformlyDominating (fun _ _ _ ↦ supSet_nonneg' _ _)
    (fun _ ↦ 1) fun _ f x ↦ ⟨blockPoint x, by
      rw [one_mul]; exact le_supSet (fun _ : Unit ↦ f) _ () (mem_blockOf_blockPoint x)⟩).dominates _
  add_le _ f g y := supSet_add_le_add (fun _ : Unit ↦ f) (fun _ ↦ g) _

theorem sourceKind_isContinuousBlockSeminorm :
    (sourceKind (N := N) (S := S)).IsContinuousBlockSeminorm :=
  sourceKind_isBlockSeminorm.isContinuousBlockSeminorm

/-- **The block norms of the fields are seminorms** (`def:block-bounds`(ii): `N_y(u)`, a maximum
of the values, the covariant differences and their local Hölder moduli). -/
theorem fieldKind1_isBlockSeminorm (β : ℝ) : (fieldKind1 (N := N) (S := S) β).IsBlockSeminorm where
  toIsBlockNorm := fieldKind1_isBlockNorm β
  add_le U u u' y := retainedBlockNorm_field_add_le U β u u' y

theorem fieldKind1_isContinuousBlockSeminorm (β : ℝ) :
    (fieldKind1 (N := N) (S := S) β).IsContinuousBlockSeminorm :=
  (fieldKind1_isBlockSeminorm β).isContinuousBlockSeminorm

/-- **The norm of a field is dominated by its block norms with a constant which does not depend on
the configuration**: `‖u(x)‖ ≤ a₀a_y N_y(u)` at the point `y` of `𝐁` whose block contains `x`. -/
theorem fieldKind1_isUniformlyDominating (β : ℝ) :
    (fieldKind1 (N := N) (S := S) β).IsUniformlyDominating :=
  (fieldKind1_isPointwise β).isUniformlyDominating (retainedBlockNorm_field_nonneg · β)
    (fun y ↦ a0 S * aB S y) fun U u c ↦ ⟨blockPoint c.2,
      (norm_le_pi_norm (fun i ↦ u i c.2) c.1).trans
        (norm_le_retainedBlockNorm_field U β u (mem_blockOf_blockPoint c.2))⟩

theorem fieldKind_isUniformlyDominating (β : ℝ) :
    (fieldKind (N := N) (S := S) β).IsUniformlyDominating :=
  (fieldKind_isPointwise β).isUniformlyDominating (fun U _ ↦ retainedBlockNorm_field_nonneg U β _)
    (fun y ↦ a0 S * aB S y) fun U u x ↦ ⟨blockPoint x,
      (norm_le_pi_norm (fun _ : Fin 1 ↦ u x) 0).trans
        (norm_le_retainedBlockNorm_field U β _ (mem_blockOf_blockPoint x))⟩

/-- **The block norms of the fields (`0`-forms) are seminorms which dominate the norm**
(`def:block-bounds`(ii)). -/
theorem fieldKind_isBlockSeminorm (β : ℝ) : (fieldKind (N := N) (S := S) β).IsBlockSeminorm where
  nonneg U _ y := retainedBlockNorm_field_nonneg U β _ y
  smul U c u y := retainedBlockNorm_field_smul U β c (fun _ ↦ u) y
  dominates := (fieldKind_isUniformlyDominating β).dominates
  add_le U u u' y := retainedBlockNorm_field_add_le U β (fun _ ↦ u) (fun _ ↦ u') y

theorem fieldKind_isContinuousBlockSeminorm (β : ℝ) :
    (fieldKind (N := N) (S := S) β).IsContinuousBlockSeminorm :=
  (fieldKind_isBlockSeminorm β).isContinuousBlockSeminorm

/-! ### The fields with their Laplacians -/

section FieldLap

variable (β : ℝ)

omit [NeZero N] in
/-- The block norm of a field with its Laplacian: `N_y(u) + a_j‖Δ_𝐔u‖_{∞,Δ(y)}`, the spacing
`a_j = a₀L^{j(y)}` (`def:divergence-kinds`(v)). -/
theorem fieldLapKind_blk (U : Config N (SequenceAverages.N0 S)) (u : Fine → Mat) (y : Bp S) :
    (fieldLapKind (N := N) (S := S) β).blk U u y = retainedBlockNorm U β (.field 1) (fun _ ↦ u) y +
      a0 S * aB S y * supSet (fun _ : Unit ↦ Lap (PairConcrete.aC S) U u) (blockOf y) :=
  rfl

theorem fieldLapKind_blk_nonneg (U : Config N (SequenceAverages.N0 S)) (u : Fine → Mat)
    (y : Bp S) : 0 ≤ (fieldLapKind (N := N) (S := S) β).blk U u y :=
  add_nonneg (retainedBlockNorm_field_nonneg U β _ y)
    (mul_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le (supSet_nonneg' _ _))

theorem fieldLapKind_isUniformlyDominating :
    (fieldLapKind (N := N) (S := S) β).IsUniformlyDominating :=
  (fieldLapKind_isPointwise β).isUniformlyDominating (fieldLapKind_blk_nonneg β)
    (fun y ↦ a0 S * aB S y) fun U u x ↦ ⟨blockPoint x,
      ((norm_le_pi_norm (fun _ : Fin 1 ↦ u x) 0).trans
        (norm_le_retainedBlockNorm_field U β _ (mem_blockOf_blockPoint x))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg
          (mul_pos (a0_pos S) (aB_pos S _)).le (supSet_nonneg' _ _)))
          (mul_pos (a0_pos S) (aB_pos S _)).le)⟩

/-- **The block norms of the fields with their Laplacians are seminorms which dominate the norm**
(`def:divergence-kinds`(v): `N^Δ_y(u) = N_y(u) + a_j‖Δ_𝐔u‖_{∞,Δ(y)}`). -/
theorem fieldLapKind_isBlockSeminorm : (fieldLapKind (N := N) (S := S) β).IsBlockSeminorm where
  nonneg := fieldLapKind_blk_nonneg β
  smul U c u y := by
    rw [fieldLapKind_blk, fieldLapKind_blk, Lap_smul,
      show (fun _ : Unit ↦ c • Lap (PairConcrete.aC S) U u) =
        c • fun _ ↦ Lap (PairConcrete.aC S) U u from rfl, supSet_smul,
      show (fun _ : Fin 1 ↦ c • u) = c • fun _ ↦ u from rfl, retainedBlockNorm_field_smul]
    ring
  dominates := (fieldLapKind_isUniformlyDominating β).dominates
  add_le U u u' y := by
    rw [fieldLapKind_blk, fieldLapKind_blk, fieldLapKind_blk, Lap_add,
      show (fun _ : Unit ↦ Lap (PairConcrete.aC S) U u + Lap (PairConcrete.aC S) U u') =
        (fun _ ↦ Lap (PairConcrete.aC S) U u) + fun _ ↦ Lap (PairConcrete.aC S) U u' from rfl,
      add_add_add_comm, ← mul_add]
    exact add_le_add (retainedBlockNorm_field_add_le U β (fun _ ↦ u) (fun _ ↦ u') y)
      (mul_le_mul_of_nonneg_left (supSet_add_le_add _ _ _) (mul_pos (a0_pos S) (aB_pos S y)).le)

theorem fieldLapKind_isContinuousBlockSeminorm :
    (fieldLapKind (N := N) (S := S) β).IsContinuousBlockSeminorm :=
  (fieldLapKind_isBlockSeminorm β).isContinuousBlockSeminorm

end FieldLap

/-! ### The sources in divergence form -/

section Div

variable (β : ℝ)

omit [NeZero N] in
/-- The block norm of a source in divergence form: `‖p'‖_{∞,Δ(y)} + a_j⁻¹(‖K'‖_{∞,Δ̃(y)} +
[K']_{β;y} + ‖ψ'‖_{∞,Δ̃(y)} + [ψ']_{β;y})`, the spacing `a_j = a₀L^{j(y)}`
(`def:divergence-kinds`(iv)). -/
theorem divKind_blk (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) (y : Bp S) :
    (divKind (N := N) (S := S) β).blk U s y = supSet s.2.2 (blockOf y) +
      (a0 S * aB S y)⁻¹ * (supSet (fun i : Fin 4 × Fin 4 ↦ s.1 i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 ↦ s.1 i.1 i.2) y +
        supSet (fun _ : Unit ↦ s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit ↦ s.2.1) y) :=
  rfl

theorem divKind_isUniformlyDominating : (divKind (N := N) (S := S) β).IsUniformlyDominating := by
  refine (divKind_isPointwise β).isUniformlyDominating (divKind_blk_nonneg β)
    (fun y ↦ max 1 (a0 S * aB S y)) fun U s c ↦ ?_
  have hparts (x : Fine) := divKind_parts β U s (blockPoint x) le_rfl
  have h0 (x : Fine) := divKind_blk_nonneg β U s (blockPoint x)
  rcases c with ⟨μ, ν, x⟩ | x | ⟨μ, x⟩
  · exact ⟨blockPoint x, ((hparts x).2.1 μ ν x (mem_blockTilde_blockPoint x)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 x))⟩
  · exact ⟨blockPoint x, ((hparts x).2.2.1 x (mem_blockTilde_blockPoint x)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 x))⟩
  · exact ⟨blockPoint x, ((hparts x).1 μ x (mem_blockOf_blockPoint x)).trans
      (le_mul_of_one_le_left (h0 x) (le_max_left _ _))⟩

/-- **The block norms of the sources in divergence form are seminorms which dominate the norm**
(`def:divergence-kinds`(iv): `‖p'‖_{∞,Δ(y)} + a_j⁻¹(‖K'‖_{∞,Δ̃(y)} + [K']_{β;y} + ‖ψ'‖_{∞,Δ̃(y)} +
[ψ']_{β;y})`). -/
theorem divKind_isBlockSeminorm : (divKind (N := N) (S := S) β).IsBlockSeminorm where
  nonneg := divKind_blk_nonneg β
  smul U c s y := by
    simp only [divKind_blk]
    rw [show (c • s).2.2 = c • s.2.2 from rfl, show (fun _ : Unit ↦ (c • s).2.1) =
        c • fun _ ↦ s.2.1 from rfl, show (fun i : Fin 4 × Fin 4 ↦ (c • s).1 i.1 i.2) =
        c • fun i : Fin 4 × Fin 4 ↦ s.1 i.1 i.2 from rfl, supSet_smul, supSet_smul, supSet_smul,
      localHolder_smul, localHolder_smul]
    ring
  dominates := (divKind_isUniformlyDominating β).dominates
  add_le U s s' y := by
    simp only [divKind_blk]
    rw [show (s + s').2.2 = s.2.2 + s'.2.2 from rfl, show (fun _ : Unit ↦ (s + s').2.1) =
        (fun _ ↦ s.2.1) + fun _ ↦ s'.2.1 from rfl,
      show (fun i : Fin 4 × Fin 4 ↦ (s + s').1 i.1 i.2) =
        (fun i : Fin 4 × Fin 4 ↦ s.1 i.1 i.2) + fun i : Fin 4 × Fin 4 ↦ s'.1 i.1 i.2 from rfl]
    have hw := inv_nonneg.2 (mul_pos (a0_pos S) (aB_pos S y)).le
    have := supSet_add_le_add s.2.2 s'.2.2 (blockOf y)
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
      (supSet_add_le_add (fun i : Fin 4 × Fin 4 ↦ s.1 i.1 i.2) (fun i ↦ s'.1 i.1 i.2) (blockTilde y))
      (localHolder_add_le_add U β (fun i : Fin 4 × Fin 4 ↦ s.1 i.1 i.2) (fun i ↦ s'.1 i.1 i.2) y))
      (supSet_add_le_add (fun _ : Unit ↦ s.2.1) (fun _ ↦ s'.2.1) (blockTilde y)))
      (localHolder_add_le_add U β (fun _ : Unit ↦ s.2.1) (fun _ ↦ s'.2.1) y)) hw
    linarith

theorem divKind_isContinuousBlockSeminorm :
    (divKind (N := N) (S := S) β).IsContinuousBlockSeminorm :=
  (divKind_isBlockSeminorm β).isContinuousBlockSeminorm

end Div

/-! ### Locally uniform constants -/

/-- **The block norms of the data have locally uniform constants**: they do not depend on the
configuration. -/
theorem dataKind_isLocallyUniform : (dataKind (N := N) S).IsLocallyUniform :=
  dataKind_isContinuousBlockSeminorm.isLocallyUniform fun _ _ _ _ ↦ rfl

/-- **The block norms of the sources have locally uniform constants**: they do not depend on the
configuration. -/
theorem sourceKind1_isLocallyUniform : (sourceKind1 (N := N) (S := S)).IsLocallyUniform :=
  sourceKind1_isContinuousBlockSeminorm.isLocallyUniform fun _ _ _ _ ↦ rfl

theorem sourceKind_isLocallyUniform : (sourceKind (N := N) (S := S)).IsLocallyUniform :=
  sourceKind_isContinuousBlockSeminorm.isLocallyUniform fun _ _ _ _ ↦ rfl

/-- **The block norms of the fields have locally uniform constants**: they are continuous in the
configuration, and dominate the norm with a constant which does not depend on it. -/
theorem fieldKind1_isLocallyUniform (β : ℝ) : (fieldKind1 (N := N) (S := S) β).IsLocallyUniform :=
  (fieldKind1_isBlockSeminorm β).isLocallyUniform_of_continuous
    (fun u y ↦ continuous_retainedBlockNorm_field β u y) (fieldKind1_isUniformlyDominating β)

theorem fieldKind_isLocallyUniform (β : ℝ) : (fieldKind (N := N) (S := S) β).IsLocallyUniform :=
  (fieldKind_isBlockSeminorm β).isLocallyUniform_of_continuous
    (fun u y ↦ continuous_retainedBlockNorm_field β (fun _ ↦ u) y)
    (fieldKind_isUniformlyDominating β)

/-- **The block norms of the fields with their Laplacians have locally uniform constants.** -/
theorem fieldLapKind_isLocallyUniform (β : ℝ) :
    (fieldLapKind (N := N) (S := S) β).IsLocallyUniform :=
  (fieldLapKind_isBlockSeminorm β).isLocallyUniform_of_continuous
    (fun u y ↦ (continuous_retainedBlockNorm_field β (fun _ ↦ u) y).add (continuous_const.mul
      (continuous_supSet_of (fun _ x ↦ continuous_Lap _ u x) _)))
    (fieldLapKind_isUniformlyDominating β)

/-- **The block norms of the sources in divergence form have locally uniform constants**: only
their Hölder moduli depend on the configuration, through its transports. -/
theorem divKind_isLocallyUniform (β : ℝ) : (divKind (N := N) (S := S) β).IsLocallyUniform :=
  (divKind_isBlockSeminorm β).isLocallyUniform_of_continuous
    (fun s y ↦ by
      simp only [divKind_blk]
      have hK := continuous_localHolder_fun β
        (F := fun (_ : Config N (SequenceAverages.N0 S)) (i : Fin 4 × Fin 4) ↦ s.1 i.1 i.2)
        (fun _ _ ↦ continuous_const) y
      have hψ := continuous_localHolder_fun β
        (F := fun (_ : Config N (SequenceAverages.N0 S)) (_ : Unit) ↦ s.2.1)
        (fun _ _ ↦ continuous_const) y
      exact continuous_const.add (continuous_const.mul
        (((continuous_const.add hK).add continuous_const).add hψ)))
    (divKind_isUniformlyDominating β)

/-! ### The data on `𝐁` -/

omit [NeZero N] in
/-- If every site is a point of `𝐁`, the block norms `‖μ(y)‖` of the data on `𝐁` dominate the
norm with a constant which does not depend on the configuration. -/
theorem pointDataKind_isUniformlyDominating (h : ∀ x : Fine, x ∈ detB S.toDomSeq) :
    (pointDataKind (N := N) (S := S)).IsUniformlyDominating :=
  pointDataKind_isPointwise.isUniformlyDominating (fun _ _ _ ↦ norm_nonneg _) (fun _ ↦ 1)
    fun _ _ x ↦ ⟨⟨x, h x⟩, (one_mul _).ge⟩

/-- **The block norms of the data on `𝐁` dominate the norm at a configuration if and only if every
site is a point of `𝐁`**: a function on the sites which vanishes on `𝐁` has the block norms `0`. -/
theorem pointDataKind_dominates_iff (U : Config N (SequenceAverages.N0 S)) :
    (∃ C, ∀ f, ‖f‖ ≤ C * ∑ y, (pointDataKind (N := N) (S := S)).blk U f y) ↔
      ∀ x : Fine, x ∈ detB S.toDomSeq := by
  refine ⟨fun ⟨C, hC⟩ x ↦ ?_, fun h ↦ (pointDataKind_isUniformlyDominating h).dominates U⟩
  by_contra hx
  have h0 : ∑ y, (pointDataKind (N := N) (S := S)).blk U (Pi.single x (1 : Mat)) y = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      change ‖(Pi.single x (1 : Mat) : Fine → Mat) y.1‖ = 0
      have hy : y.1 ≠ x := fun h ↦ hx (h ▸ y.2)
      rw [Pi.single_eq_of_ne hy, norm_zero]
  have h1 := hC (Pi.single x (1 : Mat))
  rw [h0, mul_zero, norm_le_zero_iff] at h1
  simpa using congrFun h1 x

/-- **`pointDataKind` satisfies `IsBlockNorm` if and only if every site is a point of `𝐁`**
(Core, `def:block-bounds`(iii): the data on `𝐁` are functions on `𝐁`, whereas upstream's
`pointDataKind` carries them as functions on all the sites, whose values off `𝐁` its block norms
do not see). -/
theorem pointDataKind_isBlockNorm_iff :
    (pointDataKind (N := N) (S := S)).IsBlockNorm ↔ ∀ x : Fine, x ∈ detB S.toDomSeq :=
  ⟨fun h ↦ (pointDataKind_dominates_iff (fun _ _ ↦ 1)).1 (h.dominates _), fun h ↦
    ⟨fun _ _ _ ↦ norm_nonneg _, fun _ c f y ↦ norm_smul c (f y.1),
      (pointDataKind_isUniformlyDominating h).dominates⟩⟩

open Filter in
/-- **`pointDataKind` has locally uniform constants if and only if every site is a point of
`𝐁`**: the bound `‖μ(y)‖ ≤ ‖μ‖` holds always, the domination only then. -/
theorem pointDataKind_isLocallyUniform_iff :
    (pointDataKind (N := N) (S := S)).IsLocallyUniform ↔ ∀ x : Fine, x ∈ detB S.toDomSeq := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun _ ↦ ⟨1, Eventually.of_forall fun _ f y ↦
    (one_mul ‖f‖).symm ▸ norm_le_pi_norm f y.1⟩,
      fun _ ↦ (pointDataKind_isUniformlyDominating h).imp fun _ hC ↦ Eventually.of_forall hC⟩⟩
  obtain ⟨C, hC⟩ := h.dominates fun _ _ ↦ 1
  obtain ⟨U, hU⟩ := hC.exists
  exact (pointDataKind_dominates_iff U).1 ⟨C, hU⟩

/-- **`pointDataKind` satisfies `IsBlockNorm` if and only if every block is a single site**, that
is, every site has the scale `0` (`SmallFieldBlocks.forall_mem_detB_iff`); it fails as soon as
`Ω_1` contains a site of the fine lattice (`SmallFieldBlocks.exists_notMem_detB_iff`). -/
theorem pointDataKind_isBlockNorm_iff_sc_eq_zero :
    (pointDataKind (N := N) (S := S)).IsBlockNorm ↔ ∀ x : Fine, S.toDomSeq.sc x = 0 :=
  pointDataKind_isBlockNorm_iff.trans (forall_mem_detB_iff _)

/-- **`pointDataKind` has locally uniform constants if and only if every block is a single
site.** -/
theorem pointDataKind_isLocallyUniform_iff_sc_eq_zero :
    (pointDataKind (N := N) (S := S)).IsLocallyUniform ↔ ∀ x : Fine, S.toDomSeq.sc x = 0 :=
  pointDataKind_isLocallyUniform_iff.trans (forall_mem_detB_iff _)

end CoreLean.WalkFamilies
