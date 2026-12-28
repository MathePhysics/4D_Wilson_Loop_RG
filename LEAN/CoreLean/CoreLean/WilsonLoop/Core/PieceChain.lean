module

public import CoreLean.WilsonLoop.Core.ExpansionDomains
public import CoreLean.WilsonLoop.Core.PieceExpansion

/-!
# The chain of a piece

A piece of a term of the label (Core `def:term-pieces`) is a coefficient of three successive
expansions of the term at the third configuration of the chain on the domains
`Y₁ ⊂ Y₂(σ₁) ⊂ Y₃(σ₁, σ₂) ⊂ Y`.  `Core/WilsonPartFields.lean` forms the chain with its three fields
on the domains of a body.  This file forms it on any four domains, with the fields of the term in
all components in `Y₁`, and defines the pieces.

## Main definitions

* `Label.ChainRegions`: four domains `Y₁`, `Y₂`, `Y₃`, `Y`; `Label.bodyRegions`, those of a body.
* `Label.glueOldFields`: the field `F` of the label in the components in `Y₁`.
* `Label.AreSmallOld.regionFirstField`, `.regionSecondField`, `.regionThirdField`: `𝐇₃`, `𝐇₂`, `𝐇₁`.
* `Label.AreSmallOld.regionFirstConfig`, `.regionSecondConfig`, `.regionConfig`: `c₃`, `c₂`, `c₁`.
* `Label.AreSmallOld.AreRegionFrames`: the frames are those of the pairs of the chain.
* `Label.expansionRegions`: the domains at the outer cubes `σ = (σ₁, σ₂, σ₃)`; `Label.pieceRegions`
  and `Label.bodyPieceRegions`, those of a term and of a function of the third configuration on a
  body.
* `Label.ChainRegions.parameters`: parameters cut off to the cubes with a margin in the domains.
* `Label.pieceOf`, `Label.bodyPieceOf`: the pieces `𝖥_{T;σ}` and `T_{X;σ}`.

## Main statements

* `Label.AreSmallOld.regionConfig_bodyRegions`: on the domains of a body the third configuration is
  that of the Wilson part (`Label.AreSmallOld.bodyConfig`).
* `Label.AreSmallOld.areRegionFrames_bodyRegions`: so are the conditions on the frames.
* `Label.ChainRegions.isChainParameters`: the parameters are of the kind of `prop:parameter-field`.
* `Label.AreSmallOld.bodyPieceOf_empty`: the piece of a body without outer parameters is the value
  on the domains of the body at the parameters `1` of `def:wilson-part`.

## Implementation notes

* **The term.**  The pieces are formed of any function `Φ` of the domains and the parameters.  For a
  regular term `Φ 𝒴 t` is the term at the pair of `regionConfig … 𝒴 t`; a boundary term is read at a
  rotation and a boundary field as well, which are functions of the same variables.
* **The frames** of the pairs of `𝐇₂` and `𝐇₁` are functions of the domains and the parameters.  The
  Core forms them by a flow (`lem:collar-flow`); here they are an argument, and
  `Label.AreSmallOld.AreRegionFrames` says what they have to be.
* **The parameters.**  "Outer parameters extended by zero, inner ones equal to one": the inner
  parameters of the components which are not admitted are cut off, since they do not lie in the
  domains.

## References

* Core `def:chain-pair`, `def:chain-fields`, `def:term-pieces`, `def:wilson-part`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The domains -/

/-- **The four domains `Y₁ ⊂ Y₂ ⊂ Y₃ ⊂ Y` of a chain** (Core `def:chain-pair`).  `Y₂`, `Y₃` and `Y`
are sets of cubes of `π_n`.  `Y₁` may be a union of cubes of the finer grid of side `(M/L)a_n`, and
is a set of sites. -/
structure ChainRegions (ℓ : Label C n) where
  /-- The domain `Y₁` of the third configuration. -/
  first : Finset (Site C.size)
  /-- The domain `Y₂` of the second configuration, at which the third field is formed. -/
  second : Finset (C.pi n ℓ.ord_le).Idx
  /-- The domain `Y₃` of the first configuration, at which the second field is formed. -/
  third : Finset (C.pi n ℓ.ord_le).Idx
  /-- The domain `Y` of the pair, at which the first field is formed. -/
  pair : Finset (C.pi n ℓ.ord_le).Idx

variable (ℓ) in
/-- **The domains of the chain of a body**: `𝖻_X`, `𝖻_X^∼`, `𝖻_X^{∼2}`, `𝖻_X^{∼3}` (Core
`def:wilson-part`). -/
def bodyRegions (X : Finset (C.pi n ℓ.ord_le).Idx) : ℓ.ChainRegions where
  first := ℓ.bodyDomain X 0
  second := ℓ.bodyCubes X 1
  third := ℓ.bodyCubes X 2
  pair := ℓ.bodyCubes X 3

variable (ℓ) in
/-- **The domain `D^⊛`** (Core `def:evaluation-pairs`(ii)): `D` with one layer of cubes of the finer
grid, of side `(M/L)a_n = M a_{n-1}`, the grid `π_{n-1}` (for `n ≥ 1`). -/
def fineEnlarge (D : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Site C.size) :=
  (C.pi (n - 1) ((n.sub_le 1).trans ℓ.ord_le)).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites D)

theorem unionSites_subset_fineEnlarge (D : Finset (C.pi n ℓ.ord_le).Idx) :
    (C.pi n ℓ.ord_le).unionSites D ⊆ ℓ.fineEnlarge D :=
  CubeGrid.subset_enlargeSites _ _ _

/-- The outer cubes `(σ₁, σ₂, σ₃)` as a sequence, continued by `∅`. -/
def outerCubes {α : Type*} (σ : Fin 3 → Finset α) (i : ℕ) : Finset α :=
  if h : i < 3 then σ ⟨i, h⟩ else ∅

@[simp]
theorem outerCubes_empty {α : Type*} : outerCubes (fun _ ↦ (∅ : Finset α)) = fun _ ↦ ∅ :=
  funext fun i ↦ by simp [outerCubes]

variable {κ : Type*} [Fintype κ]

/-- **The domains `Y₁ ⊂ Y₂(σ₁) ⊂ Y₃(σ₁, σ₂) ⊂ Y(σ)` of the three expansions** (Core
`def:term-pieces`(i), (ii)), from a set `Y₁` of sites, a first domain `D°_1 = D`, and the inner
sets `I`. -/
def expansionRegions (Y₁ : Finset (Site C.size)) (I : κ → Finset (C.pi n ℓ.ord_le).Idx)
    (D : Finset (C.pi n ℓ.ord_le).Idx) (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) :
    ℓ.ChainRegions where
  first := Y₁
  second := Cubes.expansionDomain I D (outerCubes σ) 1
  third := Cubes.expansionDomain I D (outerCubes σ) 2
  pair := Cubes.expansionDomain I D (outerCubes σ) 3

variable (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))

/-- **The domains of the pieces of a term** with the reading set `D = X'_♮` (Core
`def:term-pieces`): `D°_1 = D_*`, `Y₁ = D_*^⊛`, and `I_X = X^{∼3}`. -/
def pieceRegions (D : Finset (C.pi n ℓ.ord_le).Idx)
    (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) : ℓ.ChainRegions :=
  expansionRegions (ℓ.fineEnlarge (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D))
    (fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D) σ

/-- The last domain of a piece of a term is that of `Cubes.pieceDomain`, whose geometry is Core
`lem:term-pieces`(ii), (iv). -/
theorem pieceRegions_pair (D : Finset (C.pi n ℓ.ord_le).Idx)
    (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) : (ℓ.pieceRegions 𝒳 D σ).pair =
      Cubes.pieceDomain (fun X : 𝒳 ↦ X.1) D (outerCubes σ) 3 :=
  (Cubes.pieceDomain_eq_expansionDomain 3).symm

/-- **The domains of the pieces of a function of the third configuration on the body of `X`** (Core
`def:wilson-part`, the last paragraph): `Y₁ = D°_1 = I_X = 𝖻_X`. -/
def bodyPieceRegions (X : Finset (C.pi n ℓ.ord_le).Idx)
    (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx) : ℓ.ChainRegions :=
  expansionRegions (ℓ.bodyDomain X 0) (ℓ.bodyInner 𝒳 X) (ℓ.bodyCubes X 0) σ

variable {𝒳}

/-- **Without outer parameters these are the domains of the chain of the body** (Core
`def:wilson-part`). -/
theorem AreSmallOld.bodyPieceRegions_empty {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) :
    ℓ.bodyPieceRegions 𝒳 X (fun _ ↦ ∅) = ℓ.bodyRegions X := by
  simp only [bodyPieceRegions, expansionRegions, outerCubes_empty, bodyRegions,
    h𝒳.expansionDomain_bodyCubes_empty hX (show 1 ≤ 3 by norm_num),
    h𝒳.expansionDomain_bodyCubes_empty hX (show 2 ≤ 3 by norm_num),
    h𝒳.expansionDomain_bodyCubes_empty hX le_rfl]

/-! ### The parameters -/

/-- **The parameters of the three fields on the domains** (Core `def:term-pieces`(iii),
`def:chain-fields`): of the parameters `t = (s₁, s₂, s₃)` those at the cubes of `Y₂⁻`, `Y₃⁻` and
`Y⁻`, and zero elsewhere. -/
def ChainRegions.parameters (𝒴 : ℓ.ChainRegions) (t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) :
    ℓ.ChainParameters where
  s₃ := (Cubes.shrink 1 𝒴.pair).piecewise (t 2) 0
  s₂ := (Cubes.shrink 1 𝒴.third).piecewise (t 1) 0
  s₁ := (Cubes.shrink 1 𝒴.second).piecewise (t 0) 0

/-- **The parameters are of the kind which `prop:parameter-field` asks for**, if they lie in the
polydisc of the radius `e^κ`. -/
theorem ChainRegions.isChainParameters {P : OperationParams} (𝒴 : ℓ.ChainRegions)
    {t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ} {κ : ℝ} (ht : ∀ i c, ‖t i c‖ < Real.exp κ) :
    ℓ.IsChainParameters P 𝒳 κ 𝒴.pair 𝒴.third 𝒴.second (𝒴.parameters t).s₃ (𝒴.parameters t).s₂
      (𝒴.parameters t).s₁ := by
  have key (A B : Finset (C.pi n ℓ.ord_le).Idx) (i : Fin 3) :
      CubeSystem.IsCubeParameters κ A B (B.piecewise (t i) 0) :=
    { eq_zero := fun c hc _ ↦ piecewise_eq_of_notMem _ _ _ hc
      norm_lt := fun c _ ↦ by
        by_cases hc : c ∈ B <;> simp [hc, ht i c, Real.exp_pos] }
  exact ⟨key _ _ 2, key _ _ 1, key _ _ 0⟩

/-! ### The pieces -/

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The coefficient of the three expansions** (Core `def:term-pieces`(iii)) of a function `Φ` of
the domains and the parameters of a chain: the integral over
`[0, 1]^{σ₁} × [0, 1]^{σ₂} × [0, 1]^{σ₃}` of the derivative in the outer parameters `σ`, at the
domains of `σ`, the other outer parameters zero and the inner ones, those of the cubes in the sets
`I`, one. -/
def expansionPiece (Y₁ : Finset (Site C.size)) (I : κ → Finset (C.pi n ℓ.ord_le).Idx)
    (D : Finset (C.pi n ℓ.ord_le).Idx) (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx)
    (Φ : ℓ.ChainRegions → ℓ.ChainParameters → E) : E :=
  ParamExp.stagesCoeff (univ.biUnion I) σ fun t ↦
    Φ (expansionRegions Y₁ I D σ) ((expansionRegions Y₁ I D σ).parameters t)

/-- The coefficient without outer parameters is the value at the inner parameters one. -/
theorem expansionPiece_empty [CompleteSpace E] (Y₁ : Finset (Site C.size))
    (I : κ → Finset (C.pi n ℓ.ord_le).Idx) (D : Finset (C.pi n ℓ.ord_le).Idx)
    (Φ : ℓ.ChainRegions → ℓ.ChainParameters → E) :
    expansionPiece Y₁ I D (fun _ ↦ ∅) Φ = Φ (expansionRegions Y₁ I D fun _ ↦ ∅)
      ((expansionRegions Y₁ I D fun _ ↦ ∅).parameters fun _ ↦ (univ.biUnion I).piecewise 1 0) := by
  rw [expansionPiece, ParamExp.stagesCoeff_empty]

variable (𝒳) in
/-- **The piece `𝖥_{T;σ}` of a term** (Core `def:term-pieces`(iii)) with the reading set `D = X'_♮`,
the term as a function `Φ` of the domains and the parameters of the chain. -/
def pieceOf (D : Finset (C.pi n ℓ.ord_le).Idx) (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx)
    (Φ : ℓ.ChainRegions → ℓ.ChainParameters → E) : E :=
  expansionPiece (ℓ.fineEnlarge (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D))
    (fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) (Cubes.pieceBase (fun X : 𝒳 ↦ X.1) D) σ Φ

variable (𝒳) in
/-- **The piece `T_{X;σ}` of a function of the third configuration on the body of `X`** (Core
`def:wilson-part`, the last paragraph). -/
def bodyPieceOf (X : Finset (C.pi n ℓ.ord_le).Idx) (σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx)
    (Φ : ℓ.ChainRegions → ℓ.ChainParameters → E) : E :=
  expansionPiece (ℓ.bodyDomain X 0) (ℓ.bodyInner 𝒳 X) (ℓ.bodyCubes X 0) σ Φ

variable (ℓ) in
/-- **The parameters `1` of the chain of a body** (Core `def:wilson-part`): "one on the parameter
cubes of `𝖻_X` at all three stages and zero elsewhere". -/
def bodyOnes (X : Finset (C.pi n ℓ.ord_le).Idx) : ℓ.ChainParameters where
  s₃ := (ℓ.bodyCubes X 0).piecewise 1 0
  s₂ := (ℓ.bodyCubes X 0).piecewise 1 0
  s₁ := (ℓ.bodyCubes X 0).piecewise 1 0

/-- The inner parameters one, cut off to the domains of the body, are those of `𝖻_X`: the sets
`X'^{∼3}` of the other components do not meet the domains. -/
theorem AreSmallOld.parameters_bodyRegions {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) :
    (ℓ.bodyRegions X).parameters (fun _ ↦ (univ.biUnion (ℓ.bodyInner 𝒳 X)).piecewise 1 0) =
      ℓ.bodyOnes X := by
  have key {k : ℕ} (hk : k + 1 ≤ 3) : (Cubes.shrink 1 (ℓ.bodyCubes X (k + 1))).piecewise
      ((univ.biUnion (ℓ.bodyInner 𝒳 X)).piecewise (1 : (C.pi n ℓ.ord_le).Idx → ℂ) 0) 0 =
        (ℓ.bodyCubes X 0).piecewise 1 0 := by
    funext c
    by_cases hc : c ∈ ℓ.bodyCubes X 0
    · have h₁ : c ∈ Cubes.shrink 1 (ℓ.bodyCubes X (k + 1)) := by
        rw [bodyCubes_succ]
        exact Cubes.enlargeIter_subset_iff.1 (Cubes.enlargeIter_one _).subset
          (Cubes.enlargeIter_mono_left (Nat.zero_le k) _ hc)
      have h₂ : c ∈ univ.biUnion (ℓ.bodyInner 𝒳 X) :=
        mem_biUnion.2 ⟨⟨X, hX⟩, mem_univ _, (bodyInner_self hX).symm ▸ hc⟩
      rw [piecewise_eq_of_mem _ _ _ h₁, piecewise_eq_of_mem _ _ _ h₂, piecewise_eq_of_mem _ _ _ hc]
    · rw [piecewise_eq_of_notMem _ _ _ hc]
      by_cases h₁ : c ∈ Cubes.shrink 1 (ℓ.bodyCubes X (k + 1))
      · have h₂ : c ∉ univ.biUnion (ℓ.bodyInner 𝒳 X) := fun h ↦ by
          obtain ⟨Y, -, hY⟩ := mem_biUnion.1 h
          by_cases hYX : Y.1 = X
          · exact hc (by rwa [bodyInner, ite_eq_left hYX] at hY)
          · rw [bodyInner_of_ne hYX] at hY
            exact disjoint_left.1 (h𝒳.disjoint_bodyCubes_enlargeIter hX Y.2 hYX hk le_rfl)
              (Cubes.shrink_subset _ _ h₁) hY
        rw [piecewise_eq_of_mem _ _ _ h₁, piecewise_eq_of_notMem _ _ _ h₂]
      · rw [piecewise_eq_of_notMem _ _ _ h₁]
  exact congr (congr (congrArg ChainParameters.mk (key (k := 2) le_rfl))
    (key (k := 1) (by norm_num))) (key (k := 0) (by norm_num))

/-- **The piece of a body without outer parameters is the value on the four domains of the body at
the parameters `1`** (Core `lem:wilson-part`: "the empty triple gives exactly `T(c₁[U_n; f; 1])` on
the four stated domains"). -/
theorem AreSmallOld.bodyPieceOf_empty [CompleteSpace E] {P : OperationParams}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (Φ : ℓ.ChainRegions → ℓ.ChainParameters → E) :
    ℓ.bodyPieceOf 𝒳 X (fun _ ↦ ∅) Φ = Φ (ℓ.bodyRegions X) (ℓ.bodyOnes X) := by
  have h : expansionRegions (ℓ.bodyDomain X 0) (ℓ.bodyInner 𝒳 X) (ℓ.bodyCubes X 0) (fun _ ↦ ∅) =
    ℓ.bodyRegions X := h𝒳.bodyPieceRegions_empty hX
  rw [bodyPieceOf, expansionPiece_empty, h, h𝒳.parameters_bodyRegions hX]

end Pieces

/-! ### The fields and the configurations -/

open Classical in
/-- **The field `F` of the label in the components in `Y₁`** (Core `def:chain-pair`: "let the fields
of the term be given in every component `X ⊂ Y₁`"): that of `f X` on the bonds with an end in the
set `W_h^{∼1}` of `X`, and `1` on the bonds with no end in such a set, which the chain does not
read. -/
def glueOldFields {G : GaugeGroup N} (P : OperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (Y₁ : Finset (Site C.size))
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P G) : Data G C.toScales :=
  fun i μ y ↦ Function.piecewiseFamily
    (fun X b ↦ X ∈ ℓ.componentsIn 𝒳 Y₁ ∧
      ∃ hi, b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1))
    (fun X b ↦ (f X).old i b.1 b.2) (fun _ ↦ 1) (μ, y)

/-- **In a component `X ⊂ Y₁` it is the field of `X`**, on the bonds of the orders `i ≤ n`: a bond
with an end in `W_h^{∼1}` lies in the component. -/
theorem AreSmallOld.glueOldFields_apply {G : GaugeGroup N} {P : OperationParams}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) {Y₁ : Finset (Site C.size)}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P G}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.componentsIn 𝒳 Y₁) {i : ℕ} {hi : i ≤ C.k}
    (hih : i ≤ P.oldOrder n + 1) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    ℓ.glueOldFields P 𝒳 Y₁ f i b.1 b.2 = (f X).old i b.1 b.2 := by
  have hin {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ 𝒳)
      (hbY : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd Y (P.oldOrder n) 1)) :
      (C.cells i hi).centre b.2 ∈ (C.pi n ℓ.ord_le).unionSites Y :=
    (h𝒳 Y hY).oldNbhd_subset_unionSites le_rfl (h𝒳 Y hY).oldOrder_lt (by norm_num)
      (Scales.mem_bondsWithin.1 (bondsMeeting_oldNbhd_subset_bondsWithin hi hih 1 hbY)).1
  have hX' := (mem_componentsIn.1 hX).1
  refine Function.piecewiseFamily_of_unique (p := fun X b ↦ X ∈ ℓ.componentsIn 𝒳 Y₁ ∧
    ∃ hi, b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) (a := b) ⟨hX, hi, hb⟩ ?_
  rintro Y ⟨hY, _, hbY⟩
  have hY' := (mem_componentsIn.1 hY).1
  by_contra hne
  exact disjoint_left.1 ((h𝒳 Y hY').disjoint_unionSites (h𝒳 X hX') hne) (hin hY' hbY) (hin hX' hb)

/-- **If `X` is the only component in `Y₁`, it is the field of `X`** wherever the chain reads it. -/
theorem glueOldFields_of_componentsIn_eq_singleton {G : GaugeGroup N} {P : OperationParams}
    {Y₁ : Finset (Site C.size)} {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P G}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.componentsIn 𝒳 Y₁ = {X}) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1)) :
    ℓ.glueOldFields P 𝒳 Y₁ f i b.1 b.2 = (f X).old i b.1 b.2 := by
  rw [hX, chainNbhd, singleton_biUnion] at hb
  exact Function.piecewiseFamily_of_unique (p := fun X b ↦ X ∈ ℓ.componentsIn 𝒳 Y₁ ∧
    ∃ hi, b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) (a := b)
    ⟨hX ▸ mem_singleton_self X, hi, hb⟩ fun Y hY ↦ mem_singleton.1 (hX ▸ hY.1)

variable {P : ROperationParams} {G : GaugeGroup N}

variable (𝒳) in
/-- **The centre of the chain on `Y₁` with the fields of the term**: `Label.BodyCentre.chainAt` with
the field `F` of all the components in `Y₁`. -/
def BodyCentre.chainOn {P : OperationParams} {hG : G.LieInput} (𝒵 : ℓ.BodyCentre P G hG)
    (Y₁ : Finset (Site C.size))
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P G) : ℓ.ChainCentre G :=
  { 𝒵.chain with oldField := ℓ.glueOldFields P 𝒳 Y₁ f }

variable [CompactSpace G.carrier] [NeZero N]

namespace AreSmallOld

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) {κ : ℝ}
  (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ) (F : PairFrame N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (𝒴 : ℓ.ChainRegions) (t : ℓ.ChainParameters) (𝔣 : ChainFrames N C.size)

/-- **The field `𝐇₃` of the chain on the domains `𝒴`** (Core `eq:chain-fields`), at the pair of the
frame `F` on `Y`. -/
def regionFirstField : Form1 N C.size :=
  h𝒳.firstField hL 𝔫 R s 𝒵.box 𝒴.pair t.s₃ E.new F

/-- **The configuration `c₃` of the chain on the domains `𝒴`**, on `Y₃` (Core
`def:chain-pair`(iii)), formed with `𝐇₃`. -/
def regionFirstConfig : Config N C.size :=
  h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
    𝒵.chain (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t))

/-- **The field `𝐇₂` of the chain on the domains `𝒴`** (Core `eq:chain-fields`), at the pair
`(c₃, 𝕁₃)` on `Y₃` in its frame. -/
def regionSecondField : Form1 N C.size :=
  h𝒳.secondField hL 𝔫.toBoundaryParams 𝒴.third t.s₂ E.outer
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0).cutReference F.pairConfig 𝔣.first

/-- **The configuration `c₂` of the chain on the domains `𝒴`**, on `Y₂` (Core
`def:chain-pair`(iv)), formed with `𝐇₃` and `𝐇₂`. -/
def regionSecondConfig : Config N C.size :=
  h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus ((C.pi n ℓ.ord_le).unionSites 𝒴.second)
    ((C.pi n ℓ.ord_le).unionSites 𝒴.third) 𝒵.chain (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0
      (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣) (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t))

/-- **The data `𝖵^{(0)}[𝐔]` of the label on `Y₁`** (Core `def:chain-pair`(i)), with the fields of
the term in the components in `Y₁`. -/
def regionLabelData : ComplexData N C.toScales :=
  (𝒵.chainOn 𝒳 𝒴.first f).pairLabelData P.toOperationParams 𝒳
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0) 𝒴.first

/-- **The field `𝐇₁` of the chain on the domains `𝒴`** (Core `eq:chain-fields`), at the pair of the
third field on `Y₂` in its frame. -/
def regionThirdField : Form1 N C.size :=
  h𝒳.thirdField hL 𝔫.toBoundaryParams 𝒴.second t.s₁ E.label
    (h𝒳.regionLabelData hL 𝔫 R s 𝒵 F f 𝒴) 𝔣.second

/-- **The third configuration `c₁` of the chain on the domains `𝒴`**, on `Y₁` (Core
`def:chain-pair`(v)), at the pair of the frame `F`, the fields `f` of the term, and the parameters
`t`: "the third configuration of the chain" of Core `def:term-pieces`(iii). -/
def regionConfig : Config N C.size :=
  h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus 𝒴.first
    ((C.pi n ℓ.ord_le).unionSites 𝒴.second) ((C.pi n ℓ.ord_le).unionSites 𝒴.third)
    (𝒵.chainOn 𝒳 𝒴.first f) (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f
      (h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣) (h𝒳.regionSecondField hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)
      (h𝒳.regionFirstField hL 𝔫 R s 𝒵 E F 𝒴 t))

/-- **The frames are those of the pairs of the chain on the domains `𝒴`** (Core `def:chain-fields`,
`def:chain-entries`(i), (iii)): `𝔣.first` is a frame of `(c₃, 𝕁₃)` on `Y₃`, and `𝔣.second` is a
frame of the pair of the third field on `Y₂`.  On the domains of a body this is
`Label.AreSmallOld.AreBodyFrames` (`areRegionFrames_bodyRegions`). -/
structure AreRegionFrames : Prop where
  /-- The configuration of the first frame is `c₃`. -/
  first_config : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third) 𝔣.first.pairConfig
    (h𝒳.regionFirstConfig hL 𝔫 R s 𝒵 E F f 𝒴 t)
  /-- The second entry of the first frame is `𝕁₃ = J(c₃)`. -/
  first_entry : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.third),
    𝔣.first.pairEntry (C.spacing 0 : ℂ) b.1 b.2 = current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
      (h𝒳.regionFirstConfig hL 𝔫 R s 𝒵 E F f 𝒴 t) b.1 b.2
  /-- The configuration of the second frame is `c₂` on `𝒴`, continued by `U₂`. -/
  second_config : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second) 𝔣.second.pairConfig
    (ℓ.cutPairConfig P.toOperationParams 𝒳 (h𝒳.regionSecondConfig hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)
      𝔣.inner)
  /-- The second entry of the second frame is `θJ_𝖢 + (1 - θ)𝕁₂`, with `𝕁₂ = J(c₂)`. -/
  second_entry : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites 𝒴.second),
    𝔣.second.pairEntry (C.spacing 0 : ℂ) b.1 b.2 =
      ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG
        (ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.cubeTest.eMc (11 / 2))
        (h𝒳.regionSecondConfig hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣) 𝔣.inner (current (C.spacing 0 : ℂ)
          𝔫.cubeTest.hG (h𝒳.regionSecondConfig hL 𝔫 R s 𝒵 E F f 𝒴 t 𝔣)) b.1 b.2

end Defs

/-! ### The chain of a body -/

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {κ : ℝ}
  {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {F : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {t : ℓ.ChainParameters} {𝔣 : ChainFrames N C.size} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The data of the label on the domains of a body. -/
theorem regionLabelData_bodyRegions (hX : X ∈ 𝒳) :
    h𝒳.regionLabelData hL 𝔫 R s 𝒵 F f (ℓ.bodyRegions X) = h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 F f := by
  funext i μ y
  by_cases hi : i ≤ C.k
  · exact gluedLabelData_congr_oldField (hi := hi) (b := (μ, y)) fun hb ↦
      congrArg Subtype.val (glueOldFields_of_componentsIn_eq_singleton
        (h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3)) hb)
  · simp only [regionLabelData, bodyLabelData, ChainCentre.pairLabelData, gluedLabelData, hi,
      IsEmpty.exists_iff, ite_false]
    rfl

/-- The field `𝐇₁` on the domains of a body. -/
theorem regionThirdField_bodyRegions (hX : X ∈ 𝒳) :
    h𝒳.regionThirdField hL 𝔫 R s 𝒵 E F f (ℓ.bodyRegions X) t 𝔣 =
      h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E F f t 𝔣 := by
  rw [regionThirdField, regionLabelData_bodyRegions hX]
  rfl

/-- **On the domains of a body the third configuration is that of the Wilson part** (Core
`def:wilson-part`), with the three fields of the chain of the body. -/
theorem regionConfig_bodyRegions (hX : X ∈ 𝒳) :
    h𝒳.regionConfig hL 𝔫 R s 𝒵 E F f (ℓ.bodyRegions X) t 𝔣 =
      h𝒳.bodyConfig hL 𝔫 R s X 𝒵 F.pairConfig f (h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E F f t 𝔣)
        (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E F f t 𝔣) (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E F t) := by
  rw [regionConfig, regionThirdField_bodyRegions hX]
  exact thirdConfig_congr_oldField fun i hi b _ hb ↦ glueOldFields_of_componentsIn_eq_singleton
    (h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3)) hb

/-- **On the domains of a body the frames are those of the Wilson part**. -/
theorem areRegionFrames_bodyRegions :
    h𝒳.AreRegionFrames hL 𝔫 R s 𝒵 E F f (ℓ.bodyRegions X) t 𝔣 ↔
      h𝒳.AreBodyFrames hL 𝔫 R s X 𝒵 E F f t 𝔣 :=
  ⟨fun h ↦ ⟨h.first_config, h.first_entry, h.second_config, h.second_entry⟩,
    fun h ↦ ⟨h.first_config, h.first_entry, h.second_config, h.second_entry⟩⟩

end AreSmallOld

end Label

end CoreLean.WilsonLoop
