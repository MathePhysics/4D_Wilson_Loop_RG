module

public import CoreLean.WilsonLoop.Core.FaceStencil
public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.TowerFibresAdjoint

/-!
# The spread of a level and its symbol

The step `Q̃_j(1)` of the levels of a chain is onto (Supplement `S-eq:linear-setting`, "`Q` is
onto"): the compression of the face spread (`MultiscaleAverages.faceSpread`; our construction) is
a right inverse, the *spread* `chainLevelSpread` from the `𝔤`-valued `1`-forms of the level
`j + 1` to those of the level `j` (`chainLevelStep_one_comp_chainLevelSpread`).  Read on the
symbols (Supplement `S-sec:symbols`), the spread commutes with the translations of `T^{(n+1)}`,
which act on the levels through the decimations (`isIntertwiningMap_chainLevelSpread`,
"Cosets"), and its transpose is the face stencil, a stencil followed by a decimation
(`adjoint_chainLevelSpread`), with a finitely supported limit kernel.  So the spread has a
continuous periodic symbol along the chain, the adjoint of the symbol of the face stencil
(`exists_hasFibreSymbol_chainLevelSpread`, `HasFibreSymbol.adjoint`), and this symbol is a right
inverse of the symbol of the step.

## Main definitions

* `ZeroCouplingSetting.chainLevelSpread n m j`: the spread of the level `j`, the compression of
  the face spread.
* `ZeroCouplingSetting.complexChainLevelSpread n m j`: its complex extension.

## Main statements

* `ZeroCouplingSetting.chainLevelStep_one_comp_chainLevelSpread`: `Q̃_j(1)` after the spread is
  the identity; `complexChainLevelStep_one_comp_complexChainLevelSpread` for the extensions.
* `ZeroCouplingSetting.isIntertwiningMap_chainLevelSpread`,
  `ZeroCouplingSetting.isIntertwiningMap_translation_complexChainLevelSpread`: the spread and its
  extension commute with the translations.
* `ZeroCouplingSetting.adjoint_chainLevelSpread`: the transpose of the spread is the compression
  of the face stencil.
* `ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelSpread`: the spread has, along the chain,
  the adjoint of the symbol of a finitely supported kernel.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-eq:linear-setting`, `S-sec:symbols` ("Cosets",
  "Symbols").
* Core `prop:relative-average`(v), `prop:momentum-space`(i),(iv).
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup MultiscaleAverages
open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-! ### The spread -/

/-- **The spread of the level `j`** (our construction; it witnesses Supplement
`S-eq:linear-setting`, "`Q` is onto"): the compression of the face spread
(`MultiscaleAverages.faceSpread`) from the `𝔤`-valued `1`-forms of the level `j + 1` to those of
the level `j`, a right inverse of the step `Q̃_j(1)`
(`chainLevelStep_one_comp_chainLevelSpread`). -/
def chainLevelSpread (n m j : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  LieSpace.compressForm1L2 G.lieInput_of_compactSpace
    ((faceSpread (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
      j).restrictScalars ℝ)

/-- **The complex extension of the spread** to the `𝔤^c`-valued `1`-forms of the levels
(`RealForm.extendHom`). -/
noncomputable abbrev complexChainLevelSpread (n m j : ℕ) :
    (Fin 4 × Site (P.levelSize n m (j + 1)) → G.lieCSubmodule G.lieInput_of_compactSpace) →ₗ[ℂ]
      (Fin 4 × Site (P.levelSize n m j) → G.lieCSubmodule G.lieInput_of_compactSpace) :=
  (cellForm (Fin 4 × Site (P.levelSize n m (j + 1)))).extendHom
    (cellForm (Fin 4 × Site (P.levelSize n m j))) (P.chainLevelSpread n m j)

/-- **The spread is a right inverse of the step at `U = 1`** (Supplement `S-eq:linear-setting`,
"`Q` is onto"): for `j ≤ n`, `Q̃_j(1)` after the spread of the level `j` is the identity
(`chainLevelStep_one`, `compressForm1L2_Qstep_one_comp_compressForm1L2_faceSpread`). -/
theorem chainLevelStep_one_comp_chainLevelSpread {n j : ℕ} (m : ℕ) (hj : j ≤ n) :
    P.chainLevelStep n m 1 j ∘ₗ P.chainLevelSpread n m j = LinearMap.id := by
  rw [P.chainLevelStep_one m (by omega), chainLevelSpread]
  exact compressForm1L2_Qstep_one_comp_compressForm1L2_faceSpread _
    (P.le_chainScales_k m (by omega))

/-- **The complex extension of the spread is a right inverse of that of the step** at `U = 1`
(`chainLevelStep_one_comp_chainLevelSpread`, `RealForm.extendHom_comp`). -/
theorem complexChainLevelStep_one_comp_complexChainLevelSpread {n j : ℕ} (m : ℕ) (hj : j ≤ n) :
    P.complexChainLevelStep n m 1 j ∘ₗ P.complexChainLevelSpread n m j = LinearMap.id := by
  rw [complexChainLevelStep, complexChainLevelSpread, ← RealForm.extendHom_comp,
    P.chainLevelStep_one_comp_chainLevelSpread m hj, RealForm.extendHom_id]

/-! ### It commutes with the translations -/

section Translations

variable {n m : ℕ} {H : Type*} [AddCommGroup H]
  (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))

/-- **The spread commutes with the translations** (Supplement `S-sec:symbols`, "Cosets"): for
`j ≤ n` it intertwines the translations `ψ_{j+1} ∘ θ` and `ψ_j ∘ θ` of the levels, the face spread
commuting with the translations through the decimation (`MultiscaleAverages.faceSpread_translate`,
`up_towerTranslationHom`). -/
theorem isIntertwiningMap_chainLevelSpread {j : ℕ} (hj : j ≤ n) :
    (bondTranslationRep ((P.towerTranslationHom n m (j + 1)).comp θ)
        G.lieInput_of_compactSpace).IsIntertwiningMap
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace)
      (P.chainLevelSpread n m j) := by
  have := isIntertwiningMap_compressForm1L2 (hG := G.lieInput_of_compactSpace)
    (φ := (P.towerTranslationHom n m (j + 1)).comp θ) (φ' := (P.towerTranslationHom n m j).comp θ)
    (T := (faceSpread (P.chainScales n m).blockRadius (P.chainScales n m).mT
      (P.chainScales n m).k j).restrictScalars ℝ) (MonoidHom.id (Multiplicative H)) fun k B ↦ by
      change faceSpread _ _ _ _ _ = _
      rw [faceSpread_translate (P.le_chainScales_k m (by omega))]
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, P.up_towerTranslationHom hj]
      rfl
  rw [MonoidHom.comp_id, MonoidHom.comp_id] at this
  exact this

/-- **The complex extension of the spread commutes with the translations of `T^{(n+1)}`**
(`isIntertwiningMap_chainLevelSpread`, `IsIntertwiningMap.extendHom_translationL2`). -/
theorem isIntertwiningMap_translation_complexChainLevelSpread {j : ℕ} (hj : j ≤ n) :
    (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m (j + 1)))).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m j)))
      (P.complexChainLevelSpread n m j) :=
  (P.isIntertwiningMap_chainLevelSpread (AddMonoidHom.id _) hj).extendHom_translationL2 _ _

end Translations

/-! ### Its symbol -/

/-- **The transpose of the spread is the compression of the face stencil**
(`adjoint_compressL2_faceStencil`). -/
theorem adjoint_chainLevelSpread (n m j : ℕ) :
    (P.chainLevelSpread n m j).adjoint =
      LieSpace.compressL2 G.lieInput_of_compactSpace
        ((faceStencil (P.chainScales n m).blockRadius (P.chainScales n m).mT
          (P.chainScales n m).k j Mat).restrictScalars ℝ) := by
  rw [chainLevelSpread, ← adjoint_compressL2_faceStencil, LinearMap.adjoint_adjoint]

/-- **The complex extension of the transpose of the spread is the face stencil** on the
`𝔤^c`-valued forms (`adjoint_chainLevelSpread`, `extendHom_compressL2_faceStencil`). -/
theorem extendHom_adjoint_chainLevelSpread (n m j : ℕ) :
    (cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m (j + 1)))) (P.chainLevelSpread n m j).adjoint =
      faceStencil (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
        (G.lieCSubmodule G.lieInput_of_compactSpace) := by
  rw [adjoint_chainLevelSpread, extendHom_compressL2_faceStencil]

/-- **The spread has a symbol along the chain** (Supplement `S-sec:symbols`, "Symbols"): for
`j ≤ n`, the fibres of its complex extension, from the cells of the bonds of the level `j + 1` to
those of the level `j`, are eventually the adjoints `σ(p)^*` (`RealForm.adjoint`) of the symbol
`σ = Σ_{k ∈ S} e^{ip·k} κ(k)` of a kernel `κ` of finite range.  The transpose of the spread is the
face stencil (`adjoint_chainLevelSpread`), a stencil followed by a decimation, with a finitely
supported limit kernel (`exists_hasLimitKernel_towerBondChart_funLeft_up_comp_stencilOp`); both
commute with the translations, so the fibres of the spread are the adjoints of those of the face
stencil (`HasFibreSymbol.adjoint`). -/
theorem exists_hasFibreSymbol_chainLevelSpread (n j : ℕ) (hj : j ≤ n) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m (j + 1) (by omega))
        (fun m ↦ P.towerBondChart n m j (by omega)) (fun m ↦ P.complexChainLevelSpread n m j)
        fun p ↦ (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).adjoint
          (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))))) (kernelSymbol S κ p) := by
  obtain ⟨S, κ, hS, h⟩ := P.exists_hasLimitKernel_towerBondChart_funLeft_up_comp_stencilOp n j hj
    (faceShift ((L - 1) / 2)) fun p μ' μ ↦ faceCoeff ((L - 1) / 2) p μ' μ •
      (LinearMap.id : G.lieCSubmodule G.lieInput_of_compactSpace →ₗ[ℂ] _)
  have hT := h.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS
  replace hT : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j (by omega))
      (fun m ↦ P.towerBondChart n m (j + 1) (by omega)) (fun m ↦
        (cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m (j + 1)))) (P.chainLevelSpread n m j).adjoint)
      (kernelSymbol S κ) := by
    simp only [extendHom_adjoint_chainLevelSpread, faceStencil_eq_funLeft_comp_scalarStencilOp,
      scalarStencilOp_eq_stencilOp]
    -- the radius of the blocks of the chain is `(L - 1)/2` by definition
    exact hT
  refine ⟨S, κ, hS, ?_⟩
  simpa only [LinearMap.adjoint_adjoint] using hT.adjoint _ _
    (.of_forall fun _ ↦
      (P.isIntertwiningMap_chainLevelSpread (AddMonoidHom.id _) hj).extendHom_adjoint_translationL2
        _ _)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
