module

public import CoreLean.WilsonLoop.Core.BondLocalMapOffsets
public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.Core.LevelFormOperators
public import CoreLean.WilsonLoop.Core.LocalFormulaSymbol
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap
public import CoreLean.WilsonLoop.Core.UnitTransportTransfer
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AdjointIsometry

/-!
# The symbol of the gauge-fixing term of the form of a level at `U = 1`

The gauge-fixing term `𝐆^{(2)}(B) = Σ_{y ∈ ys} Σ_{x ≠ y} |B̃(y, x) B|²` of the form of the unit
lattice (Core `eq:unit-gauge-fixing`, `unitGaugeForm`) is the square of the norm of the gauge-fixing
map `A : B ↦ (B̃(y, x) B)_{y, x}` (`unitGaugeFixingMap`) where the transports preserve `𝔤`
(`unitGaugeForm_valForm1L2`), so its operator is `M_gauge = Aᵀ A`
(`reFormL2Operator_unitGaugeForm`).

At `U = 1` the transports of the blocks are the means of the path sums (`unitTransportLin_oneC`),
which preserve `𝔤`, and the sites of `𝐆^{(2)}` are all the sites of `T^{(j+1)}`
(`gaugeSites_torusUnitData`).  The gauge-fixing map of the level `j` at `U = 1`, its values read on
the pairs `(x, y)` of a non-central point of a block and a site of the level `j + 1` of the tower
(`levelGaugeFixingMapOne`), commutes with the translations of the top lattice `T^{(n+1)}`
(`isIntertwiningMap_levelGaugeFixingMapOne`): on the forms it is the pull-back along the
translation by `L ψ a` (`valForm1L2_bondTranslationRep`), which the transports carry to the
translation of the sites by `ψ a` (`unitTransportLin_pullback_translation`).  So the fibres of
`M_gauge(1) = Aᵀ A` have the symbol `σ(p)^* σ(p)`, with the symbol `σ` of `A`
(`HasFibreSymbol.exists_adjoint_comp_self`), continuous and periodic with `σ`
(`exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one`).

The symbol `σ` of `A(1)`: at `U = 1` the value of `A(1)` at a pair `(x, y)` is one formula of the
values of the form at the integer offsets of the box from `L y`, the same on every torus
(`unitTransportLin_one_apply_eq_formula`, `extendHom_levelGaugeFixingMapOne_apply`), so `A(1)` is a
decimated stencil (`exists_hasFibreSymbol_of_apply_eq_formula`).

## Main definitions

* `ZeroCouplingSetting.levelGaugeFixingMapAt`: the gauge-fixing map of the level `j` at the average
  of a fine configuration.
* `ZeroCouplingSetting.levelGaugeFixingMapOne`: the same at `U = 1`.

## Main statements

* `ZeroCouplingSetting.levelReFormOperatorAt_unitFormGauge`: `M_gauge(V) = A(V)ᵀ A(V)` on the level
  where the transports of the average preserve `𝔤`;
  `ZeroCouplingSetting.levelReFormOperatorAt_unitFormGauge_one`: at `V = 1`.
* `ZeroCouplingSetting.isIntertwiningMap_levelGaugeFixingMapOne`: `A` commutes with the
  translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.extendHom_levelGaugeFixingMapOne_apply`: `A(1)` at `(x, y)` is one formula
  of the form read from `L y`.
* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_levelGaugeFixingMapOne`: the fibres of `A`
  have a continuous periodic symbol.
* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one`: the
  fibres of `M_gauge(1)` have a continuous periodic symbol.

## Implementation notes

* `AverageHolo.act_one_config`, `T(1) = 1` for the maps `T` of the bonds, belongs with
  `AverageHolo.act` in `AverageLatticeSymm`; it is stated here because that module has about two
  hundred modules downstream, which an addition there would rebuild.

## References

* Core `def:unit-form`(i), `eq:unit-gauge-fixing`; Supplement (`BALABAN_SUPPLEMENT.tex`)
  `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter AddAction Representation

open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace

/-- **The trivial configuration is fixed by the maps of the bonds**: `T(1) = 1`. -/
@[simp]
theorem _root_.CoreLean.AverageHolo.act_one_config {N n : ℕ} [NeZero n] (T : Bond n → Bond n) :
    AverageHolo.act T (1 : Config N n) = 1 := by
  funext μ x
  simp [AverageHolo.act, Config.val]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

open scoped LevelAction TowerAction LieSpace LinearMap.ModuleTopology

variable (P : ZeroCouplingSetting G L)

/-- The pairs `(y, x)` of the gauge-fixing map of the level `j`, a site `y` of `T^{(j+1)}` and a
non-central point `x` of its block, read as pairs `(x, y)` with `y` a site of the level `j + 1` of
the tower (`Scales.cellNum_eq_nn`). -/
def levelGaugePairEquiv (n m j : ℕ) (hj : j ≤ n) :
    ↥(Finset.univ : Finset (Site ((P.chainScales n m).cellNum (j + 1)))) ×
        ↥(blockPtsNonCentre L) ≃ ↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1)) :=
  ((Equiv.subtypeUnivEquiv Finset.mem_univ).prodCongr (Equiv.refl _)).trans <|
    (Equiv.prodComm _ _).trans <| (Equiv.refl _).prodCongr <|
      Site.castEquiv (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj)))

/-- **The gauge-fixing map of the level `j` at a fine configuration `V`** (Core `def:unit-form`(i),
`eq:unit-gauge-fixing`): the gauge-fixing map `A` of the unit lattice of the step `j + 1`
(`unitGaugeFixingMap`) at the average `M^j(V)` of the data of the step, on all the sites of
`T^{(j+1)}`, its values read on the pairs `(x, y)` of a non-central point of a block and a site of
the level `j + 1` of the tower (`levelGaugePairEquiv`). -/
def levelGaugeFixingMapAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace
        (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ _
      (P.levelGaugePairEquiv n m j hj)).toLinearEquiv.toLinearMap ∘ₗ
    unitGaugeFixingMap G.lieInput_of_compactSpace (P.chainScales n m).L
      (P.levelUnitDataAt n m j hj V).config Finset.univ

/-- **The gauge-fixing map of the level `j` at `U = 1`** (Core `def:unit-form`(i),
`eq:unit-gauge-fixing`): the gauge-fixing map `A` of the unit lattice of the step `j + 1` at the
trivial configuration, on all the sites of `T^{(j+1)}` (`unitGaugeFixingMap`), its values read on
the pairs `(x, y)` of a non-central point of a block and a site of the level `j + 1` of the tower
(`levelGaugePairEquiv`). -/
def levelGaugeFixingMapOne (n m j : ℕ) (hj : j ≤ n) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace
        (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ _
      (P.levelGaugePairEquiv n m j hj)).toLinearEquiv.toLinearMap ∘ₗ
    unitGaugeFixingMap G.lieInput_of_compactSpace (P.chainScales n m).L 1 Finset.univ

/-- The value of the gauge-fixing map of the level at `U = 1` at a pair `(x, y)`:
`proj B̃(1; y, x) B`, with `y` read on `T^{(j+1)}`. -/
theorem ofLp_levelGaugeFixingMapOne_apply (n m j : ℕ) (hj : j ≤ n)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))
    (x : ↥(blockPtsNonCentre L)) (y : Site (P.levelSize n m (j + 1))) :
    (P.levelGaugeFixingMapOne n m j hj f).ofLp (x, y) =
      LieSpace.proj G.lieInput_of_compactSpace (unitTransportLin (P.chainScales n m).L 1
        (y.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm)
        (x : blockPts L) (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ f)) :=
  rfl

/-- At the trivial configuration the average is trivial (`config_levelUnitData_one`). -/
theorem levelGaugeFixingMapAt_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelGaugeFixingMapAt n m j hj 1 = P.levelGaugeFixingMapOne n m j hj := by
  rw [levelGaugeFixingMapAt, levelUnitDataAt, Config.cast_one, P.config_levelUnitData_one n m j hj]
  rfl

/-- **`M_gauge(V) = A(V)ᵀ A(V)`** (Core `eq:unit-gauge-fixing`) where the transports of the average
`M^j(V)` preserve `𝔤`: the operator of the real part of the gauge-fixing term of the form of the
level `j` is the Gram operator of the gauge-fixing map of the level
(`reFormL2Operator_unitGaugeForm`).  The sites of `𝐆^{(2)}` are all the sites
(`gaugeSites_torusUnitData`), and the relabelling of the pairs is an isometry. -/
theorem levelReFormOperatorAt_unitFormGauge (n m j : ℕ) (hj : j ≤ n)
    {V : Config N (P.levelSize n m 0)}
    (hV : UnitTransportsPreserveLie G (P.chainScales n m).L (P.levelUnitDataAt n m j hj V).config
      Finset.univ) :
    P.levelReFormOperatorAt unitFormGauge n m j hj V =
      (P.levelGaugeFixingMapAt n m j hj V).adjoint ∘ₗ P.levelGaugeFixingMapAt n m j hj V := by
  have hs : (P.levelUnitDataAt n m j hj V).gaugeSites = Finset.univ :=
    gaugeSites_torusUnitData ..
  rw [levelReFormOperatorAt_def, unitFormGauge, hs, reFormL2Operator_unitGaugeForm _ hV,
    levelGaugeFixingMapAt]
  exact (LinearIsometryEquiv.adjoint_comp_self_comp _ _).symm

/-- **`M_gauge(1) = Aᵀ A`** (Core `eq:unit-gauge-fixing` at `U = 1`): the operator of the real part
of the gauge-fixing term of the form of the level `j` at the trivial configuration is the Gram
operator of the gauge-fixing map of the level (`levelReFormOperatorAt_unitFormGauge`): the
configuration of the data is `1` (`config_levelUnitData_one`), whose transports preserve `𝔤`
(`unitTransportsPreserveLie_oneC`). -/
theorem levelReFormOperatorAt_unitFormGauge_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelReFormOperatorAt unitFormGauge n m j hj 1 =
      (P.levelGaugeFixingMapOne n m j hj).adjoint ∘ₗ P.levelGaugeFixingMapOne n m j hj := by
  rw [← levelGaugeFixingMapAt_one]
  refine P.levelReFormOperatorAt_unitFormGauge n m j hj ?_
  rw [levelUnitDataAt, Config.cast_one, P.config_levelUnitData_one n m j hj]
  exact unitTransportsPreserveLie_oneC G.lieInput_of_compactSpace

attribute [local instance] AddAction.prodSnd in
/-- **The gauge-fixing map of the level at `U = 1` commutes with the translations of the top
lattice** (Core `def:unit-form`(i), `eq:unit-gauge-fixing`; Supplement `S-sec:symbols`,
"Symbols"): the translation by `a` of `T^{(n+1)}` acts on the `1`-forms of the fine lattice as the
pull-back along the translation by `L ψ a` (`valForm1L2_bondTranslationRep`), which the transports
of the trivial configuration carry to the translation of the sites of `T^{(j+1)}` by `ψ a`
(`unitTransportLin_pullback_translation`), read on the level `j + 1` of the tower as the
translation by `ψ_{j+1} a` (`cast_towerTranslationHom_succ`). -/
theorem isIntertwiningMap_levelGaugeFixingMapOne (n m j : ℕ) (hj : j ≤ n) :
    (translationL2 ℝ (LieSpace G.lieInput_of_compactSpace)
      (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelFineSize n m j))).IsIntertwiningMap
      (translationL2 ℝ (LieSpace G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))))
      (P.levelGaugeFixingMapOne n m j hj) := by
  refine ⟨fun g f ↦ ?_⟩
  ext ⟨x, y⟩ : 1
  have hR : (P.levelGaugeFixingMapOne n m j hj f).ofLp (Multiplicative.toAdd g +ᵥ (x, y)) =
      LieSpace.proj G.lieInput_of_compactSpace (unitTransportLin (P.chainScales n m).L 1
        (P.levelTranslationHom n m j (Multiplicative.toAdd g) +
          y.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm)
        (x : blockPts L) (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ f)) := by
    rw [show Multiplicative.toAdd g +ᵥ (x, y) =
      (x, P.towerTranslationHom n m (j + 1) (Multiplicative.toAdd g) + y) from rfl,
      ofLp_levelGaugeFixingMapOne_apply, Site.cast_add, P.cast_towerTranslationHom_succ hj]
  have hL := valForm1L2_bondTranslationRep (P.levelFineSiteHom n m j) (g := g) rfl 1 f
  have hT := unitTransportLin_pullback_translation (L := (P.chainScales n m).L) (1 : Config N _)
    (P.levelTranslationHom n m j (Multiplicative.toAdd g))
    (y.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm)
    (x : blockPts L) (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ f)
  rw [AverageHolo.act_one_config] at hT
  rw [translationL2_apply, hR, ofLp_levelGaugeFixingMapOne_apply]
  exact congrArg _ ((congrArg _ hL).trans (hT.trans (congrArg
    (fun z ↦ unitTransportLin (P.chainScales n m).L 1 z (x : blockPts L) _) (add_comm _ _))))

/-- **`A(1)` at a pair `(x, y)` is one formula of the form read from `L y`** (Core
`def:unit-form`(i), `prop:relative-average`(viii)): the complex extension of the gauge-fixing map of
the level at `U = 1` (`levelGaugeFixingMapOne`) takes at `(x, y)` the value of the compression to
`𝔤^c` of the formula of the transport to `x` (`gaugeFixingOneFormula`) at the values of the form
at the integer offsets of the box from `L y` (`unitTransportLin_one_apply_eq_formula`): the
transports at `U = 1` preserve `𝔤` (`unitTransportsPreserveLie_oneC`), so the extension is the
transport map itself (`coe_extendHom_compressL2_apply`). -/
theorem extendHom_levelGaugeFixingMapOne_apply (n m j : ℕ) (hj : j ≤ n)
    (F : Fin 4 × Site (P.levelFineSize n m j) → 𝔤ᶜ)
    (p : ↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))) :
    (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extendHom
      (cellForm (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))))
      (P.levelGaugeFixingMapOne n m j hj) F p =
    gaugeFixingOneFormula G.lieInput_of_compactSpace L p.1 fun b ↦ F (b.1,
      scaleSite (P.chainScales n m).L
        (p.2.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm) +
          fun σ ↦ (b.2 σ : ZMod (P.levelFineSize n m j))) := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  let hG := G.lieInput_of_compactSpace
  let e := Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))
  let T : (Fin 4 × Site (P.levelFineSize n m j) → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1)) → Matrix (Fin N) (Fin N) ℂ) :=
    LinearMap.pi fun p ↦ (unitTransportLin (P.chainScales n m).L 1 (p.2.cast e.symm)
      (p.1 : blockPts L)).toLinearMap ∘ₗ (LinearEquiv.curry ℂ _ (Fin 4) _).toLinearMap
  have hT : PreservesLie G T := preservesLie_iff.2 fun A hA p ↦
    unitTransportsPreserveLie_oneC (ys := Finset.univ) hG _ (Finset.mem_univ _) _ p.1.2 _
      fun μ z ↦ hA (μ, z)
  have hTe : P.levelGaugeFixingMapOne n m j hj = compressL2 hG (T.restrictScalars ℝ) := rfl
  refine Subtype.ext ?_
  have h := unitTransportLin_one_apply_eq_formula (P.chainScales n m).odd_L
    ((P.chainScales n m).two_le_cellNum _) (fun μ x ↦ (F (μ, x) : Matrix (Fin N) (Fin N) ℂ))
    (p.2.cast e.symm) (p.1 : blockPts L)
  have hmem := hT.preservesLieC.apply_mem (A := valLieC hG _ F) (fun i ↦ (F i).2) p
  rw [hTe, coe_extendHom_compressL2_apply hG hT, coe_gaugeFixingOneFormula_apply,
    ← RelativeAverage.piProj_self hG hmem]
  exact congrArg (piProj hG) h

attribute [local instance] AddAction.prodSnd in
/-- **The fibres of the gauge-fixing map of the level at `U = 1` have a continuous symbol along the
chain** (Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol"): for every step
`n + 1` and level `j ≤ n`, the fibres of the complex extension of `A(1)`
(`levelGaugeFixingMapOne`), from the cells of `T^{(n+1)}` in the bonds of the fine lattice
(`levelBondChart`) to the cells of `T^{(n+1)}` in the pairs `(x, y)` (the chart `towerChart` of
the level `j + 1` of the tower, on the second factor), are on the tori of the chain of large side a
function of the momentum alone, continuous and periodic.

At `U = 1` the value of `A(1)` at `(x, y)` is one formula, the same on every torus, of
the values of the form at the integer offsets of the box from `L y`
(`extendHom_levelGaugeFixingMapOne_apply`), and the image `L y` of the point of the cell at the
origin of the chart of the pairs has integer coordinates independent of the torus
(`IsAffineIntChart.prodSnd_equiv_zero`, `towerChart_isAffineIntChart`), so `A(1)` is a decimated
stencil with a continuous periodic symbol (`exists_hasFibreSymbol_of_apply_eq_formula`). -/
theorem exists_hasFibreSymbol_extend_levelGaugeFixingMapOne (n j : ℕ) (hj : j ≤ n) :
    ∃ σ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
        (↥(blockPtsNonCentre L) × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ),
      Continuous σ ∧ MomentumPeriodic σ ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (P.towerChart n m (j + 1) (Nat.succ_le_succ hj)).prodSnd _)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extendHom
          (cellForm (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))))
          (P.levelGaugeFixingMapOne n m j hj)) σ := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  refine P.exists_hasFibreSymbol_of_apply_eq_formula n j hj (R := 3 * (L / 2) + 1)
    (fun x ↦ (dependsOn_gaugeFixingOneFormula G.lieInput_of_compactSpace (x : blockPts L)).mono
      (setOf_inR_subset_offsetBox _))
    (fun m p ↦ (p.1, scaleSite (P.chainScales n m).L
      (p.2.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm)))
    (r := fun d ↦ d.1) (o := fun d μ ↦ L * blockOffset (L ^ (n + 1 - (j + 1))) (d.2 μ))
    (fun m d ↦ ?_) fun m F p ↦ ?_
  · rw [(P.towerChart_isAffineIntChart n m (j + 1) (Nat.succ_le_succ hj)).prodSnd_equiv_zero]
    exact Prod.ext rfl ((congrArg _ (Site.cast_intCast _ _)).trans (scaleSite_intCast _ _))
  · exact P.extendHom_levelGaugeFixingMapOne_apply n m j hj F p

attribute [local instance] AddAction.prodSnd in
/-- **The fibres of `M_gauge(1)` have a continuous symbol along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `eq:unit-gauge-fixing`): for every step `n + 1` and level
`j ≤ n`, the fibres on the cells of `T^{(n+1)}` (`levelBondChart`) of the complex extension of the
operator of the gauge-fixing term of the form of the level at `U = 1` are on the tori of the chain
of large side a function of the momentum alone, continuous and periodic: `σ(p)^* σ(p)`, with the
symbol `σ` of the gauge-fixing map `A(1)` (`levelReFormOperatorAt_unitFormGauge_one`,
`exists_hasFibreSymbol_extend_levelGaugeFixingMapOne`, `HasFibreSymbol.exists_adjoint_comp_self`),
which commutes with the translations (`isIntertwiningMap_levelGaugeFixingMapOne`). -/
theorem exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one (n j : ℕ)
    (hj : j ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extend
          (P.levelReFormOperatorAt unitFormGauge n m j hj 1)) g := by
  obtain ⟨σ, hσ, hσp, hs⟩ := P.exists_hasFibreSymbol_extend_levelGaugeFixingMapOne n j hj
  simpa only [P.levelReFormOperatorAt_unitFormGauge_one n _ j hj] using
    hs.exists_adjoint_comp_self _ _ hσ hσp
      (.of_forall fun m ↦ P.isIntertwiningMap_levelGaugeFixingMapOne n m j hj)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
