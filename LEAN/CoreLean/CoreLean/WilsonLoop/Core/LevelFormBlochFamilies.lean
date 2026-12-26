module

public import CoreLean.WilsonLoop.Core.BareFamilyCovariance
public import CoreLean.WilsonLoop.Core.BlochNormalisationTranslation
public import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear
public import CoreLean.WilsonLoop.Core.LevelBlockFormSymbol
public import CoreLean.WilsonLoop.Core.LevelBlockFormVertices
public import CoreLean.WilsonLoop.Core.LevelFormOperatorsAnalytic
public import CoreLean.WilsonLoop.Core.LevelGaugeFormStencil
public import CoreLean.WilsonLoop.Core.LevelGaugeFormSymbol
public import CoreLean.WilsonLoop.Core.StencilBlochVertices
public import CoreLean.WilsonLoop.Core.TowerChartAffine
public import CoreLean.WilsonLoop.Core.TranslatedDataOperators
public import CoreLean.WilsonLoop.Core.UnitDataTranslate

/-!
# The operators of the forms of a step are Bloch vertex families

Supplement `S-sec:symbols` ("Cosets", "Symbols", `S-eq:vertex-symbols`); Core `thm:unit-lattice`
(iii), (iv), `def:unit-form`(ii), `eq:unit-form`: for a family `β` of forms of the data of the
steps, the bare family `z ↦ M_β(e^{iz})` of the operators of the real parts of `β`
(`ZeroCouplingSetting.levelReFormOperatorAt`), read in the charts of the bonds of `T^{(j)}` and of
the bonds of the fine lattice by the cells of `T^{(n+1)}`, is a Bloch vertex family
(`ZeroCouplingSetting.IsLevelBlochForm`).  The property is stable under sums, differences, real
multiples and transposes of the forms, by the rules of the Bloch vertex families; it holds for
each of the three terms of `eq:unit-form`, hence for their sum `β` and for the form
`Δ = ½(β + βᵀ)` of the unit lattice.

For each term it splits along the seams of a Bloch vertex family
(`ZeroCouplingSetting.IsLevelBlochForm.of_isLiftTranslationCovariantForm`, the assembly
`ZeroCouplingSetting.isBlochVertexFamilyOn_bareMapFamily` shared with the map `C` of the star
bonds):
* the covariance: the term is carried by the lifts of the translations of `T^{(n+1)}` on the data
  of the torus (`IsLiftTranslationCovariantForm`), so its operator is covariant at the gauge fields
  (`ZeroCouplingSetting.levelReFormOperatorAt_translate`);
* the smoothness at `0` (`ZeroCouplingSetting.IsLevelFormContDiff`);
* the fibre symbol of its value at `0` (`ZeroCouplingSetting.HasLevelFormFibreSymbol`);
* the symbols of its vertices at the Bloch waves (`ZeroCouplingSetting.HasLevelFormVertexSymbols`).

## Main definitions

* `IsLiftTranslationCovariantForm G β`: `β` is carried by the lifts of the translations on the
  data of the torus, `β_{ĥU}(k^*_V X, k^*_V X') = β_U(X, X')`.
* `ZeroCouplingSetting.IsLevelFormContDiff`, `ZeroCouplingSetting.HasLevelFormFibreSymbol`,
  `ZeroCouplingSetting.HasLevelFormVertexSymbols`: the smoothness, the fibre symbol and the
  symbols of the vertices of the bare families of `M_β`.
* `ZeroCouplingSetting.IsLevelBlochForm`: the bare families of `M_β` are Bloch vertex families.

## Main statements

* `IsLiftTranslationCovariantForm.add`, `sub`, `const_smul`, `flip`: the forms carried by the lifts
  of the translations are closed under the linear operations and transposes.
* `isLiftTranslationCovariantForm_unitFormBlock`, `_unitFormCurrent`, `_unitFormGauge`: the three
  terms of `eq:unit-form` are carried by the lifts of the translations
  (`unitFormBlock_torusUnitData_act_of_transport`,
  `unitFormCurrent_torusUnitData_act_of_transport` at the transport
  `exists_transport_torusUnitData_liftTranslation`), hence so are `β`
  (`isLiftTranslationCovariantForm_unitFormSum`) and `Δ`
  (`isLiftTranslationCovariantForm_unitForm`).
* `ZeroCouplingSetting.levelReFormOperatorAt_translate`: the operator of a form so carried is
  covariant at the gauge fields (`reFormL2Operator_comp_bondTranslationRep`).
* `ZeroCouplingSetting.HasLevelFormFibreSymbol.of_hasFibreSymbol`: a continuous periodic symbol of
  the fibres of `M_β(1)` is a fibre symbol at `0`.
* `ZeroCouplingSetting.HasLevelFormVertexSymbols.of_eventuallyEq`: the symbols of the vertices from
  a family equal to the bare operators near `0`; the first two terms are instances.
* `ZeroCouplingSetting.IsLevelBlochForm.add`, `sub`, `const_smul`, `flip`, `congr`,
  `of_isLiftTranslationCovariantForm`.
* `ZeroCouplingSetting.hasLevelFormFibreSymbol_unitFormBlock`: the fibre symbol of the first term
  at `0`, that of the block operator of the level.
* `ZeroCouplingSetting.hasLevelFormFibreSymbol_unitFormCurrent`: the fibre symbol of the second
  term at `0` is `0` (`levelReFormOperatorAt_unitFormCurrent_one`).
* `ZeroCouplingSetting.hasLevelFormFibreSymbol_unitFormGauge`: the fibre symbol of the
  gauge-fixing term at `0`, `σ(p)^* σ(p)` with the symbol `σ` of the gauge-fixing map.
* `ZeroCouplingSetting.isLevelFormContDiff_unitFormBlock`, `_unitFormCurrent`, `_unitFormGauge`.
  The bare operators of all three terms are analytic and hence of class `C²` at `0` for every
  setting on every torus.
* `ZeroCouplingSetting.hasLevelFormVertexSymbols_unitFormGauge`: the symbols of the vertices of
  the gauge-fixing term, for every setting (`exists_hasBlochVertexSymbolsAlong_unitFormGauge`).
* `ZeroCouplingSetting.eventually_isLevelBlochForm_unitFormBlock`, `_unitFormCurrent`,
  `isLevelBlochForm_unitFormGauge`, `eventually_isLevelBlochForm_unitFormSum`, `_unitForm`: the
  three terms, `β` and `Δ`.

## The gaps (sorried)

* The symbols of the vertices of the second term (`unitFormCurrent`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-eq:vertex-symbols`.
* Core `def:unit-form`, `eq:unit-form`, `eq:unit-gauge-fixing`, `thm:unit-lattice`,
  `lem:group-mean`.
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The forms carried by the lifts of the translations -/

variable (G) in
/-- **A family of forms of the data carried by the lifts of the translations** (Core
`def:unit-form`, `lem:permuted-grid-maps`; Supplement `S-sec:symbols`, "Cosets": "every operator
above is a translation-covariant function of the background"): on every torus, for every log
radius `r`, at every gauge field `U` with values in `G`, for the lift `ĥ` of the translation by `b`
of `T^{(n+1)}`, `β_{ĥU}(k^*_V X, k^*_V X') = β_U(X, X')`, `β_U` the form of the data of the step
at `U` (`torusUnitData`) and `k = θ_b.scale L`.  The form `Δ` of the unit lattice is so carried
(`isLiftTranslationCovariantForm_unitForm`), and so is each term of `eq:unit-form`. -/
def IsLiftTranslationCovariantForm
    (β : UnitFormData.FormFamily N) : Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃r : ℝ⦄, G.IsLogRadius r →
    ∀ ⦃n : ℕ⦄ ⦃hn : n + 1 ≤ S.k⦄ ⦃U : Config N S.size⦄, LatticeKappa.IsGField G U →
      ∀ (b : Site (S.cellNum (n + 1))) (X X' : Form1 N (S.L * S.cellNum (n + 1))),
        β (torusUnitData G.lieInput_of_compactSpace S e he R r n hn
            (AverageHolo.act ((S.cells (n + 1) hn).liftSymm
              (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U))
          (((LatticeSymm.translation b).scale S.L).formPullback
            (torusUnitData G.lieInput_of_compactSpace S e he R r n hn U).config X)
          (((LatticeSymm.translation b).scale S.L).formPullback
            (torusUnitData G.lieInput_of_compactSpace S e he R r n hn U).config X') =
        β (torusUnitData G.lieInput_of_compactSpace S e he R r n hn U) X X'

omit [NeZero N] in
/-- **The gauge-fixing term `𝐆^{(2)}` is carried by the lifts of the translations** (Core
`eq:unit-gauge-fixing`): the average of the data at `ĥU` is the translate of the average
(`config_torusUnitData_act`), and `𝐆^{(2)}` is invariant under the translations at every
configuration (`unitGaugeForm_pullback_translation`). -/
theorem isLiftTranslationCovariantForm_unitFormGauge :
    IsLiftTranslationCovariantForm G unitFormGauge := by
  intro S e he R _ r hr n hn U hU b X X'
  dsimp only [unitFormGauge]
  rw [gaugeSites_torusUnitData, gaugeSites_torusUnitData,
    config_torusUnitData_act _ hr hU (LatticeSymm.translation b)]
  exact unitGaugeForm_pullback_translation _ b (fun _ ↦ by simp only [Finset.mem_univ]) X X'

namespace IsLiftTranslationCovariantForm

variable {β β' : UnitFormData.FormFamily N}

omit [NeZero N] in
/-- **The rule for sums.** -/
theorem add (h : IsLiftTranslationCovariantForm G β) (h' : IsLiftTranslationCovariantForm G β') :
    IsLiftTranslationCovariantForm G fun d ↦ β d + β' d := by
  intro S e he R _ r hr n hn U hU b X X'
  simp only [LinearMap.add_apply, @h S e he R _ r hr n hn U hU b X X',
    @h' S e he R _ r hr n hn U hU b X X']

omit [NeZero N] in
/-- **The rule for differences.** -/
theorem sub (h : IsLiftTranslationCovariantForm G β) (h' : IsLiftTranslationCovariantForm G β') :
    IsLiftTranslationCovariantForm G fun d ↦ β d - β' d := by
  intro S e he R _ r hr n hn U hU b X X'
  simp only [LinearMap.sub_apply, @h S e he R _ r hr n hn U hU b X X',
    @h' S e he R _ r hr n hn U hU b X X']

omit [NeZero N] in
/-- **The rule for multiples.** -/
theorem const_smul (h : IsLiftTranslationCovariantForm G β) (c : ℂ) :
    IsLiftTranslationCovariantForm G fun d ↦ c • β d := by
  intro S e he R _ r hr n hn U hU b X X'
  simp only [LinearMap.smul_apply, @h S e he R _ r hr n hn U hU b X X']

omit [NeZero N] in
/-- **The rule for transposes.** -/
theorem flip (h : IsLiftTranslationCovariantForm G β) :
    IsLiftTranslationCovariantForm G fun d ↦ (β d).flip :=
  fun S e he R _ r hr n hn U hU b X X' ↦ @h S e he R _ r hr n hn U hU b X' X

end IsLiftTranslationCovariantForm

/-- **The first term `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B'⟩` is carried by the lifts of the translations**
(Core `eq:unit-form`, `lem:permuted-grid-maps`): the pairs are transported along the lift of the
translation by the pull-backs (`exists_transport_torusUnitData_liftTranslation`), which carry the
first term (`unitFormBlock_torusUnitData_act_of_transport`). -/
theorem isLiftTranslationCovariantForm_unitFormBlock :
    IsLiftTranslationCovariantForm G (unitFormBlock G.lieInput_of_compactSpace) := by
  intro S e he R _ r hr n hn U hU b X X'
  obtain ⟨_, _, ht⟩ := exists_transport_torusUnitData_liftTranslation G.lieInput_of_compactSpace
    (e := e) (he := he) (R := R) (r := r) (hn := hn) b U
  exact unitFormBlock_torusUnitData_act_of_transport _ ht X X'

/-- **The second term `⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩` is carried by the lifts of the translations**
(Core `eq:unit-form`, `lem:permuted-grid-maps`, `lem:average`(iv)): the pairs are transported
along the lift of the translation by the pull-backs
(`exists_transport_torusUnitData_liftTranslation`), and the translations carry the left side of
`eq:unit-average` at every configuration (`isUnitAvgLogCovariant_translation`), so the transport
carries the second term (`unitFormCurrent_torusUnitData_act_of_transport`). -/
theorem isLiftTranslationCovariantForm_unitFormCurrent :
    IsLiftTranslationCovariantForm G (unitFormCurrent G.lieInput_of_compactSpace) := by
  intro S e he R _ r hr n hn U hU b X X'
  obtain ⟨_, _, ht⟩ := exists_transport_torusUnitData_liftTranslation G.lieInput_of_compactSpace
    (e := e) (he := he) (R := R) (r := r) (hn := hn) b U
  exact unitFormCurrent_torusUnitData_act_of_transport _ hr hU
    (isUnitAvgLogCovariant_translation _ _ b) ht X X'

/-- **The sum `β` of the terms of `eq:unit-form` is carried by the lifts of the translations**:
`β = block - 2 current + 𝐆^{(2)}` (`unitFormSum`). -/
theorem isLiftTranslationCovariantForm_unitFormSum :
    IsLiftTranslationCovariantForm G (unitFormSum G.lieInput_of_compactSpace) :=
  (isLiftTranslationCovariantForm_unitFormBlock.sub
    (isLiftTranslationCovariantForm_unitFormCurrent.const_smul 2)).add
      isLiftTranslationCovariantForm_unitFormGauge

/-- **The form `Δ` of the unit lattice is carried by the lifts of the translations** (Core
`def:unit-form`(ii)): `Δ = ½(β + βᵀ)` (`unitForm`), by the rules for sums, transposes and
multiples from its three terms.  It is also `unitForm_torusUnitData_liftTranslation`. -/
theorem isLiftTranslationCovariantForm_unitForm :
    IsLiftTranslationCovariantForm G (unitForm G.lieInput_of_compactSpace) :=
  (isLiftTranslationCovariantForm_unitFormSum.add
    isLiftTranslationCovariantForm_unitFormSum.flip).const_smul 2⁻¹

namespace ZeroCouplingSetting

attribute [local instance] AddAction.prodSnd

open scoped TowerAction LevelAction LinearMap.ModuleTopology

variable {L : ℕ} (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- The real form `𝔤` of `𝔤^c`. -/
local notation "𝔤ᵣ" => LieSpace.realForm G.lieInput_of_compactSpace

/-! ### The operators of the forms carried by the translations -/

/-- **The operator of a form carried by the lifts of the translations is covariant at the gauge
fields** (Core `thm:unit-lattice`(iv); Supplement `S-sec:symbols`, "Cosets"): if `β` is carried by
the lifts of the translations of `T^{(n+1)}` (`IsLiftTranslationCovariantForm`), then for every
step `n + 1`, level `j ≤ n`, torus `𝕋_m` of the chain and translation `g` of `T^{(n+1)}`, at a fine
configuration `V` with values in `G`, `M_β(θ_{-ψ_0 g} V) = σ(g) M_β(V) σ(g)⁻¹`
(`IsGaugeTranslationCovariant`), `σ` the translations of the bonds of `T^{(j)}`
(`levelFineBondRep`).

The translate `θ_{-ψ_0 g} V` is the lift of the translation by `ψ_{j+1} g`
(`levelUnitDataAt_translate`), at which `β` is the pull-back of `β` at `V` along the translation of
the forms by `L ψ_{j+1} g` (`LatticeSymm.formPullback_translation`); so the operators of the real
parts are intertwined by the translations of the bonds (`reFormL2Operator_comp_bondTranslationRep`).
-/
theorem levelReFormOperatorAt_translate
    {β : UnitFormData.FormFamily N}
    (hβ : IsLiftTranslationCovariantForm G β) (n m j : ℕ) (hj : j ≤ n) :
    IsGaugeTranslationCovariant G (P.towerTranslationHom n m 0) (P.levelFineBondRep n m j)
      (P.levelFineBondRep n m j) (P.levelReFormOperatorAt β n m j hj) := by
  refine ⟨fun g V hV ↦ ?_⟩
  rw [levelReFormOperatorAt_def, levelReFormOperatorAt_def, eq_linHom_apply_iff,
    levelUnitDataAt_translate]
  refine reFormL2Operator_comp_bondTranslationRep _ _ g fun X X' ↦ ?_
  have h := hβ (S := P.chainScales n m) (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R)
    P.isLogRadius (hn := Nat.succ_le_succ hj)
    ((LatticeKappa.isGField_cast (P.chainScales n m).size_eq_nn.symm).2 hV)
    (P.levelTranslationHom n m j g.toAdd) X X'
  simp only [LatticeSymm.formPullback_scale_translation_apply] at h
  -- `exact`, not `simpa`: the goal's `levelUnitData` is the `torusUnitData` of `h` by unfolding
  exact h

/-! ### The Bloch vertex families of the forms -/

variable (β : UnitFormData.FormFamily N)

/-- **The bare operators of a form are of class `C²` at `0`** (Core `thm:unit-lattice`(iii)): for
every step `n + 1` and level `j ≤ n`, on the tori of the chain of large side, the family
`z ↦ M_β(e^{iz})` is of class `C²` at `0`. -/
def IsLevelFormContDiff : Prop :=
  ∀ n : ℕ, ∀ j : Fin (n + 1), ∀ᶠ m in atTop,
    ContDiffAt ℝ 2
      (bareMapFamily G.lieInput_of_compactSpace (P.levelReFormOperatorAt β n m j j.is_le)) 0

/-- **The fibre symbol of the operator of a form at `0`** (Supplement `S-sec:symbols`, "Symbols"):
for every step `n + 1` and level `j ≤ n`, the fibres of the complex extension of the operator
`M_β(1)` on the bonds of `T^{(j)}` (`levelBondChart`) have a symbol `f₀`. -/
def HasLevelFormFibreSymbol : Prop :=
  ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ f₀ : EuclideanSpace ℝ (Fin 4) → (_ → 𝔤ᶜ) →ₗ[ℂ] (_ → 𝔤ᶜ),
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' _ ↦ blochFibre (P.levelBondChart n m j j.is_le) (P.levelBondChart n m j j.is_le)
        (planeWave q')
        ((cellForm (Fin 4 × Site (P.levelFineSize n m j))).extendHom
          (cellForm (Fin 4 × Site (P.levelFineSize n m j)))
          (bareMapFamily G.lieInput_of_compactSpace (P.levelReFormOperatorAt β n m j j.is_le) 0 :
            LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
              LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))))
      (fun p' _ ↦ f₀ p')

/-- **The symbols of the vertices of the operators of a form** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`): for every step `n + 1` and level `j ≤ n`, the vertices of
`z ↦ M_β(e^{iz})` at the Bloch waves of the top lattice (`towerBondChart`), read in the charts of
the bonds of `T^{(j)}` (`levelBondChart`), have the symbols `s.g₁`, `s.g₁'`, `s.g₁₀`, `s.g₂`. -/
def HasLevelFormVertexSymbols : Prop :=
  ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
    HasBlochVertexSymbolsAlong atTop (fun m ↦ P.levelBondChart n m j j.is_le)
      (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
        LieSpace.realForm G.lieInput_of_compactSpace)
      (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelReFormOperatorAt β n m j j.is_le))
      s.g₁ s.g₁' s.g₁₀ s.g₂

/-- **The bare operators of a form are Bloch vertex families** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`; Core `thm:unit-lattice`(iii), (iv)): for every step `n + 1` and
level `j ≤ n`, the family `z ↦ M_β(e^{iz})` of the operators of the real part of `β` at the
configurations `e^{iz}` of the fine lattice (`bareMapFamily`, `levelReFormOperatorAt`), read in
the charts of the bonds of `T^{(j)}` (`levelBondChart`) and in that of the bonds of the fine
lattice (`towerBondChart`) by the cells of `T^{(n+1)}`, is a Bloch vertex family
(`IsBlochVertexFamilyAlong`): it is covariant near `0` under the translations of `T^{(n+1)}`, of
class `C²` at `0`, the fibres of its value at `0` have a symbol, and its vertices at the Bloch
waves have symbols. -/
def IsLevelBlochForm : Prop :=
  ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
    IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j j.is_le)
      (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
        LieSpace.realForm G.lieInput_of_compactSpace)
      (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
      (fun m ↦ P.levelFineBondRep n m j)
      (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.levelReFormOperatorAt β n m j j.is_le))
      s

variable {P β} {β' : UnitFormData.FormFamily N}

/-- **A continuous periodic symbol of the fibres of `M_β(1)` is a fibre symbol at `0`**
(Supplement `S-sec:symbols`, "Symbols"): the value at `0` of the bare family of `M_β` is `M_β(1)`
(`bareMapFamily_zero`), and the fibres of an operator along the chain with a continuous periodic
symbol are those of a torus symbol near `0`
(`HasFibreSymbol.isTorusSymbolAlong_of_continuousOn`). -/
theorem HasLevelFormFibreSymbol.of_hasFibreSymbol
    (h : ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ g : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extend
          (P.levelReFormOperatorAt β n m j j.is_le 1)) g) :
    P.HasLevelFormFibreSymbol β := fun n j ↦ by
  obtain ⟨g, hg, hgp, hs⟩ := h n j
  refine ⟨g, (hs.isTorusSymbolAlong_of_continuousOn hgp {0} hg.continuousOn).congr
    (fun m _ _ ↦ ?_) fun _ _ ↦ rfl⟩
  rw [bareMapFamily_zero, LinearMap.coe_toContinuousLinearMap, RealForm.extendHom_self]

/-- **The symbols of the vertices depend on the bare operators near `0` only**
(`S-eq:vertex-symbols`): if the bare operators of `β` are near `z = 0` those of a family whose
vertices have symbols, the vertices of `M_β` have these symbols. -/
theorem HasLevelFormVertexSymbols.of_eventuallyEq
    {A : ∀ (n : ℕ) (j : Fin (n + 1)) (m : ℕ),
      (Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) →
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
          LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))}
    (he : ∀ (n : ℕ) (j : Fin (n + 1)) (m : ℕ),
      bareMapFamily G.lieInput_of_compactSpace (P.levelReFormOperatorAt β n m j j.is_le) =ᶠ[𝓝 0]
        A n j m)
    (h : ∀ n (j : Fin (n + 1)), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      HasBlochVertexSymbolsAlong atTop (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m _ ↦ A n j m) s.g₁ s.g₁' s.g₁₀ s.g₂) :
    P.HasLevelFormVertexSymbols β := fun n j ↦
  let ⟨s, hs⟩ := h n j
  ⟨s, hs.congr_of_eventuallyEq (.of_forall fun m _ ↦ he n j m)⟩

/-- **The assembly** (`isBlochVertexFamilyOn_bareMapFamily`): a form carried by the lifts of
the translations (`levelReFormOperatorAt_translate`), whose bare operators are of class `C²` at
`0`, with a fibre symbol at `0` and symbols of their vertices, has Bloch vertex families of bare
operators. -/
theorem IsLevelBlochForm.of_isLiftTranslationCovariantForm (hT : IsLiftTranslationCovariantForm G β)
    (hC : P.IsLevelFormContDiff β) (h₀ : P.HasLevelFormFibreSymbol β)
    (h : P.HasLevelFormVertexSymbols β) : P.IsLevelBlochForm β := by
  intro n j
  obtain ⟨f₀, hf₀⟩ := h₀ n j
  obtain ⟨t, ht⟩ := h n j
  exact ⟨⟨f₀, t.g₁, t.g₁', t.g₁₀, t.g₂⟩, P.isBlochVertexFamilyOn_bareMapFamily
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) _)
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) _)
    (fun m ↦ P.levelReFormOperatorAt_translate hT n m j j.is_le) (hC n j) hf₀ ht⟩

/-- The property depends on the forms only. -/
theorem IsLevelBlochForm.congr (h : P.IsLevelBlochForm β)
    (hβ : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m), β d = β' d) :
    P.IsLevelBlochForm β' := by
  intro n j
  simpa only [P.levelReFormOperatorAt_congr hβ] using h n j

/-- **The rule for sums** (`IsBlochVertexFamilyOn.add`). -/
theorem IsLevelBlochForm.add (h : P.IsLevelBlochForm β) (h' : P.IsLevelBlochForm β') :
    P.IsLevelBlochForm fun d ↦ β d + β' d := by
  intro n j
  obtain ⟨s, hs⟩ := h n j
  obtain ⟨t, ht⟩ := h' n j
  refine ⟨s + t, ?_⟩
  simp only [levelReFormOperatorAt_add, bareMapFamily_add]
  exact hs.add ht

/-- **The rule for differences** (`IsBlochVertexFamilyOn.sub`). -/
theorem IsLevelBlochForm.sub (h : P.IsLevelBlochForm β) (h' : P.IsLevelBlochForm β') :
    P.IsLevelBlochForm fun d ↦ β d - β' d := by
  intro n j
  obtain ⟨s, hs⟩ := h n j
  obtain ⟨t, ht⟩ := h' n j
  refine ⟨s - t, ?_⟩
  simp only [levelReFormOperatorAt_sub, bareMapFamily_sub]
  exact hs.sub ht

/-- **The rule for real multiples** (`IsBlochVertexFamilyOn.const_smul`). -/
theorem IsLevelBlochForm.const_smul (h : P.IsLevelBlochForm β) (r : ℝ) :
    P.IsLevelBlochForm fun d ↦ (r : ℂ) • β d := by
  intro n j
  obtain ⟨s, hs⟩ := h n j
  refine ⟨(r : ℂ) • s, ?_⟩
  simp only [levelReFormOperatorAt_ofReal_smul, bareMapFamily_smul]
  exact hs.const_smul r

/-- **The rule for transposes** (`IsBlochVertexFamilyAlong.adjoint`): the operator of the
transposed form is the transpose (`levelReFormOperatorAt_flip`). -/
theorem IsLevelBlochForm.flip (h : P.IsLevelBlochForm β) :
    P.IsLevelBlochForm fun d ↦ (β d).flip := by
  intro n j
  obtain ⟨s, hs⟩ := h n j
  have h' := hs.adjoint
  simp only [levelReFormOperatorAt_flip, bareMapFamily_adjoint]
  exact ⟨_, h'⟩

/-! ### The three terms of `Δ`, their sum and `Δ` -/

/-- **The bare operators of the first term `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B'⟩` are of class `C²` at `0`**
(Core `eq:unit-form`, `thm:unit-lattice`(iii); Supplement `S-prop:current-terms`(c)).

For every setting and on every torus this follows from analyticity at the current of the
configuration (`analyticAt_bareMapFamily_unitFormBlock`). -/
theorem isLevelFormContDiff_unitFormBlock (P : ZeroCouplingSetting G L) :
    P.IsLevelFormContDiff (unitFormBlock G.lieInput_of_compactSpace) := fun n j ↦
  .of_forall fun m ↦ (P.analyticAt_bareMapFamily_unitFormBlock n m j j.is_le).contDiffAt

/-- **The bare operators of the second term `⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩` are of class `C²` at `0`**
(Core `eq:unit-form`, `thm:unit-lattice`(iii); Supplement `S-prop:current-terms`).

For every setting and on every torus this follows from analyticity at the current of the
configuration (`analyticAt_bareMapFamily_unitFormCurrent`). -/
theorem isLevelFormContDiff_unitFormCurrent (P : ZeroCouplingSetting G L) :
    P.IsLevelFormContDiff (unitFormCurrent G.lieInput_of_compactSpace) := fun n j ↦
  .of_forall fun m ↦ (P.analyticAt_bareMapFamily_unitFormCurrent n m j j.is_le).contDiffAt

/-- **The bare operators of the gauge-fixing term `𝐆^{(2)}` are analytic, hence of class `C²`, at
`0`** (Core `eq:unit-gauge-fixing`, `thm:unit-lattice`(iii), `lem:group-mean`), for every setting
and on every torus of the chain: `𝐆^{(2)}` is real analytic in the configuration near `1`
(`analyticAt_unitGaugeForm_levelUnitData`, through the holomorphy of the transports of the
blocks near `1`, `analyticAt_unitGaugeForm_comp`). Apply
`analyticAt_bareMapFamily_of_analyticAt_levelUnitData` to pass to the bare operator. -/
theorem isLevelFormContDiff_unitFormGauge (P : ZeroCouplingSetting G L) :
    P.IsLevelFormContDiff unitFormGauge := fun n j ↦
  .of_forall fun m ↦ (P.analyticAt_bareMapFamily_of_analyticAt_levelUnitData n m j j.is_le
    (β := unitFormGauge) fun hU h1 ↦
      analyticAt_unitGaugeForm_levelUnitData j.is_le hU h1).contDiffAt

/-- **The fibre symbol of the first term at `0`** (Supplement `S-sec:symbols`, "Symbols"): the
operator of the form `(Q G₁ Q^*)⁻¹ - 𝖺` at `U = 1` is `L^{2j}` times the block operator of the
level (`levelReFormOperatorAt_unitFormBlock_one`), whose fibres have a continuous periodic symbol
(`exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one`). -/
theorem hasLevelFormFibreSymbol_unitFormBlock (P : ZeroCouplingSetting G L) :
    P.HasLevelFormFibreSymbol (unitFormBlock G.lieInput_of_compactSpace) :=
  .of_hasFibreSymbol fun n j ↦
    P.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one n j j.is_le

/-- **The fibre symbol of the second term at `0` is `0`**: at `U = 1` the current vanishes
(`current_one`), and with it the operator of the term
(`levelReFormOperatorAt_unitFormCurrent_one`).  This is the fact that makes the sum `β(1)` of the
terms real on the real forms. -/
theorem hasLevelFormFibreSymbol_unitFormCurrent (P : ZeroCouplingSetting G L) :
    P.HasLevelFormFibreSymbol (unitFormCurrent G.lieInput_of_compactSpace) := fun n j ↦
  ⟨0, (IsTorusSymbolAlong.const _ 0).congr (fun m _ _ ↦ by
    rw [bareMapFamily_zero, levelReFormOperatorAt_unitFormCurrent_one, map_zero,
      ContinuousLinearMap.toLinearMap_zero, map_zero, blochFibre_zero]) fun _ _ ↦ rfl⟩

/-- **The fibre symbol of the gauge-fixing term at `0`** (Supplement `S-sec:symbols`, "Symbols";
Core `eq:unit-gauge-fixing`): at `U = 1` the operator of `𝐆^{(2)}` is `Aᵀ A`, with the
gauge-fixing map `A(1)` of the level (`levelReFormOperatorAt_unitFormGauge_one`), whose fibres have
a continuous periodic symbol
(`exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one`). -/
theorem hasLevelFormFibreSymbol_unitFormGauge (P : ZeroCouplingSetting G L) :
    P.HasLevelFormFibreSymbol unitFormGauge :=
  .of_hasFibreSymbol fun n j ↦
    P.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormGauge_one n j j.is_le

/-- **The symbols of the vertices of the first term** (Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`; Core `eq:unit-form`).

The operator near zero is the transpose of the inverse of the layer product minus
the identity (`eventually_bareLayerProduct_eq_and_adjoint_inverse`).
The identity contributes no vertices.
The inverse rule uses the Bloch families of the old sequence, the average
and the fine Green operator. The latter reduces to the three terms of
Supplement `S-eq:g-one-inverse`
(`eventually_hasFineBondBlochFibres_bareLevelG1Inverse`). -/
theorem eventually_hasLevelFormVertexSymbols_unitFormBlock [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.HasLevelFormVertexSymbols (unitFormBlock G.lieInput_of_compactSpace) := by
  filter_upwards [eventually_bareLayerProduct_eq_and_adjoint_inverse,
    eventually_exists_isBlochVertexFamilyAlong_inverse_bareLayerProduct] with P he h
  exact .of_eventuallyEq (fun n j m ↦ (he n m j j.is_le).mono fun _ h ↦ h.2.symm) fun n j ↦
    let ⟨s, hs⟩ := h n j
    ⟨s.adjoint 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ, hs.adjoint.hasBlochVertexSymbols.add_const (fun _ _ ↦ -1)⟩

/-- **The symbols of the vertices of the second term** (Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`; Core `eq:unit-form`).

**Sorried.**  The planned proof: the polar form of `C̃^{(2)}`, the map `h` and the current `𝐉` are
local in the configuration, decimated bond-local stencils read in the affine charts of the tower
(`towerBondChart_isAffineIntOver`,
`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`), and `H₁` is an operator of
the old sequence built from the inverse `G₁` as in the first term; the composites follow the
Leibniz rule (`IsBlochVertexFamilyAlong.comp`). -/
theorem eventually_hasLevelFormVertexSymbols_unitFormCurrent [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L,
      P.HasLevelFormVertexSymbols (unitFormCurrent G.lieInput_of_compactSpace) := by
  have _ := @towerBondChart_isAffineIntOver
  have _ := @hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil.{0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @IsBlochVertexFamilyAlong.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **The symbols of the vertices of the gauge-fixing term** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`; Core `eq:unit-gauge-fixing`), for every setting: `𝐆^{(2)}` is a
sum over the sites `y` of `T^{(j+1)}` of products of the linear parts `B̃(y, x)` of the transports
along the paths of the blocks, so its operator is a decimated bond-local stencil in the
configuration with the coefficients of one reference torus, analytic at `0`
(`exists_hasBlochVertexSymbolsAlong_unitFormGauge`). -/
theorem hasLevelFormVertexSymbols_unitFormGauge (P : ZeroCouplingSetting G L) :
    P.HasLevelFormVertexSymbols unitFormGauge := fun n j ↦ by
  obtain ⟨g₁, g₁', g₁₀, g₂, h⟩ := P.exists_hasBlochVertexSymbolsAlong_unitFormGauge j.is_le
  exact ⟨⟨0, g₁, g₁', g₁₀, g₂⟩, h⟩

/-- **The first term `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B'⟩` of `Δ^{(j)}` gives Bloch vertex families**
(Core `eq:unit-form`, `thm:unit-lattice`(iii), (iv); Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`; `IsLevelBlochForm.of_isLiftTranslationCovariantForm`). -/
theorem eventually_isLevelBlochForm_unitFormBlock [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsLevelBlochForm (unitFormBlock G.lieInput_of_compactSpace) := by
  filter_upwards [eventually_hasLevelFormVertexSymbols_unitFormBlock] with P h
  exact .of_isLiftTranslationCovariantForm isLiftTranslationCovariantForm_unitFormBlock
    P.isLevelFormContDiff_unitFormBlock P.hasLevelFormFibreSymbol_unitFormBlock h

/-- **The second term `⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩` of `Δ^{(j)}` gives Bloch vertex families**
(Core `eq:unit-form`, `thm:unit-lattice`(iii), (iv); Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`; `IsLevelBlochForm.of_isLiftTranslationCovariantForm`). -/
theorem eventually_isLevelBlochForm_unitFormCurrent [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsLevelBlochForm (unitFormCurrent G.lieInput_of_compactSpace) := by
  filter_upwards [eventually_hasLevelFormVertexSymbols_unitFormCurrent] with P h
  exact .of_isLiftTranslationCovariantForm isLiftTranslationCovariantForm_unitFormCurrent
    P.isLevelFormContDiff_unitFormCurrent P.hasLevelFormFibreSymbol_unitFormCurrent h

/-- **The gauge-fixing term `𝐆^{(2)}` of `Δ^{(j)}` gives Bloch vertex families** (Core
`eq:unit-gauge-fixing`, `thm:unit-lattice`(iii), (iv); Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`; `IsLevelBlochForm.of_isLiftTranslationCovariantForm`), for every
setting. -/
theorem isLevelBlochForm_unitFormGauge (P : ZeroCouplingSetting G L) :
    P.IsLevelBlochForm unitFormGauge :=
  .of_isLiftTranslationCovariantForm isLiftTranslationCovariantForm_unitFormGauge
    P.isLevelFormContDiff_unitFormGauge P.hasLevelFormFibreSymbol_unitFormGauge
    P.hasLevelFormVertexSymbols_unitFormGauge

/-- **The sum `β` of the terms of `Δ^{(j)}` gives Bloch vertex families** (Core `eq:unit-form`):
`β = block - 2 current + 𝐆^{(2)}` (`unitFormSum`), by the rules for differences, real multiples
and sums. -/
theorem eventually_isLevelBlochForm_unitFormSum [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsLevelBlochForm (unitFormSum G.lieInput_of_compactSpace) := by
  filter_upwards [eventually_isLevelBlochForm_unitFormBlock,
    eventually_isLevelBlochForm_unitFormCurrent] with P hB hC
  refine ((hB.sub (hC.const_smul 2)).add P.isLevelBlochForm_unitFormGauge).congr fun d ↦ ?_
  rw [unitFormSum, Complex.ofReal_ofNat]

/-- **The form `Δ^{(j)}` gives Bloch vertex families** (Core `def:unit-form`(ii)): `Δ = ½(β + βᵀ)`
(`unitForm`), by the rules for sums, transposes and real multiples. -/
theorem eventually_isLevelBlochForm_unitForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, P.IsLevelBlochForm (unitForm G.lieInput_of_compactSpace) := by
  filter_upwards [eventually_isLevelBlochForm_unitFormSum] with P hβ
  refine ((hβ.add hβ.flip).const_smul 2⁻¹).congr fun d ↦ ?_
  rw [unitForm, Complex.ofReal_inv, Complex.ofReal_ofNat]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
