module

public import CoreLean.WilsonLoop.Core.StepData
public import CoreLean.WilsonLoop.Core.WalkPairFunction
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.InverseOn
public import CoreLean.ConcretePairing

/-!
# The walk families of a step — `def:unit-walks`, `lem:unit-form-walks`,
`lem:unit-second-entry`, `lem:square-root-walks`, `lem:logarithm-walks`, `thm:unit-lattice`(v)

The step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, §12.3–§13) defines its activities
from operators with parameters `K(s) = Σ_ι s_ι K_ι` of families of walk terms: the activities
`𝖧(Z)` of the fluctuation integral (`def:fluctuation-activities`(iii)–(v)), the determinant terms
`𝖤^d` (`lem:determinant-polymers`) and the weights `𝔨_𝒳` of the components
(`def:component-weight`).  Since `K(s)` depends on the family and not on its operator alone (the
remark after `def:walk-expansion`, l. 9741), these definitions need the families as **data**.  The
Core produces them by its proofs, and upstream states them as existential statements
(`WalkFamilies.UnitFormWalksStatementT`, `UnitLatticeVStatementT`, …), from which no definition can
be made without choosing a witness.

This file follows the pattern of `FluctuationData`/`FluctuationData.IsData`: a structure
`StepWalks` holds the families of a step, one predicate per lemma of the Core states the
properties which that lemma gives its family, and `StepWalks.IsStepWalks` collects them.  The
existence of the families is stated lemma by lemma, each taking the earlier families as inputs, in
`Core/StepWalksExistence.lean`, and used inside proofs only.  The activities are defined over a
`StepWalks`; when upstream names its families, they are an instance.

## The design

**The setting** is upstream's (`WalkFamilies.UnitLatticeVStatementT`): the new sequence `S` of a
step at the scale `n` (`def:step-setting`), its old sequence `RetainedUnit.oldSeq S n` regarded with
the block size `M_w = L^{m_w}` of the walks (`retainedBaseReblock`, `def:parameter-operators`(i)),
the cubes `𝒟` of the walks of that sequence with the radii `r ≤ R_W` (`WalkFamilies.RWalk`), the
quadruples `(𝐔, K, ψ, p)` on `T^{(0)}` (`WalkFamilies.Quad`), and the data on the layers
`LBond T → M_N(ℂ)` with their block norm (`WalkFamilies.dataKind`).  **The Dirichlet domain is the
torus**: the old sequence of a step is `𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n` (`def:step-setting`), so the families
of the step are those of upstream's torus form (`ΩD = Set.univ`).  Other Dirichlet domains serve
the walk expansions of `def:walk-expansion` in general (l. 9734), the local sequences of the cubes
in the proof of `thm:walks`, and the settings compared by `lem:walk-locality-layers` (l. 11056).

**The fields of `StepWalks`**, for every set `S ⊆ 𝖻^*(𝒪)` of bonds of `T^{(n)}`, all from data
to data (`WalkTermFamily`):

* `form S`: `Γ_S(𝐔, 0)` (`lem:unit-form-walks`(i), `IsUnitFormWalks`);
* `second S`: `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` (`lem:unit-second-entry`(ii), `IsSecondEntryWalks`);
* `resolvent S`: `(x + Γ_S(𝐔, 𝐉))^{-1}` for `x ∈ [0, γ_r]` (`lem:unit-second-entry`(iii),
  `thm:unit-lattice`(v), `IsResolventWalks`, the case of `[0, γ_r]` of `IsResolventWalksOn`);
* `invSqrt S`: `Γ_S(𝐔, 𝐉)^{-1/2}` (`lem:square-root-walks`, `IsInvSqrtWalks`);
* `log S`: `log(Γ_S(𝐔, 𝐉)/γ_r)` (`lem:logarithm-walks`, `IsLogWalks`).

The resolvents are one family in the parameter `x` (`ParamWalkTermFamily`), with constants
`B(x)` depending on `x` and terms continuous in `x`, as in the Core.  The covariance
`C^{(n)}(Λ) = Γ_{𝖻^*(Λ)}^{-1}` is `resolvent (𝖻^*(Λ))` at `x = 0`; the inverse is unique on the
data with values in `𝔤^c` (`ContinuousLinearMap.IsInverseOn.eqOn` with
`restrS_isIdempotentElem`).

**What the consumers form from them.**
* `def:fluctuation-activities`(iii): `Γ(s)` is the operator with parameters
  (`WalkTermFamily.opParamWith`, with the parameters of the cubes of `π_{n+1}` meeting `X⁺(ω)`) of
  the real version (`WalkTermFamily.realVersion` with `dataKindConjStr`) of the union
  `(form S).union (second S)`, for `S = 𝖻^*(Λ)` and for `S₀`; `T(s)` that of the real version of
  `invSqrt S`.
* `lem:determinant-polymers`: `𝗅_b(s)` is formed from the operator with parameters of `log S`.
* `def:component-weight`: `Γ(s)` from `(form S).union (second S)` and `C^in(s)` from
  `(resolvent S).eval 0`, with the parameters of that definition.

The family and second-entry properties of the real version of `(form S).union (second S)` on
`𝔔_{ΓX}` follow from `QGamXT_conj` (`lem:real-walk-families`(i)) and the transfer of `form S`
from `𝔔_Γ` to `𝔔_{ΓX}` and to the smaller rate (`Core/StepWalksUpstream.lean`).

**The predicates.**  Every family is a family of walk terms on its local domains with the Core's
constants, maps the data with values in `𝔤^c` to such data at the admissible quadruples (Core,
`def:unit-walks`(iii)), and is compressed by `1_S`: its outputs vanish off `S`, its inputs are read
on `S` (`IsDataFamilyOn`).  The families which read the second entry have `lem:second-entry`(i)
on the quadruples of the Core (`Quad.IsCore G`, `WalkTermFamily.IsPairFunction`).
The expansions (W4) hold at quadruples on `T^{(0)}` admissible for the local domains, with
configuration as in `thm:walks` and forms as in `IsFormQuad` (`IsWalkQuad`). They hold at every
coordinate setting of the step there (`IsStepCoord`, with the new sequence `S` of the step as
an explicit argument). Upstream forms `Γ_S` at such a setting.
A quadruple of `𝔔_{ΓX}` gives a pair `(𝐔, 0)` of `𝔔_Γ`
(`admissible_qGam_of_subset_qGam'`, `Core/StepWalksUpstream.lean`).  The existence of such a
setting, and the bound
`‖Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)‖₂ ≤ ½` of `lem:unit-second-entry`(ii) on the data with values in `𝔤^c`,
are facts about the step and not about the families; they are separate theorems
(`exists_isStepCoord`, `exists_dataNorm₂_gammaS_sub_le`).

The operators of the expansions are characterised, not computed: the inverse of `x + Γ_S` on the
data on `S` with values in `𝔤^c` (`ContinuousLinearMap.IsInverseOn`, as in upstream's
`UnitLatticeVStatementT`, ledger #424), the inverse square root and the logarithm of a form which
is symmetric and positive definite on the data on `S` with values in `𝔤`
(`ContinuousLinearMap.IsInvSqrtOn`, `ContinuousLinearMap.IsLogOn`, for the pairing
`ConcretePairing.wpair 1`).

## Not yet bundled (the next units)

* The families of `𝓗_n(s; 𝔟)` (`prop:parameter-field`), which the potentials `𝐕(Y; A)` need:
  `thm:walk-structure`, `lem:minimiser-walks`, `lem:second-operator-walks`, and the families of
  `G₁` and `𝔰 ↦ G₁f_𝔰` of `lem:unit-second-entry`(i) (from sources to fields).
* `lem:unit-inverse-walks`: its parts (i)–(iii), the family of `(x + Γ_S(𝐔, 0))^{-1}` of (iv) on
  `𝔔'_Γ` with the constants `(C^U_inv, 0, θ_U/8)`, and `‖Γ_S(𝐔, 0)‖ ≤ γ_r - 1`; only their
  consequence `lem:unit-second-entry`(iii) is stated.
* `lem:unit-form-walks`(ii) (the local operators `F^U_□` and the truncation) and
  `lem:unit-localised-positivity`, which are statements about the same families.
* `lem:walk-locality`, the naturality of the families under the grid maps of `def:grid-maps`.
* No family is constructed from upstream: upstream's `unit_form_walks_T` proves
  `lem:unit-form-walks` on upstream's `walkSeq` with a family of the block inverse as an input, an
  existential with other hypotheses than the Core's; connecting the two is its own unit.

## Main definitions

* `CoreLean.WilsonLoop.IsFormQuad`, `CoreLean.WilsonLoop.IsWalkQuad`,
  `CoreLean.WilsonLoop.IsStepCoord`: the quadruples and the coordinate settings at which the
  expansions hold.
* `CoreLean.WilsonLoop.IsDataFamilyOn`, `IsUnitFormWalks`, `IsSecondEntryWalks`,
  `IsResolventWalksOn` (on a set of parameters), `IsResolventWalks` (on `[0, γ_r]`),
  `IsInvSqrtWalks`, `IsLogWalks`: the properties of the families.
* `CoreLean.WilsonLoop.IsDataParamFamilyOn`: the families depending on a parameter, which are
  integrated; `IsShiftedResolventWalksOn`: the resolvents less `c(x)1_S`, of which
  `IsResolventWalksOn` is the case `c = 0`, and the integrand of the logarithm for large `x` the
  case `c(x) = x^{-1}`.
* `CoreLean.WilsonLoop.StepWalks`, `StepWalks.Constants`, `StepWalks.IsStepWalks`.

## Main statements

* `CoreLean.WilsonLoop.isFormQuad_zero`: the quadruples of the pairs `(𝐔, p)` have forms as
  entries.
* `IsStepCoord.cset_eq`, `IsStepCoord.bset_eq`: the bonds of a coordinate setting of the step.

## Implementation notes

Two sequences are in play, the new sequence `S` of the step and the old sequence
`retainedBaseReblock (oldSeq S n) …` on which the walks live; their configurations, sites and
quadruples have the same types.  The arguments which name the step (`IsStepCoord`, `GammaS`,
`restrS`, `bStarO`) take `S` explicitly; the data with values in `𝔤` or `𝔤^c` are written on
`oldSeq S n`, the sequence of `restrS`.

## References

* Core, `def:step-setting`, `def:parameter-operators`, `def:walk-expansion`, `def:unit-walks`,
  `lem:unit-form-walks`, `lem:unit-inverse-walks`, `lem:unit-second-entry`,
  `lem:square-root-walks`, `lem:logarithm-walks`, `lem:second-entry`, `thm:unit-lattice`(v),
  `def:fluctuation-activities`, `lem:determinant-polymers`, `def:component-weight`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap

/-! ### Families of walk terms from data to data, and the walk families of a step -/

section DataFamily

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))}

/-- **The families of walk terms from data to data** (`def:unit-walks`(iii)): their terms map the
data `LBond T → M_N(ℂ)` on the layers to such data. -/
abbrev DataFamily (hD : GridDirichlet T hM hR ΩD) (RW N : ℕ) : Type _ :=
  WalkTermFamily hD RW N (LBond T → Matrix (Fin N) (Fin N) ℂ) (LBond T → Matrix (Fin N) (Fin N) ℂ)

/-- **The families of walk terms from data to data with a real parameter** (the resolvents of
`lem:unit-second-entry`(iii)). -/
abbrev DataParamFamily (hD : GridDirichlet T hM hR ΩD) (RW N : ℕ) : Type _ :=
  ParamWalkTermFamily ℝ hD RW N (LBond T → Matrix (Fin N) (Fin N) ℂ)
    (LBond T → Matrix (Fin N) (Fin N) ℂ)

/-- **The walk families of a step, as data** (Core, `def:unit-walks`, `lem:unit-form-walks`(i),
`lem:unit-second-entry`(ii),(iii), `lem:square-root-walks`, `lem:logarithm-walks`,
`thm:unit-lattice`(v)): for every set `S` of bonds (of the type `B`, the Core's bonds of `T^{(n)}`
in `𝖻^*(𝒪)`), families of walk terms from data to data on the walks of `hD` with the radii at
most `R_W`.  Their properties are `StepWalks.IsStepWalks`; see the module docstring. -/
structure StepWalks (hD : GridDirichlet T hM hR ΩD) (RW N : ℕ) (B : Type*) where
  /-- The family `(Γ_ι)` of `Γ_S(𝐔, 0)` (`lem:unit-form-walks`(i)). -/
  form : Set B → DataFamily hD RW N
  /-- The family `(Γ'_κ)` of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` (`lem:unit-second-entry`(ii)). -/
  second : Set B → DataFamily hD RW N
  /-- The family of `(x + Γ_S(𝐔, 𝐉))^{-1}` in the parameter `x` (`lem:unit-second-entry`(iii),
  `thm:unit-lattice`(v)). -/
  resolvent : Set B → DataParamFamily hD RW N
  /-- The family of `Γ_S(𝐔, 𝐉)^{-1/2}` (`lem:square-root-walks`). -/
  invSqrt : Set B → DataFamily hD RW N
  /-- The family of `log(Γ_S(𝐔, 𝐉)/γ_r)` (`lem:logarithm-walks`). -/
  log : Set B → DataFamily hD RW N

instance (hD : GridDirichlet T hM hR ΩD) (RW N : ℕ) (B : Type*) :
    Inhabited (StepWalks hD RW N B) :=
  ⟨⟨fun _ ↦ default, fun _ ↦ default, fun _ ↦ default, fun _ ↦ default, fun _ ↦ default⟩⟩

end DataFamily

/-! ### The trace pairing on the data with values in `𝔤` -/

/-- **The trace pairing `⟨μ, ν⟩ = Σ_c tr μ(c)ν(c)` is a scalar product on the data with values in
`𝔤`** (`ContinuousLinearMap.IsRealFormOn`), for every operator `R` of the data: these data are
closed under real linear combinations, the pairing is symmetric, and its real part is positive
definite on them, the elements of `𝔤` being Hermitian. -/
theorem isRealFormOn_lieData {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom}
    (R : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)) :
    IsRealFormOn R (lieData G T) (ConcretePairing.wpair 1) :=
  ⟨fun _ hμ _ hν a b ↦ real_smul_add_smul_mem_lieData hG hμ hν a b,
    fun μ _ ν _ ↦ ConcretePairing.wpair_symm 1 μ ν,
    fun _ hμ h0 ↦ re_wpair_one_pos_of_mem_lieData hμ.1 h0⟩

/-! ### The quadruples whose entries are forms -/

section FormQuad

variable {N : ℕ} {T : SeqDom}

/-- **The entries of a quadruple are forms** (Core, `def:regular-pairs`(v), `def:pair-setting`(S6):
the second entry `𝐉 = D^*_𝐔K + D_𝐔ψ + p` with a `2`-form `K` and a `0`-form `ψ` with values in
`𝔤^c`): `K_{νμ} = -K_{μν}` and `ψ` has its values in `𝔤^c`.  These are the conditions on the
entries of upstream's good quadruples (`WalkFamilies.UnitSecondEntryStatementT`); the Core's
forms also have `K` and `p` with values in `𝔤^c`, which upstream's statements do not require. -/
structure IsFormQuad (G : GaugeGroup N) (Φ : Quad T N) : Prop where
  /-- `K` is a `2`-form. -/
  K_antisymm : ∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x
  /-- `ψ` has its values in `𝔤^c`. -/
  ψ_mem : ∀ x, Φ.ψ x ∈ G.lieC

/-- **A quadruple with `K = 0` and `ψ = 0`** (the quadruples of the pairs `(𝐔, p)`) has forms as
entries. -/
theorem isFormQuad_zero {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 T)) (p : Form1 N (SequenceAverages.N0 T)) :
    IsFormQuad G (⟨U, 0, 0, p⟩ : Quad T N) :=
  ⟨fun _ _ _ ↦ by simp, fun _ ↦ (G.lieCSubmodule hG).zero_mem⟩

end FormQuad

/-! ### The coordinate settings of the step -/

section StepCoord

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} {n : ℕ}

variable (S n) in
/-- **A coordinate setting of the step at a configuration** (upstream's frame of `Γ_S`,
`WalkFamilies.GammaS`): for the new sequence `S` of the step and the scale `n`, its reference
configuration is `V^{(n)} = M^n(𝐔)`, its coarse bonds are `𝖼(𝒪)` and its fine bonds those of
`𝖻(𝒪)` with the central bonds; `rM` is the radius of upstream's settings.  The sequence `S` is
explicit: the configurations of the old sequence of the step have the same type, and the bonds
`𝖼(𝒪)` of the old sequence are empty.  Compare `CoordSetting.IsStepAt`, the setting of
`def:coordinates` at a configuration of `T^{(0)}`, whose fine bonds are those of `𝖻(𝒪)`. -/
def IsStepCoord (rM : ℝ) (U : Config N (nn (hS S) S.mT S.k 0))
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) : Prop :=
  σ.Vref = Vq (hS S) S.mT S.k U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
    ∀ b, b ∈ σ.bset ↔ b ∈ bOext S n

namespace IsStepCoord

variable {rM : ℝ} {U : Config N (nn (hS S) S.mT S.k 0)}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}

theorem vref_eq (h : IsStepCoord S n rM U σ) : σ.Vref = Vq (hS S) S.mT S.k U n :=
  h.1

/-- The coarse bonds of a coordinate setting of the step are `𝖼(𝒪)`. -/
theorem cset_eq (h : IsStepCoord S n rM U σ) : (σ.cset : Set _) = cO S n :=
  Set.ext fun c ↦ h.2.1 c

/-- The fine bonds of a coordinate setting of the step are those of `𝖻(𝒪)` with the central
bonds. -/
theorem bset_eq (h : IsStepCoord S n rM U σ) : (σ.bset : Set _) = bOext S n :=
  Set.ext fun b ↦ h.2.2 b

end IsStepCoord

end StepCoord

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ) (RW : ℕ)

/-! ### The quadruples of the expansions -/

variable (G) in
/-- **A quadruple on `T^{(0)}` which is admissible for `𝔔` and whose configuration is as in
`thm:walks`** (Core, `lem:unit-form-walks`(i), `lem:unit-second-entry`(i)), with the number `a_w`
of `thm:walks` (upstream's `WalkConfig` on the torus), whose entries are forms (`IsFormQuad`: the
quadruples of the Core have the second entry in divergence form, `def:walk-expansion`). -/
structure IsWalkQuad (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM)
    (hR := hR) (N := N)) (aw : ℝ) (Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N) :
    Prop where
  /-- `Φ` is admissible for `𝔔` on the torus. -/
  admissible : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ
  /-- The configuration of `Φ` is as in `thm:walks`, with the number `a_w`. -/
  walkConfig : WalkConfig G (retainedBaseReblock (oldSeq S n) mw hmw hC) Set.univ aw Φ.U
  /-- The entries of `Φ` are forms. -/
  isFormQuad : IsFormQuad G Φ

/-! ### The properties of the families -/

variable {hD RW}

/-- **A family of walk terms on the data on `S`** (Core, `def:unit-walks`(iii),
`lem:unit-form-walks`(i), `lem:unit-second-entry`(ii),(iii), `lem:square-root-walks`,
`lem:logarithm-walks`): a family on `𝔔` from data to data with the constants `(B, 0, δ)`, whose
terms map the data with values in `𝔤^c` to such data at the quadruples admissible on the sets of
their walks, whose outputs vanish off `S` and which read their inputs on `S` (`1_S` is upstream's
`restrS`). -/
structure IsDataFamilyOn (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (B δ : ℝ)
    (F : DataFamily hD RW N) : Prop where
  /-- (W1)–(W3) with the constants `(B, 0, δ)`. -/
  isFamily : F.IsFamily G (dataKind (retainedBaseReblock (oldSeq S n) mw hmw hC))
    (dataKind (retainedBaseReblock (oldSeq S n) mw hmw hC)) 𝔔 B 0 δ
  /-- The terms map the data with values in `𝔤^c` to such data. -/
  mapsToOn : F.MapsToOn 𝔔 (SetLike.coe (lieCData hG (oldSeq S n)))
    (SetLike.coe (lieCData hG (oldSeq S n)))
  /-- The outputs vanish off `S`, the inputs are read on `S`. -/
  isCompressedBy : F.IsCompressedBy (restrS S n Sb) (restrS S n Sb)

/-- **`lem:unit-form-walks`(i)**: a family on `𝔔_Γ` from data to data with the constants
`(C_U, 0, δ_U)` (`IsDataFamilyOn`), whose terms do not depend on the second entry, whose walks
have the radii `0` and `R_X`, which at every pair `(𝐔, 0)` on `T^{(0)}` admissible for `𝔔_Γ`
whose configuration is as in `thm:walks` is an expansion of `Γ_S(𝐔, 0)` (at every coordinate
setting of the step there), and whose entries satisfy
`‖Γ_ι[c, c'] Z‖ ≤ b_ι e^{-δ_U d_{ω(ι)}(c₋, c'₋)} ‖Z‖` for `Z ∈ 𝔤^c`. -/
structure IsUnitFormWalks (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (RX : ℕ)
    (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (aw rM CU δU : ℝ)
    (F : DataFamily hD RW N) : Prop extends IsDataFamilyOn hG Sb 𝔔 CU δU F where
  /-- The terms do not depend on the second entry. -/
  term_eq : ∀ ι Φ Φ', Φ.U = Φ'.U → F.term ι Φ = F.term ι Φ'
  /-- The walks have the radii `0` and `R_X`. -/
  radius : ∀ ι, ∀ q ∈ (F.walk ι).cubes, q.2 = 0 ∨ q.2 = RX
  /-- At the admissible pairs `(𝐔, 0)` as in `thm:walks`, the family is an expansion of
  `Γ_S(𝐔, 0)`. -/
  isExpansion : ∀ U, IsWalkQuad G hD RW 𝔔 aw ⟨U, 0, 0, 0⟩ →
    ∀ σ, IsStepCoord S n rM U σ →
      F.IsExpansion ⟨U, 0, 0, 0⟩ (GammaS hG S n Set.univ U 0 σ Sb)
  /-- `‖Γ_ι[c, c'] Z‖ ≤ b_ι e^{-δ_U d_{ω(ι)}(c₋, c'₋)} ‖Z‖` for `Z ∈ 𝔤^c`. -/
  entry_le : ∀ ι Φ, WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ → ∀ c c', ∀ Z ∈ G.lieC,
    ‖entry (F.term ι Φ) c c' Z‖ ≤
      F.bound ι * Real.exp (-(δU * (F.walk ι).dist (cm c) (cm c'))) * ‖Z‖

/-- **`lem:unit-second-entry`(ii)**: a family on `𝔔_{ΓX}` from data to data with the constants
`(C_I γ, 0, δ_I)` (`IsDataFamilyOn`), with `lem:second-entry`(i), which at every quadruple on
`T^{(0)}` admissible for `𝔔_{ΓX}` whose configuration is as in `thm:walks` is an expansion of
`Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)`.  The bound `‖Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)‖₂ ≤ ½` is
`exists_dataNorm₂_gammaS_sub_le`. -/
structure IsSecondEntryWalks (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (aw rM B δ : ℝ)
    (F : DataFamily hD RW N) : Prop extends IsDataFamilyOn hG Sb 𝔔 B δ F where
  /-- `lem:second-entry`(i). -/
  isPairFunction : F.IsPairFunction G 𝔔
  /-- The family is an expansion of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)`. -/
  isExpansion : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
    F.IsExpansion Φ (GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb)

/-- **A family on the data on `S` depending on a parameter**, on a set `s` of parameters (Core, the
integrands of the proofs of `lem:square-root-walks` and `lem:logarithm-walks`): for `x ∈ s`, a
family on `𝔔` from data to data with the constants `(B(x), 0, δ)` (`IsDataFamilyOn`), with
`lem:second-entry`(i), whose terms are continuous in `x`.  These are the properties which pass to
the integrals over `x`. -/
structure IsDataParamFamilyOn (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (s : Set ℝ) (B : ℝ → ℝ) (δ : ℝ)
    (F : DataParamFamily hD RW N) : Prop where
  /-- For `x ∈ s`, a family with the constants `(B(x), 0, δ)`. -/
  isDataFamilyOn : ∀ x ∈ s, IsDataFamilyOn hG Sb 𝔔 (B x) δ (F.eval x)
  /-- `lem:second-entry`(i). -/
  isPairFunction : ∀ x ∈ s, (F.eval x).IsPairFunction G 𝔔
  /-- The terms are continuous in `x`. -/
  continuousOn : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s

/-- **A family of the shifted resolvents on a set `s` of parameters** (Core,
`lem:unit-second-entry`(iii), `thm:unit-lattice`(v), and the proofs of `lem:square-root-walks` and
`lem:logarithm-walks`, "Large `x`"): for `x ∈ s`, a family on `𝔔` from data to data with the
constants `(B(x), 0, δ)`, with `lem:second-entry`(i), continuous in `x` (`IsDataParamFamilyOn`),
which at every quadruple on `T^{(0)}` admissible for `𝔔` whose configuration is as in `thm:walks`
is an expansion of `(x + Γ_S(𝐔, 𝐉))^{-1} - c(x)1_S`, the operator `x + Γ_S(𝐔, 𝐉)` being
invertible on the data on `S` with values in `𝔤^c`.  For `c = 0` these are the resolvents
(`IsResolventWalksOn`); for `c(x) = x^{-1}` the resolvents less `x^{-1}1_S` of the proof of
`lem:logarithm-walks` (the family `(ℛ'_λ(x))`, the union of `𝒜(x)` and `ℬ(x)`), whose constants
can decrease like `x^{-2}`, which makes them integrable on `[γ_r, ∞)`. -/
structure IsShiftedResolventWalksOn (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (aw rM : ℝ) (s : Set ℝ) (c : ℝ → ℂ) (B : ℝ → ℝ) (δ : ℝ)
    (F : DataParamFamily hD RW N) : Prop extends IsDataParamFamilyOn hG Sb 𝔔 s B δ F where
  /-- `x + Γ_S(𝐔, 𝐉)` is invertible on the data on `S` with values in `𝔤^c`, and the family is
  an expansion of its inverse less `c(x)1_S`. -/
  isExpansion : ∀ x ∈ s, ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ →
    ∀ σ, IsStepCoord S n rM Φ.U σ →
      ∃ X, IsInverseOn (restrS S n Sb) (lieCData hG (oldSeq S n) : Set _)
      ((x : ℂ) • restrS S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) X ∧
      (F.eval x).IsExpansion Φ (X - c x • restrS S n Sb)

/-- **A family of the resolvents on a set `s` of parameters** (Core, `lem:unit-second-entry`(iii),
`thm:unit-lattice`(v) for `s = [0, γ_r]`, and the proof of `lem:square-root-walks`, "Large `x`",
for `s = [γ_r, ∞)`): the shifted resolvents (`IsShiftedResolventWalksOn`) with the shift `0`, an
expansion of `(x + Γ_S(𝐔, 𝐉))^{-1}` (`IsResolventWalksOn.isExpansion'`). -/
abbrev IsResolventWalksOn (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (aw rM : ℝ) (s : Set ℝ) (B : ℝ → ℝ) (δ : ℝ)
    (F : DataParamFamily hD RW N) : Prop :=
  IsShiftedResolventWalksOn hG Sb 𝔔 aw rM s 0 B δ F

/-- **A family of the resolvents is an expansion of the resolvents**: the expansion of
`IsShiftedResolventWalksOn` with the shift `0`, without the shift. -/
theorem IsResolventWalksOn.isExpansion' {aw rM : ℝ} {s : Set ℝ} {B : ℝ → ℝ} {δ : ℝ}
    {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
    {𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)} {F : DataParamFamily hD RW N} (h : IsResolventWalksOn hG Sb 𝔔 aw rM s B δ F) :
    ∀ x ∈ s, ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
      ∃ X, IsInverseOn (restrS S n Sb) (lieCData hG (oldSeq S n) : Set _)
      ((x : ℂ) • restrS S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) X ∧
      (F.eval x).IsExpansion Φ X := fun x hx Φ hΦ σ hσ ↦ by
  obtain ⟨X, hX, hexp⟩ := h.isExpansion x hx Φ hΦ σ hσ
  have hX0 : X - (0 : ℝ → ℂ) x • restrS S n Sb = X := by simp
  exact ⟨X, hX, hX0 ▸ hexp⟩

/-- **`lem:unit-second-entry`(iii), `thm:unit-lattice`(v)**: a family of the resolvents on
`[0, γ_r]` (`IsResolventWalksOn`) with the constants `(2C^U_{inv}, 0, δ_I)`: for `x ∈ [0, γ_r]`, a
family on `𝔔_{ΓX}` from data to data (`IsDataFamilyOn`), with `lem:second-entry`(i), continuous
in `x`, which at every quadruple on `T^{(0)}` admissible for `𝔔_{ΓX}` whose configuration is as
in `thm:walks` is an expansion of `(x + Γ_S(𝐔, 𝐉))^{-1}`, the operator `x + Γ_S(𝐔, 𝐉)` being
invertible on the data on `S` with values in `𝔤^c`. -/
abbrev IsResolventWalks (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (aw rM γr B δ : ℝ)
    (F : DataParamFamily hD RW N) : Prop :=
  IsResolventWalksOn hG Sb 𝔔 aw rM (Set.Icc 0 γr) (fun _ ↦ B) δ F

/-- **`lem:square-root-walks`**: a family on `𝔔_{ΓX}` from data to data with the constants
`(C_{1/2}, 0, δ_I/8)` (`IsDataFamilyOn`), with `lem:second-entry`(i), which at every quadruple on
`T^{(0)}` admissible for `𝔔_{ΓX}` whose configuration is as in `thm:walks` and at which
`Γ_S(𝐔, 𝐉)` is symmetric and positive definite on the data with values in `𝔤` is an expansion of
`Γ_S(𝐔, 𝐉)^{-1/2}`. -/
structure IsInvSqrtWalks (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (aw rM B δ : ℝ)
    (F : DataFamily hD RW N) : Prop extends IsDataFamilyOn hG Sb 𝔔 B δ F where
  /-- `lem:second-entry`(i). -/
  isPairFunction : F.IsPairFunction G 𝔔
  /-- The family is an expansion of `Γ_S(𝐔, 𝐉)^{-1/2}`. -/
  isExpansion : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
    IsSymmPosDefOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1)
        (GammaS hG S n Set.univ Φ.U Φ.J σ Sb) →
      ∃ X, IsInvSqrtOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1)
        (GammaS hG S n Set.univ Φ.U Φ.J σ Sb) X ∧ F.IsExpansion Φ X

/-- **`lem:logarithm-walks`**: a family on `𝔔_{ΓX}` from data to data with the constants
`(C_{log}, 0, δ_I/8)` (`IsDataFamilyOn`), with `lem:second-entry`(i), which at every quadruple on
`T^{(0)}` admissible for `𝔔_{ΓX}` whose configuration is as in `thm:walks` and at which
`Γ_S(𝐔, 𝐉)` is symmetric and positive definite on the data with values in `𝔤` is an expansion of
`log(Γ_S(𝐔, 𝐉)/γ_r)`. -/
structure IsLogWalks (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (aw rM γr B δ : ℝ)
    (F : DataFamily hD RW N) : Prop extends IsDataFamilyOn hG Sb 𝔔 B δ F where
  /-- `lem:second-entry`(i). -/
  isPairFunction : F.IsPairFunction G 𝔔
  /-- The family is an expansion of `log(Γ_S(𝐔, 𝐉)/γ_r)`. -/
  isExpansion : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
    IsSymmPosDefOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1)
        (GammaS hG S n Set.univ Φ.U Φ.J σ Sb) →
      ∃ X, IsLogOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1)
        ((γr⁻¹ : ℂ) • GammaS hG S n Set.univ Φ.U Φ.J σ Sb) X ∧ F.IsExpansion Φ X

namespace StepWalks

/-- **The constants of the walk families of a step** (Core): `(C_U, δ_U)` of
`lem:unit-form-walks`, `(C_I, δ_I)` of `lem:unit-second-entry` (the family of (ii) has the
constant `C_I γ`), the constant `C_inv` of the family of the resolvents (`2C^U_{inv}` in
`lem:unit-second-entry`(iii)), `C_{1/2}` of `lem:square-root-walks` and `C_{log}` of
`lem:logarithm-walks`. -/
structure Constants where
  /-- `C_U` (`lem:unit-form-walks`). -/
  CU : ℝ
  /-- `δ_U = θ_Γ/16` (`lem:unit-form-walks`). -/
  δU : ℝ
  /-- `C_I` (`lem:unit-second-entry`). -/
  CI : ℝ
  /-- `δ_I = 2^{-24} min{δ_D, θ_U}` (`lem:unit-second-entry`). -/
  δI : ℝ
  /-- The constant `2C^U_{inv}` of the resolvents (`lem:unit-second-entry`(iii)). -/
  Cinv : ℝ
  /-- `C_{1/2}` (`lem:square-root-walks`). -/
  Csqrt : ℝ
  /-- `C_{log}` (`lem:logarithm-walks`). -/
  Clog : ℝ

/-- **The properties of the walk families of a step** (Core, `lem:unit-form-walks`(i),
`lem:unit-second-entry`(ii),(iii), `lem:square-root-walks`, `lem:logarithm-walks`,
`thm:unit-lattice`(v)): for every set `S ⊆ 𝖻^*(𝒪)` of bonds, the families have the properties of
`IsUnitFormWalks`, `IsSecondEntryWalks`, `IsResolventWalks`, `IsInvSqrtWalks` and `IsLogWalks`,
with the radius `R_X`, the local domains `𝔔_Γ` and `𝔔_{ΓX}`, the number `a_w` of `thm:walks`, the
radius `rM` of upstream's coordinate settings, the number `γ_r`, the number `γ` of the local
domains and the constants `C`. -/
structure IsStepWalks (W : StepWalks hD RW N (Fin 4 × Site (nn (hS S) S.mT S.k n))) (RX : ℕ)
    (𝔔Γ 𝔔ΓX : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (aw rM γr γ : ℝ) (C : Constants) : Prop where
  /-- `lem:unit-form-walks`(i). -/
  form : ∀ Sb ⊆ bStarO S n, IsUnitFormWalks hG Sb RX 𝔔Γ aw rM C.CU C.δU (W.form Sb)
  /-- `lem:unit-second-entry`(ii). -/
  second : ∀ Sb ⊆ bStarO S n, IsSecondEntryWalks hG Sb 𝔔ΓX aw rM (C.CI * γ) C.δI (W.second Sb)
  /-- `lem:unit-second-entry`(iii), `thm:unit-lattice`(v). -/
  resolvent : ∀ Sb ⊆ bStarO S n,
    IsResolventWalks hG Sb 𝔔ΓX aw rM γr C.Cinv C.δI (W.resolvent Sb)
  /-- `lem:square-root-walks`. -/
  invSqrt : ∀ Sb ⊆ bStarO S n, IsInvSqrtWalks hG Sb 𝔔ΓX aw rM C.Csqrt (C.δI / 8) (W.invSqrt Sb)
  /-- `lem:logarithm-walks`. -/
  log : ∀ Sb ⊆ bStarO S n, IsLogWalks hG Sb 𝔔ΓX aw rM γr C.Clog (C.δI / 8) (W.log Sb)

end StepWalks

end CoreLean.WilsonLoop
