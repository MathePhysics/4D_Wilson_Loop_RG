module

public import CoreLean.WilsonLoop.Core.StepData
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.InverseOn
public import CoreLean.ConcretePairing

@[expose] public section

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
  `thm:unit-lattice`(v), `IsResolventWalks`);
* `invSqrt S`: `Γ_S(𝐔, 𝐉)^{-1/2}` (`lem:square-root-walks`, `IsInvSqrtWalks`);
* `log S`: `log(Γ_S(𝐔, 𝐉)/γ_r)` (`lem:logarithm-walks`, `IsLogWalks`).

The resolvents are one family in the parameter `x` (`ParamWalkTermFamily`), since the Core's
constants do not depend on `x` and its terms are continuous in `x`.  The covariance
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

Before the real version of `(form S).union (second S)` is a family on `𝔔_{ΓX}`, the users need:
`ConjInvariant` of `𝔔_{ΓX}` (`lem:real-walk-families`(i), upstream's unproved
`RealWalkFamiliesStatement`), and the transfer of a family to smaller local domains (the family
`form S` is on `𝔔_Γ`) and to a smaller rate (`δ_I ≤ δ_U/4`); these are owed.

**The predicates.**  Every family is a family of walk terms on its local domains with the Core's
constants, maps the data with values in `𝔤^c` to such data at the admissible quadruples (Core,
`def:unit-walks`(iii)), and is compressed by `1_S`: its outputs vanish off `S`, its inputs are read
on `S` (`IsDataFamilyOn`).  The families which read the second entry have `lem:second-entry`(i)
(`WalkTermFamily.IsPairFunction`).  The expansions (W4) hold at the quadruples on `T^{(0)}`
admissible for the local domains whose configuration is as in `thm:walks` (`IsWalkQuad`), at every
coordinate setting of the step there (`IsStepCoord`, with the new sequence `S` of the step as an
explicit argument; upstream's `Γ_S` is formed at such a setting).  A quadruple of `𝔔_{ΓX}` gives a
pair `(𝐔, 0)` of `𝔔_Γ` (`IsWalkQuad.pair_qGam_of_subset_qGam'`).  The existence of such a setting,
and
the bound `‖Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)‖₂ ≤ ½` of `lem:unit-second-entry`(ii) on the data with values in
`𝔤^c`, are facts about the step and not about the families; they are separate theorems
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
* `lem:walk-locality`, the naturality of the families under the grid maps of `def:grid-maps`,
  which are not formalised; and `lem:real-walk-families`(i), the conjugation invariance of `𝔔_{ΓX}`
  (upstream's `RealWalkFamiliesStatement`).
* No family is constructed from upstream: upstream's `unit_form_walks_T` proves
  `lem:unit-form-walks` on upstream's `walkSeq` with a family of the block inverse as an input, an
  existential with other hypotheses than the Core's; connecting the two is its own unit.

## Main definitions

* `CoreLean.WilsonLoop.IsWalkQuad`, `CoreLean.WilsonLoop.IsStepCoord`: the quadruples and the
  coordinate settings at which the expansions hold.
* `CoreLean.WilsonLoop.IsDataFamilyOn`, `IsUnitFormWalks`, `IsSecondEntryWalks`,
  `IsResolventWalks`, `IsInvSqrtWalks`, `IsLogWalks`: the properties of the families.
* `CoreLean.WilsonLoop.StepWalks`, `StepWalks.Constants`, `StepWalks.IsStepWalks`.

## Main statements

* `CoreLean.WilsonLoop.admissible_qGam_of_subset_qGam'`, `IsWalkQuad.pair_qGam_of_subset_qGam'`: a
  quadruple admissible for a family inside `𝔔'_Γ`, such as `𝔔_{ΓX}`, has its pair `(𝐔, 0)`
  admissible for `𝔔_Γ`.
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

/-! ### The local domains -/

section Domains

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))}

/-- **A quadruple admissible for a family inside `𝔔'_Γ` has its pair `(𝐔, 0)` admissible for
`𝔔_Γ`** (Core, proof of `lem:unit-second-entry`: `𝔔_{ΓX} ⊂ 𝔔_X`), if `R_W ∉ {0, R_X}`: the
domains of the pair agree with those of `𝔔'_Γ` except at the radius `R_W`, where `𝔔_Γ` contains
all pairs, and they read the configuration only.  The families `𝔔_{ΓX}` (upstream's `QGamX`, and
`QGamXT` on `□̃⁹`) are intersections with `𝔔'_Γ`. -/
theorem admissible_qGam_of_subset_qGam' (hD : GridDirichlet T hM hR ΩD) {G : GaugeGroup N}
    {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' : ℝ} (hRW₀ : RW ≠ 0)
    (hRWX : RW ≠ RX) {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r)
    {X : Set (Site (SequenceAverages.N0 T))} {Φ : Quad T N}
    (h : WalkFamilies.Admissible hD RW 𝔔 X Φ) :
    WalkFamilies.Admissible hD RW (QGam (hM := hM) (hR := hR) G ccube cE RX cGam) X
      ⟨Φ.U, 0, 0, 0⟩ := by
  intro q r hq hr hX
  have h₁ := h𝔔 q r (h q r hq hr hX)
  unfold QGam' at h₁
  split_ifs at h₁ with hc
  · obtain ⟨rfl, -⟩ := hc
    unfold QGam QY
    split_ifs <;> trivial
  · unfold QGam QY at h₁ ⊢
    split_ifs at h₁ ⊢ <;> exact h₁

end Domains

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
of `thm:walks` (upstream's `WalkConfig` on the torus). -/
def IsWalkQuad (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM)
    (hR := hR) (N := N)) (aw : ℝ) (Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N) :
    Prop :=
  WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ ∧
    WalkConfig G (retainedBaseReblock (oldSeq S n) mw hmw hC) Set.univ aw Φ.U

omit [NeZero N] in
variable {hD RW} in
/-- **A quadruple as in `thm:walks` admissible for a family inside `𝔔'_Γ` gives such a pair
`(𝐔, 0)` for `𝔔_Γ`** (`admissible_qGam_of_subset_qGam'`), if `R_W ∉ {0, R_X}`; with
`exists_isStepCoord`, there is a coordinate setting of the step at it. -/
theorem IsWalkQuad.pair_qGam_of_subset_qGam' {ccube cE : ℝ} {RX : ℕ} {cGam cGam' aw : ℝ}
    (hRW₀ : RW ≠ 0) (hRWX : RW ≠ RX)
    {𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)}
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r)
    {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N} (h : IsWalkQuad G hD RW 𝔔 aw Φ) :
    IsWalkQuad G hD RW (QGam (hM := hM) (hR := hR) G ccube cE RX cGam) aw ⟨Φ.U, 0, 0, 0⟩ :=
  ⟨admissible_qGam_of_subset_qGam' hD hRW₀ hRWX h𝔔 h.1, h.2⟩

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
  isPairFunction : F.IsPairFunction 𝔔
  /-- The family is an expansion of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)`. -/
  isExpansion : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
    F.IsExpansion Φ (GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb)

/-- **`lem:unit-second-entry`(iii), `thm:unit-lattice`(v)**: for `x ∈ [0, γ_r]`, a family on
`𝔔_{ΓX}` from data to data with the constants `(2C^U_{inv}, 0, δ_I)` (`IsDataFamilyOn`), with
`lem:second-entry`(i), continuous in `x`, which at every quadruple on `T^{(0)}` admissible for
`𝔔_{ΓX}` whose configuration is as in `thm:walks` is an expansion of `(x + Γ_S(𝐔, 𝐉))^{-1}`, the
operator `x + Γ_S(𝐔, 𝐉)` being invertible on the data on `S` with values in `𝔤^c`. -/
structure IsResolventWalks (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)) (aw rM γr B δ : ℝ)
    (F : DataParamFamily hD RW N) : Prop where
  /-- For `x ∈ [0, γ_r]`, a family with the constants `(2C^U_{inv}, 0, δ_I)`. -/
  isDataFamilyOn : ∀ x ∈ Set.Icc (0 : ℝ) γr, IsDataFamilyOn hG Sb 𝔔 B δ (F.eval x)
  /-- `lem:second-entry`(i). -/
  isPairFunction : ∀ x ∈ Set.Icc (0 : ℝ) γr, (F.eval x).IsPairFunction 𝔔
  /-- The terms are continuous in `x`. -/
  continuousOn : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) (Set.Icc 0 γr)
  /-- `x + Γ_S(𝐔, 𝐉)` is invertible on the data on `S` with values in `𝔤^c`, and the family is
  an expansion of its inverse. -/
  isExpansion : ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ →
    ∀ σ, IsStepCoord S n rM Φ.U σ →
      ∃ X, IsInverseOn (restrS S n Sb) (lieCData hG (oldSeq S n) : Set _)
      ((x : ℂ) • restrS S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) X ∧
      (F.eval x).IsExpansion Φ X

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
  isPairFunction : F.IsPairFunction 𝔔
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
  isPairFunction : F.IsPairFunction 𝔔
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
