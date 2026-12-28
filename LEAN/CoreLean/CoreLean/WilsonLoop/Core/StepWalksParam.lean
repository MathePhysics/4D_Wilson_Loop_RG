module

public import CoreLean.ConcretePairing
public import CoreLean.WilsonLoop.Core.StepWalks
public import CoreLean.WilsonLoop.Core.WalkPairFunction

/-!
# Families of walk terms on a set of parameters, and the quadruples whose entries are forms

`Core/StepWalks.lean` states the properties of the walk families of a step
(`lem:unit-form-walks`(i), `lem:unit-second-entry`(ii),(iii), `lem:square-root-walks`,
`lem:logarithm-walks`).  The family of the resolvents `(x + Γ_S(𝐔, 𝐉))^{-1}` there lives on
`[0, γ_r]` with a constant which does not depend on `x` (`IsResolventWalks`).  The proofs of
`lem:square-root-walks` and `lem:logarithm-walks` integrate such families over `x ∈ (0, ∞)`: on
`[γ_r, ∞)` ("Large `x`") the constants decrease like `x^{-1}` or, for the resolvents less
`x^{-1}1_S`, like `x^{-2}`, and the integrals converge only because of this decay.  This file
states the families on a set `s` of parameters with constants `B(x)` depending on `x`
(`IsDataParamFamilyOn`), the families of the shifted resolvents `(x + Γ_S(𝐔, 𝐉))^{-1} - c(x)1_S`
(`IsShiftedResolventWalksOn`) and of the resolvents (`IsResolventWalksOn`, the shift `0`), and
shows that `IsResolventWalks` is the case of `[0, γ_r]` with a constant
(`isResolventWalks_iff_isResolventWalksOn`).

It also names the conditions on the entries of a quadruple as in `thm:walks` (`IsFormQuad`: `K` is
a `2`-form and `ψ` has values in `𝔤^c`), with the projections of `IsWalkQuad`, and the trace
pairing as a scalar product on the data with values in `𝔤` (`isRealFormOn_lieData`).

## Main definitions

* `CoreLean.WilsonLoop.IsFormQuad`: the entries of a quadruple are forms.
* `CoreLean.WilsonLoop.IsDataParamFamilyOn`: a family depending on a parameter, on a set of
  parameters, with constants depending on the parameter.
* `CoreLean.WilsonLoop.IsShiftedResolventWalksOn`, `CoreLean.WilsonLoop.IsResolventWalksOn`: the
  families of the shifted resolvents and of the resolvents on a set of parameters.

## Main statements

* `IsWalkQuad.admissible`, `IsWalkQuad.walkConfig`, `IsWalkQuad.isFormQuad`, `IsWalkQuad.mk'`:
  a quadruple as in `thm:walks` through its three conditions.
* `isFormQuad_zero`: the quadruples of the pairs `(𝐔, p)` have forms as entries.
* `isRealFormOn_lieData`: the trace pairing is a scalar product on the data with values in `𝔤`.
* `IsResolventWalksOn.isExpansion'`: a family of the resolvents is an expansion of the resolvents.
* `isResolventWalks_iff_isResolventWalksOn`: the family of `lem:unit-second-entry`(iii) is the
  family of the resolvents on `[0, γ_r]` with a constant.

## References

* Core, `def:walk-expansion`, `def:regular-pairs`(v), `def:pair-setting`(S6),
  `lem:unit-second-entry`(iii), `thm:unit-lattice`(v), `lem:square-root-walks`,
  `lem:logarithm-walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap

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

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
  {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} {RW : ℕ}

/-! ### The quadruples as in `thm:walks` -/

section WalkQuad

variable {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)} {aw : ℝ}
  {Φ : Quad (walkSeq S n mw hmw hC) N}

omit [NeZero N]

/-- **A quadruple as in `thm:walks` from its three conditions**: admissible for `𝔔` on the torus,
with the configuration as in `thm:walks`, and with forms as entries. -/
theorem IsWalkQuad.mk' (h₁ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ)
    (h₂ : WalkConfig G (walkSeq S n mw hmw hC) ΩD aw Φ.U) (h₃ : IsFormQuad G Φ) :
    IsWalkQuad G hD RW 𝔔 aw Φ :=
  ⟨h₁, h₂, h₃.K_antisymm, h₃.ψ_mem⟩

/-- A quadruple as in `thm:walks` is admissible for `𝔔` on the torus. -/
theorem IsWalkQuad.admissible (h : IsWalkQuad G hD RW 𝔔 aw Φ) :
    WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ :=
  h.1

/-- The configuration of a quadruple as in `thm:walks` is as in `thm:walks`, with the number
`a_w`. -/
theorem IsWalkQuad.walkConfig (h : IsWalkQuad G hD RW 𝔔 aw Φ) :
    WalkConfig G (walkSeq S n mw hmw hC) ΩD aw Φ.U :=
  h.2.1

/-- The entries of a quadruple as in `thm:walks` are forms. -/
theorem IsWalkQuad.isFormQuad (h : IsWalkQuad G hD RW 𝔔 aw Φ) : IsFormQuad G Φ :=
  ⟨h.2.2.1, h.2.2.2⟩

end WalkQuad

/-! ### Families on a set of parameters -/

/-- **A family on the data on `S` depending on a parameter**, on a set `s` of parameters (Core, the
integrands of the proofs of `lem:square-root-walks` and `lem:logarithm-walks`): for `x ∈ s`, a
family on `𝔔` from data to data with the constants `(B(x), 0, δ)` (`IsDataFamilyOn`), with
`lem:second-entry`(i), whose terms are continuous in `x`.  These are the properties which pass to
the integrals over `x` (`IsDataParamFamilyOn.isDataFamilyOn_integral`). -/
structure IsDataParamFamilyOn (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)) (s : Set ℝ)
    (B : ℝ → ℝ) (δ : ℝ) (F : DataParamFamily hD RW N) : Prop where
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
    (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)) (aw rM : ℝ)
    (s : Set ℝ) (c : ℝ → ℂ) (B : ℝ → ℝ) (δ : ℝ) (F : DataParamFamily hD RW N) : Prop
    extends IsDataParamFamilyOn hG Sb 𝔔 s B δ F where
  /-- `x + Γ_S(𝐔, 𝐉)` is invertible on the data on `S` with values in `𝔤^c`, and the family is
  an expansion of its inverse less `c(x)1_S`. -/
  isExpansion : ∀ x ∈ s, ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ →
    ∀ σ, IsStepCoord S n rM Φ.U σ →
      ∃ X, IsInverseOn (restrS S n Sb) (lieCData hG (oldSeq S n) : Set _)
      ((x : ℂ) • restrS S n Sb + GammaS hG S n ΩD Φ.U Φ.J σ Sb) X ∧
      (F.eval x).IsExpansion Φ (X - c x • restrS S n Sb)

/-- **A family of the resolvents on a set `s` of parameters** (Core, `lem:unit-second-entry`(iii),
`thm:unit-lattice`(v) for `s = [0, γ_r]`, and the proof of `lem:square-root-walks`, "Large `x`",
for `s = [γ_r, ∞)`): the shifted resolvents (`IsShiftedResolventWalksOn`) with the shift `0`, an
expansion of `(x + Γ_S(𝐔, 𝐉))^{-1}` (`IsResolventWalksOn.isExpansion'`). -/
abbrev IsResolventWalksOn (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)) (aw rM : ℝ)
    (s : Set ℝ) (B : ℝ → ℝ) (δ : ℝ) (F : DataParamFamily hD RW N) : Prop :=
  IsShiftedResolventWalksOn hG Sb 𝔔 aw rM s 0 B δ F

variable {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
  {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)} {aw rM : ℝ}
  {F : DataParamFamily hD RW N}

/-- **A family of the resolvents is an expansion of the resolvents**: the expansion of
`IsShiftedResolventWalksOn` with the shift `0`, without the shift. -/
theorem IsResolventWalksOn.isExpansion' {s : Set ℝ} {B : ℝ → ℝ} {δ : ℝ}
    (h : IsResolventWalksOn hG Sb 𝔔 aw rM s B δ F) :
    ∀ x ∈ s, ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ → ∀ σ, IsStepCoord S n rM Φ.U σ →
      ∃ X, IsInverseOn (restrS S n Sb) (lieCData hG (oldSeq S n) : Set _)
      ((x : ℂ) • restrS S n Sb + GammaS hG S n ΩD Φ.U Φ.J σ Sb) X ∧
      (F.eval x).IsExpansion Φ X := fun x hx Φ hΦ σ hσ ↦ by
  obtain ⟨X, hX, hexp⟩ := h.isExpansion x hx Φ hΦ σ hσ
  have hX0 : X - (0 : ℝ → ℂ) x • restrS S n Sb = X := by simp
  exact ⟨X, hX, hX0 ▸ hexp⟩

/-- **The family of `lem:unit-second-entry`(iii) is the family of the resolvents on `[0, γ_r]`
with a constant**: `IsResolventWalks` with the constant `B` is `IsResolventWalksOn` on
`[0, γ_r]` with the constant function `B`. -/
theorem isResolventWalks_iff_isResolventWalksOn {γr B δ : ℝ} :
    IsResolventWalks hG Sb 𝔔 aw rM γr B δ F ↔
      IsResolventWalksOn hG Sb 𝔔 aw rM (Set.Icc 0 γr) (fun _ ↦ B) δ F := by
  constructor
  · intro h
    refine ⟨⟨h.isDataFamilyOn, h.isPairFunction, h.continuousOn⟩, fun x hx Φ hΦ σ hσ ↦ ?_⟩
    obtain ⟨X, hX, hexp⟩ := h.isExpansion x hx Φ hΦ σ hσ
    have hX0 : X - (0 : ℝ → ℂ) x • restrS S n Sb = X := by simp
    exact ⟨X, hX, hX0.symm ▸ hexp⟩
  · intro h
    exact ⟨h.isDataFamilyOn, h.isPairFunction, h.continuousOn, h.isExpansion'⟩

end CoreLean.WilsonLoop
