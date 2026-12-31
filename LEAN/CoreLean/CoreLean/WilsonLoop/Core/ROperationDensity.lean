module

public import CoreLean.WilsonLoop.Core.RDecomposition
public import CoreLean.WilsonLoop.Core.ROperation
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Sum

/-!
# The operation `𝐑ϱ` on a density

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(iv))
maps a density `ϱ = ∑_t τ_t` of the order `n` to

`𝐑ϱ = ∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`,

the sum over the terms `τ_t` and the sets `𝒳` of small and old components of their labels, of the
product of the operations `𝐑_X` of the components (`Label.rComponentsProd`, `Core/ROperation.lean`)
applied to the terms `τ_{t,𝒳}` of `lem:r-decomposition` (`CoreTerm.rDecompositionTerm`).  Each
`𝐑_X` splits a term into its part of the first class and its part of the second class, so the
product splits `τ_{t,𝒳}` into parts indexed by the sets `𝒳₁ ⊆ 𝒳` of the components of the first
class (`Label.rComponentsTerm`); the pairs `𝒳₁ ⊆ 𝒳` are the choices `Label.RChoice` which treat
small and old components (`Label.RChoice.TreatsSmallOld`).  This file forms `𝐑ϱ` as an expansion
into labelled terms, one for each term `τ_t` and each such choice, with the new label of the
choice (`Label.rLabel`, the text after `lem:r-integrals`).

## Main definitions

* `Label.SmallOldChoice`: the choices of an operation which may treat the small and old
  components of a set `S`; a finite type, equivalent to the pairs
  `𝒳₁ ⊆ 𝒳` of subsets of `S` (`Label.SmallOldChoice.equivSigma`); `Label.SmallOldChoice.ofSubset`:
  the choice of such a pair.
* `CoreTerm.rOperationTerm`: the part `(𝒳, 𝒳₁)` of `𝐑` on a term `τ_t`, a labelled term.
* `CoreTerm.rOperationMeasure`: `∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`, the operation on one term.
* `Density.rOperation`: the expansion `𝐑ϱ` (`def:r-operation`(iv)).
* `CoreTerm.BoxNormaliserNeZero`: the hypothesis "`𝒩^r_X > 0` wherever `Π_X` does not vanish" of
  `lem:r-integrals` in one component, `CoreTerm.BoxNormalisersNeZero` in all of them;
  `CoreTerm.IsRIntegralsSetting`: the hypotheses of `lem:r-integrals` and `lem:r-decomposition` on
  a term.

## Main statements

* `Label.sum_smallOldChoice`: a sum over these choices is the sum over the subsets `𝒳` of `S`
  and the subsets `𝒳₁ ⊆ 𝒳`.
* `CoreTerm.sum_toMeasure_rOperationTerm`: the measures of the parts of `𝐑` on a term sum to
  `∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`.
* `Density.toMeasure_rOperation`: the measure of `𝐑ϱ` is the Core's
  `∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}` (for a positive density; in general the identity of the
  measures of the parts `(Re F)⁺`).
* **`lem:r-integrals`**: `eq:r-integrals` at `τ_{t,𝒳}`,
  `CoreTerm.sum_complexIntegral_rComponentsTerm_rDecompositionTerm` (complex form) and
  `CoreTerm.integral_rComponentsProd_rDecompositionTerm` (on measures, for a positive term);
  `Density.isPositive_rOperation`: `𝐑ϱ` is positive for a positive density;
  `Density.toMeasure_rOperation_apply_univ`: it has the total mass of `ϱ`
  (`CoreTerm.rOperationMeasure_apply_univ` at each term).  For complex measures, at a term:
  `CoreTerm.sum_complexIntegral_rOperationTerm`, `∑_ρ ∫ f d𝐓[part ρ] = ∫ f d𝐓[τ_t]` for the test
  functions of all the small and old components, and its case `f = 1`,
  `CoreTerm.sum_complexMeasure_univ_rOperationTerm`.

## Implementation notes

* **The isometries are parameters**: one signed permutation `r i X` of the axes for every term `i`
  and every small and old component `X` of its label (ledger #626), with which `φ_Λ` is formed in
  the factors `Π^Θ_X` and `P_X` of `τ_{t,𝒳}` and the measures `ν^{r X}_X`, `ν̄^{r X}_X` of `𝐑_X`
  (`def:r-operation`: "use it in all factors of `X`, including `χ'`, `G_{r_X}` and both measures").
  The mean of the operation over the isometries, the Core's `𝔼_r`, is `Density.rOperationMean`
  (`Core/ROperationMean.lean`).  The number `s` of the critical set is a parameter as well.
* **The terms of `𝐑ϱ` are labelled terms** (`DensityTerm`), with the new label of the Core.  The
  state, the action, the formation and the history of the new terms, which make `𝐑ϱ` a density
  of `CoreTerm`s, are `thm:r-operation`(i) and are not formed here (ledger #79, #626).
* **The coordinates of the stages.**  In a component of `𝒳` the Core writes the field of the label
  in the coordinates of the stages (`def:r-operation`(ii), `lem:stage-coordinates`); the terms here
  keep the coordinates of `τ_t` (ledger #806).  The measures are the same.
* **The hypotheses.**  The Core's hypothesis "`𝒩^r_X > 0` wherever `Π_X` does not vanish" is
  asked at almost every field of the carrier of `τ_t`, at the isometry of the component
  (`CoreTerm.BoxNormaliserNeZero`; the Core's form gives it, `BoxNormaliserNeZero.of_forall`); on
  the carrier of `τ_{t,𝒳}` it gives the hypothesis of the statements on terms
  (`CoreTerm.BoxNormaliserNeZero.aeOnSupport_rDecompositionTerm`).  The test functions of
  `eq:r-integrals` are `Label.IsRIntegralsTest`.  The total mass needs `lem:r-decomposition`, with
  its hypotheses, and the integrability of the densities; they are bundled with it in
  `CoreTerm.IsRIntegralsSetting`.  The positivity needs no hypothesis.
* **The condition `27 < L R_n`** of the new label follows from the standing `L ≥ 28` of the
  operation (`CubeSystem.lt_L_mul_R_of_le_L`).

## References

* Core, `def:r-operation`, `lem:r-decomposition`, `lem:r-integrals`, `eq:r-integrals`, the new
  label after `lem:r-integrals`, `thm:r-operation`.
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The choices which treat small and old components -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)

/-- **A choice of an operation which treats small and old components** (Core, `def:r-operation`(iv)
and the new label after `lem:r-integrals`), for an operation which may treat the components of a set
`S` (in the Core the small and old components with the condition (iv) of
`def:treated-components`): a choice `Label.RChoice` for this set (`RChoice.treatable`) whose treated
components are small and old (`RChoice.TreatsSmallOld`), that is a set `𝒳 ⊆ S` of small and old
components and its subset `𝒳₁` of the components of the first class (`SmallOldChoice.equivSigma`).
The set `S` is fixed, so a pair `𝒳₁ ⊆ 𝒳` belongs to one choice (`SmallOldChoice.ext`). -/
structure SmallOldChoice (S : Finset (Finset (C.pi n ℓ.ord_le).Idx)) where
  /-- The choice. -/
  choice : ℓ.RChoice
  /-- Its treated components are small and old. -/
  treatsSmallOld : choice.TreatsSmallOld P
  /-- It is a choice of the operation which may treat the components of `S`. -/
  treatable_eq : choice.treatable = S

namespace SmallOldChoice

variable {ℓ P} {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **A choice is determined by its treated components and its components of the first class.** -/
@[ext]
theorem ext {ρ ρ' : ℓ.SmallOldChoice P S} (h : ρ.choice.treated = ρ'.choice.treated)
    (h₁ : ρ.choice.first = ρ'.choice.first) : ρ = ρ' := by
  obtain ⟨ρ, _, hρ⟩ := ρ
  obtain ⟨ρ', _, hρ'⟩ := ρ'
  obtain rfl : ρ = ρ' := RChoice.ext (hρ.trans hρ'.symm) h h₁
  rfl

/-- The treated components are among those which the operation may treat. -/
theorem treated_subset (ρ : ℓ.SmallOldChoice P S) : ρ.choice.treated ⊆ S :=
  ρ.choice.subset_treatable.trans ρ.treatable_eq.subset

/-- **The choice which treats the components of `𝒳 ⊆ S`, of which those of `𝒳₁ ⊆ 𝒳` are of the
first class** (Core, `def:r-operation`(iv)), for an operation which may treat small and old
components `S`. -/
def ofSubset (hS : S ⊆ ℓ.smallOldComponents P) {𝒳 𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : 𝒳 ⊆ S) (h₁ : 𝒳₁ ⊆ 𝒳) : ℓ.SmallOldChoice P S where
  choice := .ofSmallOld P S 𝒳 𝒳₁ (fun _ hX ↦ mem_smallOldComponents.1 (hS (h𝒳 hX))) h𝒳 h₁
  treatsSmallOld := RChoice.treatsSmallOld_ofSmallOld P _ _ _ _ _ _
  treatable_eq := rfl

section ofSubset

variable {hS : S ⊆ ℓ.smallOldComponents P} {𝒳 𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : 𝒳 ⊆ S} {h₁ : 𝒳₁ ⊆ 𝒳}

@[simp]
theorem treated_ofSubset : (ofSubset hS h𝒳 h₁).choice.treated = 𝒳 :=
  rfl

@[simp]
theorem first_ofSubset : (ofSubset hS h𝒳 h₁).choice.first = 𝒳₁ :=
  rfl

end ofSubset

/-- **The choices of an operation which may treat the small and old components of `S` are the pairs
`𝒳₁ ⊆ 𝒳` of subsets of `S`** (Core, `def:r-operation`(iv)). -/
@[simps]
def equivSigma (hS : S ⊆ ℓ.smallOldComponents P) :
    ℓ.SmallOldChoice P S ≃ S.powerset.sigma fun 𝒳 ↦ 𝒳.powerset where
  toFun ρ := ⟨⟨ρ.choice.treated, ρ.choice.first⟩,
    mem_sigma.2 ⟨mem_powerset.2 ρ.treated_subset, mem_powerset.2 ρ.choice.first_subset⟩⟩
  invFun p := ofSubset hS (mem_powerset.1 (mem_sigma.1 p.2).1) (mem_powerset.1 (mem_sigma.1 p.2).2)
  left_inv _ := SmallOldChoice.ext rfl rfl
  right_inv _ := rfl

/-- The choices which treat small and old components form a finite type. -/
instance : Fintype (ℓ.SmallOldChoice P S) :=
  Fintype.ofInjective (fun ρ ↦ (ρ.choice.treated, ρ.choice.first)) fun _ _ h ↦
    SmallOldChoice.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

end SmallOldChoice

variable {ℓ P} in
/-- **A sum over the choices of an operation which may treat the small and old components of `S`**,
of a function of the treated components and of the components of the first class, is the sum over
the subsets `𝒳` of `S` and over the subsets `𝒳₁ ⊆ 𝒳`. -/
theorem sum_smallOldChoice {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (hS : S ⊆ ℓ.smallOldComponents P) {M : Type*} [AddCommMonoid M]
    (g : Finset (Finset (C.pi n ℓ.ord_le).Idx) → Finset (Finset (C.pi n ℓ.ord_le).Idx) → M) :
    ∑ ρ : ℓ.SmallOldChoice P S, g ρ.choice.treated ρ.choice.first =
      ∑ 𝒳 ∈ S.powerset, ∑ 𝒳₁ ∈ 𝒳.powerset, g 𝒳 𝒳₁ := by
  rw [sum_sigma', ← sum_coe_sort (S.powerset.sigma fun 𝒳 ↦ 𝒳.powerset) fun p ↦ g p.1 p.2]
  exact Fintype.sum_equiv (SmallOldChoice.equivSigma hS)
    (fun ρ ↦ g ρ.choice.treated ρ.choice.first) (fun p ↦ g p.1.1 p.1.2) fun _ ↦ rfl

end Label

/-! ### The parts of the operation on a term -/

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)
  (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **The part `(𝒳, 𝒳₁)` of the operation `𝐑` on a term `τ_t`** (Core, `def:r-operation`(iv)
and the new label after `lem:r-integrals`), for a choice `ρ` with the treated components `𝒳` and
the components `𝒳₁ ⊆ 𝒳` of the first class: the part of `Π_{X ∈ 𝒳} 𝐑_X` applied to `τ_{t,𝒳}` in
which the components of `𝒳₁` are of the first class and the others of the second
(`Label.rComponentsTerm`, for the order `𝒳.toList`), with the new label `Label.rLabel ρ`.  The
isometries `r` and the number `s` are those of the factors of `τ_{t,𝒳}`.  It is meant for the
choices which treat small and old components (`Label.SmallOldChoice`); at the other choices its
value is junk.  The state, the action, the formation and the history of the new term are
`thm:r-operation`(i), not formed here. -/
def rOperationTerm (ρ : t.label.RChoice) : DensityTerm C G n where
  toExpansionTerm := t.label.rComponentsTerm P 𝔫 r s ρ.treated.toList ρ.first
    (t.rDecompositionTerm P hL 𝔫 r s ρ.treatable ρ.treated).toExpansionTerm
  label := Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

@[simp]
theorem toExpansionTerm_rOperationTerm (ρ : t.label.RChoice) :
    (t.rOperationTerm P hL 𝔫 r s ρ).toExpansionTerm =
      t.label.rComponentsTerm P 𝔫 r s ρ.treated.toList ρ.first
        (t.rDecompositionTerm P hL 𝔫 r s ρ.treatable ρ.treated).toExpansionTerm :=
  rfl

@[simp]
theorem label_rOperationTerm (ρ : t.label.RChoice) :
    (t.rOperationTerm P hL 𝔫 r s ρ).label = Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n) :=
  rfl

/-- **The part of a choice of the operation which may treat the components of `S`** is formed from
the term `τ_{t,𝒳}` of this set. -/
theorem toExpansionTerm_rOperationTerm_choice {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (ρ : t.label.SmallOldChoice P.toOperationParams S) :
    (t.rOperationTerm P hL 𝔫 r s ρ.choice).toExpansionTerm =
      t.label.rComponentsTerm P 𝔫 r s ρ.choice.treated.toList ρ.choice.first
        (t.rDecompositionTerm P hL 𝔫 r s S ρ.choice.treated).toExpansionTerm := by
  rw [toExpansionTerm_rOperationTerm, ρ.treatable_eq]

variable {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (hS : S ⊆ t.smallOldComponents P)

include hS in
/-- **A sum over the parts of `𝐑` on a term** of a function `Φ` of the parts is the sum over the
subsets `𝒳` of `S` and the subsets `𝒳₁ ⊆ 𝒳` (`Label.sum_smallOldChoice`). -/
theorem sum_rOperationTerm {M : Type*} [AddCommMonoid M]
    (Φ : ExpansionTerm (GField G (C.cellNum n)) → M) :
    ∑ ρ : t.label.SmallOldChoice P.toOperationParams S,
      Φ (t.rOperationTerm P hL 𝔫 r s ρ.choice).toExpansionTerm =
      ∑ 𝒳 ∈ S.powerset, ∑ 𝒳₁ ∈ 𝒳.powerset, Φ (t.label.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁
        (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).toExpansionTerm) := by
  simp only [toExpansionTerm_rOperationTerm_choice]
  exact Label.sum_smallOldChoice hS fun 𝒳 𝒳₁ ↦ Φ (t.label.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁
    (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).toExpansionTerm)

/-- **The operation `𝐑` on one term** (Core, `def:r-operation`(iv)):
`∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`, the sum over the subsets `𝒳` of the set `S` of the small and old
components of the label of `τ_t` which the operation may treat (in the Core, those with the
condition (iv) of `def:treated-components`), of the product of the operations of the components
(`Label.rComponentsProd`) applied to the measure of `τ_{t,𝒳}`. -/
def rOperationMeasure : Measure (GField G (C.cellNum n)) :=
  ∑ 𝒳 : S.powerset, t.label.rComponentsProd P 𝔫 r s 𝒳.1
    (fun _ hX ↦ Label.mem_smallOldComponents.1 (hS (mem_powerset.1 𝒳.2 hX)))
    (t.rDecompositionTerm P hL 𝔫 r s S 𝒳.1).toMeasure

/-- **The measures of the parts of `𝐑` on a term sum to `∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`** (Core,
`def:r-operation`(iv)): `Label.sum_toMeasure_rComponentsTerm_toList` for each `𝒳`. -/
theorem sum_toMeasure_rOperationTerm :
    ∑ ρ : t.label.SmallOldChoice P.toOperationParams S,
      (t.rOperationTerm P hL 𝔫 r s ρ.choice).toMeasure = t.rOperationMeasure P hL 𝔫 r s hS := by
  rw [t.sum_rOperationTerm P hL 𝔫 r s hS fun τ ↦ τ.toMeasure, rOperationMeasure,
    ← sum_coe_sort S.powerset]
  exact sum_congr rfl fun 𝒳 _ ↦ Label.sum_toMeasure_rComponentsTerm_toList _ _ _

/-! ### The hypotheses of `lem:r-integrals` -/

/-- **The hypothesis of `lem:r-integrals` in one component** (Core): "`𝒩^r_X > 0` wherever `Π_X`
does not vanish", on the carrier of `τ_t`, at the orientation `r` of the component: at almost every
field of the term at which its density and `Π_X` (formed with the isometry `R` and the number `s`,
`operationTestFactor`) do not vanish, the normalisation `𝒩^R_X` of the box (`Label.boxNormaliser`)
at the block field, at the same isometry, is nonzero.
* `𝒩^R_X` takes values in `[0, ∞]`, so `≠ 0` is the Core's `> 0`.
* The isometry of `Π_X` and of the measures of the box is the same: the Core uses the orientation
  `r_X` in all the factors of `X` and in both measures (`def:r-operation`).
* The Core asks it at every field at which `Π_X` does not vanish (`BoxNormaliserNeZero.of_forall`);
  almost every field of the carrier of `τ_t` suffices. -/
def BoxNormaliserNeZero (X : Finset (C.pi n t.label.ord_le).Idx) (R : SignedPerm (Fin 4))
    (s : ℝ) : Prop :=
  ∀ᵐ x ∂t.measure, t.integrand x ≠ 0 → t.operationTestFactor P hL 𝔫 X R s x ≠ 0 →
    t.label.boxNormaliser P X 𝔫 R s (t.toBlock x) ≠ 0

variable {t P hL 𝔫} in
/-- **The Core's form of the hypothesis of `lem:r-integrals` in one component**: `𝒩^R_X ≠ 0` at
every field at which `Π_X`, at the same isometry `R`, does not vanish. -/
theorem BoxNormaliserNeZero.of_forall {X : Finset (C.pi n t.label.ord_le).Idx}
    {R : SignedPerm (Fin 4)} {s : ℝ}
    (h : ∀ x, t.operationTestFactor P hL 𝔫 X R s x ≠ 0 →
      t.label.boxNormaliser P X 𝔫 R s (t.toBlock x) ≠ 0) :
    t.BoxNormaliserNeZero P hL 𝔫 X R s :=
  Filter.Eventually.of_forall fun x _ ↦ h x

/-- **The hypothesis of `lem:r-integrals` on a term** (Core): `BoxNormaliserNeZero` in every small
and old component `X ∈ S` of the label, with its isometry `r X`. -/
def BoxNormalisersNeZero (S : Finset (Finset (C.pi n t.label.ord_le).Idx)) : Prop :=
  ∀ X ∈ S, t.label.IsSmallOld P.toOperationParams X → t.BoxNormaliserNeZero P hL 𝔫 X (r X) s

variable {t P hL 𝔫 r s} in
/-- **The hypothesis of `lem:r-integrals` gives `𝒩^{r_X}_X ≠ 0` on the carrier of `τ_{t,𝒳}`** for
`X ∈ 𝒳`: the density of `τ_{t,𝒳}` is that of `τ_t` times a factor which vanishes where `Π_X` does
(`operationTestFactor_ne_zero_of_integrand_rDecompositionTerm_ne_zero`), under the hypotheses
`IsBoxMeasurable` of the box of `X`. -/
theorem BoxNormaliserNeZero.aeOnSupport_rDecompositionTerm
    {X : Finset (C.pi n t.label.ord_le).Idx} (hN : t.BoxNormaliserNeZero P hL 𝔫 X (r X) s)
    {S 𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)} (hX𝒳 : X ∈ 𝒳)
    (hB : t.label.IsBoxMeasurable P X 𝔫 (r X) s) :
    (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).AEOnSupport fun V ↦
      t.label.boxNormaliser P X 𝔫 (r X) s V ≠ 0 :=
  hN.mono fun x hx h0 ↦
    hx (left_ne_zero_of_mul (t.integrand_rDecompositionTerm P hL 𝔫 r s S 𝒳 x ▸ h0))
    (t.operationTestFactor_ne_zero_of_integrand_rDecompositionTerm_ne_zero P hL 𝔫 hX𝒳 hB h0)

/-- **The hypotheses of `lem:r-integrals` on a term** (Core), for an operation on the small and old
components in `S`, with those of `lem:r-decomposition`
which the total mass needs.  The total mass (`sum_mass_rOperationTerm`,
`sum_complexIntegral_rOperationTerm`) needs all of them.  `eq:r-integrals`
(`sum_complexIntegral_rComponentsTerm_rDecompositionTerm`) needs only the measurability of the
boxes (`IsBoxMeasurable` and `IsBoxWeightMeasurable`), `integrable` and `BoxNormaliserNeZero` in the
components of `𝒳`, and is stated with these. -/
structure IsRIntegralsSetting [NeZero N] (t : CoreTerm C G n) (P : ROperationParams)
    (S : Finset (Finset (C.pi n t.label.ord_le).Idx)) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s B₃ : ℝ) : Prop where
  /-- The hypotheses of `lem:r-decomposition` in every component of `S`
  (`Label.IsRDecompositionSetting`, ledger #826) combine the uniqueness and covariance hypotheses
  on the stages (#817) with measurability of the box factor (#629). -/
  rDecompositionSetting : t.label.IsRDecompositionSetting P S hL 𝔫 r s B₃
  /-- `lem:stage-invariance`(ii) for the groups of every component of `S`, assumed (ledger
  #477). -/
  isStagesGaugeInvariant : t.IsStagesGaugeInvariant P S
  /-- The measures of the boxes, at the orientations `r`, are Borel in the field (ledger #669). -/
  isBoxWeightMeasurable :
    ∀ X ∈ S, t.label.IsSmallOld P.toOperationParams X →
      t.label.IsBoxWeightMeasurable P X 𝔫 (r X) s
  /-- The density is integrable, the terms of the Core being finite measures (ledger #825). -/
  integrable : Integrable t.integrand t.measure
  /-- The hypothesis of `lem:r-integrals`, "`𝒩^r_X > 0` wherever `Π_X` does not vanish"
  (`BoxNormalisersNeZero`, ledger #818). -/
  boxNormalisersNeZero : t.BoxNormalisersNeZero P hL 𝔫 r s S

/-! ### `lem:r-integrals` on a term -/

variable [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`eq:r-integrals`** (Core, `lem:r-integrals`, in the complex form): for every set `𝒳` of small
and old components of the label of `τ_t` and every test function `f` of `eq:r-integrals` for `𝒳`
(`Label.IsRIntegralsTest`: bounded, strongly measurable, not reading the field on the bonds with an
end in a box `Λ_X`, `X ∈ 𝒳`), the parts of `Π_{X ∈ 𝒳} 𝐑_X τ_{t,𝒳}` (the terms `rOperationTerm`
with the treated components `𝒳`) integrate `f` to `∫ f dτ_{t,𝒳}`, under the hypothesis
`BoxNormaliserNeZero` of `lem:r-integrals` in the components of `𝒳` and the measurability of the
boxes. -/
theorem sum_complexIntegral_rComponentsTerm_rDecompositionTerm
    {S 𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (hX : ∀ X ∈ 𝒳, t.label.IsSmallOld P.toOperationParams X)
    (hB : ∀ X ∈ 𝒳, t.label.IsBoxMeasurable P X 𝔫 (r X) s)
    (H : ∀ X ∈ 𝒳, t.label.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (hN : ∀ X ∈ 𝒳, t.BoxNormaliserNeZero P hL 𝔫 X (r X) s)
    (hF : Integrable t.integrand t.measure) {f : GField G (C.cellNum n) → E}
    (hf : t.label.IsRIntegralsTest P 𝒳 f) :
    ∑ 𝒳₁ ∈ 𝒳.powerset, (t.label.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁
      (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).toExpansionTerm).complexIntegral f =
      (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).complexIntegral f :=
  Label.sum_complexIntegral_rComponentsTerm_toList _ 𝒳 hX H
    (fun X hX𝒳 ↦ (hN X hX𝒳).aeOnSupport_rDecompositionTerm hX𝒳 (hB X hX𝒳))
    (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s S 𝒳 hF) hf

/-- **`eq:r-integrals`** (Core, `lem:r-integrals`, in its form on measures), for a positive term:
`∫ f d(Π_{X ∈ 𝒳} 𝐑_X τ_{t,𝒳}) = ∫ f dτ_{t,𝒳}` for every set `𝒳` of small and old components and
every test function `f` of `eq:r-integrals` for `𝒳` (`Label.IsRIntegralsTest`), under the
hypothesis `BoxNormaliserNeZero` of `lem:r-integrals` in the components of `𝒳` and the
measurability of the boxes. -/
theorem integral_rComponentsProd_rDecompositionTerm (ht : t.IsPositive)
    {S 𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (hX : ∀ X ∈ 𝒳, t.label.IsSmallOld P.toOperationParams X)
    (hB : ∀ X ∈ 𝒳, t.label.IsBoxMeasurable P X 𝔫 (r X) s)
    (H : ∀ X ∈ 𝒳, t.label.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (hN : ∀ X ∈ 𝒳, t.BoxNormaliserNeZero P hL 𝔫 X (r X) s)
    (hF : Integrable t.integrand t.measure) {f : GField G (C.cellNum n) → E}
    (hf : t.label.IsRIntegralsTest P 𝒳 f) :
    ∫ V, f V ∂t.label.rComponentsProd P 𝔫 r s 𝒳 hX (t.rDecompositionTerm P hL 𝔫 r s S 𝒳).toMeasure =
      ∫ V, f V ∂(t.rDecompositionTerm P hL 𝔫 r s S 𝒳).toMeasure :=
  Label.integral_rComponentsProd_toMeasure 𝒳 hX
    (t.isPositive_rDecompositionTerm P hL 𝔫 r s S 𝒳 ht) H
    (fun X hX𝒳 ↦ (hN X hX𝒳).aeOnSupport_rDecompositionTerm hX𝒳 (hB X hX𝒳))
    (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s S 𝒳 hF) hf

/-- **The parts of `𝐑` on a term integrate every test function of all the components which it may
treat to its integral against `τ_t`** (Core, `lem:r-integrals`, for complex measures):
`∑_ρ ∫ f d𝐓[part ρ] = ∫ f d𝐓[τ_t]` for every bounded strongly measurable `f` which does not read the
field on the bonds with an end in a box `Λ_X` of a component of `S`, the set of the small and old
components which the operation may treat (in the Core, those with the condition (iv) of
`def:treated-components`): `eq:r-integrals` for each `𝒳`, then `lem:r-decomposition`
(`sum_complexIntegral_rDecompositionTerm`). The case `f = 1` is the total mass
(`sum_complexMeasure_univ_rOperationTerm`). -/
theorem sum_complexIntegral_rOperationTerm [ConnectedSpace G.carrier] {B₃ : ℝ}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (h : t.IsRIntegralsSetting P S hL 𝔫 r s B₃)
    (hS : S ⊆ t.smallOldComponents P)
    {f : GField G (C.cellNum n) → E} (hf : t.label.IsRIntegralsTest P S f) :
    ∑ ρ : t.label.SmallOldChoice P.toOperationParams S,
      (t.rOperationTerm P hL 𝔫 r s ρ.choice).complexIntegral f = t.complexIntegral f := by
  refine (t.sum_rOperationTerm P hL 𝔫 r s hS fun τ ↦ τ.complexIntegral f).trans ?_
  obtain ⟨c, hfc⟩ := hf.bounded
  rw [← t.sum_complexIntegral_rDecompositionTerm P hL 𝔫 r s h.rDecompositionSetting
    h.isStagesGaugeInvariant hS
    (t.integrable_smul_comp_toBlock h.integrable hf.stronglyMeasurable hfc)]
  refine sum_congr rfl fun 𝒳 h𝒳 ↦ ?_
  have hX𝒳S := mem_powerset.1 h𝒳
  have hX (X) (hX𝒳 : X ∈ 𝒳) := Label.mem_smallOldComponents.1 (hS (hX𝒳S hX𝒳))
  exact t.sum_complexIntegral_rComponentsTerm_rDecompositionTerm P hL 𝔫 r s hX
    (fun X hX𝒳 ↦ (h.rDecompositionSetting X (hX𝒳S hX𝒳) (hX X hX𝒳)).isBoxMeasurable)
    (fun X hX𝒳 ↦ h.isBoxWeightMeasurable X (hX𝒳S hX𝒳) (hX X hX𝒳))
    (fun X hX𝒳 ↦ h.boxNormalisersNeZero X (hX𝒳S hX𝒳) (hX X hX𝒳)) h.integrable
    (hf.mono (mem_powerset.1 h𝒳))

/-- **The parts of `𝐑` on a term have its total mass, for complex measures** (Core,
`lem:r-integrals`, the total mass, at one term; "the lemmata below hold for [complex measures]"):
`∑_ρ 𝐓[part ρ](V_n) = 𝐓[τ_t](V_n)`, `sum_complexIntegral_rOperationTerm` at `f = 1`. -/
theorem sum_complexMeasure_univ_rOperationTerm [ConnectedSpace G.carrier] {B₃ : ℝ}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (h : t.IsRIntegralsSetting P S hL 𝔫 r s B₃)
    (hS : S ⊆ t.smallOldComponents P) :
    ∑ ρ : t.label.SmallOldChoice P.toOperationParams S,
      (t.rOperationTerm P hL 𝔫 r s ρ.choice).complexMeasure Set.univ =
      t.complexMeasure Set.univ := by
  rw [← t.complexIntegral_indicator h.integrable MeasurableSet.univ,
    sum_congr rfl fun ρ _ ↦ ((t.rOperationTerm P hL 𝔫 r s ρ.choice).complexIntegral_indicator
      (Label.integrable_integrand_rComponentsTerm _
        (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s _ _ h.integrable))
      MeasurableSet.univ).symm]
  simp only [Set.indicator_univ]
  exact t.sum_complexIntegral_rOperationTerm P hL 𝔫 r s h hS
    (Label.isRIntegralsTest_const (ℓ := t.label) (P := P) (G := G) _ (1 : ℂ))

/-- **The parts of `𝐑` on a positive term have its total mass** (Core, `lem:r-integrals`, the total
mass, at one term): `eq:r-integrals` at `f = 1` for each `𝒳`
(`Label.sum_mass_rComponentsTerm_toList`), then `lem:r-decomposition`
(`sum_mass_rDecompositionTerm`). -/
theorem sum_mass_rOperationTerm [ConnectedSpace G.carrier] {B₃ : ℝ} (ht : t.IsPositive)
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (h : t.IsRIntegralsSetting P S hL 𝔫 r s B₃)
    (hS : S ⊆ t.smallOldComponents P) :
    ∑ ρ : t.label.SmallOldChoice P.toOperationParams S,
      (t.rOperationTerm P hL 𝔫 r s ρ.choice).mass = t.mass := by
  refine (t.sum_rOperationTerm P hL 𝔫 r s hS fun τ ↦ τ.mass).trans ?_
  rw [← t.sum_mass_rDecompositionTerm P hL 𝔫 r s h.rDecompositionSetting h.isStagesGaugeInvariant
    hS ht (ht.integrable_iff.1 h.integrable)]
  refine sum_congr rfl fun 𝒳 h𝒳 ↦ ?_
  have hX𝒳S := mem_powerset.1 h𝒳
  have hX (X) (hX𝒳 : X ∈ 𝒳) := Label.mem_smallOldComponents.1 (hS (hX𝒳S hX𝒳))
  exact Label.sum_mass_rComponentsTerm_toList _ 𝒳 hX
    (fun X hX𝒳 ↦ h.isBoxWeightMeasurable X (hX𝒳S hX𝒳) (hX X hX𝒳)) fun X hX𝒳 ↦
      (h.boxNormalisersNeZero X (hX𝒳S hX𝒳) (hX X hX𝒳)).aeOnSupport_rDecompositionTerm hX𝒳
        (h.rDecompositionSetting X (hX𝒳S hX𝒳) (hX X hX𝒳)).isBoxMeasurable

/-- **`𝐑` on a positive term has its total mass** (Core, `lem:r-integrals`, the total mass, at one
term): `∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}` has the mass of `τ_t` (`sum_mass_rOperationTerm`). -/
theorem rOperationMeasure_apply_univ [ConnectedSpace G.carrier] {B₃ : ℝ} (ht : t.IsPositive)
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (h : t.IsRIntegralsSetting P S hL 𝔫 r s B₃)
    (hS : S ⊆ t.smallOldComponents P) :
    t.rOperationMeasure P hL 𝔫 r s hS Set.univ = t.mass := by
  rw [← t.sum_toMeasure_rOperationTerm, FunLike.coe_sum, Finset.sum_apply,
    ← t.sum_mass_rOperationTerm P hL 𝔫 r s ht h hS]
  exact sum_congr rfl fun ρ _ ↦ ExpansionTerm.toMeasure_apply_univ _

end CoreTerm

/-! ### The operation on a density -/

namespace Density

/-- **The set of the components which an operation may treat, for every term of a density**: sets of
components of the labels of the terms.  In the Core it is the set of the small and old components
with the condition (iv) of `def:treated-components`, which reads the history of the term, and so a
subset of `Density.smallOldComponents`. -/
abbrev ComponentSets {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (ϱ : Density C G n) :=
  ∀ i : ϱ.Index, Finset (Finset (C.pi n (ϱ.term i).label.ord_le).Idx)

/-- **All the small and old components of the terms of a density** (Core,
`def:treated-components` (i)–(iii), (v)), without the condition (iv) on the history of the term. -/
abbrev smallOldComponents {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (ϱ : Density C G n)
    (P : ROperationParams) : ϱ.ComponentSets :=
  fun i ↦ (ϱ.term i).smallOldComponents P

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (ϱ : Density C G n)
  (P : ROperationParams) (S : ϱ.ComponentSets) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : (i : ϱ.Index) → Finset (C.pi n (ϱ.term i).label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **The operation `𝐑ϱ` on a density** (Core, `def:r-operation`(iv)), as an expansion into labelled
terms: for every term `τ_t` of `ϱ` and every choice `ρ` which treats small and old components among
those of `S i`, in the Core those with the condition (iv) of `def:treated-components` (a set
`𝒳 ⊆ S i` of small and old components and its subset `𝒳₁` of the first class,
`Label.SmallOldChoice`), the part `CoreTerm.rOperationTerm` of
`(Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`, with the new label. Its measure is `∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`
(`toMeasure_rOperation`). The isometries `r i` of the factors of the terms `τ_{t,𝒳}` and the number
`s` are parameters. Its terms are `DensityTerm`s: the `CoreTerm`-valued `𝐑ϱ`, with the state, the
formation and the history of the new terms, is `thm:r-operation`(i), not formed here (ledger #79,
#626). -/
def rOperation : DensityExpansion C G n where
  Index := Σ i : ϱ.Index, (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)
  term p := (ϱ.term p.1).rOperationTerm P hL 𝔫 (r p.1) s p.2.choice

@[simp]
theorem rOperation_Index : (ϱ.rOperation P S hL 𝔫 r s).Index =
    Σ i : ϱ.Index, (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i) :=
  rfl

@[simp]
theorem rOperation_term (i : ϱ.Index)
    (ρ : (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    (ϱ.rOperation P S hL 𝔫 r s).term ⟨i, ρ⟩ = (ϱ.term i).rOperationTerm P hL 𝔫 (r i) s ρ.choice :=
  rfl

/-- **The measure of `𝐑ϱ` is `∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`** (Core, `def:r-operation`(iv)),
for every density: the sum over the terms of `CoreTerm.rOperationMeasure`.  For a positive density
(the densities of the Core, `def:density`) this is the Core's formula; in general it is the
identity of the measures `toMeasure` of the parts `(Re F)⁺` of the terms. -/
theorem toMeasure_rOperation (hS : ∀ i, S i ⊆ (ϱ.term i).smallOldComponents P) :
    (ϱ.rOperation P S hL 𝔫 r s).toMeasure =
      Measure.sum fun i ↦ (ϱ.term i).rOperationMeasure P hL 𝔫 (r i) s (hS i) := by
  refine (Measure.sum_sigma (κ := fun i ↦ (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i))
    fun p ↦ ((ϱ.term p.1).rOperationTerm P hL 𝔫 (r p.1) s p.2.choice).toMeasure).trans ?_
  simp only [Measure.sum_fintype, CoreTerm.sum_toMeasure_rOperationTerm _ _ _ _ _ _ (hS _)]

/-- **`𝐑ϱ` is positive for a positive density** (Core, `lem:r-integrals`, the positivity:
`lem:r-normalisation`(i) with the positivity of the factors `Π^Θ_X` and `1 - P_X`), with no
further hypothesis. -/
theorem isPositive_rOperation (hϱ : ϱ.toDensityExpansion.IsPositive) :
    (ϱ.rOperation P S hL 𝔫 r s).IsPositive := fun p ↦
  Label.isPositive_rComponentsTerm ((ϱ.term p.1).isPositive_rDecompositionTerm P hL 𝔫 (r p.1) s _ _
    (hϱ p.1))

/-- **`𝐑ϱ` has the total mass of `ϱ`** (Core, `lem:r-integrals`), for a positive density whose
terms satisfy the hypotheses `CoreTerm.IsRIntegralsSetting` (with constants `B₃ i` of
`thm:minimiser`): "with `f = 1`, the sum over `t` and `𝒳`, and Lemma `lem:r-decomposition`"
(`toMeasure_rOperation` and `CoreTerm.rOperationMeasure_apply_univ`). -/
theorem toMeasure_rOperation_apply_univ [NeZero N] [ConnectedSpace G.carrier]
    (hS : ∀ i, S i ⊆ (ϱ.term i).smallOldComponents P) {B₃ : ϱ.Index → ℝ}
    (hϱ : ϱ.toDensityExpansion.IsPositive)
    (h : ∀ i, (ϱ.term i).IsRIntegralsSetting P (S i) hL 𝔫 (r i) s (B₃ i)) :
    (ϱ.rOperation P S hL 𝔫 r s).toMeasure Set.univ = ϱ.toMeasure Set.univ := by
  rw [toMeasure_rOperation _ _ _ _ _ _ _ hS, Measure.sum_apply _ MeasurableSet.univ,
    DensityExpansion.toMeasure_apply_univ]
  exact tsum_congr fun i ↦ (ϱ.term i).rOperationMeasure_apply_univ P hL 𝔫 (r i) s (hϱ i) (h i)
    (hS i)

end Density

end WilsonLoop

end CoreLean
