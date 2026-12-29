module

public import CoreLean.WilsonLoop.Core.InactiveOperation
public import CoreLean.WilsonLoop.Core.RIntegratedMean

/-!
# The operation on a term without large fields — [WL] `sec:reference-gas`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`)
treats components of the region of large fields of a term.  A term without large fields, the term
with the label of `ℓ₀` of [WL] `sec:reference-gas`, has none: the operation leaves it as it is, up
to the weight `384^{-#components} = 1` of the average over the orientations.  This file proves it
in the block coordinate of the term (`DensityTerm.blockEquiv`): the new integrand at
the field over `V_n` is the old one at the field over `V_n`.  So the value at the trivial field of
the term of the trivial term, which [WL] reads in `eq:flat-value-ratio`, passes through the
operation unchanged.

## Main statements

* `Label.orientationWeight_pos`: the weight of a choice of the orientations is positive.
* `DensityTerm.ComponentForm.ROperationData.integrand_rIntegratedTerm_of_toBlock_eq`: on a term
  without large fields, the operation which may treat no component keeps the integrand in the
  block coordinate.
* `Density.integrand_rCoreMeanOn_blockEquiv_symm`: the new terms of a term without large fields
  have, in the block coordinate, the old integrand times the weight of the orientations.
* `Density.HasContinuousPositiveTopTerm.rCoreMeanOn`: the operation keeps a term with the label of
  `ℓ₀` which is continuous on a region and positive at a block field.

## References

* Core `def:r-operation`, `lem:r-term`, `def:density`(iv); [WL] `sec:reference-gas`, the proof of
  `lem:flat-values`.
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The weight of a choice of the orientations is positive** (Core, `def:r-operation`): it is
`384^{-#S}`. -/
theorem Label.orientationWeight_pos (ℓ : Label C n) (S : Finset (Finset (C.pi n ℓ.ord_le).Idx)) :
    0 < ℓ.orientationWeight S :=
  inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

namespace DensityTerm.ComponentForm.ROperationData

attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) {ρ : t.label.RChoice}

variable (h : t.label.Z n = ∅) (hρ : ρ.treatable = ∅)
include h hρ

/-- **On a term without large fields the factors of the operation which may treat no component
are `1`** (Core, `lem:r-term`): the products over the components of the new label, the treated
components and those of the first class are empty. -/
theorem rFactor_of_treatable_eq_empty (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :
    D.rFactor hL 𝔫 r s y β = 1 := by
  have hX : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents = ∅ :=
    subset_empty.1 fun Y hY ↦ by
      simpa [Label.largeComponents_eq_empty_of_Z_eq_empty h] using
        (Label.mem_largeComponents_rLabel.1 hY).1
  have : IsEmpty (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents :=
    ⟨fun Y ↦ by simpa [hX] using Y.2⟩
  simp [rFactor, relicIndicator, Label.rBoxDensity, CoreTerm.rDecompositionWeight,
    Label.RChoice.first_eq_empty hρ, Label.RChoice.treated_eq_empty hρ, hρ]

/-- **On a term without large fields the old field over a field of the new term is the field over
its block field**, at every value of the coordinates of the (empty) first class. -/
theorem oldPoint_eq_blockEquiv_symm (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :
    D.oldPoint y β = (t.blockEquiv h ⟨f⟩).symm (D.rBlock y) := by
  refine ((DensityTerm.blockEquiv_symm_eq_iff h _).2 (funext fun μ ↦ funext fun x ↦ ?_)).symm
  refine D.toBlock_fibrePoint_join_eq y _ (b := (μ, x)) (fun X hX ↦ ?_) fun X hX ↦ ?_
  · simp [Label.RChoice.treated_eq_empty hρ] at hX
  · simp [Label.RChoice.first_eq_empty hρ] at hX

/-- **On a term without large fields the operation which may treat no component keeps the
integrand of a function `F`** (Core, `lem:r-term`): the integral over the old fields of the first
class is over a point, and the factors of the operation are `1`. -/
theorem rIntegrand_of_treatable_eq_empty (F : t.Field → ℂ) (y : f.RSpace P hL ρ) :
    D.rIntegrand hL 𝔫 r s F y = F ((t.blockEquiv h ⟨f⟩).symm (D.rBlock y)) := by
  have : IsEmpty {X // X ∈ ρ.first} :=
    ⟨fun X ↦ by simpa [Label.RChoice.first_eq_empty hρ] using X.2⟩
  rw [rIntegrand, coordMeasure, Measure.pi_of_empty, integral_dirac]
  have := Label.isEmpty_largeComponents_of_Z_eq_empty h
  simp [rWeight, lawDensity, density, weightAt, totalWeight,
    D.rFactor_of_treatable_eq_empty hL 𝔫 r s h hρ, D.oldPoint_eq_blockEquiv_symm hL h hρ]

/-- **On a term without large fields the operation which may treat no component keeps the
integrand in the block coordinate** (Core, `def:r-operation`, `lem:r-term`; [WL], the proof of
`lem:flat-values`): the new term at a field over `V_n` has the integrand of the old one at the
field over `V_n`. -/
theorem integrand_rIntegratedTerm_of_toBlock_eq {V : GField G (C.cellNum n)}
    {y : (D.rIntegratedTerm hL 𝔫 r s ρ).Field} (hy : (D.rIntegratedTerm hL 𝔫 r s ρ).toBlock y = V) :
    (D.rIntegratedTerm hL 𝔫 r s ρ).integrand y = t.integrand ((t.blockEquiv h ⟨f⟩).symm V) :=
  (D.rIntegrand_of_treatable_eq_empty hL 𝔫 r s h hρ t.integrand y).trans (by rw [← hy]; rfl)

end DensityTerm.ComponentForm.ROperationData

namespace Density

variable [NeZero N] {ϱ : Density C G n} {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm}
  {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The new terms of a term without large fields are the old term in the block coordinate**
(Core, `def:r-operation`; [WL] `sec:reference-gas`), up to the weight of the orientations: if the
term `i` has the label of `ℓ₀` and the operation may treat none of its components, the new term of
`(i, r, ρ)` has at the field over `V_n` the integrand of `i` at the field over `V_n` times
`384^{-#S}` (`Label.orientationWeight`), when the new term has a component form. -/
theorem integrand_rCoreMeanOn_blockEquiv_symm {hn : n ≤ C.k} {i : J}
    (h : (ϱ.term i).label = Label.top C n hn) (hS : S i = ∅)
    (r : (ϱ.term i).label.Orientations (S i))
    (ρ : (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i))
    (hg : Nonempty ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩).ComponentForm)
    (V : GField G (C.cellNum n)) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩).integrand
        ((((rCoreMeanOn D S hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩).blockEquiv (Label.Z_eq_empty_of_eq_top
          (label_term_rCoreMeanOn_of_eq_top D S hL 𝔫 s c 𝔱 h r ρ)) hg).symm V) =
      (ϱ.term i).integrand (((ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top h) ⟨F i⟩).symm V) *
        ((ϱ.term i).label.orientationWeight (S i) : ℂ) := by
  have hy := DensityTerm.toBlock_blockEquiv_symm (Label.Z_eq_empty_of_eq_top
    (label_term_rCoreMeanOn_of_eq_top D S hL 𝔫 s c 𝔱 h r ρ)) hg V
  exact congrArg (· * ((ϱ.term i).label.orientationWeight (S i) : ℂ))
    ((D i).integrand_rIntegratedTerm_of_toBlock_eq hL 𝔫 _ s (Label.Z_eq_empty_of_eq_top h)
      (ρ.treatable_eq.trans hS) hy)

open scoped ComplexOrder in
/-- **The operation keeps a term without large fields continuous on a region and positive at a
block field** (Core, `def:r-operation`; [WL] `sec:reference-gas`, the trivial term): if a term of
`ϱ` with the label of `ℓ₀` has data and is continuous on `U` and positive at `V` in its block
coordinate, so is the new term which the operation forms from it, when the new terms have component
forms, since the operation may treat
none of its components (`integrand_rCoreMeanOn_blockEquiv_symm`, an identity at every block field;
its sets `S i` are of small and old components, of which a term without large fields has none,
`Label.smallOldComponents_eq_empty_of_Z_eq_empty`). -/
theorem HasContinuousPositiveTopTerm.rCoreMeanOn {hn : n ≤ C.k} {U : Set (GField G (C.cellNum n))}
    {V : GField G (C.cellNum n)} (h : ϱ.HasContinuousPositiveTopTerm hn U V)
    (hJ : ∀ i, (ϱ.term i).label = Label.top C n hn → i ∈ J)
    (hS : ∀ i, S i ⊆ (ϱ.term i).label.smallOldComponents P.toOperationParams)
    (hg : ∀ p, Nonempty ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).ComponentForm) :
    (rCoreMeanOn D S hL 𝔫 s c 𝔱).HasContinuousPositiveTopTerm hn U V := by
  obtain ⟨i, hi, _, hc, hpos⟩ := h
  have hS₀ : S i = ∅ := subset_empty.1 <|
    Label.smallOldComponents_eq_empty_of_Z_eq_empty (Label.Z_eq_empty_of_eq_top hi) ▸ hS i
  let ρ : (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i) :=
    { choice := .ofSmallOld P.toOperationParams (S i) ∅ ∅ (fun X hX ↦ absurd hX (notMem_empty X))
        (empty_subset _) (empty_subset _)
      treatsSmallOld := fun X hX ↦ absurd hX (notMem_empty X)
      treatable_eq := rfl }
  let r : (ϱ.term i).label.Orientations (S i) := fun _ ↦ 1
  have hw : (0 : ℂ) < ((ϱ.term i).label.orientationWeight (S i) : ℂ) :=
    Complex.zero_lt_real.2 (Label.orientationWeight_pos _ _)
  have he := integrand_rCoreMeanOn_blockEquiv_symm D S hL 𝔫 s c 𝔱 (i := ⟨i, hJ i hi⟩) hi hS₀ r ρ
    (hg ⟨⟨i, hJ i hi⟩, r, ρ⟩)
  refine ⟨⟨⟨i, hJ i hi⟩, r, ρ⟩,
    label_term_rCoreMeanOn_of_eq_top D S hL 𝔫 s c 𝔱 (i := ⟨i, hJ i hi⟩) hi r ρ, hg _,
    fun W hW ↦ ?_, ?_⟩
  · exact ((hc W hW).mul continuousAt_const).congr
      (Filter.Eventually.of_forall fun V ↦ (he V).symm)
  · exact (he V).symm ▸ mul_pos hpos hw

end Density

end WilsonLoop

end CoreLean
