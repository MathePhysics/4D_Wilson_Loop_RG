module

public import CoreLean.WilsonLoop.Proof.CoreRunMass

/-!
# The terms of one 𝐑-operation — the fibres of its parts

An operation takes an indexed density `ϱ` to `ϱ'`. Before the integration it has one part for each
term of `ϱ`, each choice of the orientations and each choice of treated components
(`StepFrame.operationParts`). The exponentiation of Core `eq:r-exponentiation` sums the parts with
the same operation index into one term of `ϱ'`. This file states that regrouping as a map from the
parts to the terms, with the integral and the mass of a term as sums over its fibre.

## Main definitions

* `StepFrame.operationParts`: the density of the parts of an operation.
* `StepFrame.IsOperationOf.termOfPart`: the term of the new density to which a part contributes.

## Main statements

* `StepFrame.IsOperationOf.termOfPart_surjective`: every term has a part.
* `StepFrame.IsOperationOf.complexIntegral_eq_finsum`: the integral of a test function of the block
  field against a term is the sum of its integrals against the parts in the fibre.
* `StepFrame.totalMass_operationParts`: the parts have the total mass of the density operated on.
* `StepFrame.IsOperationOf.mass_eq_tsum`: the mass of a term is the sum of the masses of the parts
  in its fibre.

## Implementation notes

The fibre of a term contains the parts of every old term, every choice of the components of the
first class and every orientation with the given operation index, each with its orientation weight.
In particular the parts with a nonempty first class are kept. `StepFrame.IsOperationOf.exists_part`
gives one part without a first class in each fibre, but its integral alone need not be that of the
term.

The identity of `StepFrame.IsOperationOf` is one of complex integrals. It gives the masses in
`ℝ≥0∞` only for parts of finite mass, which is a hypothesis of `mass_eq_tsum`;
`StepFrame.totalMass_operationParts_ne_top` provides it under the hypotheses of Core
`lem:r-integrals`.

## References

Core `def:r-operation`, `thm:r-operation`, `eq:r-exponentiation`, `lem:r-integrals`. Supplement
`prop:ensemble-operation`.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace CoreLean.WilsonLoop.StepFrame

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {hn : n ≤ C.k}

/-- **The parts of an operation** (Core `def:r-operation`, `thm:r-operation`): the mean of the
operation over the orientations, before the parts with the same index are summed. There is one part
for each term of `ϱ`, each choice of the orientations of its old components and each choice of
treated components, with or without a first class. -/
abbrev operationParts (Φ : StepFrame C G) (op : ℕ → ROperationParams) (hL : 28 ≤ C.L)
    (s₀ : LumpedNumbers) (ϱ : IndexedDensity C G n hn) : Density C G n :=
  ϱ.density.rOperationMean (op n) (ϱ.oldComponents (op n)) hL (Φ.c.stageNumbers Φ.s.g) s₀ Φ.c
    Φ.c.historyTests.𝔱

variable {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers}
  {K : StepConsts G} {ϱ ϱ' : IndexedDensity C G n hn}

/-- The parts of an operation have the total mass of the density operated on, under the hypotheses
of Core `lem:r-integrals`. -/
theorem totalMass_operationParts [ConnectedSpace G.carrier]
    (hϱ : ϱ.density.toDensityExpansion.IsPositive)
    (hr : ϱ.density.IsRIntegralsSetting (op n) (ϱ.oldComponents (op n)) hL
      (Φ.c.stageNumbers Φ.s.g) s₀) :
    (Φ.operationParts op hL s₀ ϱ).totalMass = ϱ.density.totalMass := by
  classical
  rw [← Density.toMeasure_apply_univ_eq_totalMass, ← Density.toMeasure_apply_univ_eq_totalMass]
  exact ϱ.density.toMeasure_rOperationMean_apply_univ _ _ _ _ _ _ _
    (fun _ ↦ Finset.filter_subset _ _) hϱ fun i ↦ (hr i).choose_spec

/-- The parts of an operation on a constructed density have finite total mass, under the hypotheses
of Core `lem:r-integrals`. -/
theorem totalMass_operationParts_ne_top [ConnectedSpace G.carrier] {w : ℕ}
    (h : Φ.IsConstructed w ϱ)
    (hr : ϱ.density.IsRIntegralsSetting (op n) (ϱ.oldComponents (op n)) hL
      (Φ.c.stageNumbers Φ.s.g) s₀) :
    (Φ.operationParts op hL s₀ ϱ).totalMass ≠ ∞ :=
  (totalMass_operationParts h.isPositive hr).trans_ne h.totalMass_ne_top

namespace IsOperationOf

variable (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ')

/-- **The term to which a part of the operation contributes** (Core `eq:r-exponentiation`): the term
of the new density with the operation index of the part. -/
def termOfPart (p : (Φ.operationParts op hL s₀ ϱ).Index) : ϱ'.density.Index :=
  (H.exists_term p).choose

/-- The index of the term of a part is the operation index of the part. -/
theorem index_termOfPart (p : (Φ.operationParts op hL s₀ ϱ).Index) :
    ϱ'.index (H.termOfPart p) = operationIndex ϱ (op n) p :=
  (H.exists_term p).choose_spec

/-- A part contributes to the term `i` exactly if its operation index is the index of `i`. -/
theorem termOfPart_eq_iff (p : (Φ.operationParts op hL s₀ ϱ).Index) (i : ϱ'.density.Index) :
    H.termOfPart p = i ↔ ϱ'.index i = operationIndex ϱ (op n) p := by
  rw [← H.index_termOfPart, ϱ'.injective_index.eq_iff, eq_comm]

/-- Every term of the new density has a part, which can be taken without a first class
(Core `thm:r-operation`(i)). -/
theorem termOfPart_surjective : Function.Surjective H.termOfPart := fun i ↦
  let ⟨p, _, hp, _⟩ := H.exists_part i
  ⟨p, (H.termOfPart_eq_iff p i).2 hp⟩

/-- **The integral against a term is the sum of the integrals against its parts** (Core
`eq:r-exponentiation`), for a bounded measurable real function of the block field. -/
theorem complexIntegral_eq_finsum (i : ϱ'.density.Index) (F : GField G (C.cellNum n) → ℝ)
    (hm : Measurable F) (hb : ∃ b, ∀ V, |F V| ≤ b) :
    (ϱ'.density.term i).complexIntegral (fun V ↦ (F V : ℂ)) =
      ∑ᶠ p : {p // H.termOfPart p = i},
        ((Φ.operationParts op hL s₀ ϱ).term p).complexIntegral fun V ↦ (F V : ℂ) := by
  have hs : {p | operationIndex ϱ (op n) p = ϱ'.index i} = {p | H.termOfPart p = i} :=
    Set.ext fun p ↦ eq_comm.trans (H.termOfPart_eq_iff p i).symm
  rw [H.integral_eq i F hm hb, hs]
  exact (finsum_set_coe_eq_finsum_mem {p | H.termOfPart p = i}).symm

/-- **The mass of a term is the sum of the masses of its parts** (Core `eq:r-exponentiation`,
with the constant function `1`), when the parts have finite total mass. Finiteness is assumed here;
it is `StepFrame.totalMass_operationParts_ne_top` under the hypotheses of Core `lem:r-integrals`. -/
theorem mass_eq_tsum {w v : ℕ} (h : Φ.IsConstructed w ϱ) (h' : Φ.IsConstructed v ϱ')
    (hf : (Φ.operationParts op hL s₀ ϱ).totalMass ≠ ∞) (i : ϱ'.density.Index) :
    (ϱ'.density.term i).mass =
      ∑' p : {p // H.termOfPart p = i}, ((Φ.operationParts op hL s₀ ϱ).term p.1).mass := by
  have := Fintype.ofFinite {p // H.termOfPart p = i}
  have hp : (Φ.operationParts op hL s₀ ϱ).toDensityExpansion.IsPositive :=
    ϱ.density.isPositive_rOperationMean _ _ _ _ _ _ _ h.isPositive
  have hpm (p) : ((Φ.operationParts op hL s₀ ϱ).term p).mass ≠ ∞ :=
    (Φ.operationParts op hL s₀ ϱ).toDensityExpansion.toTermExpansion.mass_ne_top hf p
  have him : (ϱ'.density.term i).mass ≠ ∞ :=
    ϱ'.density.toDensityExpansion.toTermExpansion.mass_ne_top h'.totalMass_ne_top i
  have key := H.complexIntegral_eq_finsum i (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ abs_one.le⟩
  simp only [Complex.ofReal_one, finsum_eq_sum_of_fintype] at key
  rw [tsum_fintype]
  refine (ENNReal.toReal_eq_toReal_iff' him (ENNReal.sum_ne_top.2 fun p _ ↦ hpm p.1)).1 ?_
  rw [ENNReal.toReal_sum fun p _ ↦ hpm p.1]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  calc ((ϱ'.density.term i).mass.toReal : ℂ)
      = (ϱ'.density.term i).complexIntegral fun _ ↦ 1 :=
        (ExpansionTerm.IsPositive.complexIntegral_one (h'.isPositive i)).symm
    _ = _ := key
    _ = _ := Finset.sum_congr rfl fun p _ ↦
        ExpansionTerm.IsPositive.complexIntegral_one (hp p.1)

end IsOperationOf

end CoreLean.WilsonLoop.StepFrame

end
