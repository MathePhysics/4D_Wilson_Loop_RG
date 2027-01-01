module

public import CoreLean.WilsonLoop.Proof.FlatProductionBounds
public import CoreLean.WilsonLoop.Proof.StepGroupTags
import CoreLean.WilsonLoop.Proof.OrdinarySpecies
import CoreLean.WilsonLoop.Proof.TaggedDeviationTail

/-!
# Production bounds for the ordinary groups of the last step

## Main statement

`FullDressedLoopForm.productionBoundsAt_of_stepGroups` gives the total, cross and wrapping
production bounds at every traversal and cube of the new step. These are the last-scale
bounds needed by `FullDressedLoopForm.productionBoundsAt_flatCarriedData`.

## Implementation notes

A witness for a newly made tag excludes a singleton old member. At any place of that tag
the same witness gives the domain geometry and pays for the size recorded at production.
The extra exponential of [WL] `cor:production-bound` then gives both species estimates.

## References

[WL] `def:dressed-loop`(vii), `eq:production-clause`, `eq:species-production`,
`thm:inductive-step`, `def:groups-of-step`, `prop:regrouping`, `lem:group-covering`(iv),
`thm:size-bound`, `cor:production-bound`, `lem:cross-wrapping`(i).
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k N : ℕ} {Λ : ℝ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {c : DressedLoopConstants Λ}

namespace FullDressedLoopForm

variable {u : CoreTerm C G (k + 1)} {F : DressedLoopForm t γ (d := d)}
  {H : FullDressedLoopForm u γ (d := d)} {Z : Finset (Finset (C.pi (k + 1) u.label.ord_le).Idx)}
  {m : ℕ} [NeZero m] {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {q : ℕ}
  {pack : StepGroup u.label.ord_le F Z → TermGroup C γ u.label.ord_le}
  {tag : StepGroup u.label.ord_le F Z → ℕ}

/-- The ordinary part of [WL] `lem:cross-wrapping`(i) at the last scale, with the size
recorded at production. Assume step loops, a dressed input and connected input polymers.
Coverage by new ordinary groups is assumed here (expected from `def:groups-of-step` and
`prop:regrouping`), with the bounds on `θ` and the recorded size for one witness per tag
(expected from `cor:production-bound`). Assume the cube estimate of `thm:size-bound`,
the fine separation and rate comparisons of `lem:cross-wrapping`(i), and the comparison
of the production estimate with `T` (expected from `cor:production-bound`). The three
comparisons with the budgets of `eq:production-clause` and `eq:species-production` are
explicit. No estimate for groups made by the operation is included. -/
theorem productionBoundsAt_of_stepGroups [Fintype κ] {π : ∀ i, UnitaryRep G (d i)}
    {d₀ b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    {B : StepGroup u.label.ord_le F Z → ℝ} {R νx T : ℝ} {D : ℕ∞}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ q) (hF : F.IsDressed π c d₀ a hG)
    (hZ : ∀ X ∈ Z, Cubes.IsConn X)
    (hpack : ∀ A, pack A = ⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩)
    (hcov : ∀ W ∈ H.madeGroups, ∃ A, ¬ A.IsSingleMember ∧
      pack A = W ∧ H.θ W ≤ c.ν * W.2.size / 16 ∧
      H.madeSize W ≤ ENNReal.ofReal (3 * Real.exp (c.ν * W.2.size) * B A))
    (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
    (hD : ∀ i i', i ≠ i' → ∀ n n', D ≤ dinf ((γ i).get n).site ((γ i').get n').site)
    (hν : νx ≤ 7 / 16 * c.ν) (hc : c.catt ≤ c.ν / (16 * boxConstant))
    (hR : 6 * Real.exp (2 * c.ν) / c.ν * R ≤ T)
    (ht : T ≤ b.productionBound)
    (hx : T * expDecay (νx / (C.M * (C.L : ℝ) ^ (k + 1))) D ≤ b.crossProductionBound)
    (hw : T * Real.exp (-(c.catt * C.cellNum (k + 1) / C.M)) ≤ b.wrapProductionBound) :
    H.ProductionBoundsAt c b (k + 1) le_rfl := by
  intro p
  let P := {W : TermGroup C γ u.label.ord_le | W ∈ H.groups ∧ W.IsMadeAt p}
  have hlocal : ∀ W ∈ P, ∃ A, A.IsMadeAt p ∧ pack A = W ∧ H.θ W ≤ c.ν * W.2.size / 16 ∧
      H.madeSize W ≤ ENNReal.ofReal (3 * Real.exp (c.ν * W.2.size) * B A) := by
    intro W hW
    have hm := (DressedLoopForm.mem_madeGroups H.toDressedLoopForm).mpr ⟨hW.1, hW.2.1⟩
    obtain ⟨A, hnew, rfl, hbounds⟩ := hcov W hm
    have hp : (pack A).IsMadeAt p := hW.2
    rw [hpack A] at hp
    exact ⟨A, (A.isMadeAt_iff_toTaggedGroup (tag A) p).mpr ⟨hnew, hp⟩, rfl, hbounds⟩
  have hgeom (W) (hW : W ∈ P) :
      IsTouchConn W.2.domain ∧ (#W.2.domain : ℝ) ≤ W.2.size := by
    obtain ⟨A, -, rfl, -⟩ := hlocal W hW
    exact A.isTouchConn_domain_and_card_le_toTaggedGroup hγ hF hZ (hpack A)
  have hsum := (tsum_productionMadeWeight_stepGroups_le_of_witness hγ le_rfl hpack hlocal hB).trans
    (ENNReal.ofReal_le_ofReal hR)
  have hprod := DressedLoopForm.production_and_species_le_of_enhanced_weight c
    H.toDressedLoopForm p Set.univ (H.productionMadeWeight c) (B := T) hD hν hc
    (fun W hW hp _ ↦ hgeom W ⟨hW, hp⟩) (by simpa only [Set.mem_univ, and_true] using hsum)
  simp only [Set.mem_univ, and_true] at hprod
  simp only [TermGroup.isMadeAtStep_iff_isMadeAt]
  exact ⟨hprod.1.trans (ENNReal.ofReal_le_ofReal ht),
    hprod.2.1.trans (ENNReal.ofReal_le_ofReal hx),
    hprod.2.2.trans (ENNReal.ofReal_le_ofReal hw)⟩

end FullDressedLoopForm

end CoreLean.WilsonLoop
