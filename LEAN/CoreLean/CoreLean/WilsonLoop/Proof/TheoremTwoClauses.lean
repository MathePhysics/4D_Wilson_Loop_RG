module

public import CoreLean.WilsonLoop.Proof.HistoryRegularCost
import CoreLean.WilsonLoop.Proof.EarlyFirstFamily

/-!
# The second family and the uncollected operation terms in Core `eq:theorem-two`

## Main definitions

`DensityCouplings.HasCollectedValues` and `TermAction.HasRValues` state the last two bounds
of Core `thm:inductive`(iii) at one background. As for `CoreTerm.HasRegularValues`, the term
predicates require the bounds at every field in the history with nonzero test. These estimates
for the terms of the construction are assumed here.

## Main statements

`DensityCouplings.HasCollectedValues.norm_secondRegularPartAt_le` and
`TermAction.HasRValues.norm_rPartAt_le` specialise the two estimates to a full inner region,
as needed through the cut in Supplement `prop:two-run-stopping`.

## Implementation notes

The second family counts cells meeting the enlarged region. The operation terms count
determining points in the region itself. Both sums start at scale `j + 1` for `j : Fin n`.

## References

* Core `def:density`, `thm:inductive`(iii), `eq:theorem-two`.
* [WL] `thm:densities`(iii), `eq:balaban-theorem-two`, `eq:regular-part`, `eq:r-bound`.
* Supplement `prop:two-run-stopping`, `eq:stopped-density`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-- Core `eq:theorem-two`, second clause. For every admissible region and cutoff,
the bound on the centred sum with its counterterm is `E₁ ĝ_j⁻² E^c_j` times the number
of layer cells meeting the one-step enlargement of the region from scale `j` onwards. -/
def DensityCouplings.HasCollectedValues (D : DensityCouplings N C) (ℓ : Label C n) (a : ℂ)
    (hG : G.LieInput) (E₁ : ℝ) (ĝ Ec : ℕ → ℝ) (U : Config N C.size) : Prop :=
  ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ (Ω : Finset (Site C.size)) (φ : Site C.size → ℝ),
    ℓ.IsValueRegion j hj Ω → C.IsRegionCutoff j hj Ω φ →
      ‖(∑ z ∈ (C.cells j hj).pointsIn Ω,
            ((D.Ec j hj).sumIn a hG (ℓ.Λ j) U z - (D.Ec j hj).sumIn a hG (ℓ.Λ j) 1 z)) -
          (D.βc j : ℂ) * weightedAction φ U‖ ≤
        E₁ * (ĝ j ^ 2)⁻¹ * Ec j * ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
          (ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
            ((C.r j hj).enlargeSites 1 Ω) : ℝ)

/-- Core `eq:theorem-two`, third clause. Bound the norm of the sum of the centred
`𝐑`-terms over uncollected domains in the inner region meeting `Ω` at scale `j + 1`.
The bound is `E₁ ĝ_{j+1}⁻² ϱ_{j+1}` times the number of determining points in `Ω`
from that scale onwards. -/
def TermAction.HasRValues {P : Type*} (T : TermAction N C P) (ℓ : Label C n) (a : ℂ)
    (hG : G.LieInput) (E₁ : ℝ) (ĝ ϱ : ℕ → ℝ) (U : Config N C.size) : Prop :=
  ∀ (j : Fin n) (Ω : Finset (Site C.size)), ℓ.IsValueRegion (j + 1) (ℓ.succ_le_k j) Ω →
    ‖∑ X ∈ (T.rDomains ℓ j).filter
        (fun X ↦ ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ∩ Ω).Nonempty),
      (T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) -
        T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1))‖ ≤
      E₁ * (ĝ (j + 1) ^ 2)⁻¹ * ϱ (j + 1) * ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j.val + 1 ≤ i,
        (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω : ℝ)

section Term

variable [CompactSpace G.carrier] [NeZero N]

/-- The second clause of Core `eq:theorem-two` at the tested backgrounds of the term,
with the bounds `E^c_j` of [WL] `eq:regular-part`. Assumed here for terms of the construction. -/
def CoreTerm.HasCollectedValues (t : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (E₁ : ℝ) (ĝ : ℕ → ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    D.HasCollectedValues t.label (C.spacing 0) c.hG E₁ ĝ c.Ec (t.backgroundConfig x)

/-- The third clause of Core `eq:theorem-two` at the tested backgrounds of the term,
with the bounds `ϱ_j` of [WL] `eq:r-bound`. Assumed here for terms of the construction. -/
def CoreTerm.HasRValues (t : CoreTerm C G n) (c : DensityConstants C G) (E₁ : ℝ)
    (ĝ : ℕ → ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    t.action.HasRValues t.label (C.spacing 0) c.hG E₁ ĝ c.ϱ (t.backgroundConfig x)

end Term

variable {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C} {d : Label C n}
  {a : ℂ} {hG : G.LieInput} {U : Config N C.size}

/-- The assumed second clause of Core `eq:theorem-two` bounds the collected family
at a full inner region. Here the cutoff of Core `def:density`(i) is admissible. -/
theorem DensityCouplings.HasCollectedValues.norm_secondRegularPartAt_le {E₁ : ℝ} {ĝ Ec : ℕ → ℝ}
    (h : D.HasCollectedValues d a hG E₁ ĝ Ec U) (hcut : d.AreCutoffs T.cutoff) (j : Fin n)
    (hi : d.innerΛ (j + 1) (d.succ_le_k j) = univ) :
    ‖T.secondRegularPartAt D d a hG U j‖ ≤
      E₁ * (ĝ (j + 1) ^ 2)⁻¹ * Ec (j + 1) * ∑ m : Fin n with j ≤ m,
        (d.toDomainSeq.layerCellCount (d.succ_le_k m) univ : ℝ) := by
  have hφ := hcut.isRegionCutoff_univ (Nat.succ_pos _) j.isLt hi
  have henlarge : (C.r (j + 1) (d.succ_le_k j)).enlargeSites 1 univ = univ :=
    eq_univ_of_forall fun x ↦ CubeGrid.subset_enlargeSites _ _ _ (mem_univ x)
  rw [TermAction.secondRegularPartAt, hi]
  refine (h _ _ (Nat.succ_pos _) j.isLt univ _ (.inl hi.symm) hφ).trans_eq ?_
  rw [henlarge]
  congr 1
  simpa only [← filter_le_eq_Ici, Fin.le_def, Fin.val_succ] using Fin.sum_Ici_succ
    (fun i : Fin (n + 1) ↦
      (d.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans d.ord_le) univ : ℝ)) j

/-- The assumed third clause of Core `eq:theorem-two` bounds the operation terms
at a full inner region. Every domain of Core `def:density`(iii) meets the torus. -/
theorem TermAction.HasRValues.norm_rPartAt_le {E₁ : ℝ} {ĝ ϱ : ℕ → ℝ}
    (h : T.HasRValues d a hG E₁ ĝ ϱ U) (j : Fin n)
    (hi : d.innerΛ (j + 1) (d.succ_le_k j) = univ) :
    ‖T.rPartAt d a hG U j‖ ≤
      E₁ * (ĝ (j + 1) ^ 2)⁻¹ * ϱ (j + 1) * ∑ m : Fin n with j ≤ m,
        (d.toDomainSeq.layerCount (d.succ_le_k m) univ : ℝ) := by
  have := h j univ (.inl hi.symm)
  have hfilter : (T.rDomains d j).filter
      (fun X ↦ ((C.pi (j + 1) (d.succ_le_k j)).unionSites X ∩ univ).Nonempty) =
      T.rDomains d j := by
    refine filter_true_of_mem fun X hX ↦ ?_
    classical
    rw [inter_univ, CubeGrid.unionSites_nonempty]
    unfold TermAction.rDomains at hX
    exact (Cubes.mem_domains.1 (mem_filter.1 hX).1).nonempty
  rw [hfilter] at this
  refine this.trans_eq ?_
  congr 1
  simpa only [← filter_le_eq_Ici, Fin.le_def, Fin.val_succ] using Fin.sum_Ici_succ
    (fun i : Fin (n + 1) ↦
      (d.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans d.ord_le) univ : ℝ)) j

end CoreLean.WilsonLoop
