module

public import CoreLean.WilsonLoop.Core.BoxChartCritical
public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth

/-!
# The free bonds of the box in the minimal sequence

In the chart of Core `prop:box-denominator` the field `e^{iB} V^r_Λ` differs from the background
`V^r_Λ` on bonds with an end in the box `Λ_X`, which lies in the last domain of the minimal
sequence of `X`.  So these bonds are bonds of the top layer, to which the bound of the derivative in
`lem:data-action`(ii) applies.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.treatedBoxBonds_subset_bondsWithin_Ω`: the bonds with an
  end in `Λ_X` have both ends in `Ω_n(X)`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_layerBonds_of_mem_boxFreeBonds`: the free bonds are
  bonds of the top layer of the minimal sequence.

## Implementation notes

No condition on the numbers of `thm:minimiser` is needed beyond its setting: `Λ_X` is at the
distance `10 M R_n a_n` from the complement of `X`, and the depth of `Ω_n(X)` is at most
`20 M_c a_n` with `L² M_c ≤ M`.

## References

* Core, `prop:box-denominator` ("The exponent"), `thm:background-field`, `def:minimal-sequence`,
  `lem:reduced-regions`, `sec:free-data`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} {C : CubeSystem}
  {ℓ : Label C n}

omit [CompactSpace G.carrier] in
/-- **The free bonds have both ends in the last domain of the minimal sequence** (Core,
`prop:box-denominator`, "The exponent": these bonds "have both ends in the top layer of the minimal
sequence of `X` of the order `n`", since `Λ_X` is at the distance `10 M R_n a_n` from the
complement of `X`): both ends of a bond of `T^{(n)}` with an end in `Λ_X` lie in `Ω_n(X)`. -/
theorem IsSmallOld.treatedBoxBonds_subset_bondsWithin_Ω {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
    (Q : CubeTestParams C G) (hMc : Q.eMc ≤ C.eM₂) (hM₁ : Q.M₁ ≤ C.L ^ Q.eMc) :
    ℓ.treatedBoxBonds P X ⊆ C.bondsWithin n ℓ.ord_le
      ((Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω n) := by
  have hdepth : minimalDepth C.toScales Q.eMc Q.M₁ n + C.L ^ n ≤
      10 * (C.M * C.R n * C.L ^ n) := by
    have h₁ : 9 * C.L ^ Q.eMc ≤ C.M := calc
      _ ≤ C.L ^ 2 * C.L ^ Q.eMc := Nat.mul_le_mul_right _ (by nlinarith [C.three_le_L])
      _ = C.L ^ (Q.eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos ((Nat.add_le_add_right hMc 2).trans C.eM₂_add_two_le)
    have h₂ : C.M ≤ C.M * C.R n := Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)
    have h₃ := pow_pos C.L_pos Q.eMc
    refine (Nat.add_le_add_right (minimalDepth_le_twenty_mul hM₁ n) _).trans ?_
    rw [← Nat.succ_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hd := (hX.distGE_treatedBox_compl.mono hdepth Subset.rfl Subset.rfl).symm
  exact Scales.bondsMeeting_subset_bondsWithin ℓ.ord_le
    (subset_minimalSeq_Ω_of_distGE le_rfl (hd.mono (Nat.le_add_right _ _) Subset.rfl Subset.rfl))
    (DistGE.compl_of_forall_distGE_mem (fun w hw ↦
      subset_minimalSeq_Ω_of_distGE le_rfl hw (mem_singleton_self w)) hd).symm le_rfl

omit [CompactSpace G.carrier] in
/-- **The free bonds are bonds of the top layer of the minimal sequence of `X`** (Core
`prop:box-denominator`, "The exponent"). -/
theorem IsSmallOld.mem_layerBonds_of_mem_boxFreeBonds {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {R : SignedPerm (Fin 4)}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (Q : CubeTestParams C G)
    (hMc : Q.eMc ≤ C.eM₂) (hM₁ : Q.M₁ ≤ C.L ^ Q.eMc)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.boxFreeBonds P X R) :
    b ∈ (Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).layerBonds n ℓ.ord_le := by
  have h := Scales.mem_bondsWithin.1
    (hX.treatedBoxBonds_subset_bondsWithin_Ω Q hMc hM₁ (mem_boxFreeBonds.1 hb).1)
  rw [DomainSeq.mem_layerBonds, Q.freeSeq_Ω_succ]
  exact ⟨Or.inl h.1, notMem_empty _, notMem_empty _⟩

end CoreLean.WilsonLoop.Label
