module

public import CoreLean.WilsonLoop.Core.StepArgRotation
public import CoreLean.WilsonLoop.Core.StepExponentSum
public import CoreLean.WilsonLoop.Core.OuterFieldLink

@[expose] public section

/-!
# The bound of the outer field of a step

Core (`BALABAN_CORE.tex`), `def:step-operation` and `lem:inner-mean`: the outer field `A^out = Ψ_{n+1}(A'^out)` differs from the outer variable by at most `5g⁻¹‖𝐇‖`, and it vanishes off the
outer bonds, which are the bonds of `𝖻^*(Ω_{n+1})` without the inner ones.

* `HistoryTests.BoundaryChangeStep.bondsOf_outerBonds`: the outer bonds in the setting of the walks.
* `HistoryTests.BoundaryChangeStep.OuterArgs.norm_outerField_le`: the bound at a bond.
* `HistoryTests.BoundaryChangeStep.OuterArgs.outerField_mem_smallFd`: **the outer field as a small field.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedSmallField WalkFamilies GaugeGroup GaugeGroup.LieSpace PairConcrete
open WalkFamilies.ActStep

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {Λ : Finset (C.r (n + 1) hk).Idx}

omit [NeZero N] in
/-- **The outer bonds in the setting of the walks** are the bonds of `𝖻^*(Ω_{n+1})` which are not inner bonds. -/
theorem bondsOf_outerBonds : bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) = bStarO S.seqDom n \ S.innerSet Λ := by
  have hdisj := C.disjoint_unitStarBondsIn_unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ)
  rw [← S.bondsOf_unitBonds]
  ext b
  have h1 : (b.1, b.2.cast S.size_eq) ∈ σ.outerBonds Λ ∪ σ.innerBonds Λ ↔ (b.1, b.2.cast S.size_eq) ∈ S.unitBonds := by rw [σ.outerBonds_union_innerBonds]
  constructor
  · exact fun hb => ⟨h1.1 (Finset.mem_union_left _ hb), fun hb' => Finset.disjoint_left.1 hdisj hb' hb⟩
  · exact fun hb => (Finset.mem_union.1 (h1.2 hb.1)).resolve_right hb.2

variable {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {j : ℕ} {i : Fin j}
  {f : ScaleForms N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} {h : Fin j → Form1 N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} {A' : σ.outerBonds Λ → LieSpace S.P.hG}

/-- **The outer field at a bond** is at most the outer variable and `5g⁻¹‖𝐇‖`. -/
theorem OuterArgs.norm_outerField_le (hA : S.OuterArgs Λ hmw hC i f h A') (b : Bd S.seqDom n) (hb : b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) :
    ‖val (S.outerField Λ A' ⟨_, hb⟩)‖ ≤ ‖val (A' ⟨_, hb⟩)‖ + 5 * (S.g⁻¹ * ‖val (S.boundaryFieldAt b)‖) := by
  have h1 := RepArgs.outerAt_ofBackground (hG := S.P.hG) (a := 0) (U := fun _ _ => 1) (ϑ := (H.ϑ n).toReal) (Sb := S.castBonds S.boundaryBonds) (Tb := S.castBonds ↑(C.fluctTestBonds hk σ.region))
    (H := S.boundaryFieldAt) (b := b) (c := fineRec hmw hC b) (hA.fluct b hb) (hA.field b hb) hA.g_pos (hA.fluct_le _) (hA.field_le _)
  have h2 : (RepArgs.ofBackground S.P.hG 0 (fun _ _ => 1) h).field i (fineRec hmw hC b) = val (S.boundaryFieldAt b) := (RepArgs.field_ofBackground ..).trans (hA.field b hb)
  have h3 := RepArgs.norm_outerAt_le (hG := S.P.hG) (x := RepArgs.ofBackground S.P.hG 0 (fun _ _ => 1) h) (ϑ := (H.ϑ n).toReal) (Sc := S.castBonds S.boundaryBonds) (Tc := S.castBonds ↑(C.fluctTestBonds hk σ.region))
    (b := b) hA.g_pos ⟨(hA.fluct b hb).symm ▸ LieSpace.val_mem _, (hA.fluct b hb).symm ▸ hA.fluct_le _, h2.symm ▸ hA.field_le _⟩ zero_le_one (adBound_one le_rfl)
  have h4 : ‖f (i + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ = ‖val (A' ⟨_, hb⟩)‖ := congrArg norm (hA.fluct b hb)
  rw [h1, h2, h4, one_mul] at h3
  rw [outerField_eq_bondMap b hb]
  exact h3

/-- **The outer field of a step as a small field**, for an outer variable at most `φ₂` and a boundary field at most `d`. -/
theorem OuterArgs.outerField_mem_smallFd (hA : S.OuterArgs Λ hmw hC i f h A') {φ₂ d tout : ℝ} (hφ : ∀ u, ‖val (A' u)‖ ≤ φ₂) (hd : ∀ b, ‖val (S.boundaryField b)‖ ≤ d) (ht : 0 < tout)
    (hlt : φ₂ + 5 * (S.g⁻¹ * d) < tout) : WalkFamilies.ActStep.formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) (S.outerField Λ A') ∈ SmallFd G (bStarO S.seqDom n \ S.innerSet Λ) tout := by
  refine bondsOf_outerBonds (S := S) (Λ := Λ) ▸ formOf_mem_smallFd S.size_eq _ ht fun u => ?_
  obtain ⟨⟨μ, y⟩, hu⟩ := u
  obtain ⟨y, rfl⟩ := Site.cast_surjective S.size_eq y
  refine (hA.norm_outerField_le (μ, y) hu).trans_lt (lt_of_le_of_lt ?_ hlt)
  exact add_le_add (hφ _) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd _) (inv_pos.2 hA.g_pos).le) (by norm_num))

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
