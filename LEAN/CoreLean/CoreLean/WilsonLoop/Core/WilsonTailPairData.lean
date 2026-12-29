module

public import CoreLean.WilsonLoop.Core.WilsonLocalComplexData
public import CoreLean.WilsonLoop.Core.WilsonTailAtCentre

/-!
# The data of the Wilson tail at a complex pair

The five configurations in `lem:wilson-tail-complex` are minimisers at data which are
formed from the averages of a configuration `𝐔`, from the fields of the components, and for the
third link from three forms.  Near the complement of the component `X` these data agree,
by their definition: no regularity is needed, and nothing is asked of the centres.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.wilsonTailPairAgree`: the agreements.

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-tail`, `def:wilson-part`, `def:chain-pair`(i), (v),
  `def:label-data`(i), (iii), `def:box-pair`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size)

include hX in
/-- **At a pair the data of the Wilson tail agree** (Core, `lem:wilson-tail-complex`,
`def:wilson-part`, `def:chain-pair`(i), (v), `def:label-data`(i), (iii), `def:box-pair`(i)): on the
bonds of the label in `𝖻_X` off `X^{∼-1}` the data of `c₁` are the averages of `𝐔`, and on those in
`X^{∼-1}` the data `𝖵^{(0)}_X[𝐔]` of the component; off the second shrink the latter are the
straight extension of `M^n(𝐔)`; and `V^r_Λ[𝐔]` is `M^n(𝐔)` on the bonds with no end in the box. -/
theorem wilsonTailPairAgree :
    ℓ.WilsonTailPairAgree P.toOperationParams X 𝔫.toBoundaryParams (C.complexAverages U)
      (h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃)
      ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X)
      (ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n)) := by
  have hlab : (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X =
      (h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
        (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X)
          (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) 0 :=
    dite_eq_left hX
  refine ⟨fun i hi c hc hcY ↦ ?_, fun i hi c hc hcX hcI ↦ ?_, fun c hc ↦ ?_⟩
  · refine (DomainSeq.linkData_of_mem hi hc).trans
      (h𝒳.gluedLabelData_bodyDomain hX hL 𝔫 hc fun hc₀ hI hW ↦ ?_)
    obtain ⟨hc', e⟩ := (h𝒳 X hX).pairLabelData_apply_of_mem_oldNbhd hL 𝔫 (𝒵.label X) _
      ((f X).starForms ℓ X) (Nat.zero_le _) hi hc₀ hW
    rw [hlab, e]
    exact (h𝒳 X hX).lastStageData_apply_of_mem hL 𝔫 (mem_inter.2 ⟨hc',
      Scales.bondsWithin_mono (componentInterior_subset X) hI⟩) hW
  · rw [← (h𝒳 X hX).stageLocalSeq_zero hL 𝔫] at hc
    obtain ⟨hc', e⟩ := (h𝒳 X hX).pairLabelData_apply_of_forall_notMem hL 𝔫 (𝒵.label X)
      ((h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s
        (𝒵.box X) (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X)
        (Nat.zero_le _) hi hc fun m hm e hcf ↦ by
          subst e
          exact hcI (Scales.bondsMeeting_mono ((h𝒳 X hX).stageDomain_subset_componentInterior_two
            (Nat.le_add_right _ m) hm) (mem_stageFineBonds.1 hcf).1)
    rw [hlab, e]
    exact (h𝒳 X hX).lastStageData_apply_of_notMem hL 𝔫 (mem_inter.2 ⟨hc', hcX⟩)
      (fun h ↦ hcI ((h𝒳 X hX).boxBonds_subset_bondsMeeting_componentInterior_two hL h))
      fun h ↦ hcI (Scales.bondsMeeting_mono
        (h𝒳 X hX).oldNbhd_one_subset_componentInterior_two h)
  · exact CubeTestParams.boxPairBackground_apply_of_notMem (Scales.mem_outerBonds.1 hc).2

end Label.AreSmallOld

end CoreLean.WilsonLoop
