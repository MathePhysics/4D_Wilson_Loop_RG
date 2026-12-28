module

public import CoreLean.WilsonLoop.Core.StepTermZones
public import CoreLean.WilsonLoop.Core.FieldArgAdmissible
public import CoreLean.WilsonLoop.Core.StepLayerSets

@[expose] public section

/-!
# The arguments of a step are admissible for the fields of its potentials

Core (`BALABAN_CORE.tex`), `cor:step-argument-admissible`: the ranged fields in the potentials of the old terms with a domain `Y` which is collected into `X` are formed at the arguments of the
new term of `X`. The walks of these fields read the argument at the sites of `Y`, which lie with their neighbours in the zone of the term.

* `HistoryTests.BoundaryChangeStep.isReadable_gset_boundZone`: the sites of `Y` are readable in the zone of `X`.
* `HistoryTests.BoundaryChangeStep.exists_collected_admissible`: **the admissibility**, in the form of `HistoryTests.BoundaryChangeStep.stepParts`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps

variable {N : ℕ} [NeZero N]

namespace HistoryTests.BoundaryChangeStep

/-- **The sites of a domain `Y` which is collected into `X` are readable in the zone of the term of `X`.** -/
theorem isReadable_gset_boundZone {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
    {S : H.BoundaryChangeStep eM₁ R₂ σ} (hj : n + 1 ≤ S.seqDom.k) {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx} {Y : Finset (scaleGrid S.seqDom n).Idx}
    (hY : coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) : IsReadable S.seqDom (S.boundZone k X) (S.seqDom.ef ⁻¹' gset S.seqDom n Y) := by
  refine isReadable_readZone (S := S.seqDom) hk.le fun y hy z hz => Finset.mem_coe.2 (mem_termSites.2 (((ℓ.step σ S.hLR).mem_boundarySupport).2 (Or.inl ?_)))
  exact cast_mem_unionSites_of_dinf (hj := hj) ((coarseSet_eq_activityCentre hj Y).ge.trans hY) ((ef_mem_gset_iff (S := S.seqDom) (Nat.le_of_succ_le hj)).1 hy)
    (hz.trans (Nat.mul_pos (by norm_num) (stepGrid S.seqDom (Nat.le_of_succ_le hj)).side_pos))

/-- **The arguments of a step are admissible for the walks of the ranged fields** (Core, `cor:step-argument-admissible`), on every domain `Y` which is collected into `X`. -/
theorem exists_collected_admissible (G : GaugeGroup N) [CompactSpace G.carrier] (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
      ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}
        {rM : ℝ} {F : WalkNums} {hj : n < S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
        [Fact (S.seqDom.IsWide S.seqDom.collarDomain)] {Q : PairSetting hG S.seqDom} {U : Config N (SequenceAverages.N0 S.seqDom)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
        (O : StepObjs hG rM F hj hmw hC S.seqDom.collarDomain Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇),
      C.L = R₀.L → 10 * C.L ^ C.eM < C.L ^ C.mT → (24 + 2 * F.RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM → 6 * C.L * (21 * C.L) * C.L ^ m₁ ≤ C.L ^ mw →
      F.RW ≠ F.RX → ∀ {cG' : ℝ}, 0 < cG' → cG' ≤ F.cE → F.ccube ≤ 1 / 48 → 0 < γ → ∀ {βd : ℝ}, F.β ≤ βd → βd < 1 →
      ∀ {t n' γ₀ : ℝ}, ((2 * F.RW + 20) * C.L * (C.L : ℝ) ^ mw + 2 * (C.L : ℝ) ^ m₁) * t ≤ c5' →
        2 * (C.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * C.L * (C.L : ℝ) ^ mw + 2 * (C.L : ℝ) ^ m₁) * t + (C.L : ℝ) ^ 2 * (1 + 1) * n' < cG' →
        16 * (C.L : ℝ) ^ 3 * (1 + 1) * γ₀ < γ →
      ∀ {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx} {Y : Finset (scaleGrid S.seqDom n).Idx}, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) →
      ∀ {j : ℕ} {x : RepArgs N (SequenceAverages.N0 S.seqDom) j}, x.IsBase G → x.LieForms G →
        IsStepArg hG S.seqDom (S.fieldZone k X) (S.formZone k X) βd t n' γ₀ x.U x.A x.K x.ψ x.p →
          WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) (S.seqDom.ef ⁻¹' gset S.seqDom n Y)
            (RepArgs.quad (T := WalkFamilies.walkSeq S.seqDom n mw hmw hC) x) := by
  obtain ⟨c5', B2', m₁, h5, hB2, Hf⟩ := exists_field_admissible G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, h5, hB2, ?_⟩
  intro C H n hk eM₁ R₂ ℓ σ S rM F hj mw hmw hC _ Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ O hL hMT hMw hm₁ hRW cG' hcG hcE hcu hγ βd hβ hβ1 t n' γ₀ e1 e2 e3 k X Y hY j x hb hl hs
  have hΩ : S.seqDom.Ω (n + 2) = ∅ := by
    change C.toScales.toTorus ((ℓ.step σ S.hLR).Ω (n + 2)) = ∅
    rw [(ℓ.step σ S.hLR).Ω_of_lt (n + 2) (Nat.lt_succ_self _)]
    exact Scales.toTorus_empty
  have hMw' : (20 + 2 * F.RW) * C.L * C.L ^ mw ≤ C.L ^ C.eM := by
    refine le_trans ?_ hMw
    rw [mul_assoc, mul_assoc, mul_comm C.L]
    exact Nat.mul_le_mul_right _ (by omega)
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  refine Hf O hL hΩ hMT hMw' hm₁ hRW hcG hcE hcu hγ hβ hβ1 (isCubeUnion_readZone (S := S.seqDom) hk.le _)
    ((ℓ.step σ S.hLR).isWalkSupport_support (Nat.succ_pos n) hk.le hMw) e1 ?_ ?_ hb hl hs (isReadable_gset_boundZone hj hY)
  · rw [h1]; exact e2
  · rw [h1]; exact e3

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
