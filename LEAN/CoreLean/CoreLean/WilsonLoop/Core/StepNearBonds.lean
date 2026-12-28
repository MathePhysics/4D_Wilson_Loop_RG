module

public import CoreLean.WilsonLoop.Core.ComponentGeometry
public import CoreLean.WilsonLoop.Core.InnerMean
public import CoreLean.WilsonLoop.Core.OuterFieldLink
public import CoreLean.WilsonLoop.Core.StepSet
public import CoreLean.WilsonLoop.Core.StepTermSets

@[expose] public section

/-!
# The bonds of the outer variable near the inner region

Core (`BALABAN_CORE.tex`), `lem:inner-mean` and `prop:inner-pairs`: the outer variable is at most `ϑ_n/(K_mg_n)` at the bonds of `𝖻^∂(Λ_{n+1})`, and every other outer bond is at a
distance of at least `LMR_{n+1}` units from the inner bonds. So the set `𝖻^∂(Λ_{n+1})` is the set of the near bonds in the conditions of the inner integral.

* `HistoryTests.BoundaryChangeStep.nearRecs`: the bonds of `𝖻^∂(Λ)` in the lattice of the fields.
* `HistoryTests.BoundaryChangeStep.mem_nearRecs_of_dF_lt`: **an outer bond within `t` units of an inner bond is a near bond**, for `t < LMR_{n+1}`.
* `HistoryTests.BoundaryChangeStep.stepOuter_of`: **the bounds of the outer variable of a step.**
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
  (Λ : Finset (C.r (n + 1) hk).Idx) {mw : ℕ} (hmw : mw ≤ (oldSeq S.seqDom n).mM) (hC : RetainedBaseCells (oldSeq S.seqDom n) mw)

namespace HistoryTests.BoundaryChangeStep

/-- **The outer bonds of `𝖻^∂(Λ)`**, in the lattice of the fields. -/
def nearRecs : Set (Fin 4 × Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))) :=
  {e | ∃ b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ),
    (b.1, b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) ∈ C.bondsAtBoundary hk σ.region Λ ∧ fineRec hmw hC b = e}

variable {S Λ hmw hC}

/-- **An outer bond near an inner bond is a bond of `𝖻^∂(Λ)`** (Core, `lem:inner-mean`, "The other bonds"). -/
theorem mem_nearRecs_of_dF_lt {t : ℕ} (ht : t + 1 ≤ C.M * C.R (n + 1) * C.L) {b₀ : Bd S.seqDom n} (hb₀ : b₀ ∈ S.innerSet Λ) {c : SequenceIndex.LBond (walkSeq S.seqDom n mw hmw hC)}
    (hc : key S.seqDom n b₀ = c.1) {b : Bd S.seqDom n} (hb : b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) {c' : SequenceIndex.LBond (walkSeq S.seqDom n mw hmw hC)}
    (hc' : key S.seqDom n b = c'.1) (h : (walkSeq S.seqDom n mw hmw hC).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < t) : fineRec hmw hC b ∈ S.nearRecs Λ hmw hC := by
  refine ⟨b, hb, ?_, rfl⟩
  obtain ⟨μ, y⟩ := b₀
  obtain ⟨μ', y'⟩ := b
  obtain ⟨y, rfl⟩ := Site.cast_surjective ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le) y
  obtain ⟨y', rfl⟩ := Site.cast_surjective ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le) y'
  have e1 : ∀ (μ : Fin 4) (y : Site (C.cellNum n)), ((μ, (y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)).cast S.size_eq) : Fin 4 × Site (C.L * C.cellNum (n + 1))) =
      C.unitBond n hk (μ, y) := fun μ y => by rw [Scales.unitBond_apply, Site.cast_cast]
  have hb1 : C.unitBond n hk (μ, y) ∈ C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ) := e1 μ y ▸ hb₀
  have hb2 : C.unitBond n hk (μ', y') ∈ C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ) := e1 μ' y' ▸ hb
  obtain ⟨hΩ, hΛ⟩ := Scales.mem_unitStarBondsOut.1 hb2
  have hx : ∀ {μ : Fin 4} {y : Site (C.cellNum n)} {c : SequenceIndex.LBond (walkSeq S.seqDom n mw hmw hC)},
      key S.seqDom n (μ, y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)) = c.1 →
        (WalkFamilies.cm c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm = (C.cells n hk.le).centre y := fun {μ y c} hc => by
    refine Scales.emb_injective ?_
    refine ((ℓ.step σ S.hLR).toDomainSeq.ef_eq_emb _).symm.trans (Eq.trans ?_ ((ℓ.step σ S.hLR).toDomainSeq.levelPoint_cast hk.le y))
    exact (BlockFormDirichlet.LayerBump.ef_initialFine _ c).trans (congrArg (fun p => p.2.1) hc).symm
  dsimp only
  rw [Site.cast_cast_symm]
  by_contra hbdry
  have h1 := CubeSystem.side_lt_dinf_of_notMem_bondsAtBoundary (Scales.mem_unitStarBondsIn.1 hb1).2 hΩ hΛ hbdry
  refine lt_asymm h (S.lt_dF_of_lt_dinf ?_)
  rw [hx hc, hx hc']
  refine lt_of_lt_of_le ?_ h1
  rw [C.r_side, pow_succ', ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right ht (pow_pos C.L_pos n)

omit [NeZero N] in
/-- **The bounds of the outer variable of a step**: with the values of the arguments of the new boundary term, the outer variable is at most `φ₂` at every outer bond and at most `φ₁` at
the bonds of `𝖻^∂(Λ)`. -/
theorem stepOuter_of {j : ℕ} {i : Fin j} {f : ScaleForms N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}
    {h : Fin j → Form1 N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} {A' : σ.outerBonds Λ → LieSpace S.P.hG} {φ₁ φ₂ : ℝ} (hA : S.OuterArgs Λ hmw hC i f h A')
    (h₂ : ∀ u, ‖val (A' u)‖ ≤ φ₂) (h₁ : ∀ b ∈ C.bondsAtBoundary hk σ.region Λ, ∀ hb : C.unitBond n hk b ∈ σ.outerBonds Λ, ‖val (A' ⟨_, hb⟩)‖ ≤ φ₁) :
    StepOuter G S.g φ₁ φ₂ i {e | ∃ b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ), fineRec hmw hC b = e} (S.nearRecs Λ hmw hC) f where
  mem := by
    rintro _ ⟨b, hb, rfl⟩
    exact (hA.fluct b hb).symm ▸ LieSpace.val_mem _
  small := by
    rintro _ ⟨b, hb, rfl⟩
    exact (hA.fluct b hb).symm ▸ hA.fluct_le _
  far := by
    rintro _ ⟨b, hb, rfl⟩
    exact (hA.fluct b hb).symm ▸ h₂ _
  near := by
    rintro _ ⟨b, hb, hbd, rfl⟩
    have e : C.unitBond n hk (b.1, b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) = (b.1, b.2.cast S.size_eq) := by
      rw [Scales.unitBond_apply, Site.cast_cast]
    have h3 := h₁ _ hbd (e ▸ hb)
    refine ((congrArg norm (hA.fluct b hb)).le.trans (le_of_eq ?_)).trans h3
    exact congrArg (fun u => ‖val (A' u)‖) (Subtype.ext e.symm)

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
