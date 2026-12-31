module

public import CoreLean.WilsonLoop.Core.OuterOperationArgument
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.ChainJoined

/-!
# The gauge field of the outer pair

Core, `def:evaluation-pairs` and `prop:chain-membership`(iii). The gauge field
of the argument is critical for the old label restricted to the outer part.
The common minimiser gives the base condition on precisely this set.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.StepFrame

open Label Cubes Lattices SeqDom SequenceAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳}
  {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
  {Y : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}

/-- Restrict the critical root and its bounds to the old label, with the
factors of the larger class. Both bounds refer to the same gauge field,
independently of the parameters of the three expansions. -/
theorem outerPieceCritical (hΦ : Φ.HasClass) (hn : StepPairNums Φ)
    (hg : A.IsPieceGeometry) {D : ℓ.ChainDomains} (hs : A.IsPieceStage D)
    (hΩ : ∀ i, Ω i = C.toScales.toTorus (ℓ.Ω i))
    (hY : Y = C.toScales.toTorus A.outerReadingSet)
    {p : PairData Φ.D₀.toSeqDom N} (hp : PairData.IsJoined Φ.Q₀ Φ.ρ Φ.roots .strict p)
    (hj : p.j = n)
    (hl : ∀ i, p.Ω i = C.toScales.toTorus ((A.h𝒳.chainNewSeq A.hL).Ω i))
    (hX : p.X = C.toScales.toTorus ((C.pi n ℓ.ord_le).unionSites D.Y)) :
    Y ⊆ p.X ∧
    selfRoot Φ.c.hG Φ.D₀.toSeqDom n Ω Y p.U ∈
      criticalRoots Φ.c.hG Φ.D₀.toSeqDom Φ.αr Φ.bases ∧
    IsLayerRegular Φ.c.hG Φ.D₀.toSeqDom Φ.ρ.Kreg
      (fun i ↦ Φ.ρ.factor .large n i * Φ.ρ.reg i)
      (selfRoot Φ.c.hG Φ.D₀.toSeqDom n Ω Y p.U).P ∧
    IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr n Ω Y p.U := by
  have hv : Φ.ρ.IsValid N Φ.D₀.toSeqDom.L := hΦ.valid
  have _hL : 28 ≤ Φ.D₀.toSeqDom.L := A.hL
  have hsub : Y ⊆ p.X := by
    rw [hY, hX]
    rcases hg.outerStageDomains (D := D) hs with ⟨-, h₂, h₃, h₄, -⟩
    let π := C.pi n ℓ.ord_le
    refine C.toScales.toTorus_mono (Finset.Subset.trans ?_ (h₂.trans
      (((π.subset_enlargeSites 1 _).trans h₃).trans ((π.subset_enlargeSites 1 _).trans h₄))))
    intro x hx
    exact (Finset.mem_inter.1 (hg.outerPieceSupport (x := x) hx
      (DomainSeq.self_mem_unitCube (D := (A.h𝒳.thirdSetting A.𝔫.toBoundaryParams
        A.hL A.Y₁).D') x))).1
  have hseq (i : ℕ) : Ω i ⊆ p.Ω i := by
    rw [hΩ, hl]
    exact C.toScales.toTorus_mono ((A.h𝒳.Ω_subset_chainOldΩ i).trans
      (chainOldΩ_subset_chainNewΩ (ℓ := ℓ) (P := P.toOperationParams) (𝒳 := 𝒳) i))
  have h0 : Ω 0 = univ := (hΩ 0).trans ℓ.toDomainSeq.toSeqDom.Ω_zero
  have ha (i : ℕ) : Ω (i + 1) ⊆ Ω i := by
    rw [hΩ, hΩ]
    exact C.toScales.toTorus_mono (ℓ.Ω_succ_subset i)
  rcases hp.outerArgumentSegment (S := Φ.D₀.toSeqDom) (Q := Φ.Q₀) (ρ := Φ.ρ)
      (α := Φ.αr) (𝔅 := Φ.bases) (p := p) with ⟨_, _, -, -, hc, hr, -⟩
  have hreg : IsLayerRegular Φ.c.hG Φ.D₀.toSeqDom Φ.ρ.Kreg
      (fun i ↦ Φ.ρ.factor .large n i * Φ.ρ.reg i)
      (selfRoot Φ.c.hG Φ.D₀.toSeqDom n Ω Y p.U).P := by
    refine hr.below (P' := (selfRoot Φ.c.hG Φ.D₀.toSeqDom n Ω Y p.U).P)
      (β := fun i ↦ Φ.ρ.factor .large n i * Φ.ρ.reg i) hj.symm.le
      (fun i _ ↦ hseq i) hsub rfl ?_
    intro i _
    rw [hj]
    exact mul_le_mul_of_nonneg_right (hv.le_large (S := Φ.D₀.toSeqDom) .strict n i)
      (hv.reg_nonneg i)
  refine ⟨hsub, ?_, hreg, ?_⟩
  · exact (restrict_mem_stepRoots (S := Φ.D₀.toSeqDom) (hG := Φ.c.hG) (α := Φ.αr)
      (r := selfRoot Φ.c.hG Φ.D₀.toSeqDom p.j p.Ω p.X p.U) (j := n) (Ω := Ω) (X := Y)
      Φ.bases (criticalRoots_subset_stepRoots (S := Φ.D₀.toSeqDom) (α := Φ.αr)
        (hG := Φ.c.hG) Φ.bases hc)
      ⟨hj.symm.le, h0, fun i _ ↦ ha i, fun i _ ↦ hseq i, hsub⟩).1
  · refine hreg.regularIn (τ := Φ.τr) (fun i hi ↦ hv.factor_mul_nonneg
      (S := Φ.D₀.toSeqDom) .large (l := i) (j := n) hi (hv.reg_nonneg i)) ?_
    intro i hi
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hv.reg_nonneg i)
        (hv.factor_mem (S := Φ.D₀.toSeqDom) .large (l := i) (j := n) hi).2)
      (zero_le_one.trans hv.one_le_Kreg)).trans (hn.Kreg_le i)

/-- The localised common sequence witnesses the base condition for the old
label on the outer set. The gauge field may be continued differently off
the set (`def:evaluation-pairs`(i)). -/
theorem outerPieceBase (hg : A.IsPieceGeometry)
    (hΩ : ∀ i, Ω i = C.toScales.toTorus (ℓ.Ω i))
    (hY : Y = C.toScales.toTorus A.outerReadingSet)
    {U W : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)} {V : Config N C.size}
    {d : ℝ} (hd : d ≤ Φ.nb.η)
    (hU : EqOnBondsIn A.outerReadingSet (U.cast Φ.D₀.size_eq_N0.symm) V)
    (hW : Φ.c.minimiser.IsMinimiserBase Φ.c.hr Φ.c.hG Φ.nb.Kd C.toScales Φ.nb.ϱ Φ.nb.ε d
      n (A.h𝒳.commonSeqOn A.𝔫.toBoundaryParams A.hL A.Y₁).Ω A.outerReadingSet
      V (W.cast Φ.D₀.size_eq_N0.symm)) :
    Φ.bases.holds n Ω Y U W := by
  let D := A.h𝒳.commonSeqOn A.𝔫.toBoundaryParams A.hL A.Y₁
  refine ⟨D.Ω, A.outerReadingSet, hg.outerReadingDomains (R := Φ.R₁) Φ.D₀
    (Ω := Ω) (Y := Y) hΩ hY, hY.subset, ?_⟩
  exact (hW.mono (η' := Φ.nb.η) (j' := n) (Λ' := D.Ω) (X' := A.outerReadingSet)
    hd le_rfl (fun _ _ ↦ Finset.Subset.refl _) (Finset.Subset.refl _)).congr
      (U' := U.cast Φ.D₀.size_eq_N0.symm) (W' := W.cast Φ.D₀.size_eq_N0.symm)
      hU (fun _ _ ↦ rfl)

end CoreLean.WilsonLoop.StepFrame

end
