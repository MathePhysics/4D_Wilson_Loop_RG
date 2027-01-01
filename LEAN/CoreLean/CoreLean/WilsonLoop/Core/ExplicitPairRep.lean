module

public import CoreLean.WilsonLoop.Core.EvalPairAgree
public import CoreLean.WilsonLoop.Core.EvalPairBridge
public import CoreLean.WilsonLoop.Core.JoinedStepFamily
public import CoreLean.WilsonLoop.Core.RegularRealPoints

/-!
# A pair with the explicit conditions on the lattice of a label

Core, `def:evaluation-pairs`(E1)–(E4): the pairs of the sets `𝔈_j(X; ρ)` are given on the lattice of a sequence of domains, and the operators of the parameter fields read a pair on the bonds of a set of sites. The explicit conditions read the second entry at the interior bonds only, so that it is continued by zero to the other bonds.

* `PairData.onBonds`, `BaseForms.secondForms`: the pair on the bonds of a set of sites, and the forms of its second entry, as functions of the pair and of its forms.
* `ExplicitConditions.isLayerPairRep_onBonds`: the pair on the bonds of the domain has the representative given by the forms.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {R₀ : ℕ} [NeZero R₀]

open Classical in
/-- **A pair on the bonds of a set of sites of the label's lattice** (Core, `def:evaluation-pairs`): the configuration and, at the interior bonds, the second entry of `p`. At the other bonds the second entry is zero, as the explicit conditions do not read it there. -/
def PairData.onBonds (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (p : PairData D₀.toSeqDom N) (Y : Finset (Site C.size)) : PairOn N Y :=
  ⟨fun b ↦ p.Ub b.1.1 (b.1.2.cast D₀.size_eq_N0), fun b ↦ if b.1 ∈ innerBondsIn Y then p.J b.1.1 (b.1.2.cast D₀.size_eq_N0) else 0⟩

/-- The forms of the second entry of a pair, on the lattice of the label. -/
def BaseForms.secondForms (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (F : BaseForms N D₀.toSeqDom) : SecondEntryForms N C.size :=
  (F.toSecondEntryForms.cast D₀.size_eq_N0.symm).offDiag

theorem PairData.toConfig_onBonds (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (p : PairData D₀.toSeqDom N) {Y : Finset (Site C.size)} {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn Y) :
    (PairData.onBonds D₀ p Y).toConfig b.1 b.2 = p.Ub b.1 (b.2.cast D₀.size_eq_N0) :=
  (PairData.onBonds D₀ p Y).toConfig_of_mem hb

theorem PairData.toForm_onBonds (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (p : PairData D₀.toSeqDom N) {Y : Finset (Site C.size)} {b : Fin 4 × Site C.size} (hb : b ∈ innerBondsIn Y) :
    (PairData.onBonds D₀ p Y).toForm b.1 b.2 = p.J b.1 (b.2.cast D₀.size_eq_N0) :=
  ((PairData.onBonds D₀ p Y).toForm_of_mem (innerBondsIn_subset_bondsIn Y hb)).trans (ite_eq_left hb)

/-- **A pair with the explicit conditions is a pair on the bonds of its domain** (Core, `def:evaluation-pairs`): the representative of `PairData.onBonds` is the gauge field of the pair with the forms of the conditions, on the lattice of the label. -/
theorem ExplicitConditions.isLayerPairRep_onBonds (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hG : G.LieInput) (hc : G.carrier ≤ G.complexified) {βd Br CJ ϑ : ℝ} {d ρ₀ ρ₁ : ℕ → ℝ} {p : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom}
    (h : ExplicitConditions D₀.toSeqDom G βd p.Ω p.j p.X d ρ₀ ρ₁ CJ p.Ub p.J p.U F.A F.K F.ψ F.p) (hg : LayerGauges D₀.toSeqDom G Br p.Ω p.j p.X (fun i ↦ ϑ * ρ₀ i) p.U) (hbd : (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).NonnegUpTo p.j)
    (hN : 4 * D₀.toSeqDom.L ^ p.j < SequenceAverages.N0 D₀.toSeqDom) {Ω : ℕ → Finset (Site C.size)} {Y : Finset (Site C.size)} {U : GField G C.size} (hΩ : p.Ω = fun i ↦ C.toTorus (Ω i)) (hX : p.X = C.toTorus Y) (hU : p.U = U.toConfig.cast D₀.size_eq_N0) :
    IsLayerPairRep C G βd Br Ω p.j (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ) (PairData.onBonds D₀ p Y) (SupportField.restrict Y U) (Form1.cast D₀.size_eq_N0.symm F.A) (BaseForms.secondForms D₀ F) := by
  classical
  have hT := D₀.ef_preimage_toTorus Y
  obtain ⟨q, hq⟩ : ∃ q : PairOn N Y, q = PairData.onBonds D₀ p Y := ⟨_, rfl⟩
  have hq₁ : ∀ b ∈ bondsIn Y, q.toConfig b.1 b.2 = p.Ub b.1 (b.2.cast D₀.size_eq_N0) := fun b hb ↦ hq ▸ PairData.toConfig_onBonds D₀ p hb
  have hq₂ : ∀ b ∈ innerBondsIn Y, q.toForm b.1 b.2 = p.J b.1 (b.2.cast D₀.size_eq_N0) := fun b hb ↦ hq ▸ PairData.toForm_onBonds D₀ p hb
  rw [← hq]
  have hin {b : Fin 4 × Site C.size} (hb : b ∈ innerBondsIn Y) : IsInteriorBond D₀.toSeqDom (fineSet D₀.toSeqDom p.X) b.1 (b.2.cast D₀.size_eq_N0) := by
    rw [hX]
    exact (isInteriorBond_fineSet_cast_iff hT).2 hb
  have hJ : ∀ b, q.J b ∈ G.lieC := fun b ↦ by
    rw [hq, PairData.onBonds]
    by_cases hb : b.1 ∈ innerBondsIn Y
    · simp only [hb, if_true]
      exact h.second_mem hG hc (hin hb)
    · simp only [hb, if_false]
      exact (G.lieCSubmodule hG).zero_mem
  have hUb : EqOnBondsOf (fineSet D₀.toSeqDom p.X) p.Ub (q.toConfig.cast D₀.size_eq_N0) := fun μ y hy ↦ by
    obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 y
    rw [hX] at hy
    exact (hq₁ (μ, x) ((cast_mem_bondsOf_fineSet_iff hT).1 hy)).symm.trans (Config.cast_apply_cast _ _ _ _).symm
  have hU' : EqOnBondsOf (fineSet D₀.toSeqDom p.X) p.U (((SupportField.restrict Y U).extend 1).toConfig.cast D₀.size_eq_N0) := fun μ y hy ↦ by
    obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 y
    rw [hX] at hy
    have hb : (μ, x) ∈ bondsIn Y := (cast_mem_bondsOf_fineSet_iff hT).1 hy
    rw [hU, Config.cast_apply_cast, Config.cast_apply_cast]
    simp [GField.toConfig, SupportField.extend_of_mem 1 _ hb, SupportField.restrict]
  have hE : ExplicitConditions D₀.toSeqDom G βd p.Ω p.j p.X d ρ₀ ρ₁ CJ (q.toConfig.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 q.toForm) (((SupportField.restrict Y U).extend 1).toConfig.cast D₀.size_eq_N0) F.A F.K F.ψ F.p := by
    refine h.congr hN hUb (fun μ y hy ↦ ?_) hU' (fun μ y ↦ ?_) fun μ y ↦ ?_
    · obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 y
      rw [hX] at hy
      rw [Form1.cast_apply_cast]
      exact (hq₂ (μ, x) ((isInteriorBond_fineSet_cast_iff hT).1 hy)).symm
    · obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 y
      rw [Config.cast_apply_cast]
      exact (((SupportField.restrict Y U).extend 1) μ x).2
    · obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 y
      rw [Config.cast_apply_cast]
      by_cases hb : (μ, x) ∈ bondsIn Y
      · rw [hq₁ (μ, x) hb]
        exact h.pair_mem μ _
      · rw [PairOn.toConfig, dite_eq_right hb]
        exact G.complexified.one_mem
  have hg' := hg.congr hU'
  rw [hΩ, hX] at hE hg'
  exact IsLayerPairRep.of_explicitConditions_cast D₀ (F := F.toSecondEntryForms) hE
    ((layerGauges_toTorus_iff D₀).1 hg') hJ hbd

end CoreLean.WilsonLoop

end
