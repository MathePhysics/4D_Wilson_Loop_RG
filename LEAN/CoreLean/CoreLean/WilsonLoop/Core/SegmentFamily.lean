module

public import CoreLean.WilsonLoop.Core.ChainMembership
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Core.SegmentAnalytic

/-!
# The forms of a pair of a chain along the segment to its real pairs

Core, `prop:chain-membership`(iii), `def:evaluation-pairs`: the pairs of the constructions are joined to real pairs by a holomorphic family.  `ExplicitConditions.of_isExcessOn` gives the explicit conditions of one configuration `e^{ia₀𝔡}𝐔` with the forms of the argument `𝐔` and of the excess `𝔡`.  Here
these forms are taken along a family: they are holomorphic where the forms of the argument and of the excess are, and real near a parameter at which they are.

## Main statements

* `BaseForms.withExcess`: the forms of `e^{ia₀𝔡}𝐔`.
* `formsAnalyticAt_withExcess`, `formsReal_withExcess`.
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField Transports LatticePaths LatticeKappa Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {hD₀ : C.eM ≤ C.mT} {R₀ : ℕ} [NeZero R₀]

/-- **The forms of `e^{ia₀𝔡}𝐔`** (Core, `prop:membership-chain`): `𝐔 = e^{ia₀A'}U` has the forms `P`, and `𝔡` is an excess with the second forms `F`. -/
def BaseForms.withExcess (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) (P : BaseForms N D₀.toSeqDom) (A' 𝔡 : Form1 N C.size) (F : SecondEntryForms N C.size) : BaseForms N D₀.toSeqDom :=
  { P with
    A := Form1.cast D₀.size_eq_N0 (movedForm (C.spacing 0) 𝔡 A')
    K := P.K + (F.cast D₀.size_eq_N0).K
    p := P.p + (F.cast D₀.size_eq_N0).p }

variable (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) {Y : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {X : Finset (Site C.size)} {P : ℂ → BaseForms N D₀.toSeqDom} {A' 𝔡 : ℂ → Form1 N C.size} {F : ℂ → SecondEntryForms N C.size}

/-- **The forms of a pair of a chain are holomorphic** where the forms of the argument and of the excess are (Core, `prop:chain-membership`(iii)). -/
theorem formsAnalyticAt_withExcess (hXY : C.toTorus X ⊆ Y) {z₀ : ℂ} (hP : FormsAnalyticAt Y P z₀) (hA : ∀ z, (P z).A = Form1.cast D₀.size_eq_N0 (A' z)) (h𝔡 : ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ 𝔡 z b.1 b.2) z₀)
    (hF : SecondEntryForms.IsAnalyticOn X F z₀) (hs : ∀ b ∈ bondsIn X, C.spacing 0 * ‖𝔡 z₀ b.1 b.2‖ + C.spacing 0 * ‖A' z₀ b.1 b.2‖ ≤ 1 / 16) :
    FormsAnalyticAt (S := D₀.toSeqDom) (C.toTorus X) (fun z ↦ (P z).withExcess D₀ (A' z) (𝔡 z) (F z)) z₀ := by
  have hX := D₀.ef_preimage_toTorus X
  have hfin : fineSet D₀.toSeqDom (C.toTorus X) ⊆ fineSet D₀.toSeqDom Y := fun x hx ↦ hXY hx
  have hsite (y : Site (SequenceAverages.N0 D₀.toSeqDom)) : ∃ x : Site C.size, x.cast D₀.size_eq_N0 = y := Site.cast_surjective _ y
  constructor
  · intro μ y hy
    obtain ⟨x, rfl⟩ := hsite y
    have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy
    have hA₁ := hP.A μ _ ⟨hfin hy.1, hfin hy.2⟩
    simp only [hA, Form1.cast_apply_cast] at hA₁
    simp only [BaseForms.withExcess, Form1.cast_apply_cast]
    exact analyticAt_movedForm (C.spacing_pos 0) (h𝔡 _ hb) hA₁ (by linarith only [hs _ hb, Real.log_two_gt_d9])
  · intro μ ν y hne hy
    obtain ⟨x, rfl⟩ := hsite y
    refine (hP.K μ ν _ hne (plaqIn_mono D₀.toSeqDom hfin hy)).add ?_
    simp only [SecondEntryForms.cast_K_apply_cast]
    exact hF.K x μ ν ((plaqIn_fineSet_cast_iff hX).1 hy)
  · exact fun y hy ↦ hP.ψ y (hfin hy)
  · intro μ y hy
    obtain ⟨x, rfl⟩ := hsite y
    refine (hP.p μ _ (WalkFamilies.isInteriorBond_mono hfin hy)).add ?_
    simp only [SecondEntryForms.cast_p_apply_cast]
    exact hF.p _ ((isInteriorBond_fineSet_cast_iff hX).1 hy)
  · exact fun μ y hy ↦ hP.base μ y ⟨hfin hy.1, hfin hy.2⟩

/-- **The forms of a pair of a chain are real** where the forms of the argument and of the excess are (Core, `prop:chain-membership`(iii)). -/
theorem formsReal_withExcess (hG : G.LieInput) (hXY : C.toTorus X ⊆ Y) {P : BaseForms N D₀.toSeqDom} {A' 𝔡 : Form1 N C.size} {F : SecondEntryForms N C.size} (hP : FormsReal G Y P) (hA : P.A = Form1.cast D₀.size_eq_N0 A')
    (h𝔡 : ∀ b ∈ bondsIn X, 𝔡 b.1 b.2 ∈ G.lie) (hF : F.IsRealOn G X) (hs : ∀ b ∈ bondsIn X, C.spacing 0 * ‖𝔡 b.1 b.2‖ + C.spacing 0 * ‖A' b.1 b.2‖ < 1 / 10) : FormsReal (S := D₀.toSeqDom) G (C.toTorus X) (P.withExcess D₀ A' 𝔡 F) := by
  have hX := D₀.ef_preimage_toTorus X
  have hfin : fineSet D₀.toSeqDom (C.toTorus X) ⊆ fineSet D₀.toSeqDom Y := fun x hx ↦ hXY hx
  have hsite (y : Site (SequenceAverages.N0 D₀.toSeqDom)) : ∃ x : Site C.size, x.cast D₀.size_eq_N0 = y := Site.cast_surjective _ y
  constructor
  · intro μ y hy
    obtain ⟨x, rfl⟩ := hsite y
    have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy
    have hA₁ : A' μ x ∈ G.lie := by
      have h := hP.A μ _ ⟨hfin hy.1, hfin hy.2⟩
      rwa [hA, Form1.cast_apply_cast] at h
    have h₂ : movedForm (C.spacing 0) 𝔡 A' μ x ∈ G.lie := movedForm_mem_lie hG (C.spacing_pos 0) (h𝔡 (μ, x) hb) hA₁ (hs (μ, x) hb)
    change Form1.cast D₀.size_eq_N0 (movedForm (C.spacing 0) 𝔡 A') μ (x.cast D₀.size_eq_N0) ∈ G.lie
    rwa [Form1.cast_apply_cast]
  · intro μ ν y hne hy
    obtain ⟨x, rfl⟩ := hsite y
    refine hG.add_mem _ (hP.K μ ν _ hne (plaqIn_mono D₀.toSeqDom hfin hy)) _ ?_
    rw [SecondEntryForms.cast_K_apply_cast]
    exact hF.K x μ ν ((plaqIn_fineSet_cast_iff hX).1 hy)
  · exact fun y hy ↦ hP.ψ y (hfin hy)
  · intro μ y hy
    obtain ⟨x, rfl⟩ := hsite y
    refine hG.add_mem _ (hP.p μ _ (WalkFamilies.isInteriorBond_mono hfin hy)) _ ?_
    rw [SecondEntryForms.cast_p_apply_cast]
    exact hF.p _ ((isInteriorBond_fineSet_cast_iff hX).1 hy)
  · exact fun μ y hy ↦ hP.base μ y ⟨hfin hy.1, hfin hy.2⟩

end CoreLean.WilsonLoop
