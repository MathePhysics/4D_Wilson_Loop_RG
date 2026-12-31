module

public import CoreLean.WilsonLoop.Core.DeepPairs
public import CoreLean.WilsonLoop.Core.GluedFamilyPair
public import CoreLean.WilsonLoop.Lattice.CurrentLie

/-!
# Real forms for the half minimiser

Core `def:local-divergence-form` allows complex forms in (E4) of
`prop:membership-chain`(c). Since the current is real, their Hermitian
parts suffice for `ZoneRep.innerCentreOfLayers` with the same factors.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}
  {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM he R}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)}
  {β CJ : ℝ} {d ρ₀ ρ₁ : ℕ → ℝ} {U : GField G C.size} {F : SecondEntryForms N C.size}

/-- Real forms of the same size on the same domain. -/
theorem ZoneRep.innerRealForms (hG : G.LieInput)
    (h : ZoneRep D G β Ω j X d ρ₀ ρ₁ CJ U.toConfig
      (current (C.spacing 0 : ℂ) hG U.toConfig) U.toConfig 0 F) :
    ∃ F' : SecondEntryForms N C.size,
      ZoneRep D G β Ω j X d ρ₀ ρ₁ CJ U.toConfig
        (current (C.spacing 0 : ℂ) hG U.toConfig) U.toConfig 0 F' ∧
      (∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → F'.K μ ν x ∈ G.lie) ∧
      (∀ x ∈ X, F'.ψ x ∈ G.lie) ∧ ∀ b ∈ innerBondsIn X, F'.p b.1 b.2 ∈ G.lie := by
  let f := F.cast D.size_eq_N0
  let A : BaseForms N D.toSeqDom := ⟨Form1.cast D.size_eq_N0 (0 : Form1 N C.size),
    f.K, f.ψ, f.p, 0⟩
  let g : SecondEntryForms N (SequenceAverages.N0 D.toSeqDom) :=
    ⟨fun μ ν x ↦ matLine (f.K μ ν x) 0, fun x ↦ matLine (f.ψ x) 0,
      fun μ x ↦ matLine (f.p μ x) 0⟩
  let F' := g.cast D.size_eq_N0.symm
  have he : F'.cast D.size_eq_N0 = g := SecondEntryForms.cast_cast_symm _ _
  have hX := D.ef_preimage_toTorus X
  have hreal {M : Matrix (Fin N) (Fin N) ℂ} (hM : M ∈ G.lieC) : matLine M 0 ∈ G.lie := by
    simpa only [Complex.ofReal_zero] using matLine_real hG hM 0
  refine ⟨F', ?_, ?_, ?_, ?_⟩
  · unfold ZoneRep
    rw [he]
    refine h.hermitian (F := A) hG ?_
    intro μ x
    obtain ⟨x,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    rw [Form1.cast_apply_cast]
    exact current_mem_lie_of_isGField hG rfl U.isGField_toConfig μ x
  · intro x μ ν hn hx
    rw [← SecondEntryForms.cast_K_apply_cast D.size_eq_N0, he]
    exact hreal (h.K_mem μ ν _ hn ((plaqIn_fineSet_cast_iff hX).2 hx))
  · intro x hx
    rw [← SecondEntryForms.cast_ψ_apply_cast D.size_eq_N0, he]
    exact hreal (h.ψ_mem _ (D.ef_cast_mem_toTorus_iff.2 hx))
  · rintro ⟨μ,x⟩ hx
    rw [← SecondEntryForms.cast_p_apply_cast D.size_eq_N0, he]
    exact hreal (h.p_mem μ _ ((isInteriorBond_fineSet_cast_iff hX).2 hx))

end CoreLean.WilsonLoop
