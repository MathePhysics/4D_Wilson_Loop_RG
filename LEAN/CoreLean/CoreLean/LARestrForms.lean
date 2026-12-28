module

public import CoreLean.LAPairRepInst
public import CoreLean.LAQuadSub
public import CoreLean.SecondEntry25
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # The forms of a representative restricted to its domain

BALABAN_CORE.tex, `def:local-divergence-form`: the forms `K`, `ψ` of a second entry on `Z` are forms on `Z`. Their
restrictions `restrK`, `restrψ` (zero off the plaquettes, resp. the sites, of `Z`) are forms of the same second entry
(`DivergenceFormsOn.congr_forms`), `K` stays antisymmetric, and both take their values in `𝔤^c` everywhere. With them, the
forms by which the quadruple `q₁` of a representative is moved from its real part lie in `lieCQuadSub`
(`repQuad_restr_mem`), as the holomorphy statements along linear families require.
* `restrK`, `restrψ`, `restrK_agree`, `restrψ_agree`, `restrK_skew`, `restrK_mem`, `restrψ_mem`, `repQuad_restr_mem`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`K` restricted to the plaquettes of `Z`.** -/
def restrK (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) (K : Form2 N (SequenceAverages.N0 S)) :
    Form2 N (SequenceAverages.N0 S) :=
  fun μ ν x => if μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet S Z) μ ν x then K μ ν x else 0

/-- **`ψ` restricted to the sites of `Z`.** -/
def restrψ (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) (ψ : Form0 N (SequenceAverages.N0 S)) :
    Form0 N (SequenceAverages.N0 S) :=
  fun x => if x ∈ RetainedSmallField.fineSet S Z then ψ x else 0

variable {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}

omit [NeZero N] in
theorem restrK_agree (K : Form2 N (SequenceAverages.N0 S)) :
    ∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Z) μ ν x → K μ ν x = restrK S Z K μ ν x :=
  fun μ ν x h hP => by unfold restrK; rw [if_pos ⟨h, hP⟩]

omit [NeZero N] in
theorem restrψ_agree (ψ : Form0 N (SequenceAverages.N0 S)) :
    ∀ x ∈ RetainedSmallField.fineSet S Z, ψ x = restrψ S Z ψ x :=
  fun x hx => by unfold restrψ; rw [if_pos hx]

omit [NeZero N] in
theorem restrK_skew {K : Form2 N (SequenceAverages.N0 S)} (hK : ∀ μ ν x, K ν μ x = -K μ ν x) :
    ∀ μ ν x, restrK S Z K ν μ x = -restrK S Z K μ ν x := by
  intro μ ν x
  unfold restrK
  by_cases h : μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet S Z) μ ν x
  · rw [if_pos h, if_pos ⟨Ne.symm h.1, RetainedSmallField.plaqIn_swap h.2⟩, hK]
  · have h' : ¬ (ν ≠ μ ∧ PlaqIn (RetainedSmallField.fineSet S Z) ν μ x) := fun h' =>
      h ⟨Ne.symm h'.1, RetainedSmallField.plaqIn_swap h'.2⟩
    rw [if_neg h, if_neg h', neg_zero]

theorem restrK_mem {G : GaugeGroup N} (hG : G.LieInput) {K : Form2 N (SequenceAverages.N0 S)}
    (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Z) μ ν x → K μ ν x ∈ G.lieC) :
    ∀ μ ν x, restrK S Z K μ ν x ∈ G.lieC := by
  intro μ ν x
  unfold restrK
  split_ifs with h
  · exact hK μ ν x h.1 h.2
  · exact (G.lieCSubmodule hG).zero_mem

theorem restrψ_mem {G : GaugeGroup N} (hG : G.LieInput) {ψ : Form0 N (SequenceAverages.N0 S)}
    (hψ : ∀ x ∈ RetainedSmallField.fineSet S Z, ψ x ∈ G.lieC) : ∀ x, restrψ S Z ψ x ∈ G.lieC := by
  intro x
  unfold restrψ
  split_ifs with h
  · exact hψ x h
  · exact (G.lieCSubmodule hG).zero_mem

variable (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The forms of the quadruple `q₁` of a representative with the restricted forms lie in `lieCQuadSub`** (see the
module documentation). -/
theorem repQuad_restr_mem {G : GaugeGroup N} (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified)
    (q : RetainedSmallField.PairOn (N := N) S Z) (hqG : ∀ b, q.1 b ∈ G.complexified)
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (hU : ∀ b, U b ∈ G.carrier)
    (A' : RetainedSmallField.XBonds S Z → Mat) (hA' : ∀ b, A' b ∈ G.lieC) {βd γ : ℝ} {j : ℕ}
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (hdiv : RetainedSmallField.DivergenceFormsOn S hG βd Z (supportedConfigValue S (RetainedSmallField.fineSet S Z) U)
      j γ (RetainedSmallField.formValue S Z q.2) K ψ p)
    (hskew : ∀ μ ν x, K ν μ x = -K μ ν x) :
    ((RetainedSmallField.formValue S Z A', restrK S Z K, restrψ S Z ψ,
      (repQuad S n mw hmw' hC q U (restrK S Z K) (restrψ S Z ψ) p).p) :
      Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
        Form1 N (SequenceAverages.N0 (TT))) ∈ lieCQuadSub (S := TT) G hG := by
  have hKr := restrK_mem (Z := Z) hG hdiv.K_mem
  have hψr := restrψ_mem (Z := Z) hG hdiv.ψ_mem
  have hUc : ∀ μ x, supportedConfigValue S (RetainedSmallField.fineSet S Z) U μ x ∈ G.complexified := fun μ x => by
    unfold supportedConfigValue
    split_ifs
    · exact hComplex (hU _)
    · exact G.complexified.one_mem
  have hPc : ∀ μ x, RetainedSmallField.pairConfig S q μ x ∈ G.complexified := fun μ x =>
    RetainedSmallField.pairConfig_mem S hqG μ x
  refine ⟨⟨fun μ x => ?_, fun μ ν x => hKr μ ν x, fun x => hψr x, fun μ x => ?_⟩, fun μ ν x => restrK_skew (Z := Z) hskew ν μ x⟩
  · show RetainedSmallField.formValue S Z A' μ x ∈ G.lieC
    unfold RetainedSmallField.formValue
    split_ifs with h
    · exact hA' _
    · exact (G.lieCSubmodule hG).zero_mem
  · show (if RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x then
        p μ x + (Ds2 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) (restrK S Z K) μ x -
            Ds2 (aC S) (RetainedSmallField.pairConfig S q) (restrK S Z K) μ x) +
          (D0 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) (restrψ S Z ψ) μ x -
            D0 (aC S) (RetainedSmallField.pairConfig S q) (restrψ S Z ψ) μ x)
      else 0) ∈ G.lieC
    split_ifs with hI
    · have h1 := hdiv.p_mem μ x hI
      have h2 := Ds2_mem (aC S) hG hUc hKr μ x
      have h3 := Ds2_mem (aC S) hG hPc hKr μ x
      have h4 := WalkFamilies.Dfw_mem_lieC hG (aC S) hUc hψr μ x
      have h5 := WalkFamilies.Dfw_mem_lieC hG (aC S) hPc hψr μ x
      exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem h1 ((G.lieCSubmodule hG).sub_mem h2 h3))
        ((G.lieCSubmodule hG).sub_mem h4 h5)
    · exact (G.lieCSubmodule hG).zero_mem

end RetainedUnit
end CoreLean
