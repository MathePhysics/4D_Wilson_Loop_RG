module

public import CoreLean.RetainedVectorCommutator
public import CoreLean.SFDirichletSymm

@[expose] public section

/-! Transposes of the physical vector factors on a walk cube. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators ConcretePairing PairConcrete SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- Symmetry of the physical local inverse and its localized factor
follows from the invertibility and locality in the small-field lemma. -/
theorem retained_vector_factor_symmetry {G : GaugeGroup N} (hG : G.LieInput)
    (Ω : Set (Tor (ellT S.L S.mT))) (U V : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (hInv : RetainedPropagatorInvertible hG Ω V)
    (hEq : CubeSmallFieldOperatorAgreement hG (S.ef ⁻¹' Ω) U V) :
    let Glocal := GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω) (aC_ne S)
    let F := HL h * Glocal * HL h
    WalkIdentities.IsAdj (pairForm1 (aC S)) Glocal Glocal ∧
      WalkIdentities.IsAdj (pairForm1 (aC S)) F F := by
  dsimp only
  rw [hEq.vector]
  let d : Data S N := ⟨fun _ => True, logM, V, 0, 1, S.ef ⁻¹' Ω⟩
  have hG' : WalkIdentities.IsAdj (pairForm1 (aC S))
      (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' Ω) (aC_ne S))
      (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' Ω) (aC_ne S)) :=
    fun f g => GsD_symm S hG d hInv.1 hInv.2.1 hInv.2.2 f g
  have hCut : WalkIdentities.IsAdj (pairForm1 (N := N) (aC S)) (HL h) (HL h) :=
    HL_pairForm1_symm (N := N) (aC S) h
  exact ⟨hG', VecCommutatorIII.F_symm _ hCut hG'⟩

end

end CoreLean.WalkLocal
