module

public import CoreLean.RemWeightAlg
public import CoreLean.RemEmb
public import CoreLean.RetainedUnitLatticeStageC

@[expose] public section

/-! # `Δ₁ = Δ(𝐔) − Δ'_π − Δ^{(2)}_π` is symmetric

`eq:fluctuation-weight` expands `½⟨H₁𝔟, Δ₁H₁𝔟⟩` in `𝔟 = ΛB − ΛhD̃(B)`, using `⟨x, Δ₁y⟩ = ⟨y, Δ₁x⟩`: `Δ(𝐔)` is
symmetric on the forms with values in `𝔤^c` (`pair1_hessOp_symm`), `Δ'_π` is a symmetrised operator
(`deltaPiFor_symm`), and `Δ^{(2)}_π = 𝒫^TΔ^{(2)}𝒫` with `𝒫^T` the transpose of `𝒫` (`dirichletPcalT_transpose`) and
`Δ^{(2)}` symmetric (`dirichletDelta2_symm`).
* `gammaOp_symm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete ConcretePairing WalkLocal
  CompressedInverse SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- **`Δ₁` is symmetric** on the forms with values in `𝔤^c`, at `(U, J(U))` on the torus, where the scalar Green
operator and the block inverse of `𝒫` exist and `Δ^{(2)}` is symmetric. -/
theorem gammaOp_symm (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (hK0 : SequenceSymmetry.UnitG' S hG (⟨fun _ => True, logM, U, current (aC S) hG U, 1,
      S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))⟩ : Data S N))
    (hKD : SFBounds.UnitMD S hG (⟨fun _ => True, logM, U, current (aC S) hG U, 1,
      S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))⟩ : Data S N))
    (h2 : ∀ A C : Form1 N (SequenceAverages.N0 S),
      pairForm1 (aC S) (dirichletDelta2 hG Set.univ U (current (aC S) hG U) A) C =
        pairForm1 (aC S) A (dirichletDelta2 hG Set.univ U (current (aC S) hG U) C))
    {X Y : Form1 N (SequenceAverages.N0 S)} (hX : ∀ μ x, X μ x ∈ G.lieC) (hY : ∀ μ x, Y μ x ∈ G.lieC) :
    pairForm1 (aC S) X (GammaOp hG U Y) = pairForm1 (aC S) Y (GammaOp hG U X) := by
  set J := current (aC S) hG U
  set d : Data S N := ⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))⟩
  have hH : pairForm1 (aC S) X (hessLin (aC S) hG (aC_ne S) U Y) =
      pairForm1 (aC S) Y (hessLin (aC S) hG (aC_ne S) U X) := by
    rw [pairForm1_apply, pairForm1_apply]
    exact pair1_hessOp_symm (aC S) hG (aC_ne S) U hX hY
  have hP : ∀ (d' : Data S N), pairForm1 (aC S) X (dirichletDeltaPi S hG d' Y) =
      pairForm1 (aC S) Y (dirichletDeltaPi S hG d' X) := fun d' => by
    unfold dirichletDeltaPi
    rw [pairForm1_symm (aC S) X, deltaPiFor_symm]
  have h2s : pairForm1 (aC S) X (dirichletDelta2pi hG Set.univ U J Y) =
      pairForm1 (aC S) Y (dirichletDelta2pi hG Set.univ U J X) := by
    unfold dirichletDelta2pi
    simp only [LinearMap.comp_apply]
    calc pairForm1 (aC S) X (dirichletPcalT hG d (dirichletDelta2 hG Set.univ U J (dirichletPcal hG d Y)))
        = pairForm1 (aC S) (dirichletPcalT hG d (dirichletDelta2 hG Set.univ U J (dirichletPcal hG d Y))) X :=
          pairForm1_symm _ _ _
      _ = pairForm1 (aC S) (dirichletDelta2 hG Set.univ U J (dirichletPcal hG d Y)) (dirichletPcal hG d X) :=
          dirichletPcalT_transpose hG d hK0 hKD _ _
      _ = pairForm1 (aC S) (dirichletPcal hG d Y) (dirichletDelta2 hG Set.univ U J (dirichletPcal hG d X)) :=
          h2 _ _
      _ = pairForm1 (aC S) (dirichletDelta2 hG Set.univ U J (dirichletPcal hG d X)) (dirichletPcal hG d Y) :=
          pairForm1_symm _ _ _
      _ = pairForm1 (aC S) (dirichletPcalT hG d (dirichletDelta2 hG Set.univ U J (dirichletPcal hG d X))) Y :=
          (dirichletPcalT_transpose hG d hK0 hKD _ _).symm
      _ = _ := pairForm1_symm _ _ _
  unfold GammaOp
  simp only [LinearMap.sub_apply, map_sub]
  rw [hH, hP, h2s]

end RetainedUnit
end CoreLean
