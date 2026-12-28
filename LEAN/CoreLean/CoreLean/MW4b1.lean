module

public import CoreLean.MW3

@[expose] public section

/-! # `lem:minimiser-walks`(iv): `Δ^{(2)}` as `Δ^{(2)}_w` with `w = H^T𝐉`

BALABAN_CORE.tex, `lem:minimiser-walks`(iv) (l. 10403) and the definition of `Δ^{(2)}`: `Δ^{(2)}` is the symmetric operator of
`(A₁, A₂) ↦ 2⟨H𝖢^{(2)}(A₁, A₂), 𝐉⟩`; by the transpose identity (`minimiser_transpose`) this is
`2Σ_ca_c⁴tr𝖢^{(2)}(A₁, A₂)(c)w(c)` with `w = (QG_πQ^*)^{-1}QG_π𝐉`, i.e. `Δ^{(2)} = Δ^{(2)}_w` (`delta2D_eq`); and
`𝐉 = D^*_𝐔K + D_𝐔ψ + p = f_{𝔰_𝐉}` (`fSource_second`). So the expansion `Σ_κΔ^{(2)}_κ = Δ^{(2)}_{T𝔰_𝐉}` of (iv), with `T` the
operator expanded by the family of (iii), is an expansion of `Δ^{(2)}`.
* `dataFunctional_comm`, `delta2D_eq`, `fSource_second`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SequenceIndex ConcretePairing SequenceAverages SequenceOperators CompressedInverse PairConcrete
  CriticalSequence

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The functional of the data is symmetric in its two arguments. -/
lemma dataFunctional_comm (w ν : LBond S → Mat) : dataFunctional w ν = dataFunctional ν w := by
  rw [dataFunctional_eq, dataFunctional_eq, pairLB_symm]

/-- **`Δ^{(2)} = Δ^{(2)}_w`** with `w = (QG_πQ^*)^{-1}QG_π𝐉`, at every quadruple. -/
theorem delta2D_eq {G : GaugeGroup N} (hG : G.LieInput) (D : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N) :
    delta2D hG D Φ = delta2w Φ.U (cinv (BlockFormDirichlet.piRet hG S (S.ef '' D))
      (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
        QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)
      (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (gpiD hG D Φ Φ.J))) := by
  set w := cinv (BlockFormDirichlet.piRet hG S (S.ef '' D))
      (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
        QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)
      (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (gpiD hG D Φ Φ.J)) with hw
  have hβ : (C2 S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U).compr₂
        (((pairForm1 (aC S)).flip Φ.J) ∘ₗ ((2 : ℂ) • hpiD hG D Φ)) =
      (C2 S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U).compr₂ (dataFunctional w) := by
    refine LinearMap.ext fun A => LinearMap.ext fun B => ?_
    show pairForm1 (aC S) (((2 : ℂ) • hpiD hG D Φ) (C2 S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U A B)) Φ.J =
      dataFunctional w (C2 S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U A B)
    rw [dataFunctional_comm, hw, minimiser_transpose hG D Φ, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  exact congrArg (fun β => symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) β) hβ

/-- `delta2D_eq` with the layer bonds of `Ω_D`. -/
theorem delta2D_eq_dir {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (Φ : Quad S N) :
    delta2D hG (S.ef ⁻¹' ΩD) Φ = delta2w Φ.U (cinv (BlockFormDirichlet.piRet hG S ΩD)
      (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ
        QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)
      (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (gpiD hG (S.ef ⁻¹' ΩD) Φ Φ.J))) := by
  rw [delta2D_eq hG (S.ef ⁻¹' ΩD) Φ, BlockFormDirichlet.piRet_image hG S ΩD]

/-- **`𝐉 = f_{𝔰_𝐉}`**: the source in divergence form of the second entry `(K, ψ, p)` is `𝐉`. -/
lemma fSource_second (Φ : Quad S N) : fSource Φ.U (Φ.K, Φ.ψ, Φ.p) = Φ.J := by
  show Ds2Lin (PairConcrete.aC S) Φ.U Φ.K + D0L (PairConcrete.aC S) Φ.U Φ.ψ + Φ.p = _
  rw [Ds2Lin_eq]
  rfl

end WalkFamilies
end CoreLean

end
