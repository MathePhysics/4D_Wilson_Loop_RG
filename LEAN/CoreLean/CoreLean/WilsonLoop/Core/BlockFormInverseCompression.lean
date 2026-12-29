module

public import CoreLean.WilsonLoop.Core.LandauOperatorsTendsto
public import CoreLean.WilsonLoop.Core.PairConcreteBridge
public import CoreLean.WilsonLoop.Core.SequenceOperatorsOneLie

/-!
# `(Q G_1 Q^*)⁻¹` at the current `0` is an inverse of composites of compressions

At the current `0` the operator `G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹` of a pair (Core
`def:landau-operators`(iv)) is `G = (Δ_𝖺)⁻¹`, since `Δ'_π` and `Δ^{(2)}` are the operators of forms
linear in the current (`PairConcrete.Data.g1_eq_gs`).  On the torus the compressed inverses are
then the inverses of the compressions to the `𝔤^c`-valued functions
(`GaugeGroup.LieSpace.compressLieC_cinv_piFun`), the `1`-forms being read through the currying
`Form1 N n ≃ (Fin 4 × Site n → M_N(ℂ))`: the compression of `(Q G_1 Q^*)⁻¹` is
`(Q_c (Δ_𝖺)_c⁻¹ Q^*_c)⁻¹` (`PairConcrete.Data.compressLieC_blockFormInverse`).  At the trivial
configuration the operators preserve the `𝔤`-valued functions (`SequenceOperatorsOneLie`), so the
same holds for the real compressions to the `𝔤`-valued `ℓ²` functions
(`PairConcrete.Data.compressL2_blockFormInverse_one`): `(Q G_1 Q^*)⁻¹` at `U = 1` is the inverse
of a composite of real local operators and of the inverse of one, whose symbols are composites and
inverses of symbols (Supplement `S-sec:symbols`, "Symbols").

## Main statements

* `PairConcrete.Data.g1_eq_gs`: at the current `0`, `G_1 = G`.
* `PairConcrete.Data.compressLieC_blockFormInverse`: at the current `0` on the torus, the
  compression of `(Q G_1 Q^*)⁻¹` to `𝔤^c` is `(Q_c (Δ_𝖺)_c⁻¹ Q^*_c)⁻¹`.
* `PairConcrete.Data.compressL2_blockFormInverse_one`: at `U = 1` the same holds for the real
  compressions to `𝔤`.

## References

* Core `def:landau-operators`(iv), `def:unit-form`; Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean.PairConcrete.Data

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse GaugeGroup
  GaugeGroup.LieSpace

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {d : Data S N}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms of the fine lattice. -/
local notation "curryF" => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
  (Site (SequenceAverages.N0 S))

variable {hG} in
/-- **At the current `0`, `G_1` is `G = (Δ_𝖺)⁻¹`** (`dA_sub_deltaPi_sub_delta2pi_eq_dA`). -/
theorem g1_eq_gs (hJ : d.J = 0) : G1 S hG d = Gs S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) := by
  rw [G1, dA_sub_deltaPi_sub_delta2pi_eq_dA hJ]
  rfl

/-- **At the current `0` on the torus, `Q G_1 Q^*` is `Q_c G_c Q^*_c`** with `G_c` the compressed
inverse of `(Δ_𝖺)_c` for `π`, the `1`-forms read through the currying (`g1_eq_gs`,
`cinv_piF1_univ`). -/
theorem Qseq_comp_g1_comp_QseqStar (hJ : d.J = 0) (hΩ : d.ΩD = Set.univ) :
    Qseq S d.inN d.log d.U ∘ₗ G1 S hG d ∘ₗ QseqStar S d.inN d.log d.U =
      (Qseq S d.inN d.log d.U ∘ₗ (curryF).toLinearMap) ∘ₗ
        cinv (piFun hG (Fin 4 × Site (SequenceAverages.N0 S)))
          ((curryF).symm.conj (DA S hG d)) ∘ₗ
        ((curryF).symm.toLinearMap ∘ₗ QseqStar S d.inN d.log d.U) := by
  rw [g1_eq_gs hJ, Gs, show DA S hG d = DeltaA S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) from rfl,
    hΩ, cinv_piF1_univ]
  ext μ : 1
  simp only [LinearMap.comp_apply, LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe]

/-- **At the current `0` on the torus, the compression of `(Q G_1 Q^*)⁻¹` to the `𝔤^c`-valued
functions is `(Q_c (Δ_𝖺)_c⁻¹ Q^*_c)⁻¹`**, the compressions of `Q`, `Δ_𝖺` and `Q^*` to `𝔤^c` (the
`1`-forms read through the currying) and their inverses (`0` where they are not invertible):
`compressLieC_cinv_piFun`, `compressLieC_comp_cinv_piFun_comp`. -/
theorem compressLieC_blockFormInverse (hJ : d.J = 0) (hΩ : d.ΩD = Set.univ) :
    compressLieC hG (blockFormInverse hG S d) =
      Ring.inverse
        (compressLieC hG (Qseq S d.inN d.log d.U ∘ₗ (curryF).toLinearMap) ∘ₗ
          Ring.inverse (compressLieC hG ((curryF).symm.conj (DA S hG d))) ∘ₗ
          compressLieC hG ((curryF).symm.toLinearMap ∘ₗ QseqStar S d.inN d.log d.U)) := by
  rw [blockFormInverse, compressLieC_cinv_piFun, Qseq_comp_g1_comp_QseqStar hG hJ hΩ,
    compressLieC_comp_cinv_piFun_comp]

/-- **At `U = 1` and the current `0` on the torus, the real compression of `(Q G_1 Q^*)⁻¹` to the
`𝔤`-valued functions is `(Q_ℝ (Δ_𝖺)_ℝ⁻¹ Q^*_ℝ)⁻¹`**, for a logarithm with `log 1 = 0`: the
operators preserve the `𝔤`-valued functions (`preservesLie_Qseq_one`, `preservesLie_DeltaA_one`,
`preservesLie_Gs_one`, `preservesLie_QseqStar_one`), so the real compressions are multiplicative
(`compressL2_comp_of_preservesLie`) and the compressed inverses are the inverses of the real
compressions (`compressL2_cinv_piFun`). -/
theorem compressL2_blockFormInverse_one (hU : d.U = 1) (hJ : d.J = 0) (hΩ : d.ΩD = Set.univ)
    (hlog : d.log 1 = 0) :
    compressL2 hG ((blockFormInverse hG S d).restrictScalars ℝ) =
      Ring.inverse
        (compressL2 hG ((Qseq S d.inN d.log 1 ∘ₗ (curryF).toLinearMap).restrictScalars ℝ) ∘ₗ
          Ring.inverse (compressL2 hG (((curryF).symm.conj
            (DeltaA S hG d.inN d.log 1 d.aa Set.univ (aC_ne S))).restrictScalars ℝ)) ∘ₗ
          compressL2 hG (((curryF).symm.toLinearMap ∘ₗ
            QseqStar S d.inN d.log 1).restrictScalars ℝ)) := by
  rw [blockFormInverse, Qseq_comp_g1_comp_QseqStar hG hJ hΩ,
    show DA S hG d = DeltaA S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) from rfl, hU, hΩ]
  have hA := preservesLie_DeltaA_one hG S (inN := d.inN) hlog d.aa (aC_ne S)
  have hQs : PreservesLie G ((curryF).symm.toLinearMap ∘ₗ QseqStar S d.inN d.log 1) :=
    preservesLie_QseqStar_one hG S hlog
  have hGQs : PreservesLie G ((curryF).symm.conj (Gs S hG d.inN d.log 1 d.aa Set.univ (aC_ne S)) ∘ₗ
      (curryF).symm.toLinearMap ∘ₗ QseqStar S d.inN d.log 1) :=
    (preservesLie_Gs_one hG S hlog d.aa (aC_ne S)).comp hQs
  rw [conj_Gs_univ] at hGQs
  rw [compressL2_cinv_piFun hG ((preservesLie_Qseq_one hG S hlog).comp hGQs),
    compressL2_restrictScalars_comp hG _ hGQs, compressL2_restrictScalars_comp hG _ hQs,
    compressL2_cinv_piFun hG hA]

end CoreLean.PairConcrete.Data
