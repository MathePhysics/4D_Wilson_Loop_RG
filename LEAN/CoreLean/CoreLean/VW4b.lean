module

public import CoreLean.VW4a

@[expose] public section

/-! # `lem:vertex-walks`(ii): the `1`-form of `𝔰_A` is `Δ'_π(𝐔, 𝐉)A`

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10206–10207) and `lem:vertex` (l. 3397): with
`𝔰_A = (i[K, λ_A], ψ_s, ½m̃(λ_A))`, `ψ_s` the scalar part of the vertex (`landauDivergencePsi`), the `1`-form
`f_{𝔰_A} = D^*(i[K, λ_A]) + Dψ_s + ½m̃(λ_A)` is `Δ'_π(𝐔, 𝐉)A` (`dirichletDeltaPi_divergence_vertex`). The hypotheses of
that theorem at a configuration of `thm:walks` on the torus: the compressed kernel of `Δ'` is a unit (`unitG'_univ`,
from the unit `Δ_S` of `good_config`, `DeltaP = a₀^{-2}Δ_S`, and the commutation of `Δ_S` with `π`), the block kernel
`Q'G'²Q'^*` is a unit (`UnitMD`, from `scalar_block_inverse_walks_unit_T`), and `π_𝐁Q'f = Q'f` for `πf = f`
(`scalar_average_retained`); `K` antisymmetric and `ψ` `𝔤^c`-valued are the conditions of the good quadruples.
* `unitG'_univ`, `vertex_identity`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse
open SequenceOperators ConcretePairing SFBounds PairConcrete SmallFieldBlocks SequenceSymmetry BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- **The compressed kernel of `Δ'` on the torus is a unit** where `Δ_S` is. -/
theorem unitG'_univ (Φ : Quad S N) (hUc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S Φ.U)) : UnitG' S hG (quadData DD Φ) := by
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have hT1 : IsUnit (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) := hΔ.map ContinuousLinearMap.toLinearMapRingHom
  have hK : IsUnit (CompressedInverse.ckern (piD DD) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))) := by
    rw [Set.preimage_univ]
    unfold CompressedInverse.ckern; rw [WalkLocal.piD_univ]; simpa using hT1
  have hK' := ckern_smul_isUnit (piD DD) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (fun f => piD_idem DD f)
    (inv_ne_zero (pow_ne_zero 2 ha)) hK
  have hcomm := DeltaS_comm_pi S hG Φ.U (Wf S Φ.U) (fun μ x Z => proj_Ad hG (hUc μ x) Z)
    (fun y hy x hx Z => proj_Ad hG (hWS y hy x hx) Z)
  change IsUnit (ckern (piF0 hG DD) (DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1))
  rw [DeltaP_eq, piF0_eq S hG DD]
  refine ckern_mulproj_isUnit (piF0 hG Set.univ) (piD DD) _ (fun f => piF0_idem hG _ f)
    (fun f => piF0_piD_comm hG DD f) (fun f => ?_) hK'
  simp only [LinearMap.smul_apply, map_smul, hcomm]

/-- **`f_{𝔰_A} = Δ'_π(𝐔, 𝐉)A`** at a quadruple with `K` antisymmetric and `ψ` `𝔤^c`-valued whose configuration has the
units of `thm:walks` on the torus. -/
theorem vertex_identity (Φ : Quad S N) (hUc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S Φ.U)) (hMD : UnitMD S hG (quadData DD Φ))
    (hK : ∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) (hψ : ∀ x, Φ.ψ x ∈ G.lieC) (A : Form1 N (SequenceAverages.N0 S)) :
    fSource Φ.U ((fun μ ν x => I • (Φ.K μ ν x * lamD hG DD Φ A x - lamD hG DD Φ A x * Φ.K μ ν x)),
      landauDivergencePsi hG (quadData DD Φ) Φ.K Φ.ψ Φ.p A,
      (1 / 2 : ℂ) • mTilde (aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J (lamD hG DD Φ A)) = deltaPiD hG DD Φ A := by
  have hQ : ∀ f : Form0 N (SequenceAverages.N0 S), piF0 hG (quadData DD Φ).ΩD f = f →
      piB S hG (quadData DD Φ).ΩD (Qpseq S (quadData DD Φ).inN (quadData DD Φ).log (quadData DD Φ).U f) =
        Qpseq S (quadData DD Φ).inN (quadData DD Φ).log (quadData DD Φ).U f := fun f hf =>
    scalar_average_retained S hG Φ.U DD (fun x _ => Set.mem_preimage.2 (Set.mem_univ _)) hWS f hf
  have h := dirichletDeltaPi_divergence_vertex hG (quadData DD Φ) (unitG'_univ hG Φ hUc hWS hΔ) hMD hQ Φ.K hK Φ.ψ hψ
    Φ.p rfl A
  rw [fSource_eq]
  exact h.symm

end WalkFamilies
end CoreLean

end
