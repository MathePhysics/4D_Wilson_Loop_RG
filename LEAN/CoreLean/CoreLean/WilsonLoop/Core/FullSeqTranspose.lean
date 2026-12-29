module

public import CoreLean.WilsonLoop.Core.FullSeqLayers
public import CoreLean.WilsonLoop.Core.LieCCompression
public import CoreLean.WilsonLoop.Core.SeqDomLevelSide
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexify
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Pairing

/-!
# The weighted transposes of the averages of a full sequence

The transposes `Q^*`, `Q'^*` of the averages of a sequence are taken with respect to the pairings
with the weights `a_0⁴` on the fine lattice and `a_{j(c)}⁴`, `a_{j(y)}⁴` on the bonds and the points
of the layers (Core `eq:pairing`, `def:operators`(iii), `def:landau-operators`(ii)).  On a full
sequence of the order `p` (`Lattices.SeqDom.IsFull`) every bond and every point of the layers has
the spacing `a_p`.  So on the `𝔤`-valued `ℓ²` functions the transposes are `(a_p / a_0)⁴ = L^{4p}`
times the adjoints of the averages, at every configuration.  No reality of the averages is needed:
the pairing with a `𝔤`-valued function reads the projection of the other argument to `𝔤`
(`GaugeGroup.LieSpace.compressL2_restrictScalars_eq_smul_adjoint`).

## Main definitions

* `SequenceAverages.layerAverageL2`: the real compression of the average `Q`.

## Main statements

* `Lattices.SeqDom.IsFull.compressL2_QseqStar`: **`Q(U)^* = (a_p / a_0)⁴ Q(U)ᵀ`**.
* `Lattices.SeqDom.IsFull.compressL2_QpseqStar`: **`Q'(U)^* = (a_p / a_0)⁴ Q'(U)ᵀ`**.
* `Lattices.SeqDom.IsFull.piF1_QseqStar_valL2`: the projection of `Q(U)^* f` to `𝔤^c`, for a
  `𝔤`-valued `f`, where it is real.

## References

* Core `eq:pairing`, `def:operators`(i), (iii), `def:landau-operators`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators GaugeGroup LieSpace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The real compression of the average `Q`** of a sequence (Core `def:operators`(i)), from the
`𝔤`-valued `1`-forms of the fine lattice, read through the currying, to the `𝔤`-valued functions
on the bonds of the layers. -/
def SequenceAverages.layerAverageL2 {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)
    (inN : Matˣ → Prop) (log : Matˣ → Mat) (U : Config N (SequenceAverages.N0 S)) :
    LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ] LieSpace.L2 hG (LBond S) :=
  compressL2 hG ((Qseq S inN log U ∘ₗ (LinearEquiv.curry ℂ Mat (Fin 4)
    (Site (SequenceAverages.N0 S))).toLinearMap).restrictScalars ℝ)

/-- The average of a `𝔤`-valued `1`-form, projected to `𝔤` (Core `def:operators`(i)). -/
theorem SequenceAverages.layerAverageL2_apply {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)
    (inN : Matˣ → Prop) (log : Matˣ → Mat) (U : Config N (SequenceAverages.N0 S))
    (f : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    layerAverageL2 S hG inN log U f =
      projL2 hG (LBond S) (Qseq S inN log U (valForm1L2 hG _ f)) :=
  rfl

namespace Lattices.SeqDom.IsFull

variable {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} (h : S.IsFull p)
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

include h

/-- **`Q(U)^* = (a_p / a_0)⁴ Q(U)ᵀ`** on the `𝔤`-valued `ℓ²` functions, on a full sequence of the
order `p` and at every configuration `U` (Core `def:landau-operators`(ii)): `Q^*` is the transpose
for the pairings `Σ a_0⁴ tr` of the `1`-forms and `Σ_c a_c⁴ tr` of the functions on the bonds of
the layers, all of the spacing `a_c = a_p` (`IsFull.ac_eq`). -/
theorem compressL2_QseqStar (U : Config N (SequenceAverages.N0 S)) :
    compressL2 hG (((LinearEquiv.curry ℂ Mat (Fin 4)
        (Site (SequenceAverages.N0 S))).symm.toLinearMap ∘ₗ
          QseqStar S inN log U).restrictScalars ℝ) =
      (sp S.L S.k p / a0 S) ^ 4 • (layerAverageL2 S hG inN log U).adjoint := by
  rw [div_pow]
  refine compressL2_restrictScalars_eq_smul_adjoint hG
    (pow_pos (a0_pos S) 4).ne' fun g A ↦ ?_
  have e := QseqStar_spec S inN log U g (Function.curry A)
  rw [ConcretePairing.pairForm1_eq_wpair_uncurry, pairLB, CriticalConcrete.pairF,
    show (fun c : LBond S ↦ ((c.ac ^ 4 : ℝ) : ℂ)) = fun _ ↦ ((sp S.L S.k p ^ 4 : ℝ) : ℂ) from
      funext fun c ↦ by rw [h.ac_eq]] at e
  push_cast at e ⊢
  exact e

/-- **`Q'(U)^* = (a_p / a_0)⁴ Q'(U)ᵀ`** on the `𝔤`-valued `ℓ²` functions, on a full sequence of the
order `p` and at every configuration `U` (Core `def:operators`(iii)): `Q'^*` is the transpose for
the pairings `Σ a_0⁴ tr` of the `0`-forms and `Σ_y a_y⁴ tr` of the functions on the points of the
layers, all of the spacing `a_y = a_p` (`IsFull.ay_eq`). -/
theorem compressL2_QpseqStar (U : Config N (SequenceAverages.N0 S)) :
    compressL2 hG ((QpseqStar S inN log U).restrictScalars ℝ) =
      (sp S.L S.k p / a0 S) ^ 4 •
        (compressL2 hG ((Qpseq S inN log U).restrictScalars ℝ)).adjoint := by
  rw [div_pow]
  refine compressL2_restrictScalars_eq_smul_adjoint hG
    (pow_pos (a0_pos S) 4).ne' fun g l ↦ ?_
  have e := QpseqStar_spec S inN log U g l
  rw [pairForm0, pairB, CriticalConcrete.pairF,
    show (fun y : BPt S ↦ ((y.ay ^ 4 : ℝ) : ℂ)) = fun _ ↦ ((sp S.L S.k p ^ 4 : ℝ) : ℂ) from
      funext fun y ↦ by rw [h.ay_eq]] at e
  push_cast at e ⊢
  exact e

/-- **The projection of `Q(U)^* f` to `𝔤^c`** on a full sequence of the order `p`, for a `𝔤`-valued
`f`, is `L^{4p} Q(U)ᵀ f` if its values are in `𝔤` (Core `def:landau-operators`(ii),
`compressL2_QseqStar`).  Only the projection of `Q(U)^* f` needs to be real. -/
theorem piF1_QseqStar_valL2 [NeZero N] (U : Config N (SequenceAverages.N0 S))
    (f : LieSpace.L2 hG (LBond S))
    (hr : ∀ μ x, piF1 hG Set.univ (QseqStar S inN log U (valL2 hG _ f)) μ x ∈ G.lie) :
    piF1 hG Set.univ (QseqStar S inN log U (valL2 hG _ f)) =
      valForm1L2 hG _ (((S.L : ℝ) ^ p) ^ 4 • (layerAverageL2 S hG inN log U).adjoint f) := by
  let A := QseqStar S inN log U (valL2 hG _ f)
  have ht := LinearMap.congr_fun (h.compressL2_QseqStar hG (inN := inN) (log := log) U) f
  rw [sp_div_a0] at ht
  exact (valForm1L2_projForm1L2_of_mem (hG := hG) hr).symm.trans
    (congrArg _ ((projForm1L2_piF1_univ hG A).trans ht))

end Lattices.SeqDom.IsFull

end CoreLean
