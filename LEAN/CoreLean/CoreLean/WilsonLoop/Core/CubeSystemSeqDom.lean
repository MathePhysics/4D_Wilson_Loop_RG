import CoreLean.RetainedPairGeometry
import CoreLean.WilsonLoop.Core.SequenceTruncate
import CoreLean.WilsonLoop.Core.SupportBridge
import CoreLean.WilsonLoop.Core.SupportedConfigBridge

/-!
# The torus of a cube system as upstream's sequence of domains

Upstream states its minimal sequences, derived configurations and spaces of pairs
(`CoreLean/RetainedMinimalSequence.lean`, `CoreLean/RetainedDerivedMinimiser.lean`,
`CoreLean/RetainedPairSpace.lean`) on a sequence of domains `S : CoreLean.Lattices.SeqDom` of the
continuum torus, of which they read the numbers `L`, `k`, `m_𝕋` and the block size `M = L^{m_M}`.
This file fixes such a sequence for a cube system of the Core (`Continuum Limit Drafts/
BALABAN_CORE.tex`, `def:grids`, `def:block-size`), and transports sets of sites and configurations
of the cube system to it.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.seqDom`: the torus sequence `Ω_0 = 𝕋`, `Ω_j = ∅` for `j ≥ 1`, of
  the block size `M = L^{eM}` of the cube system, as a `SeqDom`.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.size_eq_N0`: the fine lattice of the cube system is upstream's
  fine lattice of `C.seqDom`.
* `CoreLean.WilsonLoop.CubeSystem.fineSet_toTorus`: the fine sites of the closed union of the cells
  of `X` are the transported `X`.
* `CoreLean.WilsonLoop.CubeSystem.eqOn_bondsOf_cast`: configurations which agree on the bonds of
  `X` agree, transported, on upstream's bonds of the closed union of the cells of `X`.

## Implementation notes

The domains of `C.seqDom` play no role in the uses of this file: the objects of upstream formed
on it read only its numbers.  An equality of two `SeqDom`s with the same numbers and other domains
is false, and the configurations of two such sequences have types which agree only after
unfolding; no statement about another sequence of the same numbers is made here.

## References

* Core, `def:lattices`, `def:grids`, `def:sequence`, `def:block-size`.
-/

open Set

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SequenceOperators

namespace CubeSystem

variable (C : CubeSystem)

/-- **The torus of a cube system as upstream's sequence of domains**: the torus sequence
`Ω_0 = 𝕋`, `Ω_j = ∅` for `j ≥ 1` (`DomainSeq.torus`), with the block size `M = L^{eM}` and the
separation `1`, as a `SeqDom`.  It is the setting in which upstream's minimal sequences, derived
configurations and spaces of pairs are formed on the torus of `C`. -/
def seqDom : SeqDom :=
  (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).toSeqDom

/-- `C.seqDom` has the number `L` of `C`. -/
theorem seqDom_L : C.seqDom.L = C.L := rfl

/-- `C.seqDom` has the number of scales `k` of `C`. -/
theorem seqDom_k : C.seqDom.k = C.k := rfl

/-- `C.seqDom` has the torus exponent `m_𝕋` of `C`. -/
theorem seqDom_mT : C.seqDom.mT = C.mT := rfl

/-- `C.seqDom` has the block size `M = L^{eM}` of `C`. -/
theorem seqDom_mM : C.seqDom.mM = C.eM := rfl

/-- The fine lattice of the cube system is upstream's fine lattice of `C.seqDom`. -/
theorem size_eq_N0 : C.size = SequenceAverages.N0 C.seqDom :=
  DomainSeq.size_eq_N0 _

/-- The fine sites of upstream's lattice in the closed union of the cells of `X` are the
transported `X`. -/
theorem fineSet_toTorus (X : Finset (Site C.size)) :
    RetainedSmallField.fineSet C.seqDom (C.toTorus X) =
      Site.cast C.size_eq_N0 '' (X : Set (Site C.size)) :=
  DomainSeq.ef_preimage_toTorus _ X

variable {C}

/-- **Configurations which agree on the bonds of `X` agree, transported, on upstream's bonds of the
closed union of the cells of `X`.** -/
theorem eqOn_bondsOf_cast {N : ℕ} {X : Finset (Site C.size)} {U U' : Config N C.size}
    (h : EqOnBondsIn X U U') (μ : Fin 4) (x : Site (SequenceAverages.N0 C.seqDom))
    (hx : x ∈ bondsOf (RetainedSmallField.fineSet C.seqDom (C.toTorus X)) μ) :
    U.cast C.size_eq_N0 μ x = U'.cast C.size_eq_N0 μ x := by
  rw [fineSet_toTorus] at hx
  exact h.cast C.seqDom hx

end CubeSystem

end WilsonLoop

end CoreLean
