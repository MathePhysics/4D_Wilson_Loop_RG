import CoreLean.RetainedMinimalSequence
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

* `CoreLean.WilsonLoop.CubeSystem.seqDomOf`: the torus sequence `Ω_0 = 𝕋`, `Ω_j = ∅` for
  `j ≥ 1`, of the block size `L^e`, as a `SeqDom`; `CoreLean.WilsonLoop.CubeSystem.seqDom`, the
  one of the block size `M = L^{eM}` of the cube system.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.size_eq_N0`: the fine lattice of the cube system is upstream's
  fine lattice of `C.seqDom`.
* `CoreLean.WilsonLoop.CubeSystem.fineSet_toTorus`: the fine sites of the closed union of the cells
  of `X` are the transported `X`.
* `CoreLean.WilsonLoop.CubeSystem.eqOn_bondsOf_cast`: configurations which agree on the bonds of
  `X` agree, transported, on upstream's bonds of the closed union of the cells of `X`.
* `CoreLean.WilsonLoop.DomainSeq.minimalSeq_toSeqDom`: two sequences of domains of the same scales
  have the same minimal sequences.

## Implementation notes

The domains of `C.seqDom` play no role in the uses of this file: mathematically, the objects of
upstream formed on it read only its numbers.  For two sequences `D.toSeqDom`, `D'.toSeqDom` of the
same scales the types of the points, sets and configurations agree definitionally, and the
minimal sequences agree (`DomainSeq.minimalSeq_toSeqDom`), but the two `SeqDom`s are not equal, so
a statement on one is moved to the other by rewriting the minimal sequences first.  The transfer
of upstream's condition (iv) (`DerivedBounds`) along this equality is not done here.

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

/-- **The torus of a cube system as upstream's sequence of domains with the block size `L^e`**:
the torus sequence `Ω_0 = 𝕋`, `Ω_j = ∅` for `j ≥ 1` (`DomainSeq.torus`), with the block size
`L^e`, `e ≤ m_𝕋`, and the separation `1`, as a `SeqDom`.  Its lattices, spacings and iterated
averages are those of `C`; the block size enters upstream's cubes of the walks (`tcube`). -/
def seqDomOf (e : ℕ) (he : e ≤ C.mT) : SeqDom :=
  (DomainSeq.torus C.toScales e he 1 0 (Nat.zero_le _)).toSeqDom

/-- **The torus of a cube system as upstream's sequence of domains**: the torus sequence
`Ω_0 = 𝕋`, `Ω_j = ∅` for `j ≥ 1` (`DomainSeq.torus`), with the block size `M = L^{eM}` and the
separation `1`, as a `SeqDom` (`seqDomOf`).  It is the setting in which upstream's minimal
sequences, derived configurations and spaces of pairs are formed on the torus of `C`. -/
def seqDom : SeqDom :=
  C.seqDomOf C.eM C.eM_le_mT

/-- The exponent `e_M - 1` of the block size `M / L` (the block size of the walks of
`lem:unit-local-field`, `JacobianLevelUnitLocalField`) is at most `m_𝕋`. -/
theorem eM_sub_one_le_mT : C.eM - 1 ≤ C.mT :=
  (Nat.sub_le _ _).trans C.eM_le_mT

section SeqDomOf

variable (e : ℕ) (he : e ≤ C.mT)

/-- `C.seqDomOf e he` has the number `L` of `C`. -/
@[simp] theorem seqDomOf_L : (C.seqDomOf e he).L = C.L := rfl

/-- `C.seqDomOf e he` has the number of scales `k` of `C`. -/
@[simp] theorem seqDomOf_k : (C.seqDomOf e he).k = C.k := rfl

/-- `C.seqDomOf e he` has the torus exponent `m_𝕋` of `C`. -/
@[simp] theorem seqDomOf_mT : (C.seqDomOf e he).mT = C.mT := rfl

/-- `C.seqDomOf e he` has the block size `L^e`. -/
@[simp] theorem seqDomOf_mM : (C.seqDomOf e he).mM = e := rfl

/-- The half block size of `C.seqDomOf e he` is the block radius `(L - 1)/2` of `C`. -/
@[simp] theorem hS_seqDomOf : SequenceAverages.hS (C.seqDomOf e he) = C.blockRadius := rfl

/-- The fine lattice of the cube system is upstream's fine lattice of `C.seqDomOf e he`. -/
theorem size_eq_N0_seqDomOf : C.size = SequenceAverages.N0 (C.seqDomOf e he) :=
  DomainSeq.size_eq_N0 _

/-- Upstream's point of a site of the fine lattice of `C.seqDomOf e he` is its point of the
torus. -/
theorem ef_seqDomOf (x : Site (SequenceAverages.N0 (C.seqDomOf e he))) :
    (C.seqDomOf e he).ef x = C.emb (x.cast (C.size_eq_N0_seqDomOf e he).symm) :=
  DomainSeq.ef_eq_emb _ x

end SeqDomOf

/-- `C.seqDom` has the number `L` of `C`. -/
theorem seqDom_L : C.seqDom.L = C.L := rfl

/-- `C.seqDom` has the number of scales `k` of `C`. -/
@[simp] theorem seqDom_k : C.seqDom.k = C.k := rfl

/-- `C.seqDom` has the torus exponent `m_𝕋` of `C`. -/
theorem seqDom_mT : C.seqDom.mT = C.mT := rfl

/-- `C.seqDom` has the block size `M = L^{eM}` of `C`. -/
@[simp] theorem seqDom_mM : C.seqDom.mM = C.eM := rfl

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

namespace DomainSeq

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
  [NeZero R']

/-- **Two sequences of domains of the same scales have the same domains `Ω_n(X)` of the minimal
sequences** (`def:minimal-sequence`): these read only the numbers `L`, `k`, `m_𝕋`. -/
theorem minimalDomain_toSeqDom (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R')
    (m₁ mc : ℕ) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) :
    RetainedSmallField.minimalDomain D.toSeqDom m₁ mc X n =
      RetainedSmallField.minimalDomain D'.toSeqDom m₁ mc X n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih =>
      simp only [RetainedSmallField.minimalDomain]
      rw [ih (n + 1) (by omega)]
      rfl

/-- **Two sequences of domains of the same scales have the same minimal sequences**
(`eq:minimal-sequence`). -/
theorem minimalSeq_toSeqDom (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R')
    (m₁ mc : ℕ) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT) :
    RetainedSmallField.minimalSeq D.toSeqDom m₁ mc X n hn hmc =
      RetainedSmallField.minimalSeq D'.toSeqDom m₁ mc X n hn hmc := by
  unfold RetainedSmallField.minimalSeq
  simp only [funext fun i ↦ minimalDomain_toSeqDom D D' m₁ mc X i]
  rfl

end DomainSeq

end WilsonLoop

end CoreLean
