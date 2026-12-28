module

public import CoreLean.LP4e
public import CoreLean.RetainedBondProjection
public import CoreLean.P3B8

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4o: the transports of `𝖲_□` and the determining points

The reblocking of the minimal sequence of `□₀` to the block size `M₁` changes neither the averages nor the chains, so the
transports `W(y, x)` of the two sequences agree (`derived_blockChainTransport_eq`); and `W(y, x) = id` at the
determining points (`blockChainTransport_fixes`, from `axialRepresentative_oneC_eq` and
`retained_axial_representative_top`).
* `derived_parent_eq`, `derived_chainSite_eq`, `derived_chainPoint_eq`, `derived_averaged_eq`, `derived_step_eq`,
  `derived_chainTransport_eq`, `derived_blockChainTransport_eq`, `blockChainTransport_fixes`,
  `blockChainTransport_det_one`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Derived

variable {hG : G.LieInput} (S : SeqDom) (P : DerivedConstants hG S.L) (mc n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT)
    (hm : P.m₁ ≤ mc) (X : Set (Tor (ellT S.L S.mT)))
    (V : Config N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S))

theorem derived_parent_eq (j : ℕ) (z : Site (nn (hS S) S.mT S.k j)) :
    RetainedInteriorParentChain.parent (derivedReblock S hG P mc n hn hmc hm X) j z =
      RetainedInteriorParentChain.parent (derivedSeq S hG P mc n hn hmc X) j z := rfl
theorem derived_chainSite_eq (m : ℕ) (z : Site (nn (hS S) S.mT S.k m)) (r : ℕ) :
    RetainedInteriorParentChain.chainSite (derivedReblock S hG P mc n hn hmc hm X) m z r =
      RetainedInteriorParentChain.chainSite (derivedSeq S hG P mc n hn hmc X) m z r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [RetainedInteriorParentChain.chainSite]; rw [ih]; rfl
theorem derived_chainPoint_eq (j : ℕ) (hj : j < S.k) (z : Site (nn (hS S) S.mT S.k j)) :
    RetainedChainTransport.chainPoint (derivedReblock S hG P mc n hn hmc hm X) hj z =
      RetainedChainTransport.chainPoint (derivedSeq S hG P mc n hn hmc X) hj z := rfl
theorem derived_averaged_eq (j : ℕ) : averaged (derivedReblock S hG P mc n hn hmc hm X) V j =
      averaged (derivedSeq S hG P mc n hn hmc X) V j := rfl
theorem derived_step_eq (j : ℕ) (hj : j < S.k) (c : Site (nn (hS S) S.mT S.k j)) :
    blockTransport .mean (averaged (derivedReblock S hG P mc n hn hmc hm X) V j)
        (up (hS (derivedReblock S hG P mc n hn hmc hm X)) (derivedReblock S hG P mc n hn hmc hm X).mT
          (derivedReblock S hG P mc n hn hmc hm X).k j
          (RetainedInteriorParentChain.parent (derivedReblock S hG P mc n hn hmc hm X) j c))
        (hS (derivedReblock S hG P mc n hn hmc hm X))
        (RetainedChainTransport.chainPoint (derivedReblock S hG P mc n hn hmc hm X) hj c) =
      blockTransport .mean (averaged (derivedSeq S hG P mc n hn hmc X) V j)
        (up (hS (derivedSeq S hG P mc n hn hmc X)) (derivedSeq S hG P mc n hn hmc X).mT
          (derivedSeq S hG P mc n hn hmc X).k j
          (RetainedInteriorParentChain.parent (derivedSeq S hG P mc n hn hmc X) j c))
        (hS (derivedSeq S hG P mc n hn hmc X))
        (RetainedChainTransport.chainPoint (derivedSeq S hG P mc n hn hmc X) hj c) := rfl
theorem derived_chainTransport_eq (m : ℕ) (z : Site (nn (hS S) S.mT S.k m)) (r : ℕ) (hr : m + r ≤ S.k) :
    RetainedChainTransport.chainTransport (derivedReblock S hG P mc n hn hmc hm X) .mean V m z r hr =
      RetainedChainTransport.chainTransport (derivedSeq S hG P mc n hn hmc X) .mean V m z r hr := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [RetainedChainTransport.chainTransport]
    refine congrArg₂ (· * ·) ?_ (ih _)
    rw [derived_chainSite_eq S P mc n hn hmc hm X m z r]
    exact derived_step_eq S P mc n hn hmc hm X V (m + r) _ _
theorem derived_blockChainTransport_eq : blockChainTransport (derivedReblock S hG P mc n hn hmc hm X) V x =
    blockChainTransport (derivedSeq S hG P mc n hn hmc X) V x := by
  unfold blockChainTransport
  exact (derived_chainTransport_eq S P mc n hn hmc hm X V 0 x _ _).trans rfl
end Derived

theorem blockChainTransport_fixes (S : SeqDom) (F : Config N (SequenceAverages.N0 S)) :
    FixesDetermining S (blockChainTransport S F) := by
  have h := retained_axial_representative_top S .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) F
  intro p
  rw [← axialRepresentative_oneC_eq S F]
  exact h p

/-- **`W(y, x) = id` at the determining points**, in the coordinates of the fine lattice. -/
theorem blockChainTransport_det_one (S : SeqDom) (F : Config N (SequenceAverages.N0 S)) (y : BPt S) :
    blockChainTransport S F (crd S 0 y.val.2) = 1 := by
  rw [← ups_crd S y.property.1 y.property.2.1.2]
  exact blockChainTransport_fixes S F y

end RetainedSmallField
end CoreLean

end
