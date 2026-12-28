module

public import CoreLean.P3B24c
public import CoreLean.LP4j

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4p: the transports `W(y, x)` are local on a support containing the domains

If the domains `Ω_j`, `j ≥ 1`, lie in a set `X`, then the block `Δ(y)` of a point `y` of the determining set of order
`j ≥ 1` lies in `X`, and `W(y, x)` at a site `x` of `X` depends only on the configuration on the bonds of `X`
(the chain of `x` runs in `Δ(y)`, `averaged_transport_congr_on_determining_block`). For the minimal sequence of `□₀`
the domains lie in `□₀` (`minimalDomain_subset_X`).
* `Δy_subset_Ω_of_det`, `chainTransport_congr_block`, `blockChainTransport_congr_support`,
  `derived_Ω_subset`, `derived_blockChainTransport_local`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative RetainedInteriorParentChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

theorem Δy_subset_Ω_of_det (T : SeqDom) (p : BPt T) : T.Δy p.val ⊆ T.Ω p.val.1 := by
  have hy : p.val.2 ∈ T.Γ p.val.1 := p.property.2
  exact fun _ hx => T.Δ_subset_Ω p.property.1 hy.1.2 hy.1.1 ((T.mem_Δy.mp hx).1)

theorem chainTransport_congr_block (S : SeqDom) (V V' : Cfg[S]) (p : BPt S)
    (hAg : 0 < p.val.1 → AgreesOnDeterminingBlock S p 0 V V') (x : Fine[S]) (hx : levelPoint S 0 x ∈ S.Δy p.val) :
    ∀ r (hr : 0 + r ≤ p.val.1), RetainedChainTransport.chainTransport S .mean V 0 x r (hr.trans p.property.1) =
      RetainedChainTransport.chainTransport S .mean V' 0 x r (hr.trans p.property.1) := by
  have hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := fun j hj =>
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hlt : 0 + r < p.val.1 := by omega
    have hz : levelPoint S (0 + r) (chainSite S 0 x r) ∈ S.Δy p.val :=
      chainSite_mem_block S p 0 x hx r hlt.le
    have hpar := parent_mem_determining_block S p hlt _ hz
    simp only [RetainedChainTransport.chainTransport]
    rw [ih hlt.le, averaged_transport_congr_on_determining_block S .mean p hSize (hAg (by omega)) hlt _ hpar]

/-- **`W(y, x)` is local on a support containing the domains.** -/
theorem blockChainTransport_congr_support (S : SeqDom) (X : Set (Tor (ellT S.L S.mT)))
    (hX : ∀ j, 1 ≤ j → S.Ω j ⊆ X) (V V' : Cfg[S])
    (hVV : ∀ μ (z : Fine[S]), S.ef z ∈ X → S.ef (z + unit _ μ) ∈ X → V μ z = V' μ z)
    (x : Fine[S]) : blockChainTransport S V x = blockChainTransport S V' x := by
  set p := determiningBlockOfFine S x
  have hx : levelPoint S 0 x ∈ S.Δy p.val := mem_determiningBlockOfFine S x
  have hAg : 0 < p.val.1 → AgreesOnDeterminingBlock S p 0 V V' := by
    intro hp μ z hz hz'
    have hsub := (Δy_subset_Ω_of_det S p).trans (hX _ hp)
    exact hVV μ z (hsub hz) (hsub hz')
  exact chainTransport_congr_block S V V' p hAg x hx p.val.1 (by rw [Nat.zero_add])

/-- The domains `Ω_j`, `j ≥ 1`, of the minimal sequence of `X` lie in `X`. -/
theorem derived_Ω_subset {hG : G.LieInput} (S : SeqDom) (P : DerivedConstants hG S.L) (mc n : ℕ) (hn : n ≤ S.k)
    (hmc : mc ≤ S.mT) (X : Set (Tor (ellT S.L S.mT))) :
    ∀ j, 1 ≤ j → (derivedSeq S hG P mc n hn hmc X).Ω j ⊆ X := by
  intro j hj y hy
  by_cases hjn : j ≤ n
  · rw [minimalSeq_Ω hn hmc hjn] at hy
    exact minimalDomain_subset_X S P.m₁ mc X j hj hy
  · rw [minimalSeq_Ω_of_lt hn hmc (by omega)] at hy
    exact absurd hy (Set.notMem_empty _)

/-- **`W(y, x)` of the minimal sequence of `X` depends only on the bonds of `X`.** -/
theorem derived_blockChainTransport_local {hG : G.LieInput} (S : SeqDom) (P : DerivedConstants hG S.L) (mc n : ℕ)
    (hn : n ≤ S.k) (hmc : mc ≤ S.mT) (X : Set (Tor (ellT S.L S.mT))) (V V' : Cfg[S])
    (hVV : ∀ μ (z : Fine[S]), S.ef z ∈ X → S.ef (z + unit _ μ) ∈ X → V μ z = V' μ z) (x : Fine[S]) :
    blockChainTransport (derivedSeq S hG P mc n hn hmc X) V x =
      blockChainTransport (derivedSeq S hG P mc n hn hmc X) V' x :=
  blockChainTransport_congr_support (derivedSeq S hG P mc n hn hmc X) X (derived_Ω_subset S P mc n hn hmc X) V V'
    hVV x

end RetainedSmallField
end CoreLean

end
