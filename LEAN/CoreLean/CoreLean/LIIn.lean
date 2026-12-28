module

public import CoreLean.P3B24c
public import CoreLean.LP3c
public import CoreLean.RetainedBondProjection
public import CoreLean.P3B8

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIn: the transports `W(y, x)` of a gauge transform

For a configuration with the transport data of `lem:axial-representative` and a gauge transformation `k` with values in
`G`, the mean transports of the averages of `F^k` along the chain of `x` are those of `F` conjugated by `k` at the two
ends of each step (`block_gauge_child`); the product along the chain telescopes, and at the top of the chain the site is
the point `y` of the block, so `W_{F^k}(y, x) = k(y)W_F(y, x)k(x)⁻¹ = k̄(x)W_F(y, x)k(x)⁻¹`.
* `chainTransport_gauge_block`, `lift_top`, `blockChainTransport_gauge`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative RetainedInteriorParentChain RetainedChainTransport

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

theorem chainTransport_gauge_block (S : SeqDom) (F : Cfg[S]) (hF : AxialTransportData G S .mean F)
    (k : Fine[S] → GLN) (hk : ∀ x, k x ∈ G.carrier) (p : BPt S) (x : Fine[S])
    (hx : levelPoint S 0 x ∈ S.Δy p.val) :
    ∀ r (hr : 0 + r ≤ p.val.1),
      chainTransport S .mean (F.gauge k) 0 x r (hr.trans p.property.1) =
        k (liftSite[S] (0 + r) (chainSite S 0 x r)) * chainTransport S .mean F 0 x r (hr.trans p.property.1) *
          (k x)⁻¹ := by
  intro r
  induction r with
  | zero =>
    intro _
    show (1 : GLN) = k x * 1 * (k x)⁻¹
    rw [mul_one, mul_inv_cancel]
  | succ r ih =>
    intro hr
    have hlt : 0 + r < p.val.1 := by omega
    have hz : levelPoint S (0 + r) (chainSite S 0 x r) ∈ S.Δy p.val := chainSite_mem_block S p 0 x hx r hlt.le
    have hpar := parent_mem_determining_block S p hlt _ hz
    simp only [chainTransport]
    rw [ih hlt.le, block_gauge_child S .mean F hF k hk p hlt (parent S (0 + r) (chainSite S 0 x r)) hpar]
    rw [← chainPoint_site S (hlt.trans_le p.property.1) (chainSite S 0 x r)]
    show _ = k (liftSite[S] (0 + r + 1) (parent S (0 + r) (chainSite S 0 x r))) * _ * _
    group

theorem lift_top (S : SeqDom) (p : BPt S) :
    ∀ j (hj : j = p.val.1) (y : Level[S,j]), levelPoint S j y ∈ S.Δy p.val →
      liftSite[S] j y = crd S 0 p.val.2 := by
  intro j hj y hy
  subst hj
  rw [at_top_eq_centre S p y hy]
  exact ups_crd S p.property.1 p.property.2.1.2

/-- **`W_{F^k}(y, x) = k̄(x)W_F(y, x)k(x)⁻¹`.** -/
theorem blockChainTransport_gauge (S : SeqDom) (F : Cfg[S]) (hF : AxialTransportData G S .mean F)
    (k : Fine[S] → GLN) (hk : ∀ x, k x ∈ G.carrier) (x : Fine[S]) :
    blockChainTransport S (F.gauge k) x = blockConst S k x * blockChainTransport S F x * (k x)⁻¹ := by
  set p := determiningBlockOfFine S x with hpdef
  have hx : levelPoint S 0 x ∈ S.Δy p.val := mem_determiningBlockOfFine S x
  have h := chainTransport_gauge_block S F hF k hk p x hx p.val.1 (by rw [Nat.zero_add])
  have htop : liftSite[S] (0 + p.val.1) (chainSite S 0 x p.val.1) = crd S 0 p.val.2 :=
    lift_top S p (0 + p.val.1) (Nat.zero_add _) _ (chainSite_mem_block S p 0 x hx p.val.1 (by rw [Nat.zero_add]))
  rw [htop] at h
  exact h

end RetainedSmallField
end CoreLean

end
