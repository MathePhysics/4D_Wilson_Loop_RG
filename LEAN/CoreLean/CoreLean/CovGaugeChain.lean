module

public import CoreLean.CubeAxialChar
public import CoreLean.LP4g
public import CoreLean.CovariantGaugeStatement

@[expose] public section

/-! # `lem:covariant-gauge`, CVG1: a transformation into the axial gauge is `W(y, x)`, for complex transformations

Proof of `lem:covariant-gauge`(iii): "the mean transports of the averages of `𝐔₀ = 𝐔^g` along a chain are
`g(x_{l+1})M^l(𝐔)_m(x_{l+1}, x_l)g(x_l)^{−1}`, and they are `id`; so `g(x_l) = g(x_{l+1})M^l(𝐔)_m(x_{l+1}, x_l)`, and
`g(y) = id`. This is the recursion of the first step, so that `g = T_𝐔`." On a determining block `Δ(p)`, if the averages
of `F` and `F^v` lie in the charts of the mean at the points of the block, the transports of `F^v` there are `id`, and
`v = id` at the centre, then `v` is the chain transport of `F` at every site of the block (`gaugeRep_chain_C`; the
transport of `F^v` is the transformed transport of `F`, `block_gauge_child_C`, which holds for complex `v`), and in
particular `v(x) = W(y, x)` at the fine sites `x` of the block (`gaugeRep_eq_blockChainTransport_C`). This is
`axialRep_chain` with the charts in the place of the group-valued transports.
* `gaugeRep_chain_C`, `gaugeRep_eq_blockChainTransport_C`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockPaths WalkLocal
  RetainedInteriorParentChain RetainedChainTransport RetainedAxialRepresentative RelativeAverage

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- **The recursion of a transformation into the axial gauge along the chains of a block**, complex. -/
theorem gaugeRep_chain_C (S : SeqDom) (F : Cfg[S]) (v : Fine[S] → GLN) (p : BPt S)
    (hCh : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val →
      MeanTransportChartAt (averaged S F j) (embedSite[S] j z) (hS S))
    (hChv : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val →
      MeanTransportChartAt (averaged S (F.gauge v) j) (embedSite[S] j z) (hS S))
    (hAxv : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val → ∀ x,
      blockTransport .mean (averaged S (F.gauge v) j) (embedSite[S] j z) (hS S) x = 1)
    (hcentre : v (crd S 0 p.val.2) = 1) :
    ∀ r (m : ℕ) (z : Level[S,m]) (hz : levelPoint S m z ∈ S.Δy p.val) (hmr : m + r = p.val.1),
      v (liftSite[S] m z) = chainTransport S .mean F m z r (hmr ▸ p.property.1) := by
  intro r
  induction r with
  | zero =>
    intro m z hz hmr
    show v (liftSite[S] m z) = 1
    rw [lift_top S p m (by omega) z hz]
    exact hcentre
  | succ r ih =>
    intro m z hz hmr
    have hlt : m < p.val.1 := by omega
    have hjk := hlt.trans_le p.property.1
    have hpar := parent_mem_determining_block S p hlt z hz
    have hz' := parentCoordinate_eq_ofs S hjk z
    have H := block_gauge_child_C S F v hjk (parent S m z) (hCh m hlt _ hpar) (hChv m hlt _ hpar)
      (parentCoordinate S m z)
    rw [hAxv m hlt _ hpar, ← hz'] at H
    have H2 : v (liftSite[S] m z) = v (liftSite[S] (m + 1) (parent S m z)) *
        blockTransport .mean (averaged S F m) (embedSite[S] m (parent S m z)) (hS S) (parentCoordinate S m z) := by
      have := congrArg (· * v (liftSite[S] m z)) H
      simp only [one_mul, inv_mul_cancel_right] at this
      exact this
    rw [H2, ih (m + 1) (parent S m z) hpar (by omega), chainTransport_peel S .mean F m z r]
    unfold parentCoordinate
    rw [dite_eq_left_of_eq_true (eq_true hjk)]
    rfl

/-- **`v(x) = W(y, x)`** at the fine sites of a block, under the hypotheses of `gaugeRep_chain_C` on that block. -/
theorem gaugeRep_eq_blockChainTransport_C (S : SeqDom) (F : Cfg[S]) (v : Fine[S] → GLN) (x : Fine[S])
    (hCh : ∀ j < (determiningBlockOfFine S x).val.1, ∀ z : Level[S,j + 1],
      levelPoint S (j + 1) z ∈ S.Δy (determiningBlockOfFine S x).val →
      MeanTransportChartAt (averaged S F j) (embedSite[S] j z) (hS S))
    (hChv : ∀ j < (determiningBlockOfFine S x).val.1, ∀ z : Level[S,j + 1],
      levelPoint S (j + 1) z ∈ S.Δy (determiningBlockOfFine S x).val →
      MeanTransportChartAt (averaged S (F.gauge v) j) (embedSite[S] j z) (hS S))
    (hAxv : ∀ j < (determiningBlockOfFine S x).val.1, ∀ z : Level[S,j + 1],
      levelPoint S (j + 1) z ∈ S.Δy (determiningBlockOfFine S x).val → ∀ x',
      blockTransport .mean (averaged S (F.gauge v) j) (embedSite[S] j z) (hS S) x' = 1)
    (hcentre : v (crd S 0 (determiningBlockOfFine S x).val.2) = 1) :
    v x = blockChainTransport S F x :=
  gaugeRep_chain_C S F v (determiningBlockOfFine S x) hCh hChv hAxv hcentre _ 0 x
    (mem_determiningBlockOfFine S x) (Nat.zero_add _)

end RetainedSmallField
end CoreLean

end
