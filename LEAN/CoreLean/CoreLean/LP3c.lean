module

public import CoreLean.RetainedAxialRepresentative
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(iii), LP3c: the gauge transformation is `id` on a block in the axial gauge

The core's argument in (iii): if `F` and `F^u` are both in the axial gauge on the chains of a determining block `Δ(y)`,
`u ∈ G` and `u(y) = id`, then along a chain `id = M^m(F^u)_m(x_{m+1}, x_m) = u(x_{m+1})M^m(F)_m(x_{m+1}, x_m)u(x_m)⁻¹
= u(x_{m+1})u(x_m)⁻¹`, so that `u = id` on the block.
* `block_gauge_child`: the covariance of a mean transport of the averages under `u` (a copy of the private
  `block_gauge_on_child` of `RetainedAxialRepresentative`, with the child lemma).
* `gauge_one_on_block`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths LatticeKappa RelativeAverage RegularAverages BlockPaths
  RetainedGauge RetainedInteriorParentChain RetainedChainTransport
  RetainedCloseTransports RetainedInteriorAveragesStep SFAnalytic AxialReference RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- The covariance of a mean transport of the averages of a block under a gauge transformation with values in `G`. -/
theorem block_gauge_child {G : GaugeGroup N} (S : SeqDom) (t : TransportRule)
    (U : Cfg[S]) (hU : AxialTransportData G S t U) (u : Fine[S] → GLN)
    (hu : ∀ x, u x ∈ G.carrier) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) (x : Pts (hS S)) :
    blockTransport t (averaged S (U.gauge u) j) (embedSite[S] j y) (hS S) x =
      u (liftSite[S] (j + 1) y) * blockTransport t (averaged S U j) (embedSite[S] j y) (hS S) x *
        (u (liftSite[S] j (ofs (embedSite[S] j y) (offP (hS S) x))))⁻¹ := by
  let z := embedSite[S] j y
  let w := ofs z (offP (hS S) x)
  let g := u ∘ liftSite[S] j
  have hjk := hj.trans_le p.property.1
  have hAvg : averaged S (U.gauge u) j = (averaged S U j).gauge g :=
    SFCov.Mpow_gauge _ _ _ U u j hjk.le
  have hE := hU.mean p j hj w (CoreLean.RetainedAxialRepresentative.child_in_determining_block S p hj y hy x)
  have hD : t = .mean → ∀ i, ‖expsG (averaged S U j) z (hS S) x i‖ ≤ 1 / 512 := by
    rw [show parent S j w = y from parent_of_child S hjk y _ (offP_inM _ _),
      show parentCoordinate S j w = x from parentCoordinate_child S hjk y x] at hE
    exact hE
  rw [hAvg, blockTransport_unitary_covariant t (averaged S U j) g z (hS S) x
    (G.unitary _ (hu _)) hD]
  rfl

/-- **`u = id` on a block in the axial gauge** (see the module documentation). -/
theorem gauge_one_on_block {G : GaugeGroup N} (S : SeqDom) (F : Cfg[S]) (hF : AxialTransportData G S .mean F)
    (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier) (hfix : FixesDetermining S u) (p : BPt S)
    (hAx : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val → ∀ x,
      blockTransport .mean (averaged S F j) (embedSite[S] j z) (hS S) x = 1)
    (hAxu : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val → ∀ x,
      blockTransport .mean (averaged S (F.gauge u) j) (embedSite[S] j z) (hS S) x = 1) :
    ∀ r j, j + r = p.val.1 → ∀ z : Level[S,j], levelPoint S j z ∈ S.Δy p.val → u (liftSite[S] j z) = 1 := by
  intro r
  induction r with
  | zero =>
    intro j hj z hz
    rw [Nat.add_zero] at hj
    subst hj
    rw [at_top_eq_centre S p z hz]
    exact hfix p
  | succ r ih =>
    intro j hj z hz
    have hlt : j < p.val.1 := by omega
    have hjk := hlt.trans_le p.property.1
    have hpar := parent_mem_determining_block S p hlt z hz
    have hup : u (liftSite[S] (j + 1) (parent S j z)) = 1 := ih (j + 1) (by omega) _ hpar
    have hz' := parentCoordinate_eq_ofs S hjk z
    have H := block_gauge_child S .mean F hF u hu p hlt (parent S j z) hpar (parentCoordinate S j z)
    rw [hAxu j hlt _ hpar, hAx j hlt _ hpar, hup, one_mul, one_mul, ← hz'] at H
    exact (inv_eq_one.1 H.symm)

/-- `u = id` at the fine sites of the block. -/
theorem gauge_one_on_block_fine {G : GaugeGroup N} (S : SeqDom) (F : Cfg[S]) (hF : AxialTransportData G S .mean F)
    (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier) (hfix : FixesDetermining S u) (p : BPt S)
    (hAx : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val → ∀ x,
      blockTransport .mean (averaged S F j) (embedSite[S] j z) (hS S) x = 1)
    (hAxu : ∀ j < p.val.1, ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy p.val → ∀ x,
      blockTransport .mean (averaged S (F.gauge u) j) (embedSite[S] j z) (hS S) x = 1)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) : u x = 1 :=
  gauge_one_on_block S F hF u hu hfix p hAx hAxu p.val.1 0 (Nat.zero_add _) x hx

end RetainedSmallField
end CoreLean

end
