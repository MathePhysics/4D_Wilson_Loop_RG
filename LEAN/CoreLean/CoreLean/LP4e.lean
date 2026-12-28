module

public import CoreLean.LayerPairMainStatement
public import CoreLean.P3B1
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4e: the axial representative with the reference `id` is `W(y, x)`

The axial representative `u` of a configuration `F` with the reference `id` satisfies the recursion
`u(x_m) = u(x_{m+1})M^m(F)_m(x_{m+1}, x_m)` along the chain of a site, with `u = id` at the point of its block; the chain
transport `W(y, x)` (`blockChainTransport`) is the product of the same mean transports, the top one on the left. So the
two agree (the recursion of `lem:covariant-gauge`(iii)).
* `parent_heq`, `chainSite_succ_heq`, `chainFactor_heq`, `chainTransport_peel`, `axialRep_eq_chainTransport`,
  `axialRepresentative_oneC_eq`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedInteriorParentChain
  RetainedChainTransport RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

variable (S : SeqDom)

theorem parent_heq {n n' : ℕ} (h : n = n') {z : Level[S,n]} {z' : Level[S,n']} (hz : HEq z z') :
    HEq (parent S n z) (parent S n' z') := by
  subst h
  cases hz
  rfl

theorem chainSite_succ_heq (m : ℕ) (x : Level[S,m]) :
    ∀ r, HEq (chainSite S m x (r + 1)) (chainSite S (m + 1) (parent S m x) r)
  | 0 => HEq.rfl
  | r + 1 => by
    show HEq (parent S (m + (r + 1)) (chainSite S m x (r + 1)))
      (parent S (m + 1 + r) (chainSite S (m + 1) (parent S m x) r))
    exact parent_heq S (by omega) (chainSite_succ_heq m x r)

theorem chainFactor_heq (t : TransportRule) (U : Cfg[S]) {n n' : ℕ} (h : n = n') (hn : n < S.k) (hn' : n' < S.k)
    {z : Level[S,n]} {z' : Level[S,n']} (hz : HEq z z') :
    blockTransport t (averaged S U n) (up (hS S) S.mT S.k n (parent S n z)) (hS S) (chainPoint S hn z) =
      blockTransport t (averaged S U n') (up (hS S) S.mT S.k n' (parent S n' z')) (hS S) (chainPoint S hn' z') := by
  subst h
  cases hz
  rfl

/-- **The bottom factor of a chain transport.** -/
theorem chainTransport_peel (t : TransportRule) (U : Cfg[S]) (m : ℕ) (x : Level[S,m]) :
    ∀ r (h : m + (r + 1) ≤ S.k), chainTransport S t U m x (r + 1) h =
      chainTransport S t U (m + 1) (parent S m x) r (by omega) *
        blockTransport t (averaged S U m) (up (hS S) S.mT S.k m (parent S m x)) (hS S)
          (chainPoint S (by omega) x) := by
  intro r
  induction r with
  | zero =>
    intro h
    show _ * (1 : GLN) = (1 : GLN) * _
    rw [mul_one, one_mul]
    rfl
  | succ r ih =>
    intro h
    show blockTransport t (averaged S U (m + (r + 1)))
        (up (hS S) S.mT S.k (m + (r + 1)) (parent S (m + (r + 1)) (chainSite S m x (r + 1)))) (hS S)
          (chainPoint S (by omega) (chainSite S m x (r + 1))) * chainTransport S t U m x (r + 1) (by omega) =
      (blockTransport t (averaged S U (m + 1 + r))
        (up (hS S) S.mT S.k (m + 1 + r) (parent S (m + 1 + r) (chainSite S (m + 1) (parent S m x) r))) (hS S)
          (chainPoint S (by omega) (chainSite S (m + 1) (parent S m x) r)) *
        chainTransport S t U (m + 1) (parent S m x) r (by omega)) * _
    rw [ih (by omega), chainFactor_heq S t U (by omega) (by omega) (by omega) (chainSite_succ_heq S m x r),
      mul_assoc]

/-- **The recursion of the axial representative with the reference `id` is the chain transport.** -/
theorem axialRep_eq_chainTransport (U : Cfg[S]) (p : BPt S) :
    ∀ r (m : ℕ) (z : Level[S,m]) (hmr : m + r = p.val.1),
      Axial.rep p.val.1 (parent S) (fun _ _ => 1) (transportFromParent S .mean (RelativeAverage.oneC : Cfg[S]))
        (transportFromParent S .mean U) m z =
      chainTransport S .mean U m z r (hmr ▸ p.property.1) := by
  intro r
  induction r with
  | zero =>
    intro m z hmr
    rw [Axial.rep_of_ge (by omega)]
    rfl
  | succ r ih =>
    intro m z hmr
    have hlt : m < p.val.1 := by omega
    rw [Axial.rep_of_lt hlt, WalkFamilies.transportFromParent_oneC, inv_one, one_mul,
      ih (m + 1) (parent S m z) (by omega), chainTransport_peel S .mean U m z r]
    unfold transportFromParent parentCoordinate
    rw [dif_pos (hlt.trans_le p.property.1)]
    rfl

/-- **`u(x) = W(y, x)`** for the axial representative with the reference `id`. -/
theorem axialRepresentative_oneC_eq (U : Cfg[S]) (x : Fine[S]) :
    axialRepresentative S .mean (RelativeAverage.oneC : Cfg[S]) U x = blockChainTransport S U x := by
  unfold axialRepresentative axialBlockRepresentative blockChainTransport
  exact axialRep_eq_chainTransport S U _ _ 0 x (Nat.zero_add _)

end RetainedSmallField
end CoreLean

end
