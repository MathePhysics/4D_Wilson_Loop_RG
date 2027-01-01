module

public import CoreLean.WilsonLoop.Core.LinfDiam
public import CoreLean.WilsonLoop.Proof.DressedLoopClass
import CoreLean.WilsonLoop.Proof.ClusterDiameter
import CoreLean.WilsonLoop.Proof.CubeSets

/-!
# The diameter of the clusters of groups of a dressed form

For the groups `W` of a dressed form, the domains `X_W` satisfy the hypotheses of the diameter bound
`HardCoreGas.IsCluster.dinfDiam_le_mul_sum`: incompatible groups have domains at distance at most
one fine site, and the diameter of a domain is at most its number of cubes times their side. This
gives `eq:network-diameter` for the union of the domains of a cluster.

## Main statements

* `DressedLoopForm.IsDressed.dinfDiam_biUnion_domain_le`: the bound for a cluster of groups of the
  form whose grids have sides at most `s`.
* `DressedLoopForm.IsDressed.dinfDiam_biUnion_domain_le_of_isReferenceCluster`: the bound for a
  cluster of the reference gas of the step `k`, with the side `M L^k` of the cubes of `π_k`.

## Implementation notes

Distances are in fine units, and the size of a group is the geometric count
`#_j(X_W) + n_j(W)/M` (`TaggedGroup.geomSize`). The sums count repeated groups with their
multiplicity. The network `N(W)` of [WL] is the union of the domains, the arc and the merged
clusters of `W`. Here it is replaced by `X_W`, which contains the cubes that meet the arc; that it
contains the merged clusters is not shown here.

## References

* [WL] `lem:root-bound`, `eq:network-diameter`, `lem:group-covering`(v), `def:dressed-loop`(vii).
-/

public section

open Finset CoreLean.Blocks

namespace CoreLean.WilsonLoop.DressedLoopForm.IsDressed

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ} {π : ∀ c, UnitaryRep G (d c)}
  {γ : κ → List (Bond C.size)} {F : DressedLoopForm t γ (d := d)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  [DecidableEq (TermGroup C γ t.label.ord_le)] {Γ : Multiset (TermGroup C γ t.label.ord_le)}

/-- **The diameter of the domains of a cluster** ([WL] `eq:network-diameter`): if the groups of a
cluster `Γ` belong to a dressed form and the cubes of their grids have sides at most `s`, then
`diam ⋃_{W ∈ Γ} X_W ≤ 2 s Σ_{W ∈ Γ} (#_j(X_W) + n_j(W)/M)`. -/
theorem dinfDiam_biUnion_domain_le (hF : F.IsDressed π c b a hG)
    (hΓ : F.incompatibilityGas.IsCluster Γ) (hg : ∀ W ∈ Γ, W ∈ F.groups) {s : ℕ}
    (hs : ∀ W ∈ Γ, (C.groupGrid t.label.ord_le W.1).side ≤ s) :
    (dinfDiam (Γ.toFinset.biUnion
      fun W ↦ (C.groupGrid t.label.ord_le W.1).unionSites W.2.domain) : ℝ) ≤
      2 * s * (Γ.map fun W ↦ W.2.geomSize C.M).sum := by
  refine hΓ.dinfDiam_le_mul_sum _ (fun W hW V hV _ h ↦ ?_) (fun W hW ↦ ?_)
    fun W _ ↦ W.2.one_le_geomSize _
  · obtain ⟨x, hx, hxV⟩ := not_disjoint_iff.1 (hF.domains_meet W (hg W hW) V (hg V hV) h)
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    exact ⟨y, hy, x, hxV, (dinf_comm y x).trans_le
      (hxy.trans ((CubeGrid.side_pos _).trans_le (hs W hW)))⟩
  · calc (dinfDiam ((C.groupGrid t.label.ord_le W.1).unionSites W.2.domain) : ℝ)
        ≤ (#W.2.domain * s : ℕ) := Nat.cast_le.2 <|
          (W.dinfDiam_unionSites_domain_le (hF.isConnected_domain W (hg W hW))).trans
            (Nat.mul_le_mul_left _ (hs W hW))
      _ = s * (#W.2.domain : ℝ) := by rw [Nat.cast_mul, mul_comm]
      _ ≤ s * W.2.geomSize C.M :=
          mul_le_mul_of_nonneg_left (W.2.card_domain_le_geomSize _) s.cast_nonneg

/-- **The diameter of the domains of a cluster of the reference gas** ([WL] `eq:network-diameter`,
at the step `k`): `diam ⋃_{W ∈ Γ} X_W ≤ 2 M L^k Σ_{W ∈ Γ} (#_k(X_W) + n_k(W)/M)` in fine units,
the cubes of `π_k` having the side `M L^k`. -/
theorem dinfDiam_biUnion_domain_le_of_isReferenceCluster (hF : F.IsDressed π c b a hG)
    (hΓ : F.IsReferenceCluster Γ) :
    (dinfDiam (Γ.toFinset.biUnion
      fun W ↦ (C.groupGrid t.label.ord_le W.1).unionSites W.2.domain) : ℝ) ≤
      2 * (C.M * C.L ^ k) * (Γ.map fun W ↦ W.2.geomSize C.M).sum := by
  refine (hF.dinfDiam_biUnion_domain_le hΓ.1 (fun W hW ↦ (hΓ.2 W hW).1)
    (s := C.M * C.L ^ k) fun W hW ↦ ?_).trans_eq (by push_cast; rfl)
  rw [CubeSystem.groupGrid, CubeSystem.pi_side, (hΓ.2 W hW).2]

end CoreLean.WilsonLoop.DressedLoopForm.IsDressed
