module

public import CoreLean.WilsonLoop.Proof.ClusterDiameter
public import CoreLean.WilsonLoop.Proof.StepGroupCovering
public import CoreLean.WilsonLoop.Proof.StepGroupGas

/-!
# The network of a group of the step and the diameter of a cluster

## Main definitions

`StepGroup.coreSites` records the constituent bodies and the initial sites of the arc
bonds in the proof of [WL] `lem:group-covering`(iv). `StepGroup.network` includes the entire
domain as well. Thus it contains both ends of each arc bond and the merged clusters
recorded by the constituents. Old members enter through their bodies. Their recursive
networks at earlier scales, described before `lem:ensemble-locality`, remain to be treated.

## Main statements

* `StepGroup.network_eq_unionSites_domain` identifies this network with the fine sites
  of the domain.
* `StepGroup.dinfDiam_biUnion_domain_le_of_isCluster` bounds the diameter of the union of
  the domains by one cube side per cube, counted with multiplicity.
* `StepGroup.dinfDiam_biUnion_network_le_of_isCluster` and
  `StepGroup.mul_dinfDiam_biUnion_network_le_cost` give the diameter and cost inequalities
  for the union of these networks over a cluster.

## Implementation notes

We apply the cluster diameter estimate to the domains. Incompatible groups share a cube,
so the contact distance for these sets is zero. The coefficient `M L^(k+1)` in fine units is
`M L` in units of scale `k`. The source allows an extra cube side per group.

## References

[WL] `eq:bodies`, `lem:group-covering`(iv)–(v), `eq:reference-partition`, `def:amplitude`,
`eq:network-diameter`, `eq:cluster-tail`, `lem:ensemble-locality`.
-/

@[expose] public section

open Finset CoreLean.Blocks

noncomputable section

namespace CoreLean.WilsonLoop.StepGroup

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk' : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
  {P : Finset (Finset (C.pi (k + 1) hk').Idx)}

section Network

variable [Finite κ]

/-- The fine sites used for the covering set `F` in the proof of [WL] `lem:group-covering`(iv).
They include the bodies of the constituents and the initial site `Bond.site` of each arc
bond. The image uses only `Bond.site`. The domain also contains `Bond.plus`. -/
def coreSites (A : StepGroup hk' F P) : Finset (Site C.size) :=
  A.constituents.biUnion bodySites ∪
    A.toInsertionGroup.places.image fun p ↦ ((γ p.1).get p.2).site

/-- Membership by a constituent body or an initial arc site ([WL] `lem:group-covering`(iv)). -/
theorem mem_coreSites {A : StepGroup hk' F P} {x : Site C.size} :
    x ∈ A.coreSites ↔ (∃ u ∈ A.constituents, x ∈ bodySites u) ∨
      ∃ p ∈ A.toInsertionGroup.places, x = ((γ p.1).get p.2).site := by
  simp only [coreSites, mem_union, mem_biUnion, mem_image, eq_comm]

/-- The domain covers the sites used in [WL] `lem:group-covering`(iv), including the bodies
of old occurrences and the supports of the link and vacuum clusters in `eq:bodies`. -/
theorem coreSites_subset (A : StepGroup hk' F P) :
    A.coreSites ⊆ (C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain := by
  intro x hx
  rcases mem_coreSites.1 hx with ⟨u, hu, hx⟩ | ⟨p, hp, rfl⟩
  · exact CubeGrid.unionSites_mono ((bodyCubes_bounds u).1.trans (A.bodyCubes_subset_domain hu))
      (CubeGrid.subset_unionSites_meeting _ hx)
  · exact CubeGrid.mem_unionSites.2 (A.toInsertionGroup.bondCubes_subset_domain hp
      (CubeGrid.cubeOf_site_mem_bondCubes _))

/-- The network in fine sites for the data recorded by a step group ([WL] after
`eq:reference-partition`). It includes the whole domain, the arcs and the merged cluster
sites in the constituent bodies. Old members contribute their bodies `X⁺_W`. The recursive
networks at earlier scales described before `lem:ensemble-locality` are not recorded. -/
def network (A : StepGroup hk' F P) : Finset (Site C.size) :=
  (C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain ∪ A.coreSites

/-- Every site of the domain lies in the network ([WL] after `eq:reference-partition`). -/
theorem unionSites_domain_subset_network (A : StepGroup hk' F P) :
    (C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain ⊆ A.network :=
  subset_union_left

/-- The domain covers the network recorded at this step ([WL] `lem:group-covering`(iv)). -/
theorem network_subset (A : StepGroup hk' F P) :
    A.network ⊆ (C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain :=
  union_subset (Subset.refl _) A.coreSites_subset

/-- With old members represented by their bodies, the network occupies exactly the sites
of the domain ([WL] `eq:reference-partition`, `lem:group-covering`(iv)). -/
theorem network_eq_unionSites_domain (A : StepGroup hk' F P) :
    A.network = (C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain :=
  Subset.antisymm A.network_subset A.unionSites_domain_subset_network

/-- A site belongs to the network exactly when its cube belongs to the domain
([WL] `lem:group-covering`(iv)). -/
@[simp] theorem mem_network {A : StepGroup hk' F P} {x : Site C.size} :
    x ∈ A.network ↔ (C.pi (k + 1) hk').cubeOf x ∈ A.toInsertionGroup.domain := by
  rw [A.network_eq_unionSites_domain, CubeGrid.mem_unionSites]

/-- Both ends of every arc bond lie in the network ([WL] after `eq:reference-partition`). -/
theorem ends_subset_network (A : StepGroup hk' F P) {p : Σ i, Fin (γ i).length}
    (hp : p ∈ A.toInsertionGroup.places) :
    {((γ p.1).get p.2).site, ((γ p.1).get p.2).plus} ⊆ A.network := by
  rw [A.network_eq_unionSites_domain]
  simpa only [InsertionGroup.dependenceSet, siteNbhd_zero] using
    A.toInsertionGroup.ends_subset_dependenceSet hp 0

end Network

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)

include hF hP hγ

/-- A domain has diameter at most one cube side per cube, in fine sites
([WL] `lem:group-covering`(iv), `eq:network-diameter`). -/
theorem dinfDiam_domain_le (A : StepGroup hk' F P) :
    dinfDiam ((C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain) ≤
      (C.pi (k + 1) hk').side * #A.toInsertionGroup.domain :=
  (A.isTouchConn_domain hF hP hγ).dinfDiam_unionSites_le.trans_eq (Nat.mul_comm _ _)

variable (act : StepGroup hk' F P → ℂ) {Γ : Multiset (StepGroup hk' F P)}
  (hΓ : (gas act).IsCluster Γ)

include hΓ

open scoped Classical in
/-- The diameter of the union of the domains of a cluster, counting cubes with multiplicity
([WL] `eq:network-diameter`). A shared cube gives a common site by `lem:group-covering`(v). -/
theorem dinfDiam_biUnion_domain_le_of_isCluster :
    dinfDiam (Γ.toFinset.biUnion fun A ↦
        (C.pi (k + 1) hk').unionSites A.toInsertionGroup.domain) ≤
      (C.pi (k + 1) hk').side * (Γ.map fun A ↦ #A.toInsertionGroup.domain).sum := by
  let g := C.pi (k + 1) hk'
  let X (A : StepGroup hk' F P) := g.unionSites A.toInsertionGroup.domain
  have hdiam := hΓ.dinfDiam_biUnion_le X (s := 0) (by
    intro A _ B _ _ h
    obtain ⟨Δ, hA, hB⟩ := not_disjoint_iff.1 (not_disjoint_domain_of_incompatible hF h)
    refine ⟨g.centre Δ, CubeGrid.mem_unionSites.2 ?_, g.centre Δ,
      CubeGrid.mem_unionSites.2 ?_, (dinf_self _).le⟩ <;> rwa [CubeGrid.cubeOf_centre])
  rw [← Multiset.sum_map_mul_left]
  exact hdiam.trans (Multiset.sum_map_le_sum_map _ _ fun A _ ↦ A.dinfDiam_domain_le hF hP hγ)

open scoped Classical in
/-- **Diameter of the union of the step group networks** ([WL] `eq:network-diameter`).
This includes the full domains and represents old members by their bodies. The coefficient
in fine units is one cube side, saving the factor two in the source. -/
theorem dinfDiam_biUnion_network_le_of_isCluster :
    (dinfDiam (Γ.toFinset.biUnion network) : ℝ) ≤
      (C.pi (k + 1) hk').side * (Γ.map fun A ↦ A.toInsertionGroup.size C.M).sum := by
  have hd := dinfDiam_biUnion_domain_le_of_isCluster hF hP hγ act hΓ
  simp only [← network_eq_unionSites_domain] at hd
  refine (Nat.cast_le.2 hd).trans ?_
  rw [Nat.cast_mul, Nat.cast_multiset_sum, Multiset.map_map]
  exact mul_le_mul_of_nonneg_left
    (Multiset.sum_map_le_sum_map _ _ fun A _ ↦ A.toInsertionGroup.card_domain_le_size C.M)
    (Nat.cast_nonneg _)

open scoped Classical in
/-- The additive cost `a°(Γ)` of [WL] `def:amplitude` controls the diameter of the union
of the recorded networks with rate `ν / (32 · side)` in fine units (`eq:network-diameter`,
for `eq:cluster-tail`). Old members enter through their bodies. -/
theorem mul_dinfDiam_biUnion_network_le_cost {ν : ℝ} (hν : 0 ≤ ν) :
    ν / (32 * (C.pi (k + 1) hk').side) * dinfDiam (Γ.toFinset.biUnion network) ≤
      ν / 32 * (Γ.map fun A ↦ A.toInsertionGroup.size C.M).sum := by
  have hs : 0 < ((C.pi (k + 1) hk').side : ℝ) := Nat.cast_pos.2 (CubeGrid.side_pos _)
  have hd := dinfDiam_biUnion_network_le_of_isCluster hF hP hγ act hΓ
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  rw [← mul_assoc, div_mul_eq_div_div, div_mul_cancel₀ _ hs.ne']

end CoreLean.WilsonLoop.StepGroup
