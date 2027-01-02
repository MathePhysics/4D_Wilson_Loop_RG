module

public import CoreLean.WilsonLoop.Proof.OldOccurrences
public import CoreLean.WilsonLoop.Proof.ProductionBounds
public import CoreLean.WilsonLoop.Proof.RootedSums
public import CoreLean.WilsonLoop.Cluster.Occurrences
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Indicator
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.RootedConnectedSum

/-!
# The rooted sums of the occurrence vertices

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:count`) describes a group
of the step `k + 1` by vertices of three kinds.  An *occurrence vertex* is a pair `(Γ, n)` of a
cluster `Γ` of the reference gas of the step `k` and an integer `n ≥ 1`, with the cube set
`K(Γ) = ⋃_{W ∈ Γ} K(W)`, the number `s(Γ) = Σ_{W ∈ Γ} s(W)` (over the distinct groups of `Γ`) and
the weight `w(Γ, n) = (|φ_k(Γ)|ⁿ / n!) e^{4 ν s(Γ)}` (`eq:vertex-weights`).  This file proves
`prop:rooted-sums`(iii), the rooted sum of these vertices at a cube of `π_{k+1}`.

The reference gas of the step `k` is the hard-core gas of the groups made at the step `k`, with the
activities `c_W` and the incompatibility of the groups.  [WL]'s proof checks the condition of
Kotecký and Preiss with `a(W) = (ν/64) σ(W)` and `d(W) = 1/60 + (ν/32) σ(W)`: a group incompatible
with `W` is made at one of the at most `81 #X_W` cubes of `π_k` which belong to `X_W` or touch it,
and the production clause bounds the groups made at each of them.  The rooted bound of the cluster
expansion with the external polymer `Δ` (`HardCoreGas.tsum_occurrence_le`) and
`prop:rooted-sums`(i) at `Δ` then give the claim.

## Main definitions

* `CoreLean.WilsonLoop.TermGroup.clusterCubeSet`, `CoreLean.WilsonLoop.TermGroup.clusterCubeSize`:
  the cube set `K(Γ)` and the number `s(Γ)` of a multiset of groups.
* `DressedLoopForm.occurrenceWeight`: the weight `w(Γ, n)` of an occurrence vertex, with the
  number `φ_k(Γ)` of the form (`DressedLoopForm.clusterNumber`).

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.exists_mem_enlarge_inner_sites_subset`: a union of cubes within
  distance `1` of another contains a cube of the grid which belongs to the other or touches it.
* `CoreLean.WilsonLoop.TermGroup.exists_isMadeAt_mem_enlarge`: a group whose domain comes within
  distance `1` of that of a group `W`, both made at the step `k`, is made at one of the at most
  `81 #X_W` cubes of `π_k` which belong to `X_W` or touch it.
* `DressedLoopForm.IsDressed.tsum_incompatible_productionWeight_le`: the groups made at the step
  `k` which are incompatible with one of them, `W`, have production weights summing to at most
  `81 #X_W · 2 C_{S'} ρ_k`.
* `DressedLoopForm.HasRootBoundInputs.kp_referenceGas`: the Kotecký–Preiss estimate on the
  term without large fields, under the smallness hypothesis of `prop:rooted-sums`(iii).
* `DressedLoopForm.HasRootBoundInputs.summable_subtracted_mul_exp`: convergence of the
  weighted activity sum needed for the expansion.
* `CoreLean.WilsonLoop.TermGroup.four_mul_clusterCubeSize_add_le`: `eq:member-share` for a
  multiset of groups.
* `DressedLoopForm.HasRootBoundInputs.tsum_occurrenceWeight_map_val_cubeSet_le`: (iii) for the
  clusters of the reference gas `DressedLoopForm.referenceGas`.
* `DressedLoopForm.HasRootBoundInputs.tsum_occurrenceWeight_cubeSet_le`: [WL]
  `prop:rooted-sums`(iii), for the clusters of the reference gas as multisets of groups of the term.
* `DressedLoopForm.HasRootBoundInputs.rootedSumLE_occurrenceWeight`: (iii) as the bound of the
  rooted sums of the occurrence vertices which the tree bound of the count asks for
  (`SimpleGraph.RootedSumLE`, `thm:size-bound`).

The last three ask only for the inputs of the root bound (`DressedLoopForm.HasRootBoundInputs`) and
for touch-connected domains of the groups made at the step; the versions for a dressed loop, in the
namespace `DressedLoopForm.IsDressed`, are corollaries.

## Implementation notes

As in `Proof/RootedSums.lean`, `Λ̄ = Λ_* = Λ`, and the statements about the class take [WL]'s unit
constant `u_⋆ = unitConstant Λ` of the clause `DressedLoopForm.IsDressed.geomSize_le`
(`#_j(X_W) + n_j(W)/M ≤ u_⋆ σ(W)`), so that the hypothesis of (iii),
`10368 u_⋆ e^{1/60} C_{S'} ρ_k ≤ ν`, reads `5184 u_⋆ e^{1/60} b.productionBound ≤ ν` with
`b.productionBound = 2 C_{S'} ρ_k`, and the bound `6 K_box C_{S'} ρ_k` reads
`3 K_box b.productionBound`.  The numbers `φ_k(Γ)` of the occurrence vertices are those of the
interactions of the form, `DressedLoopForm.clusterNumber`, the cluster weights of the reference gas
of the step (`DressedLoopForm.clusterNumber_map_val`), as in [WL], where one `φ_k` enters `Q_k`
(`eq:old-occurrences`) and the occurrence vertices.  The proof works in the reference gas, whose
polymers are the groups made at the step `k`; the clusters of the gas and their numbers are those of
the form (`DressedLoopForm.isReferenceCluster_map_val_iff`), which vanish off them.

## References

* [WL] `sec:count`, `eq:vertex-weights`, `eq:member-share`, `eq:production-clause`,
  `sec:reference-gas`, `prop:rooted-sums`(iii); [FV, Theorem 5.4].
-/

@[expose] public section

open Finset

open scoped ENNReal Nat

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Two unions of cubes within distance one -/

namespace CubeGrid

variable {n : ℕ} [NeZero n]

/-- **A union of cubes within distance `1` of another contains a cube near it**: if `T` meets the
sites within distance `1` of `S`, both unions of cubes of the grid `g`, then `T` contains a cube of
`g` which belongs to `S` or touches it, a cube of `(S)^∼` (`Cubes.enlarge`). -/
theorem exists_mem_enlarge_inner_sites_subset {g : CubeGrid n} {S T : Finset (Site n)}
    (hS : g.IsUnion S) (hT : g.IsUnion T) (h : ¬Disjoint (siteNbhd S 1) T) :
    ∃ p ∈ Cubes.enlarge (g.inner S), g.sites p ⊆ T := by
  obtain ⟨y, hy, hyT⟩ := not_disjoint_iff.1 h
  rw [← hS.unionSites_inner] at hy
  refine ⟨g.cubeOf y, ?_, hT y hyT⟩
  rw [← Cubes.enlargeIter_one]
  exact cubeOf_mem_enlargeIter_of_mem_siteNbhd (by rw [mul_one]; exact g.side_pos) hy

end CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {d : κ → ℕ} {π : ∀ c, UnitaryRep G (d c)}
  {γ : κ → List (Bond C.size)}

-- The home of this lemma is next to `CubeSystem.pi` (`Core/Scales.lean`); it is here to spare
-- the many dependents of that file a rebuild.
/-- The grids `π_j` of the cube system depend only on `j`. -/
theorem CubeSystem.pi_congr (C : CubeSystem) {j j' : ℕ} (h : j = j')
    (hj : j ≤ C.k) (hj' : j' ≤ C.k) : C.pi j hj = C.pi j' hj' := by
  subst h
  rfl

namespace TermGroup

variable {hk : k ≤ C.k}

/-- **The domain of a group made at the step `k` is a union of cubes of `π_k`**. -/
theorem isUnion_pi_unionSites_domain {W : TermGroup C γ hk} (hW : (W.1 : ℕ) + 1 = k) :
    (C.pi k hk).IsUnion ((C.groupGrid hk W.1).unionSites W.2.domain) :=
  C.pi_congr hW _ hk ▸ CubeGrid.isUnion_unionSites W.2.domain

/-- The cubes of `π_k` in the domain of a group made at the step `k` are those of its domain. -/
theorem card_pi_inner_domain {W : TermGroup C γ hk} (hW : (W.1 : ℕ) + 1 = k) :
    #((C.pi k hk).inner ((C.groupGrid hk W.1).unionSites W.2.domain)) = #W.2.domain :=
  C.pi_congr hW _ hk ▸ by rw [CubeGrid.inner_unionSites]

/-- **A group whose domain comes within distance `1` of the domain of a group `W`**, both made
at the step `k`, is made at a cube of `π_k` which belongs to `X_W` or touches it ([WL]
`prop:rooted-sums`(iii), its proof; `lem:root-bound`). -/
theorem exists_isMadeAt_mem_enlarge {W W' : TermGroup C γ hk} (hW : (W.1 : ℕ) + 1 = k)
    (hW' : (W'.1 : ℕ) + 1 = k)
    (h : ¬Disjoint (siteNbhd ((C.groupGrid hk W.1).unionSites W.2.domain) 1)
      ((C.groupGrid hk W'.1).unionSites W'.2.domain)) :
    ∃ p ∈ Cubes.enlarge ((C.pi k hk).inner ((C.groupGrid hk W.1).unionSites W.2.domain)),
      W'.IsMadeAt (.inr p) := by
  obtain ⟨p, hp, hpT⟩ := CubeGrid.exists_mem_enlarge_inner_sites_subset
    (isUnion_pi_unionSites_domain hW) (isUnion_pi_unionSites_domain hW') h
  exact ⟨p, hp, hW', hpT⟩

/-- At most `81 #X_W` cubes of `π_k` belong to the domain of a group made at the step `k` or touch
it. -/
theorem card_enlarge_inner_domain_le {W : TermGroup C γ hk} (hW : (W.1 : ℕ) + 1 = k) :
    #(Cubes.enlarge ((C.pi k hk).inner ((C.groupGrid hk W.1).unionSites W.2.domain))) ≤
      81 * #W.2.domain := by
  rw [← card_pi_inner_domain hW, ← Cubes.enlargeIter_one]
  exact Cubes.card_enlargeIter_le_two_mul_add_one 1 _

/-! ### The cube set of a multiset of groups -/

open scoped Classical in
/-- **The cube set of a multiset of groups** `K(Γ) = ⋃_{W ∈ Γ} K(W)` ([WL] `sec:count`, the
occurrence vertices), for the cube sets `K(W)` of `lem:cube-set-sizes`(i) on the grid `g`. -/
def clusterCubeSet (Γ : Multiset (TermGroup C γ hk)) (g : CubeGrid C.size) (Λ : ℝ) :
    Finset g.Idx :=
  Γ.toFinset.biUnion fun W ↦ W.cubeSet g Λ

open scoped Classical in
/-- **The number of a multiset of groups** `s(Γ) = Σ_{W ∈ Γ} s(W)`, the sum over the distinct
groups of `Γ` ([WL] `sec:count`, the occurrence vertices), for the numbers `s(W)` of
`lem:cube-set-sizes`(i) on the grid `g` with traversals of `s` fine bonds. -/
def clusterCubeSize (Γ : Multiset (TermGroup C γ hk)) (g : CubeGrid C.size) (s : ℕ) (Λ : ℝ) : ℝ :=
  ∑ W ∈ Γ.toFinset, W.cubeSize g s Λ

/-- A cube belongs to the cube set of a multiset of groups iff it belongs to that of a member. -/
theorem mem_clusterCubeSet {Γ : Multiset (TermGroup C γ hk)} {g : CubeGrid C.size} {Λ : ℝ}
    {Δ : g.Idx} : Δ ∈ clusterCubeSet Γ g Λ ↔ ∃ W ∈ Γ, Δ ∈ W.cubeSet g Λ := by
  classical
  simp [clusterCubeSet]

/-- **[WL] `eq:member-share` for a multiset of groups**: for the groups of the step `k` with
touch-connected domains and `#_j(X_W) + n_j(W)/M ≤ u_⋆ σ(W)`, `u_⋆ ≥ 1`,
`4 ν s(Γ) + 2 ν |K(Γ)| ≤ Σ_{W ∈ Γ} (1/60 + (ν/32) σ(W))`, the sum over
`Γ` with multiplicities, under the first two conditions of `eq:count-conditions`.  The cube set
of `Γ` has at most the sum of the cardinalities of those of its distinct members, and each of
these satisfies `eq:member-share` (`four_mul_cubeSize_add_le`). -/
theorem four_mul_clusterCubeSize_add_le [Finite κ] (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m]
    {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    {Γ : Multiset (TermGroup C γ hk)} (hΓ : ∀ W ∈ Γ, Cubes.IsTouchConn W.2.domain)
    {ustar : ℝ} (hu : 1 ≤ ustar) (hσΓ : ∀ W ∈ Γ, W.2.geomSize C.M ≤ ustar * W.2.size)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (hL : 6 * 10 ^ 6 * Λ * ustar ≤ C.L) :
    4 * ν * clusterCubeSize Γ (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ +
        2 * (ν * #(clusterCubeSet Γ (C.pi (k + 1) hk') Λ)) ≤
      (Γ.map fun W ↦ 1 / 60 + ν / 32 * W.2.size).sum := by
  classical
  set g := C.pi (k + 1) hk'
  have hK : (#(clusterCubeSet Γ g Λ) : ℝ) ≤ ∑ W ∈ Γ.toFinset, (#(W.cubeSet g Λ) : ℝ) := by
    rw [clusterCubeSet]
    exact_mod_cast card_biUnion_le
  calc 4 * ν * clusterCubeSize Γ g (C.L ^ (k + 1)) Λ + 2 * (ν * #(clusterCubeSet Γ g Λ))
      ≤ ∑ W ∈ Γ.toFinset, (4 * ν * W.cubeSize g (C.L ^ (k + 1)) Λ +
          2 * (ν * #(W.cubeSet g Λ))) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, clusterCubeSize]
        gcongr
    _ ≤ ∑ W ∈ Γ.toFinset, (1 / 60 + ν / 32 * W.2.size) :=
        sum_le_sum fun W hW ↦ W.four_mul_cubeSize_add_le hk' hγ
          (hΓ W (Multiset.mem_toFinset.1 hW)) hu (hσΓ W (Multiset.mem_toFinset.1 hW)) hν0 hν hL
    _ ≤ (Γ.map fun W ↦ 1 / 60 + ν / 32 * W.2.size).sum := by
        rw [Finset.sum_multiset_map_count]
        refine sum_le_sum fun W hW ↦ ?_
        have h1 : (1 : ℝ) ≤ Γ.count W := by
          exact_mod_cast Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 hW)
        have h0 : 0 ≤ 1 / 60 + ν / 32 * W.2.size := by
          have := W.2.one_le_size
          positivity
        rw [nsmul_eq_mul]
        exact le_mul_of_one_le_left h0 h1

end TermGroup

namespace DressedLoopForm

variable (F : DressedLoopForm t γ (d := d))

/-! ### The occurrence vertices -/

/-- **The number subtracted at the production of a group is bounded by its size**: the weighted
`|c_W|` is at most the weighted size `e^{θ(W) + ν σ(W) + ν_e ext(W)} S_W ℓ_W`, as `|c_W| ≤ S_W`
([WL] `prop:rooted-sums`(iii), `lem:root-bound`). -/
theorem enorm_subtracted_le_productionWeight {Λ : ℝ} (c : DressedLoopConstants Λ)
    (W : TermGroup C γ t.label.ord_le) :
    ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ)) * ‖F.subtracted W‖ₑ ≤
      F.productionWeight c W := by
  have hℓ : (1 : ℝ) ≤ W.2.domain.card := by exact_mod_cast W.2.domain_nonempty.card_pos
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_add_self
  exact le_mul_of_one_le_right (Real.exp_pos _).le hℓ

/-- **The weight of an occurrence vertex** `w(Γ, n) = act(Γ, n) e^{4 ν s(Γ)}` ([WL]
`eq:vertex-weights`), with the activity `act(Γ, n) = |φ_k(Γ)|ⁿ / n!` of an occurrence of the
cluster `Γ` of the reference gas of the step `k`, `φ_k(Γ)` its cluster weight, and the number
`s(Γ)` of its distinct groups (`TermGroup.clusterCubeSize`) on `π_{k+1}`.  Its second weight is
`b(Γ) = ν |K(Γ)|` (`TermGroup.clusterCubeSet`). -/
def occurrenceWeight (c : DressedLoopConstants Λ) (hk' : k + 1 ≤ C.k)
    (Γ : Multiset (TermGroup C γ t.label.ord_le)) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (4 * c.ν * TermGroup.clusterCubeSize Γ
      (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ)) *
    ENNReal.ofReal (‖F.clusterNumber Γ‖ ^ n / n !)

/-- The weight of an occurrence vertex is finite ([WL] `eq:vertex-weights`). -/
theorem occurrenceWeight_ne_top (c : DressedLoopConstants Λ) (hk' : k + 1 ≤ C.k)
    (Γ : Multiset (TermGroup C γ t.label.ord_le)) (n : ℕ) : F.occurrenceWeight c hk' Γ n ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- **The weighted number subtracted at the production of a group**:
`|c_W| e^{a(W) + d(W)} = e^{1/60} e^{(3/64) ν σ(W)} |c_W|` with the weights `a(W) = (ν/64) σ(W)` and
`d(W) = 1/60 + (ν/32) σ(W)` of [WL] `prop:rooted-sums`(iii), its proof. -/
theorem ofReal_subtracted_mul_exp_eq {Λ : ℝ} (c : DressedLoopConstants Λ)
    (W : TermGroup C γ t.label.ord_le) :
    ENNReal.ofReal (‖F.subtracted W‖ *
        Real.exp (c.ν / 64 * W.2.size + (1 / 60 + c.ν / 32 * W.2.size))) =
      ENNReal.ofReal (Real.exp (1 / 60)) *
        (ENNReal.ofReal (Real.exp (3 / 64 * c.ν * W.2.size)) * ‖F.subtracted W‖ₑ) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.exp_add, mul_comm]
  ring_nf

namespace HasRootBoundInputs

variable {F} {c : DressedLoopConstants Λ} {b : DressedLoopBounds}

/-- **The groups made at the step which are incompatible with one of them** ([WL]
`prop:rooted-sums`(iii), its proof; `lem:root-bound`): on the term without large-field regions, for
a group `W` made at the step `k`, the groups made at the step `k` and incompatible with `W` satisfy
`Σ_{W' ≁ W} e^{θ(W') + ν σ(W') + ν_e ext(W')} S_{W'} ℓ_{W'} ≤ 81 #X_W · 2 C_{S'} ρ_k`: each of them
is made at one of the at most `81 #X_W` cubes of `π_k` which belong to `X_W` or touch it
(`def:dressed-loop`(vii): the domains of incompatible groups meet), and `eq:production-clause`
holds at each of these cubes. -/
theorem tsum_incompatible_productionWeight_le (h : F.HasRootBoundInputs c b)
    (hZ : t.label.NoLargeFields) {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.madeGroups) :
    ∑' W', {W' | W' ∈ F.madeGroups ∧ F.Incompatible W' W}.indicator (F.productionWeight c) W' ≤
      81 * #W.2.domain * ENNReal.ofReal b.productionBound := by
  set E := Cubes.enlarge ((C.pi k t.label.ord_le).inner
    ((C.groupGrid t.label.ord_le W.1).unionSites W.2.domain))
  calc ∑' W', {W' | W' ∈ F.madeGroups ∧ F.Incompatible W' W}.indicator (F.productionWeight c) W'
      ≤ ∑ p ∈ E, ∑' W', {W' | W' ∈ F.groups ∧ W'.IsMadeAt (.inr p)}.indicator
        (F.productionWeight c) W' := by
        -- each of them is made at a cube of `π_k` in `X_W` or touching it
        refine ENNReal.tsum_indicator_le_sum_tsum_indicator fun W' ⟨⟨hW'g, hW'k⟩, hinc⟩ ↦ ?_
        obtain ⟨p, hp, hmade⟩ := TermGroup.exists_isMadeAt_mem_enlarge hW.2 hW'k
          (h.domains_meet W hW.1 W' hW'g (F.incompatible_symm _ _ hinc))
        exact ⟨p, hp, ⟨hW'g, hmade⟩, le_rfl⟩
    _ ≤ ∑ _p ∈ E, ENNReal.ofReal b.productionBound :=
        sum_le_sum fun p _ ↦ h.tsum_productionWeight_le hZ (.inr p)
    _ = #E * ENNReal.ofReal b.productionBound := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact_mod_cast TermGroup.card_enlarge_inner_domain_le hW.2

/-- **The weighted number subtracted at the production of a group made at the step**:
`|c_W| e^{a(W) + d(W)} ≤ e^{1/60} e^{θ(W) + ν σ(W) + ν_e ext(W)} S_W ℓ_W`, as `|c_W| ≤ S_W`,
`θ(W) ≥ 0` and `(3/64) ν ≤ ν` ([WL] `prop:rooted-sums`(iii), its proof). -/
theorem ofReal_subtracted_mul_exp_le
    (h : F.HasRootBoundInputs c b) {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ F.groups) :
    ENNReal.ofReal (‖F.subtracted W‖ *
        Real.exp (c.ν / 64 * W.2.size + (1 / 60 + c.ν / 32 * W.2.size))) ≤
      ENNReal.ofReal (Real.exp (1 / 60)) * F.productionWeight c W := by
  rw [F.ofReal_subtracted_mul_exp_eq c W]
  refine mul_le_mul_right ((mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 ?_)) _).trans (F.enorm_subtracted_le_productionWeight c W)) _
  have := h.θ_nonneg W hW
  have := c.ν_pos
  have := W.2.one_le_size
  have hext : 0 ≤ W.extent := InsertionGroup.extent_nonneg _ _ _
  have := mul_nonneg c.extentRate_pos.le hext
  rw [TermGroup.sizeWeight]
  nlinarith

/-- **The groups made at the step have summable weighted subtracted numbers** ([WL]
`prop:rooted-sums`(iii), `lem:root-bound`: the summability which the expansion of the reference gas
reads from `eq:production-clause`): on the term without large-field regions,
`Σ_W |c_W| e^{a(W) + d(W)} < ∞` over the groups made at the step `k`, with `a(W) = (ν/64) σ(W)`
and `d(W) = 1/60 + (ν/32) σ(W)`.  Each of them is made at the traversal of the step `k` of a place
of its intervals, of which there are finitely many, and `eq:production-clause` holds at each
traversal (`ofReal_subtracted_mul_exp_le`). -/
theorem summable_subtracted_mul_exp [Finite κ]
    (h : F.HasRootBoundInputs c b) (hZ : t.label.NoLargeFields) :
    Summable fun W : F.madeGroups ↦ ‖F.subtracted W‖ *
      Real.exp (c.ν / 64 * W.1.2.size + (1 / 60 + c.ν / 32 * W.1.2.size)) := by
  let := Fintype.ofFinite κ
  set T : (Σ c, Fin (γ c).length) → κ × ℕ := fun p ↦ (p.1, (p.2 : ℕ) / C.L ^ k)
  -- each group made at the step is charged to the traversal of one of its places
  have hle : ∑' W : F.madeGroups, ENNReal.ofReal (‖F.subtracted W‖ *
      Real.exp (c.ν / 64 * W.1.2.size + (1 / 60 + c.ν / 32 * W.1.2.size))) ≤
        ∑ p, ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt (.inl (T p))}.indicator
          (fun W ↦ ENNReal.ofReal (Real.exp (1 / 60)) * F.productionWeight c W) W := by
    refine (tsum_subtype F.madeGroups fun W ↦ ENNReal.ofReal (‖F.subtracted W‖ *
      Real.exp (c.ν / 64 * W.2.size + (1 / 60 + c.ν / 32 * W.2.size)))).le.trans ?_
    refine ENNReal.tsum_indicator_le_sum_tsum_indicator fun W hW ↦ ?_
    obtain ⟨p, hp⟩ := W.2.places_nonempty
    exact ⟨p, mem_univ p, ⟨hW.1, hW.2, mem_image_of_mem _ hp⟩, h.ofReal_subtracted_mul_exp_le hW.1⟩
  -- and `eq:production-clause` holds at each of the finitely many traversals
  refine ENNReal.summable_of_tsum_ofReal_ne_top (fun _ ↦ by positivity)
    (ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun p _ ↦ ?_) hle)
  simp_rw [Set.indicator_mul_right _ (fun _ ↦ ENNReal.ofReal (Real.exp (1 / 60))),
    ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.tsum_productionWeight_le hZ (.inl (T p))))

/-- **The condition of Kotecký and Preiss for the reference gas** ([WL] `lem:root-bound`,
`prop:rooted-sums`(iii)): on a term without large fields, if `10368 u_⋆ e^{1/60} C_{S'} ρ_k ≤ ν`
(`b.productionBound = 2 C_{S'} ρ_k`, `u_⋆ = unitConstant Λ`), the reference gas of the step `k`
satisfies `Σ_{W' ≁ W} |c_{W'}| e^{a(W') + d(W')} ≤ a(W)` with `a(W) = (ν/64) σ(W)` and
`d(W) = 1/60 + (ν/32) σ(W)`: by `tsum_incompatible_productionWeight_le` the left side is at most
`81 #X_W e^{1/60} · 2 C_{S'} ρ_k ≤ 81 u_⋆ σ(W) e^{1/60} · 2 C_{S'} ρ_k ≤ (ν/64) σ(W)`, as
`#X_W ≤ u_⋆ σ(W)` (`geomSize_le`). -/
theorem kp_referenceGas (h : F.HasRootBoundInputs c b) (hZ : t.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν) :
    F.referenceGas.KP (fun W ↦ ‖F.subtracted W‖ * Real.exp (1 / 60 + c.ν / 32 * W.1.2.size))
      fun W ↦ c.ν / 64 * W.1.2.size := by
  intro W
  set f : TermGroup C γ t.label.ord_le → ℝ := fun W' ↦ ‖F.subtracted W'‖ *
    Real.exp (c.ν / 64 * W'.2.size + (1 / 60 + c.ν / 32 * W'.2.size))
  have hf : ∀ W' : {W' // F.referenceGas.Incompatible W' W},
      ‖F.subtracted W'.1‖ * Real.exp (1 / 60 + c.ν / 32 * W'.1.1.2.size) *
        Real.exp (c.ν / 64 * W'.1.1.2.size) = f W'.1 := fun W' ↦ by
    simp only [f, mul_assoc, ← Real.exp_add, add_comm (c.ν / 64 * _)]
  simp only [hf]
  have hσ := W.1.2.one_le_size
  have hf0 : ∀ W', 0 ≤ f W' := fun _ ↦ by positivity
  suffices hle : ∑' W' : {W' // F.referenceGas.Incompatible W' W}, ENNReal.ofReal (f W'.1) ≤
      ENNReal.ofReal (c.ν / 64 * W.1.2.size) from
    ⟨ENNReal.summable_of_tsum_ofReal_ne_top (fun _ ↦ hf0 _) (hle.trans_lt ENNReal.ofReal_lt_top).ne,
      ENNReal.tsum_le_of_tsum_ofReal_le (fun _ ↦ hf0 _) (by have := c.ν_pos; positivity) hle⟩
  have hsub := tsum_subtype_subtype F.madeGroups (fun W' ↦ F.Incompatible W' W)
    (fun W' ↦ ENNReal.ofReal (f W'))
  calc ∑' W' : {W' // F.referenceGas.Incompatible W' W}, ENNReal.ofReal (f W'.1)
      = ∑' W', {W' | W' ∈ F.madeGroups ∧ F.Incompatible W' W}.indicator
          (fun W' ↦ ENNReal.ofReal (f W')) W' := hsub
    _ ≤ ∑' W', ENNReal.ofReal (Real.exp (1 / 60)) *
          {W' | W' ∈ F.madeGroups ∧ F.Incompatible W' W}.indicator (F.productionWeight c) W' := by
        refine tsum_le_tsum fun W' ↦ ?_
        by_cases hW' : W' ∈ {W' | W' ∈ F.madeGroups ∧ F.Incompatible W' W}
        · rw [Set.indicator_of_mem hW', Set.indicator_of_mem hW']
          exact h.ofReal_subtracted_mul_exp_le hW'.1.1
        · rw [Set.indicator_of_notMem hW', Set.indicator_of_notMem hW', mul_zero]
    _ ≤ ENNReal.ofReal (Real.exp (1 / 60)) *
          (81 * #W.1.2.domain * ENNReal.ofReal b.productionBound) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (h.tsum_incompatible_productionWeight_le hZ W.2) _
    _ ≤ ENNReal.ofReal (c.ν / 64 * W.1.2.size) := by
        have h81 : (81 * (#W.1.2.domain : ℝ≥0∞)) = ENNReal.ofReal (81 * (#W.1.2.domain : ℕ)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        rw [h81, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        -- `#X_W ≤ u_⋆ σ(W)`, so that `u_⋆ > 0`
        have hX : (#W.1.2.domain : ℝ) ≤ unitConstant Λ * W.1.2.size :=
          (W.1.2.card_domain_le_geomSize C.M).trans (h.geomSize_le W.1 W.2.1)
        have hX1 : (1 : ℝ) ≤ #W.1.2.domain := by exact_mod_cast W.1.2.domain_nonempty.card_pos
        -- `u_⋆ > 0` from `1 ≤ #X_W ≤ u_⋆ σ(W)`: `unitConstant_pos` would need `Λ > 0`
        have hu : 0 < unitConstant Λ := by nlinarith [W.1.2.size_pos]
        have h1 : Real.exp (1 / 60) * b.productionBound ≤ c.ν / (5184 * unitConstant Λ) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        calc Real.exp (1 / 60) * (81 * (#W.1.2.domain : ℕ) * b.productionBound)
            = 81 * (#W.1.2.domain : ℕ) * (Real.exp (1 / 60) * b.productionBound) := by ring
          _ ≤ 81 * (#W.1.2.domain : ℕ) * (c.ν / (5184 * unitConstant Λ)) := by gcongr
          _ ≤ 81 * (unitConstant Λ * W.1.2.size) * (c.ν / (5184 * unitConstant Λ)) := by
              have := c.ν_pos; gcongr
          _ = c.ν / 64 * W.1.2.size := by field_simp; ring

/-- **[WL] `lem:root-bound` on the term without large-field regions: the numbers of the clusters
are summable**, `Σ_Γ |φ_k(Γ)| < ∞` over the multisets of groups of the term, if
`10368 u_⋆ e^{1/60} C_{S'} ρ_k ≤ ν`: the reference gas satisfies the condition of Kotecký and Preiss
(`kp_referenceGas`), and the weighted numbers subtracted at the production are summable
(`summable_subtracted_mul_exp`).  On these terms the clause `summable_clusterNumber` of the class
follows from the root-bound inputs (`DressedLoopForm.summable_norm_clusterNumber_of_kp`). -/
theorem summable_norm_clusterNumber_of_noLargeFields [Finite κ]
    (h : F.HasRootBoundInputs c b) (hZ : t.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν) :
    Summable fun Γ : Multiset (TermGroup C γ t.label.ord_le) ↦ ‖F.clusterNumber Γ‖ :=
  F.summable_norm_clusterNumber_of_kp
    (fun W ↦ by have := W.1.2.size_pos; have := c.ν_pos; positivity)
    (h.kp_referenceGas hZ hρ) (h.summable_subtracted_mul_exp hZ)

end HasRootBoundInputs

namespace HasProductionBounds

variable {F} {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ}
  {hG : G.LieInput}

/-- Bound incompatible production weights without large fields ([WL] `lem:root-bound`). -/
theorem tsum_incompatible_productionWeight_le (h : F.HasProductionBounds c b a hG)
    (hZ : t.label.NoLargeFields) {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.madeGroups) :
    ∑' W', {W' | W' ∈ F.madeGroups ∧ F.Incompatible W' W}.indicator (F.productionWeight c) W' ≤
      81 * #W.2.domain * ENNReal.ofReal b.productionBound :=
  h.toHasRootBoundInputs.tsum_incompatible_productionWeight_le hZ hW

/-- Production bounds control the weighted subtraction ([WL] `prop:rooted-sums`(iii)). -/
theorem ofReal_subtracted_mul_exp_le
    (h : F.HasProductionBounds c b a hG) {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ F.groups) :
    ENNReal.ofReal (‖F.subtracted W‖ *
        Real.exp (c.ν / 64 * W.2.size + (1 / 60 + c.ν / 32 * W.2.size))) ≤
      ENNReal.ofReal (Real.exp (1 / 60)) * F.productionWeight c W :=
  h.toHasRootBoundInputs.ofReal_subtracted_mul_exp_le hW

/-- Weighted subtractions are summable without large fields ([WL] `lem:root-bound`). -/
theorem summable_subtracted_mul_exp [Finite κ]
    (h : F.HasProductionBounds c b a hG) (hZ : t.label.NoLargeFields) :
    Summable fun W : F.madeGroups ↦ ‖F.subtracted W‖ *
      Real.exp (c.ν / 64 * W.1.2.size + (1 / 60 + c.ν / 32 * W.1.2.size)) :=
  h.toHasRootBoundInputs.summable_subtracted_mul_exp hZ

/-- Small production gives KP without large fields ([WL] `eq:kp-condition`). -/
theorem kp_referenceGas (h : F.HasProductionBounds c b a hG) (hZ : t.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν) :
    F.referenceGas.KP (fun W ↦ ‖F.subtracted W‖ * Real.exp (1 / 60 + c.ν / 32 * W.1.2.size))
      fun W ↦ c.ν / 64 * W.1.2.size :=
  h.toHasRootBoundInputs.kp_referenceGas hZ hρ

/-- Small production gives cluster summability without large fields ([WL] `lem:root-bound`). -/
theorem summable_norm_clusterNumber_of_noLargeFields [Finite κ]
    (h : F.HasProductionBounds c b a hG) (hZ : t.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν) :
    Summable fun Γ : Multiset (TermGroup C γ t.label.ord_le) ↦ ‖F.clusterNumber Γ‖ :=
  h.toHasRootBoundInputs.summable_norm_clusterNumber_of_noLargeFields hZ hρ

end HasProductionBounds

namespace IsDressed

variable [Fintype κ] {F} {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ}
  {hG : G.LieInput}

/-- Incompatible production weights in a dressed loop ([WL] `lem:root-bound`). -/
theorem tsum_incompatible_productionWeight_le (h : F.IsDressed π c b a hG)
    (hZ : t.label.NoLargeFields) {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.madeGroups) :
    ∑' W', {W' | W' ∈ F.madeGroups ∧ F.Incompatible W' W}.indicator (F.productionWeight c) W' ≤
      81 * #W.2.domain * ENNReal.ofReal b.productionBound :=
  h.toHasRootBoundInputs.tsum_incompatible_productionWeight_le hZ hW

/-- The weighted subtraction estimate in a dressed loop ([WL] `prop:rooted-sums`(iii)). -/
theorem ofReal_subtracted_mul_exp_le (h : F.IsDressed π c b a hG) {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ F.groups) :
    ENNReal.ofReal (‖F.subtracted W‖ *
        Real.exp (c.ν / 64 * W.2.size + (1 / 60 + c.ν / 32 * W.2.size))) ≤
      ENNReal.ofReal (Real.exp (1 / 60)) * F.productionWeight c W :=
  h.toHasRootBoundInputs.ofReal_subtracted_mul_exp_le hW

/-- Summability of weighted subtractions in a dressed loop ([WL] `lem:root-bound`). -/
theorem summable_subtracted_mul_exp (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields) :
    Summable fun W : F.madeGroups ↦ ‖F.subtracted W‖ *
      Real.exp (c.ν / 64 * W.1.2.size + (1 / 60 + c.ν / 32 * W.1.2.size)) :=
  h.toHasRootBoundInputs.summable_subtracted_mul_exp hZ

/-- Kotecký–Preiss for a dressed loop under the smallness hypothesis
of [WL] `prop:rooted-sums`(iii). -/
theorem kp_referenceGas (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν) :
    F.referenceGas.KP (fun W ↦ ‖F.subtracted W‖ * Real.exp (1 / 60 + c.ν / 32 * W.1.2.size))
      fun W ↦ c.ν / 64 * W.1.2.size :=
  h.toHasRootBoundInputs.kp_referenceGas hZ hρ

/-- Cluster summability in a dressed loop under the smallness hypothesis
of [WL] `prop:rooted-sums`(iii), for `lem:root-bound`. -/
theorem summable_norm_clusterNumber_of_noLargeFields (h : F.IsDressed π c b a hG)
    (hZ : t.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν) :
    Summable fun Γ : Multiset (TermGroup C γ t.label.ord_le) ↦ ‖F.clusterNumber Γ‖ :=
  h.toHasRootBoundInputs.summable_norm_clusterNumber_of_noLargeFields hZ hρ

end IsDressed

namespace HasRootBoundInputs

variable {F} {c : DressedLoopConstants Λ} {b : DressedLoopBounds}

/-- **The clusters of the reference gas are small** ([WL] `prop:rooted-sums`(iii), its proof): on
the term without large-field regions, if `5184 u_⋆ e^{1/60} · 2 C_{S'} ρ_k ≤ ν`, every nonempty
multiset `Γ` of groups made at the step `k` has `|φ_k(Γ)| ≤ e^{1/60} · 2 C_{S'} ρ_k`.  [WL] takes a
cube of `π_k` in the domain of a group `W` of `Γ` as the external polymer; here the rooted bound at
`W` (`HardCoreGas.norm_clusterWeight_mul_exp_le_of_mem`) and `eq:production-clause` at a traversal
of an interval of `W` give the same bound. -/
theorem enorm_clusterWeight_referenceGas_le (h : F.HasRootBoundInputs c b)
    (hZ : t.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    {Γ : Multiset F.madeGroups} (hΓ : Γ ≠ 0) :
    ‖F.referenceGas.clusterWeight Γ‖ₑ ≤ ENNReal.ofReal (Real.exp (1 / 60) * b.productionBound) := by
  obtain ⟨W, hWΓ⟩ := Multiset.exists_mem_of_ne_zero hΓ
  have h1 := F.referenceGas.norm_clusterWeight_mul_exp_le_of_mem (hbar := fun W ↦ ‖F.subtracted W‖)
    (fun _ ↦ le_rfl) (h.kp_referenceGas hZ hρ) hWΓ
  have hd : 0 ≤ (Γ.map fun W : F.madeGroups ↦ 1 / 60 + c.ν / 32 * W.1.2.size).sum :=
    Multiset.sum_nonneg fun x hx ↦ by
      obtain ⟨W', -, rfl⟩ := Multiset.mem_map.1 hx
      have := W'.1.2.one_le_size
      have := c.ν_pos
      positivity
  rw [← ofReal_norm, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp hd)).trans h1)).trans ((h.ofReal_subtracted_mul_exp_le W.2.1).trans
      (mul_le_mul_right ?_ _))
  -- `W` is made at a traversal of one of its intervals
  obtain ⟨p, hp⟩ := W.1.2.places_nonempty
  refine le_trans ?_ (h.tsum_productionWeight_le hZ (.inl (p.1, (p.2 : ℕ) / C.L ^ k)))
  refine le_trans ?_ (le_tsum _ W.1)
  rw [Set.indicator_of_mem (show W.1 ∈ {W' | W' ∈ F.groups ∧
    W'.IsMadeAt (.inl (p.1, (p.2 : ℕ) / C.L ^ k))} from ⟨W.2.1, W.2.2, mem_image_of_mem _ hp⟩)]

/-- **The rooted activities at a cube** ([WL] `prop:rooted-sums`(iii), its proof): by (i), the
groups `W` made at the step `k` with `Δ ∈ S(W)` have
`Σ_W |c_W| e^{a(W) + d(W)} ≤ e^{1/60} K_box · 2 C_{S'} ρ_k`, for `a(W) = (ν/64) σ(W)` and
`d(W) = 1/60 + (ν/32) σ(W)`, since `|c_W| e^{a(W) + d(W)} ≤ e^{1/60} e^{(ν/16) σ(W)} |c_W|`. -/
theorem tsum_subtracted_cubeSet_le [Finite κ]
    (h : F.HasRootBoundInputs c b) (hZ : t.label.NoLargeFields)
    (hconn : ∀ W ∈ F.madeGroups, Cubes.IsTouchConn W.2.domain)
    (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hL : 81 * Λ ≤ C.L) (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' W, {W | W ∈ F.madeGroups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
      (fun W ↦ ENNReal.ofReal (‖F.subtracted W‖ * Real.exp (c.ν / 64 * W.2.size +
        (1 / 60 + c.ν / 32 * W.2.size)))) W ≤
      ENNReal.ofReal (Real.exp (1 / 60)) *
        ENNReal.ofReal (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound) := by
  -- without loops there are no groups
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have hν0 := c.ν_pos
  rw [ENNReal.ofReal_mul (boxCount_nonneg _ (by linarith [hγ.two_le]) _ _ _)]
  refine le_trans ?_ (mul_le_mul_right (TermGroup.tsum_cubeSet_le hk' hγ hL hν0
    (one_le_unitConstant (by linarith [hγ.two_le])) hconn (fun W hW ↦ h.geomSize_le W hW.1)
    (fun W ↦ ‖F.subtracted W‖ₑ) (fun 𝔫 ↦ (tsum_le_tsum fun W ↦ ?_).trans
      (h.tsum_productionWeight_le hZ (.inl 𝔫))) Δ) _)
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun W ↦ ?_
    rw [← Set.indicator_mul_right _ fun _ ↦ ENNReal.ofReal (Real.exp (1 / 60))]
    refine Set.indicator_le_indicator ?_
    rw [F.ofReal_subtracted_mul_exp_eq c W]
    have := W.2.size_nonneg
    gcongr
    linarith
  -- at a traversal the production clause bounds the weighted numbers `|c_W|`
  · refine Set.indicator_le (fun W hW ↦ ?_) W
    rw [Set.indicator_of_mem (show W ∈ {W | W ∈ F.groups ∧ W.IsMadeAt (.inl 𝔫)} from
      ⟨hW.1.1, hW.1.2, hW.2⟩)]
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _).trans
      (F.enorm_subtracted_le_productionWeight c W)
    have hσ : supSizeRate * c.ν * W.2.size ≤ c.ν * W.2.size := by
      rw [supSizeRate]
      nlinarith [W.2.one_le_size]
    rw [TermGroup.sizeWeight]
    linarith [h.θ_nonneg W hW.1.1]

/-- **[WL] `prop:rooted-sums`(iii) in the reference gas**: under the hypotheses of
`tsum_occurrenceWeight_cubeSet_le`, the occurrence vertices `(Γ, n)` at a cube `Δ` of `π_{k+1}`, `Γ`
a cluster of the reference gas of the step `k` (`DressedLoopForm.referenceGas`) and `n ≥ 1`, satisfy
`Σ_{(Γ, n) at Δ} w(Γ, n) e^{2 b(Γ)} ≤ 3 K_box · 2 C_{S'} ρ_k`.

The weights `a(W) = (ν/64) σ(W)` and `d(W) = 1/60 + (ν/32) σ(W)` satisfy the condition of Kotecký
and Preiss (`kp_referenceGas`); `eq:member-share` gives `4 ν s(Γ) + 2 b(Γ) ≤ d(Γ)`
(`TermGroup.four_mul_clusterCubeSize_add_le`); a cluster has `|φ_k(Γ)| ≤ 1`
(`enorm_clusterWeight_referenceGas_le`), so that the sum over the occurrences of the clusters
which contain a group at `Δ` is at most `e Σ_{W at Δ} |c_W| e^{a(W) + d(W)}`
(`HardCoreGas.tsum_occurrence_le`), and (i) bounds this by `e^{1 + 1/60} K_box · 2 C_{S'} ρ_k`
(`tsum_subtracted_cubeSet_le`). -/
theorem tsum_occurrenceWeight_map_val_cubeSet_le [Finite κ]
    (h : F.HasRootBoundInputs c b) (hZ : t.label.NoLargeFields)
    (hconn : ∀ W ∈ F.madeGroups, Cubes.IsTouchConn W.2.domain)
    (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m]
    {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' v : Multiset F.madeGroups × ℕ, {v : Multiset F.madeGroups × ℕ |
        F.referenceGas.IsCluster v.1 ∧ 1 ≤ v.2 ∧
          Δ ∈ TermGroup.clusterCubeSet (v.1.map Subtype.val) (C.pi (k + 1) hk') Λ}.indicator
      (fun v ↦ F.occurrenceWeight c hk' (v.1.map Subtype.val) v.2 * ENNReal.ofReal (Real.exp
        (2 * (c.ν * #(TermGroup.clusterCubeSet (v.1.map Subtype.val) (C.pi (k + 1) hk') Λ))))) v ≤
      3 * ENNReal.ofReal (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound) := by
  set ν := c.ν
  set P := b.productionBound
  -- without loops there are no groups
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have : IsEmpty F.madeGroups := ⟨fun W ↦ IsEmpty.false W.1⟩
    have h0 : ∀ v : Multiset F.madeGroups × ℕ, ¬F.referenceGas.IsCluster v.1 := fun v hv ↦
      hv.ne_zero (Multiset.eq_zero_of_forall_notMem fun W ↦ (IsEmpty.false W).elim)
    simp [h0]
  have hΛ := hγ.two_le
  have hu := one_le_unitConstant (by linarith : (1 : ℝ) ≤ Λ)
  have hν0 := c.ν_pos
  set hbar : F.madeGroups → ℝ := fun W ↦ ‖F.subtracted W‖
  set dW : F.madeGroups → ℝ := fun W ↦ 1 / 60 + ν / 32 * W.1.2.size
  set aW : F.madeGroups → ℝ := fun W ↦ ν / 64 * W.1.2.size
  set S : Set F.madeGroups := {W | Δ ∈ W.1.cubeSet (C.pi (k + 1) hk') Λ}
  have hc : ∀ W, ‖F.referenceGas.activity W‖ ≤ hbar W := fun _ ↦ le_rfl
  have hKP : F.referenceGas.KP (fun W ↦ hbar W * Real.exp (dW W)) aW := h.kp_referenceGas hZ hρ
  -- the groups made at the step at `Δ`, by (i)
  have hf0 : ∀ W : S, 0 ≤ hbar W * Real.exp (aW W + dW W) := fun _ ↦ by positivity
  have hS : ∑' W : S, ENNReal.ofReal (hbar W * Real.exp (aW W + dW W)) ≤
      ENNReal.ofReal (Real.exp (1 / 60)) *
        ENNReal.ofReal (boxCount ν Λ (unitConstant Λ) C.L C.M * P) :=
    (tsum_subtype_subtype F.madeGroups (fun W ↦ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ)
      (fun W ↦ ENNReal.ofReal (‖F.subtracted W‖ * Real.exp (ν / 64 * W.2.size +
        (1 / 60 + ν / 32 * W.2.size))))).trans_le
      (h.tsum_subtracted_cubeSet_le hZ hconn hk' hγ (by nlinarith) Δ)
  have hNs : Summable fun W : S ↦ hbar W * Real.exp (aW W + dW W) :=
    ENNReal.summable_of_tsum_ofReal_ne_top hf0 (hS.trans_lt (by finiteness)).ne
  -- the clusters which meet `S` have `|φ_k(Γ)| ≤ 1`
  have hX : ∀ Γ : Multiset F.madeGroups, (∃ W ∈ Γ, W ∈ S) →
      ‖F.referenceGas.clusterWeight Γ‖ ≤ 1 := by
    rintro Γ ⟨W, hWΓ, -⟩
    have h1 := h.enorm_clusterWeight_referenceGas_le hZ hρ (Γ := Γ) (by rintro rfl; simp at hWΓ)
    have h2 : Real.exp (1 / 60) * P ≤ 1 := by
      rcases le_or_gt (Real.exp (1 / 60) * P) 0 with hP | hP
      · linarith
      · nlinarith [c.ν_le_one, mul_le_mul_of_nonneg_right hu hP.le]
    rw [← ofReal_norm] at h1
    rcases (ENNReal.ofReal_le_ofReal_iff').1 (h1.trans (ENNReal.ofReal_le_ofReal h2)) with h3 | h3
    · exact h3
    · linarith
  have he : Real.exp 1 * Real.exp (1 / 60) ≤ 3 := by
    rw [← Real.exp_add]
    have := Real.exp_one_lt_d9
    have h60 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 60) (by norm_num) (by norm_num)
    rw [Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 60)]
  -- the occurrences at `Δ` are occurrences of clusters which meet `S`
  calc ∑' v : Multiset F.madeGroups × ℕ, _
      ≤ ∑' v : Multiset F.madeGroups × ℕ, {v : Multiset F.madeGroups × ℕ |
          (∃ W ∈ v.1, W ∈ S) ∧ 1 ≤ v.2}.indicator
          (fun v ↦ ENNReal.ofReal (‖F.referenceGas.clusterWeight v.1‖ ^ v.2 / v.2 !) *
            ENNReal.ofReal (Real.exp (v.1.map dW).sum)) v := by
        refine tsum_le_tsum fun v ↦ ?_
        by_cases hv : v ∈ {v : Multiset F.madeGroups × ℕ | F.referenceGas.IsCluster v.1 ∧
            1 ≤ v.2 ∧ Δ ∈ TermGroup.clusterCubeSet (v.1.map Subtype.val) (C.pi (k + 1) hk') Λ}
        swap
        · rw [Set.indicator_of_notMem hv]
          exact zero_le
        obtain ⟨-, hn, hΔ⟩ := id hv
        obtain ⟨W, hWΓ, hWΔ⟩ := TermGroup.mem_clusterCubeSet.1 hΔ
        obtain ⟨W, hW, rfl⟩ := Multiset.mem_map.1 hWΓ
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem
          (show v ∈ {v : Multiset F.madeGroups × ℕ | (∃ W ∈ v.1, W ∈ S) ∧ 1 ≤ v.2} from
            ⟨⟨W, hW, hWΔ⟩, hn⟩), occurrenceWeight, F.clusterNumber_map_val,
          mul_comm (ENNReal.ofReal (Real.exp _)), mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
        have hshare := TermGroup.four_mul_clusterCubeSize_add_le hk' hγ
          (Γ := v.1.map Subtype.val) (fun W hW ↦ by
            obtain ⟨W, -, rfl⟩ := Multiset.mem_map.1 hW
            exact hconn W.1 W.2) hu (fun W hW ↦ by
            obtain ⟨W, -, rfl⟩ := Multiset.mem_map.1 hW
            exact h.geomSize_le W.1 W.2.1) hν0.le hν hL
        rwa [Multiset.map_map] at hshare
    _ ≤ ENNReal.ofReal (Real.exp 1 * ∑' W : S, hbar W * Real.exp (aW W + dW W)) :=
        F.referenceGas.tsum_occurrence_le hc hKP hNs hX
    _ = ENNReal.ofReal (Real.exp 1) *
          ∑' W : S, ENNReal.ofReal (hbar W * Real.exp (aW W + dW W)) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_tsum_of_nonneg hf0 hNs]
    _ ≤ ENNReal.ofReal (Real.exp 1) *
          (ENNReal.ofReal (Real.exp (1 / 60)) *
            ENNReal.ofReal (boxCount ν Λ (unitConstant Λ) C.L C.M * P)) := by
        gcongr
    _ ≤ 3 * ENNReal.ofReal (boxCount ν Λ (unitConstant Λ) C.L C.M * P) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_ofNat 3]
        gcongr

/-- **[WL] `prop:rooted-sums`(iii)**: on the term without large-field regions, under the first
two conditions of `eq:count-conditions`, `ν ≤ 1 / (1.2 · 10⁶ Λ̄)` and `L ≥ 6 · 10⁶ Λ̄ u_⋆`, and the
hypothesis of (iii), `10368 u_⋆ e^{1/60} C_{S'} ρ_k ≤ ν` (here
`5184 u_⋆ e^{1/60} · 2 C_{S'} ρ_k ≤ ν`, `u_⋆ = unitConstant Λ`), the occurrence vertices `(Γ, n)`
at a cube `Δ` of `π_{k+1}`, `Γ` a cluster of the reference gas of the step `k`
(`DressedLoopForm.IsReferenceCluster`) and `n ≥ 1`, with the numbers `φ_k(Γ)` of the interactions
of the form (`DressedLoopForm.clusterNumber`), satisfy
`Σ_{(Γ, n) at Δ} w(Γ, n) e^{2 b(Γ)} ≤ 6 K_box C_{S'} ρ_k` (here `3 K_box · 2 C_{S'} ρ_k`).

The clusters of the reference gas, as multisets of groups of the term, are the images of the
clusters of the gas `DressedLoopForm.referenceGas` (`DressedLoopForm.exists_map_val_eq`,
`DressedLoopForm.isReferenceCluster_map_val_iff`), with the same numbers
(`DressedLoopForm.clusterNumber_map_val`), and the claim is
`tsum_occurrenceWeight_map_val_cubeSet_le`. -/
theorem tsum_occurrenceWeight_cubeSet_le [Finite κ]
    (h : F.HasRootBoundInputs c b) (hZ : t.label.NoLargeFields)
    (hconn : ∀ W ∈ F.madeGroups, Cubes.IsTouchConn W.2.domain)
    (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m]
    {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' v : Multiset (TermGroup C γ t.label.ord_le) × ℕ,
      {v : Multiset (TermGroup C γ t.label.ord_le) × ℕ | F.IsReferenceCluster v.1 ∧ 1 ≤ v.2 ∧
          Δ ∈ TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk') Λ}.indicator
        (fun v ↦ F.occurrenceWeight c hk' v.1 v.2 * ENNReal.ofReal (Real.exp
          (2 * (c.ν * #(TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk') Λ))))) v ≤
      3 * ENNReal.ofReal (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound) := by
  have he : Function.Injective
      (Prod.map (Multiset.map Subtype.val) id : Multiset F.madeGroups × ℕ → _) :=
    (Multiset.map_injective Subtype.val_injective).prodMap Function.injective_id
  rw [← he.tsum_eq fun v hv ↦ ?_]
  · refine le_of_eq_of_le (tsum_congr fun v ↦ ?_)
      (h.tsum_occurrenceWeight_map_val_cubeSet_le hZ hconn hk' hγ hν hL hρ Δ)
    rw [← Set.indicator_comp_right]
    congr 1
    ext v
    exact and_congr_left' (F.isReferenceCluster_map_val_iff v.1)
  · obtain ⟨Γ', hΓ'⟩ := F.exists_map_val_eq (Set.mem_of_indicator_ne_zero hv).1.2
    exact ⟨(Γ', v.2), Prod.ext hΓ' rfl⟩

/-- **The occurrence vertices in the count** ([WL] `prop:rooted-sums`(iii), as it enters the proof
of `thm:size-bound`): under the hypotheses of (iii), and `2 C_{S'} ρ_k ≥ 0`, the rooted sums at the
cubes of `π_{k+1}` of the occurrence vertices, with their cube sets `K(Γ)` and their real weights
`w(Γ, n) e^{2 b(Γ)}`, are at most `3 K_box · 2 C_{S'} ρ_k` (`SimpleGraph.RootedSumLE`): the bound
of the dependent vertices which the tree bound `SimpleGraph.tsum_prod_le_of_rootedSumLE` asks for,
read from `tsum_occurrenceWeight_cubeSet_le`. -/
theorem rootedSumLE_occurrenceWeight [Finite κ]
    (h : F.HasRootBoundInputs c b) (hZ : t.label.NoLargeFields)
    (hconn : ∀ W ∈ F.madeGroups, Cubes.IsTouchConn W.2.domain)
    (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m]
    {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (hP : 0 ≤ b.productionBound) :
    SimpleGraph.RootedSumLE
      (fun v : Multiset (TermGroup C γ t.label.ord_le) × ℕ ↦
        TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk') Λ)
      (fun v ↦ F.IsReferenceCluster v.1 ∧ 1 ≤ v.2)
      (fun v ↦ (F.occurrenceWeight c hk' v.1 v.2).toReal *
        Real.exp (2 * (c.ν * #(TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk') Λ))))
      (3 * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound)) := by
  refine SimpleGraph.RootedSumLE.of_summable_tsum_le (fun _ _ ↦ by positivity) fun Δ ↦ ?_
  have hΛ : 0 ≤ Λ := by linarith [one_div_pos.1 (c.ν_pos.trans_le hν)]
  have hK := boxCount_nonneg c.ν hΛ (unitConstant Λ) C.L C.M
  have hle := h.tsum_occurrenceWeight_cubeSet_le hZ hconn hk' hγ hν hL hρ Δ
  simp_rw [← and_assoc, and_comm (a := F.IsReferenceCluster _ ∧ _)] at hle
  rw [← _root_.tsum_subtype, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)] at hle
  have hfin := hle.trans_lt ENNReal.ofReal_lt_top
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin.ne),
    ENNReal.toReal_ofReal (by positivity)] at hb
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using!
    And.intro (ENNReal.summable_toReal hfin.ne) hb

end HasRootBoundInputs

namespace IsDressed

variable [Fintype κ] {F} {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ}
  {hG : G.LieInput}

/-- The clusters of the reference gas of a dressed loop are small
([WL] `prop:rooted-sums`(iii), its proof). -/
theorem enorm_clusterWeight_referenceGas_le (h : F.IsDressed π c b a hG)
    (hZ : t.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    {Γ : Multiset F.madeGroups} (hΓ : Γ ≠ 0) :
    ‖F.referenceGas.clusterWeight Γ‖ₑ ≤ ENNReal.ofReal (Real.exp (1 / 60) * b.productionBound) :=
  h.toHasRootBoundInputs.enorm_clusterWeight_referenceGas_le hZ hρ hΓ

/-- The rooted activities at a cube in a dressed loop ([WL] `prop:rooted-sums`(iii), its proof). -/
theorem tsum_subtracted_cubeSet_le (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hL : 81 * Λ ≤ C.L) (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' W, {W | W ∈ F.madeGroups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
      (fun W ↦ ENNReal.ofReal (‖F.subtracted W‖ * Real.exp (c.ν / 64 * W.2.size +
        (1 / 60 + c.ν / 32 * W.2.size)))) W ≤
      ENNReal.ofReal (Real.exp (1 / 60)) *
        ENNReal.ofReal (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound) :=
  h.toHasRootBoundInputs.tsum_subtracted_cubeSet_le hZ
    (fun W hW ↦ h.isConnected_domain W hW.1) hk' hγ hL Δ

/-- The occurrence vertices at a cube in the reference gas of a dressed loop
([WL] `prop:rooted-sums`(iii)). -/
theorem tsum_occurrenceWeight_map_val_cubeSet_le (h : F.IsDressed π c b a hG)
    (hZ : t.label.NoLargeFields) (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m]
    {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' v : Multiset F.madeGroups × ℕ, {v : Multiset F.madeGroups × ℕ |
        F.referenceGas.IsCluster v.1 ∧ 1 ≤ v.2 ∧
          Δ ∈ TermGroup.clusterCubeSet (v.1.map Subtype.val) (C.pi (k + 1) hk') Λ}.indicator
      (fun v ↦ F.occurrenceWeight c hk' (v.1.map Subtype.val) v.2 * ENNReal.ofReal (Real.exp
        (2 * (c.ν * #(TermGroup.clusterCubeSet (v.1.map Subtype.val) (C.pi (k + 1) hk') Λ))))) v ≤
      3 * ENNReal.ofReal (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound) :=
  h.toHasRootBoundInputs.tsum_occurrenceWeight_map_val_cubeSet_le hZ
    (fun W hW ↦ h.isConnected_domain W hW.1) hk' hγ hν hL hρ Δ

/-- The occurrence vertices at a cube in a dressed loop ([WL] `prop:rooted-sums`(iii)). -/
theorem tsum_occurrenceWeight_cubeSet_le (h : F.IsDressed π c b a hG)
    (hZ : t.label.NoLargeFields) (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m]
    {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' v : Multiset (TermGroup C γ t.label.ord_le) × ℕ,
      {v : Multiset (TermGroup C γ t.label.ord_le) × ℕ | F.IsReferenceCluster v.1 ∧ 1 ≤ v.2 ∧
          Δ ∈ TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk') Λ}.indicator
        (fun v ↦ F.occurrenceWeight c hk' v.1 v.2 * ENNReal.ofReal (Real.exp
          (2 * (c.ν * #(TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk') Λ))))) v ≤
      3 * ENNReal.ofReal (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound) :=
  h.toHasRootBoundInputs.tsum_occurrenceWeight_cubeSet_le hZ
    (fun W hW ↦ h.isConnected_domain W hW.1) hk' hγ hν hL hρ Δ

/-- The rooted sums of the occurrence vertices in a dressed loop
([WL] `prop:rooted-sums`(iii)). -/
theorem rootedSumLE_occurrenceWeight (h : F.IsDressed π c b a hG)
    (hZ : t.label.NoLargeFields) (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m]
    {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (hP : 0 ≤ b.productionBound) :
    SimpleGraph.RootedSumLE
      (fun v : Multiset (TermGroup C γ t.label.ord_le) × ℕ ↦
        TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk') Λ)
      (fun v ↦ F.IsReferenceCluster v.1 ∧ 1 ≤ v.2)
      (fun v ↦ (F.occurrenceWeight c hk' v.1 v.2).toReal *
        Real.exp (2 * (c.ν * #(TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk') Λ))))
      (3 * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * b.productionBound)) :=
  h.toHasRootBoundInputs.rootedSumLE_occurrenceWeight hZ
    (fun W hW ↦ h.isConnected_domain W hW.1) hk' hγ hν hL hρ hP

end IsDressed

end DressedLoopForm

end CoreLean.WilsonLoop
