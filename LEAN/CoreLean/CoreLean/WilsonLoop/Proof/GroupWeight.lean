module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.IndicatorComparison
public import CoreLean.WilsonLoop.Proof.ClusterSelections
public import CoreLean.WilsonLoop.Proof.PolymerCubeSets
public import CoreLean.WilsonLoop.Proof.StepGroupCovering

/-!
# The weight of a group — [WL] `lem:group-weight`

## Main definitions

`StepGroup.vertexSet` groups touched members with their marked polymers and
retains the distinct clusters carried by each polymer. `Cubes.linkArgument`
gives the argument of `StepGroup.clusterCharge` in `eq:vertex-constants`.

## Main statements

`StepGroup.connected_vertexSet` and `StepGroup.tsum_weight_vertexSet_le` give
connectivity and the bound for a fixed vertex set. `StepGroup.tsum_clusterProduct_le`
sums the carried decorations over the groups with these vertices.

## Implementation notes

We use the existing sum type of constituents for vertices. A polymer vertex has
empty link data and stores its cluster set in the vacuum field. It need not be
a valid constituent with that choice of carriers. Old occurrences already have
their multiplicities in this representation.

## References

[WL] `sec:count`, `eq:vertex-weights`, `eq:group-product`, `eq:group-weight`.
-/

@[expose] public section

open Finset SimpleGraph
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace Cubes

open _root_.CoreLean.PolymerGrid

variable {m : ℕ}

/-- The argument of the link charge `ξ` in [WL] `eq:vertex-constants`. -/
def linkArgument (B : Multiset (Finset (Cube m)) → ℝ) (Γ : Multiset (Finset (Cube m))) : ℝ :=
  2 * Real.exp (9 * Real.log 2 * clusterVolume Γ) * B Γ

/-- The link argument of [WL] `eq:vertex-constants` preserves nonnegativity. -/
theorem linkArgument_nonneg {B : Multiset (Finset (Cube m)) → ℝ} {Γ} (h : 0 ≤ B Γ) :
    0 ≤ linkArgument B Γ := mul_nonneg (by positivity) h

end Cubes

namespace MarkedConstituent

variable (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- Retain exactly the quadruple of the polymer vertex ([WL] `sec:count`). -/
def forgetLinks : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk) :=
  { M with links := ∅, vacuum := M.clusters }

omit [DecidableEq κ] in
@[simp] theorem support_forgetLinks : M.forgetLinks.support = M.support := by
  simp [forgetLinks, support, domain, clusters, sup_union, sup_image, Function.comp_def,
    union_assoc]

section
omit [DecidableEq κ]

@[simp] theorem touched_forgetLinks : M.forgetLinks.touched = M.touched := rfl
@[simp] theorem polymer_forgetLinks : M.forgetLinks.polymer = M.polymer := rfl
@[simp] theorem clusters_forgetLinks : M.forgetLinks.clusters = M.clusters := by
  simp [clusters, forgetLinks]
@[simp] theorem cubeCount_forgetLinks : M.forgetLinks.cubeCount = M.cubeCount := by
  simp [cubeCount]

/-- Forgetting the link choices twice forgets nothing more ([WL] `sec:count`). -/
@[simp] theorem forgetLinks_forgetLinks : M.forgetLinks.forgetLinks = M.forgetLinks := by
  simp [forgetLinks, clusters]

variable {M} in
/-- **A polymer vertex is determined by its quadruple** ([WL] `sec:count`): the polymer, the
components, the touched members and the retained clusters. -/
theorem forgetLinks_eq_forgetLinks
    {L : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
    (hp : M.polymer = L.polymer) (hc : M.components = L.components) (ht : M.touched = L.touched)
    (hcl : M.clusters = L.clusters) : M.forgetLinks = L.forgetLinks :=
  MarkedConstituent.ext hp hc ht rfl hcl

/-- The polymer vertex and the selections at its retained clusters determine
the marked constituent ([WL] `lem:group-weight`). -/
theorem eq_of_forgetLinks_eq_of_selection_eq
    {L : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
    (he : M.forgetLinks = L.forgetLinks)
    (hs : ∀ Γ ∈ M.clusters, M.selection Γ = L.selection Γ) : M = L := by
  have eq (Γ) : M.selection Γ = L.selection Γ := by
    by_cases hc : Γ ∈ M.clusters
    · exact hs Γ hc
    have hc' : Γ ∉ L.clusters := by
      rwa [← L.clusters_forgetLinks, ← he, MarkedConstituent.clusters_forgetLinks]
    rw [not_nonempty_iff_eq_empty.mp (mt (M.selection_nonempty_iff Γ).mp hc),
      not_nonempty_iff_eq_empty.mp (mt (L.selection_nonempty_iff Γ).mp hc')]
  obtain ⟨hp, hc, ht, -, -⟩ := MarkedConstituent.ext_iff.mp he
  refine MarkedConstituent.ext hp hc ht ?_ ?_
  · ext ⟨T, Γ⟩
    rw [← M.some_mem_selection, ← L.some_mem_selection, eq]
  · ext Γ
    rw [← M.none_mem_selection, ← L.none_mem_selection, eq]

end

@[simp] theorem reach_forgetLinks : M.forgetLinks.reach = M.reach := by
  simp [reach, body]
@[simp] theorem occupied_forgetLinks : M.forgetLinks.occupied = M.occupied := rfl
@[simp] theorem window_forgetLinks [Finite κ] (Λ : ℝ) :
    M.forgetLinks.window Λ = M.window Λ := by
  simp [window, loopArc]

@[simp] theorem vertexCubes_forgetLinks [Finite κ] (Λ : ℝ) :
    M.forgetLinks.vertexCubes Λ = M.vertexCubes Λ := by
  simp [vertexCubes, TermConstituent.cubeSet, TermConstituent.bodyCubes]
@[simp] theorem vertexTraversals_forgetLinks [Finite κ] (Λ : ℝ) :
    M.forgetLinks.vertexTraversals Λ = M.vertexTraversals Λ := by
  simp [vertexTraversals, TermConstituent.windowTraversals, TermConstituent.window]
@[simp] theorem polymerCubeSize_forgetLinks [Finite κ] (Λ : ℝ) :
    M.forgetLinks.polymerCubeSize Λ = M.polymerCubeSize Λ := by
  simp [polymerCubeSize]

end MarkedConstituent

open scoped Classical in
/-- Count a shared cube or traversal only once in an occurrence ([WL] `lem:group-weight`). -/
theorem TermGroup.card_clusterCubeSet_add_le_clusterCubeSize [Finite κ]
    (Γ : Multiset (TermGroup C γ hk)) (g : CubeGrid C.size) (s : ℕ) (Λ : ℝ) :
    #(TermGroup.clusterCubeSet Γ g Λ) +
      #(placeTraversals γ s (Γ.toFinset.biUnion fun W ↦ W.window Λ)) / (C.M : ℝ) ≤
      TermGroup.clusterCubeSize Γ g s Λ := by
  simp only [TermGroup.clusterCubeSize, TermGroup.cubeSize, sum_add_distrib, ← sum_div,
    TermGroup.clusterCubeSet, TermGroup.windowTraversals, placeTraversals, biUnion_image]
  exact add_le_add (by exact_mod_cast card_biUnion_le)
    (div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity))

namespace TermConstituent

variable [Finite κ] (Λ : ℝ)

/-- Cube sets for the graph of vertices ([WL] `eq:vertex-weights`). -/
def vertexCubes : TermConstituent γ hk hk' → Finset (C.pi (k + 1) hk').Idx
  | .inl o => cubeSet Λ (.inl o)
  | .inr M => M.vertexCubes Λ

/-- Traversals covered by a vertex ([WL] `lem:group-weight`, the exponent). -/
def vertexTraversals : TermConstituent γ hk hk' → Finset (κ × ℕ)
  | .inl o => windowTraversals (hk' := hk') Λ (.inl o)
  | .inr M => M.vertexTraversals Λ

/-- The number `s(v)` of [WL] `sec:count`. For an occurrence the sum runs over
distinct groups of its cluster. -/
def vertexSize : TermConstituent γ hk hk' → ℝ
  | .inl (.inl W) => W.cubeSize (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ
  | .inl (.inr o) => TermGroup.clusterCubeSize o.1 (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ
  | .inr M => M.polymerCubeSize Λ

open scoped Classical in
/-- Member, occurrence and polymer bounds from [WL] `lem:cube-set-sizes`, with
the class size of each tagged member. -/
def vertexSizeBound : TermConstituent γ hk hk' → ℝ
  | .inl (.inl W) => 3000 * Λ + 3 * 10 ^ 4 * Λ * (unitConstant Λ * W.2.size) / C.L
  | .inl (.inr o) => ∑ W ∈ o.1.toFinset,
      (3000 * Λ + 3 * 10 ^ 4 * Λ * (unitConstant Λ * W.2.size) / C.L)
  | .inr M => 33 + 121 * Λ * M.cubeCount +
      ∑ W ∈ M.touched, (3001 * Λ + 30100 * Λ * (unitConstant Λ * W.2.size) / C.L)

/-- The geometric cost of a vertex is at most its size ([WL] `lem:group-weight`). -/
theorem le_vertexSize (v : TermConstituent γ hk hk') :
    #(vertexCubes Λ v) + #(vertexTraversals Λ v) / (C.M : ℝ) ≤ vertexSize Λ v := by
  rcases v with ((W | o) | M)
  · exact le_rfl
  · exact TermGroup.card_clusterCubeSet_add_le_clusterCubeSize o.1 _ _ Λ
  · exact le_rfl

end TermConstituent

namespace StepGroup

open TermConstituent

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  (A : StepGroup hk' F P)

open scoped Classical in
/-- The vertex responsible for a constituent ([WL] `lem:group-weight`).
A touched member belongs to its unique touching polymer. -/
def vertexOf : TermConstituent γ t.label.ord_le hk' → TermConstituent γ t.label.ord_le hk'
  | .inl (.inl W) =>
    if h : ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched then .inr h.choose.forgetLinks
    else .inl (.inl W)
  | .inl (.inr o) => .inl (.inr o)
  | .inr M => .inr M.forgetLinks

open scoped Classical in
/-- The finite vertex set `S(𝒢)` of [WL] `eq:group-weight`. -/
def vertexSet : Finset (TermConstituent γ t.label.ord_le hk') :=
  A.constituents.image A.vertexOf

/-- A touched member is assigned to its unique touching polymer ([WL] `lem:group-weight`). -/
theorem vertexOf_of_mem_touched {M W} (hM : .inr M ∈ A.constituents) (hW : W ∈ M.touched) :
    A.vertexOf (.inl (.inl W)) = .inr M.forgetLinks := by
  have h : ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched := ⟨M, hM, hW⟩
  rw [vertexOf, dite_eq_left h, A.isTerm.touchingValid.eq_of_mem_touched _ _ h.choose_spec.1 hM W
    h.choose_spec.2 hW]

/-- An untouched member is its own vertex ([WL] `eq:vertex-weights`). -/
theorem vertexOf_of_not_mem_touched {W}
    (h : ¬ ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched) :
    A.vertexOf (.inl (.inl W)) = .inl (.inl W) := by
  rw [vertexOf, dite_eq_right h]

/-- An old occurrence retains its cluster and multiplicity ([WL] `eq:vertex-weights`). -/
@[simp] theorem vertexOf_inl_inr (o) :
    A.vertexOf (.inl (.inr o)) = .inl (.inr o) := rfl

/-- The polymer vertex keeps the carried clusters ([WL] `eq:vertex-weights`). -/
@[simp] theorem vertexOf_inr (M) : A.vertexOf (.inr M) = .inr M.forgetLinks := rfl

/-- [WL] `eq:vertex-weights`. A constituent assigned to a member or occurrence
vertex is that vertex itself. -/
theorem vertexOf_eq_self_of_isLeft {u} (h : (A.vertexOf u).isLeft) :
    A.vertexOf u = u := by
  rcases u with ((W | o) | M)
  · by_cases ht : ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched
    · obtain ⟨M, hM, hW⟩ := ht
      simp [A.vertexOf_of_mem_touched hM hW] at h
    exact A.vertexOf_of_not_mem_touched ht
  · exact A.vertexOf_inl_inr o
  · simp at h

/-- The vertex covers all the cubes and traversals of its constituent
([WL] `lem:group-weight`). -/
theorem vertexOf_covers [Finite κ] (Λ : ℝ) (u : TermConstituent γ t.label.ord_le hk') :
    TermConstituent.cubeSet Λ u ⊆ vertexCubes Λ (A.vertexOf u) ∧
      windowTraversals Λ u ⊆ vertexTraversals Λ (A.vertexOf u) := by
  classical
  rcases u with ((W | o) | M)
  · by_cases h : ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched
    · obtain ⟨M, hM, hW⟩ := h
      rw [A.vertexOf_of_mem_touched hM hW]
      simp only [vertexCubes, vertexTraversals, MarkedConstituent.vertexCubes_forgetLinks,
        MarkedConstituent.vertexTraversals_forgetLinks]
      exact ⟨fun _ hx ↦ mem_union_right _ (mem_biUnion.2 ⟨W, hW, hx⟩),
        fun _ hx ↦ mem_union_right _ (mem_biUnion.2 ⟨W, hW, hx⟩)⟩
    rw [A.vertexOf_of_not_mem_touched h]
    exact ⟨Subset.rfl, Subset.rfl⟩
  · rw [vertexOf_inl_inr]
    exact ⟨Subset.rfl, Subset.rfl⟩
  · simp only [vertexOf_inr, vertexCubes, vertexTraversals,
      MarkedConstituent.vertexCubes_forgetLinks, MarkedConstituent.vertexTraversals_forgetLinks]
    exact ⟨subset_union_left, subset_union_left⟩

theorem cubeSet_subset_vertexCubes_vertexOf [Finite κ] (Λ : ℝ)
    (u : TermConstituent γ t.label.ord_le hk') :
    TermConstituent.cubeSet Λ u ⊆ vertexCubes Λ (A.vertexOf u) :=
  (A.vertexOf_covers Λ u).1

theorem windowTraversals_subset_vertexTraversals_vertexOf [Finite κ] (Λ : ℝ)
    (u : TermConstituent γ t.label.ord_le hk') :
    windowTraversals Λ u ⊆ vertexTraversals Λ (A.vertexOf u) :=
  (A.vertexOf_covers Λ u).2

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)

include hF hP in
/-- The three size estimates of [WL] `lem:cube-set-sizes` at the vertex used by
`thm:size-bound`. A touched member is charged to its polymer. -/
theorem vertexSize_vertexOf_le
    (hloop : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hΛ : 2 ≤ Λ) (hL : 81 * Λ ≤ C.L) {u} (hu : u ∈ A.constituents) :
    vertexSize Λ (A.vertexOf u) ≤ vertexSizeBound Λ (A.vertexOf u) := by
  classical
  have hW (W) (hw : W ∈ F.groups) :
      W.cubeSize (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ ≤
        3000 * Λ + 3 * 10 ^ 4 * Λ * (unitConstant Λ * W.2.size) / C.L := by
    refine (W.cubeSize_le hk' hloop (hF.isConnected_domain W hw) hL).trans ?_
    gcongr
    exact hF.geomSize_le W hw
  have hM (M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le)) (hmem : .inr M ∈ A.constituents) :
      vertexSize Λ (.inr M.forgetLinks) ≤ vertexSizeBound Λ (.inr M.forgetLinks) := by
    simpa [vertexSize, vertexSizeBound] using A.polymerCubeSize_le hF hP hloop hΛ hL hmem
  rcases u with ((W | o) | M)
  · by_cases h : ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched
    · obtain ⟨M, hm, hw⟩ := h
      rw [A.vertexOf_of_mem_touched hm hw]
      exact hM M hm
    rw [A.vertexOf_of_not_mem_touched h]
    exact hW W (A.mem_groups W hu)
  · have ho := (A.isTerm.isValidConstituent_inl_inr hu).2
    exact sum_le_sum fun W hw ↦ hW W (F.madeGroups_subset (ho.2 W (Multiset.mem_toFinset.1 hw)))
  · exact hM M hu

include hF hγ

include hP in
/-- Connectivity passes to the vertices ([WL] `lem:group-weight`). -/
theorem connected_vertexSet :
    ((pointGraph (vertexCubes Λ)).induce
      (A.vertexSet : Set (TermConstituent γ t.label.ord_le hk'))).Connected := by
  classical
  have H := connected_induce_iff_reachableIn.1 (A.connected_pointGraph hF hP hγ)
  have mem (u) (hu : u ∈ A.constituents) : A.vertexOf u ∈ A.vertexSet :=
    mem_image_of_mem _ hu
  refine connected_induce_iff_reachableIn.2 ⟨?_, ?_⟩
  · obtain ⟨u, hu⟩ := H.1
    exact ⟨_, mem u hu⟩
  intro v hv w hw
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hv)
  obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hw)
  have path := H.2 i hi j hj
  clear hv hw hi hj
  induction path with
  | refl => exact .rfl
  | @tail u v _ e ih =>
    apply ih.trans
    rcases eq_or_ne (A.vertexOf u) (A.vertexOf v) with h | h
    · rw [h]
    obtain ⟨-, x, hx, hy⟩ := pointGraph_adj.1 e.1
    exact (pointGraph_adj.2 ⟨h, x, A.cubeSet_subset_vertexCubes_vertexOf Λ u hx,
      A.cubeSet_subset_vertexCubes_vertexOf Λ v hy⟩).reachableIn (mem u e.2.1) (mem v e.2.2)

/-- The exponent may be charged to the vertices even when constituents share
a traversal ([WL] `lem:group-weight`). -/
theorem size_le_sum_vertexSize :
    A.toInsertionGroup.size C.M ≤ ∑ v ∈ A.vertexSet, vertexSize Λ v := by
  classical
  refine le_trans ?_ (sum_le_sum fun v _ ↦ le_vertexSize Λ v)
  rw [InsertionGroup.size, sum_add_distrib, ← sum_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by positivity))
  · norm_cast
    refine (A.card_domain_le hF hγ).trans ((card_le_card ?_).trans card_biUnion_le)
    intro x hx
    obtain ⟨u, hu, h⟩ := mem_biUnion.1 hx
    exact mem_biUnion.2 ⟨_, mem_image_of_mem _ hu, A.cubeSet_subset_vertexCubes_vertexOf Λ u h⟩
  norm_cast
  refine (card_le_card ((A.traversals_subset hF hγ).trans ?_)).trans card_biUnion_le
  intro z hz
  obtain ⟨u, hu, h⟩ := mem_biUnion.1 hz
  exact mem_biUnion.2 ⟨_, mem_image_of_mem _ hu,
    A.windowTraversals_subset_vertexTraversals_vertexOf Λ u h⟩

omit hF hγ

/-- [WL] `eq:group-product` including transport at rate `τ = c'π 𝔯`, for a product
`p` of the other factors. -/
def groupProduct (τ : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (τ * #(A.toInsertionGroup.traversals C.M))) * p

/-- The summand of [WL] `eq:group-weight`, with `ℓ` the domain count. -/
def groupWeight (c : DressedLoopConstants Λ) (τ : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (5 / 2 * c.ν * A.toInsertionGroup.size C.M +
    extentRate c.ν Λ * A.toInsertionGroup.extent C.M (boxConstant * C.M))) *
    A.groupProduct τ p * #A.toInsertionGroup.domain

/-- Finiteness of the weight implies finiteness of the product in [WL] `eq:group-weight`,
since the exponential and the domain count are positive. -/
theorem groupProduct_ne_top_of_groupWeight_ne_top {τ : ℝ} {p : ℝ≥0∞}
    (h : A.groupWeight c τ p ≠ ⊤) : A.groupProduct τ p ≠ ⊤ := by
  intro htop
  apply h
  have hcard := card_pos.2 A.toInsertionGroup.domain_nonempty
  rw [groupWeight, htop, ENNReal.mul_top (by positivity), ENNReal.top_mul (by positivity)]

variable {τ : ℝ} (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)

include hF hP hγ hΛ hτ in
/-- Uniform cost of the domain, comparison regions and transports in
[WL] `lem:group-weight`. Only `τ ≤ ν/M` of the transport constraint is needed. -/
theorem weight_le {s : ℝ} (hs : A.toInsertionGroup.size C.M ≤ s) (p : ℝ≥0∞) :
    A.groupWeight c τ p ≤ ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν) *
      ENNReal.ofReal (Real.exp (4 * c.ν * s)) * p := by
  set W := A.toInsertionGroup
  set n := (#(W.traversals C.M) : ℝ)
  set q := (#W.domain : ℝ)
  have hν := c.ν_pos
  have hq : 0 ≤ q := by positivity
  have hn : 0 ≤ n := by positivity
  have he : extentRate c.ν Λ * W.extent C.M (boxConstant * C.M) ≤
      c.ν / 2 * q + 2 * c.ν := by
    refine (mul_le_mul_of_nonneg_left (A.extent_le hF hP hγ) c.extentRate_pos.le).trans ?_
    have hr : extentRate c.ν Λ ≤ c.ν / (2 * boxConstant) := by
      rw [extentRate, ← div_div]
      exact div_le_self (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
    norm_num [boxConstant]
    nlinarith
  have hcost : 5 / 2 * c.ν * W.size C.M + extentRate c.ν Λ * W.extent C.M (boxConstant * C.M)
      + τ * n + c.ν * q ≤ 2 * c.ν + 4 * c.ν * s := by
    rw [InsertionGroup.size] at hs ⊢
    have ht := mul_le_mul_of_nonneg_right hτ hn
    rw [div_mul_eq_mul_div, mul_div_assoc] at ht
    linarith only [he, ht, mul_le_mul_of_nonneg_left hs hν.le,
      mul_nonneg hν.le (div_nonneg hn (Nat.cast_nonneg C.M))]
  rw [groupWeight, groupProduct, ← mul_assoc, mul_right_comm _ p, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [← Real.exp_add, div_mul_eq_mul_div (Real.exp _), ← Real.exp_add, le_div_iff₀ hν,
    mul_assoc (Real.exp _), mul_comm (↑(#A.toInsertionGroup.domain) : ℝ) c.ν]
  have h := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c.ν * q))
  refine le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr hcost

include hF hP hγ hΛ hτ in
/-- [WL] `lem:group-weight` for arbitrary vertex types and products. In particular
`V` can be a sum over any finite family of kinds with separate rooted totals.
No restriction on those totals is needed until `thm:size-bound`. -/
theorem tsum_weight_le {V I : Type*} (S : Finset V) (s : V → ℝ) (act : V → ℝ≥0∞)
    (g : I → StepGroup hk' F P) (p : I → ℝ≥0∞)
    (hs : ∀ i, (g i).toInsertionGroup.size C.M ≤ ∑ v ∈ S, s v)
    (hp : ∑' i, p i ≤ ∏ v ∈ S, act v) :
    ∑' i, (g i).groupWeight c τ (p i) ≤ ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν) *
      ∏ v ∈ S, (ENNReal.ofReal (Real.exp (4 * c.ν * s v)) * act v) := by
  refine (tsum_le_tsum fun i ↦ (g i).weight_le hF hP hγ hΛ hτ (hs i) (p i)).trans ?_
  rw [ENNReal.tsum_mul_left, mul_assoc, prod_mul_distrib, mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hp)

variable {X : Type*} (D : Set X)
  (φ : X → Multiset (Finset (C.pi (k + 1) hk').Idx) → ℂ)
  (φ₀ : Multiset (Finset (C.pi (k + 1) hk').Idx) → ℂ)
  (B : Multiset (Finset (C.pi (k + 1) hk').Idx) → ℝ)

/-- The factors of the links and vacuum occurrences in [WL] `eq:group-product`,
with link suprema over `D`. We drop the carrier fractions, as in the count. -/
def clusterProduct : ℝ≥0∞ :=
  ∏ M ∈ A.constituents.toRight,
    (∏ l ∈ M.links, ⨆ x ∈ D, ‖linkFactor (φ x) φ₀ l‖ₑ) *
    ∏ Γ ∈ M.vacuum, ‖vacuumOccurrenceFactor φ₀ (vacuumCount A.constituents Γ) Γ‖ₑ

/-- The factor `ξ` for each distinct carried cluster ([WL] `eq:vertex-constants`). -/
def clusterCharge (Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)) : ℝ≥0∞ :=
  let x := Cubes.linkArgument B Γ
  ENNReal.ofReal (x * Real.exp x)

omit [Fintype κ] in
/-- The charge of a carried cluster is the selection charge at its size
and coefficient bound ([WL] `eq:vertex-constants`). -/
theorem clusterCharge_eq (Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)) :
    clusterCharge B Γ = selectionCharge (Γ.map card).sum (B Γ) :=
  rfl

variable (S : Finset (TermConstituent γ t.label.ord_le hk'))

variable (P) in
/-- The cluster estimate used in [WL] `lem:group-weight`. The bound on `9 N φ̄`
is the consequence of Core `lem:fluctuation-kp`(iv) used in the count. -/
structure ClusterBounds : Prop where
  /-- Vacuum estimate. -/
  norm_φ₀_le : ∀ Γ, Cubes.IsCluster P Γ → ‖φ₀ Γ‖ ≤ B Γ
  /-- Uniform estimate over the evaluation set. -/
  norm_φ_le : ∀ Γ, Cubes.IsCluster P Γ → ∀ x ∈ D, ‖φ x Γ‖ ≤ B Γ
  /-- Smallness needed to count all selections of links. -/
  small : ∀ Γ, Cubes.IsCluster P Γ → 9 * Cubes.clusterVolume Γ * B Γ ≤ 1 / 1000

section Selections

omit [Fintype κ]

variable {M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le)}
  {Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)}

open scoped Classical in
/-- The polymer vertices are exactly the images of the marked constituents
under `forgetLinks` ([WL] `lem:group-weight`). -/
theorem toRight_vertexSet :
    A.vertexSet.toRight = A.constituents.toRight.image MarkedConstituent.forgetLinks := by
  ext v
  rw [mem_toRight, vertexSet, mem_image, mem_image]
  constructor
  · rintro ⟨((W | o) | M), hu, e⟩
    · by_cases h : ∃ L, Sum.inr L ∈ A.constituents ∧ W ∈ L.touched
      · obtain ⟨L, hL, hW⟩ := h
        rw [A.vertexOf_of_mem_touched hL hW] at e
        exact ⟨L, mem_toRight.2 hL, Sum.inr.inj e⟩
      simp [A.vertexOf_of_not_mem_touched h] at e
    · simp at e
    · rw [A.vertexOf_inr] at e
      exact ⟨M, mem_toRight.2 hu, Sum.inr.inj e⟩
  rintro ⟨M, hM, rfl⟩
  exact ⟨_, mem_toRight.1 hM, A.vertexOf_inr M⟩

/-- A member or occurrence vertex of a group is one of its constituents
([WL] `eq:vertex-weights`). -/
theorem mem_of_inl_mem_vertexSet {o} (ho : .inl o ∈ A.vertexSet) :
    .inl o ∈ A.constituents := by
  classical
  obtain ⟨u, hu, e⟩ := mem_image.1 ho
  have h : (A.vertexOf u).isLeft := by simp [e]
  rwa [← e, A.vertexOf_eq_self_of_isLeft h]

private theorem polymer_injOn :
    Set.InjOn MarkedConstituent.polymer {M | M ∈ A.constituents.toRight} := by
  intro M hM L hL
  exact A.isTerm.eq_of_polymer_eq A.pairwise_admissible (mem_toRight.1 hM) (mem_toRight.1 hL)

/-- Within a group a marked polymer is determined by its polymer vertex, since distinct marked
polymers of a group have distinct polymers ([WL] `lem:group-weight`). -/
theorem forgetLinks_injOn :
    Set.InjOn MarkedConstituent.forgetLinks {M | M ∈ A.constituents.toRight} := by
  intro M hM L hL e
  apply A.polymer_injOn hM hL
  simpa only [MarkedConstituent.polymer_forgetLinks] using congrArg MarkedConstituent.polymer e

open scoped Classical in
/-- Recover the actual carrier over a polymer vertex of this group.
Values outside the vertex set will never enter a product. -/
private def carrier (v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le)) :=
  if h : ∃ L ∈ A.constituents.toRight, L.forgetLinks = v then h.choose else v

private theorem carrier_forgetLinks (hM : M ∈ A.constituents.toRight) :
    A.carrier M.forgetLinks = M := by
  have h : ∃ L ∈ A.constituents.toRight, L.forgetLinks = M.forgetLinks := ⟨M, hM, rfl⟩
  rw [carrier, dite_eq_left h]
  exact A.forgetLinks_injOn h.choose_spec.1 hM h.choose_spec.2

/-- Reconstruct a group from the vertex set and its selections ([WL] `lem:group-weight`).
Each marked polymer records the members touched by its components. -/
private theorem constituents_subset_of_selections (A' : StepGroup hk' F P)
    (he : A.vertexSet = A'.vertexSet)
    (h : ∀ v ∈ A.vertexSet.toRight, ∀ Γ ∈ v.clusters,
      (A.carrier v).selection Γ = (A'.carrier v).selection Γ) :
    A.constituents ⊆ A'.constituents := by
  classical
  have marked (L) (hL : Sum.inr L ∈ A.constituents) : Sum.inr L ∈ A'.constituents := by
    have hv : L.forgetLinks ∈ A.vertexSet.toRight := by
      rw [toRight_vertexSet]
      exact mem_image_of_mem _ (mem_toRight.2 hL)
    have hs := h _ hv
    rw [he, toRight_vertexSet] at hv
    obtain ⟨L', hL', e⟩ := mem_image.1 hv
    rw [A.carrier_forgetLinks (mem_toRight.2 hL), ← e, A'.carrier_forgetLinks hL',
      MarkedConstituent.clusters_forgetLinks] at hs
    have hLL' := L'.eq_of_forgetLinks_eq_of_selection_eq e fun Γ hΓ ↦ (hs Γ hΓ).symm
    exact hLL' ▸ mem_toRight.1 hL'
  rintro ((W | o) | L) hu
  · by_cases h : ∃ M, Sum.inr M ∈ A.constituents ∧ W ∈ M.touched
    · obtain ⟨M, hM, hW⟩ := h
      exact A'.isTerm.touchingValid.mem_of_mem_touched M (marked M hM) W hW
    apply A'.mem_of_inl_mem_vertexSet
    rw [← he]
    exact mem_image.2 ⟨_, hu, A.vertexOf_of_not_mem_touched h⟩
  · apply A'.mem_of_inl_mem_vertexSet
    rw [← he]
    exact mem_image.2 ⟨_, hu, A.vertexOf_inl_inr o⟩
  exact marked L hu

open scoped Classical in
/-- The incompatible marked polymers can be read from the vertex set alone. -/
private def contacts (V : Finset (TermConstituent γ hk hk'))
    (Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)) :=
  (V.toRight.image MarkedConstituent.polymer).filter (Cubes.ClusterNotSim Γ)

open scoped Classical in
private theorem contacts_vertexSet :
    contacts A.vertexSet Γ =
      (A.constituents.toRight.image MarkedConstituent.polymer).filter (Cubes.ClusterNotSim Γ) := by
  simp only [contacts, toRight_vertexSet, image_image, Function.comp_def,
    MarkedConstituent.polymer_forgetLinks]

private theorem card_contacts :
    #(contacts A.vertexSet Γ) = vacuumCount A.constituents Γ := by
  classical
  rw [contacts_vertexSet, filter_image, vacuumCount_eq_card_filter, card_image_of_injOn]
  exact fun _ h _ h' ↦ A.polymer_injOn (mem_filter.1 h).1 (mem_filter.1 h').1

/-- Validity for a retained cluster, before relaxing the carrier choices
([WL] `eq:link-factor`, `eq:vacuum-occurrences`). -/
private theorem retained_cluster (hM : M ∈ A.constituents.toRight) (hΓ : Γ ∈ M.clusters) :
    Cubes.IsCluster P Γ ∧ M.polymer ∈ contacts A.vertexSet Γ := by
  classical
  have hm := mem_toRight.1 hM
  rw [contacts_vertexSet, mem_filter, and_iff_right (mem_image_of_mem _ hM)]
  refine ⟨?_, (A.isTerm.carriersValid.carriesValidly M hm).clusterNotSim hΓ⟩
  rcases mem_union.1 hΓ with h | h
  · obtain ⟨l, hl, rfl⟩ := mem_image.1 h
    exact A.isTerm.isVac_of_mem_links hm hl
  exact A.isTerm.isVac_of_mem_vacuum hm h

/-- At each retained cluster, the actual selection is nonempty and every link set
contains its carrier ([WL] `lem:group-weight`). -/
private theorem selection_mem (hM : M ∈ A.vertexSet.toRight) (hΓ : Γ ∈ M.clusters) :
    (A.carrier M).selection Γ ∈ clusterSelections (contacts A.vertexSet Γ) M.polymer := by
  classical
  rw [toRight_vertexSet] at hM
  obtain ⟨L, hL, rfl⟩ := mem_image.1 hM
  rw [MarkedConstituent.clusters_forgetLinks] at hΓ
  rw [carrier_forgetLinks _ hL, clusterSelections, mem_erase, mem_powerset]
  refine ⟨((L.selection_nonempty_iff Γ).2 hΓ).ne_empty, ?_⟩
  rintro (_ | T) hi
  · exact none_mem_insertNone
  have hl := (L.some_mem_selection Γ T).1 hi
  have hm := mem_toRight.1 hL
  have hc := A.isTerm.carriersValid.carriesValidly L hm
  refine some_mem_insertNone.2 (mem_Icc.2
    ⟨singleton_subset_iff.2 (hc.polymer_mem_of_mem_links _ hl), ?_⟩)
  intro Z hZ
  obtain ⟨L', hL', e⟩ := A.isTerm.exists_mem_of_mem_links L hm _ hl Z hZ
  rw [contacts_vertexSet]
  exact mem_filter.2 ⟨mem_image.2 ⟨_, mem_toRight.2 hL', e⟩, hc.notSim_of_mem_links _ hl Z hZ⟩

/-- [WL] `eq:group-product` grouped by polymer vertex and retained cluster. -/
private theorem clusterProduct_eq :
    A.clusterProduct D φ φ₀ =
      ∏ M ∈ A.vertexSet.toRight, ∏ Γ ∈ M.clusters, ∏ i ∈ (A.carrier M).selection Γ,
        selectionFactor D φ φ₀ #(contacts A.vertexSet Γ) Γ i := by
  classical
  simp_rw [card_contacts, toRight_vertexSet, prod_image A.forgetLinks_injOn]
  refine prod_congr rfl fun M hM ↦ ?_
  rw [MarkedConstituent.clusters_forgetLinks, A.carrier_forgetLinks hM]
  exact (M.prod_selection (fun Γ ↦ selectionFactor D φ φ₀ (vacuumCount A.constituents Γ) Γ)).symm

/-- [WL] `lem:group-weight`, dropping the restriction that different carriers
cannot carry a common link or vacuum occurrence. -/
private theorem tsum_clusterProduct_le_prod_sum :
    ∑' g : {g : StepGroup hk' F P // g.vertexSet = S}, g.1.clusterProduct D φ φ₀ ≤
      ∏ M ∈ S.toRight, ∏ Γ ∈ M.clusters,
        ∑ t ∈ clusterSelections (contacts S Γ) M.polymer,
          ∏ i ∈ t, selectionFactor D φ φ₀ #(contacts S Γ) Γ i := by
  classical
  have hS (g : {g : StepGroup hk' F P // g.vertexSet = S}) : g.1.vertexSet = S := g.property
  simp_rw [clusterProduct_eq, hS, prod_sigma' S.toRight MarkedConstituent.clusters]
  refine ENNReal.tsum_prod_le_prod_sum (S.toRight.sigma MarkedConstituent.clusters)
    (fun i ↦ clusterSelections (contacts S i.2) i.1.polymer)
    (fun i t ↦ ∏ j ∈ t, selectionFactor D φ φ₀ #(contacts S i.2) i.2 j)
    (fun (g : {g : StepGroup hk' F P // g.vertexSet = S}) i ↦
      (g.1.carrier i.1).selection i.2) ?_ ?_
  · rintro ⟨g, rfl⟩ ⟨v, Γ⟩ hi
    exact g.selection_mem (mem_sigma.1 hi).1 (mem_sigma.1 hi).2
  rintro ⟨g, rfl⟩ ⟨g', he⟩ h
  apply Subtype.ext
  apply StepGroup.ext
  refine Subset.antisymm (g.constituents_subset_of_selections g' he.symm ?_)
    (g'.constituents_subset_of_selections g he ?_)
  · exact fun v hv Γ hΓ ↦ h ⟨v, Γ⟩ (mem_sigma.2 ⟨hv, hΓ⟩)
  intro v hv Γ hΓ
  rw [he] at hv
  exact (h ⟨v, Γ⟩ (mem_sigma.2 ⟨hv, hΓ⟩)).symm

end Selections

omit [Fintype κ] in
/-- [WL] `lem:group-weight`, the clusters. For each carrier and cluster, sum over
nonempty selections of links and a possible vacuum occurrence. -/
theorem tsum_clusterProduct_le (hb : ClusterBounds P D φ φ₀ B) :
    ∑' g : {g : StepGroup hk' F P // g.vertexSet = S}, g.1.clusterProduct D φ φ₀ ≤
      ∏ M ∈ S.toRight, ∏ Γ ∈ M.clusters, clusterCharge B Γ := by
  classical
  rcases isEmpty_or_nonempty {g : StepGroup hk' F P // g.vertexSet = S} with h | ⟨A, rfl⟩
  · simp
  refine (tsum_clusterProduct_le_prod_sum (F := F) D φ φ₀ A.vertexSet).trans ?_
  refine prod_le_prod fun M hM ↦ prod_le_prod fun Γ hΓ ↦ ?_
  rw [toRight_vertexSet] at hM
  obtain ⟨L, hL, rfl⟩ := mem_image.1 hM
  rw [MarkedConstituent.clusters_forgetLinks] at hΓ
  obtain ⟨hcl, hp⟩ := A.retained_cluster hL hΓ
  rw [clusterCharge_eq]
  exact sum_clusterSelections_le D φ φ₀ hp
    (A.card_contacts.trans_le (vacuumCount_le A.pairwise_admissible Γ))
    (hb.norm_φ₀_le Γ hcl) (hb.norm_φ_le Γ hcl) (hb.small Γ hcl)

variable (H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞)
  (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le) → ℝ≥0∞)

variable (F) in
/-- The activities in [WL] `sec:count` with polymer factor `R` before the clusters.
At the marked vertices `R` includes the reference exponential and touched members. -/
def vertexActivity : TermConstituent γ t.label.ord_le hk' → ℝ≥0∞
  | .inl (.inl W) => F.stepNorm W
  | .inl (.inr o) => ENNReal.ofReal (‖F.clusterNumber o.1‖ ^ o.2 / o.2.factorial)
  | .inr M => R M

/-- All factors except transport in [WL] `eq:group-product`. Here `H M x` is the norm
of the marked activity times the reference exponential. Old occurrence sequences
with the same multiplicities have already been summed. -/
def factorProduct : ℝ≥0∞ :=
  (∏ v ∈ A.vertexSet, vertexActivity F (fun M ↦ ⨆ x ∈ D, H M x) v) *
    A.clusterProduct D φ φ₀

include hF hP hγ hΛ hτ in
/-- [WL] `eq:group-weight` on any evaluation set. Use `eq:polymer-activity` without
the cluster factors for `R`. The step still needs `ClusterBounds` at `B = φ̄` from Core
`lem:fluctuation-kp`(iv), the vacuum activity bound and `κ ≥ 2⁹ (2 + 16 log 2)`,
and `hH` from [WL] `prop:marked-size` and Core `lem:fluctuation-kp`(ii). -/
theorem tsum_weight_vertexSet_le (hb : ClusterBounds P D φ φ₀ B)
    (hH : ∀ M ∈ S.toRight, ∀ x ∈ D, H M x ≤ R M) :
    ∑' g : {g : StepGroup hk' F P // g.vertexSet = S},
      g.1.groupWeight c τ (g.1.factorProduct D φ φ₀ H) ≤
      ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν) *
        ∏ v ∈ S, (ENNReal.ofReal (Real.exp (4 * c.ν * vertexSize Λ v)) *
          vertexActivity F (fun M ↦ R M * ∏ Γ ∈ M.clusters, clusterCharge B Γ) v) := by
  refine tsum_weight_le hF hP hγ hΛ hτ S (vertexSize Λ) _
    (fun g : {g : StepGroup hk' F P // g.vertexSet = S} ↦ g.1)
    (fun g ↦ g.1.factorProduct D φ φ₀ H) ?_ ?_
  · intro g
    simpa only [g.property] using g.1.size_le_sum_vertexSize hF hγ
  have hS (g : {g : StepGroup hk' F P // g.vertexSet = S}) : g.1.vertexSet = S := g.property
  simp only [factorProduct, hS]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (tsum_clusterProduct_le (F := F) D φ φ₀ B S hb)).trans ?_
  rw [prod_sum_eq_prod_toLeft_mul_prod_toRight, prod_sum_eq_prod_toLeft_mul_prod_toRight S
    (vertexActivity F (fun M ↦ R M * ∏ Γ ∈ M.clusters, clusterCharge B Γ)), mul_assoc]
  refine mul_le_mul' (le_of_eq (prod_congr rfl ?_)) ?_
  · rintro (W | o) _
    all_goals rfl
  simp only [vertexActivity, prod_mul_distrib]
  exact mul_le_mul' (prod_le_prod fun M h ↦ iSup₂_le (hH M h)) le_rfl

end StepGroup

end CoreLean.WilsonLoop
