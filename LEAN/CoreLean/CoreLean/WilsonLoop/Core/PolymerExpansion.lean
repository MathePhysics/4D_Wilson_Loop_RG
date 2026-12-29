module

public import CoreLean.ClusterGrid
public import CoreLean.ClusterSequences
public import CoreLean.WilsonLoop.Core.LinearSize
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamilies
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.LocallyUniformLimit
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz

/-!
# Polymers on a grid of cubes and the logarithm of a polymer sum

The fluctuation integral of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:cluster-expansion`) is a sum over families of pairwise compatible polymers, and its logarithm
is a sum of local terms `𝖤(X)` when the activities are small (`thm:polymer-logarithm`).  Upstream's
`CoreLean` proves the theorem on the grids `(ℤ / N ℤ)⁴` of the torus (`CoreLean.PolymerGrid`,
`ClusterGrid.lean`, on the abstract cluster expansion `CoreLean.TreeGraph`, `ClusterLogXi.lean`),
with the linear size `CoreLean.size` of `lem:cube-count`.  This file states it for the grids of
cubes of our lattices (`CoreLean.WilsonLoop.CubeGrid`) with the linear size of the Core,
`CoreLean.WilsonLoop.CubeGrid.linSize` (`def:localisation`(iii)), which is upstream's on the
connected unions (`CubeGrid.linSize_eq_size`), and proves the holomorphy in parameters ranging
over any complex normed space.

## The definitions of the Core (`def:polymers`)

A polymer is a nonempty connected union of cubes of the grid, here a `Finset` of cube indices
with `CoreLean.WilsonLoop.Cubes.IsConn` (which is upstream's `CoreLean.PolymerGrid.IsConn`,
`Cubes.isConn_iff`).  Two unions `X ≁ X'` if they share a cube or a wall of a cube:
`CoreLean.PolymerGrid.NotSim`, the wall of two cubes being the adjacency of `CoreLean.wallGraph`
as in `Cubes.IsConn`; two polymers are compatible if they are not `≁`.  The truncated function
`ρ^T` of `eq:ursell` is upstream's `CoreLean.TreeGraph.ursS`.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.polymerSum P H`: the polymer sum `Ξ` of `eq:polymer-sum` of the
  activities `H` on a finite set `P` of polymers, upstream's `CoreLean.Cluster.Xi`: the sum over
  the pairwise compatible subsets of `P` of the products of the activities, which is the Core's
  sum over sequences (`Cubes.polymerSum_eq_sum_sequences`), and the sum over the subsets of `P`
  which are families of components in the graph of the walls
  (`Cubes.polymerSum_eq_sum_isComponentFamily`).
* `CoreLean.WilsonLoop.Cubes.polymersMeeting Λ`: the polymers which meet a union `Λ` of cubes.
* `CoreLean.WilsonLoop.Cubes.polymerLog P H X`: the term `𝖤(X)` of `eq:polymer-logarithm`,
  upstream's `CoreLean.TreeGraph.EX`: `Σ_{m ≥ 1} (1/m!) Σ_{⋃ Z_i = X} ρ^T(Z_1, …, Z_m) Π H(Z_i)`.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.polymer_logarithm`: `thm:polymer-logarithm` (`Ξ ≠ 0`,
  `log Ξ = Σ_X 𝖤(X)` over the connected unions `X` of cubes with `log Ξ` the continuous logarithm
  along `t ↦ Ξ(t H)`, absolute convergence, `𝖤(X) = 0` unless `X` is connected, and
  `|𝖤(X)| ≤ C₇ ε e^{-(κ - κ₂) d(X)}`), from upstream's `CoreLean.PolymerGrid.polymer_logarithm`;
  `CubeGrid.polymer_logarithm_eq_of_continuousOn`: every such continuous logarithm has
  `L(1) = Σ_X 𝖤(X)`.
* `CoreLean.WilsonLoop.CubeGrid.polymer_logarithm_holomorphic`: the holomorphy of `log Ξ` and of
  the `𝖤(X)` in parameters in an open subset of a complex normed space (the last sentence of
  `thm:polymer-logarithm`), from the general
  `CoreLean.TreeGraph.differentiableOn_polymer_log`.
* `CoreLean.WilsonLoop.CubeGrid.norm_polymerLog_sub_le_of_ball`: for activities holomorphic in
  `s ∈ B(0, ρ)` with the bound of `thm:polymer-logarithm` uniform there, the lemma of Schwarz
  bounds `𝖤(X)` at a point `z` of the closed disc minus `𝖤(X)` at `0` by `2/ρ · |z|` times the
  bound of `𝖤(X)` (the proof of `prop:mean-integral`(iv)).

## Implementation notes

* **`Ξ` as a sum over subsets.**  The Core writes `Ξ = 1 + Σ_{m ≥ 1} (1/m!) Σ_{(Z_1, …, Z_m)}
  Π_{i < j} ζ(Z_i, Z_j) Π_i H(Z_i)` over sequences.  A sequence with all pairs compatible has
  distinct entries, a polymer being incompatible with itself, and each set of `m` pairwise
  compatible polymers is the set of entries of `m!` sequences; so the sum is upstream's sum over
  the pairwise compatible subsets, which is taken as the definition, and the Core's form is
  `Cubes.polymerSum_eq_sum_sequences` (from upstream's `CoreLean.TreeGraph.Xi_eq_sequences`).
* **Several parameters.**  Upstream's `CoreLean.TreeGraph.polymer_log_holomorphic` takes one
  complex parameter; the Core uses several (e.g. the pair `(A', J)`), and
  `CoreLean.TreeGraph.differentiableOn_polymer_log` takes them in any complex normed space, by
  `Complex.differentiableOn_tsum_of_summable_norm'` for maps of several variables.
* **Clusters.**  The polymers form a hard-core gas (`CoreLean.WilsonLoop.Cubes.toHardCoreGas`,
  in `CoreLean.WilsonLoop.Core.PolymerGas`), whose partition function is `Ξ` and, for absolutely
  summable weights (e.g. under the hypotheses of `thm:polymer-logarithm`), whose cluster sums at
  fixed union are the `𝖤(X)`.
* **Constants.**  `κ₂ = 2¹⁰(3 log 2 + 1)`, `c₇` and `C₇ = e^{3κ₂}/c₇` are upstream's
  `CoreLean.PolymerGrid.kappa2`, `c7`, `C7`, defined by the Core's formulas.  The hypothesis on
  `ε` is `0 ≤ ε`, where the Core has `0 < ε` (more general).

## References

* Core, `def:polymers`, `eq:polymer-sum`, `eq:polymer-logarithm`, `lem:cluster-bounds`,
  `thm:polymer-logarithm`, `def:localisation`(iii), `lem:cube-count`.
-/

@[expose] public section

open Finset

noncomputable section

/-! ### Holomorphy in parameters of a normed space, for the abstract cluster expansion -/

namespace CoreLean.TreeGraph

variable {Q : Type*} [Fintype Q] {inc : Q → Q → Prop} {C : Type*} [DecidableEq C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Classical in
/-- **Holomorphy of the logarithm of a polymer sum in parameters** (the last sentence of
`thm:polymer-logarithm`): under the criterion of Kotecký and Preiss for the weights `w`, if the
activities `H ζ` depend holomorphically on a parameter `ζ` in an open subset `U` of a complex
normed space with `|H_ζ| ≤ w` there, then `ζ ↦ Σ_{m ≥ 1} c_m(H_ζ)/m!` and every
`ζ ↦ E_ζ(X)` are holomorphic on `U`.  Upstream's `polymer_log_holomorphic` is the case `E = ℂ`. -/
theorem differentiableOn_polymer_log (hrefl : ∀ a, inc a a) (hsymm : ∀ a b, inc a b → inc b a)
    (w a : Q → ℝ) (hw : ∀ q, 0 ≤ w q) (hKP : Cluster.KP inc Finset.univ w a) {U : Set E}
    (hU : IsOpen U) (H : E → Q → ℂ) (hHd : ∀ q, DifferentiableOn ℂ (fun ζ ↦ H ζ q) U)
    (hH : ∀ ζ ∈ U, ∀ q, ‖H ζ q‖ ≤ w q) (u : Q → Finset C) (X : Finset C) :
    DifferentiableOn ℂ (fun ζ ↦ ∑' k, logTerm inc (H ζ) k) U ∧
      DifferentiableOn ℂ (fun ζ ↦ EX inc u (H ζ) X) U := by
  have hsum := summable_clusterTerm hrefl hsymm w a hw hKP Finset.univ
  have hprod : ∀ {m : ℕ} (Z : Fin m → Q), DifferentiableOn ℂ (fun ζ ↦ ∏ i, H ζ (Z i)) U :=
    fun Z ζ hζ ↦ (HasFDerivWithinAt.finsetProd fun i _ ↦
      (hHd (Z i) ζ hζ).hasFDerivWithinAt).differentiableWithinAt
  constructor
  · refine Complex.differentiableOn_tsum_of_summable_norm' hsum (fun k ↦ ?_) hU
      fun k ζ hζ ↦ norm_logTerm_le w (H ζ) (hH ζ hζ) k
    unfold logTerm Ck Ci
    simp only [div_eq_mul_inv]
    exact (DifferentiableOn.fun_sum fun Z _ ↦ (hprod Z).const_mul _).mul_const _
  · refine Complex.differentiableOn_tsum_of_summable_norm' hsum (fun k ↦ ?_) hU
      fun k ζ hζ ↦ norm_unionTerm_le u w (H ζ) (hH ζ hζ) X k
    unfold unionTerm
    refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun Z _ ↦ ?_) _
    split_ifs
    · exact (hprod Z).const_mul _
    · exact differentiableOn_const _

end CoreLean.TreeGraph

/-! ### The polymer sum over a set of polymers given by an embedding -/

namespace CoreLean.Cluster

variable {Q β : Type*} (e : Q ↪ β) (inc : β → β → Prop)

/-- **Compatibility along an embedding**: a set of polymers of `Q` is compatible for the
incompatibility of `β` read through `e` iff its image is. -/
theorem compat_map_iff (S : Finset Q) :
    Compat (fun a b ↦ inc (e a) (e b)) S ↔ Compat inc (S.map e) := by
  refine ⟨fun h ↦ ?_, fun h a ha b hb hne ↦ h _ (mem_map_of_mem e ha) _ (mem_map_of_mem e hb)
    (e.injective.ne hne)⟩
  rintro _ ha' _ hb' hne
  obtain ⟨a, ha, rfl⟩ := mem_map.1 ha'
  obtain ⟨b, hb, rfl⟩ := mem_map.1 hb'
  exact h a ha b hb fun h ↦ hne (h ▸ rfl)

/-- **The polymer sum on the image of an embedding** is the sum over the compatible subsets of the
image: `Ξ` of the polymers of `Q`, with the incompatibility and the activities of `β` read through
`e`, is `Σ_{S ⊆ e(Q) compatible} Π_{x ∈ S} z(x)`.  For a subtype of a set `P` of polymers this is
the sum over the compatible subsets of `P`. -/
theorem Xi_univ_map [Fintype Q] [DecidablePred (Compat inc)] (z : β → ℂ) :
    Xi (fun a b ↦ inc (e a) (e b)) univ (fun a ↦ z (e a)) =
      ∑ S ∈ (univ.map e).powerset with Compat inc S, ∏ x ∈ S, z x := by
  classical
  -- a subset of the image is the image of its preimage
  have hmap : ∀ S ⊆ univ.map e, ({a | e a ∈ S} : Finset Q).map e = S := fun S hS ↦ by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨a, ha, hx⟩ ↦ hx ▸ ha, fun hx ↦ by
      obtain ⟨a, -, rfl⟩ := mem_map.1 (hS hx); exact ⟨a, hx, rfl⟩⟩
  unfold Xi
  refine sum_nbij' (fun S ↦ S.map e) (fun S ↦ ({a | e a ∈ S} : Finset Q)) (fun S hS ↦ ?_)
    (fun S hS ↦ ?_) (fun S _ ↦ ?_) (fun S hS ↦ ?_) fun S _ ↦ (prod_map S e z).symm
  · rw [mem_filter, mem_powerset] at hS ⊢
    exact ⟨map_subset_map.2 (subset_univ S), (compat_map_iff e inc S).1 hS.2⟩
  · rw [mem_filter, mem_powerset] at hS ⊢
    refine ⟨subset_univ _, (compat_map_iff e inc _).2 ?_⟩
    rw [hmap S hS.1]
    exact hS.2
  · ext a
    simp
  · exact hmap S (mem_powerset.1 (mem_filter.1 hS).1)

end CoreLean.Cluster

/-- The constant `C₇ = e^{3κ₂}/c₇` of `thm:polymer-logarithm` is positive. -/
theorem CoreLean.PolymerGrid.C7_pos : 0 < CoreLean.PolymerGrid.C7 :=
  div_pos (Real.exp_pos _) CoreLean.PolymerGrid.c7_pos

namespace CoreLean.WilsonLoop

open PolymerGrid TreeGraph

namespace Cubes

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
/-- Our connectedness of unions of cubes is upstream's `CoreLean.PolymerGrid.IsConn`. -/
theorem isConn_iff (X : Finset (Fin 4 → ZMod m)) : IsConn X ↔ PolymerGrid.IsConn X :=
  Iff.rfl

omit [NeZero m] in
/-- A set of connected unions of cubes does not contain the empty union. -/
theorem empty_notMem_of_isConn {P : Finset (Finset (Fin 4 → ZMod m))} (hP : ∀ Z ∈ P, IsConn Z) :
    ∅ ∉ P := fun h =>
  (hP ∅ h).nonempty.ne_empty rfl

/-- On a set of nonempty unions of cubes, the incompatibility `≁` of the Core (sharing a cube or
a wall) is reflexive. -/
theorem incP_refl_of_empty_notMem {P : Finset (Finset (Fin 4 → ZMod m))} (hP : ∅ ∉ P) (Z : P) :
    incP P Z Z :=
  notSim_refl (nonempty_iff_ne_empty.2 fun h ↦ hP (h ▸ Z.2))

/-- **The polymer sum** `Ξ` of `eq:polymer-sum` (Core, `thm:polymer-logarithm`) of the activities
`H` on a finite set `P` of polymers: the sum over the pairwise compatible subsets `S ⊆ P` of
`Π_{Z ∈ S} H(Z)` (upstream's `CoreLean.Cluster.Xi`).  For a set of polymers (nonempty unions) it
is the Core's sum over sequences (`polymerSum_eq_sum_sequences`). -/
def polymerSum (P : Finset (Finset (Fin 4 → ZMod m))) (H : P → ℂ) : ℂ :=
  Cluster.Xi (incP P) univ H

/-- **The term `𝖤(X)` of the logarithm of a polymer sum** (Core, `eq:polymer-logarithm`):
`Σ_{m ≥ 1} (1/m!) Σ_{(Z_1, …, Z_m) ∈ P^m, ⋃ Z_i = X} ρ^T(Z_1, …, Z_m) Π_i H(Z_i)` (upstream's
`CoreLean.TreeGraph.EX`, a `tsum` over `m`). -/
def polymerLog (P : Finset (Finset (Fin 4 → ZMod m))) (H : P → ℂ)
    (X : Finset (Fin 4 → ZMod m)) : ℂ :=
  EX (incP P) Subtype.val H X

/-- **`eq:polymer-sum`, the Core's form**: for a set `P` of nonempty unions of cubes,
`Ξ = Σ_{m ≤ |P|} (1/m!) Σ_{(Z_1, …, Z_m) ∈ P^m} Π_{i < j} ζ(Z_i, Z_j) Π_i H(Z_i)`, with
`ζ(Z, Z') = 0` if `Z ≁ Z'` and `1` otherwise (upstream's `CoreLean.TreeGraph.En`; the terms with
`m > |P|` vanish, a sequence of pairwise compatible polymers having distinct entries). -/
theorem polymerSum_eq_sum_sequences (P : Finset (Finset (Fin 4 → ZMod m))) (hP : ∅ ∉ P)
    (H : P → ℂ) :
    polymerSum P H = ∑ k ∈ range (Fintype.card P + 1),
      ((k.factorial : ℂ))⁻¹ * En (inc := incP P) H k :=
  Xi_eq_sequences (incP_refl_of_empty_notMem hP) (fun _ _ ↦ notSim_symm) H

/-- **The polymers which meet `Λ`** (Core, `eq:fluctuation-polymers`, `thm:fluctuation-integral`:
"every polymer `Z` of the grid `π_{n+1}` which meets `Λ`"): the connected unions of cubes
(`Cubes.domains`) which share a cube with the union `Λ` of cubes. -/
noncomputable def polymersMeeting (Λ : Finset (Fin 4 → ZMod m)) :
    Finset (Finset (Fin 4 → ZMod m)) :=
  (domains m).filter (¬Disjoint · Λ)

@[simp]
theorem mem_polymersMeeting {Λ Z : Finset (Fin 4 → ZMod m)} :
    Z ∈ polymersMeeting Λ ↔ IsConn Z ∧ ¬Disjoint Z Λ := by
  rw [polymersMeeting, mem_filter, mem_domains]

theorem polymersMeeting_subset_domains (Λ : Finset (Fin 4 → ZMod m)) :
    polymersMeeting Λ ⊆ domains m :=
  filter_subset _ _

/-- The set of the polymers which meet `Λ` grows with `Λ`. -/
theorem polymersMeeting_mono {Λ Λ' : Finset (Fin 4 → ZMod m)} (h : Λ ⊆ Λ') :
    polymersMeeting Λ ⊆ polymersMeeting Λ' := fun _ hZ ↦
  mem_polymersMeeting.2 ⟨(mem_polymersMeeting.1 hZ).1,
    fun hd ↦ (mem_polymersMeeting.1 hZ).2 (hd.mono_right h)⟩

/-- A polymer which meets `Λ` is connected. -/
theorem isConn_of_mem_polymersMeeting {Λ Z : Finset (Fin 4 → ZMod m)}
    (hZ : Z ∈ polymersMeeting Λ) : IsConn Z :=
  (mem_polymersMeeting.1 hZ).1

/-- The empty union is not a polymer which meets `Λ`. -/
theorem empty_notMem_polymersMeeting {Λ : Finset (Fin 4 → ZMod m)} : ∅ ∉ polymersMeeting Λ :=
  fun h ↦ (mem_polymersMeeting.1 h).2 (disjoint_empty_left Λ)

omit [NeZero m] in
/-- **Two unions of cubes are compatible** (not `≁`, `def:polymers`) iff they are separated in the
graph of the walls. -/
theorem not_notSim_iff_separated {X Y : Finset (Fin 4 → ZMod m)} :
    ¬NotSim X Y ↔ (wallGraph (ZMod m)).Separated X Y := by
  simp only [NotSim, SimpleGraph.Separated, mem_coe, not_exists, not_and, not_or]

omit [NeZero m] in
/-- Sets in two separated unions of cubes are not `≁`. -/
theorem not_notSim_of_separated {Z₁ Z₂ X Y : Finset (Fin 4 → ZMod m)}
    (hZ : (wallGraph (ZMod m)).Separated (Z₁ : Set (Fin 4 → ZMod m)) Z₂) (hX : X ⊆ Z₁)
    (hY : Y ⊆ Z₂) : ¬NotSim X Y :=
  not_notSim_iff_separated.2 (hZ.mono le_rfl (coe_subset.2 hX) (coe_subset.2 hY))

omit [NeZero m] in
/-- **A set of polymers is pairwise compatible** (`def:polymers`) iff it is a family of components
in the graph of the walls. -/
theorem compat_notSim_iff_isComponentFamily {S : Finset (Finset (Fin 4 → ZMod m))}
    (hS : ∀ Z ∈ S, IsConn Z) :
    Cluster.Compat NotSim S ↔ (wallGraph (ZMod m)).IsComponentFamily S :=
  ⟨fun h ↦ ⟨hS, fun Z hZ Z' hZ' hne ↦ not_notSim_iff_separated.1 (h Z hZ Z' hZ' hne)⟩,
    fun h _ hZ _ hZ' hne ↦ not_notSim_iff_separated.2 (h.2 hZ hZ' hne)⟩

omit [NeZero m] in
/-- **The polymer sum as a sum over families of components**: for a set `P` of polymers, `Ξ` is
the sum over the subsets of `P` which are families of components in the graph of the walls
(pairwise compatible) of the products of the activities. -/
theorem polymerSum_eq_sum_isComponentFamily
    [DecidablePred (wallGraph (ZMod m)).IsComponentFamily] (P : Finset (Finset (Fin 4 → ZMod m)))
    (hP : ∀ Z ∈ P, IsConn Z) (H : Finset (Fin 4 → ZMod m) → ℂ) :
    polymerSum P (fun Z ↦ H Z) =
      ∑ S ∈ P.powerset with (wallGraph (ZMod m)).IsComponentFamily S, ∏ Z ∈ S, H Z := by
  classical
  refine (Cluster.Xi_univ_map (Function.Embedding.subtype (· ∈ P)) NotSim H).trans ?_
  rw [univ_eq_attach, attach_map_val]
  exact sum_congr (filter_congr fun S hS ↦ compat_notSim_iff_isComponentFamily
    fun Z hZ ↦ hP Z (mem_powerset.1 hS hZ)) fun _ _ ↦ rfl

omit [NeZero m] in
/-- **`𝖤(X) = 0` if every sequence of polymers with the union `X` has a polymer with the activity
`0`**, in particular if there is no such sequence. -/
theorem polymerLog_eq_zero_of_forall_exists {P : Finset (Finset (Fin 4 → ZMod m))} {H : P → ℂ}
    {X : Finset (Fin 4 → ZMod m)}
    (h : ∀ (k : ℕ) (Z : Fin (k + 1) → P), unionOf Subtype.val Z = X → ∃ i, H (Z i) = 0) :
    polymerLog P H X = 0 := by
  refine (tsum_congr fun k ↦ mul_eq_zero_of_right _ (sum_eq_zero fun Z _ ↦ ?_)).trans tsum_zero
  rw [ite_eq_right_iff]
  intro hZ
  obtain ⟨i, hi⟩ := h k Z hZ
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) hi)

omit [NeZero m] in
/-- **A union with `𝖤(X) ≠ 0` contains a polymer with a nonzero activity**: it is the union of a
sequence of polymers whose activities do not vanish. -/
theorem exists_ne_zero_of_polymerLog_ne_zero {P : Finset (Finset (Fin 4 → ZMod m))} {H : P → ℂ}
    {X : Finset (Fin 4 → ZMod m)} (h : polymerLog P H X ≠ 0) : ∃ Z : P, Z.1 ⊆ X ∧ H Z ≠ 0 := by
  by_contra! hno
  exact h (polymerLog_eq_zero_of_forall_exists fun k Z hZ ↦
    ⟨0, hno _ (hZ ▸ le_sup (f := fun i ↦ (Z i).1) (mem_univ 0))⟩)

omit [NeZero m] in
open Classical in
/-- **`𝖤(X) = 0` unless `X` is a union of cubes of the polymers**: `X ⊆ ⋃ P`. -/
theorem polymerLog_eq_zero_of_not_subset (P : Finset (Finset (Fin 4 → ZMod m))) (H : P → ℂ)
    {X : Finset (Fin 4 → ZMod m)} (hX : ¬X ⊆ (univ : Finset P).sup Subtype.val) :
    polymerLog P H X = 0 :=
  polymerLog_eq_zero_of_forall_exists fun _ Z h ↦
    absurd (mem_powerset.1 (h ▸ unionOf_mem Subtype.val Z)) hX

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

open scoped Classical in
/-- On the connected unions, the sum of the `𝖤(X)` over the unions of cubes of the polymers is the
sum over all connected unions of cubes of the grid. -/
private theorem sum_polymerLog_univ (P : Finset (Finset g.Idx)) (H : P → ℂ) :
    ∑ X ∈ ((univ : Finset P).sup Subtype.val).powerset with Cubes.IsConn X,
        Cubes.polymerLog P H X =
      ∑ X ∈ univ.filter Cubes.IsConn, Cubes.polymerLog P H X :=
  sum_subset (fun X hX ↦ by simp_all) fun X _ hX ↦
    Cubes.polymerLog_eq_zero_of_not_subset P H (by simp_all)

open scoped Classical in
/-- **The logarithm of a polymer sum** (Core, `thm:polymer-logarithm`) on a grid of cubes with
its linear size `d = CubeGrid.linSize`: let `P` be a finite set of polymers, `κ ≥ κ₂`,
`0 ≤ ε ≤ c₇ e^{-3κ}` and `|H(Z)| ≤ ε e^{-κ d(Z)}`.  Then `Ξ ≠ 0`; the continuous logarithm `L` of
`t ↦ Ξ(t H)` on `[0, 1]` with `L(0) = 0` has `L(1) = Σ_X 𝖤(X)`, the sum over the connected unions
`X` of cubes; each `𝖤(X)` is an absolutely convergent series; `𝖤(X) = 0` unless `X` is
connected; and `|𝖤(X)| ≤ C₇ ε e^{-(κ - κ₂) d(X)}` for every union `X`.  The logarithm is unique
(`polymer_logarithm_eq_of_continuousOn`). -/
theorem polymer_logarithm (P : Finset (Finset g.Idx)) (hP : ∀ Z ∈ P, Cubes.IsConn Z) {κ ε : ℝ}
    (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε) (hε : ε ≤ c7 * Real.exp (-3 * κ)) (H : P → ℂ)
    (hH : ∀ Z, ‖H Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)) :
    Cubes.polymerSum P H ≠ 0 ∧
      (∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧ L 0 = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          Complex.exp (L t) = Cubes.polymerSum P fun Z ↦ (t : ℂ) * H Z) ∧
        L 1 = ∑ X ∈ univ.filter Cubes.IsConn, Cubes.polymerLog P H X) ∧
      (∀ X, Summable fun k ↦ ‖unionTerm (incP P) Subtype.val H X k‖) ∧
      (∀ X, Cubes.polymerLog P H X ≠ 0 → Cubes.IsConn X) ∧
      ∀ X, ‖Cubes.polymerLog P H X‖ ≤ C7 * ε * Real.exp (-(κ - kappa2) * g.linSize X) := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  have hH' : ∀ Z : P, ‖H Z‖ ≤ ε * Real.exp (-κ * size g.side g.num Z.1) := fun Z ↦ by
    rw [← linSize_eq_size g (hP _ Z.2)]
    exact hH Z
  obtain ⟨hXi, ⟨L, hLc, hL0, hLe, hLs⟩, -, habs, hsumX, hconn, hbound⟩ :=
    PolymerGrid.polymer_logarithm hs P hP hκ hε0 hε H hH'
  refine ⟨hXi, ⟨L, hLc, hL0, hLe, ?_⟩, habs, hconn, fun X ↦ ?_⟩
  · rw [hLs.unique hsumX, ← sum_polymerLog_univ]
    exact (sum_filter_of_ne fun X _ hX ↦ hconn X hX).symm
  · by_cases hX : Cubes.IsConn X
    · rw [linSize_eq_size g hX]
      exact hbound X
    · rw [show Cubes.polymerLog P H X = 0 from by_contra fun h ↦ hX (hconn X h), norm_zero]
      -- `C₇ ε ≥ 0`, read off the bound at any union
      have h0 := (norm_nonneg _).trans (hbound X)
      have hCε : 0 ≤ C7 * ε := nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)
      exact mul_nonneg hCε (Real.exp_pos _).le

open scoped Classical in
/-- **Every continuous logarithm of the polymer sum is `Σ_X 𝖤(X)` at `1`** (Core,
`thm:polymer-logarithm`, "`log Ξ`" being the continuous logarithm along `t ↦ Ξ(t H)`): under the
hypotheses of `polymer_logarithm`, a continuous `L` on `[0, 1]` with `L(0) = 0` and
`e^{L(t)} = Ξ(t H)` has `L(1) = Σ_X 𝖤(X)`, the sum over the connected unions `X` of cubes. -/
theorem polymer_logarithm_eq_of_continuousOn (P : Finset (Finset g.Idx))
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) {κ ε : ℝ} (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ c7 * Real.exp (-3 * κ)) (H : P → ℂ)
    (hH : ∀ Z, ‖H Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)) {L : ℝ → ℂ}
    (hLc : ContinuousOn L (Set.Icc 0 1)) (hL0 : L 0 = 0)
    (hLe : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp (L t) = Cubes.polymerSum P fun Z ↦ (t : ℂ) * H Z) :
    L 1 = ∑ X ∈ univ.filter Cubes.IsConn, Cubes.polymerLog P H X := by
  obtain ⟨-, ⟨L', hLc', hL0', hLe', hL1'⟩, -⟩ := polymer_logarithm P hP hκ hε0 hε H hH
  rw [← hL1']
  exact clog_unique hLc hLc' (hL0.trans hL0'.symm) fun t ht ↦ (hLe t ht).trans (hLe' t ht).symm

open scoped Classical in
/-- **Holomorphy in parameters** (the last sentence of `thm:polymer-logarithm`): if the
activities depend holomorphically on a parameter `ζ` in an open subset `U` of a complex normed
space `E` (e.g. the pair `(A', J)` of a step), with the bound of `CubeGrid.polymer_logarithm`
uniform on `U`, then every `𝖤(X)` and `log Ξ = Σ_X 𝖤(X)` are holomorphic on `U`. -/
theorem polymer_logarithm_holomorphic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Finset (Finset g.Idx)) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    {κ ε : ℝ} (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε) (hε : ε ≤ c7 * Real.exp (-3 * κ)) {U : Set E}
    (hU : IsOpen U) (H : E → P → ℂ) (hHd : ∀ Z, DifferentiableOn ℂ (fun ζ ↦ H ζ Z) U)
    (hH : ∀ ζ ∈ U, ∀ Z, ‖H ζ Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)) :
    (∀ X, DifferentiableOn ℂ (fun ζ ↦ Cubes.polymerLog P (H ζ) X) U) ∧
      DifferentiableOn ℂ
        (fun ζ ↦ ∑ X ∈ univ.filter Cubes.IsConn, Cubes.polymerLog P (H ζ) X) U := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  obtain ⟨hε'0, -, hrefl, hsymm, hKP⟩ := setup hs P hP hκ hε0 hε
  have hX : ∀ X, DifferentiableOn ℂ (fun ζ ↦ Cubes.polymerLog P (H ζ) X) U := fun X ↦
    (differentiableOn_polymer_log hrefl hsymm _ _
      (fun Z ↦ mul_nonneg hε'0 (Real.exp_pos _).le) hKP hU H hHd
      (fun ζ hζ Z ↦ (hH ζ hζ Z).trans <| by
        rw [linSize_eq_size g (hP _ Z.2)]
        exact bound_le_hbar hs P hκ hε0 Z)
      Subtype.val X).2
  exact ⟨hX, DifferentiableOn.fun_sum fun X _ ↦ hX X⟩

open scoped Classical in
/-- **The change of `𝖤(X)` along a disc of activities** (Core, the proof of
`prop:mean-integral`(iv)): let the activities `H(s)` depend holomorphically on `s` in the disc
`|s| < ρ`, with the bound `|H(s; Z)| ≤ ε e^{-κ d(Z)}` of `CubeGrid.polymer_logarithm` uniform
there, and let `|z| ≤ ρ` with the same bound at `z`.  Then
`|𝖤_{H(z)}(X) - 𝖤_{H(0)}(X)| ≤ 2 C₇ ε e^{-(κ - κ₂) d(X)} |z| / ρ`: `s ↦ 𝖤_{H(s)}(X)` is holomorphic
(`polymer_logarithm_holomorphic`) and bounded by `C₇ ε e^{-(κ - κ₂) d(X)}`
(`polymer_logarithm`), and the lemma of Schwarz applies on the closed disc
(`Complex.norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall`), the point `z` being
allowed on the boundary. -/
theorem norm_polymerLog_sub_le_of_ball (P : Finset (Finset g.Idx))
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) {κ ε : ℝ} (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ c7 * Real.exp (-3 * κ)) {ρ : ℝ} (H : ℂ → P → ℂ)
    (hHd : ∀ Z, DifferentiableOn ℂ (fun s ↦ H s Z) (Metric.ball 0 ρ))
    (hH : ∀ s ∈ Metric.ball (0 : ℂ) ρ, ∀ Z, ‖H s Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) ρ)
    (hHz : ∀ Z, ‖H z Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)) (X : Finset g.Idx) :
    ‖Cubes.polymerLog P (H z) X - Cubes.polymerLog P (H 0) X‖ ≤
      2 * (C7 * ε * Real.exp (-(κ - kappa2) * g.linSize X)) / ρ * ‖z‖ := by
  have hbd : ∀ s, (∀ Z, ‖H s Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)) →
      ‖Cubes.polymerLog P (H s) X‖ ≤ C7 * ε * Real.exp (-(κ - kappa2) * g.linSize X) :=
    fun s hs ↦ (polymer_logarithm P hP hκ hε0 hε (H s) hs).2.2.2.2 X
  rcases le_or_gt ρ 0 with hρ | hρ
  · have : z = 0 := norm_le_zero_iff.1 ((mem_closedBall_zero_iff.1 hz).trans hρ)
    simp [this]
  simpa only [sub_zero] using Complex.norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le
    (f := fun s ↦ Cubes.polymerLog P (H s) X)
    ((polymer_logarithm_holomorphic P hP hκ hε0 hε Metric.isOpen_ball H hHd hH).1 X) hρ
    (fun w hw ↦ hbd w (hH w hw)) hz (hbd z hHz)

end CubeGrid

end CoreLean.WilsonLoop
