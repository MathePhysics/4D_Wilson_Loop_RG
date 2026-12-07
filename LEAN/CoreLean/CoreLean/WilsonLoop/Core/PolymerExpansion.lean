import CoreLean.ClusterGrid
import CoreLean.ClusterSequences
import CoreLean.WilsonLoop.Core.LinearSize
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.LocallyUniformLimit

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
  sum over sequences (`Cubes.polymerSum_eq_sum_sequences`).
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

omit [NeZero m] in
open Classical in
/-- **`𝖤(X) = 0` unless `X` is a union of cubes of the polymers**: `X ⊆ ⋃ P`. -/
theorem polymerLog_eq_zero_of_not_subset (P : Finset (Finset (Fin 4 → ZMod m))) (H : P → ℂ)
    {X : Finset (Fin 4 → ZMod m)} (hX : ¬X ⊆ (univ : Finset P).sup Subtype.val) :
    polymerLog P H X = 0 := by
  unfold polymerLog EX
  convert tsum_zero with k
  unfold unionTerm
  rw [sum_eq_zero, mul_zero]
  intro Z _
  rw [ite_eq_right_iff]
  intro h
  exact absurd (mem_powerset.1 (h ▸ unionOf_mem Subtype.val Z)) hX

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

end CubeGrid

end CoreLean.WilsonLoop
