module

public import CoreLean.WilsonLoop.Cluster.Expansion
public import CoreLean.WilsonLoop.Core.PolymerExpansion

@[expose] public section

/-!
# The polymers of a grid of cubes as a hard-core gas

The polymer expansion of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:cluster-expansion`, `thm:polymer-logarithm`) and the cluster expansion of the reference gas of
[WL] (`sec:reference-gas`) are two instances of one object, a hard-core gas. This file connects
them: a finite set `P` of polymers (nonempty unions of cubes of a grid of the torus) with
activities `H` is a hard-core gas `Cubes.toHardCoreGas P hP H`, whose incompatibility is that of the
Core, `X ≁ X'` if the unions share a cube or a wall of a cube (upstream's
`CoreLean.PolymerGrid.incP`, which is not disjointness). Then

* the polymer sum `Ξ = Cubes.polymerSum P H` is the partition function of the gas;
* each term `𝖤(X) = Cubes.polymerLog P H X` of `eq:polymer-logarithm` is the sum of the weights
  `Φ(Γ) = φ^U(Γ) Π_{Z ∈ Γ} H(Z)` of the clusters `Γ` of polymers whose union is `X`;
* `log Ξ = Σ_X 𝖤(X)` is the cluster sum `Σ_Γ Φ(Γ)`.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.toHardCoreGas P hP H`: the hard-core gas of the polymers `P`, with the
  incompatibility of the Core and the activities `H`.

## Main statements

* `Cubes.polymerSum_eq_partitionFunction`: `Ξ = S°`.
* `Cubes.polymerLog_eq_tsum_clusterWeight`: for absolutely summable weights,
  `𝖤(X) = Σ_{Γ : ⋃ Γ = X} Φ(Γ)`.
* `CubeGrid.kp_toHardCoreGas`, `CubeGrid.norm_le_kpWeight`: the condition of Kotecký and Preiss
  for the gas, with upstream's weights, and the domination of the activities.
* `CubeGrid.summable_norm_clusterWeight`, `CubeGrid.polymerLog_eq_tsum_clusterWeight`,
  `CubeGrid.sum_polymerLog_eq_tsum_clusterWeight`: under the hypotheses of
  `thm:polymer-logarithm` (`CubeGrid.polymer_logarithm`), the weights are absolutely summable,
  `𝖤(X) = Σ_{Γ : ⋃ Γ = X} Φ(Γ)`, and `Σ_X 𝖤(X) = Σ_Γ Φ(Γ)` over the connected unions `X`.

## Implementation notes

* **Multisets and sequences.** `𝖤(X)` is upstream's sum over sequences of polymers
  (`CoreLean.TreeGraph.EX`) with the factors `1/m!`; the cluster sums are over multisets, with
  the Ursell function of a multiset (`HardCoreGas.ursell`). The regrouping is the general
  `HardCoreGas.EX_eq_tsum_clusterWeight`.
* **The empty union.** The hypothesis `∅ ∉ P` makes the incompatibility reflexive
  (`Cubes.incP_refl_of_empty_notMem`); it holds for sets of polymers, which are connected, hence
  nonempty (`Cubes.empty_notMem_of_isConn`).

## References

* Core, `def:polymers`, `eq:polymer-sum`, `eq:polymer-logarithm`, `thm:polymer-logarithm`.
* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open PolymerGrid TreeGraph

namespace Cubes

variable {m : ℕ} [NeZero m]

/-- **The hard-core gas of a set of polymers** (Core `def:polymers`, `eq:polymer-sum`): the
polymers of `P`, two of which are incompatible if they share a cube or a wall of a cube (upstream's
`CoreLean.PolymerGrid.incP`), with the activities `H`. -/
def toHardCoreGas (P : Finset (Finset (Fin 4 → ZMod m))) (hP : ∅ ∉ P) (H : P → ℂ) :
    HardCoreGas P where
  Incompatible := incP P
  incompatible_refl := incP_refl_of_empty_notMem hP
  incompatible_symm _ _ := notSim_symm
  activity := H

variable (P : Finset (Finset (Fin 4 → ZMod m))) (hP : ∅ ∉ P) (H : P → ℂ)

/-- The incompatibility of the gas is that of the Core. -/
@[simp] lemma toHardCoreGas_incompatible : (toHardCoreGas P hP H).Incompatible = incP P := rfl

/-- The activities of the gas are `H`. -/
@[simp] lemma toHardCoreGas_activity : (toHardCoreGas P hP H).activity = H := rfl

/-- Changing the activities of the gas of `P` gives the gas of `P` with the new activities. -/
@[simp] lemma toHardCoreGas_withActivity (H' : P → ℂ) :
    (toHardCoreGas P hP H).withActivity H' = toHardCoreGas P hP H' := rfl

/-- **The polymer sum is the partition function of the gas** (Core `eq:polymer-sum`): `Ξ = S°`. -/
theorem polymerSum_eq_partitionFunction :
    polymerSum P H = (toHardCoreGas P hP H).partitionFunction :=
  ((toHardCoreGas P hP H).partitionFunction_eq_xi).symm

/-- **The term `𝖤(X)` is the sum of the weights of the clusters with union `X`** (Core
`eq:polymer-logarithm`): if the weights `Φ(Γ)` of the gas are absolutely summable,
`𝖤(X) = Σ_Γ Φ(Γ)` over the multisets `Γ` of polymers with `⋃_{Z ∈ Γ} Z = X`. -/
theorem polymerLog_eq_tsum_clusterWeight (X : Finset (Fin 4 → ZMod m))
    (hΦ : Summable fun Γ => ‖(toHardCoreGas P hP H).clusterWeight Γ‖) :
    polymerLog P H X = ∑' Γ : Multiset P, {Γ : Multiset P | (Γ.map Subtype.val).sup = X}.indicator
      (toHardCoreGas P hP H).clusterWeight Γ :=
  (toHardCoreGas P hP H).EX_eq_tsum_clusterWeight Subtype.val X hΦ

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

/-- **The condition of Kotecký and Preiss for the gas of the polymers** (the proof of Core
`thm:polymer-logarithm`, upstream's `CoreLean.PolymerGrid.setup`): for a set `P` of connected
unions of cubes, `κ ≥ κ₂` and `0 ≤ ε ≤ c₇ e^{-3κ}`, the weights
`w(Z) = ε e^{3κ} e^{-κ₂ d(Z)}` and `a(Z) = (ε e^{3κ}/c₇) #Z` satisfy
`Σ_{Z' ≁ Z} w(Z') e^{a(Z')} ≤ a(Z)`, `d` the linear size and `#Z` the number of cubes of `Z`. The
condition does not involve the activities. -/
theorem kp_toHardCoreGas (P : Finset (Finset g.Idx)) (hP : ∀ Z ∈ P, Cubes.IsConn Z) {κ ε : ℝ}
    (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε) (hε : ε ≤ c7 * Real.exp (-3 * κ)) (H : P → ℂ) :
    (Cubes.toHardCoreGas P (Cubes.empty_notMem_of_isConn hP) H).KP
      (fun Z => ε * Real.exp (3 * κ) * Real.exp (-kappa2 * g.linSize Z.1))
      (fun Z => ε * Real.exp (3 * κ) / c7 * Z.1.card) := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  obtain ⟨-, -, -, -, hKP⟩ := setup hs P hP hκ hε0 hε
  have hw : (fun Z : P => ε * Real.exp (3 * κ) * Real.exp (-kappa2 * g.linSize Z.1)) =
      fun Z => ε * Real.exp (3 * κ) * Real.exp (-kappa2 * size g.side g.num Z.1) :=
    funext fun Z => by rw [linSize_eq_size g (hP _ Z.2)]
  rw [hw]
  exact HardCoreGas.kp_iff_clusterKP _ |>.2 hKP

/-- **The activities of `thm:polymer-logarithm` are dominated by the weights of
`CubeGrid.kp_toHardCoreGas`**: for a connected union `Z`, `κ ≥ κ₂` and `ε ≥ 0`,
`ε e^{-κ d(Z)} ≤ ε e^{3κ} e^{-κ₂ d(Z)}`, so `|H(Z)| ≤ ε e^{-κ d(Z)}` gives `|H(Z)| ≤ w(Z)`. -/
theorem norm_le_kpWeight (P : Finset (Finset g.Idx)) (hP : ∀ Z ∈ P, Cubes.IsConn Z) {κ ε : ℝ}
    (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε) (H : P → ℂ)
    (hH : ∀ Z, ‖H Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)) (Z : P) :
    ‖H Z‖ ≤ ε * Real.exp (3 * κ) * Real.exp (-kappa2 * g.linSize Z.1) := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  refine (hH Z).trans ?_
  rw [linSize_eq_size g (hP _ Z.2)]
  exact bound_le_hbar hs P hκ hε0 Z

/-- **The weights of the clusters of polymers are absolutely summable** under the hypotheses of
`thm:polymer-logarithm` (`CubeGrid.polymer_logarithm`). -/
theorem summable_norm_clusterWeight (P : Finset (Finset g.Idx)) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    {κ ε : ℝ} (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε) (hε : ε ≤ c7 * Real.exp (-3 * κ)) (H : P → ℂ)
    (hH : ∀ Z, ‖H Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)) :
    Summable fun Γ =>
      ‖(Cubes.toHardCoreGas P (Cubes.empty_notMem_of_isConn hP) H).clusterWeight Γ‖ := by
  exact HardCoreGas.summable_norm_clusterWeight _ (norm_le_kpWeight P hP hκ hε0 H hH)
    (kp_toHardCoreGas P hP hκ hε0 hε H) .of_finite

/-- **The term `𝖤(X)` is the sum of the weights of the clusters with union `X`** (Core
`eq:polymer-logarithm`, `thm:polymer-logarithm`): under the hypotheses of
`CubeGrid.polymer_logarithm`, `𝖤(X) = Σ_Γ Φ(Γ)` over the multisets `Γ` of polymers with
`⋃_{Z ∈ Γ} Z = X`, the series converging absolutely. -/
theorem polymerLog_eq_tsum_clusterWeight (P : Finset (Finset g.Idx))
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) {κ ε : ℝ} (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ c7 * Real.exp (-3 * κ)) (H : P → ℂ)
    (hH : ∀ Z, ‖H Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)) (X : Finset g.Idx) :
    Cubes.polymerLog P H X = ∑' Γ : Multiset P,
      {Γ : Multiset P | (Γ.map Subtype.val).sup = X}.indicator
        (Cubes.toHardCoreGas P (Cubes.empty_notMem_of_isConn hP) H).clusterWeight Γ :=
  Cubes.polymerLog_eq_tsum_clusterWeight P _ H X
    (summable_norm_clusterWeight P hP hκ hε0 hε H hH)

open scoped Classical in
/-- **The logarithm of the polymer sum is the cluster sum** (Core `thm:polymer-logarithm`, [WL]
`sec:reference-gas`): under the hypotheses of `CubeGrid.polymer_logarithm`,
`Σ_X 𝖤(X) = Σ_Γ Φ(Γ)`, the first sum over the connected unions `X` of cubes, the second over the
multisets of polymers (equivalently over the clusters, the other weights vanishing). -/
theorem sum_polymerLog_eq_tsum_clusterWeight (P : Finset (Finset g.Idx))
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) {κ ε : ℝ} (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ c7 * Real.exp (-3 * κ)) (H : P → ℂ)
    (hH : ∀ Z, ‖H Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)) :
    ∑ X ∈ univ.filter Cubes.IsConn, Cubes.polymerLog P H X =
      ∑' Γ, (Cubes.toHardCoreGas P (Cubes.empty_notMem_of_isConn hP) H).clusterWeight Γ := by
  obtain ⟨-, ⟨L, hLc, hL0, hLe, hL1⟩, -⟩ := polymer_logarithm P hP hκ hε0 hε H hH
  rw [← hL1]
  refine (HardCoreGas.hasSum_clusterWeight_of_continuousOn _ (norm_le_kpWeight P hP hκ hε0 H hH)
    (kp_toHardCoreGas P hP hκ hε0 hε H) .of_finite hLc hL0 fun t ht => ?_).tsum_eq.symm
  rw [hLe t ht, Cubes.polymerSum_eq_partitionFunction P (Cubes.empty_notMem_of_isConn hP)]
  rfl

end CubeGrid

end CoreLean.WilsonLoop
