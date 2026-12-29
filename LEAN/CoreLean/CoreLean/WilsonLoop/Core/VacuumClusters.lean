module

public import CoreLean.WilsonLoop.Cluster.WeightSums
public import CoreLean.WilsonLoop.Core.PolymerGas
public import CoreLean.WilsonLoop.Core.PolymerIncompatibility
public import CoreLean.WilsonLoop.Core.VacuumBound

/-!
# The clusters of polymers as multisets of unions of cubes — `eq:vacuum-cluster-weight`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, before
`prop:marked-polymers`) calls a *cluster* a finite sequence `𝒞 = (Z_1, …, Z_n)` of vacuum polymers,
with the weight `φ^T(𝒞) = (1/n!) ρ^T(Z_1, …, Z_n) 𝖧_∅(Z_1) ⋯ 𝖧_∅(Z_n)`
(`eq:vacuum-cluster-weight`), and the links and vacuum occurrences of `sec:groups-of-step` carry
such clusters.  This file gives the weights of the clusters of a set `P` of polymers with
activities `H` as a function of the multisets of unions of cubes, the form in which the terms of
`eq:pre-grouping` carry them (`PreGroupingTerm`): the weight of the hard-core gas of all unions
of cubes with the activities `H` on `P` and `0` elsewhere, as `DressedLoopForm.clusterNumber` is
the weight of the reference gas.  It connects them to upstream's series over sequences: `Ψ(M)` and
`Ψ_≥(T)` of Core `lem:marked-expansion` are the sums of these weights over the multisets
incompatible with `M`, resp. with every member of `T`.

## Main definitions

* `Cubes.unionGas`: the unions of cubes with the incompatibility of the Core (a common cube or
  wall), or equality.
* `Cubes.clusterWeight P H Γ`: the weight `φ^T` of a multiset `Γ` of unions of cubes for the
  polymers `P` with the activities `H`.
* `Cubes.IsCluster P Γ`: `Γ` is a cluster of polymers of `P`.

## Main statements

* `Cubes.clusterWeight_map_val`, `Cubes.isCluster_map_val_iff`: on the multisets of polymers of
  `P`, the weights and the clusters are those of the gas `Cubes.toHardCoreGas P hP H`.
* `Cubes.clusterWeight_eq_zero_of_not_isCluster`: the weights vanish off the clusters.
* `CubeGrid.IsVacuumBounded.summable_norm_indicator_clusterWeight`,
  `CubeGrid.IsVacuumBounded.tsum_clTerm_eq_tsum_clusterWeight`: for vacuum-bounded activities,
  the weights of the multisets incompatible with a union `M` of cubes are absolutely summable, and
  a series of upstream's form over the sequences is the sum of the weights over the multisets.
* `CubeGrid.IsVacuumBounded.psi_eq_tsum_clusterWeight`,
  `CubeGrid.IsVacuumBounded.psiGe_eq_tsum_clusterWeight`: **`Ψ(M) = Σ_{𝒞 ≁ M} φ^T(𝒞)` and
  `Ψ_≥(T) = Σ_{𝒞 ≁ every M ∈ T} φ^T(𝒞)`** over the multisets.

## Implementation notes

* **Multisets and sequences.**  A multiset of `n` polymers has `n!/Π_Z (mult Z)!` labellings, each
  with the same `ρ^T` and the same product of activities, so the sum over the sequences with the
  factor `1/n!` is the sum over the multisets of the weights of `HardCoreGas.clusterWeight`; the
  regrouping is `HardCoreGas.sum_sym_indicator_clusterWeight`.
* **All unions of cubes.**  The terms carry clusters as multisets of unions of cubes, not of
  elements of `P`: the activity `0` off `P` makes the weight of a multiset with a union outside
  `P` vanish, and the incompatibility `X ≁ Y ∨ X = Y` is reflexive also on the empty union, where it
  agrees with that of the Core on the polymers, which are nonempty.

## References

* [WL] `eq:vacuum-cluster-weight`, `prop:marked-polymers`, `sec:groups-of-step`; Core
  (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:polymers`, `eq:ursell`,
  `lem:marked-expansion`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

namespace Cubes

variable {m : ℕ} [NeZero m]

/-- **The unions of cubes as a hard-core gas** (Core `def:polymers`): two unions are incompatible if
they share a cube or a wall of a cube (`CoreLean.PolymerGrid.NotSim`), or are equal.  The
activity `0` is a placeholder: the gas is used only through `HardCoreGas.withActivity`, which
gives it the activities of a set of polymers (`Cubes.clusterWeight`). -/
def unionGas : HardCoreGas (Finset (Fin 4 → ZMod m)) where
  Incompatible X Y := NotSim X Y ∨ X = Y
  incompatible_refl _ := .inr rfl
  incompatible_symm _ _ h := h.imp notSim_symm Eq.symm
  activity _ := 0

/-- On a nonempty union, the incompatibility of `unionGas` is that of the Core. -/
theorem unionGas_incompatible_iff {X Y : Finset (Fin 4 → ZMod m)} (hX : X.Nonempty) :
    unionGas.Incompatible X Y ↔ NotSim X Y :=
  ⟨fun h ↦ h.elim id fun e ↦ e ▸ notSim_refl hX, .inl⟩

variable (P : Finset (Finset (Fin 4 → ZMod m))) (H : P → ℂ)

/-- **The weight of a cluster of polymers** ([WL] `eq:vacuum-cluster-weight`):
`φ^T(Γ) = φ^U(Γ) Π_{Z ∈ Γ} H(Z)` for a multiset `Γ` of polymers of `P`, the weight of the gas of
the unions of cubes with the activities `H` on `P` and `0` off `P`; on the multisets of polymers it
is the weight of `Cubes.toHardCoreGas P hP H` (`Cubes.clusterWeight_map_val`), and it vanishes off
the clusters (`Cubes.clusterWeight_eq_zero_of_not_isCluster`). -/
def clusterWeight (Γ : Multiset (Finset (Fin 4 → ZMod m))) : ℂ :=
  (unionGas.withActivity fun X ↦ if h : X ∈ P then H ⟨X, h⟩ else 0).clusterWeight Γ

/-- **A cluster of polymers** ([WL] before `eq:vacuum-cluster-weight`): a multiset of polymers of
`P` with connected incompatibility graph. -/
def IsCluster (Γ : Multiset (Finset (Fin 4 → ZMod m))) : Prop :=
  unionGas.IsCluster Γ ∧ ∀ Z ∈ Γ, Z ∈ P

variable {P}

/-- On the polymers of `P`, the incompatibility of `unionGas` is that of the gas of `P`. -/
private theorem unionGas_incompatible_val (hP : ∅ ∉ P) (Z Z' : P) :
    unionGas.Incompatible Z.1 Z'.1 ↔ (toHardCoreGas P hP H).Incompatible Z Z' :=
  unionGas_incompatible_iff (Finset.nonempty_iff_ne_empty.2 fun h ↦ hP (h ▸ Z.2))

/-- **The weights of the multisets of polymers** are those of the gas of `P`. -/
theorem clusterWeight_map_val (hP : ∅ ∉ P) (Γ : Multiset P) :
    clusterWeight P H (Γ.map Subtype.val) = (toHardCoreGas P hP H).clusterWeight Γ :=
  (toHardCoreGas P hP H).clusterWeight_map _ Subtype.val Subtype.val_injective.injOn
    (fun Z _ Z' _ ↦ unionGas_incompatible_val H hP Z Z') fun Z _ ↦ by simp

/-- The clusters of polymers of `P`, as multisets of unions of cubes, are the clusters of the gas
of `P`. -/
theorem isCluster_map_val_iff (hP : ∅ ∉ P) (Γ : Multiset P) :
    IsCluster P (Γ.map Subtype.val) ↔ (toHardCoreGas P hP H).IsCluster Γ := by
  rw [IsCluster, (toHardCoreGas P hP H).isCluster_map_iff _ Subtype.val
    fun Z _ Z' _ ↦ unionGas_incompatible_val H hP Z Z', and_iff_left_iff_imp]
  intro _ Z hZ
  obtain ⟨Z, -, rfl⟩ := Multiset.mem_map.1 hZ
  exact Z.2

/-- The weight of a multiset with a union of cubes which is not a polymer of `P` is `0`. -/
theorem clusterWeight_eq_zero_of_notMem {Γ : Multiset (Finset (Fin 4 → ZMod m))}
    {Z : Finset (Fin 4 → ZMod m)} (hZ : Z ∈ Γ) (hZP : Z ∉ P) : clusterWeight P H Γ = 0 :=
  HardCoreGas.clusterWeight_eq_zero_of_mem _ hZ (by simp [hZP])

/-- **The weights vanish off the clusters**: on a multiset with a union which is not a polymer of
`P` one activity is `0`, and on the other multisets which are not clusters the Ursell function
vanishes. -/
theorem clusterWeight_eq_zero_of_not_isCluster {Γ : Multiset (Finset (Fin 4 → ZMod m))}
    (h : ¬IsCluster P Γ) : clusterWeight P H Γ = 0 := by
  by_cases hm : ∀ Z ∈ Γ, Z ∈ P
  · exact HardCoreGas.clusterWeight_eq_zero_of_not_isCluster _ fun hc ↦ h ⟨hc, hm⟩
  · obtain ⟨Z, hZ, hZP⟩ := not_forall₂.1 hm
    exact clusterWeight_eq_zero_of_notMem H hZ hZP

omit [NeZero m] in
/-- **A series over the multisets of unions of cubes is a series over the multisets of polymers**,
for a function which vanishes off the multisets of polymers of `P`, as the weights do. -/
theorem tsum_map_val {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : Multiset (Finset (Fin 4 → ZMod m)) → E}
    (hf : ∀ Γ, f Γ ≠ 0 → ∀ Z ∈ Γ, Z ∈ P) :
    ∑' Γ : Multiset P, f (Γ.map Subtype.val) = ∑' Γ, f Γ := by
  refine (Multiset.map_injective Subtype.val_injective).tsum_eq fun Γ hΓ ↦ ?_
  lift Γ to Multiset P using hf Γ hΓ
  exact ⟨Γ, rfl⟩

end Cubes

namespace CubeGrid.IsVacuumBounded

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {P : Finset (Finset g.Idx)} {H : P → ℂ} {κ : ℝ}
  (h : g.IsVacuumBounded κ H) (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hκ : kappaVac ≤ κ)
include h hP hκ

omit h hκ in
open scoped Classical in
/-- The terms of a series of upstream's form are the sums of the weights over the multisets of
`k + 1` polymers. -/
private theorem clTerm_eq_sum_sym (S : Set (Multiset (Finset g.Idx))) (k : ℕ) :
    clTerm P H (fun _ Z ↦ univ.val.map (fun i ↦ (Z i).1) ∈ S) k =
      ∑ Γ : Sym P (k + 1), {Γ : Multiset P | Γ.map Subtype.val ∈ S}.indicator
        (Cubes.toHardCoreGas P (Cubes.empty_notMem_of_isConn hP) H).clusterWeight Γ := by
  rw [HardCoreGas.sum_sym_indicator_clusterWeight _ k.succ_ne_zero, clTerm, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun Z ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Multiset.map_map, Function.comp_def, phiT,
    Cubes.toHardCoreGas_incompatible, Cubes.toHardCoreGas_activity, mul_ite, mul_zero, mul_assoc]

/-- **The weights of the multisets incompatible with `M` are absolutely summable** (Core
`lem:fluctuation-kp`(ii), over the multisets): for vacuum-bounded activities with `κ ≥ κ_vac` and
a set `S` of multisets each of which has a union incompatible with `M`. -/
theorem summable_norm_indicator_clusterWeight (S : Set (Multiset (Finset g.Idx)))
    (M : Finset g.Idx) (hS : ∀ Γ ∈ S, Cubes.ClusterNotSim Γ M) :
    Summable fun Γ ↦ ‖S.indicator (Cubes.clusterWeight P H) Γ‖ := by
  classical
  have hP' := Cubes.empty_notMem_of_isConn hP
  set G := Cubes.toHardCoreGas P hP' H
  set S' : Set (Multiset P) := {Γ | Γ.map Subtype.val ∈ S}
  have hpred : ∀ (k : ℕ) (Z : Fin (k + 1) → P), univ.val.map (fun i ↦ (Z i).1) ∈ S →
      ∃ i, NotSim (Z i).1 M := fun k Z hZ ↦ by
    obtain ⟨Y, hY, hYM⟩ := hS _ hZ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hY
    exact ⟨i, hYM⟩
  have hs := (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).1
    (h.summable_norm_phiT hP hκ _ M hpred) |>.2
  simp_rw [tsum_fintype] at hs
  have hS' : Summable fun Γ : Multiset P ↦ ‖S'.indicator G.clusterWeight Γ‖ := by
    refine Multiset.summable_of_sum_sym_succ_le (fun _ ↦ norm_nonneg _) hs fun k ↦
      (G.sum_sym_norm_indicator_clusterWeight_le (k + 1) S').trans_eq ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun Z ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, S', Multiset.map_map, Function.comp_def,
      phiT, G, Cubes.toHardCoreGas_incompatible, Cubes.toHardCoreGas_activity, mul_ite, mul_zero,
      apply_ite norm, norm_mul, norm_inv, Complex.norm_natCast, norm_zero, mul_assoc]
  have he : ∀ Γ : Multiset P, ‖S'.indicator G.clusterWeight Γ‖ =
      ‖S.indicator (Cubes.clusterWeight P H) (Γ.map Subtype.val)‖ := fun Γ ↦ by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, S', G,
      Cubes.clusterWeight_map_val H hP' Γ]
  simp_rw [he] at hS'
  refine (Multiset.map_injective Subtype.val_injective).summable_iff (fun Γ hΓ ↦ ?_) |>.1 hS'
  obtain ⟨Z, hZ, hZP⟩ : ∃ Z ∈ Γ, Z ∉ P := by
    by_contra! hm
    lift Γ to Multiset P using hm
    exact hΓ ⟨Γ, rfl⟩
  simp only [Set.indicator_apply, Cubes.clusterWeight_eq_zero_of_notMem H hZ hZP, ite_self,
    norm_zero]

/-- **A series of upstream's form is the sum of the weights over the multisets** (Core, the series
`Ψ(M)`, `Ψ_≥(T)` of `lem:marked-expansion`): for vacuum-bounded activities with `κ ≥ κ_vac` and a
set `S` of multisets each of which has a union incompatible with `M`, the series over `k` of the
sums of `φ^T` over the sequences of `k + 1` polymers whose multiset lies in `S` is the sum of the
weights `φ^T(Γ)` of the multisets `Γ ∈ S`. -/
theorem tsum_clTerm_eq_tsum_clusterWeight (S : Set (Multiset (Finset g.Idx)))
    (M : Finset g.Idx) (hS : ∀ Γ ∈ S, Cubes.ClusterNotSim Γ M) :
    ∑' k, clTerm P H (fun _ Z ↦ univ.val.map (fun i ↦ (Z i).1) ∈ S) k =
      ∑' Γ, S.indicator (Cubes.clusterWeight P H) Γ := by
  classical
  have hP' := Cubes.empty_notMem_of_isConn hP
  set G := Cubes.toHardCoreGas P hP' H
  set S' : Set (Multiset P) := {Γ | Γ.map Subtype.val ∈ S}
  have he : ∀ Γ : Multiset P, S'.indicator G.clusterWeight Γ =
      S.indicator (Cubes.clusterWeight P H) (Γ.map Subtype.val) := fun Γ ↦ by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, S', G,
      Cubes.clusterWeight_map_val H hP' Γ]
  have hsum : Summable (S'.indicator G.clusterWeight) := by
    refine Summable.of_norm ?_
    simp_rw [he]
    exact (h.summable_norm_indicator_clusterWeight hP hκ S M hS).comp_injective
      (Multiset.map_injective Subtype.val_injective)
  simp_rw [clTerm_eq_sum_sym hP S]
  rw [← Cubes.tsum_map_val (P := P) fun Γ hΓ Z hZ ↦ ?_]
  · simp_rw [← he]
    have h0 : ∑ Γ : Sym P 0, S'.indicator G.clusterWeight Γ = 0 :=
      sum_eq_zero fun Γ _ ↦ by
        rw [Sym.eq_nil_of_card_zero Γ, Sym.coe_nil, Set.indicator_apply_eq_zero]
        exact fun _ ↦ G.clusterWeight_zero
    have hshift : ∑' k, ∑ Γ : Sym P (k + 1), S'.indicator G.clusterWeight Γ =
        ∑' j, ∑ Γ : Sym P j, S'.indicator G.clusterWeight Γ := by
      refine Nat.succ_injective.tsum_eq
        (f := fun j ↦ ∑ Γ : Sym P j, S'.indicator G.clusterWeight Γ) fun j hj ↦ ?_
      cases j with
      | zero => exact absurd h0 hj
      | succ j => exact ⟨j, rfl⟩
    rw [Multiset.tsum_eq_tsum_sum_sym hsum, ← hshift]
  · by_contra hZP
    exact hΓ (by simp only [Set.indicator_apply, Cubes.clusterWeight_eq_zero_of_notMem H hZ hZP,
      ite_self])

/-- **`Ψ(M) = Σ_{𝒞 ≁ M} φ^T(𝒞)`** over the multisets of unions of cubes (Core
`lem:marked-expansion`, [WL] `prop:marked-polymers`(ii)), for vacuum-bounded activities with
`κ ≥ κ_vac`. -/
theorem psi_eq_tsum_clusterWeight (M : Finset g.Idx) :
    Psi P H M = ∑' Γ, {Γ | Cubes.ClusterNotSim Γ M}.indicator (Cubes.clusterWeight P H) Γ := by
  rw [← h.tsum_clTerm_eq_tsum_clusterWeight hP hκ _ M fun _ hΓ ↦ hΓ, Psi]
  congr! with k j Z
  simp only [Set.mem_ofPred_eq, Cubes.clusterNotSim_iff, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩

/-- **`Ψ_≥(T) = Σ φ^T(𝒞)` over the multisets incompatible with every member of `T`** (Core
`lem:marked-expansion`, [WL] `prop:marked-polymers`(iii)), for vacuum-bounded activities with
`κ ≥ κ_vac` and a nonempty family `T`. -/
theorem psiGe_eq_tsum_clusterWeight {T : Finset (Finset g.Idx)} (hT : T.Nonempty) :
    PsiGe P H T =
      ∑' Γ, {Γ | ∀ M ∈ T, Cubes.ClusterNotSim Γ M}.indicator (Cubes.clusterWeight P H) Γ := by
  obtain ⟨M, hM⟩ := hT
  rw [← h.tsum_clTerm_eq_tsum_clusterWeight hP hκ _ M
    fun Γ (hΓ : ∀ M ∈ T, Cubes.ClusterNotSim Γ M) ↦ hΓ M hM, PsiGe]
  congr! with k j Z
  simp only [Set.mem_ofPred_eq, Cubes.clusterNotSim_iff, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and]
  exact forall₂_congr fun M _ ↦
    ⟨fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩

end CubeGrid.IsVacuumBounded

end CoreLean.WilsonLoop
