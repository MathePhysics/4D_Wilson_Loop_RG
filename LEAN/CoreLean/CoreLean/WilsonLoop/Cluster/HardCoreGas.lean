module

public import CoreLean.ClusterDobrushin
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Order.Filter.AtTopBot.Finset
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Order
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ConnectedSum

/-!
# Hard-core gases — partition functions and the condition of Kotecký and Preiss

A hard-core gas is a type `Q` of polymers (in [WL] the *groups* of a step), a reflexive and
symmetric relation of incompatibility, and complex activities `c`. Its partition function is the
sum over the finite families of pairwise compatible polymers of the products of their activities
([WL] `eq:reference-partition`). In [WL] the polymers are the groups on a torus, a countably
infinite set, so that `Q` is an arbitrary type here and the partition function is an infinite sum;
it converges when the activities are absolutely summable (`HardCoreGas.summable_familyWeight`), and
it is then the limit of the partition functions of the finite sub-gases
(`HardCoreGas.tendsto_xi_partitionFunction`), which are upstream's polymer sums
`CoreLean.Cluster.Xi`.

## Main definitions

* `CoreLean.WilsonLoop.HardCoreGas Q`: polymers `Q`, incompatibility, activities.
* `HardCoreGas.comap`, `HardCoreGas.withActivity`: the gas pulled back along a map of the polymers
  (for an inclusion, a sub-gas), and the gas with other activities.
* `HardCoreGas.compatibleWith D`: the gas of the polymers compatible with a family `D`, whose
  partition function is `S^{∘,[D]}` of `eq:reference-partition`.
* `HardCoreGas.partitionFunction`: `S° = Σ_𝔈 Π_{𝒢 ∈ 𝔈} c_𝒢` (`eq:reference-partition`).
* `HardCoreGas.KP w a`: the condition of Kotecký and Preiss
  `Σ_{𝒢' ≁ 𝒢} w(𝒢') e^{a(𝒢')} ≤ a(𝒢)` (Core `eq:kotecky-preiss`, [FV, (5.24)]).

## Main statements

* `HardCoreGas.partitionFunction_eq_xi`: for finitely many polymers, `S°` is upstream's polymer sum
  `CoreLean.Cluster.Xi`; `HardCoreGas.partitionFunction_comap_subtype`: so is the partition function
  of the sub-gas of a finite set `Λ` of polymers.
* `HardCoreGas.tendsto_xi_partitionFunction`: `S°` is the limit of the partition functions of the
  finite sub-gases.
* `HardCoreGas.partitionFunction_compatibleWith`: `S°` of the gas compatible with `D` is
  `S^{∘,[D]} = Σ_{𝔈 ⊥ D} Π_{𝒢 ∈ 𝔈} c_𝒢`; `HardCoreGas.partitionFunction_compatibleWith_of_compat`:
  for a family `D`, the sum over the families `𝔈` with `D ∪ 𝔈` a family and `D ∩ 𝔈 = ∅`, as in
  [WL]; `HardCoreGas.partitionFunction_compatibleWith_eq_comap`: it is the partition function of
  the sub-gas of the polymers compatible with `D`.
* `HardCoreGas.partitionFunction_withActivity_zero`: `S° = 1` at zero activity.
* `HardCoreGas.KP.sum_le`, `HardCoreGas.KP.nonneg`, `HardCoreGas.KP.comap`: the condition of
  Kotecký and Preiss on finite sets of polymers and on sub-gases;
  `HardCoreGas.kp_iff_clusterKP`: for finitely many polymers it is upstream's
  `CoreLean.Cluster.KP`.

## Implementation notes

* **Activities in `ℂ`.** The activities `c_𝒢` of [WL] are the flat values of insertions, complex
  numbers. Real activities are a special case.
* **Finite families.** A family of pairwise compatible polymers is a `Finset`: a family with a
  repeated polymer is not compatible, since `𝒢 ≁ 𝒢`.
* **Relation to the polymer expansion of the Core.** The polymers of a grid of cubes with
  upstream's incompatibility `CoreLean.PolymerGrid.incP` form the gas
  `CoreLean.WilsonLoop.Cubes.toHardCoreGas` (`CoreLean.WilsonLoop.Core.PolymerGas`), whose
  partition function is the polymer sum `Cubes.polymerSum` and, for absolutely summable weights
  (e.g. under the hypotheses of `thm:polymer-logarithm`), whose cluster sums at fixed union are the
  terms `Cubes.polymerLog` of the logarithm.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
  `eq:reference-partition`.
* [FV] S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Chapter 5.
* Core, `eq:kotecky-preiss`.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

/-- Upstream's pairwise compatible sets of polymers are those on which incompatibility fails
pairwise, `Set.Pairwise`; this gives them Mathlib's API. -/
theorem CoreLean.Cluster.compat_iff_pairwise {P : Type*} {inc : P → P → Prop} {S : Finset P} :
    Cluster.Compat inc S ↔ (S : Set P).Pairwise fun Z Z' => ¬inc Z Z' :=
  Iff.rfl

namespace CoreLean.WilsonLoop

/-- **A hard-core gas** ([WL] `sec:reference-gas`): polymers of a type `Q` (the groups of a step),
a reflexive and symmetric relation of incompatibility `𝒢 ≁ 𝒢'` (the hard core), and complex
activities `c_𝒢`. -/
@[ext]
structure HardCoreGas (Q : Type*) where
  /-- The incompatibility `𝒢 ≁ 𝒢'`; two polymers interact only through it. -/
  Incompatible : Q → Q → Prop
  /-- Every polymer is incompatible with itself (the hard core): a family has no repeated polymer.
  -/
  incompatible_refl : ∀ q, Incompatible q q
  /-- The incompatibility is symmetric. -/
  incompatible_symm : ∀ q q', Incompatible q q' → Incompatible q' q
  /-- The activities `c_𝒢`. -/
  activity : Q → ℂ

namespace HardCoreGas

variable {Q Q' : Type*} (G : HardCoreGas Q)

/-- The incompatibility of a gas is symmetric. -/
instance : Std.Symm G.Incompatible :=
  ⟨G.incompatible_symm⟩

/-! ### Operations on gases -/

/-- The gas pulled back along a map `f : Q' → Q` of the polymers: `𝒢 ≁ 𝒢'` if `f 𝒢 ≁ f 𝒢'`, and
the activities `c ∘ f`. For the inclusion of a set of polymers, the sub-gas of that set. -/
def comap (f : Q' → Q) : HardCoreGas Q' where
  Incompatible q q' := G.Incompatible (f q) (f q')
  incompatible_refl q := G.incompatible_refl (f q)
  incompatible_symm _ _ h := G.incompatible_symm _ _ h
  activity q := G.activity (f q)

@[simp] lemma comap_incompatible (f : Q' → Q) {q q' : Q'} :
    (G.comap f).Incompatible q q' ↔ G.Incompatible (f q) (f q') := Iff.rfl

@[simp] lemma comap_activity (f : Q' → Q) (q : Q') : (G.comap f).activity q = G.activity (f q) :=
  rfl

/-- The gas with the same polymers and incompatibility as `G` and the activities `c`. -/
def withActivity (c : Q → ℂ) : HardCoreGas Q where
  __ := G
  activity := c

@[simp] lemma withActivity_incompatible (c : Q → ℂ) :
    (G.withActivity c).Incompatible = G.Incompatible := rfl

@[simp] lemma withActivity_activity (c : Q → ℂ) : (G.withActivity c).activity = c := rfl

@[simp] lemma withActivity_self : G.withActivity G.activity = G := rfl

/-- **The gas compatible with a family `D`** ([WL] `eq:reference-partition`): the polymers which
are compatible with every polymer of `D` keep their activities, the others get the activity `0`.
Its partition function is `S^{∘,[D]}` (`HardCoreGas.partitionFunction_compatibleWith`). -/
def compatibleWith (D : Set Q) : HardCoreGas Q :=
  G.withActivity ({q | ∀ d ∈ D, ¬G.Incompatible q d}.indicator G.activity)

@[simp] lemma compatibleWith_incompatible (D : Set Q) :
    (G.compatibleWith D).Incompatible = G.Incompatible := rfl

lemma compatibleWith_activity (D : Set Q) :
    (G.compatibleWith D).activity = {q | ∀ d ∈ D, ¬G.Incompatible q d}.indicator G.activity := rfl

/-- The gas compatible with the empty family is the gas itself. -/
@[simp] lemma compatibleWith_empty : G.compatibleWith ∅ = G := by
  ext1
  · rfl
  · simp [compatibleWith_activity]

/-! ### The partition function -/

/-- The term of a finite family `𝔈` of polymers in the partition function: `Π_{𝒢 ∈ 𝔈} c_𝒢` if the
polymers of `𝔈` are pairwise compatible, and `0` otherwise. -/
def familyWeight (E : Finset Q) : ℂ :=
  {E : Finset Q | Cluster.Compat G.Incompatible E}.indicator (fun E => ∏ q ∈ E, G.activity q) E

/-- **The partition function** `S° = Σ_𝔈 Π_{𝒢 ∈ 𝔈} c_𝒢` ([WL] `eq:reference-partition`), the sum
over the finite families `𝔈` of pairwise compatible polymers. It converges absolutely if the
activities are absolutely summable (`HardCoreGas.summable_familyWeight`); for finitely many
polymers it is upstream's polymer sum `CoreLean.Cluster.Xi` (`HardCoreGas.partitionFunction_eq_xi`).
-/
def partitionFunction : ℂ := ∑' E, G.familyWeight E

lemma familyWeight_of_compat {E : Finset Q} (h : Cluster.Compat G.Incompatible E) :
    G.familyWeight E = ∏ q ∈ E, G.activity q :=
  Set.indicator_of_mem (s := {E : Finset Q | Cluster.Compat G.Incompatible E}) h _

lemma familyWeight_of_not_compat {E : Finset Q} (h : ¬Cluster.Compat G.Incompatible E) :
    G.familyWeight E = 0 :=
  Set.indicator_of_notMem (s := {E : Finset Q | Cluster.Compat G.Incompatible E}) h _

/-- The empty family has the term `1`. -/
@[simp] lemma familyWeight_empty : G.familyWeight ∅ = 1 := by
  rw [familyWeight_of_compat _ (Cluster.compat_iff_pairwise.2 (by simp)), prod_empty]

/-- **The partition function at zero activity** is `1`: only the empty family contributes. -/
@[simp] theorem partitionFunction_withActivity_zero : (G.withActivity 0).partitionFunction = 1 := by
  rw [partitionFunction, tsum_eq_single ∅ fun E hE => ?_, familyWeight_empty]
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 hE
  by_cases h : Cluster.Compat (G.withActivity 0).Incompatible E
  · rw [familyWeight_of_compat _ h]
    exact prod_eq_zero hq rfl
  · exact familyWeight_of_not_compat _ h

lemma norm_familyWeight_le (E : Finset Q) : ‖G.familyWeight E‖ ≤ ∏ q ∈ E, ‖G.activity q‖ := by
  by_cases h : Cluster.Compat G.Incompatible E
  · rw [G.familyWeight_of_compat h, norm_prod]
  · rw [G.familyWeight_of_not_compat h, norm_zero]
    exact prod_nonneg fun _ _ => norm_nonneg _

/-- The partition function converges absolutely if the activities are absolutely summable. -/
theorem summable_familyWeight (h : Summable fun q => ‖G.activity q‖) :
    Summable fun E => ‖G.familyWeight E‖ :=
  (summable_finsetProd_of_summable_nonneg (fun _ => norm_nonneg _) h).of_nonneg_of_le
    (fun _ => norm_nonneg _) G.norm_familyWeight_le

/-- The terms of the families of polymers of a finite set `Λ` add up to upstream's polymer sum
`Ξ_Λ = Σ_{𝔈 ⊆ Λ} Π_{𝒢 ∈ 𝔈} c_𝒢` (`CoreLean.Cluster.Xi`). -/
lemma sum_powerset_familyWeight (Λ : Finset Q) :
    ∑ E ∈ Λ.powerset, G.familyWeight E = Cluster.Xi G.Incompatible Λ G.activity := by
  classical
  rw [Cluster.Xi, sum_filter]
  refine sum_congr rfl fun E _ => ?_
  by_cases h : Cluster.Compat G.Incompatible E
  · simp [G.familyWeight_of_compat h, h]
  · simp [G.familyWeight_of_not_compat h, h]

/-- **The partition function of finitely many polymers** is upstream's polymer sum
`CoreLean.Cluster.Xi` over all the polymers. -/
theorem partitionFunction_eq_xi [Fintype Q] :
    G.partitionFunction = Cluster.Xi G.Incompatible univ G.activity := by
  rw [partitionFunction, tsum_fintype, ← sum_powerset_familyWeight, powerset_univ]

/-- **Exhaustion by finite sub-gases**: if the activities are absolutely summable, the polymer sums
`Ξ_Λ` of the finite sets `Λ` of polymers tend to the partition function. -/
theorem tendsto_xi_partitionFunction (h : Summable fun q => ‖G.activity q‖) :
    Tendsto (fun Λ : Finset Q => Cluster.Xi G.Incompatible Λ G.activity) atTop
      (𝓝 G.partitionFunction) := by
  have hs := (G.summable_familyWeight h).of_norm.hasSum
  refine (hs.comp tendsto_finset_powerset_atTop_atTop).congr fun Λ => ?_
  exact G.sum_powerset_familyWeight Λ

/-- The terms of the sub-gas of a set of polymers are those of the gas. -/
lemma familyWeight_comap_subtype {p : Q → Prop} (E : Finset (Subtype p)) :
    (G.comap Subtype.val).familyWeight E =
      G.familyWeight (E.map (Function.Embedding.subtype p)) := by
  have hc : Cluster.Compat (G.comap Subtype.val).Incompatible E ↔
      Cluster.Compat G.Incompatible (E.map (Function.Embedding.subtype p)) := by
    constructor
    · intro h x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
      exact h x' hx' y' hy' fun e => hxy (congrArg _ e)
    · intro h x hx y hy hxy
      exact h _ (mem_map_of_mem _ hx) _ (mem_map_of_mem _ hy) fun e => hxy (Subtype.ext e)
  by_cases h : Cluster.Compat (G.comap Subtype.val).Incompatible E
  · rw [familyWeight_of_compat _ h, G.familyWeight_of_compat (hc.1 h), prod_map]
    rfl
  · rw [familyWeight_of_not_compat _ h, G.familyWeight_of_not_compat (mt hc.2 h)]

/-- **The partition function of a finite sub-gas** is upstream's polymer sum `Ξ_Λ`. -/
theorem partitionFunction_comap_subtype (Λ : Finset Q) :
    (G.comap ((↑) : Λ → Q)).partitionFunction = Cluster.Xi G.Incompatible Λ G.activity := by
  classical
  rw [partitionFunction, tsum_fintype, ← sum_powerset_familyWeight]
  refine sum_nbij' (fun E => E.map (Function.Embedding.subtype _)) (fun E => E.subtype (· ∈ Λ))
    (fun E _ => ?_) (fun _ _ => mem_univ _) (fun E _ => ?_)
    (fun E hE => subtype_map_of_mem fun _ hq => mem_powerset.1 hE hq)
    (fun E _ => G.familyWeight_comap_subtype E)
  · refine mem_powerset.2 fun q hq => ?_
    obtain ⟨x, -, rfl⟩ := mem_map.1 hq
    exact x.2
  · refine map_injective (Function.Embedding.subtype _) (subtype_map_of_mem fun q hq => ?_)
    obtain ⟨x, -, rfl⟩ := mem_map.1 hq
    exact x.2

/-! ### The gas compatible with a family -/

/-- The terms of the gas compatible with `D` are those of the gas on the families of polymers which
are compatible with every polymer of `D`, and `0` on the other families. -/
lemma familyWeight_compatibleWith (D : Set Q) (E : Finset Q) :
    (G.compatibleWith D).familyWeight E =
      {E : Finset Q | ∀ q ∈ E, ∀ d ∈ D, ¬G.Incompatible q d}.indicator G.familyWeight E := by
  by_cases h : Cluster.Compat G.Incompatible E
  · rw [familyWeight_of_compat (G.compatibleWith D) h]
    by_cases hD : ∀ q ∈ E, ∀ d ∈ D, ¬G.Incompatible q d
    · rw [Set.indicator_of_mem (s := {E : Finset Q | ∀ q ∈ E, ∀ d ∈ D, ¬G.Incompatible q d}) hD,
        G.familyWeight_of_compat h]
      exact prod_congr rfl fun q hq => Set.indicator_of_mem (hD q hq) _
    · rw [Set.indicator_of_notMem (s := {E : Finset Q | ∀ q ∈ E, ∀ d ∈ D, ¬G.Incompatible q d}) hD]
      push Not at hD
      obtain ⟨q, hq, d, hd, hqd⟩ := hD
      exact prod_eq_zero hq (Set.indicator_of_notMem (by simpa using ⟨d, hd, hqd⟩) _)
  · rw [familyWeight_of_not_compat (G.compatibleWith D) h]
    exact (Set.indicator_apply_eq_zero.2 fun _ => G.familyWeight_of_not_compat h).symm

/-- **The partition function of the gas compatible with `D`** ([WL] `eq:reference-partition`):
`S^{∘,[D]} = Σ_{𝔈 ⊥ D} Π_{𝒢 ∈ 𝔈} c_𝒢`, the sum over the families `𝔈` of pairwise compatible
polymers each of which is compatible with every polymer of `D`. For a family `D` these are the
families `𝔈` with `D ∪ 𝔈` a family and `D ∩ 𝔈 = ∅`, as in [WL]
(`HardCoreGas.partitionFunction_compatibleWith_of_compat`). -/
theorem partitionFunction_compatibleWith (D : Set Q) :
    (G.compatibleWith D).partitionFunction = ∑' E : Finset Q,
      {E : Finset Q | Cluster.Compat G.Incompatible E ∧
        ∀ q ∈ E, ∀ d ∈ D, ¬G.Incompatible q d}.indicator (fun E => ∏ q ∈ E, G.activity q) E := by
  have hw : G.familyWeight = {E : Finset Q | Cluster.Compat G.Incompatible E}.indicator
      fun E => ∏ q ∈ E, G.activity q := rfl
  refine tsum_congr fun E => ?_
  rw [familyWeight_compatibleWith, hw, Set.indicator_indicator, Set.inter_comm]
  rfl

/-- **The gas compatible with `D` is the sub-gas of the polymers compatible with `D`**: both have
the partition function `S^{∘,[D]}` of [WL] `eq:reference-partition`. -/
theorem partitionFunction_compatibleWith_eq_comap (D : Set Q) :
    (G.compatibleWith D).partitionFunction =
      (G.comap ((↑) : {q // ∀ d ∈ D, ¬G.Incompatible q d} → Q)).partitionFunction := by
  classical
  set p : Q → Prop := fun q => ∀ d ∈ D, ¬G.Incompatible q d
  rw [partitionFunction, partitionFunction,
    ← (map_injective (Function.Embedding.subtype p)).tsum_eq fun E hE => ?_]
  · refine tsum_congr fun E => ?_
    rw [familyWeight_comap_subtype, familyWeight_compatibleWith, Set.indicator_of_mem]
    intro q hq
    obtain ⟨x, -, rfl⟩ := mem_map.1 hq
    exact x.2
  · have hp : ∀ q ∈ E, p q := by
      by_contra h
      exact hE (by rw [familyWeight_compatibleWith, Set.indicator_of_notMem h])
    exact ⟨E.subtype p, subtype_map_of_mem hp⟩

/-- For a family `D`, the families `𝔈` with `D ∪ 𝔈` a family and `D ∩ 𝔈 = ∅` are the families
whose polymers are compatible with every polymer of `D`. -/
lemma compat_union_and_disjoint_iff [DecidableEq Q] {D E : Finset Q}
    (hD : Cluster.Compat G.Incompatible D) :
    Cluster.Compat G.Incompatible (D ∪ E) ∧ Disjoint D E ↔
      Cluster.Compat G.Incompatible E ∧ ∀ q ∈ E, ∀ d ∈ D, ¬G.Incompatible q d := by
  simp only [Cluster.compat_iff_pairwise, coe_union] at hD ⊢
  rw [Set.pairwise_union]
  constructor
  · rintro ⟨⟨-, hE, hDE⟩, hdisj⟩
    exact ⟨hE, fun q hq d hd => (hDE d hd q hq fun h => disjoint_left.1 hdisj hd (h ▸ hq)).2⟩
  · rintro ⟨hE, hDE⟩
    exact ⟨⟨hD, hE, fun d hd q hq _ =>
      ⟨fun hdq => hDE q hq d hd (G.incompatible_symm _ _ hdq), hDE q hq d hd⟩⟩,
      disjoint_left.2 fun d hd hdE => hDE d hdE d hd (G.incompatible_refl d)⟩

/-- **`S^{∘,[D]}` for a family `D`**, in the form of [WL] `eq:reference-partition`: the sum of
`Π_{𝒢 ∈ 𝔈} c_𝒢` over the families `𝔈` such that `D ∪ 𝔈` is a family and `D ∩ 𝔈 = ∅`. -/
theorem partitionFunction_compatibleWith_of_compat [DecidableEq Q] {D : Finset Q}
    (hD : Cluster.Compat G.Incompatible D) :
    (G.compatibleWith D).partitionFunction = ∑' E : Finset Q,
      {E : Finset Q | Cluster.Compat G.Incompatible (D ∪ E) ∧ Disjoint D E}.indicator
        (fun E => ∏ q ∈ E, G.activity q) E := by
  simp only [partitionFunction_compatibleWith, mem_coe, G.compat_union_and_disjoint_iff hD]

/-! ### The condition of Kotecký and Preiss -/

/-- **The condition of Kotecký and Preiss** (Core `eq:kotecky-preiss`, [FV, (5.24)]): for weights
`w` and `a` on the polymers, `Σ_{𝒢' ≁ 𝒢} w(𝒢') e^{a(𝒢')} ≤ a(𝒢)` for every polymer `𝒢`, the series
over the polymers incompatible with `𝒢` being convergent. It does not involve the activities;
it is used with `|c| ≤ w`. -/
def KP (w a : Q → ℝ) : Prop :=
  ∀ q, Summable (fun q' : {q' // G.Incompatible q' q} => w q' * Real.exp (a q')) ∧
    ∑' q' : {q' // G.Incompatible q' q}, w q' * Real.exp (a q') ≤ a q

namespace KP

variable {G} {w a : Q → ℝ}

/-- The condition of Kotecký and Preiss on a finite set of polymers incompatible with `𝒢`. -/
theorem sum_le (h : G.KP w a) (hw : ∀ q, 0 ≤ w q) (q : Q) {S : Finset Q}
    (hS : ∀ q' ∈ S, G.Incompatible q' q) : ∑ q' ∈ S, w q' * Real.exp (a q') ≤ a q :=
  ((h q).1.sum_le_tsum_subtype (s := {q' | G.Incompatible q' q}) S hS fun q' _ =>
    mul_nonneg (hw q') (Real.exp_pos _).le).trans (h q).2

/-- Under the condition of Kotecký and Preiss with `w ≥ 0`, `a ≥ 0` (since `𝒢 ≁ 𝒢`). -/
theorem nonneg (h : G.KP w a) (hw : ∀ q, 0 ≤ w q) (q : Q) : 0 ≤ a q := by
  have := h.sum_le hw q (S := {q}) (by simpa using G.incompatible_refl q)
  rw [sum_singleton] at this
  exact (mul_nonneg (hw q) (Real.exp_pos _).le).trans this

/-- The condition of Kotecký and Preiss persists for smaller nonnegative weights `w`. -/
theorem mono {w' : Q → ℝ} (h : G.KP w a) (hw' : ∀ q, 0 ≤ w' q) (hww : ∀ q, w' q ≤ w q) :
    G.KP w' a := fun q => by
  have hle : ∀ q' : {q' // G.Incompatible q' q},
      w' q' * Real.exp (a q') ≤ w q' * Real.exp (a q') :=
    fun q' => mul_le_mul_of_nonneg_right (hww q') (Real.exp_pos _).le
  have hs : Summable fun q' : {q' // G.Incompatible q' q} => w' q' * Real.exp (a q') :=
    (h q).1.of_nonneg_of_le (fun q' => mul_nonneg (hw' q') (Real.exp_pos _).le) hle
  exact ⟨hs, (hs.tsum_le_tsum hle (h q).1).trans (h q).2⟩

/-- **The condition of Kotecký and Preiss on a sub-gas**: it passes to the gas pulled back along an
injective map of the polymers. -/
theorem comap (h : G.KP w a) (hw : ∀ q, 0 ≤ w q) {f : Q' → Q} (hf : Function.Injective f) :
    (G.comap f).KP (fun q => w (f q)) (fun q => a (f q)) := fun q => by
  set g : {q' // G.Incompatible q' (f q)} → ℝ := fun q' => w q' * Real.exp (a q')
  let i : {q' // (G.comap f).Incompatible q' q} → {q' // G.Incompatible q' (f q)} :=
    fun q' => ⟨f q', q'.2⟩
  have hi : Function.Injective i := fun x y hxy =>
    Subtype.ext (hf (congrArg Subtype.val hxy))
  have hs : Summable g := (h (f q)).1
  have h0 : ∀ q', 0 ≤ g q' := fun q' => mul_nonneg (hw q') (Real.exp_pos _).le
  have hle : ∑' q', g (i q') ≤ ∑' q', g q' := by
    rw [← tsum_range g hi]
    exact Summable.tsum_subtype_le g (Set.range i) h0 hs
  have hs' : Summable (g ∘ i) := hs.comp_injective hi
  exact ⟨hs', hle.trans (h (f q)).2⟩

/-- **The condition of Kotecký and Preiss of a gas on the graph of its incompatibility**: with
`w ≥ 0` it is the condition `SimpleGraph.IsKP` on the graph whose adjacency is the incompatibility
of distinct polymers, which the tree bound uses
(`SimpleGraph.tsum_prod_erase_le_exp_of_tree_condition`). -/
theorem isKP_fromRel (h : G.KP w a) (hw : ∀ q, 0 ≤ w q) :
    (SimpleGraph.fromRel G.Incompatible).IsKP w a :=
  SimpleGraph.isKP_fromRel fun q _ hs ↦ h.sum_le hw q hs

end KP

/-- The condition of Kotecký and Preiss depends only on the incompatibility. -/
@[simp] lemma kp_withActivity (c : Q → ℂ) {w a : Q → ℝ} :
    (G.withActivity c).KP w a ↔ G.KP w a :=
  Iff.rfl

/-- **The condition of Kotecký and Preiss for finitely many polymers** is upstream's
`CoreLean.Cluster.KP` on all the polymers. -/
theorem kp_iff_clusterKP [Fintype Q] {w a : Q → ℝ} :
    G.KP w a ↔ Cluster.KP G.Incompatible univ w a := by
  classical
  refine ⟨fun h q _ => ?_, fun h q => ⟨.of_finite, ?_⟩⟩
  · exact ((sum_subtype _ (fun _ => by simp) _).trans (tsum_fintype _).symm).trans_le (h q).2
  · exact (tsum_fintype _).trans_le ((sum_subtype _ (fun _ => by simp) _).symm.trans_le
      (h q (mem_univ q)))

variable {G} in
/-- **The condition of Kotecký and Preiss for finitely many polymers**, in upstream's form
`CoreLean.Cluster.KP`. -/
theorem KP.clusterKP [Fintype Q] {w a : Q → ℝ} (h : G.KP w a) :
    Cluster.KP G.Incompatible univ w a :=
  G.kp_iff_clusterKP.1 h

end HardCoreGas

end CoreLean.WilsonLoop
