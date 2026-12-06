import CoreLean.ClusterDobrushin
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Order.Filter.AtTopBot.Finset
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Order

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
  `S^{∘,[D]} = Σ_{𝔈 ⊥ D} Π_{𝒢 ∈ 𝔈} c_𝒢`.
* `HardCoreGas.KP.sum_le`, `HardCoreGas.KP.nonneg`, `HardCoreGas.KP.comap`,
  `HardCoreGas.KP.clusterKP`: the condition of Kotecký and Preiss on finite sets of polymers, on
  sub-gases, and in upstream's form `CoreLean.Cluster.KP` for finitely many polymers.

## Implementation notes

* **Activities in `ℂ`.** The activities `c_𝒢` of [WL] are the flat values of insertions, complex
  numbers. Real activities are a special case.
* **Finite families.** A family of pairwise compatible polymers is a `Finset`: a family with a
  repeated polymer is not compatible, since `𝒢 ≁ 𝒢`.
* **Relation to the polymer expansion of the Core (not yet proved).** For the polymers of a grid
  of cubes with upstream's incompatibility `CoreLean.PolymerGrid.incP`, the partition function
  should be our `CoreLean.WilsonLoop.Cubes.polymerSum` (by `HardCoreGas.partitionFunction_eq_xi`,
  both are `CoreLean.Cluster.Xi`), and the terms `Cubes.polymerLog P H X` (upstream's
  `CoreLean.TreeGraph.EX`), which group the logarithm by the union `X` of the polymers, should
  add up to the cluster sum `Σ_Γ Φ(Γ)` of `CoreLean.WilsonLoop.Cluster.Expansion`. Neither
  statement is proved yet.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
  `eq:reference-partition`.
* [FV] S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Chapter 5.
* Core, `eq:kotecky-preiss`.
-/

open Finset Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **A hard-core gas** ([WL] `sec:reference-gas`): polymers of a type `Q` (the groups of a step),
a reflexive and symmetric relation of incompatibility `𝒢 ≁ 𝒢'` (the hard core), and complex
activities `c_𝒢`. -/
structure HardCoreGas (Q : Type*) where
  /-- The incompatibility `𝒢 ≁ 𝒢'`; two polymers interact only through it. -/
  Incompatible : Q → Q → Prop
  incompatible_refl : ∀ q, Incompatible q q
  incompatible_symm : ∀ q q', Incompatible q q' → Incompatible q' q
  /-- The activities `c_𝒢`. -/
  activity : Q → ℂ

namespace HardCoreGas

variable {Q Q' : Type*} (G : HardCoreGas Q)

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

/-- **The gas compatible with a family `D`** ([WL] `eq:reference-partition`): the polymers which
are compatible with every polymer of `D` keep their activities, the others get the activity `0`.
Its partition function is `S^{∘,[D]}` (`HardCoreGas.partitionFunction_compatibleWith`). -/
def compatibleWith (D : Set Q) : HardCoreGas Q :=
  G.withActivity ({q | ∀ d ∈ D, ¬G.Incompatible q d}.indicator G.activity)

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

/-- **The partition function of the gas compatible with `D`** ([WL] `eq:reference-partition`):
`S^{∘,[D]} = Σ_{𝔈 ⊥ D} Π_{𝒢 ∈ 𝔈} c_𝒢`, the sum over the families `𝔈` of pairwise compatible
polymers each of which is compatible with every polymer of `D` (for a family `D`, the families
`𝔈` with `D ∪ 𝔈` a family and `D ∩ 𝔈 = ∅`). -/
theorem partitionFunction_compatibleWith (D : Set Q) :
    (G.compatibleWith D).partitionFunction = ∑' E : Finset Q,
      {E : Finset Q | Cluster.Compat G.Incompatible E ∧
        ∀ q ∈ E, ∀ d ∈ D, ¬G.Incompatible q d}.indicator (fun E => ∏ q ∈ E, G.activity q) E := by
  set S := {E : Finset Q | Cluster.Compat G.Incompatible E ∧ ∀ q ∈ E, ∀ d ∈ D,
    ¬G.Incompatible q d}
  refine tsum_congr fun E => ?_
  by_cases h : Cluster.Compat G.Incompatible E
  · rw [familyWeight_of_compat (G.compatibleWith D) h]
    by_cases hD : ∀ q ∈ E, ∀ d ∈ D, ¬G.Incompatible q d
    · rw [Set.indicator_of_mem (show E ∈ S from ⟨h, hD⟩)]
      exact prod_congr rfl fun q hq => Set.indicator_of_mem (hD q hq) _
    · rw [Set.indicator_of_notMem fun h' : E ∈ S => hD h'.2]
      push Not at hD
      obtain ⟨q, hq, d, hd, hqd⟩ := hD
      exact prod_eq_zero hq (Set.indicator_of_notMem (by simpa using ⟨d, hd, hqd⟩) _)
  · rw [familyWeight_of_not_compat (G.compatibleWith D) h,
      Set.indicator_of_notMem fun h' : E ∈ S => h h'.1]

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

/-- **The condition of Kotecký and Preiss for finitely many polymers**, in upstream's form
`CoreLean.Cluster.KP`. -/
theorem clusterKP [Fintype Q] (h : G.KP w a) (hw : ∀ q, 0 ≤ w q) :
    Cluster.KP G.Incompatible univ w a := by
  classical
  exact fun q _ => h.sum_le hw q fun _ hq' => (mem_filter.1 hq').2

end KP

end HardCoreGas

end CoreLean.WilsonLoop
