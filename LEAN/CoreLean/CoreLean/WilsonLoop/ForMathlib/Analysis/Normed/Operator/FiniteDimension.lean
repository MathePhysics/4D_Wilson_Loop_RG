module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Asymptotics
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.Trace

/-!
# Linear maps between finite-dimensional normed spaces, asymptotically

A linear map between finite-dimensional normed spaces is continuous
(`LinearMap.toContinuousLinearMap`), so families of linear maps can be bounded in operator norm.
This file gives the compatibility of `LinearMap.toContinuousLinearMap` with composition, and the
asymptotic bounds of composites and traces of families of operators:

* `LinearMap.toContinuousLinearMap_comp`: the continuous linear map of a composite is the
  composite of the continuous linear maps.
* `LinearMap.norm_toCLM_comp_le` multiplies bounds on the two factors.
* `Asymptotics.IsBigO.clm_comp`: if `f = O(u)` and `g = O(v)` then `f ∘L g = O(u v)`.
* `Asymptotics.IsBigO.toContinuousLinearMap_comp`: the same for linear maps between
  finite-dimensional spaces, in operator norm.
* `LinearMap.isBigO_trace`: the trace of a family of endomorphisms is `O` of its operator norm.
* `LinearMap.norm_toContinuousLinearMap_smul_one_le`: `‖c • 1‖ ≤ ‖c‖`.
* `Continuous.toContinuousLinearMap`, `continuous_iff_continuous_toContinuousLinearMap`: a family
  of linear maps continuous for a module topology is continuous in operator norm, and conversely
  between finite-dimensional spaces.
* `Continuous.isBigO_toContinuousLinearMap_one`: such a family is `O(1)` in operator norm on
  bounded arguments.
* `Continuous.isBigO_one_of_mapsTo`: a continuous function is `O(1)` on a set mapped into a
  compact set; `Continuous.isBigO_one_comp`: on a proper space, a continuous function of an
  `O(1)` function is `O(1)`.

Mathlib candidates, for `Mathlib/Topology/Algebra/Module/FiniteDimension.lean`,
`Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean` and
`Mathlib/Analysis/Asymptotics/Lemmas.lean`.
-/

@[expose] public section

open Asymptotics Filter Set

/-- **A continuous function is bounded on a set mapped into a compact set**: if `g` maps `s` into
the compact set `K`, then `f ∘ g = O(1)` along `𝓟 s`. -/
theorem Continuous.isBigO_one_of_mapsTo {α X F : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup F] {f : X → F} (hf : Continuous f) {g : α → X} {s : Set α}
    {K : Set X} (hK : IsCompact K) (hg : MapsTo g s K) :
    (fun y ↦ f (g y)) =O[𝓟 s] fun _ ↦ (1 : ℝ) :=
  (hf.continuousOn.isBigO_principal hK (by norm_num)).comp_tendsto
    (tendsto_principal_principal.2 hg)

/-- **A continuous function of a bounded function is bounded**: on a proper space, if `g = O(1)`
along `l`, then `f ∘ g = O(1)`, `g` staying in a closed ball, which is compact. -/
theorem Continuous.isBigO_one_comp {α X F : Type*} [SeminormedAddCommGroup X] [ProperSpace X]
    [SeminormedAddCommGroup F] {f : X → F} (hf : Continuous f) {g : α → X} {l : Filter α}
    (hg : g =O[l] fun _ ↦ (1 : ℝ)) : (fun y ↦ f (g y)) =O[l] fun _ ↦ (1 : ℝ) := by
  obtain ⟨c, hc⟩ := hg.bound
  refine (hf.continuousOn.isBigO_principal (isCompact_closedBall (0 : X) c)
    (by norm_num)).comp_tendsto (tendsto_principal.2 (hc.mono fun y hy ↦ ?_))
  simpa using hy

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*}

section CLM

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Composites of families of continuous linear maps**: if `f = O(u)` and `g = O(v)` along `l`,
then `f ∘L g = O(u v)` (`isBoundedBilinearMap_comp`). -/
theorem Asymptotics.IsBigO.clm_comp {α R S : Type*} [SeminormedAddCommGroup R]
    [SeminormedAddCommGroup S] {l : Filter α} {f : α → F →L[𝕜] G} {g : α → E →L[𝕜] F} {u : α → R}
    {v : α → S} (hf : f =O[l] u) (hg : g =O[l] v) :
    (fun x ↦ (f x).comp (g x)) =O[l] fun x ↦ ‖u x‖ * ‖v x‖ := by
  have h := (isBoundedBilinearMap_comp (𝕜 := 𝕜) (E := E) (F := F) (G := G)).isBigO_comp
    (g := f) (h := g) (l := l)
  exact h.trans (hf.norm_norm.mul hg.norm_norm)

end CLM

section FiniteDimensional

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace 𝕜]

/-- The continuous linear map of a composite is the composite of the continuous linear maps. -/
@[simp]
theorem LinearMap.toContinuousLinearMap_comp [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (f : F →ₗ[𝕜] G) (g : E →ₗ[𝕜] F) :
    LinearMap.toContinuousLinearMap (f ∘ₗ g) =
      (LinearMap.toContinuousLinearMap f).comp (LinearMap.toContinuousLinearMap g) :=
  rfl

/-- Multiply bounds on the operator norms of two linear maps. -/
theorem LinearMap.norm_toCLM_comp_le [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {S : F →ₗ[𝕜] G} {T : E →ₗ[𝕜] F} {a b : ℝ} (hS : ‖LinearMap.toContinuousLinearMap S‖ ≤ a)
    (hT : ‖LinearMap.toContinuousLinearMap T‖ ≤ b) :
    ‖LinearMap.toContinuousLinearMap (S ∘ₗ T)‖ ≤ a * b := by
  rw [LinearMap.toContinuousLinearMap_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hS hT (norm_nonneg _) ((norm_nonneg _).trans hS))

/-- **Composites of families of linear maps between finite-dimensional spaces**, in operator
norm: if `f = O(u)` and `g = O(v)` along `l`, then `f ∘ₗ g = O(u v)`
(`Asymptotics.IsBigO.clm_comp`). -/
theorem Asymptotics.IsBigO.toContinuousLinearMap_comp [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] {α : Type*} {l : Filter α} {f : α → F →ₗ[𝕜] G} {g : α → E →ₗ[𝕜] F}
    {u v : α → ℝ} (hf : (fun x ↦ LinearMap.toContinuousLinearMap (f x)) =O[l] u)
    (hg : (fun x ↦ LinearMap.toContinuousLinearMap (g x)) =O[l] v) :
    (fun x ↦ LinearMap.toContinuousLinearMap (f x ∘ₗ g x)) =O[l] fun x ↦ u x * v x := by
  simpa only [LinearMap.toContinuousLinearMap_comp, ← norm_mul, isBigO_norm_right] using
    hf.clm_comp hg

/-- **The trace of a family of endomorphisms is `O` of its operator norm**: the trace is a linear
form on the finite-dimensional space of the operators, hence continuous. -/
theorem LinearMap.isBigO_trace [FiniteDimensional 𝕜 E] {α : Type*} (l : Filter α)
    (f : α → E →ₗ[𝕜] E) :
    (fun x ↦ LinearMap.trace 𝕜 E (f x)) =O[l] fun x ↦ LinearMap.toContinuousLinearMap (f x) := by
  set τ : (E →L[𝕜] E) →ₗ[𝕜] 𝕜 :=
    LinearMap.trace 𝕜 E ∘ₗ (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F' := E)).symm
  simpa [τ] using (LinearMap.toContinuousLinearMap τ).isBigO_comp
    (fun x ↦ LinearMap.toContinuousLinearMap (f x)) l

/-- The operator norm of a multiple of the identity is at most the norm of the scalar. -/
theorem LinearMap.norm_toContinuousLinearMap_smul_one_le [FiniteDimensional 𝕜 E] (c : 𝕜) :
    ‖LinearMap.toContinuousLinearMap (c • (1 : Module.End 𝕜 E))‖ ≤ ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun v ↦ by simp [norm_smul]

/-- **A family of linear maps continuous for the module topology is continuous in operator
norm**: on the linear maps from a finite-dimensional space, `LinearMap.toContinuousLinearMap` is
linear, hence continuous for the module topology. -/
theorem Continuous.toContinuousLinearMap [FiniteDimensional 𝕜 E] {X : Type*} [TopologicalSpace X]
    [TopologicalSpace (E →ₗ[𝕜] F)] [IsModuleTopology 𝕜 (E →ₗ[𝕜] F)] {f : X → E →ₗ[𝕜] F}
    (hf : Continuous f) : Continuous fun x ↦ LinearMap.toContinuousLinearMap (f x) :=
  (IsModuleTopology.continuous_of_linearMap
    (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F' := F)).toLinearMap).comp hf

/-- **Between finite-dimensional spaces, continuity for a module topology is continuity in
operator norm**: `LinearMap.toContinuousLinearMap` is a linear equivalence between
finite-dimensional spaces, continuous both ways (`Continuous.toContinuousLinearMap`,
`isModuleTopologyOfFiniteDimensional`). -/
theorem continuous_iff_continuous_toContinuousLinearMap [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] {X : Type*} [TopologicalSpace X] [TopologicalSpace (E →ₗ[𝕜] F)]
    [IsModuleTopology 𝕜 (E →ₗ[𝕜] F)] {f : X → E →ₗ[𝕜] F} :
    Continuous f ↔ Continuous fun x ↦ LinearMap.toContinuousLinearMap (f x) := by
  refine ⟨Continuous.toContinuousLinearMap, fun h ↦ ?_⟩
  have := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := E →L[𝕜] F)
  have := IsModuleTopology.toContinuousAdd 𝕜 (E →ₗ[𝕜] F)
  exact (IsModuleTopology.continuous_of_linearMap
    (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F' := F)).symm.toLinearMap).comp h

/-- **A family of linear maps continuous for the module topology is bounded on bounded
arguments**: on a proper space, if `g = O(1)` along `l`, then `f ∘ g = O(1)` in operator norm
(`Continuous.toContinuousLinearMap`, `Continuous.isBigO_one_comp`). -/
theorem Continuous.isBigO_toContinuousLinearMap_one [FiniteDimensional 𝕜 E] {X : Type*}
    [SeminormedAddCommGroup X] [ProperSpace X] [TopologicalSpace (E →ₗ[𝕜] F)]
    [IsModuleTopology 𝕜 (E →ₗ[𝕜] F)] {f : X → E →ₗ[𝕜] F} (hf : Continuous f) {α : Type*}
    {l : Filter α} {g : α → X} (hg : g =O[l] fun _ ↦ (1 : ℝ)) :
    (fun y ↦ LinearMap.toContinuousLinearMap (f (g y))) =O[l] fun _ ↦ (1 : ℝ) :=
  hf.toContinuousLinearMap.isBigO_one_comp hg

end FiniteDimensional
