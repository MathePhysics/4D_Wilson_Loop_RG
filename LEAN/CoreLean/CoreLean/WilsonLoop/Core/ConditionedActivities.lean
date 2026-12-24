module

public import CoreLean.WilsonLoop.Core.ConditionedTerm
public import CoreLean.WilsonLoop.Core.FluctuationActivities
public import CoreLean.WilsonLoop.Core.LinearSize
public import CoreLean.WilsonLoop.Core.ParameterCoefficient

@[expose] public section

/-!
# The activities of a fluctuation integral — `def:fluctuation-activities`(iv),(v)

The activities of the fluctuation integral of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:cluster-expansion`) are formed in five operations (`def:fluctuation-activities`).  The first
two, `𝖬_𝐃` and `𝖥(Z₀; A)`, act on the integrand (`Core/FluctuationActivities.lean`); the conditioned
term `𝖦` and the integral `f = ∫ 𝖦 dμ₀` at one point are `ConditioningOperators.condTerm` and
`ConditioningOperators.condIntegral` (`Core/ConditionedTerm.lean`).  This file forms

* (iv) **the terms `f(Z₀; s)`**, for every union `Z₀` of cubes of the finer grid `g` (the Core's
  `π_n`), with the bonds `S₀ = K.bondsIn Z₀` and operators `O Z₀ s` given as a function of `Z₀`
  and of the parameters `s` of the cubes of the coarser grid `G` (`π_{n+1}`);
* (v) **the activities**: `𝖧(Z, Z₀) = f_σ` (`eq:parameter-expansion`) for the cubes `σ` of
  `Z \ Z'₀`, and `𝖧(Z) = Σ_{Z₀} 𝖧(Z, Z₀)`, over the `Z₀` with `Z'₀ ⊆ Z` such that every connected
  component of `Z` contains a connected component of `Z'₀`.

## Main definitions

* `paramIntegral`, `FluctuationData.paramTerm`: `f(Z₀; s)` for any integrand, and for `𝖥(Z₀; ·)`.
* `IsCentreIndependent`: the operators do not read the parameters of the cubes of `Z'₀`.
* `Cubes.ComponentsMeet`: every connected component of `Z` contains one of `Y`.
* `activityTerm`, `IsActivityPair`, `activityPairs`, `activity`: `𝖧(Z, Z₀)`, the pairs of (v),
  the unions `Z₀` of the pairs of `Z`, and `𝖧(Z)`.

## Main statements

* `Cubes.componentsMeet_iff`: for `Y ⊆ Z`, every component of `Z` contains one of `Y` iff every
  cube of `Z` is joined to a cube of `Y` inside `Z`.
* `Cubes.exists_disjoint_component_of_not_componentsMeet`: otherwise, for `Z = Y ∪ σ`, a cube of
  `σ` has its component disjoint from `Y`.
* `paramIntegral_congr_of_isCentreIndependent`: for centre-independent operators, `f(Z₀; s)` reads
  `s` outside `Z'₀` only.
* The API of the activity: `activity_congr`, `activity_eq_zero`, `activity_induction`,
  `norm_activity_le`, stated on the pairs `(Z, Z₀)`; `activity_congr_of_eqOn`,
  `activity_congr_of_eventuallyEq`, `activity_congr_of_eqOn_of_isOpen`: the activity reads the
  families on the boxes only (`lem:parameter-expansion`).
* `activity_comp_comm`: `𝖧(Z)` commutes with continuous linear maps, `𝖧[L ∘ f](Z) = L 𝖧[f](Z)`,
  for functions `f(Z₀; ·)` analytic on the boxes of the parameters; `paramIntegral_comp_comm`,
  `FluctuationData.paramTerm_compContinuousMultilinearMap` for `f(Z₀; s)`.

## Implementation notes

* **The parameters** are indexed by all the cubes of `G`, `s : G.Idx → ℂ`; the Core's
  `s ∈ ℂ^{σ₀}` lives on the cubes outside `Z'₀`, and its operators have no parameters on the cubes
  of `Z'₀` (the remark after `lem:walk-expansion-parameters`).  The coefficient `f_σ` is
  `ParamExp.coeff σ f 0`, which puts the parameters of `Z'₀` at `0`; it is the Core's `f_σ` for
  operators which do not read them, `IsCentreIndependent`, which the instance from the walk
  families has to prove and the statements of `lem:fluctuation-identity` assume.
* **The integrands.**  `f` is formed for any integrand `Φ` of the fields (`paramIntegral`), read
  at the fields on `S₀` extended by zero; the Core's `f(Z₀; s)` is the case `Φ = 𝖥(Z₀; ·)`
  (`FluctuationData.paramTerm`), its `f_{𝐃,P}` and `f_{𝐃,P,𝔠}` (`lem:activity-term`) the cases of
  the term of one pair and of a factor `𝔠`.  The activities are formed from any family `f(Z₀; ·)`.
* **A mean** `ã = μ + i μ'` on `S` (`def:data-mean`(ii)) is given by the pair `(μ, μ')` of its real
  and imaginary parts; `ã = 0` is the Core's `f(Z₀; s)`.

## References

* Core, `def:fluctuation-activities`(iv),(v), `def:localisation`(i),(iii), `def:data-mean`(ii),
  `lem:parameter-expansion`, `eq:parameter-expansion`.
-/

open MeasureTheory ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The terms `f(Z₀; s)` -/

section ParamTerm

variable {T F W Q Q' : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {ι 𝔊 : Type*} [DecidableEq Q]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- **`f(Z₀; s)` for an integrand `Φ`** (Core, `def:fluctuation-activities`(iv), with a mean,
`def:data-mean`(ii)): the integral `∫ 𝖦(Z₀; X)(s) dμ₀(X)` formed with the operators `O Z₀ s` (for
every union `Z₀` of cubes and parameters `s` of the cubes of the coarser grid, the operators of
`def:fluctuation-activities`(iii) with the centre `Z'₀` of `Z₀`), the bonds `S₀ = K.bondsIn Z₀`,
the mean `ã = μ + iμ'` on `S` given as `(μ, μ')` and restricted to `S₀`, and the integrand `Φ` of
the fields on `S`, read at the fields on `S₀` extended by zero. -/
def paramIntegral (K : FluctuationGeometry T ι 𝔊 Q) (c : FibrePairing F W)
    (O : Finset Q → (Q' → ℂ) → ConditioningOperators T W) (a : (T → F) × (T → F))
    (Z₀ : Finset Q) (Φ : (T → F) → E') (s : Q' → ℂ) : E' :=
  (O Z₀ s).condIntegral c (K.bondsIn Z₀)
    (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict a)
    fun A ↦ Φ (extendByZero ℝ F (↑) A)

theorem paramIntegral_def (K : FluctuationGeometry T ι 𝔊 Q) (c : FibrePairing F W)
    (O : Finset Q → (Q' → ℂ) → ConditioningOperators T W) (a : (T → F) × (T → F))
    (Z₀ : Finset Q) (Φ : (T → F) → E') (s : Q' → ℂ) :
    paramIntegral K c O a Z₀ Φ s =
      (O Z₀ s).condIntegral c (K.bondsIn Z₀)
        (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict a)
        fun A ↦ Φ (extendByZero ℝ F (↑) A) :=
  rfl

/-- **`f(Z₀; s)` commutes with continuous linear maps of the integrand**
(`def:fluctuation-activities`(iv); used in `lem:fluctuation-identity`(iii)):
`f[L ∘ Φ](Z₀; s) = L f[Φ](Z₀; s)` where the integrals of `f[Φ](Z₀; s)` converge. -/
theorem paramIntegral_comp_comm [CompleteSpace E'] {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℂ E''] [CompleteSpace E''] (L : E' →L[ℂ] E'') {K : FluctuationGeometry T ι 𝔊 Q}
    {c : FibrePairing F W} {O : Finset Q → (Q' → ℂ) → ConditioningOperators T W}
    {a : (T → F) × (T → F)} {Z₀ : Finset Q} {Φ : (T → F) → E'} {s : Q' → ℂ}
    (h : (O Z₀ s).IsCondIntegrable c (K.bondsIn Z₀)
      (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict a)
      fun A ↦ Φ (extendByZero ℝ F (↑) A)) :
    paramIntegral K c O a Z₀ (fun A ↦ L (Φ A)) s = L (paramIntegral K c O a Z₀ Φ s) :=
  (O Z₀ s).condIntegral_comp_comm L h

namespace FluctuationData

variable {P : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [Fintype ι] [Fintype 𝔊] (D : FluctuationData T F P ι 𝔊 E) (K : FluctuationGeometry T ι 𝔊 Q)
  (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
  (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W)

/-- **`f(Z₀; s)`** (Core, `def:fluctuation-activities`(iv)), at the parameter `λ = l` of the data
and of the operators, with a mean `ã = (μ, μ')` (`def:data-mean`(ii)): `paramIntegral` of
`𝖥(Z₀; ·)` with the operators `O l`.  The Core's `f(Z₀; s)` is the case `ã = 0`.  The operators
are a family in `λ`, as the data are (the forms of the case (b) of `lem:activity-term` depend on
`λ`); operators which do not depend on `λ` are a constant family. -/
def paramTerm (l : P) (a : (T → F) × (T → F)) (Z₀ : Finset Q) (s : Q' → ℂ) : E' :=
  paramIntegral K c (O l) a Z₀ (D.resummedTerm K m l Z₀) s

theorem paramTerm_def (l : P) (a : (T → F) × (T → F)) (Z₀ : Finset Q) (s : Q' → ℂ) :
    D.paramTerm K m c O l a Z₀ s = paramIntegral K c (O l) a Z₀ (D.resummedTerm K m l Z₀) s :=
  rfl

/-- **`f(Z₀; s)` commutes with continuous linear maps of the product of the marked factors**
(`def:fluctuation-activities`(iv), `eq:mayer-resummed`; used in `lem:fluctuation-identity`(iii)):
`f(Z₀; s)` with `L ∘ m` is `L` of `f(Z₀; s)` with `m`, where the integrals of the latter
converge. -/
theorem paramTerm_compContinuousMultilinearMap [CompleteSpace E'] {E'' : Type*}
    [NormedAddCommGroup E''] [NormedSpace ℂ E''] [CompleteSpace E''] (L : E' →L[ℂ] E'') {l : P}
    {a : (T → F) × (T → F)} {Z₀ : Finset Q} {s : Q' → ℂ}
    (h : (O l Z₀ s).IsCondIntegrable c (K.bondsIn Z₀)
      (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict a)
      fun A ↦ D.resummedTerm K m l Z₀ (extendByZero ℝ F (↑) A)) :
    D.paramTerm K (L.compContinuousMultilinearMap m) c O l a Z₀ s =
      L (D.paramTerm K m c O l a Z₀ s) := by
  rw [paramTerm_def, paramTerm_def, ← paramIntegral_comp_comm L h,
    funext (D.resummedTerm_compContinuousMultilinearMap K m L l Z₀)]

end FluctuationData

end ParamTerm

/-! ### The connected components -/

namespace Cubes

variable {N : ℕ} {Y Z : Finset (Fin 4 → ZMod N)}

/-- **Every connected component of `Z` contains a connected component of `Y`** (Core,
`def:fluctuation-activities`(v), for `Y = Z'₀ ⊆ Z`), the components being those of
`def:localisation`(iii) (`Cubes.components`, chains of cubes which share walls). -/
def ComponentsMeet (Z Y : Finset (Fin 4 → ZMod N)) : Prop :=
  ∀ C ∈ components Z, ∃ C' ∈ components Y, C' ⊆ C

instance : Decidable (ComponentsMeet Z Y) := by
  unfold ComponentsMeet
  infer_instance

/-- **For `Y ⊆ Z`, every component of `Z` contains a component of `Y` iff every cube of `Z` is
joined to a cube of `Y` by a chain of cubes of `Z`.** -/
theorem componentsMeet_iff (hYZ : Y ⊆ Z) :
    ComponentsMeet Z Y ↔ ∀ c ∈ Z, ∃ c' ∈ Y, Linked Z c c' := by
  constructor
  · intro h c hc
    obtain ⟨C', hC', hC'C⟩ := h _ (mem_components.2 ⟨c, hc, rfl⟩)
    obtain ⟨c', hc', rfl⟩ := mem_components.1 hC'
    exact ⟨c', hc', (mem_component.1 (hC'C (self_mem_component hc'))).2⟩
  · intro h C hC
    obtain ⟨c, hc, rfl⟩ := mem_components.1 hC
    obtain ⟨c', hc', hcc'⟩ := h c hc
    refine ⟨component Y c', mem_components.2 ⟨c', hc', rfl⟩, fun d hd ↦ ?_⟩
    obtain ⟨hdY, hc'd⟩ := mem_component.1 hd
    exact mem_component.2 ⟨hYZ hdY, hcc'.trans (hc'd.mono hYZ)⟩

/-- Every connected component of `Z` contains one of `Z`. -/
theorem componentsMeet_self (Z : Finset (Fin 4 → ZMod N)) : ComponentsMeet Z Z :=
  (componentsMeet_iff subset_rfl).2 fun c hc ↦ ⟨c, hc, Relation.ReflTransGen.refl⟩

/-- **A component of `Y ∪ σ` without a cube of `Y`**: if not every connected component of `Y ∪ σ`
contains a connected component of `Y`, some cube of `σ` has its component in `Y ∪ σ` disjoint
from `Y` (Core, the proof of `lem:fluctuation-identity`(ii): "a component of `Z'₀ ∪ ⋃σ` which
contains no cube of `Z'₀`, so that its cubes belong to `σ`"). -/
theorem exists_disjoint_component_of_not_componentsMeet {σ : Finset (Fin 4 → ZMod N)}
    (h : ¬ComponentsMeet (Y ∪ σ) Y) : ∃ Δ ∈ σ, Disjoint (component (Y ∪ σ) Δ) Y := by
  obtain ⟨Δ, hΔ, hlink⟩ : ∃ Δ ∈ Y ∪ σ, ∀ c' ∈ Y, ¬Linked (Y ∪ σ) Δ c' := by
    by_contra! H
    exact h ((componentsMeet_iff Finset.subset_union_left).2 H)
  exact ⟨Δ, (Finset.mem_union.1 hΔ).resolve_left fun hc ↦ hlink Δ hc Relation.ReflTransGen.refl,
    Finset.disjoint_left.2 fun d hd hdY ↦ hlink d hdY (mem_component.1 hd).2⟩

end Cubes

/-! ### The activities -/

section Activity

variable {n : ℕ} [NeZero n] (g G : CubeGrid n) {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E']

/-- **The operators do not read the parameters of the centre** (Core, the remark after
`lem:walk-expansion-parameters`): `O Z₀ s` depends on the parameters `s(Δ)` of the cubes `Δ` of `G`
outside the centre `Z'₀ = CubeGrid.activityCentre g G Z₀` only.  The Core's operators have
parameters on these cubes only, so its coefficients `f_σ` are those of `activityTerm`, which puts
the parameters of the centre at `0`. -/
def IsCentreIndependent {T W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (O : Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) : Prop :=
  ∀ Z₀ (s s' : G.Idx → ℂ), (∀ Δ ∉ CubeGrid.activityCentre g G Z₀, s Δ = s' Δ) → O Z₀ s = O Z₀ s'

/-- For centre-independent operators, `f(Z₀; s)` reads the parameters outside `Z'₀` only. -/
theorem paramIntegral_congr_of_isCentreIndependent {T F W ι 𝔊 : Type*} [Fintype T]
    [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {O : Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} (hO : IsCentreIndependent g G O)
    (K : FluctuationGeometry T ι 𝔊 g.Idx) (c : FibrePairing F W) (a : (T → F) × (T → F))
    (Z₀ : Finset g.Idx) (Φ : (T → F) → E') {s s' : G.Idx → ℂ}
    (h : ∀ Δ ∉ CubeGrid.activityCentre g G Z₀, s Δ = s' Δ) :
    paramIntegral K c O a Z₀ Φ s = paramIntegral K c O a Z₀ Φ s' := by
  rw [paramIntegral_def, paramIntegral_def, hO Z₀ s s' h]

/-- **`𝖧(Z, Z₀)`** (Core, `def:fluctuation-activities`(v)): for a family `f(Z₀; ·)` of functions of
the parameters `s` of the cubes of the coarser grid `G` (the Core's `π_{n+1}`), indexed by the
unions `Z₀` of cubes of the grid `g` (`π_n`), the coefficient `f_σ` of `eq:parameter-expansion`
(`ParamExp.coeff`, at the parameters `0` outside `σ`) for the cubes `σ` of `Z \ Z'₀`, `Z'₀` the
centre `CubeGrid.activityCentre g G Z₀`. -/
def activityTerm (f : Finset g.Idx → (G.Idx → ℂ) → E') (Z : Finset G.Idx) (Z₀ : Finset g.Idx) :
    E' :=
  ParamExp.coeff (Z \ CubeGrid.activityCentre g G Z₀) (f Z₀) 0

theorem activityTerm_def (f : Finset g.Idx → (G.Idx → ℂ) → E') (Z : Finset G.Idx)
    (Z₀ : Finset g.Idx) :
    activityTerm g G f Z Z₀ = ParamExp.coeff (Z \ CubeGrid.activityCentre g G Z₀) (f Z₀) 0 :=
  rfl

/-- **The pairs `(Z, Z₀)` of `def:fluctuation-activities`(v)**: `Z₀` is a nonempty union of cubes
of `g`, its centre `Z'₀` lies in `Z`, and every connected component of `Z` contains a connected
component of `Z'₀`. -/
@[mk_iff]
structure IsActivityPair (Z : Finset G.Idx) (Z₀ : Finset g.Idx) : Prop where
  /-- `Z₀` is nonempty. -/
  nonempty : Z₀.Nonempty
  /-- The centre `Z'₀` lies in `Z`. -/
  activityCentre_subset : CubeGrid.activityCentre g G Z₀ ⊆ Z
  /-- Every connected component of `Z` contains a connected component of `Z'₀`. -/
  componentsMeet : Cubes.ComponentsMeet Z (CubeGrid.activityCentre g G Z₀)

instance (Z : Finset G.Idx) : DecidablePred (IsActivityPair g G Z) := fun _ ↦
  decidable_of_iff _ (isActivityPair_iff g G Z _).symm

variable {g G} in
/-- **The union `Z₀` of a pair `(Z, Z₀)` lies in `Z`**: `Z₀ ⊆ Z'₀ ⊆ Z`. -/
theorem IsActivityPair.subset_refine {Z : Finset G.Idx} {Z₀ : Finset g.Idx}
    (h : IsActivityPair g G Z Z₀) : Z₀ ⊆ CubeGrid.refine g G Z :=
  (CubeGrid.subset_refine_activityCentre Z₀).trans (CubeGrid.refine_mono h.activityCentre_subset)

variable {g G} in
/-- **The domains and the bonds of a pair `(Z, Z₀(𝐃, P))` lie in `Z`**: the domains of `𝐃` and
the bonds of `P` lie in the union of the cubes of `g` (`π_n`) in `Z`. -/
theorem IsActivityPair.subset_domains_and_bondsIn {T ι 𝔊 : Type*} [Fintype T] [Fintype ι]
    [Fintype 𝔊] {K : FluctuationGeometry T ι 𝔊 g.Idx} {Z : Finset G.Idx} {𝒟 : Finset ι}
    {B : Finset T} (h : IsActivityPair g G Z (K.pairUnion 𝒟 B)) :
    𝒟 ⊆ ({y | K.domainCubes y ⊆ CubeGrid.refine g G Z} : Finset ι) ∧
      B ⊆ K.bondsIn (CubeGrid.refine g G Z) :=
  ⟨fun _ hy ↦ Finset.mem_filter.2
    ⟨Finset.mem_univ _, K.domainCubes_subset_of_pairUnion_subset h.subset_refine hy⟩,
    K.subset_bondsIn_of_pairUnion_subset h.subset_refine⟩

/-- **The unions `Z₀` of the pairs `(Z, Z₀)`** of `def:fluctuation-activities`(v): the nonempty
unions `Z₀` of cubes of `g` with `Z'₀ ⊆ Z` such that every connected component of `Z` contains one
of `Z'₀` (`IsActivityPair`), over which `𝖧(Z)` sums. -/
def activityPairs (Z : Finset G.Idx) : Finset (Finset g.Idx) :=
  {Z₀ | IsActivityPair g G Z Z₀}

variable {g G} in
@[simp]
theorem mem_activityPairs {Z : Finset G.Idx} {Z₀ : Finset g.Idx} :
    Z₀ ∈ activityPairs g G Z ↔ IsActivityPair g G Z Z₀ := by
  simp [activityPairs]

/-- **`𝖧(Z)`** (Core, `def:fluctuation-activities`(v)): the sum of the terms `𝖧(Z, Z₀)` over the
nonempty unions `Z₀` of cubes of `g` with `Z'₀ ⊆ Z` such that every connected component of `Z`
contains one of `Z'₀` (`activityPairs`). -/
def activity (f : Finset g.Idx → (G.Idx → ℂ) → E') (Z : Finset G.Idx) : E' :=
  ∑ Z₀ ∈ activityPairs g G Z, activityTerm g G f Z Z₀

theorem activity_def (f : Finset g.Idx → (G.Idx → ℂ) → E') (Z : Finset G.Idx) :
    activity g G f Z = ∑ Z₀ ∈ activityPairs g G Z, activityTerm g G f Z Z₀ :=
  rfl

variable {g G} {f f' : Finset g.Idx → (G.Idx → ℂ) → E'} {Z : Finset G.Idx}

/-- Two families whose terms `𝖧(Z, Z₀)` agree on the pairs `(Z, Z₀)` have the same activity
`𝖧(Z)`. -/
theorem activity_congr
    (h : ∀ Z₀, IsActivityPair g G Z Z₀ → activityTerm g G f Z Z₀ = activityTerm g G f' Z Z₀) :
    activity g G f Z = activity g G f' Z :=
  Finset.sum_congr rfl fun Z₀ hZ₀ ↦ h Z₀ (mem_activityPairs.1 hZ₀)

/-- The activity `𝖧(Z)` vanishes if its terms `𝖧(Z, Z₀)` do on the pairs `(Z, Z₀)`. -/
theorem activity_eq_zero (h : ∀ Z₀, IsActivityPair g G Z Z₀ → activityTerm g G f Z Z₀ = 0) :
    activity g G f Z = 0 :=
  Finset.sum_eq_zero fun Z₀ hZ₀ ↦ h Z₀ (mem_activityPairs.1 hZ₀)

/-- **A property of the activity from one of its terms**: a property which holds for `0` and is
stable under sums holds for `𝖧(Z)` if it holds for the term `𝖧(Z, Z₀)` of every pair `(Z, Z₀)`. -/
theorem activity_induction (p : E' → Prop) (hadd : ∀ a b, p a → p b → p (a + b)) (hzero : p 0)
    (h : ∀ Z₀, IsActivityPair g G Z Z₀ → p (activityTerm g G f Z Z₀)) : p (activity g G f Z) :=
  Finset.sum_induction _ p hadd hzero fun Z₀ hZ₀ ↦ h Z₀ (mem_activityPairs.1 hZ₀)

/-- **The triangle inequality for the activity**: `‖𝖧(Z)‖ ≤ Σ_{Z₀} ‖𝖧(Z, Z₀)‖`, over the pairs
`(Z, Z₀)`. -/
theorem norm_activity_le :
    ‖activity g G f Z‖ ≤ ∑ Z₀ ∈ activityPairs g G Z, ‖activityTerm g G f Z Z₀‖ :=
  norm_sum_le _ _

section Locality

variable [CompleteSpace E']

/-- **The activity reads the families on the boxes only** (Core, `def:fluctuation-activities`(v),
from `lem:parameter-expansion`): two families `f(Z₀; ·)`, `f'(Z₀; ·)` analytic near the boxes of
the parameters of `Z \ Z'₀` and equal there, at every pair `(Z, Z₀)`, have the same activity
`𝖧(Z)` (`ParamExp.coeff_congr_of_eqOn`). -/
theorem activity_congr_of_eqOn
    (hf : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (hf' : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f' Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (h : ∀ Z₀, IsActivityPair g G Z Z₀ →
      Set.EqOn (f Z₀) (f' Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0)) :
    activity g G f Z = activity g G f' Z :=
  activity_congr fun Z₀ hZ₀ ↦ ParamExp.coeff_congr_of_eqOn (hf Z₀ hZ₀) (hf' Z₀ hZ₀) (h Z₀ hZ₀)

open scoped Topology in
/-- **The activity reads the families near the boxes only** (Core, `def:fluctuation-activities`(v),
from `lem:parameter-expansion`): if, at every pair `(Z, Z₀)`, `f(Z₀; ·)` is analytic near the box
of the parameters of `Z \ Z'₀`, and `f'(Z₀; ·) = f(Z₀; ·)` in a neighbourhood of the box, then `f`
and `f'` have the same activity `𝖧(Z)`; the analyticity of `f'` follows
(`AnalyticOnNhd.congr'`). -/
theorem activity_congr_of_eventuallyEq
    (hf : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (h : ∀ Z₀, IsActivityPair g G Z Z₀ →
      f Z₀ =ᶠ[𝓝ˢ (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0)] f' Z₀) :
    activity g G f Z = activity g G f' Z :=
  activity_congr_of_eqOn hf (fun Z₀ hZ₀ ↦ (hf Z₀ hZ₀).congr' (h Z₀ hZ₀))
    fun Z₀ hZ₀ ↦ (h Z₀ hZ₀).self_of_nhdsSet

/-- **The activity reads the families on the boxes only**, from open sets (Core,
`def:fluctuation-activities`(v), from `lem:parameter-expansion`): if, at every pair `(Z, Z₀)`,
`f(Z₀; ·)` is analytic on an open set `U Z₀` which contains the box of the parameters of
`Z \ Z'₀`, and `f'(Z₀; ·) = f(Z₀; ·)` there, then `f` and `f'` have the same activity `𝖧(Z)`
(`activity_congr_of_eventuallyEq`). -/
theorem activity_congr_of_eqOn_of_isOpen {U : Finset g.Idx → Set (G.Idx → ℂ)}
    (hU : ∀ Z₀, IsActivityPair g G Z Z₀ → IsOpen (U Z₀))
    (hbox : ∀ Z₀, IsActivityPair g G Z Z₀ →
      ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0 ⊆ U Z₀)
    (hf : ∀ Z₀, IsActivityPair g G Z Z₀ → AnalyticOnNhd ℂ (f Z₀) (U Z₀))
    (h : ∀ Z₀, IsActivityPair g G Z Z₀ → Set.EqOn (f Z₀) (f' Z₀) (U Z₀)) :
    activity g G f Z = activity g G f' Z :=
  activity_congr_of_eventuallyEq (fun Z₀ hZ₀ ↦ (hf Z₀ hZ₀).mono (hbox Z₀ hZ₀))
    fun Z₀ hZ₀ ↦ Filter.eventuallyEq_of_mem ((hU Z₀ hZ₀).mem_nhdsSet.2 (hbox Z₀ hZ₀)) (h Z₀ hZ₀)

end Locality

section ContinuousLinearMap

variable [CompleteSpace E'] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  [CompleteSpace E''] {Z₀ : Finset g.Idx}

/-- **`𝖧(Z, Z₀)` commutes with continuous linear maps** (`def:fluctuation-activities`(v); used in
`lem:fluctuation-identity`(iii)): `𝖧[L ∘ f](Z, Z₀) = L 𝖧[f](Z, Z₀)` for `f(Z₀; ·)` analytic on the
box of the parameters of `Z \ Z'₀`. -/
theorem activityTerm_comp_comm (L : E' →L[ℂ] E'')
    (hf : AnalyticOnNhd ℂ (f Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0)) :
    activityTerm g G (fun Z₀ s ↦ L (f Z₀ s)) Z Z₀ = L (activityTerm g G f Z Z₀) :=
  (ParamExp.map_coeff L hf).symm

/-- **`𝖧(Z)` commutes with continuous linear maps** (`def:fluctuation-activities`(v); used in
`lem:fluctuation-identity`(iii)): `𝖧[L ∘ f](Z) = L 𝖧[f](Z)` for functions `f(Z₀; ·)` analytic on the
boxes of the parameters of the pairs `(Z, Z₀)`. -/
theorem activity_comp_comm (L : E' →L[ℂ] E'')
    (hf : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0)) :
    activity g G (fun Z₀ s ↦ L (f Z₀ s)) Z = L (activity g G f Z) := by
  rw [activity_def, activity_def, map_sum]
  exact Finset.sum_congr rfl fun Z₀ hZ₀ ↦ activityTerm_comp_comm L (hf Z₀ (mem_activityPairs.1 hZ₀))

end ContinuousLinearMap

end Activity

end CoreLean.WilsonLoop
