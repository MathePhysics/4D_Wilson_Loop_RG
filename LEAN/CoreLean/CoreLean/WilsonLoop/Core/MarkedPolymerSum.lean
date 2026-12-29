module

public import CoreLean.ClusterMarked
public import CoreLean.WilsonLoop.Core.FluctuationPolymers
public import CoreLean.WilsonLoop.Core.MarkedFamilies

/-!
# The polymer representation with marked factors — `eq:marked-polymer-sum`

The Core's `lem:fluctuation-identity`(iv) (`Continuum Limit Drafts/BALABAN_CORE.tex`) for data
with marked factors: at the background, the fluctuation integral is
`𝖨 = Σ_{(𝔐, 𝒵)} ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M) Π_{Z ∈ 𝒵} 𝖧_∅(Z)` (`eq:marked-polymer-sum`), the sum over
the pairs of a finite set `𝔐` of marked polymers whose sets `𝔊(M)` form a partition of the marks
and a finite set `𝒵` of polymers which meet `Λ`, all members pairwise compatible; grouping the
pairs by `𝔐`, `𝖨 = Σ_𝔐 Ξ(𝔐) ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)` (the proof of `lem:marked-expansion`), with
`Ξ(𝔐)` the polymer sum of the activities `𝖧_∅` of the data without marks over the polymers
compatible with every member of `𝔐`; and `𝖨_∅ = Ξ(∅)` for the data without marks.

The proof follows the Core's.  `𝖨 = Σ_Z 𝖧(Z)` (`lem:fluctuation-identity`(iv), first part, the
constant `∫ 𝖥(∅) dμ_𝖢` vanishing when there are marks); `𝖧(Z) = 0` unless `D^# ⊆ Z`; then the
linked classes of `Z` without marks are polymers, and the factorisation
(`lem:fluctuation-identity`(iii)) splits `𝖧(Z)` into the activity `𝖧(X)` of the union `X` of the
classes with marks times the product of the activities `𝖧_∅(C)` of the classes `C` without marks,
which vanish unless `C` meets `Λ`.  The bijection between the unions `Z` and the pairs `(𝔐, 𝒵)`
(`Cubes.sum_markedClasses_eq_sum_isMarkedFamily`) gives `eq:marked-polymer-sum`.

## Main definitions

* `FluctuationData.vacuumParamTerm`: the functions `f(Z₀; ·)` of the data without marked factors;
  `FluctuationData.vacuumActivity`: their activities, the Core's `𝖧_∅`;
  `FluctuationData.vacuumIntegral`: their fluctuation integral `𝖨_∅`.
* `IsFluctuationIdentitySetting`: the setting of `lem:fluctuation-identity`, under which
  `eq:marked-polymer-sum` and `lem:marked-expansion` hold, the hypotheses bundled.

## Main statements

* `Cubes.xim_eq_polymerSum_compatibleWith`: upstream's `Ξ(𝔐)` (`CoreLean.PolymerGrid.Xim`) is the
  polymer sum on the polymers compatible with every member of `𝔐`.
* `FluctuationData.integral_eq_vacuumIntegral_smul`: without marks, `𝖨 = 𝖨_∅ • 𝒳`.
* `FluctuationData.integral_compContinuousMultilinearMap`,
  `IsFluctuationIdentitySetting.integral_compContinuousMultilinearMap`: `𝖨` with `L ∘ m` is `L` of
  `𝖨` with `m`, for a continuous linear map `L`.
* `IsActivitySetting.restrictMarks_empty`, `IsFluctuationIdentitySetting.restrictMarks_empty`,
  `IsFluctuationIdentitySetting.comapMarks`: the settings for the data without marks and with fewer
  marks.
* `IsParamLocal.comapMarks`, `IsBackgroundExpansionOperatorsAt.comapMarks`,
  `IsBackgroundOperatorsAt.comapMarks`: the operator hypotheses do not read the marks.
* `FluctuationData.vacuumActivity_eq_zero_of_disjoint`: `𝖧_∅(C) = 0` for a polymer `C` which
  misses `Λ`.
* `IsActivityTermConstants.activity_eq_smul_activity_sup_markedClasses`:
  `𝖧(Z) = (Π_C 𝖧_∅(C)) • 𝖧(X)` for `Z ⊇ D^#`, the product over the classes `C` of `Z` without
  marks and `X` the union of those with marks.
* `IsActivityTermConstants.sum_activity_eq_sum_markedClasses`: `Σ_Z 𝖧(Z)` as the sum of these
  products over the unions `Z ⊇ D^#` whose classes without marks meet `Λ`.
* `IsFluctuationIdentitySetting.integral_eq_sum_markedPairs`: **`eq:marked-polymer-sum`**, with
  `𝖧(⋃ 𝔐)` in the place of `⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`; the form with the tensor product is in
  `Core/ActivityProduct.lean`.
* `IsFluctuationIdentitySetting.integral_eq_sum_polymerSum_smul`,
  `IsFluctuationIdentitySetting.integral_eq_sum_xim_smul`: `𝖨 = Σ_𝔐 Ξ(𝔐) 𝖧(⋃ 𝔐)`, with the
  polymer sum `Ξ(𝔐)` as `Cubes.polymerSum` and as upstream's `CoreLean.PolymerGrid.Xim`, the form
  which upstream's `CoreLean.PolymerGrid.marked_expansion` takes.
* `IsFluctuationIdentitySetting.vacuumIntegral_eq_xim_empty`: `𝖨_∅ = Ξ(∅)`;
  `IsFluctuationIdentitySetting.integral_eq_xim_empty_smul`: without marks, `𝖨 = Ξ(∅) • m()`.

## Implementation notes

* **The product over the marked polymers.**  The Core writes the term of `𝔐` as
  `⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, which is `𝖧(⋃ 𝔐)` by `lem:fluctuation-identity`(iii), the tensor
  product of the spaces of the marked factors being identified with the product over the members
  of `𝔐`.  The statements here take `𝖧(⋃ 𝔐)`, the activity of the data with all its marked
  factors, with values in the target `E'` of their product `m`.  For a splitting of `m` over the
  partitions of the marks (`ContinuousMultilinearMap.PartitionSplitting`, the identifications of
  the tensor products), `𝖧(⋃ 𝔐) = ⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)` is
  `IsActivityTermConstants.activity_sup_eq_glueAlong`, and the representations with the Core's
  tensor product are `IsFluctuationIdentitySetting.integral_eq_sum_markedPairs_glueAlong` and
  `IsFluctuationIdentitySetting.integral_eq_sum_xim_smul_glueAlong` (`Core/ActivityProduct.lean`),
  with or without marks.
* **`𝖧_∅`** is the activity of the data and the geometry with the marks of the empty subset of
  `𝔊` (`FluctuationData.restrictMarks`, `FluctuationGeometry.restrictMarks`), with values in `ℂ`
  and the empty product `1` of marked factors.
* **Marks.**  The statements with `𝖧(⋃ 𝔐)` take `[Nonempty 𝔊]`, which they need: without marks,
  `𝔐 = ∅` is the only family of marked polymers (`Cubes.isMarkedFamily_iff_eq_empty`), and
  `𝖧(⋃ ∅) = 𝖧(∅) = 0` while the Core's empty tensor product is `1`.  The representation is then
  `eq:fluctuation-polymers` (`IsActivityTermConstants.integral_eq_polymerSum`), and
  `𝖨 = 𝖨_∅ • 𝒳` (`FluctuationData.integral_eq_vacuumIntegral_smul`).
* **The bundled setting.**  The hypotheses of `lem:fluctuation-identity` form the structure
  `IsFluctuationIdentitySetting`, under which the theorems of `eq:marked-polymer-sum` and of
  `lem:marked-expansion` are stated.
* **Universes.**  The polymer sums have values in `ℂ : Type`, so the statements are in `Type`, as
  in `Core/FluctuationPolymers.lean`.

## References

* Core, `lem:fluctuation-identity`(iii), (iv) and its proof, `eq:marked-polymer-sum`,
  `eq:fluctuation-polymers`, `lem:marked-expansion` and its proof, `def:polymers`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset SimpleGraph

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Upstream's `Ξ(𝔐)` -/

namespace Cubes

open _root_.CoreLean.PolymerGrid

variable {m : ℕ}

/-- **Upstream's `Ξ(𝔐)` is a polymer sum** (Core, `lem:marked-expansion`: "`Ξ(𝔐)` is the sum of
`Π_{Z ∈ 𝒵} 𝖧_∅(Z)` over the finite sets `𝒵` of pairwise compatible polymers […] compatible with
every member of `𝔐`"): `CoreLean.PolymerGrid.Xim P H 𝔐` is the polymer sum `Ξ` of `H` on the
members of `P` compatible with every member of `𝔐`. -/
theorem xim_eq_polymerSum_compatibleWith [NeZero m] (P : Finset (Finset (Fin 4 → ZMod m)))
    (H : Finset (Fin 4 → ZMod m) → ℂ) (𝔐 : Finset (Finset (Fin 4 → ZMod m))) :
    Xim P (fun Z ↦ H Z) 𝔐 = polymerSum (compatibleWith P 𝔐) fun Z ↦ H Z := by
  classical
  have hQ : ∀ Z, Z ∈ compatibleWith P 𝔐 ↔ Z ∈ P ∧ ∀ M ∈ 𝔐, ¬NotSim Z M := fun Z ↦ by
    simp [not_notSim_iff_separated]
  generalize compatibleWith P 𝔐 = Q at hQ ⊢
  let e : {Z : P // Pm P 𝔐 Z} ↪ Finset (Fin 4 → ZMod m) :=
    (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  unfold Xim XiP polymerSum
  refine (Eq.trans ?_ (Cluster.Xi_univ_map e NotSim H)).trans
    (Eq.trans ?_ (Cluster.Xi_univ_map (Function.Embedding.subtype (· ∈ Q)) NotSim H).symm)
  · congr 1
    ext; simp
  · congr 3
    ext Z
    simp only [mem_map, mem_univ, true_and]
    exact ⟨fun ⟨⟨⟨Z', hZ'⟩, hZ⟩, h⟩ ↦ ⟨⟨Z', (hQ Z').2 ⟨hZ', hZ⟩⟩, h⟩,
      fun ⟨⟨Z', hZ'⟩, h⟩ ↦ ⟨⟨⟨Z', ((hQ Z').1 hZ').1⟩, ((hQ Z').1 hZ').2⟩, h⟩⟩

end Cubes

/-! ### The data without marked factors -/

namespace FluctuationData

variable {T F P ι 𝔊 Q Q' W : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [DecidableEq Q] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]

/-- **The functions `f(Z₀; ·)` of the data without marked factors** (Core,
`lem:fluctuation-identity`: "`𝖧_{𝔊'}(Z)` […] for the same data with the marked factors of `𝔊'`
only, […] a number if `𝔊' = ∅`"): those of the data and the geometry with the marks of the empty
subset of `𝔊`, with values in `ℂ` and the empty product `1` of marked factors.  Their activities
are the Core's `𝖧_∅`. -/
abbrev vacuumParamTerm (D : FluctuationData T F P ι 𝔊 E) (K : FluctuationGeometry T ι 𝔊 Q)
    (c : FibrePairing F W) (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (l : P)
    (μ : (T → F) × (T → F)) : Finset Q → (Q' → ℂ) → ℂ :=
  (D.restrictMarks ∅).paramTerm (K.restrictMarks ∅)
    (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun x : (∅ : Set 𝔊) ↦ E x) 1) c O l μ

/-- **The functions `f(Z₀; ·)` of the data with the marked factors of `S` only** (Core,
`lem:fluctuation-identity`: "`𝖧_{𝔊'}(Z)` […] the activity […] for the same data with the marked
factors of `𝔊'` only, with values in the tensor product of their spaces"): those of the data and
the geometry with the marks of `S` (`FluctuationData.restrictMarks`) and a product `f` of their
marked factors, with values in its target `E'` in the place of the tensor product.  Their
activities are the Core's `𝖧_{𝔊'}` for `𝔊' = S`; `vacuumParamTerm` is the case `S = ∅`, `f = 1`
(`vacuumParamTerm_eq_restrictParamTerm`). -/
abbrev restrictParamTerm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (D : FluctuationData T F P ι 𝔊 E) (K : FluctuationGeometry T ι 𝔊 Q) (S : Set 𝔊) [Fintype S]
    (f : ContinuousMultilinearMap ℂ (fun x : S ↦ E x) E') (c : FibrePairing F W)
    (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (l : P) (μ : (T → F) × (T → F)) :
    Finset Q → (Q' → ℂ) → E' :=
  (D.restrictMarks S).paramTerm (K.restrictMarks S) f c O l μ

omit [Fintype 𝔊] in
/-- `𝖧_∅` is `𝖧_{𝔊'}` for `𝔊' = ∅` and the empty product `1` of marked factors. -/
theorem vacuumParamTerm_eq_restrictParamTerm (D : FluctuationData T F P ι 𝔊 E)
    (K : FluctuationGeometry T ι 𝔊 Q) (c : FibrePairing F W)
    (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (l : P) (μ : (T → F) × (T → F)) :
    D.vacuumParamTerm K c O l μ = D.restrictParamTerm K ∅
      (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun x : (∅ : Set 𝔊) ↦ E x) 1) c O l μ :=
  rfl

omit [Fintype 𝔊] in
/-- **The data without marks do not depend on the labelling of the empty set of marks**: the
functions `f(Z₀; ·)` of the data and the geometry with the marks `f G'` of an empty type `𝔊'`
and the empty product `1` are the same for every `f`. -/
theorem paramTerm_comapMarks_of_isEmpty {𝔊' : Type*} [Fintype 𝔊'] [IsEmpty 𝔊']
    (D : FluctuationData T F P ι 𝔊 E) (K : FluctuationGeometry T ι 𝔊 Q) (f f' : 𝔊' → 𝔊)
    (c : FibrePairing F W) (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (l : P)
    (μ : (T → F) × (T → F)) :
    (D.comapMarks f).paramTerm (K.comapMarks f)
        (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun x ↦ E (f x)) (1 : ℂ)) c O l μ =
      (D.comapMarks f').paramTerm (K.comapMarks f')
        (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun x ↦ E (f' x)) (1 : ℂ)) c O l μ := by
  obtain rfl : f = f' := Subsingleton.elim _ _
  rfl

/-- **The fluctuation integral `𝖨_∅` of the data without marked factors** (Core,
`lem:marked-expansion`: "the integral `eq:data-integral` of the same data without the marked
factors"): that of the data with the marks of the empty subset of `𝔊` and the empty product `1`,
a number, as for `vacuumParamTerm`. -/
abbrev vacuumIntegral (D : FluctuationData T F P ι 𝔊 E) [NormedAddCommGroup P] [NormedSpace ℂ P]
    (Γ : QuadraticForm ℝ (T → F)) (l : P) : ℂ :=
  (D.restrictMarks ∅).integral
    (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun x : (∅ : Set 𝔊) ↦ E x) 1) Γ l

omit [DecidableEq T] [Fintype 𝔊] in
/-- **Without marks, `𝖨 = 𝖨_∅ • 𝒳`** (Core, `eq:data-integral`; `eq:marked-polymer-sum` for
`𝔊 = ∅`): for data whose set of marks is empty, the product `𝒳 = m ()` of the marked factors is a
constant, and the fluctuation integral is the integral `𝖨_∅` of the data without marked factors
times it. -/
theorem integral_eq_vacuumIntegral_smul [IsEmpty 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
    (D : FluctuationData T F P ι 𝔊 E) (m : ContinuousMultilinearMap ℂ E E')
    (Γ : QuadraticForm ℝ (T → F)) (l : P) :
    D.integral m Γ l = D.vacuumIntegral Γ l • m isEmptyElim := by
  simp only [vacuumIntegral, integral_def, integrand_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, smul_eq_mul, mul_one]
  rw [← integral_smul_const]
  exact integral_congr_ae (.of_forall fun A ↦ congrArg _ (congrArg m (Subsingleton.elim _ _)))

section ContinuousLinearMap

variable {E' E'' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup E'']
  [NormedSpace ℂ E''] (D : FluctuationData T F P ι 𝔊 E)
  (m : ContinuousMultilinearMap ℂ E E') (L : E' →L[ℂ] E'')

omit [DecidableEq T] [Fintype 𝔊] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- **The integrand commutes with continuous linear maps of the product of the marked factors**
(Core, `eq:data-integral`; the identification of the spaces of the factors in
`lem:fluctuation-identity`(iii)): the integrand with `L ∘ m` is `L` of the integrand with `m`. -/
theorem integrand_compContinuousMultilinearMap (l : P) (A : T → F) :
    D.integrand (L.compContinuousMultilinearMap m) l A = L (D.integrand m l A) := by
  simp only [integrand_apply, map_smul, ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply]

omit [DecidableEq T] [Fintype 𝔊] in
/-- **The fluctuation integral commutes with continuous linear maps of the product of the marked
factors** (Core, `eq:data-integral`; the identification of the spaces of the factors in
`lem:fluctuation-identity`(iii)): `𝖨` with `L ∘ m` is `L` of `𝖨` with `m`, where the integrand
with `m` is integrable (`IsData.integrable_integrand_gaussianOfForm`). -/
theorem integral_compContinuousMultilinearMap [CompleteSpace E'] [CompleteSpace E'']
    (Γ : QuadraticForm ℝ (T → F)) (l : P)
    (h : MeasureTheory.Integrable (D.integrand m l) (gaussianOfForm Γ)) :
    D.integral (L.compContinuousMultilinearMap m) Γ l = L (D.integral m Γ l) := by
  simp only [integral_def, integrand_compContinuousMultilinearMap]
  exact L.integral_comp_comm h

end ContinuousLinearMap

section Vacuum

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {T F P ι 𝔊 W : Type*} {E : 𝔊 → Type*} [Fintype T]
  [DecidableEq T] [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]

variable (g G) in
/-- **The activities `𝖧_∅` of the data without marked factors** (Core,
`lem:fluctuation-identity`: "`𝖧_{𝔊'}(Z)` […] for the same data with the marked factors of `𝔊'`
only, […] a number if `𝔊' = ∅`"; `eq:marked-polymer-sum`, `lem:marked-expansion`): the
activities `𝖧(Z)` (`def:fluctuation-activities`(v)) of the functions `f(Z₀; ·)` of the data and
the geometry with the marks of the empty subset of `𝔊` (`vacuumParamTerm`), with a mean
`ã = μ` (`def:data-mean`(ii)); the Core's `𝖧_∅` are those of the mean `0`. -/
def vacuumActivity (D : FluctuationData T F P ι 𝔊 E) (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (c : FibrePairing F W) (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W)
    (l : P) (μ : (T → F) × (T → F)) : Finset G.Idx → ℂ :=
  activity g G (D.vacuumParamTerm K c O l μ)

theorem vacuumActivity_apply (D : FluctuationData T F P ι 𝔊 E)
    (K : FluctuationGeometry T ι 𝔊 g.Idx) (c : FibrePairing F W)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (l : P)
    (μ : (T → F) × (T → F)) (Z : Finset G.Idx) :
    D.vacuumActivity g G K c O l μ Z = activity g G (D.vacuumParamTerm K c O l μ) Z :=
  rfl

/-- **`𝖧_∅(∅) = 0`**: the empty union has no pairs (`activity_empty`). -/
@[simp]
theorem vacuumActivity_empty (D : FluctuationData T F P ι 𝔊 E)
    (K : FluctuationGeometry T ι 𝔊 g.Idx) (c : FibrePairing F W)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (l : P)
    (μ : (T → F) × (T → F)) : D.vacuumActivity g G K c O l μ ∅ = 0 :=
  activity_empty ..

/-- **`𝖧_∅(C) = 0` for a polymer `C` which misses `Λ`** (Core, `lem:fluctuation-identity`(iii) for
the data without marks): for a union `Λ` of cubes of `π_{n+1}` which the cover of every domain and
of the ends of every bond meets, a connected geometry and nested grids, with any mean
(`activity_paramTerm_eq_zero_of_disjoint`; without marks the linked classes of a polymer `C` are
`C` itself). -/
theorem vacuumActivity_eq_zero_of_disjoint (D : FluctuationData T F P ι 𝔊 E)
    (K : FluctuationGeometry T ι 𝔊 g.Idx) (c : FibrePairing F W)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (l : P)
    (μ : (T → F) × (T → F)) (hg : g.side ∣ G.side) (hKc : K.IsConnected) {Λ : Finset G.Idx}
    (hY : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ)
    (hB : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ) {C : Finset G.Idx}
    (hC : Cubes.IsConn C) (hCΛ : Disjoint C Λ) :
    D.vacuumActivity g G K c O l μ C = 0 := by
  refine (D.restrictMarks ∅).activity_paramTerm_eq_zero_of_disjoint (K.restrictMarks ∅) _ c O l μ
    hg (hKc.comapMarks _) hY hB (fun x ↦ isEmptyElim x) ?_ hCΛ
  rw [Cubes.parts_linkedClasses_of_isEmpty, Cubes.components_eq_singleton hC]
  exact mem_singleton_self C

end Vacuum

end FluctuationData

namespace IsActivitySetting

variable {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ}

/-- **The setting of `lem:activity-term` for the data without marks**: the data and the geometry
with the marks of the empty subset of `𝔊` and the empty product `1`, bounded by `X_sup = 1`. -/
theorem restrictMarks_empty (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) :
    IsActivitySetting (K.restrictMarks ∅) (D.restrictMarks ∅)
      (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun x : (∅ : Set 𝔊) ↦ E x) (1 : ℂ)) ν 𝓛 κ E₀ εV
      t κ₁ δI M 1 cA CA :=
  h.comapMarks Subtype.val fun _ _ _ _ ↦ by
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply, norm_one]

end IsActivitySetting

/-! ### The operator hypotheses for fewer marks -/

section ComapMarks

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {T F W ι 𝔊 𝔊' P : Type*} [Fintype T]
  [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup P] [NormedSpace ℂ P] {c : FibrePairing F W}
  {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {κ₁ γ η CB : ℝ}
  {𝓛 : Set P} {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)} {l : P}

omit [FiniteDimensional ℝ F] in
/-- The locality in the parameters does not read the marks. -/
theorem IsParamLocal.comapMarks {O : Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
    (h : IsParamLocal g G K c O) (f : 𝔊' → 𝔊) : IsParamLocal g G (K.comapMarks f) c O :=
  ⟨h.centreIndependent, h.componentLocal⟩

/-- The operators of the expansion do not read the marks. -/
theorem IsBackgroundExpansionOperatorsAt.comapMarks
    (h : IsBackgroundExpansionOperatorsAt c K O κ₁ 𝓛 γ η CB Γ Tr l) (f : 𝔊' → 𝔊) :
    IsBackgroundExpansionOperatorsAt c (K.comapMarks f) O κ₁ 𝓛 γ η CB Γ Tr l :=
  ⟨h.isBackgroundActivityOperators, h.isParamLocal.comapMarks f, h.isBackgroundAt⟩

/-- The operators of the factorisation do not read the marks. -/
theorem IsBackgroundOperatorsAt.comapMarks
    (h : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γ η CB Γ Tr l) (f : 𝔊' → 𝔊) :
    IsBackgroundOperatorsAt c (K.comapMarks f) O κ₁ 𝓛 γ η CB Γ Tr l :=
  ⟨h.toIsBackgroundExpansionOperatorsAt.comapMarks f, h.isClassLocal.comapMarks f⟩

end ComapMarks

/-! ### The setting of `lem:fluctuation-identity` -/

section Setting

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {T ι 𝔊 P E' : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The setting of `lem:fluctuation-identity`** (Core: "in the setting of `lem:activity-term`,
let the data be given at the background"; `lem:marked-expansion`: "in the setting of
`lem:fluctuation-identity`"), the hypotheses of the polymer representations of the fluctuation
integral, `eq:fluctuation-polymers` and `eq:marked-polymer-sum`:

* the setting of `lem:activity-term` (`IsActivitySetting`) for the data `D` on the geometry `K`
  with the product `m` of the marked factors, and numbers `c_A`, `C_A` with the property of the
  lemma for the fibre `c` and the numbers `γ_f > 0`, `C_B` of the operators
  (`IsActivityTermConstants`, for the types of `Type`);
* the operators of the walk families at the background quadruple of the form `Γ` and the root
  `Tr`, at the parameter `λ ∈ 𝓛` (`IsBackgroundOperatorsAt`, with `η = c_A M⁻⁴`), and `Γ` positive
  definite;
* the geometry proper and connected, on the grid `π_n` (`g`) nested in `π_{n+1}` (`G`);
* a union `Λ` of cubes of `π_{n+1}` which the cover of every domain and of the ends of every bond
  meets (the Core's data on `Λ`).

The theorems of `eq:marked-polymer-sum` and of `lem:marked-expansion` are stated under this
structure.  Nothing in it reads the marks (`comapMarks`). -/
structure IsFluctuationIdentitySetting (c : FibrePairing F W) (γf CB cA CA : ℝ)
    (K : FluctuationGeometry T ι 𝔊 g.Idx) (D : FluctuationData T F P ι 𝔊 E)
    (m : ContinuousMultilinearMap ℂ E E') (ν : Seminorm ℝ F) (𝓛 : Set P)
    (κ E₀ εV t κ₁ δI M Xsup : ℝ)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W)
    (Γ : QuadraticForm ℝ (T → F)) (Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)) (l : P)
    (Λ : Finset G.Idx) : Prop
    extends IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA,
      IsBackgroundOperatorsAt c K O κ₁ 𝓛 γf (cA / M ^ 4) CB Γ Tr l where
  /-- The numbers `c_A`, `C_A` have the property of `lem:activity-term`. -/
  isActivityTermConstants : IsActivityTermConstants.{0} c γf CB cA CA
  /-- `γ_f > 0`. -/
  γf_pos : 0 < γf
  /-- The grid `π_n` is nested in `π_{n+1}`. -/
  side_dvd : g.side ∣ G.side
  /-- The geometry is proper. -/
  isProper : K.IsProper
  /-- The geometry is connected. -/
  isConnected : K.IsConnected
  /-- The parameter `λ` lies in `𝓛`. -/
  param_mem : l ∈ 𝓛
  /-- The form `Γ` is positive definite. -/
  posDef : Γ.PosDef
  /-- The cover of every domain meets `Λ`. -/
  not_disjoint_cover_domainCubes : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ
  /-- The cover of the ends of every bond meets `Λ`. -/
  not_disjoint_cover_endCubes : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ

namespace IsFluctuationIdentitySetting

variable {c : FibrePairing F W} {γf CB cA CA : ℝ} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)} {Λ : Finset G.Idx}

/-- **The setting of `lem:fluctuation-identity` for the data with the marked factors `𝒳_{f G'}`**:
it holds if it holds for the data and the product `m'` of these marked factors is bounded by
`X'_sup` below the threshold (`IsActivitySetting.comapMarks`); the other hypotheses do not read
the marks. -/
theorem comapMarks
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    {𝔊' E'' : Type*} [Fintype 𝔊'] [NormedAddCommGroup E''] [NormedSpace ℂ E''] (f : 𝔊' → 𝔊)
    {m' : ContinuousMultilinearMap ℂ (fun x ↦ E (f x)) E''} {Xsup' : ℝ}
    (hm' : ∀ l ∈ 𝓛, ∀ A : T → F, (∀ G, ∀ b ∈ D.markedBonds (f G), ν (A b) < t) →
      ‖m' fun G ↦ D.marked (f G) l A‖ ≤ Xsup') :
    IsFluctuationIdentitySetting c γf CB cA CA (K.comapMarks f) (D.comapMarks f) m' ν 𝓛 κ E₀ εV t
      κ₁ δI M Xsup' O Γ Tr l Λ where
  toIsActivitySetting := h.toIsActivitySetting.comapMarks f hm'
  toIsBackgroundOperatorsAt := h.toIsBackgroundOperatorsAt.comapMarks f
  isActivityTermConstants := h.isActivityTermConstants
  γf_pos := h.γf_pos
  side_dvd := h.side_dvd
  isProper := h.isProper.comapMarks f
  isConnected := h.isConnected.comapMarks f
  param_mem := h.param_mem
  posDef := h.posDef
  not_disjoint_cover_domainCubes := h.not_disjoint_cover_domainCubes
  not_disjoint_cover_endCubes := h.not_disjoint_cover_endCubes

/-- **The setting of `lem:fluctuation-identity` for the data without marks**: the data and the
geometry with the marks of the empty subset of `𝔊` and the empty product `1`, bounded by
`X_sup = 1` (`IsActivitySetting.restrictMarks_empty`). -/
theorem restrictMarks_empty
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ) :
    IsFluctuationIdentitySetting c γf CB cA CA (K.restrictMarks ∅) (D.restrictMarks ∅)
      (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun x : (∅ : Set 𝔊) ↦ E x) (1 : ℂ)) ν 𝓛 κ E₀ εV
      t κ₁ δI M 1 O Γ Tr l Λ :=
  h.comapMarks Subtype.val h.toIsActivitySetting.restrictMarks_empty.norm_marked_le

/-- **The fluctuation integral commutes with continuous linear maps of the product of the marked
factors** in the setting of `lem:fluctuation-identity`: `𝖨` with `L ∘ m` is `L` of `𝖨` with `m`
(`FluctuationData.integral_compContinuousMultilinearMap`, the integrand being integrable by the
bounds of the data). -/
theorem integral_compContinuousMultilinearMap [∀ G, FiniteDimensional ℂ (E G)]
    [∀ G, BorelSpace (E G)] [CompleteSpace E']
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ)
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [CompleteSpace E'']
    (L : E' →L[ℂ] E'') :
    D.integral (L.compContinuousMultilinearMap m) Γ l = L (D.integral m Γ l) :=
  D.integral_compContinuousMultilinearMap m L Γ l
    (h.isData.integrable_integrand_gaussianOfForm m h.param_mem h.posDef)

end IsFluctuationIdentitySetting

end Setting

section Polymers

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)} {Λ : Finset G.Idx}

/-! ### The marked and the unmarked classes -/

namespace IsActivityTermConstants

/-- **`𝖧(Z) = (Π_C 𝖧_∅(C)) • 𝖧(X)`** (Core, the proof of `lem:fluctuation-identity`(iv), from
(iii)): for a union `Z ⊇ D^#` of cubes of `π_{n+1}` and data with marks, the activity of `Z` is the
product of the activities `𝖧_∅(C)` of the data without marks of the linked classes `C` of `Z`
without marks (which are polymers) times the activity of the union `X` of the classes with marks,
under the hypotheses of `activity_union_of_separated`.  `Z` is the union of `X` and of the classes
without marks, which share no cube and no wall with `X` and contain no set `D_G`. -/
theorem activity_eq_smul_activity_sup_markedClasses [Nonempty 𝔊]
    (hc : IsActivityTermConstants.{0} c γf CB cA CA) (hγ : 0 < γf)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hg : g.side ∣ G.side)
    (hK : K.IsProper) (hKc : K.IsConnected)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {Z : Finset G.Idx}
    (hZ : ∀ x, K.markedCover g G x ⊆ Z) :
    activity g G (D.paramTerm K m c O l 0) Z =
      (∏ C ∈ Cubes.unmarkedClasses (K.markedCover g G) Z,
          D.vacuumActivity g G K c O l 0 C) •
        activity g G (D.paramTerm K m c O l 0)
          ((Cubes.markedClasses (K.markedCover g G) Z).sup id) := by
  classical
  have hne := hK.markedCover_nonempty (g := g) (G := G)
  set X := (Cubes.markedClasses (K.markedCover g G) Z).sup id
  set Y := (Cubes.unmarkedClasses (K.markedCover g G) Z).sup id
  have hXY : X ∪ Y = Z := Cubes.sup_markedClasses_union_sup_unmarkedClasses _ _
  have hYc : Cubes.components Y = Cubes.unmarkedClasses (K.markedCover g G) Z := by
    rw [Cubes.components_eq_parts_componentsIn]
    exact parts_componentsIn_sup (Cubes.isComponentFamily_unmarkedClasses hZ)
  obtain ⟨x⟩ := ‹Nonempty 𝔊›
  have hX : X.Nonempty := (hne x).mono (Cubes.subset_sup_markedClasses hZ hne x)
  rcases Y.eq_empty_or_nonempty with hY | hY
  · rw [← hYc, hY, Cubes.components_empty, prod_empty, one_smul]
    conv_lhs => rw [← hXY, hY, union_empty]
  -- the marks of `X`, and none for the classes without marks
  have h := hc.activity_union_of_separated (e := Equiv.sumEmpty 𝔊 (∅ : Set 𝔊)) (m₁ := m)
    (m₂ := ContinuousMultilinearMap.constOfIsEmpty ℂ _ 1)
    (J := (ContinuousLinearMap.lsmul ℂ ℂ).flip) hγ hS hg hK hKc
    (Cubes.separated_sup_markedClasses_sup_unmarkedClasses _ Z) hX hY
    (fun i ↦ Cubes.subset_sup_markedClasses hZ hne i) (fun j ↦ isEmptyElim j)
    (fun x ↦ (one_smul ℂ (m x)).symm) hO hcl hl
  have h₀ := hc.activity_eq_prod_components hγ hS.restrictMarks_empty hg (hK.comapMarks _)
    (hKc.comapMarks _) (fun _ ↦ ContinuousMultilinearMap.constOfIsEmpty_apply _ _ _ _) hO
    (hcl.comapMarks _) hl hY
  conv_lhs => rw [← hXY]
  rw [h, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  have h₁ : D.vacuumActivity g G K c O l 0 Y = ∏ C ∈ Cubes.unmarkedClasses
      (K.markedCover g G) Z, D.vacuumActivity g G K c O l 0 C := hYc ▸ h₀
  have h₂ := congrArg (activity g G · Y) (FluctuationData.paramTerm_comapMarks_of_isEmpty D K
    (Equiv.sumEmpty 𝔊 (∅ : Set 𝔊) ∘ Sum.inr) Subtype.val c O l 0)
  exact congrArg₂ (· • ·) (h₂.trans h₁) rfl

open scoped Classical in
/-- **The sum of the activities by the marked and the unmarked classes** (Core, the proof of
`lem:fluctuation-identity`(iv)): `Σ_Z 𝖧(Z)` is the sum over the unions `Z ⊇ D^#` whose linked
classes without marks are polymers which meet `Λ` of `(Π_C 𝖧_∅(C)) • 𝖧(X)`, the product over the
classes `C` of `Z` without marks and `X` the union of those with marks
(`activity_eq_smul_activity_sup_markedClasses`); the other terms vanish
(`FluctuationData.activity_paramTerm_eq_zero_of_not_subset`,
`FluctuationData.vacuumActivity_eq_zero_of_disjoint`). -/
theorem sum_activity_eq_sum_markedClasses [Nonempty 𝔊]
    (hc : IsActivityTermConstants.{0} c γf CB cA CA) (hγ : 0 < γf)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hg : g.side ∣ G.side)
    (hK : K.IsProper) (hKc : K.IsConnected)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {Λ : Finset G.Idx}
    (hY : ∀ y, ¬Disjoint (CubeGrid.cover g G (K.domainCubes y)) Λ)
    (hB : ∀ b, ¬Disjoint (CubeGrid.cover g G (K.endCubes b)) Λ) :
    ∑ Z : Finset G.Idx, activity g G (D.paramTerm K m c O l 0) Z =
      ∑ Z with (∀ x, K.markedCover g G x ⊆ Z) ∧
          Cubes.unmarkedClasses (K.markedCover g G) Z ⊆ Cubes.polymersMeeting Λ,
        (∏ C ∈ Cubes.unmarkedClasses (K.markedCover g G) Z,
            D.vacuumActivity g G K c O l 0 C) •
          activity g G (D.paramTerm K m c O l 0)
            ((Cubes.markedClasses (K.markedCover g G) Z).sup id) := by
  refine (sum_filter_of_ne fun Z _ hZ ↦ ?_).symm.trans
    (sum_congr rfl fun Z hZ ↦ hc.activity_eq_smul_activity_sup_markedClasses hγ hS hg hK hKc hO
      hcl hl (mem_filter.1 hZ).2.1)
  have hD : ∀ x, K.markedCover g G x ⊆ Z := by_contra fun h ↦
    hZ (D.activity_paramTerm_eq_zero_of_not_subset K m c O l 0 h)
  refine ⟨hD, fun C hC ↦ by_contra fun hCP ↦ hZ ?_⟩
  have hconn := Cubes.isConn_of_mem_components (Cubes.unmarkedClasses_subset_components hD hC)
  rw [hc.activity_eq_smul_activity_sup_markedClasses hγ hS hg hK hKc hO hcl hl hD,
    prod_eq_zero hC (D.vacuumActivity_eq_zero_of_disjoint K c O l 0 hg hKc hY hB hconn
      (not_not.1 fun h ↦ hCP (Cubes.mem_polymersMeeting.2 ⟨hconn, h⟩))), zero_smul]

end IsActivityTermConstants

/-! ### `eq:marked-polymer-sum` -/

namespace IsFluctuationIdentitySetting

open scoped Classical in
/-- **`eq:marked-polymer-sum`** (Core, `lem:fluctuation-identity`(iv)): in the setting of
`lem:fluctuation-identity` (`IsFluctuationIdentitySetting`), for data with marked factors, the
fluctuation integral at the background is the sum over the pairs `(𝔐, 𝒵)` of a family `𝔐` of
pairwise compatible marked polymers whose sets `𝔊(M)` form a partition of the marks
(`Cubes.IsMarkedFamily`, for the sets `D_G` on the grid `π_{n+1}`) and a family `𝒵` of pairwise
compatible polymers which meet `Λ` and are compatible with every member of `𝔐`
(`Cubes.IsCompatibleFamily`), of `(Π_{Z ∈ 𝒵} 𝖧_∅(Z)) • 𝖧(⋃ 𝔐)`: `𝖧_∅` the activities of the
data without marks (`FluctuationData.vacuumActivity`), `𝖧(⋃ 𝔐)` the activity of the union of
the members of `𝔐`, in the place of the Core's `⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`, to which it is equal by
`lem:fluctuation-identity`(iii).  The form with the Core's tensor product, with or without marks,
is `integral_eq_sum_markedPairs_glueAlong` (`Core/ActivityProduct.lean`).

The marks are nonempty: without marks `𝔐 = ∅` is the only family, and `𝖧(⋃ ∅) = 𝖧(∅) = 0`
while the Core's empty tensor product is `1`.  The representation is then
`eq:fluctuation-polymers` (`IsActivityTermConstants.integral_eq_polymerSum`) for `m = 1`; in
general `𝖨 = 𝖨_∅ • m() = Ξ(∅) • m()` (`FluctuationData.integral_eq_vacuumIntegral_smul`,
`integral_eq_xim_empty_smul`). -/
theorem integral_eq_sum_markedPairs [Nonempty 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ) :
    D.integral m Γ l = ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
      ∑ 𝒵 ∈ (Cubes.polymersMeeting Λ).powerset with Cubes.IsCompatibleFamily 𝔐 𝒵,
        (∏ Z ∈ 𝒵, D.vacuumActivity g G K c O l 0 Z) •
          activity g G (D.paramTerm K m c O l 0) (𝔐.sup id) := by
  have hM : K.markedUnion univ ≠ ∅ := by
    rw [Ne, h.isProper.markedUnion_eq_empty_iff]
    exact univ_nonempty.ne_empty
  have hc := h.isActivityTermConstants
  rw [hc.integral_eq_sum_activity_of_markedUnion_ne_empty h.toIsActivitySetting
      h.toIsBackgroundExpansionOperatorsAt h.param_mem h.posDef hM,
    hc.sum_activity_eq_sum_markedClasses h.γf_pos h.toIsActivitySetting h.side_dvd h.isProper
      h.isConnected h.isBackgroundActivityOperators h.isClassLocal h.param_mem
      h.not_disjoint_cover_domainCubes h.not_disjoint_cover_endCubes]
  exact Cubes.sum_markedClasses_eq_sum_isMarkedFamily h.isProper.markedCover_nonempty _
    fun 𝔐 𝒵 ↦ (∏ Z ∈ 𝒵, D.vacuumActivity g G K c O l 0 Z) •
      activity g G (D.paramTerm K m c O l 0) (𝔐.sup id)

open scoped Classical in
/-- **`𝖨 = Σ_𝔐 Ξ(𝔐) 𝖧(⋃ 𝔐)`** (Core, the proof of `lem:marked-expansion`: "by
`lem:fluctuation-identity`(iv), grouping the pairs `(𝔐, 𝒵)` of `eq:marked-polymer-sum` by `𝔐`"):
in the setting of `lem:fluctuation-identity`, the fluctuation integral is the sum over the families
`𝔐` of marked polymers of the polymer sum `Ξ(𝔐)` of the activities `𝖧_∅` over the polymers
which meet `Λ` and are compatible with every member of `𝔐`, times `c(𝔐) = 𝖧(⋃ 𝔐)`.  The Core's
`c(𝔐)` is `⊗_{M ∈ 𝔐} 𝖧_{𝔊(M)}(M)`: that form, with or without marks, is
`integral_eq_sum_xim_smul_glueAlong` (`Core/ActivityProduct.lean`). -/
theorem integral_eq_sum_polymerSum_smul [Nonempty 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ) :
    D.integral m Γ l = ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
      Cubes.polymerSum (Cubes.compatibleWith (Cubes.polymersMeeting Λ) 𝔐)
          (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) •
        activity g G (D.paramTerm K m c O l 0) (𝔐.sup id) := by
  rw [h.integral_eq_sum_markedPairs]
  refine sum_congr rfl fun 𝔐 _ ↦ ?_
  rw [← sum_smul, Cubes.sum_isCompatibleFamily_eq_polymerSum _
    fun _ ↦ Cubes.isConn_of_mem_polymersMeeting]

open scoped Classical in
/-- **`𝖨 = Σ_𝔐 Ξ(𝔐) 𝖧(⋃ 𝔐)` with upstream's `Ξ(𝔐)`** (`CoreLean.PolymerGrid.Xim`): the
representation `I = Σ_𝔐 Ξ(𝔐) c(𝔐)` which upstream's `CoreLean.PolymerGrid.marked_expansion`
takes, with `c(𝔐) = 𝖧(⋃ 𝔐)`, in the setting of `lem:fluctuation-identity`
(`integral_eq_sum_polymerSum_smul`). -/
theorem integral_eq_sum_xim_smul [Nonempty 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ) :
    D.integral m Γ l = ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
      CoreLean.PolymerGrid.Xim (Cubes.polymersMeeting Λ)
          (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) 𝔐 •
        activity g G (D.paramTerm K m c O l 0) (𝔐.sup id) := by
  simp_rw [Cubes.xim_eq_polymerSum_compatibleWith]
  exact h.integral_eq_sum_polymerSum_smul

omit [CompleteSpace E'] in
/-- **`𝖨_∅ = Ξ(∅)`** (Core, the proof of `lem:marked-expansion`: "by the same lemma for the data
without marked factors, `𝖨_∅ = Ξ(∅)`"), for the restriction of marked data: in the setting of
`lem:fluctuation-identity`, the fluctuation integral `𝖨_∅` of the data `D` without its marked
factors (`FluctuationData.vacuumIntegral`) is upstream's `Ξ(∅)` (`CoreLean.PolymerGrid.Xim`) of
their activities `𝖧_∅` on the polymers which meet `Λ` (`eq:fluctuation-polymers`,
`IsActivityTermConstants.integral_eq_polymerSum`, for the setting without marks
`restrictMarks_empty`). -/
theorem vacuumIntegral_eq_xim_empty
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ) :
    D.vacuumIntegral Γ l = CoreLean.PolymerGrid.Xim (Cubes.polymersMeeting Λ)
      (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) ∅ := by
  have h₀ := h.restrictMarks_empty
  rw [Cubes.xim_eq_polymerSum_compatibleWith, Cubes.compatibleWith_empty]
  exact h.isActivityTermConstants.integral_eq_polymerSum h.γf_pos h₀.toIsActivitySetting
    h.side_dvd h₀.isProper h₀.isConnected
    (fun _ ↦ ContinuousMultilinearMap.constOfIsEmpty_apply _ _ _ _) h₀.toIsBackgroundOperatorsAt
    h.param_mem h.posDef h.not_disjoint_cover_domainCubes h.not_disjoint_cover_endCubes

/-- **`𝖨 = Ξ(∅) • m()` without marks** (Core, `eq:marked-polymer-sum` for `𝔊 = ∅`: "for
`𝔊 = ∅` this is `eq:fluctuation-polymers` with `𝖧 = 𝖧_∅`"): in the setting of
`lem:fluctuation-identity`, for data without marks and any product `m` of the empty family of
marked factors, the fluctuation integral is upstream's `Ξ(∅)` of the activities `𝖧_∅` on the
polymers which meet `Λ`, times the constant `m()`
(`FluctuationData.integral_eq_vacuumIntegral_smul`, `vacuumIntegral_eq_xim_empty`). -/
theorem integral_eq_xim_empty_smul [IsEmpty 𝔊]
    (h : IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ) :
    D.integral m Γ l = CoreLean.PolymerGrid.Xim (Cubes.polymersMeeting Λ)
      (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) ∅ • m isEmptyElim := by
  rw [D.integral_eq_vacuumIntegral_smul, h.vacuumIntegral_eq_xim_empty]

end IsFluctuationIdentitySetting

end Polymers

end CoreLean.WilsonLoop
