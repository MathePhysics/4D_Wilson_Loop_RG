module

public import CoreLean.WilsonLoop.Core.ActivityTerm

/-!
# Relabelling the marks of the activities — `lem:fluctuation-identity`, `lem:odd-factors`

The Core's `lem:fluctuation-identity` (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares the
activities of the data with the marked factors of a sub-family `𝔊(C)` of the marks with those of the
data, and the proof of `lem:odd-factors` replaces the factors of `𝔊'` by a single factor with the
support `D = ⋃ D_G` and the values `𝒳_{𝔊'}`.  Both replace the marks of the data and of the
geometry: `FluctuationData.withMarks` and `FluctuationGeometry.withMarks`, of which the marks
`f G'`, `G' ∈ 𝔊'` (`FluctuationData.comapMarks`, `FluctuationGeometry.comapMarks`) are a case.
This file shows that the sets `Y₀(𝐃)`, `Z₀(𝐃, P)`, the integrand `𝖥(Z₀)` and the functions
`f(Z₀; s)` depend on the marks through the union `D^#` of the sets `D_G` and the product `𝒳` of
the marked factors only, so that relabelling the marks along a surjective `f` changes none of them
if the product of the marked factors is unchanged, and that the setting of `lem:activity-term`
passes to every relabelling of the marks.

## Main definitions

* `FluctuationGeometry.withMarks`, `FluctuationData.withMarks`: the geometry and the data with
  other marks, and the cut-offs, the potentials, the domains and the bonds of the given ones.

## Main statements

* `FluctuationGeometry.baseUnion_withMarks`, `pairUnion_withMarks`, `outerBonds_withMarks`,
  `pairsOf_withMarks`: the sets of the expansion and the pairs of a union depend on the marks
  through `D^#` only; `baseUnion_comapMarks`, …, `pairsOf_comapMarks`: they do not change under a
  surjective relabelling of the marks; `markedUnion_univ_restrictMarks`: `D^#` of the data with
  the marks of `𝔊'` is `D^#(𝔊')`.
* `FluctuationData.resummedTerm_withMarks`, `FluctuationData.paramTerm_withMarks`: nor do
  `𝖥(Z₀; A)` and `f(Z₀; s)`, for the same `D^#` and the same product of the marked factors;
  `resummedTerm_comapMarks`, `paramTerm_comapMarks`: the case of a surjective relabelling.
* `IsActivitySetting.comapMarks`, `IsActivitySetting.exists_comapMarks`: the setting of
  `lem:activity-term` for the data with the marks `f G'`, with any product of the marked factors.

## References

* Core, `lem:fluctuation-identity` (the data `𝔊(C)`), the proof of `lem:odd-factors`,
  `def:fluctuation-activities`(ii)–(iv), `def:fluctuation-data`(iii), `lem:activity-term`.
-/

@[expose] public section

open Finset Function

noncomputable section

namespace CoreLean.WilsonLoop

namespace FluctuationGeometry

variable {T ι 𝔊 𝔊' Q : Type*}

/-- **The geometry with the sets `D_{G'} = M G'`**, `G' ∈ 𝔊'`, and the domains and the bonds of
`K`: the geometry of data whose marked factors are replaced (`FluctuationData.withMarks`).  The
geometry with the marks `f G'` is the case `M = K.markedCubes ∘ f` (`comapMarks_eq_withMarks`). -/
@[simps]
def withMarks (K : FluctuationGeometry T ι 𝔊 Q) (M : 𝔊' → Finset Q) :
    FluctuationGeometry T ι 𝔊' Q :=
  { K with markedCubes := M }

/-- The geometry with the marks `f G'` is the geometry with the sets `D_{f G'}`. -/
theorem comapMarks_eq_withMarks (K : FluctuationGeometry T ι 𝔊 Q) (f : 𝔊' → 𝔊) :
    K.comapMarks f = K.withMarks (K.markedCubes ∘ f) :=
  rfl

/-- In the geometry with the sets `M G'`, the union of the sets of the marks of `s` is
`⋃_{G' ∈ s} M G'`. -/
@[simp]
theorem markedUnion_withMarks [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)
    (M : 𝔊' → Finset Q) (s : Finset 𝔊') : (K.withMarks M).markedUnion s = s.biUnion M :=
  rfl

variable [Fintype T] [Fintype 𝔊] [Fintype 𝔊'] [DecidableEq Q] {K : FluctuationGeometry T ι 𝔊 Q}
  {M : 𝔊' → Finset Q}

omit [Fintype T] in
/-- **`Y₀(𝐃)` depends on the marks through `D^#` only.** -/
theorem baseUnion_withMarks (hM : (K.withMarks M).markedUnion univ = K.markedUnion univ)
    (𝒟 : Finset ι) : (K.withMarks M).baseUnion 𝒟 = K.baseUnion 𝒟 := by
  rw [baseUnion, baseUnion, hM]
  rfl

/-- The bonds with an end outside `Y₀(𝐃)` depend on the marks through `D^#` only. -/
theorem outerBonds_withMarks (hM : (K.withMarks M).markedUnion univ = K.markedUnion univ)
    (𝒟 : Finset ι) : (K.withMarks M).outerBonds 𝒟 = K.outerBonds 𝒟 := by
  rw [outerBonds, outerBonds, baseUnion_withMarks hM]
  rfl

omit [Fintype T] in
/-- **`Z₀(𝐃, P)` depends on the marks through `D^#` only.** -/
theorem pairUnion_withMarks (hM : (K.withMarks M).markedUnion univ = K.markedUnion univ)
    (𝒟 : Finset ι) (P : Finset T) : (K.withMarks M).pairUnion 𝒟 P = K.pairUnion 𝒟 P := by
  rw [pairUnion, pairUnion, baseUnion_withMarks hM]
  rfl

/-- **The pairs `(𝐃, P)` of `Z₀` depend on the marks through `D^#` only.** -/
theorem pairsOf_withMarks [DecidableEq T] [Fintype ι]
    (hM : (K.withMarks M).markedUnion univ = K.markedUnion univ) (Z₀ : Finset Q) :
    (K.withMarks M).pairsOf Z₀ = K.pairsOf Z₀ := by
  ext
  simp [outerBonds_withMarks hM, pairUnion_withMarks hM]

/-- The sum over the pairs of `Z₀` depends on the marks through `D^#` only. -/
theorem pairSum_withMarks [DecidableEq T] [Fintype ι]
    (hM : (K.withMarks M).markedUnion univ = K.markedUnion univ) {N : Type*} [AddCommMonoid N]
    (F : Finset ι → Finset T → N) (Z₀ : Finset Q) :
    (K.withMarks M).pairSum F Z₀ = K.pairSum F Z₀ := by
  rw [pairSum_def, pairSum_def, pairsOf_withMarks hM]

omit [Fintype T] in
/-- **`D^#` does not change under a surjective relabelling of the marks.** -/
theorem markedUnion_univ_comapMarks {f : 𝔊' → 𝔊} (hf : Surjective f) :
    (K.comapMarks f).markedUnion univ = K.markedUnion univ := by
  rw [comapMarks_eq_withMarks, markedUnion_withMarks, markedUnion]
  ext
  simp [hf.exists]

omit [Fintype T] [Fintype 𝔊] in
/-- **`D^#` of the geometry with the marks of a finite set `𝔊'` of marks is `D^#(𝔊')`.** -/
theorem markedUnion_univ_restrictMarks (s : Finset 𝔊) :
    (K.restrictMarks (s : Set 𝔊)).markedUnion univ = K.markedUnion s := by
  classical
  simp [markedUnion_comapMarks]

variable {f : 𝔊' → 𝔊}

omit [Fintype T] in
/-- **`Y₀(𝐃)` does not change under a surjective relabelling of the marks**: `D^#` is the same. -/
@[simp]
theorem baseUnion_comapMarks (hf : Surjective f) (𝒟 : Finset ι) :
    (K.comapMarks f).baseUnion 𝒟 = K.baseUnion 𝒟 :=
  baseUnion_withMarks (markedUnion_univ_comapMarks hf) 𝒟

/-- The bonds with an end outside `Y₀(𝐃)` do not change under a surjective relabelling of the
marks. -/
@[simp]
theorem outerBonds_comapMarks (hf : Surjective f) (𝒟 : Finset ι) :
    (K.comapMarks f).outerBonds 𝒟 = K.outerBonds 𝒟 :=
  outerBonds_withMarks (markedUnion_univ_comapMarks hf) 𝒟

omit [Fintype T] in
/-- **`Z₀(𝐃, P)` does not change under a surjective relabelling of the marks.** -/
@[simp]
theorem pairUnion_comapMarks (hf : Surjective f) (𝒟 : Finset ι) (P : Finset T) :
    (K.comapMarks f).pairUnion 𝒟 P = K.pairUnion 𝒟 P :=
  pairUnion_withMarks (markedUnion_univ_comapMarks hf) 𝒟 P

variable [DecidableEq T] [Fintype ι]

/-- **The pairs `(𝐃, P)` of `Z₀` do not change under a surjective relabelling of the marks.** -/
@[simp]
theorem pairsOf_comapMarks (hf : Surjective f) (Z₀ : Finset Q) :
    (K.comapMarks f).pairsOf Z₀ = K.pairsOf Z₀ :=
  pairsOf_withMarks (markedUnion_univ_comapMarks hf) Z₀

/-- The sum over the pairs of `Z₀` does not change under a surjective relabelling of the marks. -/
@[simp]
theorem pairSum_comapMarks (hf : Surjective f) {N : Type*} [AddCommMonoid N]
    (F : Finset ι → Finset T → N) (Z₀ : Finset Q) :
    (K.comapMarks f).pairSum F Z₀ = K.pairSum F Z₀ :=
  pairSum_withMarks (markedUnion_univ_comapMarks hf) F Z₀

end FluctuationGeometry

namespace FluctuationData

variable {T F P ι 𝔊 𝔊' Q E' : Type*} {E : 𝔊 → Type*} {E'' : 𝔊' → Type*}

/-- **The data with the marked factors `X G'` on the bonds `S G'`**, `G' ∈ 𝔊'`, and the cut-offs
and the potentials of `D` (Core, the proof of `lem:odd-factors`: the data with the marked factors
replaced).  The data with the marks `f G'` are the case `S = D.markedBonds ∘ f`,
`X = D.marked ∘ f` (`comapMarks_eq_withMarks`). -/
@[simps]
def withMarks (D : FluctuationData T F P ι 𝔊 E) (S : 𝔊' → Finset T)
    (X : (G' : 𝔊') → P → (T → F) → E'' G') : FluctuationData T F P ι 𝔊' E'' where
  cutoff := D.cutoff
  potential := D.potential
  markedBonds := S
  marked := X

/-- The data with the marks `f G'` are the data with the marked factors `𝒳_{f G'}` on the bonds
of `f G'`. -/
theorem comapMarks_eq_withMarks (D : FluctuationData T F P ι 𝔊 E) (f : 𝔊' → 𝔊) :
    D.comapMarks f = D.withMarks (D.markedBonds ∘ f) fun x ↦ D.marked (f x) :=
  rfl

/-- `𝖬_𝐃` does not depend on the marks. -/
@[simp]
theorem mayerTerm_withMarks (D : FluctuationData T F P ι 𝔊 E) (S : 𝔊' → Finset T)
    (X : (G' : 𝔊') → P → (T → F) → E'' G') : (D.withMarks S X).mayerTerm = D.mayerTerm :=
  rfl

variable [Fintype T] [Fintype 𝔊] [Fintype 𝔊'] [DecidableEq Q] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G', NormedAddCommGroup (E'' G')] [∀ G', NormedSpace ℂ (E'' G')]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {D : FluctuationData T F P ι 𝔊 E}
  {K : FluctuationGeometry T ι 𝔊 Q} {m : ContinuousMultilinearMap ℂ E E'} {S : 𝔊' → Finset T}
  {X : (G' : 𝔊') → P → (T → F) → E'' G'} {M : 𝔊' → Finset Q}
  {m' : ContinuousMultilinearMap ℂ E'' E'}

omit [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [∀ G', NormedAddCommGroup (E'' G')] [∀ G', NormedSpace ℂ (E'' G')] in
/-- The factor of the cut-offs of a pair depends on the marks through `D^#` only. -/
theorem cutoffFactor_withMarks (hM : (K.withMarks M).markedUnion univ = K.markedUnion univ)
    (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    (D.withMarks S X).cutoffFactor (K.withMarks M) 𝒟 B A = D.cutoffFactor K 𝒟 B A := by
  rw [cutoffFactor, cutoffFactor, FluctuationGeometry.baseUnion_withMarks hM]
  rfl

/-- The term of a pair depends on the marks through `D^#` and the product of the marked factors
only. -/
theorem pairTerm_withMarks (hM : (K.withMarks M).markedUnion univ = K.markedUnion univ)
    (hm : ∀ l A, (m' fun x ↦ X x l A) = m fun G ↦ D.marked G l A) (l : P) (𝒟 : Finset ι)
    (B : Finset T) (A : T → F) :
    (D.withMarks S X).pairTerm (K.withMarks M) m' l 𝒟 B A = D.pairTerm K m l 𝒟 B A := by
  rw [pairTerm_def, pairTerm_def, cutoffFactor_withMarks hM, ← hm]
  rfl

variable [Fintype ι] [DecidableEq T]

/-- **`𝖥(Z₀; A)` depends on the marks through `D^#` and the product `𝒳` of the marked factors
only**: data and a geometry with other marks have the integrand `𝖥(Z₀; A)` of `D` if their sets
`D_{G'}` have the union `D^#` of `K` and their product `m'` of the marked factors is that of `D`. -/
theorem resummedTerm_withMarks (hM : (K.withMarks M).markedUnion univ = K.markedUnion univ)
    (hm : ∀ l A, (m' fun x ↦ X x l A) = m fun G ↦ D.marked G l A) (l : P) (Z₀ : Finset Q)
    (A : T → F) :
    (D.withMarks S X).resummedTerm (K.withMarks M) m' l Z₀ A = D.resummedTerm K m l Z₀ A := by
  simp only [resummedTerm, FluctuationGeometry.pairSum_withMarks hM, pairTerm_withMarks hM hm]

/-- **`f(Z₀; s)` depends on the marks through `D^#` and the product `𝒳` of the marked factors
only** (Core, the proof of `lem:odd-factors`: "replacing the factors of `𝔊'` by a single factor
with the support `D` and the values `𝒳_{𝔊'}` changes neither the sets `Y₀(𝐃)`, `Z₀`, and `Z` nor
the terms"). -/
theorem paramTerm_withMarks {W Q' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (hM : (K.withMarks M).markedUnion univ = K.markedUnion univ)
    (hm : ∀ l A, (m' fun x ↦ X x l A) = m fun G ↦ D.marked G l A) (c : FibrePairing F W)
    (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (l : P) (μ : (T → F) × (T → F)) :
    (D.withMarks S X).paramTerm (K.withMarks M) m' c O l μ = D.paramTerm K m c O l μ := by
  funext Z₀ s
  rw [paramTerm_def, paramTerm_def, funext (resummedTerm_withMarks hM hm l Z₀)]
  rfl

variable {f : 𝔊' → 𝔊} {m' : ContinuousMultilinearMap ℂ (fun x ↦ E (f x)) E'}

omit [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [∀ G', NormedAddCommGroup (E'' G')] [∀ G', NormedSpace ℂ (E'' G')] [Fintype ι]
  [DecidableEq T] in
/-- The factor of the cut-offs of a pair does not change under a surjective relabelling of the
marks. -/
@[simp]
theorem cutoffFactor_comapMarks (hf : Surjective f) (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    (D.comapMarks f).cutoffFactor (K.comapMarks f) 𝒟 B A = D.cutoffFactor K 𝒟 B A :=
  cutoffFactor_withMarks (FluctuationGeometry.markedUnion_univ_comapMarks hf) 𝒟 B A

omit [∀ G', NormedAddCommGroup (E'' G')] [∀ G', NormedSpace ℂ (E'' G')] [Fintype ι]
  [DecidableEq T] in
/-- The term of a pair does not change under a surjective relabelling of the marks, if the product
`m'` of the marked factors is that of `D`. -/
theorem pairTerm_comapMarks (hf : Surjective f)
    (hm : ∀ l A, (m' fun x ↦ D.marked (f x) l A) = m fun G ↦ D.marked G l A) (l : P)
    (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    (D.comapMarks f).pairTerm (K.comapMarks f) m' l 𝒟 B A = D.pairTerm K m l 𝒟 B A :=
  pairTerm_withMarks (FluctuationGeometry.markedUnion_univ_comapMarks hf) hm l 𝒟 B A

omit [∀ G', NormedAddCommGroup (E'' G')] [∀ G', NormedSpace ℂ (E'' G')] in
/-- **Relabelling the marks**: the data and the geometry with the marks `f G'`, `G' ∈ 𝔊'`, for a
surjective `f`, have the integrand `𝖥(Z₀; A)` of `D` if their product `m'` of the marked factors
is that of `D`. -/
theorem resummedTerm_comapMarks (hf : Surjective f)
    (hm : ∀ l A, (m' fun x ↦ D.marked (f x) l A) = m fun G ↦ D.marked G l A) (l : P)
    (Z₀ : Finset Q) (A : T → F) :
    (D.comapMarks f).resummedTerm (K.comapMarks f) m' l Z₀ A = D.resummedTerm K m l Z₀ A :=
  resummedTerm_withMarks (FluctuationGeometry.markedUnion_univ_comapMarks hf) hm l Z₀ A

omit [∀ G', NormedAddCommGroup (E'' G')] [∀ G', NormedSpace ℂ (E'' G')] in
/-- **Relabelling the marks**: the data and the geometry with the marks `f G'`, `G' ∈ 𝔊'`, for a
surjective `f`, have the functions `f(Z₀; s)` of `D` if their product `m'` of the marked factors
is that of `D`. -/
theorem paramTerm_comapMarks {W Q' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (hf : Surjective f)
    (hm : ∀ l A, (m' fun x ↦ D.marked (f x) l A) = m fun G ↦ D.marked G l A)
    (c : FibrePairing F W) (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (l : P)
    (μ : (T → F) × (T → F)) :
    (D.comapMarks f).paramTerm (K.comapMarks f) m' c O l μ = D.paramTerm K m c O l μ :=
  paramTerm_withMarks (FluctuationGeometry.markedUnion_univ_comapMarks hf) hm c O l μ

end FluctuationData

namespace IsActivitySetting

variable {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ} {𝔊' E'' : Type*} [Fintype 𝔊'] [NormedAddCommGroup E'']
  [NormedSpace ℂ E'']

/-- **The setting of `lem:activity-term` for the data with the marked factors `𝒳_{f G'}`**: it
holds if it holds for the data and the product `m'` of these marked factors is bounded by `X'_sup`
below the threshold. -/
theorem comapMarks (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (f : 𝔊' → 𝔊)
    {m' : ContinuousMultilinearMap ℂ (fun x ↦ E (f x)) E''} {Xsup' : ℝ}
    (hm' : ∀ l ∈ 𝓛, ∀ A : T → F, (∀ G, ∀ b ∈ D.markedBonds (f G), ν (A b) < t) →
      ‖m' fun G ↦ D.marked (f G) l A‖ ≤ Xsup') :
    IsActivitySetting (K.comapMarks f) (D.comapMarks f) m' ν 𝓛 κ E₀ εV t κ₁ δI M Xsup' cA CA where
  toIsCoreGeometry := h.toIsCoreGeometry.comapMarks f
  toActivityConditions := h.toActivityConditions
  isData := h.isData.comapMarks f
  isMarkedOn G := h.isMarkedOn (f G)
  isOpen := h.isOpen
  E₀_pos := h.E₀_pos
  εV_pos := h.εV_pos
  t_pos := h.t_pos
  le_norm := h.le_norm
  norm_marked_le := hm'

/-- **The setting of `lem:activity-term` passes to every relabelling of the marks**, with any
product `m'` of the marked factors: the marked factors are bounded below the threshold
(`def:fluctuation-data`(iii)), hence so is their product, by some `X'_sup`. -/
theorem exists_comapMarks (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (f : 𝔊' → 𝔊) (m' : ContinuousMultilinearMap ℂ (fun x ↦ E (f x)) E'') :
    ∃ Xsup', IsActivitySetting (K.comapMarks f) (D.comapMarks f) m' ν 𝓛 κ E₀ εV t κ₁ δI M Xsup'
      cA CA :=
  let ⟨_, hC⟩ := (h.isData.comapMarks f).exists_norm_map_marked_le (m := m')
  ⟨_, h.comapMarks f hC⟩

/-- **The setting of `lem:activity-term` for a continuous linear map of the product of the marked
factors**: it holds for `L ∘ m` with the bound `‖L‖ X_sup` if it holds for `m` with `X_sup`. -/
theorem compContinuousMultilinearMap
    (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (L : E' →L[ℂ] E'') :
    IsActivitySetting K D (L.compContinuousMultilinearMap m) ν 𝓛 κ E₀ εV t κ₁ δI M (‖L‖ * Xsup)
      cA CA :=
  { h with
    norm_marked_le := fun l hl A hA ↦ (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h.norm_marked_le l hl A hA) (norm_nonneg L)) }

end IsActivitySetting

end CoreLean.WilsonLoop
