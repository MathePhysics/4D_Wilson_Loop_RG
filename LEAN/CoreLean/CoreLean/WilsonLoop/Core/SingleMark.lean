module

public import CoreLean.WilsonLoop.Core.ActivityMarks
public import CoreLean.WilsonLoop.Core.ActivityParity

@[expose] public section

/-!
# A single marked factor — the proof of `lem:odd-factors`

The Core's proof of `lem:odd-factors` (`Continuum Limit Drafts/BALABAN_CORE.tex`): "The
construction of `def:fluctuation-activities` is linear in the marked factor, and replacing the
factors of `𝔊'` by a single factor with the support `D` and the values `𝒳_{𝔊'}` changes neither the
sets `Y₀(𝐃)`, `Z₀`, and `Z` nor the terms."  This file formalises the two facts:

* the data with a **single marked factor** `𝒳` on a set `D` of cubes (`FluctuationData.singleMark`,
  `FluctuationGeometry.singleMark`), and the **product of the marked factors** as such a factor, on
  `D = D^#` (`FluctuationData.prodMarks`, `FluctuationGeometry.prodMarks`), which has the functions
  `f(Z₀; s)` of the data (`FluctuationData.paramTerm_prodMarks`);
* the **linearity in the single factor**: `𝖥(Z₀)` is linear in `𝒳`, and so is `f(Z₀; s)` where its
  integrals converge (`FluctuationData.paramTerm_singleMark_add`).

## Main definitions

* `FluctuationGeometry.singleMark K X`, `FluctuationGeometry.prodMarks K`: the geometry with one
  mark, whose set is `X`, and `X = D^#`.
* `FluctuationData.singleMark D S X`, `FluctuationData.prodMarks D K m`: the data with one marked
  factor `X` on the bonds `S`, and the product `m (𝒳_G)_G` on the bonds of `S` in `D^#`.
* `FluctuationData.singleProd E'`: the product of a single marked factor, the identity of `E'`.

## Main statements

* `FluctuationData.resummedTerm_prodMarks`, `FluctuationData.paramTerm_prodMarks`: the single
  factor `𝒳 = m (𝒳_G)_G` on `D^#`, with the product the identity, has the integrand `𝖥(Z₀)` and the
  functions `f(Z₀; s)` of the data.
* `FluctuationData.resummedTerm_singleMark_add`, `FluctuationData.resummedTerm_singleMark_smul`,
  `FluctuationData.paramTerm_singleMark_smul`, `FluctuationData.paramTerm_singleMark_add`: `𝖥(Z₀)`
  and `f(Z₀; s)` are linear in the single factor.

## Implementation notes

* **The marks of a single factor** are indexed by `PUnit` (in every universe, so that the single
  factor's data live in the universe of the settings), the space of the factor is its target
  `E'`, and its product is the identity, `FluctuationData.singleProd E'`.
* **The bonds of the product factor** are the bonds of `S` in `D^#`, so that the product factor is
  marked on its set (`FluctuationData.isMarkedOn_prodMarks`); they contain the bonds of the factors
  `𝒳_G` when these are marked on their sets `D_G`.

## References

* Core, the proof of `lem:odd-factors`, `def:fluctuation-activities`, `def:fluctuation-data`(iii).
-/

open MeasureTheory ContinuousLinearMap Finset

noncomputable section

universe v

namespace CoreLean.WilsonLoop

/-- `f(Z₀; s)` is additive in the integrand where its integrals converge. -/
theorem paramIntegral_add {T F W Q Q' ι 𝔊 : Type*} [Fintype T] [DecidableEq T]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W] [DecidableEq Q] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q}
    {c : FibrePairing F W} {O : Finset Q → (Q' → ℂ) → ConditioningOperators T W}
    {a : (T → F) × (T → F)} {Z₀ : Finset Q} {Φ Φ' : (T → F) → E'} {s : Q' → ℂ}
    (h : (O Z₀ s).IsCondIntegrable c (K.bondsIn Z₀)
      (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict a)
      fun A ↦ Φ (extendByZero ℝ F (↑) A))
    (h' : (O Z₀ s).IsCondIntegrable c (K.bondsIn Z₀)
      (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict a)
      fun A ↦ Φ' (extendByZero ℝ F (↑) A)) :
    paramIntegral K c O a Z₀ (fun A ↦ Φ A + Φ' A) s =
      paramIntegral K c O a Z₀ Φ s + paramIntegral K c O a Z₀ Φ' s :=
  ConditioningOperators.condIntegral_add h h'

/-! ### The geometry with a single mark -/

namespace FluctuationGeometry

variable {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q)

/-- **The geometry with a single mark**, whose set is `X`, and the domains and the bonds of `K`. -/
abbrev singleMark (X : Finset Q) : FluctuationGeometry T ι PUnit.{v + 1} Q :=
  K.withMarks fun _ ↦ X

/-- **The geometry of the product of the marked factors** (Core, the proof of `lem:odd-factors`):
a single mark, whose set is `D^# = ⋃_G D_G`. -/
abbrev prodMarks [Fintype 𝔊] [DecidableEq Q] : FluctuationGeometry T ι PUnit.{v + 1} Q :=
  K.singleMark (K.markedUnion univ)

/-- The union `D^#` of the geometry with a single mark is its set. -/
@[simp]
theorem markedUnion_univ_singleMark [DecidableEq Q] (X : Finset Q) :
    (K.singleMark X).markedUnion univ = X := by
  simp

end FluctuationGeometry

/-! ### The data with a single marked factor -/

namespace FluctuationData

/-- **The product of a single marked factor**: the multilinear map of the one mark `PUnit.unit`
which is the identity of the space `E'` of the factor. -/
abbrev singleProd (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℂ E'] :
    ContinuousMultilinearMap ℂ (fun _ : PUnit.{v + 1} ↦ E') E' :=
  ContinuousMultilinearMap.ofSubsingleton ℂ E' E' PUnit.unit (.id ℂ E')

/-- The product of a single marked factor is the factor. -/
@[simp]
theorem singleProd_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (x : PUnit.{v + 1} → E') : singleProd E' x = x PUnit.unit :=
  rfl

section Product

variable {T F P ι 𝔊 Q E' : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  (D : FluctuationData T F P ι 𝔊 E)

/-- **The data with a single marked factor** `X` on the bonds `S`, and the cut-offs and the
potentials of `D`. -/
abbrev singleMark (S : Finset T) (X : P → (T → F) → E') :
    FluctuationData T F P ι PUnit.{v + 1} fun _ ↦ E' :=
  D.withMarks (fun _ ↦ S) fun _ ↦ X

/-- **The product of the marked factors as a single factor** (Core, the proof of `lem:odd-factors`:
"a single factor with the support `D` and the values `𝒳_{𝔊'}`"): the factor
`𝒳(λ, A) = m (𝒳_G(λ, A))_G` on the bonds of `S` in `D^#`. -/
abbrev prodMarks [Fintype T] [Fintype 𝔊] [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)
    (m : ContinuousMultilinearMap ℂ E E') : FluctuationData T F P ι PUnit.{v + 1} fun _ ↦ E' :=
  D.singleMark (K.bondsIn (K.markedUnion univ)) fun l A ↦ m fun G ↦ D.marked G l A

variable [Fintype T] [Fintype 𝔊] [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)
  (m : ContinuousMultilinearMap ℂ E E')

/-- The product factor is marked on its set `D^#`. -/
theorem isMarkedOn_prodMarks : (D.prodMarks K m).IsMarkedOn K.prodMarks :=
  fun _ ↦ rfl

variable [Fintype ι] [DecidableEq T]

/-- **The product of the marked factors as a single factor** has the integrand `𝖥(Z₀; A)` of the
data (Core, the proof of `lem:odd-factors`). -/
theorem resummedTerm_prodMarks (l : P) (Z₀ : Finset Q) (A : T → F) :
    (D.prodMarks K m).resummedTerm K.prodMarks (singleProd E') l Z₀ A =
      D.resummedTerm K m l Z₀ A :=
  resummedTerm_withMarks (K.markedUnion_univ_singleMark _) (fun _ _ ↦ rfl) l Z₀ A

/-- **The product of the marked factors as a single factor** has the functions `f(Z₀; s)` of the
data (Core, the proof of `lem:odd-factors`: "replacing the factors of `𝔊'` by a single factor with
the support `D` and the values `𝒳_{𝔊'}` changes neither the sets `Y₀(𝐃)`, `Z₀`, and `Z` nor the
terms"), and hence its activities. -/
theorem paramTerm_prodMarks {W Q' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (c : FibrePairing F W)
    (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (l : P) (μ : (T → F) × (T → F)) :
    (D.prodMarks K m).paramTerm K.prodMarks (singleProd E') c O l μ =
      D.paramTerm K m c O l μ :=
  paramTerm_withMarks (K.markedUnion_univ_singleMark _) (fun _ _ ↦ rfl) c O l μ

end Product

/-! ### The linearity in the single factor -/

section Linear

variable {T F P ι 𝔊 Q E' : Type*} {E : 𝔊 → Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {D : FluctuationData T F P ι 𝔊 E} [Fintype T] [DecidableEq Q]
  (K₁ : FluctuationGeometry T ι PUnit.{v + 1} Q) (S : Finset T) (X X' : P → (T → F) → E')

/-- The term of a pair is additive in the single factor. -/
theorem pairTerm_singleMark_add (l : P) (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    (D.singleMark S (X + X')).pairTerm K₁ (singleProd E') l 𝒟 B A =
      (D.singleMark S X).pairTerm K₁ (singleProd E') l 𝒟 B A +
        (D.singleMark S X').pairTerm K₁ (singleProd E') l 𝒟 B A := by
  simp [pairTerm_def, cutoffFactor, smul_add]

/-- The term of a pair is homogeneous in the single factor. -/
theorem pairTerm_singleMark_smul (z : ℂ) (l : P) (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    (D.singleMark S (z • X)).pairTerm K₁ (singleProd E') l 𝒟 B A =
      z • (D.singleMark S X).pairTerm K₁ (singleProd E') l 𝒟 B A := by
  simp [pairTerm_def, cutoffFactor, smul_comm z]

variable [Fintype ι] [DecidableEq T]

/-- **`𝖥(Z₀; A)` is additive in the single factor** (Core, the proof of `lem:odd-factors`: "the
construction of `def:fluctuation-activities` is linear in the marked factor"). -/
theorem resummedTerm_singleMark_add (l : P) (Z₀ : Finset Q) (A : T → F) :
    (D.singleMark S (X + X')).resummedTerm K₁ (singleProd E') l Z₀ A =
      (D.singleMark S X).resummedTerm K₁ (singleProd E') l Z₀ A +
        (D.singleMark S X').resummedTerm K₁ (singleProd E') l Z₀ A := by
  simp only [resummedTerm, pairTerm_singleMark_add, FluctuationGeometry.pairSum_add]

/-- `𝖥(Z₀; A)` is homogeneous in the single factor. -/
theorem resummedTerm_singleMark_smul (z : ℂ) (l : P) (Z₀ : Finset Q) (A : T → F) :
    (D.singleMark S (z • X)).resummedTerm K₁ (singleProd E') l Z₀ A =
      z • (D.singleMark S X).resummedTerm K₁ (singleProd E') l Z₀ A := by
  simp only [resummedTerm, FluctuationGeometry.pairSum_def, smul_sum, pairTerm_singleMark_smul]

variable {W Q' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  (c : FibrePairing F W) (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W)

/-- **`f(Z₀; s)` is homogeneous in the single factor.** -/
theorem paramTerm_singleMark_smul (z : ℂ) (l : P) (a : (T → F) × (T → F)) :
    (D.singleMark S (z • X)).paramTerm K₁ (singleProd E') c O l a =
      z • (D.singleMark S X).paramTerm K₁ (singleProd E') c O l a := by
  funext Z₀ s
  rw [Pi.smul_apply, Pi.smul_apply, paramTerm_def, paramTerm_def,
    funext (resummedTerm_singleMark_smul K₁ S X z l Z₀), paramIntegral_smul]

/-- **`f(Z₀; s)` is additive in the single factor** (Core, the proof of `lem:odd-factors`: "the
construction of `def:fluctuation-activities` is linear in the marked factor"), where the integrals
of the two factors converge (`IsActivityTermConstants.isCondIntegrable_resummedTerm` on the
polydisc of `lem:activity-term`, at the mean `a = 0`). -/
theorem paramTerm_singleMark_add {l : P} {a : (T → F) × (T → F)} {Z₀ : Finset Q} {s : Q' → ℂ}
    (h : (O l Z₀ s).IsCondIntegrable c (K₁.bondsIn Z₀)
      (Prod.map (K₁.bondsIn Z₀).restrict (K₁.bondsIn Z₀).restrict a) fun A ↦
        (D.singleMark S X).resummedTerm K₁ (singleProd E') l Z₀ (extendByZero ℝ F (↑) A))
    (h' : (O l Z₀ s).IsCondIntegrable c (K₁.bondsIn Z₀)
      (Prod.map (K₁.bondsIn Z₀).restrict (K₁.bondsIn Z₀).restrict a) fun A ↦
        (D.singleMark S X').resummedTerm K₁ (singleProd E') l Z₀ (extendByZero ℝ F (↑) A)) :
    (D.singleMark S (X + X')).paramTerm K₁ (singleProd E') c O l a Z₀ s =
      (D.singleMark S X).paramTerm K₁ (singleProd E') c O l a Z₀ s +
        (D.singleMark S X').paramTerm K₁ (singleProd E') c O l a Z₀ s := by
  rw [paramTerm_def, paramTerm_def, paramTerm_def,
    funext (resummedTerm_singleMark_add K₁ S X X' l Z₀)]
  exact paramIntegral_add h h'

end Linear

end FluctuationData

end CoreLean.WilsonLoop
