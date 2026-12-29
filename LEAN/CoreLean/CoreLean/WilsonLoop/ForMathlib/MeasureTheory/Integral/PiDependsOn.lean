module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals over a product measure of functions of disjoint sets of coordinates

On a finite product `Π i, X i` of probability spaces, with the product measure `Measure.pi μ`, two
functions `f` and `g` which read disjoint sets `S` and `T` of coordinates (`Function.DependsOn`)
behave as independent functions (for measurable `f` and `g` they are independent,
`ProbabilityTheory.iIndepFun_pi`): the integral of a bilinear combination is the bilinear
combination of the integrals:

`∫ J(f(x), g(x)) dμ(x) = J(∫ f dμ, ∫ g dμ)`.

The proof splits the product along `S` (`MeasurableEquiv.piEquivPiSubtypeProd`), where `f` is a
function of the first factor and `g` of the second, and applies Fubini's theorem
(`MeasureTheory.integral_prod_bilin`).

## Main statements

* `Function.DependsOn.apply_piEquivPiSubtypeProd_symm_fst`, `…_snd`: in the splitting along `S`, a
  function which reads only `S` is a function of the first factor, and one which reads only the
  complement of `S` a function of the second.
* `MeasureTheory.integrable_pi_bilin_of_dependsOn`: `J(f, g)` is integrable;
  `MeasureTheory.integral_pi_bilin_of_dependsOn`: **`∫ J(f, g) = J(∫ f, ∫ g)`**.

## Implementation notes

Mathlib has the same identity for independent random variables,
`ProbabilityTheory.IndepFun.integral_bilin`; for measurable `f` and `g`, the functions of disjoint
sets of coordinates are independent (`ProbabilityTheory.iIndepFun_pi`,
`ProbabilityTheory.iIndepFun.indepFun_set`).  The statements here need only the integrability of
`f` and `g`, with no measurability of their factorisations through the coordinates.

These are Mathlib candidates, for `Mathlib/MeasureTheory/Integral/Pi.lean`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of
  `lem:fluctuation-identity`(iii): "the component of `v(s; X)` on `S₀(Z₀ⁱ)` depends on `X` only at
  disjoint sets of bonds, the standard Gaussian measure being the product over the bonds".
-/

@[expose] public section

open Function

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {β : Type*}
  {f : (Π i, X i) → β} {S : Set ι} [DecidablePred (· ∈ S)]

namespace Function.DependsOn

/-- **A function which reads only `S` is a function of the first factor** of the splitting
`(Π i, X i) ≃ (Π i : S, X i) × (Π i : Sᶜ, X i)`. -/
theorem apply_piEquivPiSubtypeProd_symm_fst (hf : DependsOn f S)
    (z : (Π i : {i // i ∈ S}, X i) × Π i : {i // i ∉ S}, X i) (b : Π i : {i // i ∉ S}, X i) :
    f ((MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)).symm z) =
      f ((MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)).symm (z.1, b)) :=
  hf fun i hi ↦ by simp [MeasurableEquiv.piEquivPiSubtypeProd, hi]

/-- **A function which reads only `T`, disjoint from `S`, is a function of the second factor** of
the splitting `(Π i, X i) ≃ (Π i : S, X i) × (Π i : Sᶜ, X i)`. -/
theorem apply_piEquivPiSubtypeProd_symm_snd {T : Set ι} (hf : DependsOn f T) (hST : Disjoint S T)
    (z : (Π i : {i // i ∈ S}, X i) × Π i : {i // i ∉ S}, X i) (a : Π i : {i // i ∈ S}, X i) :
    f ((MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)).symm z) =
      f ((MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)).symm (a, z.2)) :=
  hf fun i hi ↦ by simp [MeasurableEquiv.piEquivPiSubtypeProd, hST.notMem_of_mem_right hi]

end Function.DependsOn

namespace MeasureTheory

variable [Fintype ι] {μ : (i : ι) → Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The factor of the first factor: a function `f` which reads only `S` and is integrable is the
function `a ↦ f(a, b)` of the first factor, which is integrable. -/
theorem Integrable.comp_piEquivPiSubtypeProd_symm_fst {f : (Π i, X i) → E}
    (hf : Integrable f (Measure.pi μ)) (hfS : DependsOn f S) (b : Π i : {i // i ∉ S}, X i) :
    Integrable (fun a ↦ f ((MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)).symm (a, b)))
      (Measure.pi fun i : {i // i ∈ S} ↦ μ i) := by
  have he := (measurePreserving_piEquivPiSubtypeProd μ (· ∈ S)).symm
  refine (Integrable.comp_fst_iff (ν := Measure.pi fun i : {i // i ∉ S} ↦ μ i)
    (IsProbabilityMeasure.ne_zero _)).1 ?_
  simp_rw [← hfS.apply_piEquivPiSubtypeProd_symm_fst]
  exact (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf

/-- The factor of the second factor: a function `g` which reads only `T`, disjoint from `S`, and
is integrable is the function `b ↦ g(a, b)` of the second factor, which is integrable. -/
theorem Integrable.comp_piEquivPiSubtypeProd_symm_snd {T : Set ι} {g : (Π i, X i) → F}
    (hg : Integrable g (Measure.pi μ)) (hgT : DependsOn g T) (hST : Disjoint S T)
    (a : Π i : {i // i ∈ S}, X i) :
    Integrable (fun b ↦ g ((MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)).symm (a, b)))
      (Measure.pi fun i : {i // i ∉ S} ↦ μ i) := by
  have he := (measurePreserving_piEquivPiSubtypeProd μ (· ∈ S)).symm
  refine (Integrable.comp_snd_iff (μ := Measure.pi fun i : {i // i ∈ S} ↦ μ i)
    (IsProbabilityMeasure.ne_zero _)).1 ?_
  simp_rw [← hgT.apply_piEquivPiSubtypeProd_symm_snd hST]
  exact (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hg

variable {G : Type*} [NormedAddCommGroup G]

/-- **A bilinear combination of integrable functions of disjoint sets of coordinates is
integrable** for a product of probability measures. -/
theorem integrable_pi_bilin_of_dependsOn {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] (J : E →L[𝕜] F →L[𝕜] G) {S T : Set ι}
    (hST : Disjoint S T) {f : (Π i, X i) → E} {g : (Π i, X i) → F}
    (hf : Integrable f (Measure.pi μ)) (hg : Integrable g (Measure.pi μ)) (hfS : DependsOn f S)
    (hgT : DependsOn g T) :
    Integrable (fun x ↦ J (f x) (g x)) (Measure.pi μ) := by
  classical
  have := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  set e := MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)
  have he := (measurePreserving_piEquivPiSubtypeProd μ (· ∈ S)).symm
  obtain ⟨a, b⟩ := e (Classical.arbitrary _)
  refine (he.integrable_comp_emb e.symm.measurableEmbedding).1 ?_
  have h := (hf.comp_piEquivPiSubtypeProd_symm_fst hfS b).op_fst_snd (by fun_prop)
    ⟨‖J‖, J.le_opNorm₂⟩ (hg.comp_piEquivPiSubtypeProd_symm_snd hgT hST a)
  refine h.congr (.of_forall fun z ↦ ?_)
  simp only [Function.comp_apply]
  rw [← hfS.apply_piEquivPiSubtypeProd_symm_fst, ← hgT.apply_piEquivPiSubtypeProd_symm_snd hST]

/-- **The integral of a bilinear combination of functions of disjoint sets of coordinates is the
bilinear combination of the integrals** (the Core's proof of `lem:fluctuation-identity`(iii)):
for a product of probability measures, a continuous bilinear `J` and integrable functions `f`,
`g` which read only the disjoint sets of coordinates `S` and `T`,
`∫ J(f(x), g(x)) dμ(x) = J(∫ f dμ, ∫ g dμ)`. -/
theorem integral_pi_bilin_of_dependsOn {𝕜 : Type*} [RCLike 𝕜] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] [CompleteSpace G] (J : E →L[𝕜] F →L[𝕜] G) {S T : Set ι}
    (hST : Disjoint S T) {f : (Π i, X i) → E} {g : (Π i, X i) → F}
    (hf : Integrable f (Measure.pi μ)) (hg : Integrable g (Measure.pi μ)) (hfS : DependsOn f S)
    (hgT : DependsOn g T) :
    ∫ x, J (f x) (g x) ∂Measure.pi μ =
      J (∫ x, f x ∂Measure.pi μ) (∫ x, g x ∂Measure.pi μ) := by
  classical
  have := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  set e := MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)
  have he := (measurePreserving_piEquivPiSubtypeProd μ (· ∈ S)).symm
  obtain ⟨a, b⟩ := e (Classical.arbitrary _)
  have hf' := hf.comp_piEquivPiSubtypeProd_symm_fst hfS b
  have hg' := hg.comp_piEquivPiSubtypeProd_symm_snd hgT hST a
  have h₁ : (fun z ↦ f (e.symm z)) = fun z ↦ f (e.symm (z.1, b)) :=
    funext fun z ↦ hfS.apply_piEquivPiSubtypeProd_symm_fst z b
  have h₂ : (fun z ↦ g (e.symm z)) = fun z ↦ g (e.symm (a, z.2)) :=
    funext fun z ↦ hgT.apply_piEquivPiSubtypeProd_symm_snd hST z a
  rw [← he.integral_comp' (fun x ↦ J (f x) (g x)), ← he.integral_comp' f, ← he.integral_comp' g,
    h₁, h₂, integral_fun_fst (fun a ↦ f (e.symm (a, b))),
    integral_fun_snd (fun b ↦ g (e.symm (a, b))), probReal_univ, probReal_univ, one_smul, one_smul,
    ← integral_prod_bilin J hf' hg']
  exact integral_congr_ae (.of_forall fun z ↦ congrArg₂ (J · ·) (congrFun h₁ z) (congrFun h₂ z))

end MeasureTheory
