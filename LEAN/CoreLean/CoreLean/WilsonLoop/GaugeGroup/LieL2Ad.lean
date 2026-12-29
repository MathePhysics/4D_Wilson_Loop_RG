module

public import CoreLean.WilsonLoop.GaugeGroup.LieL2
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.TranslationL2Congr

/-!
# The gauge transformations of the `𝔤`-valued `ℓ²` functions

A gauge transformation `u : ι → G` acts on the `𝔤`-valued functions on `ι` by `Ad_u`,
`(Ad_u f)(i) = u(i) f(i) u(i)⁻¹` (Core `lem:covariance`, upstream's `AdF0`, `AdF1`).  Since each
`Ad_{u(i)}` is an isometry of `𝔤` (`LieSpace.adIsometry`), `Ad_u` is a linear isometry of the `ℓ²`
space `LieSpace.L2 hG ι` (`adL2`).  It commutes with the orthogonal projection onto `𝔤`
(`LieSpace.proj_Ad`), so the compression of a map which is covariant under `Ad_u` is covariant
(`compressL2_adL2`), and it commutes with the translations under which `Ad_u` is invariant
(`isIntertwiningMap_adL2`).

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.adL2 hG u`: `Ad_u` on the `𝔤`-valued `ℓ²` functions, a linear
  isometry equivalence.

## Main statements

* `projL2_Ad`: `proj (Ad_u A) = Ad_u (proj A)`; `valForm1L2_adL2`: `Ad_u` on the `1`-forms is
  upstream's `AdF1`.
* `compressL2_adL2`, `compressForm1L2_adL2`, `compressForm01L2_adL2`: **the compressions of
  covariant maps are covariant**.
* `isIntertwiningMap_adL2`: `Ad_u` commutes with the translations which fix `Ad_u`.

## References

* Core `lem:covariance`, `lem:norms`(iii).
-/

@[expose] public section

open Matrix

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace GaugeGroup.LieSpace

open scoped LieSpace

variable {G : GaugeGroup N} {hG : G.LieInput} {ι κ : Type*} [Fintype ι] [Fintype κ]

variable (hG) in
/-- **The gauge transformation `Ad_u` of the `𝔤`-valued `ℓ²` functions**,
`(Ad_u f)(i) = Ad_{u(i)} f(i)`: a linear isometry equivalence, `Ad_{u(i)}` being an isometry of `𝔤`
for `u(i) ∈ G` (`adHom`). -/
def adL2 (u : ι → G.carrier) : L2 hG ι ≃ₗᵢ[ℝ] L2 hG ι :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i ↦ adHom hG (u i)

@[simp]
theorem ofLp_adL2_apply (u : ι → G.carrier) (f : L2 hG ι) (i : ι) :
    (adL2 hG u f).ofLp i = adHom hG (u i) (f.ofLp i) :=
  rfl

@[simp]
theorem valL2_adL2 (u : ι → G.carrier) (f : L2 hG ι) :
    valL2 hG ι (adL2 hG u f) = fun i ↦ Ad (u i) (valL2 hG ι f i) :=
  rfl

/-- **The projection onto `𝔤` commutes with `Ad_u`** (`proj_Ad`, pointwise). -/
theorem projL2_Ad (u : ι → G.carrier) (A : ι → Mat) :
    projL2 hG ι (fun i ↦ Ad (u i) (A i)) = adL2 hG u (projL2 hG ι A) :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ proj_Ad (u i).2 (A i)

/-- **The compressions of covariant maps are covariant**: if `T' (Ad_u A) = Ad_{u'} (T A)` for the
matrix-valued functions, then the compressions `proj ∘ T ∘ val` satisfy the same on the
`𝔤`-valued `ℓ²` functions. -/
theorem compressL2_adL2 {T T' : (ι → Mat) →ₗ[ℝ] (κ → Mat)} {u : ι → G.carrier}
    {u' : κ → G.carrier} (hT : ∀ A, T' (fun i ↦ Ad (u i) (A i)) = fun k ↦ Ad (u' k) (T A k))
    (f : L2 hG ι) : compressL2 hG T' (adL2 hG u f) = adL2 hG u' (compressL2 hG T f) := by
  rw [compressL2_apply, valL2_adL2, hT, projL2_Ad, compressL2_apply]

variable {n n' : ℕ} [NeZero n] [NeZero n']

/-- `Ad_u` of an `ℓ²` `1`-form, read as one of upstream's `1`-forms, is upstream's `AdF1`, `Ad_u`
acting on the bond `(μ, x)` by `u(x)`. -/
@[simp]
theorem valForm1L2_adL2 (u : Site n → G.carrier) (f : L2 hG (Fin 4 × Site n)) :
    valForm1L2 hG n (adL2 hG (fun b ↦ u b.2) f) = AdF1 (fun x ↦ (u x : GLN)) (valForm1L2 hG n f) :=
  rfl

/-- **The compressions of covariant maps of the `1`-forms are covariant**: if
`T' (Ad_u A) = Ad_{u'} (T A)` (upstream's `AdF1`), then the compressions satisfy the same, `Ad_u`
acting on the bond `(μ, x)` by `u(x)`. -/
theorem compressForm1L2_adL2 {T T' : Form1 N n →ₗ[ℝ] Form1 N n'} {u : Site n → G.carrier}
    {u' : Site n' → G.carrier}
    (hT : ∀ A, T' (AdF1 (fun x ↦ (u x : GLN)) A) = AdF1 (fun x ↦ (u' x : GLN)) (T A))
    (f : L2 hG (Fin 4 × Site n)) :
    compressForm1L2 hG T' (adL2 hG (fun b ↦ u b.2) f) =
      adL2 hG (fun b ↦ u' b.2) (compressForm1L2 hG T f) := by
  simp only [compressForm1L2_eq_compressL2]
  exact compressL2_adL2 (fun A ↦ congrArg Function.uncurry (hT (Function.curry A))) f

/-- **The compressions of covariant maps from the `0`-forms to the `1`-forms are covariant**: if
`T' (Ad_u λ) = Ad_{u'} (T λ)` (upstream's `AdF0`, `AdF1`), then the compressions satisfy the
same. -/
theorem compressForm01L2_adL2 {T T' : Form0 N n →ₗ[ℝ] Form1 N n'} {u : Site n → G.carrier}
    {u' : Site n' → G.carrier}
    (hT : ∀ l, T' (AdF0 (fun x ↦ (u x : GLN)) l) = AdF1 (fun x ↦ (u' x : GLN)) (T l))
    (f : L2 hG (Site n)) :
    compressForm01L2 hG T' (adL2 hG u f) = adL2 hG (fun b ↦ u' b.2) (compressForm01L2 hG T f) := by
  simp only [compressForm01L2_eq_compressL2]
  exact compressL2_adL2 (fun l ↦ congrArg Function.uncurry (hT l)) f

/-- **`Ad_u` commutes with the translations which fix `Ad_u`**: for an action of `H` on `ι` and
the translations `φ k`, if `Ad_{u(φ k +ᵥ i)} = Ad_{u(i)}`, then `Ad_u` intertwines the translations
of the `𝔤`-valued `ℓ²` functions (`Representation.translationL2`).  This holds when `u` is
invariant, and also when the translations change `u` by central elements.  It is the weighted
permutation with no permutation (`LinearIsometryEquiv.piLpCongr_refl_left`;
`Representation.isIntertwiningMap_translationL2_piLpCongr`). -/
theorem isIntertwiningMap_adL2 {H K : Type*} [AddCommGroup H] [AddAction H ι] [Group K]
    (φ : K →* Multiplicative H) {u : ι → G.carrier}
    (hu : ∀ k i, adHom hG (u ((φ k).toAdd +ᵥ i)) = adHom hG (u i)) :
    Representation.IsIntertwiningMap
      ((Representation.translationL2 ℝ (LieSpace hG) H ι).comp φ)
      ((Representation.translationL2 ℝ (LieSpace hG) H ι).comp φ)
      ((adL2 hG u).toLinearEquiv : L2 hG ι →ₗ[ℝ] L2 hG ι) := by
  have := Representation.isIntertwiningMap_translationL2_piLpCongr (𝕜 := ℝ) φ
    (e := Equiv.refl ι) (w := fun i ↦ adHom hG (u i)) (fun _ _ ↦ rfl) hu
  rwa [LinearIsometryEquiv.piLpCongr_refl_left] at this

end GaugeGroup.LieSpace

end CoreLean
