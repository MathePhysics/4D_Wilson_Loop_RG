module

public import CoreLean.WilsonLoop.Core.MomentumDist
public import CoreLean.WilsonLoop.Core.PolarisationComp
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.Subgroup.Average
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.StarDotProduct

/-!
# The symbol of a polarisation at one plane wave

Supplement `S-sec:symbols`, "Cosets" and "Symbols": the functionals of the levels are defined on the
fields of the Bloch cosets of one momentum `p`, so that their polarisations are read only on the
fields invariant under the translations `T_p` which fix the plane wave of `p`, and the identities
between them (`S-eq:window-identity`) hold only there.  This file provides the two pieces of
linear algebra which read such polarisations at the plane wave of `p`:

* the polarisation of a function precomposed with a real matrix acting on the bonds
  (`fieldMatrixMap`), in particular with the average over a group of translations
  (`translationAverage`), which projects the fields onto the fields invariant under it and fixes
  the plane waves whose momenta are trivial on it;
* the symbol at the plane wave of `q` of the polarisation of any function (`planeWaveSymbol`),
  the matrix of the form `c ↦ |T|⁻¹ Π(B^*, B)` at `B = c e^{ip·y}`, which is the symbol
  `polarisationSymbol` for a function invariant under all translations.

## Main definitions

* `CoreLean.WilsonLoop.fieldMatrixMap A`: `(AB)(b) = Σ_c A_{bc} B(c)`, a real matrix acting on the
  bonds of fields with values in an inner product space.
* `CoreLean.WilsonLoop.bilinearCoeff Φ`: the coefficients `(dim E)⁻¹ Σ_a Φ(T_a 𝟙_b, T_a 𝟙_{b'})`
  of a bilinear form of the fields, those of the polarisation being `polarisationCoeff`.
* `CoreLean.WilsonLoop.translationAverage S`: the average over a subgroup `S` of the translations of
  the torus `(ℤ/K)^4`, as a matrix on the positive bonds.
* `CoreLean.WilsonLoop.planeWaveAverage E q`: the average over the translations `T_p` which fix the
  plane wave of `q`, acting on the fields with values in `E`.
* `CoreLean.WilsonLoop.atMomentum f p`: a family `f` of the labels of a torus read at the momentum
  `p` (`f q` at `p = momentum q`, `0` at the momenta of no label).
* `CoreLean.WilsonLoop.IsWindowMomentum p`: `p ≢ 0` and `2p ≢ 0` modulo `2π`, the momenta of the
  window.
* `CoreLean.WilsonLoop.planeWaveMatrix q`: the plane waves `e_μ e^{ip·y}` of the label `q`, as the
  columns of a matrix.
* `CoreLean.WilsonLoop.planeWaveSymbol F q`: `K⁻⁴ W_q^* Π_F W_q`, the symbol of the polarisation of
  `F` at the plane wave of `q`.

## Main statements

* `polarisation_comp_continuousLinearMap`, `polarisation_comp_eq_bilinearComp`:
  `Π_{F ∘ A}(B₁, B₂) = Π_F(AB₁, AB₂)` for `F` of class `C²` at `0` (`polarisation_comp`, with
  `polarisation_continuousLinearMap`: `Π_A = 0`).
* `norm_polarisation_comp_le`, `norm_fderiv_comp_le`: `‖Π_{F ∘ A}‖ ≤ ‖Π_F‖ ‖A‖²` and
  `‖D(F ∘ A)(0)‖ ≤ ‖DF(0)‖ ‖A‖`.
* `polarisation_continuousLinearMap_comp`: `Π_{L ∘ F}(B₁, B₂) = L(Π_F(B₁, B₂))`.
* `bilinearCoeff_bilinearComp_fieldMatrixMap`, `polarisationCoeff_comp_fieldMatrixMap`,
  `matrixOf_bilinearCoeff_bilinearComp_fieldMatrixMap`, `polarisationMatrix_comp_fieldMatrixMap`:
  `Φ(A ·, A ·) = Aᵀ Φ A` and `Π_{F ∘ A} = Aᵀ Π_F A` for the coefficients and their matrices.
* `fieldMatrixMap_translationAverage_apply`: the average over `S` of a field is, in each direction,
  the average `AddSubgroup.average` over `S` of a function of the sites.
* `fieldEquiv_translation_fieldMatrixMap_translationAverage`: the average over `S` is invariant
  under the translations of `S`; `fieldMatrixMap_translationAverage_of_forall`: it fixes the fields
  invariant under them, and is idempotent; `translationAverage_mulVec_planeWaveField`: it fixes the
  plane waves trivial on `S`.
* `norm_fieldMatrixMap_translationAverage_le`, `norm_planeWaveAverage_le`: the averages do not
  increase the supremum norm.
* `fieldMatrixMap_translationAverage_bondGradient`: the average of a gradient is the gradient of
  the average.
* `bondGradient_planeWave`: the gradient of the plane wave of `q` is its plane wave field with the
  amplitude `d1sym p`.
* `momentum_injective`: the momentum determines the label.
* `isWindowMomentum_momentum_iff`: the momentum of `q` is a momentum of the window exactly when
  `q ≠ 0` and `2q ≠ 0`; `IsWindowMomentum.momentumDist_pos`,
  `IsWindowMomentum.momentumDist_two_smul_pos`: a momentum `p` of the window has `d(p) > 0` and
  `d(2p) > 0`.
* `star_dotProduct_planeWaveSymbol_mulVec`: `c^* Π̂_q c = K⁻⁴ Π(B^*, B)` for `B = c e^{ip·y}`.
* `planeWaveSymbol_const_mul`: `Π̂_{rF}(q) = r Π̂_F(q)`.
* `conjTranspose_planeWaveMatrix_mul_transpose_mul_mul_planeWaveMatrix`: a matrix which fixes the
  plane waves of `q` drops out of `W_q^* Aᵀ C A W_q`.
* `planeWaveSymbol_eq_polarisationSymbol`: for a function with translation invariant coefficients
  the symbol at the plane wave is `polarisationSymbol` (`S-eq:symbol-plane-wave`).
* `planeWaveSymbol_comp_fieldMatrixMap`: the symbol at the plane wave does not change when the
  function is precomposed with a matrix which fixes the plane waves of `q`; in particular
  with the average over `T_p` (`planeWaveSymbol_comp_planeWaveAverage`).

## Implementation notes

* `planeWaveSymbol F q` is defined for every function through the matrix of its coefficients
  (`polarisationMatrix`), with no translation invariance; the form it represents is
  `K⁻⁴ polarisationForm F (planeWaveField q c)`, the source's `|T|⁻¹ Π(B^*, B)` for one component
  of the amplitude.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-sec:k-step-total`
  (`S-eq:symbol-plane-wave`), `S-prop:one-loop-window` (Step 1).
-/

@[expose] public section

open Finset Matrix Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The polarisation along a linear map of the fields -/

section Comp

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **A continuous linear map has no polarisation**: its second derivative vanishes. -/
@[simp]
theorem polarisation_continuousLinearMap (A : V →L[ℝ] W) : polarisation A = 0 := by
  rw [polarisation, show fderiv ℝ A = fun _ ↦ A from funext fun _ ↦ A.fderiv]
  exact fderiv_const_apply A

/-- **The polarisation along a linear map of the fields**: `Π_{F ∘ A}(B₁, B₂) = Π_F(AB₁, AB₂)` for
`F` of class `C²` at `0` and a continuous linear map `A` (the chain rule `polarisation_comp`, `A`
having no polarisation); for an equivalence no regularity is needed
(`polarisation_comp_continuousLinearEquiv`). -/
theorem polarisation_comp_continuousLinearMap {F : V → W} (hF : ContDiffAt ℝ 2 F 0)
    (A : V →L[ℝ] V) (B₁ B₂ : V) :
    polarisation (F ∘ A) B₁ B₂ = polarisation F (A B₁) (A B₂) := by
  rw [polarisation_comp hF A.contDiff.contDiffAt (map_zero A), A.fderiv,
    polarisation_continuousLinearMap, zero_apply, zero_apply, map_zero, add_zero]

/-- **The polarisation along a linear map of the fields, as a bilinear map**:
`Π_{F ∘ A} = Π_F(A ·, A ·)` (`polarisation_comp_continuousLinearMap`). -/
theorem polarisation_comp_eq_bilinearComp {F : V → W} (hF : ContDiffAt ℝ 2 F 0) (A : V →L[ℝ] V) :
    polarisation (F ∘ A) = (polarisation F).bilinearComp A A := by
  ext B₁ B₂
  exact polarisation_comp_continuousLinearMap hF A B₁ B₂

/-- **The polarisation along a linear map of the fields is at most `‖Π_F‖ ‖A‖²`**
(`polarisation_comp_eq_bilinearComp`). -/
theorem norm_polarisation_comp_le {F : V → W} (hF : ContDiffAt ℝ 2 F 0) (A : V →L[ℝ] V) :
    ‖polarisation (F ∘ A)‖ ≤ ‖polarisation F‖ * ‖A‖ ^ 2 := by
  rw [polarisation_comp_eq_bilinearComp hF A]
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun B₁ B₂ ↦ ?_
  calc ‖polarisation F (A B₁) (A B₂)‖ ≤ ‖polarisation F‖ * ‖A B₁‖ * ‖A B₂‖ :=
        (polarisation F).le_opNorm₂ _ _
    _ ≤ ‖polarisation F‖ * (‖A‖ * ‖B₁‖) * (‖A‖ * ‖B₂‖) := by
        gcongr
        · exact A.le_opNorm B₁
        · exact A.le_opNorm B₂
    _ = ‖polarisation F‖ * ‖A‖ ^ 2 * ‖B₁‖ * ‖B₂‖ := by ring

/-- The first derivative at `0` along a linear map of the fields is at most `‖DF(0)‖ ‖A‖`. -/
theorem norm_fderiv_comp_le {F : V → W} (hF : DifferentiableAt ℝ F 0) (A : V →L[ℝ] V) :
    ‖fderiv ℝ (F ∘ A) 0‖ ≤ ‖fderiv ℝ F 0‖ * ‖A‖ := by
  rw [fderiv_comp 0 (by rwa [map_zero]) A.differentiableAt, A.fderiv, map_zero]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- **The polarisation of a function followed by a linear map**: `Π_{L ∘ F}(B₁, B₂) =
L(Π_F(B₁, B₂))` for `F` of class `C²` at `0` and a continuous linear map `L`
(`ContinuousLinearMap.iteratedFDeriv_comp_left`). -/
theorem polarisation_continuousLinearMap_comp {W' : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] {F : V → W} (hF : ContDiffAt ℝ 2 F 0) (L : W →L[ℝ] W') (B₁ B₂ : V) :
    polarisation (L ∘ F) B₁ B₂ = L (polarisation F B₁ B₂) := by
  rw [polarisation_eq_iteratedFDeriv, polarisation_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hF le_rfl]
  rfl

end Comp

/-! ### A real matrix acting on the bonds -/

section Matrix

variable {β E : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [DecidableEq β] in
variable (E) in
/-- **A real matrix acting on the bonds of the fields**: `(AB)(b) = Σ_c A_{bc} B(c)`, the linear
map of the fields with values in `E` which acts on the bond index by `A` and on the values not at
all. -/
def fieldMatrixMap (A : Matrix β β ℝ) : (β → E) →L[ℝ] (β → E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B b ↦ ∑ c, A b c • B c
      map_add' := fun B B' ↦ funext fun b ↦ by simp [smul_add, sum_add_distrib]
      map_smul' := fun a B ↦ funext fun b ↦ by simp [smul_comm a, smul_sum] }

omit [DecidableEq β] in
theorem fieldMatrixMap_apply (A : Matrix β β ℝ) (B : β → E) (b : β) :
    fieldMatrixMap E A B b = ∑ c, A b c • B c :=
  rfl

/-- The image of a field supported at one bond `c` is the column `c` of the matrix. -/
theorem fieldMatrixMap_single (A : Matrix β β ℝ) (c : β) (X : E) :
    fieldMatrixMap E A (Pi.single c X) = ∑ b, A b c • Pi.single b X := by
  funext b'
  simp [fieldMatrixMap_apply, Pi.single_apply, Finset.sum_apply]

/-- **A weighted permutation of the fields is a matrix acting on the bonds**: `permField σ ε` is
`fieldMatrixMap` of the matrix `A_{bc} = ε(b)` if `c = σ⁻¹ b` and `0` otherwise. -/
theorem permField_eq_fieldMatrixMap (σ : Equiv.Perm β) (ε : β → ℝˣ) :
    (permField E σ ε : (β → E) →L[ℝ] (β → E)) =
      fieldMatrixMap E (Matrix.of fun b c ↦ if c = σ.symm b then (ε b : ℝ) else 0) := by
  ext B b
  simp [fieldMatrixMap_apply, ite_smul]

variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W']

/-- **The coefficients of a bilinear form of the fields** (Core `def:polarisation`(ii), for any
continuous bilinear form `Φ` in the place of the polarisation): the normalised trace
`Φ(b, b') = (dim E)⁻¹ Σ_a Φ(T_a 𝟙_b, T_a 𝟙_{b'})` over an orthonormal basis `T_a` of `E`.  The
coefficients `polarisationCoeff F` of a function are those of its polarisation
(`polarisationCoeff_eq_bilinearCoeff`). -/
def bilinearCoeff (Φ : (β → E) →L[ℝ] (β → E) →L[ℝ] W) (b b' : β) : W :=
  (Module.finrank ℝ E : ℝ)⁻¹ • ∑ i, Φ (Pi.single b (stdOrthonormalBasis ℝ E i))
    (Pi.single b' (stdOrthonormalBasis ℝ E i))

theorem polarisationCoeff_eq_bilinearCoeff (F : (β → E) → W) :
    polarisationCoeff F = bilinearCoeff (polarisation F) :=
  rfl

omit [Fintype β] in
theorem bilinearCoeff_add (Φ Ψ : (β → E) →L[ℝ] (β → E) →L[ℝ] W) :
    bilinearCoeff (Φ + Ψ) = bilinearCoeff Φ + bilinearCoeff Ψ := by
  funext b b'
  simp [bilinearCoeff, Finset.sum_add_distrib]

omit [Fintype β] in
theorem bilinearCoeff_smul (c : ℝ) (Φ : (β → E) →L[ℝ] (β → E) →L[ℝ] W) :
    bilinearCoeff (c • Φ) = c • bilinearCoeff Φ := by
  funext b b'
  simp [bilinearCoeff, Finset.smul_sum, smul_comm c]

omit [Fintype β] in
theorem bilinearCoeff_sum {ι : Type*} (s : Finset ι) (Φ : ι → (β → E) →L[ℝ] (β → E) →L[ℝ] W) :
    bilinearCoeff (∑ i ∈ s, Φ i) = ∑ i ∈ s, bilinearCoeff (Φ i) := by
  funext b b'
  simp only [bilinearCoeff, _root_.sum_apply, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

omit [Fintype β] in
/-- **The coefficients of a bilinear form followed by a linear map** `L` are the images under `L`
of the coefficients. -/
theorem bilinearCoeff_eq_map (L : W →ₗ[ℝ] W') {Φ : (β → E) →L[ℝ] (β → E) →L[ℝ] W}
    {Ψ : (β → E) →L[ℝ] (β → E) →L[ℝ] W'} (h : ∀ x y, Ψ x y = L (Φ x y)) (b b' : β) :
    bilinearCoeff Ψ b b' = L (bilinearCoeff Φ b b') := by
  simp [bilinearCoeff, h]

/-- **The coefficients along a matrix acting on the bonds**:
`Φ(A ·, A ·)(b, b') = Σ_{c, c'} A_{cb} A_{c'b'} Φ(c, c')`. -/
theorem bilinearCoeff_bilinearComp_fieldMatrixMap (Φ : (β → E) →L[ℝ] (β → E) →L[ℝ] W)
    (A : Matrix β β ℝ) (b b' : β) :
    bilinearCoeff (Φ.bilinearComp (fieldMatrixMap E A) (fieldMatrixMap E A)) b b' =
      ∑ c, ∑ c', (A c b * A c' b') • bilinearCoeff Φ c c' := by
  have key (X : E) : Φ (fieldMatrixMap E A (Pi.single b X)) (fieldMatrixMap E A (Pi.single b' X)) =
      ∑ c, ∑ c', (A c b * A c' b') • Φ (Pi.single c X) (Pi.single c' X) := by
    simp only [fieldMatrixMap_single, map_sum, map_smul, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦ by rw [mul_comm]
  simp only [bilinearCoeff, ContinuousLinearMap.bilinearComp_apply, key, Finset.smul_sum,
    smul_comm _ (Module.finrank ℝ E : ℝ)⁻¹]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]

/-- **The coefficients of a function along a matrix acting on the bonds**:
`Π_{F ∘ A}(b, b') = Σ_{c, c'} A_{cb} A_{c'b'} Π_F(c, c')` for `F` of class `C²` at `0`, with
values in any normed space. -/
theorem polarisationCoeff_comp_fieldMatrixMap {F : (β → E) → W} (hF : ContDiffAt ℝ 2 F 0)
    (A : Matrix β β ℝ) (b b' : β) :
    polarisationCoeff (F ∘ fieldMatrixMap E A) b b' =
      ∑ c, ∑ c', (A c b * A c' b') • polarisationCoeff F c c' := by
  rw [polarisationCoeff_eq_bilinearCoeff, polarisation_comp_eq_bilinearComp hF,
    bilinearCoeff_bilinearComp_fieldMatrixMap]
  rfl

/-- **The complex matrix of the coefficients along a matrix acting on the bonds**:
`[Φ(A ·, A ·)] = Aᵀ [Φ] A`, with `A` read as a complex matrix, for a complex bilinear form. -/
theorem matrixOf_bilinearCoeff_bilinearComp_fieldMatrixMap
    (Φ : (β → E) →L[ℝ] (β → E) →L[ℝ] ℂ) (A : Matrix β β ℝ) :
    Matrix.of (bilinearCoeff (Φ.bilinearComp (fieldMatrixMap E A) (fieldMatrixMap E A))) =
      (A.map (↑) : Matrix β β ℂ)ᵀ * Matrix.of (bilinearCoeff Φ) * A.map (↑) := by
  ext b b'
  simp only [of_apply, bilinearCoeff_bilinearComp_fieldMatrixMap, Matrix.mul_apply,
    transpose_apply, map_apply, Complex.real_smul, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun c' _ ↦ sum_congr rfl fun c _ ↦ by ring

/-- **The matrix of the coefficients of a real function is that of its complexified
polarisation**: `[Π_F] = [ι ∘ Π_F]` for the inclusion `ι : ℝ → ℂ`. -/
theorem polarisationMatrix_eq_matrixOf_bilinearCoeff (F : (β → E) → ℝ) :
    polarisationMatrix F = Matrix.of (bilinearCoeff
      (ContinuousLinearMap.compL ℝ (β → E) ℝ ℂ Complex.ofRealCLM ∘L polarisation F)) := by
  ext b b'
  rw [of_apply, bilinearCoeff_eq_map Complex.ofRealCLM.toLinearMap (fun _ _ ↦ rfl),
    polarisationMatrix_apply]
  rfl

/-- **The matrix of the coefficients along a matrix acting on the bonds**: `Π_{F ∘ A} = Aᵀ Π_F A`,
with `A` read as a complex matrix, for `F` of class `C²` at `0`. -/
theorem polarisationMatrix_comp_fieldMatrixMap {F : (β → E) → ℝ} (hF : ContDiffAt ℝ 2 F 0)
    (A : Matrix β β ℝ) :
    polarisationMatrix (F ∘ fieldMatrixMap E A) =
      (A.map (↑) : Matrix β β ℂ)ᵀ * polarisationMatrix F * A.map (↑) := by
  rw [polarisationMatrix_eq_matrixOf_bilinearCoeff, polarisationMatrix_eq_matrixOf_bilinearCoeff,
    polarisation_comp_eq_bilinearComp hF, ← matrixOf_bilinearCoeff_bilinearComp_fieldMatrixMap]
  rfl

end Matrix

/-! ### The average over a group of translations -/

section Average

variable {K : ℕ} [NeZero K]

open Classical in
/-- **The average over a subgroup `S` of the translations of the torus `(ℤ/K)^4`**, as a matrix on
the positive bonds: `A_{(μ, y), (ν, z)} = |S|⁻¹` if `μ = ν` and `y - z ∈ S`, and `0` otherwise, so
that `(AB)(μ, y) = |S|⁻¹ Σ_{s ∈ S} B(μ, y - s)`.  For `S = T_p` it is the orthogonal projection onto
the fields invariant under `T_p`, the fields of the cosets `ℤp` (Supplement `S-sec:symbols`,
"Cosets"). -/
def translationAverage (S : AddSubgroup (Site K)) :
    Matrix (Fin 4 × Site K) (Fin 4 × Site K) ℝ :=
  Matrix.of fun b c ↦ if b.1 = c.1 ∧ b.2 - c.2 ∈ S then (Nat.card S : ℝ)⁻¹ else 0

variable (S : AddSubgroup (Site K))

/-- The average over `S` of a function of the sites: the sum over the bonds of the same direction is
the sum over `S`. -/
theorem sum_translationAverage_smul [DecidablePred (· ∈ S)] {M : Type*} [AddCommGroup M]
    [Module ℝ M] (f : Fin 4 × Site K → M) (b : Fin 4 × Site K) :
    ∑ c, translationAverage S b c • f c = (Nat.card S : ℝ)⁻¹ • ∑ s : S, f (b.1, b.2 - s) := by
  classical
  simp only [translationAverage, of_apply, ite_smul, zero_smul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b.1 (fun ν _ hν ↦ by simp [Ne.symm hν]) (by simp)]
  simp only [true_and]
  rw [← Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_bij' (fun z hz ↦ ⟨b.2 - z, (Finset.mem_filter.1 hz).2⟩) (fun s _ ↦ b.2 - s)
    (by simp) (by simp) (by simp) (by simp) (by simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
/-- **The average over `S` of a field, direction by direction**: `(A_S B)(μ, y)` is the average over
`S` of `y ↦ B(μ, y)` at `y` (`AddSubgroup.average`). -/
theorem fieldMatrixMap_translationAverage_apply (B : Fin 4 × Site K → E) (b : Fin 4 × Site K) :
    fieldMatrixMap E (translationAverage S) B b = S.average ℝ (fun y ↦ B (b.1, y)) b.2 := by
  rw [fieldMatrixMap_apply, sum_translationAverage_smul, AddSubgroup.average_apply]

variable {S}

/-- **The average over `S` is invariant under the translations of `S`**, bond by bond. -/
theorem fieldMatrixMap_translationAverage_add_of_mem (B : Fin 4 × Site K → E) {s : Site K}
    (hs : s ∈ S) (b : Fin 4 × Site K) :
    fieldMatrixMap E (translationAverage S) B (b.1, b.2 + s) =
      fieldMatrixMap E (translationAverage S) B b := by
  classical
  simp only [fieldMatrixMap_translationAverage_apply, AddSubgroup.average_add_of_mem _ hs]

/-- **The average is invariant under the translations of `S`**: for `s ∈ S`, the translation by
`s` fixes `AB` for every field `B`. -/
theorem fieldEquiv_translation_fieldMatrixMap_translationAverage {s : Site K} (hs : s ∈ S)
    (B : Fin 4 × Site K → E) :
    (LatticeSymm.translation s).fieldEquiv E (fieldMatrixMap E (translationAverage S) B) =
      fieldMatrixMap E (translationAverage S) B := by
  funext b
  rw [LatticeSymm.fieldEquiv_translation, permField_apply]
  simp only [Units.val_one, Pi.one_apply, one_smul, translateBond, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.addLeft_symm, Equiv.coe_addLeft,
    Prod.map, id, neg_add_eq_sub, sub_eq_add_neg]
  exact fieldMatrixMap_translationAverage_add_of_mem B (S.neg_mem hs) b

/-- **The average over `S` fixes the fields invariant under the translations of `S`**. -/
theorem fieldMatrixMap_translationAverage_of_forall {B : Fin 4 × Site K → E}
    (hB : ∀ s ∈ S, ∀ b : Fin 4 × Site K, B (b.1, b.2 + s) = B b) :
    fieldMatrixMap E (translationAverage S) B = B := by
  classical
  funext b
  rw [fieldMatrixMap_translationAverage_apply,
    AddSubgroup.average_eq_self fun s hs y ↦ hB s hs (b.1, y)]

/-- **The average over `S` is idempotent.** -/
theorem fieldMatrixMap_translationAverage_idem (B : Fin 4 × Site K → E) :
    fieldMatrixMap E (translationAverage S) (fieldMatrixMap E (translationAverage S) B) =
      fieldMatrixMap E (translationAverage S) B :=
  fieldMatrixMap_translationAverage_of_forall fun _ hs b ↦
    fieldMatrixMap_translationAverage_add_of_mem B hs b

open Classical in
/-- **The average of a gradient is the gradient of the average**: `A_S (dl) = d(l_S)`. -/
theorem fieldMatrixMap_translationAverage_bondGradient (l : Site K → E) :
    fieldMatrixMap E (translationAverage S) (bondGradient E l) =
      bondGradient E (S.average ℝ l) := by
  funext b
  rw [fieldMatrixMap_translationAverage_apply, bondGradient_apply]
  simp only [bondGradient_apply]
  rw [← AddSubgroup.average_comp_add_right]
  exact congrFun (AddSubgroup.average_sub (fun y ↦ l (y + Pi.single b.1 1)) l) b.2

variable (S)

/-- **The gradient of the plane wave of `q`** is its plane wave field with the amplitude
`v(p) = d1sym p`, `p` the momentum of `q`: `(dψ_q)(μ, x) = (e^{ip_μ} - 1) e^{ip·x}`. -/
theorem bondGradient_planeWave (q : Site K) :
    bondGradient ℂ (planeWave q) = planeWaveField q (MomentumSymbols.d1sym (momentum q)) := by
  funext b
  rw [bondGradient_apply, AddChar.map_add_eq_mul, planeWave_single, planeWaveField,
    MomentumSymbols.d1sym]
  ring

/-- **The average fixes the plane waves which are trivial on `S`**: if `e^{ip·s} = 1` for `s ∈ S`,
then `A(c e^{ip·y}) = c e^{ip·y}`. -/
theorem translationAverage_mulVec_planeWaveField {q : Site K} (hS : ∀ s ∈ S, planeWave q s = 1)
    (c : Fin 4 → ℂ) :
    (translationAverage S).map (↑) *ᵥ planeWaveField q c = planeWaveField q c := by
  classical
  funext b
  have h := sum_translationAverage_smul S (planeWaveField q c) b
  simp only [mulVec, dotProduct, map_apply]
  simp only [Complex.real_smul] at h
  rw [h, planeWaveField]
  have hs (s : S) : c b.1 * planeWave q (b.2 - s) = c b.1 * planeWave q b.2 := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hS s s.2, inv_one,
      mul_one]
  simp only [planeWaveField, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_mul]

/-- **The average over the translations `T_p` which fix the plane wave of `q`** (Supplement
`S-sec:symbols`, "Cosets": `T_p = {y | e^{ip·y} = 1}`), the average `translationAverage` over the
kernel of the plane wave, acting on the fields with values in `E`: the projection onto the fields
of the cosets `ℤp`, which fixes the plane waves of `q`. -/
def planeWaveAverage (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (q : Site K) : (Fin 4 × Site K → E) →L[ℝ] (Fin 4 × Site K → E) :=
  fieldMatrixMap E (translationAverage (planeWave q).ker)

/-- The average over `T_p` is invariant under the translations of `T_p`. -/
theorem fieldEquiv_translation_planeWaveAverage {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {q y : Site K} (hy : y ∈ (planeWave q).ker)
    (B : Fin 4 × Site K → E) :
    (LatticeSymm.translation y).fieldEquiv E (planeWaveAverage E q B) = planeWaveAverage E q B :=
  fieldEquiv_translation_fieldMatrixMap_translationAverage hy B

/-- The average over `T_p` tends to `0` at `0`: it is a continuous linear map. -/
theorem tendsto_planeWaveAverage_nhds_zero (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (q : Site K) :
    Tendsto (planeWaveAverage E q) (𝓝 0) (𝓝 0) :=
  (planeWaveAverage E q).continuous.tendsto' 0 0 (map_zero _)

/-- **The average over `S` does not increase the supremum norm of a field**: its values are
means of values of the field. -/
theorem norm_fieldMatrixMap_translationAverage_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : AddSubgroup (Site K)) :
    ‖fieldMatrixMap E (translationAverage S)‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun b ↦ ?_
  rw [fieldMatrixMap_apply, sum_translationAverage_smul, norm_smul, norm_inv, Real.norm_natCast]
  have hS : (0 : ℝ) < Nat.card S := Nat.cast_pos.2 Nat.card_pos
  calc (Nat.card S : ℝ)⁻¹ * ‖∑ s : S, B (b.1, b.2 - s)‖ ≤ (Nat.card S : ℝ)⁻¹ * ∑ _ : S, ‖B‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun s _ ↦ norm_le_pi_norm B _)) (inv_nonneg.2 hS.le)
    _ = ‖B‖ := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]

/-- **The average over `T_p` does not increase the supremum norm of a field**
(`norm_fieldMatrixMap_translationAverage_le`). -/
theorem norm_planeWaveAverage_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (q : Site K) : ‖planeWaveAverage E q‖ ≤ 1 :=
  norm_fieldMatrixMap_translationAverage_le _

end Average

/-! ### The value at a momentum -/

section Momentum

variable {d K : ℕ} [NeZero K]

/-- **The momentum determines the label**: `q ↦ 2πq̃/K` is injective on `(ℤ/K)^d`. -/
theorem momentum_injective : Function.Injective (momentum : (Fin d → ZMod K) → Fin d → ℝ) := by
  intro q q' h
  funext i
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hi := congrFun h i
  simp only [momentum, div_left_inj₀ hK, mul_right_inj' (by positivity : 2 * Real.pi ≠ 0),
    Int.cast_inj] at hi
  rw [← ZMod.coe_valMinAbs (q i), hi, ZMod.coe_valMinAbs]

/-- **The value of a family of the labels at a momentum `p`**: the sum of `f q` over the labels `q`
of momentum `p`, which is `f q` if `p` is the momentum of `q` (`atMomentum_momentum`) and `0` if `p`
is the momentum of no label (`atMomentum_eq_zero`).  It reads at a fixed momentum `p` the objects
which are indexed by the labels of the tori of a chain, whose sides change along the chain. -/
def atMomentum {α : Type*} [AddCommMonoid α] (f : (Fin d → ZMod K) → α) (p : Fin d → ℝ) : α :=
  ∑ q with momentum q = p, f q

variable {α : Type*} [AddCommMonoid α]

@[simp]
theorem atMomentum_momentum (f : (Fin d → ZMod K) → α) (q : Fin d → ZMod K) :
    atMomentum f (momentum q) = f q := by
  rw [atMomentum, Finset.sum_eq_single_of_mem q (by simp) fun q' hq' hne ↦
    absurd (momentum_injective (Finset.mem_filter.1 hq').2) hne]

theorem atMomentum_eq_zero {f : (Fin d → ZMod K) → α} {p : Fin d → ℝ}
    (hp : ∀ q : Fin d → ZMod K, momentum q ≠ p) : atMomentum f p = 0 :=
  Finset.sum_eq_zero fun q hq ↦ absurd (Finset.mem_filter.1 hq).2 (hp q)

/-- `2πa/K ≡ 0` modulo `2π` exactly when `K` divides `a`. -/
theorem coe_two_pi_mul_div_eq_zero_iff (a : ℤ) :
    ((2 * Real.pi * a / K : ℝ) : Real.Angle) = 0 ↔ (a : ZMod K) = 0 := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  rw [Real.Angle.coe_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨t, ht⟩
    rw [zsmul_eq_mul, eq_div_iff hK] at ht
    refine ⟨t, ?_⟩
    have : (a : ℝ) = K * t := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -ht)
    exact_mod_cast this
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    rw [zsmul_eq_mul, eq_div_iff hK]
    push_cast
    ring

/-- A component of the momentum of a label is `0` modulo `2π` exactly when the component of the
label is `0`. -/
theorem coe_momentum_apply_eq_zero_iff {q : Fin d → ZMod K} {i : Fin d} :
    ((momentum q i : ℝ) : Real.Angle) = 0 ↔ q i = 0 := by
  rw [momentum, coe_two_pi_mul_div_eq_zero_iff, ZMod.coe_valMinAbs]

/-- **The momentum of a label is `0` modulo `2π` exactly at the label `0`.** -/
@[simp]
theorem coe_momentum_eq_zero_iff {q : Fin d → ZMod K} :
    (fun i ↦ (momentum q i : Real.Angle)) = 0 ↔ q = 0 := by
  simp only [funext_iff, Pi.zero_apply, coe_momentum_apply_eq_zero_iff]

/-- A component of the doubled momentum of a label is `0` modulo `2π` exactly when twice the
component of the label is `0`. -/
theorem coe_two_mul_momentum_apply_eq_zero_iff {q : Fin d → ZMod K} {i : Fin d} :
    ((2 * momentum q i : ℝ) : Real.Angle) = 0 ↔ 2 * q i = 0 := by
  have h : 2 * momentum q i = 2 * Real.pi * ((2 * (q i).valMinAbs : ℤ) : ℝ) / K := by
    rw [momentum]
    push_cast
    ring
  rw [h, coe_two_pi_mul_div_eq_zero_iff]
  push_cast
  rfl

/-- **The doubled momentum of a label is `0` modulo `2π` exactly at the labels of order at most
two**: `2p ≡ 0` for `p = momentum q` if and only if `2q = 0`. -/
@[simp]
theorem coe_two_mul_momentum_eq_zero_iff {q : Fin d → ZMod K} :
    (fun i ↦ ((2 * momentum q i : ℝ) : Real.Angle)) = 0 ↔ 2 • q = 0 := by
  simp only [funext_iff, coe_two_mul_momentum_apply_eq_zero_iff, nsmul_eq_mul, Nat.cast_ofNat,
    Pi.mul_apply, Pi.ofNat_apply]

/-- **A momentum of the window** (Supplement `S-prop:top-level`, `S-prop:one-loop-window`): a
momentum `p` with `p ≢ 0` and `2p ≢ 0` modulo `2π`, read componentwise as angles.  At the momentum
of a label `q` of a torus it says `q ≠ 0` and `2q ≠ 0` (`isWindowMomentum_momentum_iff`): the
coset `ℤp` is not `{0}`, and the momenta `±p` differ. -/
structure IsWindowMomentum (p : Fin d → ℝ) : Prop where
  /-- `p ≢ 0` modulo `2π`. -/
  coe_ne_zero : (fun i ↦ (p i : Real.Angle)) ≠ 0
  /-- `2p ≢ 0` modulo `2π`. -/
  coe_two_mul_ne_zero : (fun i ↦ ((2 * p i : ℝ) : Real.Angle)) ≠ 0

/-- The momentum of a label `q` is a momentum of the window exactly when `q ≠ 0` and `2q ≠ 0`. -/
theorem isWindowMomentum_momentum_iff {q : Fin d → ZMod K} :
    IsWindowMomentum (momentum q) ↔ q ≠ 0 ∧ 2 • q ≠ 0 :=
  ⟨fun h ↦ ⟨mt coe_momentum_eq_zero_iff.2 h.coe_ne_zero,
      mt coe_two_mul_momentum_eq_zero_iff.2 h.coe_two_mul_ne_zero⟩,
    fun h ↦ ⟨mt coe_momentum_eq_zero_iff.1 h.1, mt coe_two_mul_momentum_eq_zero_iff.1 h.2⟩⟩

namespace IsWindowMomentum

variable {p : Fin d → ℝ}

/-- A momentum of the window is not `0`. -/
theorem ne_zero (hp : IsWindowMomentum p) : p ≠ 0 := by
  rintro rfl
  exact hp.coe_ne_zero (funext fun _ ↦ by simp)

/-- A label whose momentum is a momentum of the window is not `0`. -/
theorem label_ne_zero (hp : IsWindowMomentum p) {q : Fin d → ZMod K} (hq : momentum q = p) :
    q ≠ 0 :=
  (isWindowMomentum_momentum_iff.1 (hq ▸ hp)).1

/-- A label whose momentum is a momentum of the window is not of order at most two. -/
theorem two_nsmul_label_ne_zero (hp : IsWindowMomentum p) {q : Fin d → ZMod K}
    (hq : momentum q = p) : 2 • q ≠ 0 :=
  (isWindowMomentum_momentum_iff.1 (hq ▸ hp)).2

/-- A momentum of the window is not a period: `d(p) > 0`. -/
theorem momentumDist_pos (hp : IsWindowMomentum p) : 0 < momentumDist (WithLp.toLp 2 p) :=
  momentumDist_toLp_pos_iff.2 hp.coe_ne_zero

/-- Twice a momentum of the window is not a period: `d(2p) > 0`. -/
theorem momentumDist_two_smul_pos (hp : IsWindowMomentum p) :
    0 < momentumDist (2 • WithLp.toLp 2 p) := by
  rw [← WithLp.toLp_smul, momentumDist_toLp_pos_iff]
  simpa [two_mul] using hp.coe_two_mul_ne_zero

end IsWindowMomentum

end Momentum

/-! ### The symbol at one plane wave -/

section Symbol

variable {K : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **The plane waves of the label `q`** as the columns of a matrix: the column `μ` is the plane
wave `e_μ e^{ip·y}` (`planeWaveField`), so that `W_q c = c e^{ip·y}`
(`planeWaveMatrix_mulVec`). -/
def planeWaveMatrix (q : Site K) : Matrix (Fin 4 × Site K) (Fin 4) ℂ :=
  Matrix.of fun b μ ↦ planeWaveField q (Pi.single μ 1) b

@[simp]
theorem planeWaveMatrix_mulVec (q : Site K) (c : Fin 4 → ℂ) :
    planeWaveMatrix q *ᵥ c = planeWaveField q c := by
  funext b
  simp [planeWaveMatrix, planeWaveField, mulVec, dotProduct, Pi.single_apply, mul_comm]

/-- **The symbol of the polarisation of `F` at the plane wave of `q`** (Supplement `S-sec:symbols`,
"Symbols", for a function read on the fields of the cosets of `p`): `K⁻⁴ W_q^* Π_F W_q`, the matrix
of the form `c ↦ K⁻⁴ Π(B^*, B)` at the plane wave `B = c e^{ip·y}`
(`star_dotProduct_planeWaveSymbol_mulVec`), for any function `F`.  For a function whose
coefficients are invariant under the translations it is the symbol `polarisationSymbol F` at the
plane wave of `q` (`planeWaveSymbol_eq_polarisationSymbol`). -/
def planeWaveSymbol (F : (Fin 4 × Site K → E) → ℝ) (q : Site K) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((K : ℂ) ^ 4)⁻¹ • ((planeWaveMatrix q)ᴴ * polarisationMatrix F * planeWaveMatrix q)

/-- **The symbol of a multiple**: `Π̂_{rF}(q) = r Π̂_F(q)` for `F` of class `C²` at `0`. -/
theorem planeWaveSymbol_const_mul {F : (Fin 4 × Site K → E) → ℝ} (hF : ContDiffAt ℝ 2 F 0)
    (r : ℝ) (q : Site K) :
    planeWaveSymbol (fun B ↦ r * F B) q = (r : ℂ) • planeWaveSymbol F q := by
  have h : polarisationMatrix (fun B ↦ r * F B) = (r : ℂ) • polarisationMatrix F := by
    ext b b'
    have hL : (fun B ↦ r * F B) = ContinuousLinearMap.mul ℝ ℝ r ∘ F := rfl
    rw [Matrix.smul_apply, polarisationMatrix_apply, polarisationMatrix_apply, smul_eq_mul,
      ← Complex.ofReal_mul]
    simp only [polarisationCoeff, hL, polarisation_continuousLinearMap_comp hF,
      ContinuousLinearMap.mul_apply', ← Finset.mul_sum, smul_eq_mul]
    rw [mul_left_comm]
  rw [planeWaveSymbol, planeWaveSymbol, h, Matrix.mul_smul, Matrix.smul_mul, smul_comm]

/-- **`c^* Π̂_q c = K⁻⁴ Π(B^*, B)`** at the plane wave `B = c e^{ip·y}` of the label `q`. -/
theorem star_dotProduct_planeWaveSymbol_mulVec (F : (Fin 4 × Site K → E) → ℝ) (q : Site K)
    (c : Fin 4 → ℂ) :
    star c ⬝ᵥ (planeWaveSymbol F q *ᵥ c) =
      ((K : ℂ) ^ 4)⁻¹ * polarisationForm F (planeWaveField q c) := by
  rw [planeWaveSymbol, smul_mulVec, dotProduct_smul, smul_eq_mul,
    polarisationForm_eq_star_dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← star_mulVec, planeWaveMatrix_mulVec]

/-- **For a function with translation invariant coefficients the symbol at the plane wave is the
symbol of the polarisation** (`S-eq:symbol-plane-wave`,
`star_dotProduct_polarisationSymbol_mulVec_eq_inv_mul`). -/
theorem planeWaveSymbol_eq_polarisationSymbol {F : (Fin 4 × Site K → E) → ℝ}
    (hF : IsTranslationInvariantCoeff F) (q : Site K) :
    planeWaveSymbol F q = polarisationSymbol F (planeWave q) :=
  Matrix.ext_of_star_dotProduct_mulVec fun c ↦ by
    rw [star_dotProduct_planeWaveSymbol_mulVec,
      star_dotProduct_polarisationSymbol_mulVec_eq_inv_mul hF]

/-- **The symbol at the plane wave depends only on the polarisation.** -/
theorem planeWaveSymbol_congr_polarisation {F F' : (Fin 4 × Site K → E) → ℝ}
    (h : polarisation F = polarisation F') :
    planeWaveSymbol F = planeWaveSymbol F' := by
  funext q
  simp only [planeWaveSymbol, polarisationMatrix, polarisationCoeff, h]

/-- **The symbol at the plane wave depends only on `F` near `0`** (`polarisation_congr`). -/
theorem planeWaveSymbol_congr {F F' : (Fin 4 × Site K → E) → ℝ} (h : F =ᶠ[𝓝 0] F') :
    planeWaveSymbol F = planeWaveSymbol F' :=
  planeWaveSymbol_congr_polarisation (polarisation_congr h)

/-- **The symbol at the plane wave is blind to constants.** -/
@[simp]
theorem planeWaveSymbol_add_const (F : (Fin 4 × Site K → E) → ℝ) (c : ℝ) :
    planeWaveSymbol (fun B ↦ F B + c) = planeWaveSymbol F :=
  planeWaveSymbol_congr_polarisation (polarisation_add_const F c)

/-- **The symbol at the plane wave is additive** on the functions of class `C²` at `0`. -/
theorem planeWaveSymbol_add {F F' : (Fin 4 × Site K → E) → ℝ} (hF : ContDiffAt ℝ 2 F 0)
    (hF' : ContDiffAt ℝ 2 F' 0) (q : Site K) :
    planeWaveSymbol (F + F') q = planeWaveSymbol F q + planeWaveSymbol F' q := by
  have h : polarisationMatrix (F + F') = polarisationMatrix F + polarisationMatrix F' := by
    ext b b'
    simp [polarisationCoeff_add hF hF']
  rw [planeWaveSymbol, h, Matrix.mul_add, Matrix.add_mul, smul_add]
  rfl

/-- **The symbol at the plane wave is additive on finite sums** of functions of class `C²` at `0`
(`polarisationForm_sum`). -/
theorem planeWaveSymbol_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin 4 × Site K → E) → ℝ}
    (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) 0) (q : Site K) :
    planeWaveSymbol (∑ i ∈ s, F i) q = ∑ i ∈ s, planeWaveSymbol (F i) q :=
  Matrix.ext_of_star_dotProduct_mulVec fun c ↦ by
    simp only [star_dotProduct_planeWaveSymbol_mulVec, polarisationForm_sum s hF, Matrix.sum_mulVec,
      dotProduct_sum, Finset.mul_sum]

/-- **A matrix which maps the plane waves of `q` to those of `q'` moves a form read at them**: if
`A W_q = W_{q'} M` for a `4 × 4` matrix `M`, that is, `A` maps the plane wave `c e^{ip·y}` of `q`
to the plane wave `(Mc) e^{ip'·y}` of `q'`, then `W_q^* Aᵀ C A W_q = M^* (W_{q'}^* C W_{q'}) M`
for every matrix `C` of the bonds, `A` being read as a complex matrix. -/
theorem conjTranspose_planeWaveMatrix_mul_transpose_mul_mul_planeWaveMatrix_of_mul_eq
    {A : Matrix (Fin 4 × Site K) (Fin 4 × Site K) ℝ} {q q' : Site K} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : (A.map (↑) : Matrix _ _ ℂ) * planeWaveMatrix q = planeWaveMatrix q' * M)
    (C : Matrix (Fin 4 × Site K) (Fin 4 × Site K) ℂ) :
    (planeWaveMatrix q)ᴴ * ((A.map (↑) : Matrix _ _ ℂ)ᵀ * C * A.map (↑)) * planeWaveMatrix q =
      Mᴴ * ((planeWaveMatrix q')ᴴ * C * planeWaveMatrix q') * M := by
  have hA' : (A.map (↑) : Matrix _ _ ℂ)ᵀ = (A.map (↑) : Matrix _ _ ℂ)ᴴ := by
    ext b c
    simp
  have h : (planeWaveMatrix q)ᴴ * ((A.map (↑) : Matrix _ _ ℂ)ᴴ * C * A.map (↑)) *
      planeWaveMatrix q = ((A.map (↑) : Matrix _ _ ℂ) * planeWaveMatrix q)ᴴ * C *
        ((A.map (↑) : Matrix _ _ ℂ) * planeWaveMatrix q) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hA', h, hA, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **A matrix which fixes the plane waves of `q` drops out of a form read at them**: if `A` fixes
the plane waves `c e^{ip·y}` of `q`, then `W_q^* Aᵀ C A W_q = W_q^* C W_q` for every matrix `C` of
the bonds, `A` being read as a complex matrix. -/
theorem conjTranspose_planeWaveMatrix_mul_transpose_mul_mul_planeWaveMatrix
    {A : Matrix (Fin 4 × Site K) (Fin 4 × Site K) ℝ} {q : Site K}
    (hA : ∀ c, A.map (↑) *ᵥ planeWaveField q c = planeWaveField q c)
    (C : Matrix (Fin 4 × Site K) (Fin 4 × Site K) ℂ) :
    (planeWaveMatrix q)ᴴ * ((A.map (↑) : Matrix _ _ ℂ)ᵀ * C * A.map (↑)) * planeWaveMatrix q =
      (planeWaveMatrix q)ᴴ * C * planeWaveMatrix q := by
  have hW : (A.map (↑) : Matrix _ _ ℂ) * planeWaveMatrix q =
      planeWaveMatrix q * (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext b μ
    have := congrFun (hA (Pi.single μ 1)) b
    rw [Matrix.mul_one, Matrix.mul_apply]
    simpa [mulVec, dotProduct, planeWaveMatrix] using this
  simpa using conjTranspose_planeWaveMatrix_mul_transpose_mul_mul_planeWaveMatrix_of_mul_eq hW C

/-- **The symbol at the plane wave along a matrix which maps the plane waves of `q` to those of
`q'`**: if `A W_q = W_{q'} M`, then `Π̂_{F ∘ A}(q) = M^* Π̂_F(q') M`, for `F` of class `C²` at `0`
(`polarisationMatrix_comp_fieldMatrixMap`).  The symmetries of the lattice act in this way
(`LatticeSymm.planeWaveSymbol_comp_fieldEquiv`). -/
theorem planeWaveSymbol_comp_fieldMatrixMap_of_mul_eq {F : (Fin 4 × Site K → E) → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) {A : Matrix (Fin 4 × Site K) (Fin 4 × Site K) ℝ} {q q' : Site K}
    {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : (A.map (↑) : Matrix _ _ ℂ) * planeWaveMatrix q = planeWaveMatrix q' * M) :
    planeWaveSymbol (F ∘ fieldMatrixMap E A) q = Mᴴ * planeWaveSymbol F q' * M := by
  rw [planeWaveSymbol, planeWaveSymbol, polarisationMatrix_comp_fieldMatrixMap hF,
    conjTranspose_planeWaveMatrix_mul_transpose_mul_mul_planeWaveMatrix_of_mul_eq hA,
    Matrix.mul_smul, Matrix.smul_mul]

/-- **The symbol at the plane wave along a matrix which fixes the plane waves**: if `A` fixes the
plane waves `c e^{ip·y}` of `q`, then `Π̂_{F ∘ A}(q) = Π̂_F(q)`, for `F` of class `C²` at `0`
(`polarisationMatrix_comp_fieldMatrixMap`).  With the average over the translations which fix the
plane wave (`translationAverage`), the function `F ∘ A` sees only the fields of the cosets `ℤp`,
and has the symbol of `F` at `q`. -/
theorem planeWaveSymbol_comp_fieldMatrixMap {F : (Fin 4 × Site K → E) → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) {A : Matrix (Fin 4 × Site K) (Fin 4 × Site K) ℝ} {q : Site K}
    (hA : ∀ c, A.map (↑) *ᵥ planeWaveField q c = planeWaveField q c) :
    planeWaveSymbol (F ∘ fieldMatrixMap E A) q = planeWaveSymbol F q := by
  rw [planeWaveSymbol, planeWaveSymbol, polarisationMatrix_comp_fieldMatrixMap hF,
    conjTranspose_planeWaveMatrix_mul_transpose_mul_mul_planeWaveMatrix hA]

/-- **The symbol at the plane wave of `q` sees only the fields of the cosets `ℤp`**: precomposing
`F` with the average over `T_p` (`planeWaveAverage`) does not change its symbol at `q`, for `F` of
class `C²` at `0`. -/
theorem planeWaveSymbol_comp_planeWaveAverage {F : (Fin 4 × Site K → E) → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) (q : Site K) :
    planeWaveSymbol (F ∘ planeWaveAverage E q) q = planeWaveSymbol F q :=
  planeWaveSymbol_comp_fieldMatrixMap hF
    (translationAverage_mulVec_planeWaveField _ fun _ hs ↦ AddChar.mem_ker.1 hs)

end Symbol

end CoreLean.WilsonLoop
