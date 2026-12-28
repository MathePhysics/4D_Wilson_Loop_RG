module

public import CoreLean.WilsonLoop.Core.FluctuationGaussian
public import CoreLean.WilsonLoop.Core.LieForm
public import CoreLean.WilsonLoop.Core.RealUnitAverage
public import CoreLean.WilsonLoop.Core.UnitForm
public import CoreLean.WilsonLoop.Core.UnitFormDataCast
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.Re

/-!
# The covariance of the unit lattice: `Γ_S`, `C^{(n)}(Λ)` and `μ_{C^{(n)}(Λ)}`

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`(iii)) integrates
the functions `B̃` on a set `S ⊆ 𝖻^*(𝒪)` of bonds of `T^{(n)}` with values in `𝔤` against the
Gaussian measure whose covariance is the inverse of the form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩`, `Δ^{(n)}`
the form of the unit lattice (`Core/UnitForm.lean`) and `C` the projection of
`def:unit-average`(iii).  The operator of this form with respect to the pairing
`Σ_b tr B̃(b) B̃'(b)` is `Γ_S` (`def:unit-walks`(iii)), and for `S = 𝖻^*(Λ)` its inverse is the
covariance `C^{(n)}(Λ)` of the unit lattice in `Λ`.  This file defines these objects at every pair
of every sequence, as the operator, the covariance and the Gaussian measure of a real quadratic
form (`Core/FluctuationGaussian.lean`).

## Main definitions

* `CoreLean.WilsonLoop.lieQuadForm hG β P T`: the real quadratic form `B̃ ↦ Re β(P B̃, P B̃)` on the
  functions on a finite set `T` of bonds with values in `𝔤`, extended by zero to forms
  (`lieForm`), for a complex bilinear form `β` and a complex linear map `P` of the forms.
* `CoreLean.WilsonLoop.UnitFormData.proj`: the projection `C` of `def:unit-average`(iii) of the
  data of the form.
* `CoreLean.WilsonLoop.unitRealForm`: the form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` on the functions on `T`
  with values in `𝔤` (`def:unit-form`(iii)).
* `CoreLean.WilsonLoop.unitGamma`: its operator `Γ_T` (`def:unit-walks`(iii)).
* `CoreLean.WilsonLoop.unitCovariance`: its inverse `C^{(n)}` (`def:unit-form`(iii)).
* `CoreLean.WilsonLoop.unitGaussian`: the Gaussian measure `μ_{C^{(n)}}` (`def:unit-form`(iii)).

## Main statements

* `CoreLean.WilsonLoop.lieQuadForm_apply`, `unitRealForm_apply`: the values of the forms.
* `CoreLean.WilsonLoop.fluctPairing_lieAd`: the adjoint action `lieAd` preserves the pairing.
* `CoreLean.WilsonLoop.fluctPairing_unitGamma`: `Σ_b tr B̃(b) (Γ_T B̃')(b) = ⟨C B̃, Δ^{(n)} C B̃'⟩`
  (the defining identity of `def:unit-walks`(iii)), for real pairs (the real part).
* `CoreLean.WilsonLoop.unitCovariance_eq_ringInverse_unitGamma`: `C^{(n)} = Γ^{-1}`.
* `CoreLean.WilsonLoop.blockKernel_cast`, `blockKernel_unitGamma_cast`,
  `blockKernel_unitCovariance_cast`: the kernels of `Γ_T` and `C^{(n)}` (of any operator built
  from the data) are invariant under the transport of the block lattice (`UnitFormData.cast`).
* `CoreLean.WilsonLoop.isProbabilityMeasure_unitGaussian`,
  `CoreLean.WilsonLoop.map_unitGaussian_eq_multivariateGaussian`: where the form is positive
  definite, `μ_{C^{(n)}}` is a probability measure, the Gaussian measure with the covariance
  `C^{(n)}`.
* `CoreLean.WilsonLoop.fluctPairing_self_eq_sum_hs2_lieForm`: the pairing `Σ_b ⟨B(b), B(b)⟩` of a
  function on a set of bonds with values in `𝔤` is `Σ_b |B(b)|²` of its extension by zero, with
  upstream's `hs2` (the norm of the proof of `thm:unit-lattice`(i)).
* `CoreLean.WilsonLoop.IsRealUnitAverage.ofReal_mul_fluctPairing_le_unitProj`: the conclusion of
  the proof of `thm:unit-lattice`(i): in a real invertible average, the positivity of a bilinear
  form `β` on the kernel of `Q̃` gives the positivity of `B̃ ↦ β(C B̃, C B̃)` on the functions on
  every `T ⊆ 𝖻'^*`.

## Implementation notes

* **The real part.**  The Core's form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` on the functions with values in
  `𝔤` is real at the real pairs (gauge fields with real currents) of a step.  Its covariance and
  its Gaussian measure are those of the real quadratic form `B̃ ↦ Re ⟨C B̃, Δ^{(n)} C B̃⟩`, which is
  the Core's form wherever that is real; the positivity of `thm:unit-lattice`(i) states that it is
  real and bounded below (`Core/UnitLattice.lean`).  At complex pairs (`thm:unit-lattice`(iii))
  the Core's `Γ_S` is the complex operator of the complex bilinear form `unitForm` on the
  complexified functions, which `LinearMap.BilinForm.symmCompOfNondegenerate` gives over `ℂ`
  without a new definition; it is not defined here.
* **Total definitions.**  `unitCovariance` is `formCovariance`, zero where the form is not
  positive definite, and `unitGaussian` is `gaussianOfForm`, the zero measure where `e^{-Q/2}` is
  not integrable; the Core defines `C^{(n)}(Λ)` and `μ_{C^{(n)}(Λ)}` "whenever this form is
  positive definite", and the statements here assume it.
* **Sets of bonds.**  `T` is any finite set of bonds of the unit lattice; the Core's sets are
  `S ⊆ 𝖻^*(𝒪)` and `𝖻^*(Λ)` (`Core/UnitLattice.lean`).

## References

* Core, `def:unit-average`(iii), `def:unit-form`(iii), `def:unit-walks`(iii), the remark after
  `def:unit-walks`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LinearMap

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup Lattices SequenceIndex MultiscaleAverages SequenceAverages

/-! ### The real quadratic form of a complex bilinear form on `𝔤`-valued functions -/

section LieQuadForm

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The real quadratic form of a complex bilinear form on the functions with values in `𝔤`**:
`B̃ ↦ Re β(P B̃, P B̃)` on the functions `B̃` on a finite set `T` of bonds with values in `𝔤`,
extended by zero to forms (`lieForm`), for a complex bilinear form `β` and a complex linear map
`P` of the forms.  For `β = Δ^{(n)}` and `P = C` it is the form of `def:unit-form`(iii)
(`unitRealForm`). -/
def lieQuadForm (β : LinearMap.BilinForm ℂ (Form1 N n)) (P : Form1 N n →ₗ[ℂ] Form1 N n)
    (T : Finset (Fin 4 × Site n)) : QuadraticForm ℝ (T → LieSpace hG) :=
  LinearMap.BilinMap.toQuadraticMap
    (β.re.compl₁₂ (P.restrictScalars ℝ ∘ₗ lieForm hG T) (P.restrictScalars ℝ ∘ₗ lieForm hG T))

variable {hG}

theorem lieQuadForm_apply (β : LinearMap.BilinForm ℂ (Form1 N n)) (P : Form1 N n →ₗ[ℂ] Form1 N n)
    (T : Finset (Fin 4 × Site n)) (B : T → LieSpace hG) :
    lieQuadForm hG β P T B = (β (P (lieForm hG T B)) (P (lieForm hG T B))).re :=
  rfl

/-- **The polar form of `lieQuadForm`** for a symmetric `β`: `Re β(P B̃, P B̃')`. -/
theorem associated_lieQuadForm {β : LinearMap.BilinForm ℂ (Form1 N n)} (hβ : β.IsSymm)
    (P : Form1 N n →ₗ[ℂ] Form1 N n) (T : Finset (Fin 4 × Site n)) (B B' : T → LieSpace hG) :
    QuadraticMap.associated (lieQuadForm hG β P T) B B' =
      (β (P (lieForm hG T B)) (P (lieForm hG T B'))).re := by
  rw [lieQuadForm, QuadraticMap.associated_left_inverse ℝ fun x y ↦ ?_]
  · rfl
  · rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, hβ.re.eq]

end LieQuadForm

/-- **The adjoint action is an isometry of the pairing**: `Ad_v` (`lieAd`) preserves
`Σ_b tr B̃(b) B̃'(b)`, each `Ad_{v(b_-)}` being an isometry of `𝔤` (`LieSpace.adIsometry`). -/
theorem fluctPairing_lieAd {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}
    {T : Finset (Fin 4 × Site n)} {v : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {hv : ∀ x, v x ∈ G.carrier} (B B' : T → LieSpace hG) :
    fluctPairing T (LieSpace hG) (lieAd hG T hv B) (lieAd hG T hv B') =
      fluctPairing T (LieSpace hG) B B' := by
  simp only [fluctPairing_apply, lieAd_apply, LinearIsometryEquiv.inner_map_map]

/-! ### The form, its operator `Γ`, the covariance and the Gaussian measure -/

/-- **A form of the unit lattice with its projection `C`** (Core, `def:unit-form`(iii), `def:unit-average`(iii)): the symmetric bilinear form `Δ^{(n)}`
of a step on the forms of the unit lattice with `n` sites per side, and the linear map `C` along which it is read. The Gaussian weight of a step depends on
its data through these two only. They are given by a pair on the torus (`UnitFormData.forms`), and by the operators on the Dirichlet domain of a step on a
support (`def:step-setting`). The parameter `hG` names the Lie algebra on which the form is read. -/
structure StepForms {N : ℕ} {G : GaugeGroup N} (_hG : G.LieInput) (n : ℕ) where
  /-- The bilinear form `Δ^{(n)}`. -/
  form : LinearMap.BilinForm ℂ (Form1 N n)
  /-- The projection `C`. -/
  proj : Form1 N n →ₗ[ℂ] Form1 N n
  /-- The form is symmetric. -/
  isSymm : form.IsSymm

section UnitCovariance

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m) (T : Finset (Fin 4 × Site (L * m)))

/-- **The projection `C` of the data** (Core, `def:unit-average`(iii)): `unitProj` at
`V^{(n)} = M^n(𝐔)` with the set `𝖼'` of the coordinate sets. -/
def UnitFormData.proj : Form1 N (L * m) →ₗ[ℂ] Form1 N (L * m) :=
  unitProj d.r L d.config d.sets.coarse

omit [NeZero N] in
@[simp]
theorem UnitFormData.proj_apply (B : Form1 N (L * m)) :
    d.proj B = unitProj d.r L d.config d.sets.coarse B :=
  rfl

/-- The form of the unit lattice of the data, with its projection. -/
def UnitFormData.forms : StepForms hG (L * m) :=
  ⟨unitForm hG d, d.proj, isSymm_unitForm⟩

@[simp]
theorem UnitFormData.forms_form : (d.forms hG).form = unitForm hG d :=
  rfl

@[simp]
theorem UnitFormData.forms_proj : (d.forms hG).proj = d.proj :=
  rfl

/-- The data of a pair on the torus give a form of the unit lattice with its projection. -/
instance : CoeDep (UnitFormData N L m) d (StepForms hG (L * m)) :=
  ⟨d.forms hG⟩

end UnitCovariance

section Covariance

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} (d : StepForms hG n) (T : Finset (Fin 4 × Site n))

/-- **The form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` of the unit lattice** (Core, `def:unit-form`(iii)) on the
functions on a set `T` of bonds with values in `𝔤`, extended by zero: the real part of the form of the
unit lattice at `C B̃`, `C = d.proj` the projection of `def:unit-average`(iii) at `V^{(n)} = M^n(𝐔)`. -/
def unitRealForm : QuadraticForm ℝ (T → LieSpace hG) :=
  lieQuadForm hG d.form d.proj T

/-- **The operator `Γ_T`** (Core, `def:unit-walks`(iii)) of the form of the unit lattice on the
functions on `T`, with respect to the pairing `Σ_b tr B̃(b) B̃'(b)`
(`fluctPairing_unitGamma`). -/
def unitGamma : Module.End ℝ (T → LieSpace hG) :=
  formOperator (unitRealForm hG d T)

/-- **The covariance of the unit lattice** (Core, `def:unit-form`(iii)): the inverse of the form
`B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` on the functions on `T` with values in `𝔤`, `C^{(n)}(Λ)` for
`T = 𝖻^*(Λ)`; the zero operator where the form is not positive definite. -/
def unitCovariance : Module.End ℝ (T → LieSpace hG) :=
  formCovariance (unitRealForm hG d T)

/-- **The Gaussian measure `μ_{C^{(n)}(Λ)}`** (Core, `def:unit-form`(iii)) of the covariance of the
unit lattice, on the functions on `T` with values in `𝔤` (`T = 𝖻^*(Λ)`). -/
def unitGaussian : Measure (T → LieSpace hG) :=
  gaussianOfForm (unitRealForm hG d T)

variable {hG d T}

/-- The value of the form: the real part of `⟨C B̃, Δ^{(n)} C B̃⟩`. -/
theorem unitRealForm_eq (B : T → LieSpace hG) :
    unitRealForm hG d T B = (d.form (d.proj (lieForm hG T B)) (d.proj (lieForm hG T B))).re :=
  rfl

/-- The value of the form of a pair on the torus: the real part of `⟨C B̃, Δ^{(n)} C B̃⟩`. -/
theorem unitRealForm_apply [NeZero N] {L m : ℕ} [NeZero (L * m)] {d : UnitFormData N L m} {T : Finset (Fin 4 × Site (L * m))}
    (B : T → LieSpace hG) :
    unitRealForm hG d T B =
      (unitForm hG d (d.proj (lieForm hG T B)) (d.proj (lieForm hG T B))).re :=
  rfl

/-- **The defining identity of `Γ_T`** (Core, `def:unit-walks`(iii)):
`Σ_b tr B̃(b) (Γ_T B̃')(b) = ⟨C B̃, Δ^{(n)} C B̃'⟩` (its real part). -/
theorem fluctPairing_unitGamma (B B' : T → LieSpace hG) :
    fluctPairing T (LieSpace hG) (unitGamma hG d T B) B' =
      (d.form (d.proj (lieForm hG T B)) (d.proj (lieForm hG T B'))).re := by
  rw [unitGamma, fluctPairing_formOperator, unitRealForm, associated_lieQuadForm d.isSymm]

/-- **`C^{(n)} = Γ^{-1}`** (the remark after `def:unit-walks`: "for `S = 𝖻^*(Λ)` the inverse of
`Γ_S` is the covariance `C^{(n)}(Λ)`"). -/
theorem unitCovariance_eq_ringInverse_unitGamma :
    unitCovariance hG d T = Ring.inverse (unitGamma hG d T) :=
  rfl

/-- Where the form is positive definite, `Γ_T C^{(n)} = 1`. -/
theorem unitGamma_mul_unitCovariance (hQ : (unitRealForm hG d T).PosDef) :
    unitGamma hG d T * unitCovariance hG d T = 1 :=
  formOperator_formCovariance hQ

/-- Where the form is positive definite, `C^{(n)} Γ_T = 1`. -/
theorem unitCovariance_mul_unitGamma (hQ : (unitRealForm hG d T).PosDef) :
    unitCovariance hG d T * unitGamma hG d T = 1 :=
  formCovariance_formOperator hQ

/-- Where the form is positive definite, `μ_{C^{(n)}}` is a probability measure. -/
theorem isProbabilityMeasure_unitGaussian
    (hQ : (unitRealForm hG d T).PosDef) :
    IsProbabilityMeasure (unitGaussian hG d T) :=
  isProbabilityMeasure_gaussianOfForm hQ

/-- **`μ_{C^{(n)}}` is the Gaussian measure with the covariance `C^{(n)}`** (Core,
`def:unit-form`(iii)): in the coordinates of an orthonormal basis of `𝔤` it is
`multivariateGaussian 0 Ĉ`, `Ĉ` the matrix of `C^{(n)}` in these coordinates. -/
theorem map_unitGaussian_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hQ : (unitRealForm hG d T).PosDef)
    (b : OrthonormalBasis ι ℝ (LieSpace hG)) :
    (unitGaussian hG d T).map
        (fun B ↦ WithLp.toLp 2 (piOrthonormalCoords T b B)) =
      multivariateGaussian 0 (LinearMap.toMatrix'
        ((piOrthonormalCoords T b).toLinearMap ∘ₗ unitCovariance hG d T ∘ₗ
          (piOrthonormalCoords T b).symm.toLinearMap)) :=
  map_gaussianOfForm_eq_multivariateGaussian_formCovariance hQ b

end Covariance

/-! ### Transport along an equality of sizes -/

section Cast

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L L' m m' : ℕ} [NeZero (L * m)]
  [NeZero (L' * m')]

omit [NeZero N] in
/-- **An operator built from the data of the unit lattice has transported kernels under the
transport of the block lattice**: for a construction `Φ` of an operator on the functions on a set
of bonds from the data (such as `Γ_T`, `unitGamma`, and `C^{(n)}`, `unitCovariance`), the data
`d.cast eL e` on the block lattice with `m' = m` sites per side and the side `L' = L` of the
blocks, and the transported set of bonds `T'`, the kernel `𝒦(c, c')` of `Φ (d.cast eL e) T'` at
the transported bonds `c`, `c'` is that of `Φ d T` at `b`, `b'`. -/
theorem blockKernel_cast
    (Φ : ∀ (L m : ℕ) [NeZero (L * m)], UnitFormData N L m → (T : Finset (Fin 4 × Site (L * m))) →
      Module.End ℝ (T → LieSpace hG))
    (d : UnitFormData N L m) (eL : L = L') (e : m = m') (h : L * m = L' * m')
    {T : Finset (Fin 4 × Site (L * m))} {T' : Finset (Fin 4 × Site (L' * m'))}
    (hT : T' = T.map (Site.bondCastEquiv h).toEmbedding) {b b' : T} {c c' : T'}
    (hc : c.1 = Site.bondCastEquiv h b.1) (hc' : c'.1 = Site.bondCastEquiv h b'.1) :
    blockKernel (Φ L' m' (d.cast eL e) T') c c' = blockKernel (Φ L m d T) b b' := by
  subst eL e
  simp only [Site.bondCastEquiv_rfl, Equiv.refl_toEmbedding, Finset.map_refl] at hT
  subst hT
  obtain rfl : c = b := Subtype.ext (by simpa using hc)
  obtain rfl : c' = b' := Subtype.ext (by simpa using hc')
  simp

/-- **The kernels of `Γ_T` are invariant under the transport of the block lattice** (Core,
`def:unit-walks`(iii)): the case `Φ = unitGamma` of `blockKernel_cast`. -/
theorem blockKernel_unitGamma_cast (d : UnitFormData N L m) (eL : L = L') (e : m = m')
    (h : L * m = L' * m') {T : Finset (Fin 4 × Site (L * m))}
    {T' : Finset (Fin 4 × Site (L' * m'))} (hT : T' = T.map (Site.bondCastEquiv h).toEmbedding)
    {b b' : T} {c c' : T'} (hc : c.1 = Site.bondCastEquiv h b.1)
    (hc' : c'.1 = Site.bondCastEquiv h b'.1) :
    blockKernel (unitGamma hG (d.cast eL e) T') c c' = blockKernel (unitGamma hG d T) b b' := by
  subst eL e
  simp only [Site.bondCastEquiv_rfl, Equiv.refl_toEmbedding, Finset.map_refl] at hT
  subst hT
  obtain rfl : c = b := Subtype.ext (by simpa using hc)
  obtain rfl : c' = b' := Subtype.ext (by simpa using hc')
  simp only [UnitFormData.cast_rfl, Site.bondCastEquiv_rfl, Equiv.refl_toEmbedding, Finset.map_refl]

/-- **The kernels of the covariance `C^{(n)}` are invariant under the transport of the block
lattice** (Core, `def:unit-form`(iii)): the case `Φ = unitCovariance` of `blockKernel_cast`. -/
theorem blockKernel_unitCovariance_cast (d : UnitFormData N L m) (eL : L = L') (e : m = m')
    (h : L * m = L' * m') {T : Finset (Fin 4 × Site (L * m))}
    {T' : Finset (Fin 4 × Site (L' * m'))} (hT : T' = T.map (Site.bondCastEquiv h).toEmbedding)
    {b b' : T} {c c' : T'} (hc : c.1 = Site.bondCastEquiv h b.1)
    (hc' : c'.1 = Site.bondCastEquiv h b'.1) :
    blockKernel (unitCovariance hG (d.cast eL e) T') c c' =
      blockKernel (unitCovariance hG d T) b b' := by
  subst eL e
  simp only [Site.bondCastEquiv_rfl, Equiv.refl_toEmbedding, Finset.map_refl] at hT
  subst hT
  obtain rfl : c = b := Subtype.ext (by simpa using hc)
  obtain rfl : c' = b' := Subtype.ext (by simpa using hc')
  simp only [UnitFormData.cast_rfl, Site.bondCastEquiv_rfl, Equiv.refl_toEmbedding, Finset.map_refl]

end Cast

/-! ### Positivity on the kernel of `Q̃` and positivity at `C B̃` -/

section KernelPositivity

open scoped ComplexOrder

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **The pairing of the restrictions of a form is monotone in the set of bonds**:
`Σ_{b ∈ T} |proj X(b)|² ≤ Σ_{b ∈ T'} |proj X(b)|²` for `T ⊆ T'`. -/
theorem fluctPairing_lieRestrict_le_of_subset {n : ℕ} [NeZero n] {T T' : Finset (Fin 4 × Site n)}
    (h : T ⊆ T') (X : Form1 N n) :
    fluctPairing T (LieSpace hG) (lieRestrict hG T X) (lieRestrict hG T X) ≤
      fluctPairing T' (LieSpace hG) (lieRestrict hG T' X) (lieRestrict hG T' X) := by
  let f : Fin 4 × Site n → ℝ := fun b ↦ ‖LieSpace.proj hG (X b.1 b.2)‖ ^ 2
  simp only [fluctPairing_self_eq_sum_norm_sq, lieRestrict_apply]
  exact ((Finset.sum_coe_sort T f).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _)).trans_eq
    (Finset.sum_coe_sort T' f).symm

/-- **The pairing of a function with values in `𝔤` is the sum of the squared norms of its
extension by zero** (Core, `def:group`(ii), the norm `Σ_b tr B(b)²` of the proof of
`thm:unit-lattice`(i)): for a function `B` on a finite set `T` of bonds with values in `𝔤`,
`Σ_{b ∈ T} ⟨B(b), B(b)⟩ = Σ_b |B(b)|²`, the second sum over all the bonds of the extension by zero
`lieForm T B`, with upstream's `hs2 X = re tr X^* X` (normalised trace). -/
theorem fluctPairing_self_eq_sum_hs2_lieForm {n : ℕ} [NeZero n] {T : Finset (Fin 4 × Site n)}
    (B : T → LieSpace hG) :
    fluctPairing T (LieSpace hG) B B = ∑ b : Fin 4 × Site n, hs2 (lieForm hG T B b.1 b.2) := by
  rw [fluctPairing_apply, ← Finset.sum_subset (Finset.subset_univ T) fun b _ hb ↦ by
    rw [lieForm_apply_of_notMem B hb, ← traceForm_self, map_zero]]
  rw [← Finset.sum_coe_sort T]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [lieForm_apply_of_mem B b.2, ← traceForm_self, ← LieSpace.inner_def]

variable {L m : ℕ} [NeZero (L * m)] {r : ℝ} {V : Config N (L * m)} {S : CoordinateSets L m}
  {T : Finset (Fin 4 × Site (L * m))}

variable (hG) in
/-- **`C B̃` is a function on `𝖻'` with values in `𝔤`**, for a function `B̃` on `T ⊆ 𝖻'^*`, in a
real invertible average (Core, `def:unit-average`(iii)): the extension by zero of its restriction
to `𝖻'` (`IsRealUnitAverage.unitProj_apply_mem_lie`, `unitProj_lieForm_apply_of_notMem_fine`). -/
theorem IsRealUnitAverage.lieForm_lieRestrict_unitProj_lieForm
    (hV : IsRealUnitAverage G r L V S.coarse) (hT : T ⊆ S.starBonds) (B : T → LieSpace hG) :
    lieForm hG S.fine (lieRestrict hG S.fine (unitProj r L V S.coarse (lieForm hG T B))) =
      unitProj r L V S.coarse (lieForm hG T B) :=
  lieForm_lieRestrict (fun b _ ↦ hV.unitProj_apply_mem_lie hG (lieForm_apply_mem B) b.1 b.2)
    fun _ _ h ↦ unitProj_lieForm_apply_of_notMem_fine hT B h

/-- **Positivity on the kernel of `Q̃` gives the positivity at `C B̃` on the functions on `𝖻'^*`**
(Core, the conclusion of the proof of `thm:unit-lattice`(i): "Let `B = C B̃`, so that `Q̃ B = 0`
[...].  Since `B = B̃` on `𝖻^*(𝒪)`, this is (i)"): in a real invertible average at the bonds of
`𝖼'` (`IsRealUnitAverage`), if a complex bilinear form `β` of the forms satisfies
`γ Σ_b tr B(b)² ≤ β(B, B)`, in the order of `ℂ`, for the functions `B` on `𝖻'` with values in `𝔤`
and `Q̃ B = 0` on `𝖼'`, then `γ Σ_b tr B̃(b)² ≤ β(C B̃, C B̃)` for the functions `B̃` with values in
`𝔤` on every set `T ⊆ 𝖻'^*`.  Indeed `C B̃` is such a function `B`
(`IsRealUnitAverage.lieForm_lieRestrict_unitProj_lieForm`, `unitQ_unitProj`), whose restriction to
`T` is `B̃` (`lieRestrict_unitProj_lieForm`, `fluctPairing_lieRestrict_le_of_subset`). -/
theorem IsRealUnitAverage.ofReal_mul_fluctPairing_le_unitProj
    (hV : IsRealUnitAverage G r L V S.coarse) (hL : Odd L) (hm : 3 ≤ m)
    {β : LinearMap.BilinForm ℂ (Form1 N (L * m))} {γ : ℝ} (hγ : 0 ≤ γ)
    (hβ : ∀ B : S.fine → LieSpace hG,
      (∀ c ∈ S.coarse, unitQ r L V (lieForm hG S.fine B) c.1 c.2 = 0) →
        ((γ * fluctPairing S.fine (LieSpace hG) B B : ℝ) : ℂ) ≤
          β (lieForm hG S.fine B) (lieForm hG S.fine B))
    (hT : T ⊆ S.starBonds) (B : T → LieSpace hG) :
    ((γ * fluctPairing T (LieSpace hG) B B : ℝ) : ℂ) ≤
      β (unitProj r L V S.coarse (lieForm hG T B)) (unitProj r L V S.coarse (lieForm hG T B)) := by
  have : NeZero m := ⟨by omega⟩
  have hC := hV.lieForm_lieRestrict_unitProj_lieForm hG hT B
  set X := unitProj r L V S.coarse (lieForm hG T B)
  have hle := fluctPairing_lieRestrict_le_of_subset (hG := hG) (hT.trans S.starBonds_subset) X
  rw [lieRestrict_unitProj_lieForm hT B] at hle
  calc ((γ * fluctPairing T (LieSpace hG) B B : ℝ) : ℂ)
      ≤ ((γ * fluctPairing S.fine (LieSpace hG) (lieRestrict hG S.fine X)
          (lieRestrict hG S.fine X) : ℝ) : ℂ) :=
        Complex.real_le_real.2 (mul_le_mul_of_nonneg_left hle hγ)
    _ ≤ β (lieForm hG S.fine (lieRestrict hG S.fine X))
          (lieForm hG S.fine (lieRestrict hG S.fine X)) :=
        hβ _ fun c hc ↦ by rw [hC]; exact unitQ_unitProj hL hm hc (hV.isUnit c hc) _
    _ = β X X := by rw [hC]

end KernelPositivity

end WilsonLoop

end CoreLean
