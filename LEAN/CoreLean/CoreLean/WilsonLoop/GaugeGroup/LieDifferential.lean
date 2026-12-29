module

public import Mathlib.Algebra.Lie.OfAssociative
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.RelativeTrace
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Trace
public import CoreLean.WilsonLoop.GaugeGroup.ComplexRepresentation
public import CoreLean.WilsonLoop.GaugeGroup.InvariantForms

/-!
# The differential of a representation as a Lie-algebra homomorphism, and its trace form

For a unitary representation `π` of `G`, [WL] uses three properties of the differential
`dπ` and of `π_*(Y) = -i dπ(iY)` on `𝔤`:

* `dπ` is a homomorphism of Lie algebras, so that `Tr ∘ dπ` vanishes on the commutators, which
  span `Lie G` for a simple group: `Tr π_*(Y) = 0` for `Y ∈ 𝔤` (`lem:near-one`);
* the numbers `tr(π_*(Y) π_*(Z))` are real for `Y, Z ∈ 𝔤`, since both factors are Hermitian
  (`eq:flux-moments` and the proof of `eq:casimir-number`);
* the form `(Y, Z) ↦ tr(π_*(Y) π_*(Z))` on `𝔤` is real, bilinear and `Ad`-invariant, hence a real
  multiple of `Y ⋅ Z = tr(YZ)` for a simple group (`lem:invariant-forms`), the multiple being
  `C₂(π)/d_𝔤` with the Casimir number `C₂(π) = ∑_α tr(π_*(t_α)²)`: the second identity of
  `eq:casimir-number`.

## Main definitions

* `CoreLean.WilsonLoop.UnitaryRep.lieDifferential π hG`: `X ↦ dπ(iX)` as a homomorphism of real Lie
  algebras from `𝔤` (with the bracket `⁅X, Y⁆ = i[X, Y]` of `GaugeGroup.LieSpace`) to the
  matrices of size `n` (with the commutator).
* `CoreLean.WilsonLoop.UnitaryRep.differentialTraceForm π hG`: the real bilinear form
  `(Y, Z) ↦ tr(π_*(Y) π_*(Z))` on `𝔤`.
* `CoreLean.WilsonLoop.UnitaryRep.casimirNumber π hG`: the Casimir number `C₂(π)`, the trace of
  `differentialTraceForm` relative to the scalar product of `𝔤`.

## Main statements

* `CoreLean.GaugeGroup.IsSimple.derivedSeries_one_eq_top`: the Lie algebra of a simple group is
  perfect.
* `CoreLean.WilsonLoop.UnitaryRep.apply_expChart_smul`: `π(e^{itZ}) = e^{t dπ(iZ)}`.
* `CoreLean.WilsonLoop.UnitaryRep.differentialₗ_adHom`: `dπ(i Ad_g X) = Ad_{π(g)} dπ(iX)` on `𝔤`.
* `CoreLean.WilsonLoop.UnitaryRep.differentialₗ_lie`: `dπ(i⁅X, Y⁆) = [dπ(iX), dπ(iY)]`.
* `CoreLean.WilsonLoop.UnitaryRep.trace_complexDifferential_of_mem_lie`,
  `UnitaryRep.trace_complexDifferential`: **[WL] `lem:near-one`, first claim**: `Tr π_*(Y) = 0` for
  `Y ∈ 𝔤`, and for `Y ∈ 𝔤^c`, if `G` is simple; the `_of_derivedSeries` versions assume only
  that `𝔤` is perfect.
* `CoreLean.WilsonLoop.UnitaryRep.im_ntr_complexDifferential_mul`: `tr(π_*(Y) π_*(Z))` is real.
* `CoreLean.WilsonLoop.UnitaryRep.differentialTraceForm_adHom`: the trace form is `Ad`-invariant.
* `CoreLean.WilsonLoop.UnitaryRep.casimirNumber_eq_sum`: `C₂(π) = ∑_α tr(π_*(t_α)²)` for every
  orthonormal basis `(t_α)` of `𝔤`.
* `CoreLean.WilsonLoop.UnitaryRep.ntr_complexDifferential_mul_eq_casimirNumber_mul`: **the second
  identity of [WL] `eq:casimir-number`**: `tr(π_*(Y) π_*(Z)) = (C₂(π)/d_𝔤) tr(YZ)` for
  `Y, Z ∈ 𝔤`, if `G` is simple.

## Implementation notes

* [WL] takes for granted that `dπ` is a homomorphism of Lie algebras.  Here it is proved from the
  equivariance `dπ(i Ad_g X) = π(g) dπ(iX) π(g)⁻¹` (`UnitaryRep.IsDifferential.Ad`) at
  `g = e^{itZ}`, differentiated at `t = 0`: the left side has the derivative `dπ(i⁅Z, X⁆)`
  (`GaugeGroup.LieSpace.hasDerivAt_adHom_expChart`), the right side, `π(e^{itZ}) = e^{t dπ(iZ)}`,
  the commutator `[dπ(iZ), dπ(iX)]` (`GaugeGroup.hasDerivAt_Ad_expU_smul`).
* That a linear map on a perfect Lie algebra vanishing on brackets vanishes is
  `LinearMap.eq_zero_of_map_lie_of_derivedSeries`; the Lie algebra `𝔤` of a simple group is
  simple (`GaugeGroup.IsSimple.lieAlgebra_isSimple`), hence perfect
  (`GaugeGroup.IsSimple.derivedSeries_one_eq_top`).
* [WL] obtains the constant `C₂(π)/d_𝔤` by taking the trace of the first identity of
  `eq:casimir-number`, `∑_α π_*(t_α)² = C₂(π)`; here it is the trace of the trace form relative to
  the scalar product, divided by `d_𝔤` (`LinearMap.BilinForm.relTrace_div_finrank_of_eq`), so
  that the first identity (Schur's lemma) is not needed.  The first identity and `C₂(π) > 0` are
  in `GaugeGroup/CasimirOperator.lean` (`Irrep.casimirOperator_eq_smul_one`,
  `UnitaryRep.casimirNumber_pos`).
* The statements are for every continuous unitary representation `π : UnitaryRep G n`; [WL]
  states them for an irreducible `π`, and irreducibility is not used.  Claims 2 and 3 of
  `lem:near-one` (`det π = 1` and the character near one) are in `GaugeGroup/NearOne.lean`.

## References

* [WL] `app:conventions`, `lem:near-one`, `eq:flux-moments`, `eq:casimir-number`,
  `lem:invariant-forms`.
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, Theorem 3.28.
-/

@[expose] public section

open Complex

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-- **The Lie algebra `𝔤` of a simple group is perfect**: `⁅𝔤, 𝔤⁆ = 𝔤`, since `𝔤` is a simple Lie
algebra (`GaugeGroup.IsSimple.lieAlgebra_isSimple`). -/
theorem GaugeGroup.IsSimple.derivedSeries_one_eq_top {N : ℕ} {G : GaugeGroup N}
    (hsimple : G.IsSimple) (hG : G.LieInput) :
    LieAlgebra.derivedSeries ℝ (GaugeGroup.LieSpace hG) 1 = ⊤ :=
  have := hsimple.lieAlgebra_isSimple hG
  LieAlgebra.IsSimple.derivedSeries_one_eq_top ℝ _

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`tr AB` is real for Hermitian `A`, `B`**, with the normalised trace
(`Matrix.IsHermitian.im_trace_mul`). -/
theorem im_ntr_mul_of_isHermitian {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (ntr (A * B)).im = 0 := by
  rw [ntr, ← ofReal_natCast, ← ofReal_inv, im_ofReal_mul, hA.im_trace_mul hB, mul_zero]

namespace UnitaryRep

open GaugeGroup.LieSpace

variable {n : ℕ} (π : UnitaryRep G n) (hG : G.LieInput)

/-! ### The differential as a homomorphism of Lie algebras -/

section LieHom

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **`dπ` is equivariant on `𝔤`**: `dπ(i Ad_g X) = Ad_{π(g)} dπ(iX)` for `g ∈ G`
(`UnitaryRep.IsDifferential.Ad`). -/
theorem differentialₗ_adHom (g : G.carrier) (X : GaugeGroup.LieSpace hG) :
    π.differentialₗ hG (adHom hG g X) = Ad (π.toGL g) (π.differentialₗ hG X) := by
  have h : π.IsDifferential (val (adHom hG g X)) (Ad (π.toGL g) (π.differentialₗ hG X)) :=
    (π.isDifferential_differential (val_mem X)).Ad g
  exact (h.eq_differential (val_mem _)).symm

/-- **`π(e^{itZ}) = e^{t dπ(iZ)}`** for `Z ∈ 𝔤` and real `t`. -/
theorem apply_expChart_smul (Z : GaugeGroup.LieSpace hG) (t : ℝ) :
    (π (expChart (t • Z)) : Matrix (Fin n) (Fin n) ℂ) =
      NormedSpace.exp (t • π.differentialₗ hG Z) := by
  have hZ := (π.isDifferential_differential (val_mem Z)) t
  rw [differentialₗ_apply, ← hZ (by
    rw [← coe_expChart_smul]
    exact (expChart (t • Z)).2)]
  exact congrArg (fun g ↦ (π g : Matrix (Fin n) (Fin n) ℂ))
    (Subtype.ext (coe_expChart_smul t Z))

/-- **`dπ` is a homomorphism of Lie algebras** (Hall, Theorem 3.28; [WL] `lem:near-one`):
`dπ(i⁅Z, X⁆) = [dπ(iZ), dπ(iX)]` for `Z, X ∈ 𝔤`, with the bracket `⁅Z, X⁆ = i[Z, X]` of `𝔤`.
Both sides are the derivatives at `t = 0` of `dπ(i Ad_{e^{itZ}} X) = Ad_{π(e^{itZ})} dπ(iX)`. -/
theorem differentialₗ_lie (Z X : GaugeGroup.LieSpace hG) :
    π.differentialₗ hG ⁅Z, X⁆ = ⁅π.differentialₗ hG Z, π.differentialₗ hG X⁆ := by
  set D := π.differentialₗ hG Z
  set M := π.differentialₗ hG X
  have h₁ := (LinearMap.toContinuousLinearMap (π.differentialₗ hG)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (hasDerivAt_adHom_expChart Z X)
  have h₂ : HasDerivAt (fun t : ℝ ↦ Ad (expU ((I * t) • (-I • D))) M) (D * M - M * D) 0 := by
    convert GaugeGroup.hasDerivAt_Ad_expU_smul (-I • D) M using 1
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, mul_neg, I_mul_I, neg_neg,
      one_smul]
  have e : (fun t : ℝ ↦ π.differentialₗ hG (adHom hG (expChart (t • Z)) X)) =
      fun t : ℝ ↦ Ad (expU ((I * t) • (-I • D))) M := by
    funext t
    have hs : (I * t) • (-I • D) = t • D := by
      rw [smul_smul, mul_neg, mul_comm I, mul_assoc, I_mul_I, mul_neg_one, neg_neg,
        Complex.coe_smul]
    rw [differentialₗ_adHom]
    congr 1
    ext1
    rw [coe_toGL, apply_expChart_smul, expU_val, hs]
  simp only [LinearMap.coe_toContinuousLinearMap'] at h₁
  rw [show (⇑(π.differentialₗ hG) ∘ fun t : ℝ ↦ adHom hG (expChart (t • Z)) X) = _ from e] at h₁
  rw [h₁.unique h₂, Ring.lie_def]

/-- **The differential of `π` as a homomorphism of real Lie algebras**, `X ↦ dπ(iX)` from `𝔤` to
the matrices of size `n` with the commutator (`UnitaryRep.differentialₗ_lie`).  The Lie ring of
the matrices is `LieRing.ofAssociativeRing`, a local instance in Mathlib, as here. -/
def lieDifferential : GaugeGroup.LieSpace hG →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ :=
  { π.differentialₗ hG with map_lie' := fun {Z X} ↦ π.differentialₗ_lie hG Z X }

@[simp]
theorem lieDifferential_apply (X : GaugeGroup.LieSpace hG) :
    π.lieDifferential hG X = π.differentialₗ hG X :=
  rfl

/-! ### The trace of the differential -/

/-- `Tr dπ(i⁅Z, X⁆) = 0`: the trace of a commutator vanishes. -/
theorem trace_differentialₗ_lie (Z X : GaugeGroup.LieSpace hG) :
    (π.differentialₗ hG ⁅Z, X⁆).trace = 0 := by
  rw [differentialₗ_lie, Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

end LieHom

/-- **`Tr dπ(iX) = 0` for `X ∈ 𝔤`, if `𝔤` is perfect** (`⁅𝔤, 𝔤⁆ = 𝔤`): `Tr ∘ dπ` vanishes on the
brackets (`LinearMap.eq_zero_of_map_lie_of_derivedSeries`). -/
theorem trace_differentialₗ_of_derivedSeries
    (hL : LieAlgebra.derivedSeries ℝ (GaugeGroup.LieSpace hG) 1 = ⊤)
    (X : GaugeGroup.LieSpace hG) : (π.differentialₗ hG X).trace = 0 :=
  LinearMap.congr_fun (LinearMap.eq_zero_of_map_lie_of_derivedSeries hL
    (Matrix.traceLinearMap (Fin n) ℝ ℂ ∘ₗ π.differentialₗ hG)
    fun Z X ↦ π.trace_differentialₗ_lie hG Z X) X

/-- `Tr π_*(Y) = 0` for `Y ∈ 𝔤`, if `𝔤` is perfect. -/
theorem trace_complexDifferential_of_mem_lie_of_derivedSeries
    (hL : LieAlgebra.derivedSeries ℝ (GaugeGroup.LieSpace hG) 1 = ⊤) {A : Mat} (hA : A ∈ G.lie) :
    (π.complexDifferential hG A).trace = 0 := by
  rw [π.complexDifferential_of_mem_lie hG hA, Matrix.trace_smul,
    ← differentialₗ_mk π hG hA, π.trace_differentialₗ_of_derivedSeries hG hL, smul_zero]

/-- `Tr π_*(X) = 0` for `X ∈ 𝔤^c`, if `𝔤` is perfect: the complex linearity of `π_*`. -/
theorem trace_complexDifferential_of_derivedSeries
    (hL : LieAlgebra.derivedSeries ℝ (GaugeGroup.LieSpace hG) 1 = ⊤) {X : Mat}
    (hX : X ∈ G.lieC) : (π.complexDifferential hG X).trace = 0 := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  rw [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul,
    π.trace_complexDifferential_of_mem_lie_of_derivedSeries hG hL hA,
    π.trace_complexDifferential_of_mem_lie_of_derivedSeries hG hL hB, smul_zero, add_zero]

/-- **`Tr dπ(iX) = 0` for `X ∈ 𝔤`, for a simple group** ([WL] `lem:near-one`). -/
theorem trace_differentialₗ (hsimple : G.IsSimple) (X : GaugeGroup.LieSpace hG) :
    (π.differentialₗ hG X).trace = 0 :=
  π.trace_differentialₗ_of_derivedSeries hG (hsimple.derivedSeries_one_eq_top hG) X

/-- **[WL] `lem:near-one`, the first claim**: `Tr π_*(Y) = 0` for `Y ∈ 𝔤`, if `G` is simple. -/
theorem trace_complexDifferential_of_mem_lie (hsimple : G.IsSimple) {A : Mat} (hA : A ∈ G.lie) :
    (π.complexDifferential hG A).trace = 0 :=
  π.trace_complexDifferential_of_mem_lie_of_derivedSeries hG
    (hsimple.derivedSeries_one_eq_top hG) hA

/-- `Tr π_*(X) = 0` for `X ∈ 𝔤^c`, if `G` is simple. -/
theorem trace_complexDifferential (hsimple : G.IsSimple) {X : Mat} (hX : X ∈ G.lieC) :
    (π.complexDifferential hG X).trace = 0 :=
  π.trace_complexDifferential_of_derivedSeries hG (hsimple.derivedSeries_one_eq_top hG) hX

/-! ### The trace form `tr(π_*(Y) π_*(Z))` -/

/-- **`tr(π_*(Y) π_*(Z))` is real for `Y, Z ∈ 𝔤`** ([WL] `eq:flux-moments`: the numbers
`tr(π_*(X_a) π_*(X_{a,b}))` "are real, since both factors are Hermitian"). -/
theorem im_ntr_complexDifferential_mul {A B : Mat} (hA : A ∈ G.lie) (hB : B ∈ G.lie) :
    (ntr (π.complexDifferential hG A * π.complexDifferential hG B)).im = 0 :=
  im_ntr_mul_of_isHermitian (π.isHermitian_complexDifferential_of_mem_lie hG hA)
    (π.isHermitian_complexDifferential_of_mem_lie hG hB)

/-- **The trace form of `π` on `𝔤`** ([WL] `eq:casimir-number`): the real bilinear form
`(Y, Z) ↦ tr(π_*(Y) π_*(Z))`, with the normalised trace `tr = n⁻¹ Tr`; it is the scalar
product `Re tr(π_*(Y)^* π_*(Z))` (`CoreLean.traceForm`) of the Hermitian matrices `π_*(Y)`,
`π_*(Z)`. -/
def differentialTraceForm : LinearMap.BilinForm ℝ (GaugeGroup.LieSpace hG) :=
  (traceForm n).compl₁₂ ((π.complexDifferential hG).toLinearMap.restrictScalars ℝ ∘ₗ val)
    ((π.complexDifferential hG).toLinearMap.restrictScalars ℝ ∘ₗ val)

/-- The trace form of `π` at `Y, Z ∈ 𝔤` is `Re tr(π_*(Y) π_*(Z))`. -/
@[simp]
theorem differentialTraceForm_apply (Y Z : GaugeGroup.LieSpace hG) :
    π.differentialTraceForm hG Y Z =
      (ntr (π.complexDifferential hG (val Y) * π.complexDifferential hG (val Z))).re := by
  simp [differentialTraceForm, traceForm_apply,
    (π.isHermitian_complexDifferential_of_mem_lie hG (val_mem Y)).eq]

/-- `tr(π_*(Y) π_*(Z))` is the trace form of `π` at `Y, Z ∈ 𝔤`, a real number. -/
theorem ntr_complexDifferential_mul (Y Z : GaugeGroup.LieSpace hG) :
    ntr (π.complexDifferential hG (val Y) * π.complexDifferential hG (val Z)) =
      π.differentialTraceForm hG Y Z :=
  Complex.ext (by rw [differentialTraceForm_apply, ofReal_re])
    (by rw [π.im_ntr_complexDifferential_mul hG (val_mem Y) (val_mem Z), ofReal_im])

/-- The trace form of `π` is symmetric: `tr(π_*(Y) π_*(Z)) = tr(π_*(Z) π_*(Y))`. -/
theorem differentialTraceForm_isSymm : (π.differentialTraceForm hG).IsSymm :=
  ⟨fun Y Z ↦ by
    rw [← ofReal_inj, ← ntr_complexDifferential_mul, ← ntr_complexDifferential_mul, ntr, ntr,
      Matrix.trace_mul_comm]⟩

/-- **The trace form of `π` is `Ad`-invariant**: `tr(π_*(Ad_g Y) π_*(Ad_g Z)) = tr(π_*(Y) π_*(Z))`
for `g ∈ G` (`UnitaryRep.complexDifferential_Ad`). -/
theorem differentialTraceForm_adHom (g : G.carrier) (Y Z : GaugeGroup.LieSpace hG) :
    π.differentialTraceForm hG (adHom hG g Y) (adHom hG g Z) = π.differentialTraceForm hG Y Z := by
  rw [← ofReal_inj, ← ntr_complexDifferential_mul, ← ntr_complexDifferential_mul]
  change ntr (π.complexDifferential hG (Ad g (val Y)) * π.complexDifferential hG (Ad g (val Z))) = _
  rw [π.complexDifferential_Ad hG g (G.lie_subset_lieC (val_mem Y)),
    π.complexDifferential_Ad hG g (G.lie_subset_lieC (val_mem Z)), ntr_Ad_mul, Ad_inv_Ad]

/-! ### The Casimir number -/

/-- **The Casimir number `C₂(π)`** ([WL] `eq:casimir-number`): `∑_α tr(π_*(t_α)²)` for an
orthonormal basis `(t_α)` of `𝔤` (`UnitaryRep.casimirNumber_eq_sum`), defined basis-free as the
trace of the trace form of `π` relative to the scalar product of `𝔤`
(`LinearMap.BilinForm.relTrace`). -/
def casimirNumber : ℝ :=
  (π.differentialTraceForm hG).relTrace (innerₗ (GaugeGroup.LieSpace hG))

/-- **`C₂(π) = ∑_α tr(π_*(t_α)²)`** for every orthonormal basis `(t_α)` of `𝔤`. -/
theorem casimirNumber_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (GaugeGroup.LieSpace hG)) :
    (π.casimirNumber hG : ℂ) = ∑ α, ntr (π.complexDifferential hG (val (b α)) ^ 2) := by
  rw [casimirNumber, LinearMap.BilinForm.relTrace_innerₗ_eq_sum _ b, ofReal_sum]
  simp only [← ntr_complexDifferential_mul, sq]

/-- **The second identity of [WL] `eq:casimir-number`**: for a simple group,
`tr(π_*(Y) π_*(Z)) = (C₂(π)/d_𝔤) tr(YZ)` for `Y, Z ∈ 𝔤`.  The trace form of `π` is a multiple
of the scalar product by `lem:invariant-forms`
(`GaugeGroup.IsSimple.exists_eq_mul_inner_of_adInvariant`), and the multiple is its trace
relative to the scalar product divided by `d_𝔤` (`LinearMap.BilinForm.relTrace_div_finrank_of_eq`;
[WL] takes the trace of the first identity instead). -/
theorem ntr_complexDifferential_mul_eq_casimirNumber_mul (hsimple : G.IsSimple) {A B : Mat}
    (hA : A ∈ G.lie) (hB : B ∈ G.lie) :
    ntr (π.complexDifferential hG A * π.complexDifferential hG B) =
      (π.casimirNumber hG / Module.finrank ℝ (GaugeGroup.LieSpace hG) : ℝ) * ntr (A * B) := by
  obtain ⟨c, hc⟩ := GaugeGroup.IsSimple.exists_eq_mul_inner_of_adInvariant hsimple
    (π.differentialTraceForm hG) (π.differentialTraceForm_adHom hG)
  have := (hsimple.lieAlgebra_isSimple hG).nontrivial
  have hC : π.casimirNumber hG / Module.finrank ℝ (GaugeGroup.LieSpace hG) = c :=
    LinearMap.BilinForm.relTrace_div_finrank_of_eq
      GaugeGroup.LieSpace.isInvariantInner.nondegenerate hc
  have hAB : ntr (A * B) = ((ntr (A * B)).re : ℂ) :=
    Complex.ext (by simp) (by simp [im_ntr_mul_of_isHermitian hA.1 hB.1])
  have := π.ntr_complexDifferential_mul hG (GaugeGroup.LieSpace.mk A hA)
    (GaugeGroup.LieSpace.mk B hB)
  rw [val_mk, val_mk] at this
  rw [this, hc, GaugeGroup.LieSpace.inner_eq_re_ntr, val_mk, val_mk, hC, ofReal_mul, ← hAB]

end UnitaryRep

end WilsonLoop

end CoreLean
