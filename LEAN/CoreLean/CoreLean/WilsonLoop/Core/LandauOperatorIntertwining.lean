module

public import CoreLean.WilsonLoop.Core.LandauOperatorRealForm
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.AverageCovariance
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ComplexificationTranslation

/-!
# The Landau operators of intertwining maps

Core `def:operators`(ii)–(iv).  Let `h`, `D`, `Q`, `P` intertwine unitary representations on
finite-dimensional inner product spaces.  Then the operators `Δ'_𝖺`, `R` and `Δ_𝖺` built from them
(`Core/LandauOperatorPositive.lean`) are intertwining.  The same holds for complex linear maps
between complexifications of real inner product spaces (`Core/LandauOperatorRealForm.lean`), for
representations which are unitary for the extended inner products (`RealForm.IsUnitary`), as the
complexifications of unitary real representations are: it is the first statement, transported to
the inner product spaces.  In particular, on the complex fields of a lattice the operators commute
with the translations if the maps do; this is what makes their Bloch fibres the operators of the
fibres (Supplement `S-sec:symbols`, "Symbols").

## Main statements

* `Representation.IsIntertwiningMap.constraintLaplacian`,
  `Representation.IsIntertwiningMap.landauProjection`,
  `Representation.IsIntertwiningMap.landauOperator`, for unitary representations.
* `Representation.IsIntertwiningMap.realFormConstraintLaplacian`,
  `Representation.IsIntertwiningMap.realFormLandauProjection`,
  `Representation.IsIntertwiningMap.realFormLandauOperator`, for representations unitary for the
  extended inner products.
* `Representation.IsIntertwiningMap.realFormConstraintLaplacian_translation`,
  `Representation.IsIntertwiningMap.realFormLandauProjection_translation`,
  `Representation.IsIntertwiningMap.realFormLandauOperator_translation`, for the translations.

## References

* Core (`BALABAN_CORE.tex`) `def:operators`; Supplement (`BALABAN_SUPPLEMENT.tex`)
  `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open RealForm

namespace Representation.IsIntertwiningMap

section InnerProductSpace

variable {𝕜 G X Y Yb Z : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  [NormedAddCommGroup Yb] [InnerProductSpace 𝕜 Yb] [FiniteDimensional 𝕜 Yb]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z]
  {ρX : Representation 𝕜 G X} {ρY : Representation 𝕜 G Y} {ρYb : Representation 𝕜 G Yb}
  {ρZ : Representation 𝕜 G Z} {h : Module.End 𝕜 X} {D : Y →ₗ[𝕜] X} {Q : X →ₗ[𝕜] Z}
  {P : Y →ₗ[𝕜] Yb}

/-- **`Δ'_𝖺 = D^*D + a P^*P` of intertwining maps is intertwining** (Core `def:operators`(ii)), for
unitary representations: so are the adjoints of `D` and `P` (`IsIntertwiningMap.adjoint`). -/
theorem constraintLaplacian (hD : ρY.IsIntertwiningMap ρX D) (hP : ρY.IsIntertwiningMap ρYb P)
    (hX : ρX.IsUnitary) (hY : ρY.IsUnitary) (hYb : ρYb.IsUnitary) (a : ℝ) :
    ρY.IsIntertwiningMap ρY (CoreLean.WilsonLoop.constraintLaplacian D P a) :=
  ((hD.adjoint hY hX).comp hD).add (((hP.adjoint hY hYb).comp hP).smul _)

/-- **`R = 1 - G'P^*(PG'²P^*)⁻¹PG'` of intertwining maps is intertwining** (Core
`def:operators`(iii)), for unitary representations: so are the inverses of intertwining operators
(`IsIntertwiningMap.ringInverse`). -/
theorem landauProjection (hD : ρY.IsIntertwiningMap ρX D) (hP : ρY.IsIntertwiningMap ρYb P)
    (hX : ρX.IsUnitary) (hY : ρY.IsUnitary) (hYb : ρYb.IsUnitary) (a : ℝ) :
    ρY.IsIntertwiningMap ρY (CoreLean.WilsonLoop.landauProjection D P a) := by
  have hΔ := hD.constraintLaplacian hP hX hY hYb a
  have hG := hΔ.ringInverse
  exact (isIntertwiningMap_id _).sub (hG.comp ((hP.adjoint hY hYb).comp
    ((hΔ.averageInverseSq hP hY hYb).ringInverse.comp (hP.comp hG))))

/-- **`Δ_𝖺 = h + D R D^* + b Q^*Q` of intertwining maps is intertwining** (Core
`def:operators`(iv)), for unitary representations. -/
theorem landauOperator (hh : ρX.IsIntertwiningMap ρX h) (hD : ρY.IsIntertwiningMap ρX D)
    (hQ : ρX.IsIntertwiningMap ρZ Q) (hP : ρY.IsIntertwiningMap ρYb P) (hX : ρX.IsUnitary)
    (hY : ρY.IsUnitary) (hYb : ρYb.IsUnitary) (hZ : ρZ.IsUnitary) (a b : ℝ) :
    ρX.IsIntertwiningMap ρX (CoreLean.WilsonLoop.landauOperator h D Q P a b) :=
  (hh.add (hD.comp ((hD.landauProjection hP hX hY hYb a).comp (hD.adjoint hY hX)))).add
    (((hQ.adjoint hX hZ).comp hQ).smul _)

end InnerProductSpace

section Unitary

variable {G EX EY EYb EZ VX VY VYb VZ : Type*} [Group G]
  [NormedAddCommGroup EX] [InnerProductSpace ℝ EX] [FiniteDimensional ℝ EX]
  [NormedAddCommGroup EY] [InnerProductSpace ℝ EY] [FiniteDimensional ℝ EY]
  [NormedAddCommGroup EYb] [InnerProductSpace ℝ EYb] [FiniteDimensional ℝ EYb]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [AddCommGroup VX] [Module ℂ VX] [AddCommGroup VY] [Module ℂ VY]
  [AddCommGroup VYb] [Module ℂ VYb] [AddCommGroup VZ] [Module ℂ VZ]
  {eX : RealForm EX VX} {eY : RealForm EY VY} {eYb : RealForm EYb VYb} {eZ : RealForm EZ VZ}
  {σX : Representation ℂ G VX} {σY : Representation ℂ G VY} {σYb : Representation ℂ G VYb}
  {σZ : Representation ℂ G VZ} {h : Module.End ℂ VX} {D : VY →ₗ[ℂ] VX} {Q : VX →ₗ[ℂ] VZ}
  {P : VY →ₗ[ℂ] VYb}

/-- **`Δ'_𝖺 = D^*D + a P^*P` of intertwining maps is intertwining** (Core `def:operators`(ii)),
for representations unitary for the extended inner products: transported to the inner product
spaces it is `IsIntertwiningMap.constraintLaplacian`. -/
theorem realFormConstraintLaplacian (hD : σY.IsIntertwiningMap σX D)
    (hP : σY.IsIntertwiningMap σYb P) (hX : eX.IsUnitary σX) (hY : eY.IsUnitary σY)
    (hYb : eYb.IsUnitary σYb) (a : ℝ) :
    σY.IsIntertwiningMap σY (eY.constraintLaplacian eX eYb D P a) := by
  have := ((isIntertwiningMap_transport_iff eY.toWithInner eX.toWithInner).2 hD).constraintLaplacian
    ((isIntertwiningMap_transport_iff eY.toWithInner eYb.toWithInner).2 hP) (isUnitary_iff.1 hX)
    (isUnitary_iff.1 hY) (isUnitary_iff.1 hYb) a
  rw [← toWithInner_conj_constraintLaplacian] at this
  exact (isIntertwiningMap_transport_iff eY.toWithInner eY.toWithInner).1 this

/-- **`R = 1 - G'P^*(PG'²P^*)⁻¹PG'` of intertwining maps is intertwining** (Core
`def:operators`(iii)), for representations unitary for the extended inner products
(`IsIntertwiningMap.landauProjection`). -/
theorem realFormLandauProjection (hD : σY.IsIntertwiningMap σX D)
    (hP : σY.IsIntertwiningMap σYb P) (hX : eX.IsUnitary σX) (hY : eY.IsUnitary σY)
    (hYb : eYb.IsUnitary σYb) (a : ℝ) :
    σY.IsIntertwiningMap σY (eY.landauProjection eX eYb D P a) := by
  have := ((isIntertwiningMap_transport_iff eY.toWithInner eX.toWithInner).2 hD).landauProjection
    ((isIntertwiningMap_transport_iff eY.toWithInner eYb.toWithInner).2 hP) (isUnitary_iff.1 hX)
    (isUnitary_iff.1 hY) (isUnitary_iff.1 hYb) a
  rw [← toWithInner_conj_landauProjection] at this
  exact (isIntertwiningMap_transport_iff eY.toWithInner eY.toWithInner).1 this

/-- **`Δ_𝖺 = h + D R D^* + b Q^*Q` of intertwining maps is intertwining** (Core
`def:operators`(iv)), for representations unitary for the extended inner products
(`IsIntertwiningMap.landauOperator`). -/
theorem realFormLandauOperator (hh : σX.IsIntertwiningMap σX h) (hD : σY.IsIntertwiningMap σX D)
    (hQ : σX.IsIntertwiningMap σZ Q) (hP : σY.IsIntertwiningMap σYb P) (hX : eX.IsUnitary σX)
    (hY : eY.IsUnitary σY) (hYb : eYb.IsUnitary σYb) (hZ : eZ.IsUnitary σZ) (a b : ℝ) :
    σX.IsIntertwiningMap σX (eX.landauOperator eY eYb eZ h D Q P a b) := by
  have hh' : (σX.transport eX.toWithInner).IsIntertwiningMap (σX.transport eX.toWithInner)
      (eX.toWithInner.conj h) := (isIntertwiningMap_transport_iff _ _).2 hh
  have := hh'.landauOperator
    ((isIntertwiningMap_transport_iff eY.toWithInner eX.toWithInner).2 hD)
    ((isIntertwiningMap_transport_iff eX.toWithInner eZ.toWithInner).2 hQ)
    ((isIntertwiningMap_transport_iff eY.toWithInner eYb.toWithInner).2 hP) (isUnitary_iff.1 hX)
    (isUnitary_iff.1 hY) (isUnitary_iff.1 hYb) (isUnitary_iff.1 hZ) a b
  rw [← toWithInner_conj_landauOperator] at this
  exact (isIntertwiningMap_transport_iff eX.toWithInner eX.toWithInner).1 this

end Unitary

section Translation

variable {H X Y Yb Z E₀ V₀ : Type*} [AddCommGroup H] [AddAction H X] [AddAction H Y]
  [AddAction H Yb] [AddAction H Z] [Fintype X] [Fintype Y] [Fintype Yb] [Fintype Z]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V₀] [Module ℂ V₀] (e₀ : RealForm E₀ V₀)
  {h : Module.End ℂ (X → V₀)} {D : (Y → V₀) →ₗ[ℂ] (X → V₀)} {Q : (X → V₀) →ₗ[ℂ] (Z → V₀)}
  {P : (Y → V₀) →ₗ[ℂ] (Yb → V₀)}

/-- The real form `PiLp 2 (X → E₀)` of the `V₀`-valued fields on `X`. -/
local notation "ℓ²[" X "]" => RealForm.piLp (fun _ : X ↦ e₀) 2

/-- **`Δ'_𝖺 = D^*D + a P^*P` commutes with the translations** (Core `def:operators`(ii)) if `D`
and `P` do (`IsIntertwiningMap.realFormConstraintLaplacian`, `RealForm.isUnitary_translation`). -/
theorem realFormConstraintLaplacian_translation
    (hD : (translation ℂ V₀ H Y).IsIntertwiningMap (translation ℂ V₀ H X) D)
    (hP : (translation ℂ V₀ H Y).IsIntertwiningMap (translation ℂ V₀ H Yb) P) (a : ℝ) :
    (translation ℂ V₀ H Y).IsIntertwiningMap (translation ℂ V₀ H Y)
      ((ℓ²[Y]).constraintLaplacian (ℓ²[X]) (ℓ²[Yb]) D P a) :=
  hD.realFormConstraintLaplacian hP (isUnitary_translation H X e₀) (isUnitary_translation H Y e₀)
    (isUnitary_translation H Yb e₀) a

/-- **`R = 1 - G'P^*(PG'²P^*)⁻¹PG'` commutes with the translations** (Core `def:operators`(iii))
if `D` and `P` do (`IsIntertwiningMap.realFormLandauProjection`,
`RealForm.isUnitary_translation`). -/
theorem realFormLandauProjection_translation
    (hD : (translation ℂ V₀ H Y).IsIntertwiningMap (translation ℂ V₀ H X) D)
    (hP : (translation ℂ V₀ H Y).IsIntertwiningMap (translation ℂ V₀ H Yb) P) (a : ℝ) :
    (translation ℂ V₀ H Y).IsIntertwiningMap (translation ℂ V₀ H Y)
      ((ℓ²[Y]).landauProjection (ℓ²[X]) (ℓ²[Yb]) D P a) :=
  hD.realFormLandauProjection hP (isUnitary_translation H X e₀) (isUnitary_translation H Y e₀)
    (isUnitary_translation H Yb e₀) a

/-- **`Δ_𝖺 = h + D R D^* + b Q^*Q` commutes with the translations** (Core `def:operators`(iv)) if
`h`, `D`, `Q` and `P` do (`IsIntertwiningMap.realFormLandauOperator`,
`RealForm.isUnitary_translation`). -/
theorem realFormLandauOperator_translation
    (hh : (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₀ H X) h)
    (hD : (translation ℂ V₀ H Y).IsIntertwiningMap (translation ℂ V₀ H X) D)
    (hQ : (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₀ H Z) Q)
    (hP : (translation ℂ V₀ H Y).IsIntertwiningMap (translation ℂ V₀ H Yb) P) (a b : ℝ) :
    (translation ℂ V₀ H X).IsIntertwiningMap (translation ℂ V₀ H X)
      ((ℓ²[X]).landauOperator (ℓ²[Y]) (ℓ²[Yb]) (ℓ²[Z]) h D Q P a b) :=
  hh.realFormLandauOperator hD hQ hP (isUnitary_translation H X e₀) (isUnitary_translation H Y e₀)
    (isUnitary_translation H Yb e₀) (isUnitary_translation H Z e₀) a b

end Translation

end Representation.IsIntertwiningMap
