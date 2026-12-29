module

public import CoreLean.WilsonLoop.Core.LandauKernelConditionsRealForm
public import CoreLean.WilsonLoop.Core.LandauOperatorPositive
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormAverageInverseSq
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPosDef
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormTopology
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The Landau operators of complexifications

Core `def:operators`, `thm:propagators`(i); Supplement `S-sec:symbols` ("Symbols": "inverses ...
are taken fibrewise").  The symbols of the operators of the levels at `U = 1` act on the
complexified fields of a cell, complexifications `V` of real inner product spaces given by a
`RealForm`, with the adjoint `RealForm.adjoint` of the extended inner products.  This file writes
the operators of `Core/LandauOperatorPositive.lean` there:

* `Δ'_𝖺 = D^*D + a P^*P` (`RealForm.constraintLaplacian`);
* `R = 1 - G'P^*(PG'²P^*)⁻¹PG'`, `G' = Δ'_𝖺⁻¹` (`RealForm.landauProjection`);
* `Δ_𝖺 = h + D R D^* + b Q^*Q` (`RealForm.landauOperator`),

and relates them to the abstract operators in two ways:

* transported to the complex inner product spaces `RealForm.WithInner`, they are the operators of
  `Core/LandauOperatorPositive.lean` of the transported maps
  (`RealForm.toWithInner_conj_landauOperator`), so that in a setting of the Landau operators
  `Δ_𝖺` is positive definite (`RealForm.IsLandauGaugeSetting.isPosDef_landauOperator`);
* the complex extensions of the operators of real inner product spaces are the operators of the
  extensions (`RealForm.extend_landauOperator`).

## Main definitions

* `RealForm.constraintLaplacian`, `RealForm.landauProjection`, `RealForm.landauOperator`.
* `RealForm.IsLinearGaugeIdentities`, `RealForm.IsLandauGaugeSetting`: the identities and the
  setting of the Landau operators, for the maps transported to the inner product spaces.

## Main statements

* `RealForm.toWithInner_conj_constraintLaplacian`, `RealForm.toWithInner_conj_landauProjection`,
  `RealForm.toWithInner_conj_landauOperator`: the transports are the abstract operators.
* `RealForm.isLinearGaugeIdentities_iff`: the identities of a setting, read on the maps of the
  complexifications.
* `RealForm.isLandauGaugeSetting_iff`: a setting, read on the maps of the complexifications.
* `RealForm.IsLandauGaugeSetting.isPosDef_landauOperator`: **`Δ_𝖺` is positive definite** where
  the transported maps form a setting of the Landau operators.
* `RealForm.extend_constraintLaplacian`, `RealForm.extend_landauProjection`,
  `RealForm.extend_landauOperator`: the extensions of the real operators.
* `ContinuousOn.realFormLandauProjection`, `ContinuousOn.realFormLandauOperator`,
  `Continuous.realFormLandauOperator`: `R` and `Δ_𝖺` depend continuously on the maps where the
  inverses are taken at units.

## References

* Core `def:operators`, `thm:propagators`(i); Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open LinearMap
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace RealForm

variable {EX EY EYb EZ VX VY VYb VZ : Type*}
  [NormedAddCommGroup EX] [InnerProductSpace ℝ EX] [FiniteDimensional ℝ EX]
  [NormedAddCommGroup EY] [InnerProductSpace ℝ EY] [FiniteDimensional ℝ EY]
  [NormedAddCommGroup EYb] [InnerProductSpace ℝ EYb] [FiniteDimensional ℝ EYb]
  [NormedAddCommGroup EZ] [InnerProductSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [AddCommGroup VX] [Module ℂ VX] [AddCommGroup VY] [Module ℂ VY]
  [AddCommGroup VYb] [Module ℂ VYb] [AddCommGroup VZ] [Module ℂ VZ]

/-! ### The operators -/

/-- **The operator `Δ'_𝖺 = D^*D + a P^*P` of a complexification** (Core `def:operators`(ii)), the
adjoints being those of the extended inner products (`RealForm.adjoint`).  Transported to the inner
product spaces it is the abstract `Δ'_𝖺` (`RealForm.toWithInner_conj_constraintLaplacian`). -/
def constraintLaplacian (eY : RealForm EY VY) (eX : RealForm EX VX) (eYb : RealForm EYb VYb)
    (D : VY →ₗ[ℂ] VX) (P : VY →ₗ[ℂ] VYb) (a : ℝ) : Module.End ℂ VY :=
  eY.adjoint eX D ∘ₗ D + (a : ℂ) • (eY.adjoint eYb P ∘ₗ P)

/-- **The projection `R = 1 - G'P^*(PG'²P^*)⁻¹PG'` of a complexification**, `G' = Δ'_𝖺⁻¹`
(Core `def:operators`(iii)), with the operator `PG'²P^*` of `RealForm.averageInverseSq`.
Transported to the inner product spaces it is the abstract `R`
(`RealForm.toWithInner_conj_landauProjection`). -/
def landauProjection (eY : RealForm EY VY) (eX : RealForm EX VX) (eYb : RealForm EYb VYb)
    (D : VY →ₗ[ℂ] VX) (P : VY →ₗ[ℂ] VYb) (a : ℝ) : Module.End ℂ VY :=
  LinearMap.id - Ring.inverse (eY.constraintLaplacian eX eYb D P a) ∘ₗ eY.adjoint eYb P ∘ₗ
    Ring.inverse (eY.averageInverseSq eYb (eY.constraintLaplacian eX eYb D P a) P) ∘ₗ
    P ∘ₗ Ring.inverse (eY.constraintLaplacian eX eYb D P a)

/-- **The operator `Δ_𝖺 = h + D R D^* + b Q^*Q` of a complexification** (Core
`def:operators`(iv)).  Transported to the inner product spaces it is the abstract `Δ_𝖺`
(`RealForm.toWithInner_conj_landauOperator`). -/
def landauOperator (eX : RealForm EX VX) (eY : RealForm EY VY) (eYb : RealForm EYb VYb)
    (eZ : RealForm EZ VZ) (h : Module.End ℂ VX) (D : VY →ₗ[ℂ] VX) (Q : VX →ₗ[ℂ] VZ)
    (P : VY →ₗ[ℂ] VYb) (a b : ℝ) : Module.End ℂ VX :=
  h + D ∘ₗ eY.landauProjection eX eYb D P a ∘ₗ eY.adjoint eX D +
    (b : ℂ) • (eX.adjoint eZ Q ∘ₗ Q)

/-! ### The operators of the inner product spaces -/

section WithInner

variable {eX : RealForm EX VX} {eY : RealForm EY VY} {eYb : RealForm EYb VYb}
  {eZ : RealForm EZ VZ}

/-- **`Δ'_𝖺` transported to the inner product spaces is the abstract `Δ'_𝖺`** of the transported
maps (`RealForm.linearMap_adjoint_arrowCongr`). -/
theorem toWithInner_conj_constraintLaplacian (D : VY →ₗ[ℂ] VX) (P : VY →ₗ[ℂ] VYb) (a : ℝ) :
    eY.toWithInner.conj (eY.constraintLaplacian eX eYb D P a) =
      CoreLean.WilsonLoop.constraintLaplacian (eY.toWithInner.arrowCongr eX.toWithInner D)
        (eY.toWithInner.arrowCongr eYb.toWithInner P) a := by
  rw [CoreLean.WilsonLoop.constraintLaplacian, linearMap_adjoint_arrowCongr,
    linearMap_adjoint_arrowCongr]
  rfl

/-- **`R` transported to the inner product spaces is the abstract `R`** of the transported maps
(`LinearEquiv.ringInverse_conj`, `RealForm.toWithInner_conj_averageInverseSq`). -/
theorem toWithInner_conj_landauProjection (D : VY →ₗ[ℂ] VX) (P : VY →ₗ[ℂ] VYb) (a : ℝ) :
    eY.toWithInner.conj (eY.landauProjection eX eYb D P a) =
      CoreLean.WilsonLoop.landauProjection (eY.toWithInner.arrowCongr eX.toWithInner D)
        (eY.toWithInner.arrowCongr eYb.toWithInner P) a := by
  rw [CoreLean.WilsonLoop.landauProjection, ← toWithInner_conj_constraintLaplacian,
    ← toWithInner_conj_averageInverseSq, LinearEquiv.ringInverse_conj,
    LinearEquiv.ringInverse_conj, linearMap_adjoint_arrowCongr]
  rfl

/-- **`Δ_𝖺` transported to the inner product spaces is the abstract `Δ_𝖺`** of the transported
maps. -/
theorem toWithInner_conj_landauOperator (h : Module.End ℂ VX) (D : VY →ₗ[ℂ] VX)
    (Q : VX →ₗ[ℂ] VZ) (P : VY →ₗ[ℂ] VYb) (a b : ℝ) :
    eX.toWithInner.conj (eX.landauOperator eY eYb eZ h D Q P a b) =
      CoreLean.WilsonLoop.landauOperator (eX.toWithInner.conj h)
        (eY.toWithInner.arrowCongr eX.toWithInner D) (eX.toWithInner.arrowCongr eZ.toWithInner Q)
        (eY.toWithInner.arrowCongr eYb.toWithInner P) a b := by
  rw [CoreLean.WilsonLoop.landauOperator, ← toWithInner_conj_landauProjection,
    linearMap_adjoint_arrowCongr, linearMap_adjoint_arrowCongr]
  rfl

/-- **The identities of a setting of the Landau operators in complexifications**: the maps
transported to the complex inner product spaces `RealForm.WithInner` satisfy
`IsLinearGaugeIdentities`.  In terms of the maps of the complexifications: `h` is self-adjoint for
the extended inner product with `Re b(h v, v) ≥ 0`, `h D = 0`, `P P^* = 1` and `Q D = D̄ P`
(`RealForm.isLinearGaugeIdentities_iff`). -/
def IsLinearGaugeIdentities (eX : RealForm EX VX) (eY : RealForm EY VY) (eYb : RealForm EYb VYb)
    (eZ : RealForm EZ VZ) (D : VY →ₗ[ℂ] VX) (h : Module.End ℂ VX) (Q : VX →ₗ[ℂ] VZ)
    (P : VY →ₗ[ℂ] VYb) (Dbar : VYb →ₗ[ℂ] VZ) : Prop :=
  CoreLean.WilsonLoop.IsLinearGaugeIdentities (eY.toWithInner.arrowCongr eX.toWithInner D)
    (eX.toWithInner.conj h) (eX.toWithInner.arrowCongr eZ.toWithInner Q)
    (eY.toWithInner.arrowCongr eYb.toWithInner P) (eYb.toWithInner.arrowCongr eZ.toWithInner Dbar)

/-- **A setting of the Landau operators in complexifications** (Core `thm:propagators`(i); the
symbols of the operators of the levels at a momentum): the maps transported to the complex inner
product spaces `RealForm.WithInner` form a setting `IsLandauGaugeSetting`.  Then `Δ_𝖺` is
positive definite (`RealForm.IsLandauGaugeSetting.isPosDef_landauOperator`) and the inverses in it
are taken at units (`RealForm.IsLandauGaugeSetting.isUnit_constraintLaplacian`,
`RealForm.IsLandauGaugeSetting.isUnit_averageInverseSq`).  It is the
identities of a setting and the conditions on the kernels of the maps of the complexifications
(`RealForm.isLandauGaugeSetting_iff`, `RealForm.IsLandauGaugeSetting.isLinearGaugeIdentities`,
`RealForm.IsLandauGaugeSetting.landauKernelConditions`). -/
def IsLandauGaugeSetting (eX : RealForm EX VX) (eY : RealForm EY VY) (eYb : RealForm EYb VYb)
    (eZ : RealForm EZ VZ) (D : VY →ₗ[ℂ] VX) (h : Module.End ℂ VX) (Q : VX →ₗ[ℂ] VZ)
    (P : VY →ₗ[ℂ] VYb) (Dbar : VYb →ₗ[ℂ] VZ) : Prop :=
  CoreLean.WilsonLoop.IsLandauGaugeSetting (eY.toWithInner.arrowCongr eX.toWithInner D)
    (eX.toWithInner.conj h) (eX.toWithInner.arrowCongr eZ.toWithInner Q)
    (eY.toWithInner.arrowCongr eYb.toWithInner P) (eYb.toWithInner.arrowCongr eZ.toWithInner Dbar)

omit [FiniteDimensional ℝ EZ] in
/-- **The identities of a setting of the Landau operators, read in complexifications**: `h` is
self-adjoint for the extended inner product with `Re b(h v, v) ≥ 0`, `h D = 0`, `P P^* = 1` and
`Q D = D̄ P` (`RealForm.isPositive_conj_iff`, `RealForm.linearMap_adjoint_arrowCongr`). -/
theorem isLinearGaugeIdentities_iff {h : Module.End ℂ VX} {D : VY →ₗ[ℂ] VX} {Q : VX →ₗ[ℂ] VZ}
    {P : VY →ₗ[ℂ] VYb} {Dbar : VYb →ₗ[ℂ] VZ} :
    eX.IsLinearGaugeIdentities eY eYb eZ D h Q P Dbar ↔
      eX.adjoint eX h = h ∧ (∀ v, 0 ≤ (eX.sesqExtend (innerₗ EX) (h v) v).re) ∧ h ∘ₗ D = 0 ∧
        P ∘ₗ eY.adjoint eYb P = LinearMap.id ∧ Q ∘ₗ D = Dbar ∘ₗ P := by
  have hD : eX.toWithInner.conj h ∘ₗ eY.toWithInner.arrowCongr eX.toWithInner D = 0 ↔
      h ∘ₗ D = 0 := by
    rw [LinearEquiv.conj, ← LinearEquiv.arrowCongr_comp, LinearEquiv.map_eq_zero_iff]
  have hP : eY.toWithInner.arrowCongr eYb.toWithInner P ∘ₗ
      (eY.toWithInner.arrowCongr eYb.toWithInner P).adjoint = LinearMap.id ↔
        P ∘ₗ eY.adjoint eYb P = LinearMap.id := by
    rw [linearMap_adjoint_arrowCongr, ← LinearEquiv.arrowCongr_comp, ← eYb.toWithInner.conj_id]
    exact (eYb.toWithInner.arrowCongr eYb.toWithInner).injective.eq_iff
  have hQ : eX.toWithInner.arrowCongr eZ.toWithInner Q ∘ₗ
      eY.toWithInner.arrowCongr eX.toWithInner D = eYb.toWithInner.arrowCongr eZ.toWithInner Dbar ∘ₗ
        eY.toWithInner.arrowCongr eYb.toWithInner P ↔ Q ∘ₗ D = Dbar ∘ₗ P := by
    rw [← LinearEquiv.arrowCongr_comp, ← LinearEquiv.arrowCongr_comp]
    exact (eY.toWithInner.arrowCongr eZ.toWithInner).injective.eq_iff
  refine ⟨fun hS ↦ ?_, fun ⟨hh, hpos, h₁, h₂, h₃⟩ ↦ ?_⟩
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := hS
    exact ⟨(eX.isPositive_conj_iff.1 h₀).1, (eX.isPositive_conj_iff.1 h₀).2, hD.1 h₁, hP.1 h₂,
      hQ.1 h₃⟩
  · exact ⟨eX.isPositive_conj_iff.2 ⟨hh, hpos⟩, hD.2 h₁, hP.2 h₂, hQ.2 h₃⟩

omit [FiniteDimensional ℝ EZ] in
/-- **A setting of the Landau operators, read in complexifications**: the identities of a
setting, with the conditions on the kernels of the maps `D`, `h`, `Q`, `P`, `D̄` of the
complexifications and the adjoint `D^*` for the extended inner products
(`LandauKernelConditions.arrowCongr_iff`, `RealForm.linearMap_adjoint_arrowCongr`). -/
theorem isLandauGaugeSetting_iff {h : Module.End ℂ VX} {D : VY →ₗ[ℂ] VX} {Q : VX →ₗ[ℂ] VZ}
    {P : VY →ₗ[ℂ] VYb} {Dbar : VYb →ₗ[ℂ] VZ} :
    eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar ↔
      eX.IsLinearGaugeIdentities eY eYb eZ D h Q P Dbar ∧
        CoreLean.WilsonLoop.LandauKernelConditions D (eY.adjoint eX D) h Q P Dbar := by
  unfold IsLandauGaugeSetting IsLinearGaugeIdentities
  rw [← CoreLean.WilsonLoop.LandauKernelConditions.arrowCongr_iff eX.toWithInner eY.toWithInner
    eYb.toWithInner eZ.toWithInner, ← linearMap_adjoint_arrowCongr]
  exact ⟨fun hS ↦ ⟨hS.toIsLinearGaugeIdentities, hS.toLandauKernelConditions⟩,
    fun hS ↦ { hS.1, hS.2 with }⟩

namespace IsLandauGaugeSetting

variable {h : Module.End ℂ VX} {D : VY →ₗ[ℂ] VX} {Q : VX →ₗ[ℂ] VZ} {P : VY →ₗ[ℂ] VYb}
  {Dbar : VYb →ₗ[ℂ] VZ}

omit [FiniteDimensional ℝ EZ] in
/-- **A setting satisfies the identities of a setting** (`RealForm.isLandauGaugeSetting_iff`). -/
theorem isLinearGaugeIdentities (hS : eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar) :
    eX.IsLinearGaugeIdentities eY eYb eZ D h Q P Dbar :=
  (isLandauGaugeSetting_iff.1 hS).1

omit [FiniteDimensional ℝ EZ] in
/-- **A setting satisfies the conditions on the kernels** of the maps of the complexifications,
with the adjoint `D^*` for the extended inner products (`RealForm.isLandauGaugeSetting_iff`). -/
theorem landauKernelConditions (hS : eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar) :
    CoreLean.WilsonLoop.LandauKernelConditions D (eY.adjoint eX D) h Q P Dbar :=
  (isLandauGaugeSetting_iff.1 hS).2

/-- **`Δ_𝖺` of a complexification is positive definite** (Core `thm:propagators`(i)) in a setting
of the Landau operators, for `a, b > 0` (`IsLandauGaugeSetting.inner_landauOperator_pos`,
`RealForm.isPosDef_iff`). -/
theorem isPosDef_landauOperator (hS : eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : eX.IsPosDef (eX.landauOperator eY eYb eZ h D Q P a b) :=
  eX.isPosDef_iff.2 fun _ hx ↦ by
    rw [toWithInner_conj_landauOperator]
    exact CoreLean.WilsonLoop.IsLandauGaugeSetting.inner_landauOperator_pos hS ha hb hx

omit [FiniteDimensional ℝ EZ] in
/-- **`Δ'_𝖺` of a complexification is invertible** in a setting of the Landau operators, for
`a > 0` (`IsLandauGaugeSetting.isUnit_constraintLaplacian`). -/
theorem isUnit_constraintLaplacian (hS : eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar) {a : ℝ}
    (ha : 0 < a) : IsUnit (eY.constraintLaplacian eX eYb D P a) := by
  rw [← eY.toWithInner.isUnit_conj_iff, toWithInner_conj_constraintLaplacian]
  exact CoreLean.WilsonLoop.IsLandauGaugeSetting.isUnit_constraintLaplacian hS ha

omit [FiniteDimensional ℝ EZ] in
/-- **`P G'² P^*` of a complexification is invertible** in a setting of the Landau operators, for
`a > 0` (Core `thm:propagators`(i); `LinearMap.IsSymmetric.isUnit_averageInverseSq`). -/
theorem isUnit_averageInverseSq (hS : eX.IsLandauGaugeSetting eY eYb eZ D h Q P Dbar) {a : ℝ}
    (ha : 0 < a) :
    IsUnit (eY.averageInverseSq eYb (eY.constraintLaplacian eX eYb D P a) P) := by
  rw [← eYb.toWithInner.isUnit_conj_iff, toWithInner_conj_averageInverseSq,
    toWithInner_conj_constraintLaplacian]
  exact CoreLean.WilsonLoop.isSymmetric_constraintLaplacian.isUnit_averageInverseSq
    (CoreLean.WilsonLoop.IsLandauGaugeSetting.isUnit_constraintLaplacian hS ha)
    (CoreLean.WilsonLoop.IsLinearGaugeIdentities.surjective_P hS.isLinearGaugeIdentities)

end IsLandauGaugeSetting

end WithInner

/-! ### The complex extensions of the operators of real inner product spaces -/

section Extend

variable (eX : RealForm EX VX) (eY : RealForm EY VY) (eYb : RealForm EYb VYb) (eZ : RealForm EZ VZ)

/-- **The extension of `Δ'_𝖺` is `Δ'_𝖺` of the extensions** (`RealForm.adjoint_extendHom`). -/
theorem extend_constraintLaplacian (D : EY →ₗ[ℝ] EX) (P : EY →ₗ[ℝ] EYb) (a : ℝ) :
    eY.extend (CoreLean.WilsonLoop.constraintLaplacian D P a) =
      eY.constraintLaplacian eX eYb (eY.extendHom eX D) (eY.extendHom eYb P) a := by
  rw [CoreLean.WilsonLoop.constraintLaplacian, constraintLaplacian, extend_add, adjoint_extendHom,
    adjoint_extendHom, ← extendHom_comp, ← extendHom_comp, extendHom_self, extendHom_self]
  exact congrArg _ (by rw [← extend_smul]; rfl)

/-- **The extension of `R` is `R` of the extensions** (`RealForm.extend_ringInverse`,
`RealForm.extend_averageInverseSq`). -/
theorem extend_landauProjection (D : EY →ₗ[ℝ] EX) (P : EY →ₗ[ℝ] EYb) (a : ℝ) :
    eY.extend (CoreLean.WilsonLoop.landauProjection D P a) =
      eY.landauProjection eX eYb (eY.extendHom eX D) (eY.extendHom eYb P) a := by
  rw [landauProjection, ← extend_constraintLaplacian, ← extend_averageInverseSq,
    ← extend_ringInverse, ← extend_ringInverse, adjoint_extendHom,
    CoreLean.WilsonLoop.landauProjection, extend_sub, extend_id]
  simp only [← extendHom_self, ← extendHom_comp]

/-- **The extension of `Δ_𝖺` is `Δ_𝖺` of the extensions.** -/
theorem extend_landauOperator (h : Module.End ℝ EX) (D : EY →ₗ[ℝ] EX) (Q : EX →ₗ[ℝ] EZ)
    (P : EY →ₗ[ℝ] EYb) (a b : ℝ) :
    eX.extend (CoreLean.WilsonLoop.landauOperator h D Q P a b) =
      eX.landauOperator eY eYb eZ (eX.extend h) (eY.extendHom eX D) (eX.extendHom eZ Q)
        (eY.extendHom eYb P) a b := by
  rw [CoreLean.WilsonLoop.landauOperator, landauOperator, extend_add, extend_add, extend_smul,
    ← extend_landauProjection, adjoint_extendHom, adjoint_extendHom, ← extendHom_self eY,
    ← extendHom_comp, ← extendHom_comp, ← extendHom_comp, extendHom_self, extendHom_self]
  rfl

end Extend

/-! ### Continuity -/

section Continuity

open scoped LinearMap.ModuleTopology

variable {eX : RealForm EX VX} {eY : RealForm EY VY} {eYb : RealForm EYb VYb}
  {eZ : RealForm EZ VZ} {T : Type*} [TopologicalSpace T] {h : T → Module.End ℂ VX}
  {D : T → VY →ₗ[ℂ] VX} {Q : T → VX →ₗ[ℂ] VZ} {P : T → VY →ₗ[ℂ] VYb}

/-- **`R` depends continuously on the maps** on a set where `Δ'_𝖺` and `P G'² P^*` are invertible,
in the module topologies of the spaces of linear maps. -/
theorem _root_.ContinuousOn.realFormLandauProjection {s : Set T} (hD : ContinuousOn D s)
    (hP : ContinuousOn P s) {a : ℝ}
    (hΔ : ∀ t ∈ s, IsUnit (eY.constraintLaplacian eX eYb (D t) (P t) a))
    (hM : ∀ t ∈ s, IsUnit
      (eY.averageInverseSq eYb (eY.constraintLaplacian eX eYb (D t) (P t) a) (P t))) :
    ContinuousOn (fun t ↦ eY.landauProjection eX eYb (D t) (P t) a) s := by
  have := eX.finiteDimensional_complex
  have := eY.finiteDimensional_complex
  have := eYb.finiteDimensional_complex
  have hDa := (continuous_adjoint eY eX).comp_continuousOn hD
  have hPa := (continuous_adjoint eY eYb).comp_continuousOn hP
  have hΔc : ContinuousOn (fun t ↦ eY.constraintLaplacian eX eYb (D t) (P t) a) s :=
    (hDa.linearMap_comp hD).add ((hPa.linearMap_comp hP).const_smul (a : ℂ))
  have hG := hΔc.moduleEnd_ringInverse hΔ
  have hMinv := (hΔc.realFormAverageInverseSq hP hΔ).moduleEnd_ringInverse hM
  exact continuousOn_const.sub (hG.linearMap_comp
    (hPa.linearMap_comp (hMinv.linearMap_comp (hP.linearMap_comp hG))))

/-- **`Δ_𝖺` depends continuously on the maps** on a set where `Δ'_𝖺` and `P G'² P^*` are
invertible, in the module topologies of the spaces of linear maps: the adjoint is continuous
(`RealForm.continuous_adjoint`), and so is `Ring.inverse` at the units
(`ContinuousOn.moduleEnd_ringInverse`).  For the symbols of the operators of a lattice, functions
of the momentum, `Δ_𝖺` of continuous symbols is continuous where the inverses are taken. -/
theorem _root_.ContinuousOn.realFormLandauOperator {s : Set T} (hh : ContinuousOn h s)
    (hD : ContinuousOn D s) (hQ : ContinuousOn Q s) (hP : ContinuousOn P s) {a : ℝ}
    (hΔ : ∀ t ∈ s, IsUnit (eY.constraintLaplacian eX eYb (D t) (P t) a))
    (hM : ∀ t ∈ s, IsUnit
      (eY.averageInverseSq eYb (eY.constraintLaplacian eX eYb (D t) (P t) a) (P t)))
    (b : ℝ) :
    ContinuousOn (fun t ↦ eX.landauOperator eY eYb eZ (h t) (D t) (Q t) (P t) a b) s := by
  have := eX.finiteDimensional_complex
  have := eY.finiteDimensional_complex
  have := eZ.finiteDimensional_complex
  have hDa := (continuous_adjoint eY eX).comp_continuousOn hD
  have hQa := (continuous_adjoint eX eZ).comp_continuousOn hQ
  exact (hh.add (hD.linearMap_comp ((hD.realFormLandauProjection hP hΔ hM).linearMap_comp
    hDa))).add ((hQa.linearMap_comp hQ).const_smul (b : ℂ))

/-- **`Δ_𝖺` depends continuously on the maps** where `Δ'_𝖺` and `P G'² P^*` are invertible
everywhere (`ContinuousOn.realFormLandauOperator`). -/
theorem _root_.Continuous.realFormLandauOperator (hh : Continuous h) (hD : Continuous D)
    (hQ : Continuous Q) (hP : Continuous P) {a : ℝ}
    (hΔ : ∀ t, IsUnit (eY.constraintLaplacian eX eYb (D t) (P t) a))
    (hM : ∀ t, IsUnit
      (eY.averageInverseSq eYb (eY.constraintLaplacian eX eYb (D t) (P t) a) (P t)))
    (b : ℝ) : Continuous fun t ↦ eX.landauOperator eY eYb eZ (h t) (D t) (Q t) (P t) a b :=
  continuousOn_univ.1 (hh.continuousOn.realFormLandauOperator hD.continuousOn hQ.continuousOn
    hP.continuousOn (fun t _ ↦ hΔ t) (fun t _ ↦ hM t) b)

end Continuity

end RealForm
