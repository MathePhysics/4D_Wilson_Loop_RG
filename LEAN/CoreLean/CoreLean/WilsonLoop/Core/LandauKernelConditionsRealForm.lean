module

public import CoreLean.WilsonLoop.Core.LandauKernelConditions
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap

/-!
# The conditions on the kernels of a setting pass to complex extensions

Core `thm:propagators`(i); Supplement `S-sec:symbols` ("Symbols").  The conditions on the kernels
of a setting of the Landau operators (`LandauKernelConditions`) of real maps hold for their
complex extensions along real forms (`RealForm.extendHom`, `RealForm.extend`): the extension of a
real map acts on `a + ib` as on `a` and on `b`.

## Main statements

* `LandauKernelConditions.extendHom`: the conditions pass to the complex extensions.

## References

* Core `thm:propagators`(i); Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open LinearMap

namespace CoreLean.WilsonLoop.LandauKernelConditions

open RealForm

variable {EX EY EYb EZ VX VY VYb VZ : Type*} [AddCommGroup EX] [Module ℝ EX] [AddCommGroup EY]
  [Module ℝ EY] [AddCommGroup EYb] [Module ℝ EYb] [AddCommGroup EZ] [Module ℝ EZ]
  [AddCommGroup VX] [Module ℂ VX] [AddCommGroup VY] [Module ℂ VY] [AddCommGroup VYb]
  [Module ℂ VYb] [AddCommGroup VZ] [Module ℂ VZ] {D : EY →ₗ[ℝ] EX} {Da : EX →ₗ[ℝ] EY}
  {h : Module.End ℝ EX} {Q : EX →ₗ[ℝ] EZ} {P : EY →ₗ[ℝ] EYb} {Dbar : EYb →ₗ[ℝ] EZ}

/-- **The conditions on the kernels pass to the complex extensions**: the extension of a real map
acts on `a + ib` as on `a` and `b` (`RealForm.extendHom_equiv`), so each condition holds on the
real and imaginary parts.  With `Dₐ = Dᵀ`, the extension of `Dᵀ` is the adjoint of that of `D` for
the extended inner products (`RealForm.adjoint_extendHom`). -/
theorem extendHom (hC : LandauKernelConditions D Da h Q P Dbar) (eX : RealForm EX VX)
    (eY : RealForm EY VY) (eYb : RealForm EYb VYb) (eZ : RealForm EZ VZ) :
    LandauKernelConditions (eY.extendHom eX D) (eX.extendHom eY Da) (eX.extend h)
      (eX.extendHom eZ Q) (eY.extendHom eYb P) (eYb.extendHom eZ Dbar) where
  eq_zero_of_harmonic k hk hDk hQk := by
    obtain ⟨⟨a, b⟩, rfl⟩ := eX.equiv.surjective k
    obtain ⟨w, hw⟩ := hQk
    obtain ⟨⟨c, d⟩, rfl⟩ := eYb.equiv.surjective w
    rw [← extendHom_self, extendHom_equiv, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at hk
    rw [extendHom_equiv, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at hDk
    rw [extendHom_equiv, extendHom_equiv, eZ.equiv.injective.eq_iff, Prod.mk.injEq] at hw
    rw [hC.eq_zero_of_harmonic a hk.1 hDk.1 ⟨c, hw.1⟩,
      hC.eq_zero_of_harmonic b hk.2 hDk.2 ⟨d, hw.2⟩, Prod.mk_zero_zero, map_zero]
  ker_Dbar_le y hy := by
    obtain ⟨⟨c, d⟩, rfl⟩ := eYb.equiv.surjective y
    rw [mem_ker, extendHom_equiv, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at hy
    obtain ⟨x₁, hx₁, rfl⟩ := hC.ker_Dbar_le (mem_ker.2 hy.1)
    obtain ⟨x₂, hx₂, rfl⟩ := hC.ker_Dbar_le (mem_ker.2 hy.2)
    refine ⟨eY.equiv (x₁, x₂), ?_, extendHom_equiv ..⟩
    rw [SetLike.mem_coe, mem_ker, extendHom_equiv, mem_ker.1 hx₁, mem_ker.1 hx₂, Prod.mk_zero_zero,
      map_zero]
  eq_zero_of_ker_D_ker_P y hDy hPy := by
    obtain ⟨⟨a, b⟩, rfl⟩ := eY.equiv.surjective y
    rw [extendHom_equiv, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at hDy hPy
    rw [hC.eq_zero_of_ker_D_ker_P a hDy.1 hPy.1, hC.eq_zero_of_ker_D_ker_P b hDy.2 hPy.2,
      Prod.mk_zero_zero, map_zero]

end CoreLean.WilsonLoop.LandauKernelConditions
