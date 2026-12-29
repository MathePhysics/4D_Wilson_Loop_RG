module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# The conditions on the kernels of a setting of the Landau operators

Core `thm:propagators`(i) at `U = 1`; Supplement `S-sec:symbols` ("Cosets").  A setting of the
Landau operators (`IsLandauGaugeSetting`) consists of the identities of the linear setting
(`IsLinearGaugeIdentities`) and of three conditions on the kernels of the maps
`D : Y → X`, `h : X → X`, `Q : X → Z`, `P : Y → Ȳ`, `D̄ : Ȳ → Z`:

* a harmonic form, `h k = 0` and `Dᵀ k = 0`, with `Q k` exact, vanishes;
* the kernel of `D̄` lies in `P (ker D)`;
* `D` and `P` have no common kernel.

These conditions involve the transpose `Dᵀ` only through its kernel, and no inner product.  This
file states them for any map `Dₐ : X → Y` in place of `Dᵀ`, over any commutative semiring
(`LandauKernelConditions`), so that they can be moved along maps which do not preserve inner
products:

* along linear equivalences of the four spaces (`LandauKernelConditions.arrowCongr`);
* to subspaces preserved by the maps, onto which a projection compatible with `D` and `P` maps
  `Y` (`LandauKernelConditions.restrict`): for maps commuting with a representation of a finite
  group, its invariants, or an isotypic component of a finite abelian group
  (`Core/LandauKernelConditionsBloch.lean`);
* to the complex extensions of real maps (`LandauKernelConditions.extendHom`, in
  `Core/LandauKernelConditionsRealForm.lean`).

Only the second condition needs the projection: the first and the third restrict to any
subspaces.

## Main definitions

* `LandauKernelConditions D Dₐ h Q P D̄`: the three conditions on the kernels.

## Main statements

* `LandauKernelConditions.arrowCongr`, `LandauKernelConditions.arrowCongr_iff`: the conditions are
  invariant under linear equivalences.
* `LandauKernelConditions.restrict`: the conditions pass to subspaces with a compatible
  projection.

## References

* Core `thm:propagators`(i); Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open LinearMap Set

namespace CoreLean.WilsonLoop

variable {R X Y Yb Z X' Y' Yb' Z' : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y] [AddCommMonoid Yb] [Module R Yb] [AddCommMonoid Z] [Module R Z]
  [AddCommMonoid X'] [Module R X'] [AddCommMonoid Y'] [Module R Y'] [AddCommMonoid Yb']
  [Module R Yb'] [AddCommMonoid Z'] [Module R Z']

/-- **The conditions on the kernels of a setting of the Landau operators** (Core
`thm:propagators`(i) at `U = 1`; Supplement `S-sec:symbols`, "Cosets"), for maps `D : Y → X`,
`Dₐ : X → Y` (the transpose of `D` in a setting), `h : X → X`, `Q : X → Z`, `P : Y → Ȳ`,
`D̄ : Ȳ → Z`: a harmonic form whose image under `Q` is exact vanishes, the kernel of `D̄` lies in
`P (ker D)`, and `D` and `P` have no common kernel.

The source's hypotheses imply them: with `D` and `D̄` injective, the second and the third hold
trivially, and with `h` positive definite on `(ran D)^⊥ = ker Dᵀ` a harmonic form vanishes.  The
conditions are weaker, and they hold where those hypotheses fail: at the momentum `0` of the
symbols of a level, where `D` and `D̄` have the constants in their kernels. -/
structure LandauKernelConditions (D : Y →ₗ[R] X) (Da : X →ₗ[R] Y) (h : X →ₗ[R] X)
    (Q : X →ₗ[R] Z) (P : Y →ₗ[R] Yb) (Dbar : Yb →ₗ[R] Z) : Prop where
  /-- A harmonic form, `h k = 0` and `Dₐ k = 0`, with `Q k` exact, vanishes. -/
  eq_zero_of_harmonic : ∀ k, h k = 0 → Da k = 0 → Q k ∈ LinearMap.range Dbar → k = 0
  /-- The kernel of `D̄` lies in `P (ker D)`. -/
  ker_Dbar_le : ker Dbar ≤ (ker D).map P
  /-- `D` and `P` have no common kernel. -/
  eq_zero_of_ker_D_ker_P : ∀ y, D y = 0 → P y = 0 → y = 0

namespace LandauKernelConditions

variable {D : Y →ₗ[R] X} {Da : X →ₗ[R] Y} {h : X →ₗ[R] X} {Q : X →ₗ[R] Z} {P : Y →ₗ[R] Yb}
  {Dbar : Yb →ₗ[R] Z}

/-- **The conditions on the kernels are invariant under linear equivalences** of the four
spaces. -/
theorem arrowCongr (hC : LandauKernelConditions D Da h Q P Dbar) (eX : X ≃ₗ[R] X')
    (eY : Y ≃ₗ[R] Y') (eYb : Yb ≃ₗ[R] Yb') (eZ : Z ≃ₗ[R] Z') :
    LandauKernelConditions (eY.arrowCongr eX D) (eX.arrowCongr eY Da) (eX.arrowCongr eX h)
      (eX.arrowCongr eZ Q) (eY.arrowCongr eYb P) (eYb.arrowCongr eZ Dbar) where
  eq_zero_of_harmonic k hk hDk hQk := by
    simp only [LinearEquiv.arrowCongr_apply, LinearEquiv.map_eq_zero_iff] at hk hDk hQk
    obtain ⟨w, hw⟩ := hQk
    rw [LinearEquiv.arrowCongr_apply, eZ.injective.eq_iff] at hw
    simpa using hC.eq_zero_of_harmonic _ hk hDk ⟨_, hw⟩
  ker_Dbar_le y hy := by
    rw [mem_ker, LinearEquiv.arrowCongr_apply, LinearEquiv.map_eq_zero_iff] at hy
    obtain ⟨x, hx, hxy⟩ := hC.ker_Dbar_le hy
    refine ⟨eY x, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_ker, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply,
        mem_ker.1 hx, map_zero]
    · rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply, hxy,
        LinearEquiv.apply_symm_apply]
  eq_zero_of_ker_D_ker_P y hDy hPy := by
    simp only [LinearEquiv.arrowCongr_apply, LinearEquiv.map_eq_zero_iff] at hDy hPy
    simpa using hC.eq_zero_of_ker_D_ker_P _ hDy hPy

/-- **The conditions on the kernels are invariant under linear equivalences** of the four spaces,
in both directions: the inverse equivalences carry the conditions back
(`LandauKernelConditions.arrowCongr`). -/
theorem arrowCongr_iff (eX : X ≃ₗ[R] X') (eY : Y ≃ₗ[R] Y') (eYb : Yb ≃ₗ[R] Yb')
    (eZ : Z ≃ₗ[R] Z') :
    LandauKernelConditions (eY.arrowCongr eX D) (eX.arrowCongr eY Da) (eX.arrowCongr eX h)
        (eX.arrowCongr eZ Q) (eY.arrowCongr eYb P) (eYb.arrowCongr eZ Dbar) ↔
      LandauKernelConditions D Da h Q P Dbar := by
  refine ⟨fun hC ↦ ?_, fun hC ↦ hC.arrowCongr eX eY eYb eZ⟩
  convert hC.arrowCongr eX.symm eY.symm eYb.symm eZ.symm using 1 <;>
    exact LinearMap.ext fun _ ↦ by simp

/-- **The conditions on the kernels pass to subspaces with a compatible projection**: if the
maps preserve subspaces `S_X`, `S_Y`, `S_Ȳ`, `S_Z`, and a map `π_Y` of `Y` into `S_Y` preserves
the kernel of `D` and is carried by `P` to a map `π_Ȳ` of `Ȳ` which fixes `S_Ȳ`, the restricted
maps satisfy the conditions.  The first and the third conditions restrict to any subspaces; the
second needs `π`: a witness `x ∈ ker D` of `y = P x ∈ S_Ȳ` is replaced by `π_Y x`.  For maps
commuting with a representation of a finite group, `π` is the average over the group. -/
theorem restrict (hC : LandauKernelConditions D Da h Q P Dbar) {SX : Submodule R X}
    {SY : Submodule R Y} {SYb : Submodule R Yb} {SZ : Submodule R Z} (hD : MapsTo D SY SX)
    (hDa : MapsTo Da SX SY) (hh : MapsTo h SX SX) (hQ : MapsTo Q SX SZ) (hP : MapsTo P SY SYb)
    (hDbar : MapsTo Dbar SYb SZ) (πY : Module.End R Y) (πYb : Module.End R Yb)
    (hπY : ∀ y, πY y ∈ SY) (hπYb : ∀ y ∈ SYb, πYb y = y) (hDπ : MapsTo πY (ker D) (ker D))
    (hPπ : ∀ y, P (πY y) = πYb (P y)) :
    LandauKernelConditions (D.restrict hD) (Da.restrict hDa) (h.restrict hh) (Q.restrict hQ)
      (P.restrict hP) (Dbar.restrict hDbar) where
  eq_zero_of_harmonic k hk hDk hQk := by
    obtain ⟨w, hw⟩ := hQk
    refine Subtype.ext (hC.eq_zero_of_harmonic k (congrArg Subtype.val hk)
      (congrArg Subtype.val hDk) ⟨w, congrArg Subtype.val hw⟩)
  ker_Dbar_le y hy := by
    obtain ⟨x, hx, hxy⟩ := hC.ker_Dbar_le (mem_ker.2 (congrArg Subtype.val (mem_ker.1 hy)))
    refine ⟨⟨πY x, hπY x⟩, mem_ker.2 (Subtype.ext (mem_ker.1 (hDπ hx))), Subtype.ext ?_⟩
    change P (πY x) = y
    rw [hPπ, hxy]
    exact hπYb _ y.2
  eq_zero_of_ker_D_ker_P y hDy hPy :=
    Subtype.ext (hC.eq_zero_of_ker_D_ker_P y (congrArg Subtype.val hDy) (congrArg Subtype.val hPy))

end LandauKernelConditions

end CoreLean.WilsonLoop
