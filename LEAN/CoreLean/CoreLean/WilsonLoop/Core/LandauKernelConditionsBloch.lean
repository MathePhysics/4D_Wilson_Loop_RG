module

public import CoreLean.WilsonLoop.Core.LandauKernelConditions
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.AverageMap
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Invariants

/-!
# The conditions on the kernels of a setting pass to invariants, isotypic components and fibres

Supplement `S-sec:symbols` ("Symbols", "Cosets"); Core `thm:propagators`(i) at `U = 1`.  For maps
`D`, `Dₐ`, `h`, `Q`, `P`, `D̄` which commute with representations of a group, the conditions on
the kernels of a setting of the Landau operators (`LandauKernelConditions`) pass to the
restrictions of the maps

* to the invariants, for a finite group whose order is invertible
  (`LandauKernelConditions.invariants`), the average over the group being the projection which
  carries the witnesses of the second condition into the invariants;
* to the isotypic component of a character `χ` of a finite abelian group
  (`LandauKernelConditions.isotypic`), through the isotypic projection;
* to the Bloch fibres at `χ` of maps commuting with the translations of a torus
  (`LandauKernelConditions.blochFibre`): the fibre is the restriction to the isotypic component,
  read on the cells (`Representation.IsIntertwiningMap.blochFibre_eq`).

At the momentum `0` of a torus the fibres of the operators of a level are their restrictions to
the fields invariant under the translations, and this carries the conditions from the operators
of the tori to their symbols at `p = 0`.

## Main statements

* `LandauKernelConditions.invariants`, `LandauKernelConditions.isotypic`,
  `LandauKernelConditions.blochFibre`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols", "Cosets").
* Core `thm:propagators`(i).
-/

@[expose] public section

open LinearMap Set AddAction

namespace CoreLean.WilsonLoop.LandauKernelConditions

section Group

variable {R G X Y Yb Z : Type*} [CommRing R] [Group G] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Yb] [Module R Yb] [AddCommGroup Z] [Module R Z]
  {ρX : Representation R G X} {ρY : Representation R G Y} {ρYb : Representation R G Yb}
  {ρZ : Representation R G Z} {D : Y →ₗ[R] X} {Da : X →ₗ[R] Y} {h : X →ₗ[R] X}
  {Q : X →ₗ[R] Z} {P : Y →ₗ[R] Yb} {Dbar : Yb →ₗ[R] Z}

/-- **The conditions on the kernels pass to the invariants of a finite group** whose order is
invertible in the ring, for maps commuting with its representations: the average over the group
(`Representation.averageMap`) projects onto the invariants and commutes with the maps
(`LandauKernelConditions.restrict`).

This is API: the symbols of the levels at the momentum `0` use the Bloch fibres
(`LandauKernelConditions.blochFibre`), the fibre at the trivial character being the restriction
to the fields invariant under the translations; this form is for other finite groups, such as
the lattice symmetries. -/
theorem invariants [Fintype G] [Invertible (Fintype.card G : R)]
    (hC : LandauKernelConditions D Da h Q P Dbar) (hD : ρY.IsIntertwiningMap ρX D)
    (hDa : ρX.IsIntertwiningMap ρY Da) (hh : ρX.IsIntertwiningMap ρX h)
    (hQ : ρX.IsIntertwiningMap ρZ Q) (hP : ρY.IsIntertwiningMap ρYb P)
    (hDbar : ρYb.IsIntertwiningMap ρZ Dbar) :
    LandauKernelConditions (D.restrict fun _ ↦ hD.map_mem_invariants)
      (Da.restrict fun _ ↦ hDa.map_mem_invariants) (h.restrict fun _ ↦ hh.map_mem_invariants)
      (Q.restrict fun _ ↦ hQ.map_mem_invariants) (P.restrict fun _ ↦ hP.map_mem_invariants)
      (Dbar.restrict fun _ ↦ hDbar.map_mem_invariants) :=
  hC.restrict _ _ _ _ _ _ ρY.averageMap ρYb.averageMap ρY.averageMap_invariant ρYb.averageMap_id
    (fun y hy ↦ mem_ker.2 (by rw [hD.map_averageMap, mem_ker.1 hy, map_zero])) hP.map_averageMap

end Group

section Isotypic

variable {k H X Y Yb Z : Type*} [Field k] [AddCommGroup H] [Fintype H]
  [NeZero (Fintype.card H : k)] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Yb] [Module k Yb] [AddCommGroup Z] [Module k Z]
  {ρX : Representation k (Multiplicative H) X} {ρY : Representation k (Multiplicative H) Y}
  {ρYb : Representation k (Multiplicative H) Yb} {ρZ : Representation k (Multiplicative H) Z}
  {D : Y →ₗ[k] X} {Da : X →ₗ[k] Y} {h : X →ₗ[k] X} {Q : X →ₗ[k] Z} {P : Y →ₗ[k] Yb}
  {Dbar : Yb →ₗ[k] Z}

/-- **The conditions on the kernels pass to the isotypic components of a finite abelian group**,
for maps commuting with its representations: the isotypic projection
(`Representation.isotypicProj`) projects onto the component and commutes with the maps
(`LandauKernelConditions.restrict`). -/
theorem isotypic (hC : LandauKernelConditions D Da h Q P Dbar) (hD : ρY.IsIntertwiningMap ρX D)
    (hDa : ρX.IsIntertwiningMap ρY Da) (hh : ρX.IsIntertwiningMap ρX h)
    (hQ : ρX.IsIntertwiningMap ρZ Q) (hP : ρY.IsIntertwiningMap ρYb P)
    (hDbar : ρYb.IsIntertwiningMap ρZ Dbar) (χ : AddChar H k) :
    LandauKernelConditions (D.restrict (Representation.mapsTo_isotypic hD χ))
      (Da.restrict (Representation.mapsTo_isotypic hDa χ))
      (h.restrict (Representation.mapsTo_isotypic hh χ))
      (Q.restrict (Representation.mapsTo_isotypic hQ χ))
      (P.restrict (Representation.mapsTo_isotypic hP χ))
      (Dbar.restrict (Representation.mapsTo_isotypic hDbar χ)) :=
  hC.restrict _ _ _ _ _ _ (ρY.isotypicProj χ) (ρYb.isotypicProj χ)
    (ρY.isotypicProj_mem_isotypic χ) (fun _ ↦ Representation.isotypicProj_apply_of_mem)
    (fun y hy ↦ mem_ker.2 (by rw [Representation.isotypicProj, hD.apply_asAlgebraHom, mem_ker.1 hy,
      map_zero]))
    fun y ↦ hP.apply_asAlgebraHom _ y

end Isotypic

section Fibre

variable {k H DX DY DYb DZ X Y Yb Z VX VY VYb VZ : Type*} [Field k] [AddCommGroup H] [Fintype H]
  [NeZero (Fintype.card H : k)] [AddAction H X] [AddAction H Y] [AddAction H Yb] [AddAction H Z]
  [AddCommGroup VX] [Module k VX] [AddCommGroup VY] [Module k VY] [AddCommGroup VYb]
  [Module k VYb] [AddCommGroup VZ] [Module k VZ]
  {cX : FundamentalChart H DX X} {cY : FundamentalChart H DY Y} {cYb : FundamentalChart H DYb Yb}
  {cZ : FundamentalChart H DZ Z}
  {D : (Y → VY) →ₗ[k] (X → VX)} {Da : (X → VX) →ₗ[k] (Y → VY)} {h : (X → VX) →ₗ[k] (X → VX)}
  {Q : (X → VX) →ₗ[k] (Z → VZ)} {P : (Y → VY) →ₗ[k] (Yb → VYb)}
  {Dbar : (Yb → VYb) →ₗ[k] (Z → VZ)}

open Representation in
/-- **The conditions on the kernels pass to the Bloch fibres** at every character `χ`, for maps
commuting with the translations of a torus (Supplement `S-sec:symbols`, "Symbols"): the fibre of
such a map is its restriction to the isotypic component of `χ`, read on the cells through the
Bloch waves (`IsIntertwiningMap.blochFibre_eq`; `LandauKernelConditions.isotypic`,
`LandauKernelConditions.arrowCongr`). -/
theorem blochFibre (hC : LandauKernelConditions D Da h Q P Dbar)
    (hD : (translation k VY H Y).IsIntertwiningMap (translation k VX H X) D)
    (hDa : (translation k VX H X).IsIntertwiningMap (translation k VY H Y) Da)
    (hh : (translation k VX H X).IsIntertwiningMap (translation k VX H X) h)
    (hQ : (translation k VX H X).IsIntertwiningMap (translation k VZ H Z) Q)
    (hP : (translation k VY H Y).IsIntertwiningMap (translation k VYb H Yb) P)
    (hDbar : (translation k VYb H Yb).IsIntertwiningMap (translation k VZ H Z) Dbar)
    (χ : AddChar H k) :
    LandauKernelConditions (blochFibre cY cX χ D) (blochFibre cX cY χ Da) (blochFibre cX cX χ h)
      (blochFibre cX cZ χ Q) (blochFibre cY cYb χ P) (blochFibre cYb cZ χ Dbar) :=
  (hC.isotypic hD hDa hh hQ hP hDbar χ).arrowCongr (blochWaveEquiv cX χ).symm
    (blochWaveEquiv cY χ).symm (blochWaveEquiv cYb χ).symm (blochWaveEquiv cZ χ).symm

end Fibre

end CoreLean.WilsonLoop.LandauKernelConditions
