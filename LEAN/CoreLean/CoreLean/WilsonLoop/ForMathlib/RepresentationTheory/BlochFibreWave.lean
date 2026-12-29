module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre

/-!
# The Bloch fibres of a linear family of operators at the Bloch waves

For a family `T` of operators which depends linearly on a function `z` on a set `Xz` with a
fundamental chart `cz` of the translations, the fibre at `χ'` of `T[u_χ]`, `u_χ` the Bloch wave
of `χ` with the values `u` on the cell (`Representation.blochWave`), is linear in `T` and in `u`
(`Representation.blochFibreWaveₗ`).  The vertices of the families of operators of a field at the
Bloch waves are read through it (Supplement `S-sec:symbols`, "Symbols").

## Main definitions

* `Representation.blochFibreWaveₗ c c' cz χ' χ`: `T ↦ (u ↦ T̂[u_χ](χ'))`.

## Implementation notes

Goes with the Bloch fibres of `BlochFibre.lean` (the fundamental charts
`AddAction.FundamentalChart` of a free action and the Bloch waves); with them, a Mathlib
candidate for a new file in `Mathlib/RepresentationTheory/`.
-/

@[expose] public section

namespace Representation

open AddAction

variable {k H D D' Dz X Y Xz V W Vz : Type*} [CommRing k] [AddCommGroup H] [AddAction H X]
  [AddAction H Y] [AddAction H Xz] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Vz] [Module k Vz] (c : FundamentalChart H D X) (c' : FundamentalChart H D' Y)
  (cz : FundamentalChart H Dz Xz) (χ' χ : AddChar H k)

/-- **The fibres at `χ'` of a linear family of operators at the Bloch waves of `χ`**:
`T ↦ (u ↦ T̂[u_χ](χ'))`, the fibre at `χ'` of the operator `T[u_χ]` at the Bloch wave `u_χ` of
the values `u` on the cell, linear in `T` and in `u` (`blochFibre_add`, `blochFibre_smul`). -/
def blochFibreWaveₗ :
    ((Xz → Vz) →ₗ[k] (X → V) →ₗ[k] (Y → W)) →ₗ[k] (Dz → Vz) →ₗ[k] (D → V) →ₗ[k] (D' → W) where
  toFun T :=
    { toFun u := blochFibre c c' χ' (T (blochWave cz χ u))
      map_add' u v := by simp only [map_add, blochFibre_add]
      map_smul' r u := by simp only [map_smul, blochFibre_smul, RingHom.id_apply] }
  map_add' T T' := LinearMap.ext fun u ↦ by simp [blochFibre_add]
  map_smul' r T := LinearMap.ext fun u ↦ by simp [blochFibre_smul]

@[simp]
theorem blochFibreWaveₗ_apply (T : (Xz → Vz) →ₗ[k] (X → V) →ₗ[k] (Y → W)) (u : Dz → Vz) :
    blochFibreWaveₗ c c' cz χ' χ T u = blochFibre c c' χ' (T (blochWave cz χ u)) :=
  rfl

end Representation
