module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubes

/-!
# The centres and the parameters of the fields of the chain

Core `def:chain-fields` forms the three fields `𝐇₃`, `𝐇₂`, `𝐇₁` of the chain with parameters on the
cubes of `π_n`.  This file has the centres of the fields, and the sets of cubes on which the
parameters live.

## Main definitions

* `Label.chainFieldCentre`: the centre of the first two fields, the cubes of a domain which have a
  point in common with `Λ_𝒳`.
* `Label.labelFieldCentre`: the centre of the third field, the cubes of a domain which have a point
  in common with a set `X^{∼-2}`, `X ∈ 𝒳`.
* `Label.IsChainParameters`: parameters `s₃`, `s₂`, `s₁` which vanish outside `Y⁻`, `Y₃⁻`, `Y₂⁻`.

## Main statements

* `Label.AreSmallOld.chainFieldCentre_subset`: the centre of the third field contains that of the
  first two ("which contains the boxes").
* `Label.IsChainParameters.fieldCubes₃_subset`, `.fieldCubes₂_subset`, `.fieldCubes₁_subset`: the
  cubes of the fields lie in `Y⁻`, `Y₃⁻`, `Y₂⁻`, so that a field reads its pair with a margin of one
  cube of `π_n`.

## Implementation notes

* **Points in common.**  The cubes of the Core are closed.  A closed cube has a point in common with
  a union of closed cells if and only if two of their sites are at the distance at most one, and
  with a union of cubes of its grid if and only if it touches one of them or is one of them
  (`Cubes.enlarge`).
* **The domains** `Y`, `Y₃`, `Y₂` are sets of cubes of `π_n`, and `Y'⁻ = Y'^{∼-1}` is
  `Cubes.shrink 1`.
* **The centre of a field lies in the domain of its pair.**  The Core takes the cubes in `Y` for all
  three fields.  A component of `𝒳` which lies in `Y` and not in `Y₃` then puts cubes into the
  centre of `𝐇₂` at which its pair, the configuration `c₃` on `Y₃`, is not defined; and the proofs
  use `Y(σ₂) ⊂ Y₃⁻` and `Y(σ₁) ⊂ Y₂⁻` (`lem:boundary-field-second`, `lem:boundary-field-third`).  We
  take the cubes in `Y₃` for `𝐇₂` and the cubes in `Y₂` for `𝐇₁`.  If all components in `Y` lie in
  `Y₂` this is the centre of the Core.
* **The inclusions assume nothing new.**  Their hypothesis is that of `def:chain-pair`: a domain
  contains every component of `𝒳` with which it shares a cube.  The margin comes from the centre: a
  cube which touches `X^{∼-2}` lies in `X^{∼-1}`, hence in `Y'^{∼-1}` for `X ⊆ Y'`.

## References

* Core `def:chain-fields`, `def:chain-pair`, `eq:chain-regions`, `def:localisation`(ii),
  `lem:reduced-regions`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (κ : ℝ) (Y Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The centre of the first two fields of the chain** (Core `def:chain-fields`): the cubes of
`π_n` in the domain `Y` which have a point in common with `Λ_𝒳`. -/
def chainFieldCentre : Finset (C.pi n ℓ.ord_le).Idx :=
  Y ∩ (C.pi n ℓ.ord_le).meeting (siteNbhd (ℓ.treatedBoxRegion P 𝒳) 1)

/-- **The centre of the third field of the chain** (Core `def:chain-fields`): the cubes of `π_n` in
the domain `Y` which have a point in common with a set `X^{∼-2}`, `X ∈ 𝒳`. -/
def labelFieldCentre : Finset (C.pi n ℓ.ord_le).Idx :=
  Y ∩ 𝒳.biUnion fun X ↦ Cubes.enlarge (Cubes.shrink 2 X)

/-- **The parameters of the fields of the chain** (Core `def:chain-fields`): `s₃`, `s₂`, `s₁` vanish
on the cubes outside `Y⁻`, `Y₃⁻` and `Y₂⁻`, "so that each field is formed from its pair on a set
which the domain of the pair contains with a margin of one cube of `π_n`".  The centre of a field
consists of cubes of the domain of its pair, `Y`, `Y₃`, `Y₂`, and not of `Y` for all three: if a
component of `𝒳` lies in `Y` and not in `Y₃`, the cubes at its boxes lie in `Y`, but the pair of
`𝐇₂` is not defined at them. -/
structure IsChainParameters (s₃ s₂ s₁ : (C.pi n ℓ.ord_le).Idx → ℂ) : Prop where
  /-- The parameters of `𝐇₃` live on the cubes of `Y⁻`. -/
  parameters₃ : CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P 𝒳 Y) (Cubes.shrink 1 Y) s₃
  /-- The parameters of `𝐇₂` live on the cubes of `Y₃⁻`. -/
  parameters₂ : CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P 𝒳 Y₃) (Cubes.shrink 1 Y₃) s₂
  /-- The parameters of `𝐇₁` live on the cubes of `Y₂⁻`. -/
  parameters₁ : CubeSystem.IsCubeParameters κ (ℓ.labelFieldCentre 𝒳 Y₂) (Cubes.shrink 1 Y₂) s₁

variable {ℓ P 𝒳 κ Y Y₃ Y₂} {s₃ s₂ s₁ : (C.pi n ℓ.ord_le).Idx → ℂ}

/-- **The cubes of `π_n` with a site of the box `Λ_X` lie in `X^{∼-2}`** (Core,
`lem:reduced-regions`(ii)): the box has the distance `10 M R_n a_n` from the complement of `X`. -/
theorem IsSmallOld.cubeOf_mem_shrink {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    {x : Site C.size} (hx : x ∈ ℓ.treatedBox P X) :
    (C.pi n ℓ.ord_le).cubeOf x ∈ Cubes.shrink 2 X := by
  refine Cubes.mem_shrink.2 fun c hc ↦ ?_
  by_contra hcX
  have h := hX.distGE_oldNbhd_last_compl x (hX.treatedBox_subset_oldNbhd hx)
    ((C.pi n ℓ.ord_le).centre c) (mem_compl.2 fun h ↦ hcX (by
      simpa using CubeGrid.mem_unionSites.1 h))
  have h' := CubeGrid.near_cubeOf_iff_dinf_centre_le.1 hc
  rw [C.pi_side ℓ.ord_le] at h'
  have hR : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  have h0 : 0 < C.M * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  omega

/-- **The centre of the third field contains that of the first two** (Core `def:chain-fields`: "the
cubes of `π_n` in `Y` which have a point in common with a set `X^{∼-2}`, which contains the
boxes"). -/
theorem AreSmallOld.chainFieldCentre_subset (h𝒳 : ℓ.AreSmallOld P 𝒳) :
    ℓ.chainFieldCentre P 𝒳 Y ⊆ ℓ.labelFieldCentre 𝒳 Y :=
  inter_subset_inter_left fun i hi ↦ by
    obtain ⟨y, hy, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hi
    obtain ⟨x, hx, hyx⟩ := mem_siteNbhd.1 hy
    obtain ⟨X, hX, hxX⟩ := mem_treatedBoxRegion.1 hx
    exact mem_biUnion.2 ⟨X, hX, Cubes.mem_enlarge.2 ⟨_, (h𝒳 X hX).cubeOf_mem_shrink hxX,
      CubeGrid.near_cubeOf_of_dinf_le (Blocks.dinf_comm y x ▸ hyx)⟩⟩

/-- **The centre of a field lies in `Y⁻`**, for a domain `Y` which contains every component of `𝒳`
with which it shares a cube (Core `def:chain-pair`). -/
theorem labelFieldCentre_subset_shrink (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) :
    ℓ.labelFieldCentre 𝒳 Y ⊆ Cubes.shrink 1 Y := fun i hi ↦ by
  obtain ⟨hiY, hi⟩ := mem_inter.1 hi
  obtain ⟨X, hX, hiX⟩ := mem_biUnion.1 hi
  have h : i ∈ Cubes.shrink 1 X := by
    rw [← Cubes.enlargeIter_one, ← Cubes.shrink_shrink 1 1] at hiX
    exact Cubes.enlargeIter_shrink_subset 1 _ hiX
  exact Cubes.shrink_mono (hY X hX ⟨i, mem_inter.2 ⟨Cubes.shrink_subset 1 X h, hiY⟩⟩) 1 h

namespace IsChainParameters

variable (h : ℓ.IsChainParameters P 𝒳 κ Y Y₃ Y₂ s₃ s₂ s₁)
include h

/-- **The cubes of the first field lie in `Y⁻`** (Core `lem:boundary-field-first`:
`Y(σ₃) ⊂ Y⁻`). -/
theorem fieldCubes₃_subset (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) :
    CubeSystem.fieldCubes (ℓ.chainFieldCentre P 𝒳 Y) s₃ ⊆ Cubes.shrink 1 Y :=
  h.parameters₃.fieldCubes_subset.trans <| union_subset
    (h𝒳.chainFieldCentre_subset.trans (labelFieldCentre_subset_shrink hY)) Subset.rfl

/-- **The cubes of the second field lie in `Y₃⁻`** (Core `lem:boundary-field-second`:
`Y(σ₂) ⊂ Y₃⁻`). -/
theorem fieldCubes₂_subset (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y₃).Nonempty → X ⊆ Y₃) :
    CubeSystem.fieldCubes (ℓ.chainFieldCentre P 𝒳 Y₃) s₂ ⊆ Cubes.shrink 1 Y₃ :=
  h.parameters₂.fieldCubes_subset.trans <| union_subset
    (h𝒳.chainFieldCentre_subset.trans (labelFieldCentre_subset_shrink hY)) Subset.rfl

/-- **The cubes of the third field lie in `Y₂⁻`** (Core `lem:boundary-field-third`:
`Y(σ₁) ⊂ Y₂⁻`). -/
theorem fieldCubes₁_subset (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) :
    CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y₂) s₁ ⊆ Cubes.shrink 1 Y₂ :=
  h.parameters₁.fieldCubes_subset.trans <|
    union_subset (labelFieldCentre_subset_shrink hY) Subset.rfl

end IsChainParameters

end CoreLean.WilsonLoop.Label
