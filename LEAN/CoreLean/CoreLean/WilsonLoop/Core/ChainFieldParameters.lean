module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ComponentInterior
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

* `Label.IsSmallOld.oldNbhd_subset_componentInterior`: `W_j^{∼m} ⊂ X^{∼-k}` for `m + k ≤ 10`, and
  `Label.IsSmallOld.treatedBox_subset_componentInterior`: `Λ_X ⊂ X^{∼-k}` for `k ≤ 6`.
* `Label.AreSmallOld.chainFieldCentre_subset`: the centre of the third field contains that of the
  first two ("which contains the boxes"); `Label.AreSmallOld.exists_mem_componentInterior_two`: the
  sites of `𝒲₃` lie in the sets `X^{∼-2}`.
* `Label.IsChainParameters.fieldCubes₃_subset`, `.fieldCubes₂_subset`, `.fieldCubes₁_subset`: the
  cubes of the fields lie in `Y⁻`, `Y₃⁻`, `Y₂⁻`, so that a field reads its pair with a margin of one
  cube of `π_n`.

## Implementation notes

* **Points in common.**  The cubes of the Core are closed.  A closed cube has a point in common with
  a union of closed cells if and only if two of their sites are at the distance at most one.
* **The operations.**  `X^{∼-2}` is formed with the cubes of `𝗋_n`, of the side `M R_n a_n`, as in
  `def:cascade` and `lem:boundary-field-third`; `Y⁻ = Y^{∼-1}` with those of `π_n`, as
  `def:chain-fields` says.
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
  cube of `π_n` which touches `X^{∼-2}` touches no cube outside `X`, as `X^{∼-2}` has the distance
  `2 M R_n a_n` from the complement of `X`; hence it touches none outside `Y'` for `X ⊆ Y'`.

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
the domain `Y` which have a point in common with a set `X^{∼-2}`, `X ∈ 𝒳`, the operation being that
of `𝗋_n` (`Label.componentInterior`). -/
def labelFieldCentre : Finset (C.pi n ℓ.ord_le).Idx :=
  Y ∩ 𝒳.biUnion fun X ↦ (C.pi n ℓ.ord_le).meeting (siteNbhd (ℓ.componentInterior X 2) 1)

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

/-- **`W_j^{∼m} ⊂ X^{∼-k}`** for `h ≤ j < n` and `m + k ≤ 10` (Core, `lem:reduced-regions`(ii)),
with the operation of `𝗋_n`, as `W_{n-1}^{∼(10-k)} ⊂ X^{∼-k}`. -/
theorem IsSmallOld.oldNbhd_subset_componentInterior {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) {j m k : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) (hmk : m + k ≤ 10) :
    ℓ.oldNbhd X j m ⊆ ℓ.componentInterior X k := by
  refine Subset.trans ?_
    (hX.oldNbhd_subset_shrinkSites_of_add_eq (k := 10 - k) (l := k) (by omega))
  rcases (Nat.le_sub_one_of_lt hjn).eq_or_lt with h | h
  · exact h ▸ oldNbhd_mono (by omega)
  · exact (hX.oldNbhd_subset_oldNbhd hj h (by omega) (by omega)).trans
      (oldNbhd_mono (Nat.zero_le _))

/-- `W_j^{∼k} ⊂ X^{∼-2}` for `h ≤ j < n` and `k ≤ 8`
(`IsSmallOld.oldNbhd_subset_componentInterior`). -/
theorem IsSmallOld.oldNbhd_subset_componentInterior_two {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) {j k : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) (hk : k ≤ 8) :
    ℓ.oldNbhd X j k ⊆ ℓ.componentInterior X 2 :=
  hX.oldNbhd_subset_componentInterior hj hjn (by omega)

/-- **The box `Λ_X` lies in `X^{∼-k}` for `k ≤ 6`** (Core, `def:chain-fields`: "which contains the
boxes", and `prop:lumped-real`, "The local part", (5)). -/
theorem IsSmallOld.treatedBox_subset_componentInterior {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) {k : ℕ} (hk : k ≤ 6) : ℓ.treatedBox P X ⊆ ℓ.componentInterior X k :=
  hX.oldNbhd_subset_componentInterior hX.isActive.oldOrder_lt_baseOrder.le
    (by have := hX.isActive.baseOrder_add_one_lt; omega) (by omega)

/-- The box `Λ_X` lies in `X^{∼-2}` (`IsSmallOld.treatedBox_subset_componentInterior`). -/
theorem IsSmallOld.treatedBox_subset_componentInterior_two {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) : ℓ.treatedBox P X ⊆ ℓ.componentInterior X 2 :=
  hX.treatedBox_subset_componentInterior (by norm_num)

/-- **A site of `𝒲₃` lies in a set `X^{∼-2}`** (Core `def:chain-fields`: these sets contain "the
boxes and the sets `D_j` of the stages"). -/
theorem AreSmallOld.exists_mem_componentInterior_two (h𝒳 : ℓ.AreSmallOld P 𝒳) {x : Site C.size}
    (hx : x ∈ ℓ.chainNbhd P 𝒳 3) : ∃ X ∈ 𝒳, x ∈ ℓ.componentInterior X 2 := by
  obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 hx
  exact ⟨X, hX, (h𝒳 X hX).oldNbhd_subset_componentInterior_two le_rfl (h𝒳 X hX).oldOrder_lt
    (by norm_num) hxX⟩

/-- **The centre of the third field contains that of the first two** (Core `def:chain-fields`: "the
cubes of `π_n` in `Y` which have a point in common with a set `X^{∼-2}`, which contains the
boxes"). -/
theorem AreSmallOld.chainFieldCentre_subset (h𝒳 : ℓ.AreSmallOld P 𝒳) :
    ℓ.chainFieldCentre P 𝒳 Y ⊆ ℓ.labelFieldCentre 𝒳 Y :=
  inter_subset_inter_left fun i hi ↦ by
    obtain ⟨y, hy, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hi
    obtain ⟨x, hx, hyx⟩ := mem_siteNbhd.1 hy
    obtain ⟨X, hX, hxX⟩ := mem_treatedBoxRegion.1 hx
    exact mem_biUnion.2 ⟨X, hX, CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨y,
      mem_siteNbhd.2 ⟨x, (h𝒳 X hX).treatedBox_subset_componentInterior_two hxX, hyx⟩, rfl⟩⟩

/-- **The centre of a field lies in `Y⁻`**, for a domain `Y` which contains every component of `𝒳`
with which it shares a cube (Core `def:chain-pair`). -/
theorem labelFieldCentre_subset_shrink (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) :
    ℓ.labelFieldCentre 𝒳 Y ⊆ Cubes.shrink 1 Y := fun i hi ↦ by
  obtain ⟨hiY, hi⟩ := mem_inter.1 hi
  obtain ⟨X, hX, hiX⟩ := mem_biUnion.1 hi
  obtain ⟨y, hy, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hiX
  obtain ⟨x, hx, hyx⟩ := mem_siteNbhd.1 hy
  -- `x` has the distance `2 M R_n a_n` from the complement of `X`, so the cubes which touch the
  -- cube of `y` lie in `X`
  have h : (C.pi n ℓ.ord_le).cubeOf y ∈ Cubes.shrink 1 X := Cubes.mem_shrink.2 fun c hc ↦ by
    by_contra hcX
    have h₁ := distGE_componentInterior X 2 x hx ((C.pi n ℓ.ord_le).centre c) (mem_compl.2
      fun h ↦ hcX (by simpa using CubeGrid.mem_unionSites.1 h))
    have h₂ := CubeGrid.near_cubeOf_iff_dinf_centre_le.1 hc
    have h₃ := Blocks.dinf_triangle x y ((C.pi n ℓ.ord_le).centre c)
    rw [Blocks.dinf_comm x y] at h₃
    rw [C.pi_side ℓ.ord_le] at h₂
    have h₄ : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
    have h₅ : 0 < C.M * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    omega
  exact Cubes.shrink_mono (hY X hX ⟨_, mem_inter.2 ⟨Cubes.shrink_subset 1 X h, hiY⟩⟩) 1 h

/-- **The cubes of a field of the first two lie in `Y⁻`** (Core `lem:boundary-field-first`,
`lem:boundary-field-second`: `Y(σ₃) ⊂ Y⁻`, `Y(σ₂) ⊂ Y₃⁻`), for a domain `Y` which contains every
component of `𝒳` with which it shares a cube, and parameters which live on the cubes of `Y⁻`. -/
theorem AreSmallOld.fieldCubes_subset_shrink (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {s : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P 𝒳 Y) (Cubes.shrink 1 Y) s) :
    CubeSystem.fieldCubes (ℓ.chainFieldCentre P 𝒳 Y) s ⊆ Cubes.shrink 1 Y :=
  hs.fieldCubes_subset.trans <| union_subset
    (h𝒳.chainFieldCentre_subset.trans (labelFieldCentre_subset_shrink hY)) Subset.rfl

namespace IsChainParameters

variable (h : ℓ.IsChainParameters P 𝒳 κ Y Y₃ Y₂ s₃ s₂ s₁)
include h

/-- **The cubes of the first field lie in `Y⁻`** (Core `lem:boundary-field-first`:
`Y(σ₃) ⊂ Y⁻`). -/
theorem fieldCubes₃_subset (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) :
    CubeSystem.fieldCubes (ℓ.chainFieldCentre P 𝒳 Y) s₃ ⊆ Cubes.shrink 1 Y :=
  h𝒳.fieldCubes_subset_shrink hY h.parameters₃

/-- **The cubes of the second field lie in `Y₃⁻`** (Core `lem:boundary-field-second`:
`Y(σ₂) ⊂ Y₃⁻`). -/
theorem fieldCubes₂_subset (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y₃).Nonempty → X ⊆ Y₃) :
    CubeSystem.fieldCubes (ℓ.chainFieldCentre P 𝒳 Y₃) s₂ ⊆ Cubes.shrink 1 Y₃ :=
  h𝒳.fieldCubes_subset_shrink hY h.parameters₂

/-- **The cubes of the third field lie in `Y₂⁻`** (Core `lem:boundary-field-third`:
`Y(σ₁) ⊂ Y₂⁻`). -/
theorem fieldCubes₁_subset (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) :
    CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y₂) s₁ ⊆ Cubes.shrink 1 Y₂ :=
  h.parameters₁.fieldCubes_subset.trans <|
    union_subset (labelFieldCentre_subset_shrink hY) Subset.rfl

end IsChainParameters

end CoreLean.WilsonLoop.Label
