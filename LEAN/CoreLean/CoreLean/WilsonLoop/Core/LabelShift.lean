module

public import CoreLean.WilsonLoop.Core.Label
public import CoreLean.WilsonLoop.Lattice

/-!
# Shifted cube systems, the blocking map, and labels which agree at the shared scales

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:two-runs`) compares
run A, the construction for the cutoff `K` stopped after `K'` steps, with run B, for `K + 1`,
stopped after `K' + 1` steps.  The fine lattice of run B has `L` times as many sites per side as
that of run A, and the step `k` of run A and the step `k + 1` of run B make their choices at the
same *shared scale* `k`, with the same parameters (`lem:shared-parameters`).  Matched terms have
the same labels at the shared scales `j ≥ 1` (Supplement `S-lem:matched-terms`).

This file states these relations for the cube systems and the labels of the Core.

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.ofMul s m hs h`: the grid of the blocks of odd side `s` of the
  lattice with `n = s m` sites per side.
* `CoreLean.WilsonLoop.blockSite`, `CoreLean.WilsonLoop.blockPreimage`: the blocking of a lattice
  with `s m` sites per side onto that with `m`, by blocks of `s` sites centred at the multiples of
  `s`, and the preimage of a set of sites under it.  They are `CubeGrid.cubeOf` and
  `CubeGrid.unionSites` for `CubeGrid.ofMul` (`blockSite_eq_cubeOf`, `blockPreimage_eq_unionSites`),
  defined without the hypotheses of the grid so that `Label.AgreeShifted` needs none.
* `CoreLean.WilsonLoop.CubeSystem.IsShift C C'`: `C'` is a cube system of run B for the cube system
  `C` of run A: one more step, the same torus, and the same grids at the shared scales
  ([WL] `lem:shared-parameters`(i)).  `CubeSystem.succ C` is one (`CubeSystem.isShift_succ`).
* `CoreLean.WilsonLoop.Label.AgreeShifted ℓA ℓB`: a label of run A of the order `n` and one of run B
  of the order `n + 1` have the same sets `Ω`, `Λ`, `S` at the shared scales `j ≥ 1` and the same
  relic regions (Supplement `S-lem:matched-terms`).

## Main statements

* `blockSite_surjective`, `blockSite_scaleSite`: the blocking is onto, and it inverts the inclusion
  `scaleSite` of the coarse lattice; `blockPreimage_injective`: so the preimage is injective.
* `Label.AgreeShifted.Z_succ`: the regions of large fields of run B at the scale `j + 1` are the
  preimages of those of run A at the scale `j`, for `j ≥ 1`.
* `Label.exists_mem_largeComponents_of_mem_Z`: the components cover the region of large fields.

## Implementation notes

* The two lattices have the types `Site C.size` and `Site C'.size`, with `C'.size = L · C.size`
  (`CubeSystem.IsShift.size_eq`) but not by definition; the blocking map is defined for any two
  sizes (`blockIdx` is), and its properties use the equation.
* The extra step of run B is not part of `Label.AgreeShifted`: the matched terms are those whose
  extra step is trivial, and [WL] `lem:matched-decomposition` characterises them by the labels
  (`StoppingTerms.Matching.Z_one_eq_empty`, `StoppingTerms.Matching.mem_range_of_Z_one_eq_empty`).
* The exponent `e_R(0)` of run B, of its extra step, is not determined by run A and is left free
  in `CubeSystem.IsShift`; `CubeSystem.succ` takes `e_R(0)` of run A.

## References

* [WL] `sec:two-runs`, `lem:shared-parameters`, `lem:matched-decomposition`.
* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

/-! ### The blocking of a finer lattice -/

/-- **The grid of the blocks of side `s`** of the lattice with `n = s m` sites per side, `s` odd:
the cube of index `y` is the block centred at `s y`. -/
def CubeGrid.ofMul {n : ℕ} (s m : ℕ) (hs : Odd s) (h : s * m = n) : CubeGrid n :=
  ⟨s, m, hs, h⟩

@[simp]
theorem CubeGrid.side_ofMul {n s m : ℕ} (hs : Odd s) (h : s * m = n) :
    (CubeGrid.ofMul s m hs h).side = s :=
  rfl

@[simp]
theorem CubeGrid.num_ofMul {n s m : ℕ} (hs : Odd s) (h : s * m = n) :
    (CubeGrid.ofMul s m hs h).num = m :=
  rfl

section Blocking

variable {n m : ℕ} [NeZero n]

/-- **The blocking of a lattice by blocks of `s` sites**: the site of the lattice with `m` sites per
side whose block (of the lattice with `n = s m` sites per side, `s` odd, centred at the multiple
`s y`) contains `x`.  It is the index `CubeGrid.cubeOf` of the grid `CubeGrid.ofMul s m`
(`blockSite_eq_cubeOf`). -/
def blockSite (s m : ℕ) (x : Site n) : Site m :=
  fun μ ↦ blockIdx s m (x μ)

/-- The preimage of a set of sites of the lattice with `m` sites per side under the blocking of the
lattice with `n` sites per side by blocks of `s` sites (`CubeGrid.unionSites` of the grid
`CubeGrid.ofMul s m`, `blockPreimage_eq_unionSites`). -/
def blockPreimage (s n : ℕ) [NeZero n] (Y : Finset (Site m)) : Finset (Site n) :=
  univ.filter fun x ↦ blockSite s m x ∈ Y

@[simp]
theorem mem_blockPreimage {s : ℕ} {Y : Finset (Site m)} {x : Site n} :
    x ∈ blockPreimage s n Y ↔ blockSite s m x ∈ Y := by
  simp [blockPreimage]

omit [NeZero n] in
theorem blockSite_eq_cubeOf {s : ℕ} (hs : Odd s) (h : s * m = n) (x : Site n) :
    blockSite s m x = (CubeGrid.ofMul s m hs h).cubeOf x :=
  rfl

theorem blockPreimage_eq_unionSites {s : ℕ} (hs : Odd s) (h : s * m = n) (Y : Finset (Site m)) :
    blockPreimage s n Y = (CubeGrid.ofMul s m hs h).unionSites Y :=
  rfl

theorem blockPreimage_compl [NeZero m] (s : ℕ) (Y : Finset (Site m)) :
    blockPreimage s n Yᶜ = (blockPreimage s n Y)ᶜ := by
  ext x
  simp

theorem blockPreimage_inter (s : ℕ) (Y Y' : Finset (Site m)) :
    blockPreimage s n (Y ∩ Y') = blockPreimage s n Y ∩ blockPreimage s n Y' := by
  ext x
  simp

variable {s : ℕ}

/-- The blocking sends the centre `s y` of a block to `y` (`CubeGrid.cubeOf_centre`). -/
theorem blockSite_blockCtr (h : s * m = n) (hs : Odd s) (y : Site m) :
    blockSite s m (fun μ ↦ (blockCtr s (y μ) : ZMod n)) = y :=
  CubeGrid.cubeOf_centre (g := CubeGrid.ofMul s m hs h) y

/-- The blocking is onto. -/
theorem blockSite_surjective (h : s * m = n) (hs : Odd s) :
    Function.Surjective (blockSite (n := n) s m) :=
  fun y ↦ ⟨_, blockSite_blockCtr h hs y⟩

/-- **The blocking inverts the inclusion of the coarse lattice**: the block of `s y` is `y`. -/
@[simp]
theorem blockSite_scaleSite (hs : Odd s) [NeZero (s * m)] (y : Site m) :
    blockSite s m (scaleSite s y) = y :=
  blockSite_blockCtr rfl hs y

/-- The preimage under the blocking of a set is nonempty iff the set is
(`CubeGrid.unionSites_nonempty`). -/
@[simp]
theorem blockPreimage_nonempty (h : s * m = n) (hs : Odd s) {Y : Finset (Site m)} :
    (blockPreimage s n Y).Nonempty ↔ Y.Nonempty :=
  CubeGrid.unionSites_nonempty (g := CubeGrid.ofMul s m hs h)

/-- The preimage under the blocking of a set is empty iff the set is. -/
@[simp]
theorem blockPreimage_eq_empty (h : s * m = n) (hs : Odd s) {Y : Finset (Site m)} :
    blockPreimage s n Y = ∅ ↔ Y = ∅ := by
  simpa only [not_nonempty_iff_eq_empty] using (blockPreimage_nonempty h hs).not

/-- **The preimage under the blocking is injective**: the blocking is onto
(`blockSite_surjective`). -/
theorem blockPreimage_injective (h : s * m = n) (hs : Odd s) :
    Function.Injective (blockPreimage (m := m) s n) := fun Y Y' hY ↦ by
  ext y
  obtain ⟨x, rfl⟩ := blockSite_surjective h hs y
  rw [← mem_blockPreimage, hY, mem_blockPreimage]

@[simp]
theorem blockPreimage_empty : blockPreimage (m := m) s n ∅ = ∅ := by
  ext x
  simp

end Blocking

/-! ### Shifted cube systems -/

namespace CubeSystem

/-- **A cube system of run B for that of run A** ([WL] `sec:two-runs`, `lem:shared-parameters`):
`C'` has one more step, the same blocking factor and torus, and the same grids at the shared
scales: `M`, `M₂` and `R_{j+1}` of `C'` are `M`, `M₂` and `R_j` of `C`.  The exponent of `R_0` of
`C'`, that of the extra step, is free. -/
structure IsShift (C C' : CubeSystem) : Prop where
  L_eq : C'.L = C.L
  k_eq : C'.k = C.k + 1
  mT_eq : C'.mT = C.mT
  eM_eq : C'.eM = C.eM
  eM₂_eq : C'.eM₂ = C.eM₂
  eR_succ : ∀ j, C'.eR (j + 1) = C.eR j

variable {C C' : CubeSystem}

/-- The fine lattice of run B has `L` times as many sites per side. -/
theorem IsShift.size_eq (h : C.IsShift C') : C'.size = C.L * C.size := by
  rw [Scales.size, Scales.size, h.L_eq, h.mT_eq, h.k_eq, ← add_assoc, pow_succ]
  ring

variable (C) in
/-- **The cube system with one more step**: the same blocking factor, torus and grids at the shared
scales, with `R_0 = R_1`, the exponent of `R_0` of `C` (`isShift_succ`). -/
def succ : CubeSystem where
  L := C.L
  odd_L := C.odd_L
  three_le_L := C.three_le_L
  k := C.k + 1
  mT := C.mT
  one_le_mT := C.one_le_mT
  eM := C.eM
  eM₂ := C.eM₂
  eR j := C.eR (j - 1)
  eM₂_add_two_le := C.eM₂_add_two_le
  eR_succ_le j hj := by
    rcases j with _ | j
    · exact le_rfl
    · exact C.eR_succ_le j (by omega)
  eR_le_succ j hj := by
    rcases j with _ | j
    · exact Nat.le_succ _
    · exact C.eR_le_succ j (by omega)
  fits j hj := by
    rcases j with _ | j
    · have := C.fits 0 (Nat.zero_le _)
      simp only [zero_tsub]
      omega
    · have := C.fits j (by omega)
      simp only [add_tsub_cancel_right]
      omega

variable (C) in
/-- `C.succ` is a cube system of run B for `C`. -/
theorem isShift_succ : C.IsShift C.succ where
  L_eq := rfl
  k_eq := rfl
  mT_eq := rfl
  eM_eq := rfl
  eM₂_eq := rfl
  eR_succ _ := rfl

end CubeSystem

/-! ### Labels which agree at the shared scales -/

namespace Label

variable {C C' : CubeSystem} {n : ℕ}

/-- **A label of run A and a label of run B agree at the shared scales** (Supplement
`S-lem:matched-terms`: "two matched terms have the same sets `Ω_j`, `Λ_j`, `S_j`, `Z_j` at every
shared scale `j ≥ 1`, the same relic regions"): the sets of `ℓB` at the scale `j + 1` are the
preimages under the blocking of those of `ℓA` at the scale `j`, for `j ≥ 1`, and the relic regions
`(X, m)` of `ℓB` are the regions `(φ⁻¹ X, m + 1)` for those of `ℓA`. -/
structure AgreeShifted (ℓA : Label C n) (ℓB : Label C' (n + 1)) : Prop where
  Ω_succ : ∀ j, 1 ≤ j → ℓB.Ω (j + 1) = blockPreimage C.L C'.size (ℓA.Ω j)
  Λ_succ : ∀ j, 1 ≤ j → ℓB.Λ (j + 1) = blockPreimage C.L C'.size (ℓA.Λ j)
  S_succ : ∀ j, 1 ≤ j → ℓB.S (j + 1) = blockPreimage C.L C'.size (ℓA.S j)
  relics_eq : ℓB.relics = ℓA.relics.image fun p ↦ (p.1 + 1, blockPreimage C.L C'.size p.2)

variable {ℓA : Label C n} {ℓB : Label C' (n + 1)}

/-- **The regions of large fields at the shared scales**: `Z^B_{j+1} = φ⁻¹ Z^A_j` for `j ≥ 1`. -/
theorem AgreeShifted.Z_succ (h : ℓA.AgreeShifted ℓB) {j : ℕ} (hj : 1 ≤ j) :
    ℓB.Z (j + 1) = blockPreimage C.L C'.size (ℓA.Z j) := by
  rw [Z, Z, h.Λ_succ j hj, blockPreimage_compl]

/-- A site of run B lies in the region of large fields at the shared scale `j ≥ 1` iff its block
does. -/
theorem AgreeShifted.mem_Z_succ_iff (h : ℓA.AgreeShifted ℓB) {j : ℕ} (hj : 1 ≤ j)
    {x : Site C'.size} : x ∈ ℓB.Z (j + 1) ↔ blockSite C.L C.size x ∈ ℓA.Z j := by
  rw [h.Z_succ hj, mem_blockPreimage]

/-- At a shared scale `j ≥ 1`, run B has no large field iff run A has none. -/
theorem AgreeShifted.Z_succ_eq_empty_iff (h : ℓA.AgreeShifted ℓB) (hC : C.IsShift C') {j : ℕ}
    (hj : 1 ≤ j) : ℓB.Z (j + 1) = ∅ ↔ ℓA.Z j = ∅ := by
  rw [h.Z_succ hj, blockPreimage_eq_empty hC.size_eq.symm C.odd_L]

end Label

/-! ### The components cover the region of large fields -/

namespace Label

variable {C : CubeSystem} {ord : ℕ}

/-- **The components cover the region of large fields**: every site of `Z_ord` lies in a component
of `Z_ord`. -/
theorem exists_mem_largeComponents_of_mem_Z (ℓ : Label C ord) {x : Site C.size}
    (hx : x ∈ ℓ.Z ord) :
    ∃ Y ∈ ℓ.largeComponents, x ∈ (C.pi ord ℓ.ord_le).unionSites Y := by
  set c := (C.pi ord ℓ.ord_le).cubeOf x
  have hc : c ∈ ℓ.largeCubes ord ℓ.ord_le :=
    CubeGrid.mem_inner.2 ((ℓ.isUnion_Z le_rfl) x hx)
  exact ⟨_, Cubes.mem_touchComponents.2 ⟨c, hc, rfl⟩,
    CubeGrid.mem_unionSites.2 (Cubes.self_mem_touchComponent hc)⟩

end Label

end WilsonLoop

end CoreLean
