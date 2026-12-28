module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.CubeSystemSides
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.StepRegionDistance

/-!
# The sets `X^{∼-1}` and `X^{∼-2}` of a component

For a component `X` of the region `Z_n` of a label the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) uses the sets `X^{∼-d}`, with the operation `∼` of the
partition `𝗋_n`: `X` without its `d` outer layers of cubes of `𝗋_n`.  `X^{∼-1}` is the set of the
plaquettes of `def:cascade`, and the data of the label at a pair are those of the component on the
bonds with both ends in it (`def:label-data`, `def:chain-pair`(i)); `X^{∼-2}` contains the sources
of the third field of the chain (`def:chain-fields`).

## Main definitions

* `CoreLean.WilsonLoop.Label.componentInterior`: the set `X^{∼-d}`; `ℓ.componentInterior X` is
  `X^{∼-1}` and `ℓ.componentInterior X 2` is `X^{∼-2}`.

## Main statements

* `CoreLean.WilsonLoop.Label.mem_componentInterior`: a site lies in `X^{∼-d}` iff the cubes of
  `𝗋_n` within the index distance `d` of its cube lie in `X`.
* `CoreLean.WilsonLoop.Label.componentInterior_subset_unionSites_shrink`: `X^{∼-d}` lies in the
  set which the same operation gives with the cubes of `π_n`.
* `CoreLean.WilsonLoop.Label.distGE_componentInterior`: `X^{∼-d}` is at the distance `d M R_n a_n`
  from the complement of `X`; `CoreLean.WilsonLoop.Label.distGE_siteNbhd_componentInterior_two`:
  the points within `a_n` of `X^{∼-2}` are at the distance `(R_n - 1) M a_n` from it;
  `CoreLean.WilsonLoop.Label.le_dinf_centre_of_mem_bondsMeeting_componentInterior_two`: the same
  for the bonds with an end in `X^{∼-2}`.
* `CoreLean.WilsonLoop.Label.mem_componentInterior_of_dinf_le`: a site within `M R_n a_n` of
  `X^{∼-(d+1)}` lies in `X^{∼-d}`.
* `CoreLean.WilsonLoop.Label.componentInterior_subset_minimalDomain`: `X^{∼-1} ⊂ Ω_i(X)`, `i ≤ n`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.unionSites_sdiff_Ω_eq_componentInterior_two`:
  `X \ Ω_n = X^{∼-2}` for a small and old component, and
  `CoreLean.WilsonLoop.Label.IsSmallOld.mem_componentInterior_of_dinf_lt`: the sites within
  `M R_n a_n` of a site of `X \ Ω_n` lie in `X^{∼-1}`.

## Implementation notes

* The cubes are those of `𝗋_n`, of the side `M R_n a_n`, and not those of `π_n`, of the side
  `M a_n`.  `def:cascade` says so.  For the chain it is what the proofs of the Core use: that
  `X \ Ω_n = W_{n-1}^{∼8} = X^{∼-2}` (`prop:third-configuration`), and that the sources of the
  third field are at the distance `(R_n - 1) M a_n` from the complement of `X`
  (`lem:boundary-field-third`).
* `X` need not be a union of cubes of `𝗋_n`: the cubes of `𝗋_n` which it contains are taken first
  (`CubeGrid.shrinkSites`).  A small and old component is one (`Label.IsSmallOld.isUnion_r`).

## References

* Core, `def:parameters`, `def:label-data`, `def:chain-pair`(i), `def:cascade`, `def:chain-fields`,
  `eq:old-component`, `lem:preparatory-geometry`(iv), the remark after `def:minimal-sequence`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop.Label

open Blocks Cubes

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The set `X^{∼-d}` of a component** (Core, `def:label-data`, `def:chain-pair`(i),
`def:cascade`), with the operation of `𝗋_n`: the union of the cubes of `𝗋_n` in `X` none of whose
neighbours of the index distance `d` leaves `X`.  Without an argument `d` it is `X^{∼-1}`. -/
def componentInterior (X : Finset (C.pi n ℓ.ord_le).Idx) (d : ℕ := 1) : Finset (Site C.size) :=
  (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) d

variable {ℓ} {d : ℕ}

/-- A site lies in `X^{∼-d}` iff the cubes of `𝗋_n` within the index distance `d` of its cube lie in
`X`. -/
theorem mem_componentInterior {X : Finset (C.pi n ℓ.ord_le).Idx} {x : Site C.size} :
    x ∈ ℓ.componentInterior X d ↔ ∀ c, Near d ((C.r n ℓ.ord_le).cubeOf x) c →
      (C.r n ℓ.ord_le).sites c ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  simp only [componentInterior, CubeGrid.shrinkSites, CubeGrid.mem_unionSites, mem_shrink,
    CubeGrid.mem_inner]

/-- `X^{∼-d}` lies in `X`. -/
theorem componentInterior_subset (X : Finset (C.pi n ℓ.ord_le).Idx) :
    ℓ.componentInterior X d ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  CubeGrid.shrinkSites_subset _ _

/-- **`X^{∼-d}`, formed with the cubes of `𝗋_n`, lies in the set which the same operation gives with
the cubes of `π_n`** (Core, `def:parameters`(ii)): cubes of `π_n` at the index distance `d` lie in
cubes of `𝗋_n` at the distance at most `d`. -/
theorem componentInterior_subset_unionSites_shrink (X : Finset (C.pi n ℓ.ord_le).Idx) :
    ℓ.componentInterior X d ⊆ (C.pi n ℓ.ord_le).unionSites (shrink d X) := by
  intro x hx
  have hdvd := C.pi_side_dvd_r ℓ.ord_le
  refine CubeGrid.mem_unionSites.2 (mem_shrink.2 fun c hc ↦ ?_)
  rw [← CubeGrid.inner_unionSites X, CubeGrid.mem_inner]
  have hnear := CubeGrid.Near.parent hdvd hc
  rw [CubeGrid.parent_cubeOf hdvd] at hnear
  exact fun y hy ↦ mem_componentInterior.1 hx _ hnear
    (CubeGrid.mem_sites.2 (by rw [← CubeGrid.parent_cubeOf hdvd, CubeGrid.mem_sites.1 hy]))

/-- `X^{∼-d'} ⊂ X^{∼-d}` for `d ≤ d'`. -/
theorem componentInterior_anti (X : Finset (C.pi n ℓ.ord_le).Idx) {d' : ℕ} (h : d ≤ d') :
    ℓ.componentInterior X d' ⊆ ℓ.componentInterior X d :=
  CubeGrid.unionSites_mono (shrink_anti_left h _)

/-! ### The distance to the complement -/

/-- **`X^{∼-d}` is at the distance `d M R_n a_n` from the complement of `X`**, as the cubes of
`𝗋_n` have the side `M R_n a_n`. -/
theorem distGE_componentInterior (X : Finset (C.pi n ℓ.ord_le).Idx) (d : ℕ) :
    DistGE (d * (C.M * C.R n * C.L ^ n)) (ℓ.componentInterior X d)
      ((C.pi n ℓ.ord_le).unionSites X)ᶜ := by
  rw [← CubeSystem.r_side ℓ.ord_le]
  exact (CubeGrid.distGE_unionSites_shrink _ _ d).mono le_rfl Subset.rfl
    (compl_subset_compl.2 (CubeGrid.unionSites_inner_subset _))

/-- **The points within `a_n` of `X^{∼-2}` are at the distance `(R_n - 1) M a_n` from the complement
of `X`** (Core, the proof of `lem:boundary-field-third`: the sources of the third field of the chain
"lie in the boxes or within `a_n` of the sets `X^{∼-2}`, at a distance of at least
`(R_n - 1)Ma_n`"). -/
theorem distGE_siteNbhd_componentInterior_two (X : Finset (C.pi n ℓ.ord_le).Idx) :
    DistGE ((C.R n - 1) * (C.M * C.L ^ n)) (siteNbhd (ℓ.componentInterior X 2) (C.L ^ n))
      ((C.pi n ℓ.ord_le).unionSites X)ᶜ := by
  refine DistGE.siteNbhd ((distGE_componentInterior X 2).mono ?_ Subset.rfl Subset.rfl)
  have hR : 0 < C.R n := pow_pos C.L_pos _
  have hM : C.L ^ n ≤ C.M * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  calc (C.R n - 1) * (C.M * C.L ^ n) + C.L ^ n
      ≤ (C.R n - 1) * (C.M * C.L ^ n) + 1 * (C.M * C.L ^ n) := by omega
    _ = C.R n * (C.M * C.L ^ n) := by rw [← add_mul, Nat.sub_add_cancel hR]
    _ ≤ 2 * (C.R n * (C.M * C.L ^ n)) := by omega
    _ = 2 * (C.M * C.R n * C.L ^ n) := by ring

/-- **The bonds with an end in `X^{∼-2}`** (Core, `def:reduced-regions`) of the layers
`i ≤ n` start at a distance of at least `M R_n a_n` from the complement of `X`. -/
theorem le_dinf_centre_of_mem_bondsMeeting_componentInterior_two {i : ℕ}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hi : i ≤ C.k) (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.componentInterior X 2)) {y : Site C.size}
    (hy : y ∉ (C.pi n ℓ.ord_le).unionSites X) :
    C.M * C.R n * C.L ^ n ≤ dinf ((C.cells i hi).centre b.2) y := by
  have hd {x : Site C.size} (hx : x ∈ ℓ.componentInterior X 2) :
      2 * (C.M * C.R n * C.L ^ n) ≤ dinf x y :=
    (distGE_componentInterior X 2 x hx y (mem_compl.2 hy)).trans (Nat.sub_le _ _)
  rcases Scales.mem_bondsMeeting.1 hb with h | h
  · have := hd h
    omega
  · have h₁ := hd h
    have h₂ : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤
        C.L ^ i := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    have h₃ := dinf_triangle ((C.cells i hi).centre (b.2 + unit _ b.1))
      ((C.cells i hi).centre b.2) y
    rw [dinf_comm] at h₂
    have h₄ := C.two_mul_pow_le_M_mul_R_mul_pow n n
    have h₅ := Nat.pow_le_pow_right C.L_pos hin
    omega

/-- **A site within `M R_n a_n` of `X^{∼-(d+1)}` lies in `X^{∼-d}`**: the complement of `X^{∼-d}` is
further away, by one layer of cubes of `𝗋_n`. -/
theorem mem_componentInterior_of_dinf_le {X : Finset (C.pi n ℓ.ord_le).Idx} {x y : Site C.size}
    (hy : y ∈ ℓ.componentInterior X (d + 1)) (hxy : dinf y x ≤ C.M * C.R n * C.L ^ n) :
    x ∈ ℓ.componentInterior X d := by
  by_contra hx
  rw [componentInterior, CubeGrid.shrinkSites, ← shrink_shrink] at hy
  have h := (C.r n ℓ.ord_le).distGE_unionSites_shrink
    (shrink d ((C.r n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X))) 1 y hy x (mem_compl.2 hx)
  have h₀ := (C.r n ℓ.ord_le).side_pos
  rw [CubeSystem.r_side] at h h₀
  rw [one_mul] at h
  generalize C.M * C.R n * C.L ^ n = D at h h₀ hxy
  omega

/-- **`X^{∼-1}` lies in the domains `Ω_i(X)`, `i ≤ n`, of the minimal sequence of `X`** (Core, the
remark after `def:minimal-sequence`, the last sentence of the proof of `lem:label-data-background`),
for `M₁ ≤ M_c` and `M ≥ L² M_c`: its points are at the distance `M R_n a_n ≥ M a_n` from the
complement of `X`, and `2(27 + L) M_c a_{n-1} ≤ M a_n`. -/
theorem componentInterior_subset_minimalDomain {X : Finset (C.pi n ℓ.ord_le).Idx} (hL : 28 ≤ C.L)
    {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i : ℕ} (hin : i ≤ n) :
    ℓ.componentInterior X ⊆
      minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) i := by
  have hmT := C.eM_le_mT
  have hnk := ℓ.ord_le
  refine subset_minimalDomain_of_distGE_two_mul hM₁ (by omega)
    ((distGE_componentInterior X 1).symm.mono ?_ Subset.rfl Subset.rfl)
  rw [one_mul]
  refine Nat.mul_le_mul (le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
    (Nat.pow_le_pow_right C.L_pos (by omega))
  calc 2 * (27 + C.L) * C.L ^ eMc ≤ C.L ^ 2 * C.L ^ eMc := Nat.mul_le_mul_right _ (by nlinarith)
    _ = C.L ^ (eMc + 2) := by ring
    _ ≤ C.M := Nat.pow_le_pow_right C.L_pos heMc

/-! ### Small and old components -/

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **`X \ Ω_n = X^{∼-2}`** (Core, the proof of `prop:third-configuration` and the remark after
`lem:join-plaquettes`): both are `W_{n-1}^{∼8}`, as `X = W_{n-1}^{∼10}` and `W_{n-1}` is a box. -/
theorem unionSites_sdiff_Ω_eq_componentInterior_two :
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n = ℓ.componentInterior X 2 :=
  hX.unionSites_sdiff_Ω_eq_oldNbhd.trans (hX.shrinkSites_eq_oldNbhd_of_add_eq (by norm_num)).symm

/-- **`X \ Ω_{i+1} ⊂ X^{∼-2}`** for `i < n` (Core, `lem:preparatory-geometry`(iv), where the left
side is `W_i^{∼8}` for `h ≤ i`). -/
theorem unionSites_sdiff_Ω_subset_componentInterior_two {i : ℕ} (hin : i < n) :
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (i + 1) ⊆ ℓ.componentInterior X 2 := by
  rw [← hX.unionSites_sdiff_Ω_eq_componentInterior_two]
  exact sdiff_subset_sdiff Subset.rfl (ℓ.toDomainSeq.Ω_anti hin)

/-- `X \ Ω_{i+1} ⊂ X^{∼-1}` for `i < n` (`unionSites_sdiff_Ω_subset_componentInterior_two`). -/
theorem unionSites_sdiff_Ω_subset_componentInterior {i : ℕ} (hin : i < n) :
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (i + 1) ⊆ ℓ.componentInterior X :=
  (hX.unionSites_sdiff_Ω_subset_componentInterior_two hin).trans
    (componentInterior_anti X one_le_two)

/-- **The points within `M R_n a_n` of `X \ Ω_n` lie in `X^{∼-1}`** (Core, the proof of
`prop:third-configuration`), as `X \ Ω_n = X^{∼-2}`. -/
theorem mem_componentInterior_of_dinf_lt {x y : Site C.size}
    (hy : y ∈ (C.pi n ℓ.ord_le).unionSites X) (hyΩ : y ∉ ℓ.Ω n)
    (hxy : dinf y x < C.M * C.R n * C.L ^ n) : x ∈ ℓ.componentInterior X :=
  mem_componentInterior_of_dinf_le
    (hX.unionSites_sdiff_Ω_eq_componentInterior_two ▸ mem_sdiff.2 ⟨hy, hyΩ⟩) hxy.le

end IsSmallOld

end CoreLean.WilsonLoop.Label
