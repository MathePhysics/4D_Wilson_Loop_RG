module

public import CoreLean.WilsonLoop.Core.BoundaryBonds
public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceBall

/-!
# The two supports of the comparison of the last tests

After the last stage of the operation `𝐑` the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:last-tests`) compares the localised configuration `U^{(N)}_{n,X}` of a small and old component
`X` with two other minimal configurations: with `U_{h,1/2}` near the old region of large fields, on
the support `Y_h = W_h^{∼3}`, and with the background of the box `U^♮_0 = (U^r_0)^{u₀}` away from
that region, on the support `Y = X ∩ Y'`, `Y'` the complement of `W_h^{∼1}`.  This file defines the
sequence of domains of the second support, `eq:hole-sequence`, and proves `lem:last-tests-supports`
on the geometry of the two sequences.  Throughout `Ω^X_i = Ω''_i ∩ Ω_i(X)` are the domains of the
sequence of `U^{(N)}_{n,X}` (`IsSmallOld.stageLocalSeq` at the stage `N = P.depth`), and `h` is the
old order `P.oldOrder n`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxHoleSeq`: the sequence `{Ω^Y_i}` of `eq:hole-sequence`;
  the first sequence `{Ω^h_i}` is `Label.boxHalfSeq` (`Core/OperationFactors.lean`).
* `CoreLean.WilsonLoop.Label.boxHalfRim`, `CoreLean.WilsonLoop.Label.boxHoleRim`: the sets of the
  blocks of the boundary bonds of the two sequences: the part of `W_h^{∼3} \ W_h^{∼2}` within the
  distance `(4 M_c + 2) a_h` of the complement of `W_h^{∼3}`, and the part of
  `W_h^{∼2} \ W_h^{∼1}` within this distance of `W_h^{∼1}`.  The boundary bonds are the bonds
  `Scales.IsBoundaryBond` of the order `h` in these sets.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxHalfSupport`, `.boxHoleSupport`: the two supports.

## Main statements

These are the four parts of `lem:last-tests-supports`, in the namespace
`CoreLean.WilsonLoop.Label.IsSmallOld`.

* (i) The two sequences are sequences of domains by their types; `boxHoleSeq_Ω` is the formula
  `eq:hole-sequence`; the supports are `boxHalfSupport` and `boxHoleSupport`; the inclusions are
  `boxHalfSeq_Ω_subset`, `boxHoleSeq_Ω_subset` and `stageLocalSeq_depth_Ω_subset`.
* (ii) `mem_layerBonds_or_isBoundaryBond_boxHalfSeq`, `mem_layerBonds_or_isBoundaryBond_boxHoleSeq`.
* (iii) `le_siteDist_boxHalfSeq`, `le_siteDist_boxHoleSeq`, with the constant `½ M R_h`.
* (iv) `mem_boxHalfSeq_Ω_iff_mem_reducedΩ` (`Core/ChainCutRegularData.lean`) for the first sequence,
  `mem_boxHoleSeq_Ω_iff_mem_reducedΩ` for the second.

## Implementation notes

* As everywhere in this folder, a union of cubes is described by its set of fine sites, so `Y'` is
  the complement of the set of sites of `W_h^{∼1}`, and `Y = X \ W_h^{∼1}`.
* The points "outside of `W_h^{∼2}` or within the distance `a_h` of its complement" of (iii) and
  (iv) are those of `siteNbhd (W_h^{∼2})ᶜ a_h`.  In (iii) they need not lie in `X`.
* The condition `L ≥ 28` is the standing assumption of `sec:r-operation`, and `M ≥ L² M_c`,
  `M_c ≥ M₁` are fields of the numbers `𝔫`.  The Core's `M_c ≥ L (R₂ + 1) M₁`
  (`eq:layer-condition`) enters the supports as `R₂ M₁ ≤ M_c`, as in `localisedSeqSupport`.

## References

* Core, `lem:last-tests-supports`, `eq:hole-sequence`, `def:successive-sequences`(iii),
  `def:box-fluctuation`(v), `def:reduced-regions`, `lem:reduced-regions`, `def:minimal-sequence`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ}

/-- **`(4 M_c + 3) a_h + ½ M R_h a_h ≤ M R_{h+1} a_{h+1}`**, twice, for `M ≥ L² M_c` and `L ≥ 28`
(Core, the proof of `lem:last-tests-supports`(iii)). -/
theorem CubeSystem.two_mul_four_mul_add_le (C : CubeSystem) {eMc : ℕ} (hL : 28 ≤ C.L)
    (heMc : eMc + 2 ≤ C.eM) {h : ℕ} (hh : h + 1 ≤ C.k) :
    2 * ((4 * C.L ^ eMc + 3) * C.L ^ h) + C.M * C.R h * C.L ^ h ≤
      2 * (C.M * C.R (h + 1) * C.L ^ (h + 1)) := by
  have h₁ := C.M_mul_R_mul_pow_le (Nat.le_succ h) hh
  have hR : 1 ≤ C.R (h + 1) * C.L := Nat.mul_pos (Nat.one_le_pow _ _ C.L_pos) C.L_pos
  have hc : 1 ≤ C.L ^ eMc := Nat.one_le_pow _ _ C.L_pos
  have hM : 28 * 28 * C.L ^ eMc ≤ C.M := by
    calc 28 * 28 * C.L ^ eMc ≤ C.L * C.L * C.L ^ eMc := by gcongr
      _ = C.L ^ (eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos heMc
  have h₂ : 2 * ((4 * C.L ^ eMc + 3) * C.L ^ h) ≤ C.M * C.R (h + 1) * C.L ^ (h + 1) := by
    calc 2 * ((4 * C.L ^ eMc + 3) * C.L ^ h) = 2 * (4 * C.L ^ eMc + 3) * 1 * C.L ^ h := by ring
      _ ≤ C.M * (C.R (h + 1) * C.L) * C.L ^ h := by gcongr; omega
      _ = C.M * C.R (h + 1) * C.L ^ (h + 1) := by ring
  rw [Nat.succ_eq_add_one] at h₁
  omega

/-- `(4 M_c + 3) a_h = (4 M_c + 2) a_h + a_h` and `(4 M_c + 2) a_h = 4 M_c a_h + 2 a_h`. -/
theorem CubeSystem.four_mul_add_mul (C : CubeSystem) (eMc h : ℕ) :
    (4 * C.L ^ eMc + 3) * C.L ^ h = (4 * C.L ^ eMc + 2) * C.L ^ h + C.L ^ h ∧
      (4 * C.L ^ eMc + 2) * C.L ^ h = 4 * C.L ^ eMc * C.L ^ h + 2 * C.L ^ h :=
  ⟨by ring, by ring⟩

/-- The cubes of `𝗋_{h+1}` have at least three times the side of the blocks `B^h`. -/
theorem CubeSystem.three_mul_pow_le_r_side {C : CubeSystem} (hL : 28 ≤ C.L) {h : ℕ}
    (hh : h + 1 ≤ C.k) : 3 * C.L ^ h ≤ (C.r (h + 1) hh).side := by
  rw [CubeSystem.r_side]
  calc 3 * C.L ^ h ≤ C.L * C.L ^ h := Nat.mul_le_mul_right _ (by omega)
    _ = C.L ^ (h + 1) := by ring
    _ ≤ _ := C.pow_le_M_mul_R_mul_pow _

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

section Rims

variable (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (eMc : ℕ)

/-- **The blocks of the boundary bonds of the first sequence** (Core,
`lem:last-tests-supports`(ii)): the part of `W_h^{∼3} \ W_h^{∼2}` within the distance
`(4 M_c + 2) a_h` of the complement of `Y_h = W_h^{∼3}`. -/
def boxHalfRim : Finset (Site C.size) :=
  (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 2) ∩
    siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 3)ᶜ ((4 * C.L ^ eMc + 2) * C.L ^ P.oldOrder n)

/-- **The blocks of the boundary bonds of the second sequence** (Core,
`lem:last-tests-supports`(ii)): the part of `W_h^{∼2} \ W_h^{∼1}` within the distance
`(4 M_c + 2) a_h` of `W_h^{∼1}`. -/
def boxHoleRim : Finset (Site C.size) :=
  (ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1) ∩
    siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 1) ((4 * C.L ^ eMc + 2) * C.L ^ P.oldOrder n)

end Rims

namespace IsSmallOld

variable {ℓ} {G : GaugeGroup N}

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- `Z''_{h+1} = W_h^{∼3}` (Core, `def:reduced-regions`). -/
theorem reducedRegion_oldOrder_add_one :
    ℓ.reducedRegion P X (P.oldOrder n + 1) = ℓ.oldNbhd X (P.oldOrder n) 3 := by
  rw [reducedRegion_of_le_baseOrder (Nat.lt_add_one _) hX.isActive.oldOrder_lt_baseOrder
    hX.oldOrder_lt, Nat.add_sub_cancel]

/-- **`X` is a union of cubes of `𝗋_{h+1}`**, as it is one of cubes of `𝗋_n` (`isUnion_r`). -/
theorem isUnion_unionSites_r_oldOrder_add_one :
    (C.r (P.oldOrder n + 1) (hX.oldOrder_lt.trans_le ℓ.ord_le)).IsUnion
      ((C.pi n ℓ.ord_le).unionSites X) :=
  hX.isUnion_r.of_dvd (C.r_side_dvd_r_of_le hX.oldOrder_lt ℓ.ord_le)

/-- **`X^{∼-1} ⊂ Ω_i(X)`** for `i ≤ n` (Core, the proof of `lem:last-tests-supports`(iv)): a point
of `X^{∼-1}`, the operation of `𝗋_n`, is at the distance `M R_n a_n` from the complement of `X`. -/
theorem shrinkSites_one_subset_minimalDomain (hL : 28 ≤ C.L) {eMc M₁ : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i : ℕ} (hi : i ≤ n) :
    (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 1 ⊆
      minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) i := by
  refine Subset.trans ?_ (minimalDomain_anti hi)
  have h := CubeGrid.distGE_unionSites_shrink (C.r n ℓ.ord_le)
    ((C.r n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X)) 1
  rw [hX.isUnion_r.unionSites_inner, one_mul, CubeSystem.r_side] at h
  refine subset_minimalDomain_of_distGE (by have := C.eM_le_mT; have := ℓ.ord_le; omega)
    (h.symm.mono ((minimalDepth_le_four_mul (by omega) hM₁ n).trans ?_) Subset.rfl Subset.rfl)
  refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  calc 4 * C.L ^ eMc ≤ C.L ^ 2 * C.L ^ eMc := by gcongr; nlinarith
    _ = C.L ^ (eMc + 2) := by ring
    _ ≤ C.M := Nat.pow_le_pow_right C.L_pos heMc

end Geometry

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-! ### The sequence of the configuration of the last stage -/

section LastStage

include hX in
/-- The depth of a small and old component is at most its order (Core, `def:treated-components`). -/
theorem depth_le : P.depth ≤ n := by
  have := hX.isActive.one_le_oldOrder
  unfold OperationParams.oldOrder at this
  omega

/-- **`Ω^X_i = Ω''_i ∩ Ω_i(X)`**, `i ≤ n` (Core, `def:successive-sequences`(iii),
`lem:last-tests-supports`). -/
theorem stageLocalSeq_depth_Ω {i : ℕ} (hi : i ≤ n) :
    (hX.stageLocalSeq hL 𝔫 P.depth).Ω i = ℓ.reducedΩ P.toOperationParams X i ∩
      minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) i := by
  rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hi, stageSeq_Ω, stageΩ_depth hX.depth_le]

/-- **`Ω^X_i ⊂ Ω''_i`.** -/
theorem stageLocalSeq_depth_Ω_subset_reducedΩ (i : ℕ) :
    (hX.stageLocalSeq hL 𝔫 P.depth).Ω i ⊆ ℓ.reducedΩ P.toOperationParams X i := by
  refine (DomainSeq.localisedSeq_Ω_subset i).trans ?_
  rw [stageSeq_Ω, stageΩ_depth hX.depth_le]

/-- **`Ω^X_i ⊂ Ω_i(X)`** (Core, `lem:last-tests-supports`(i)). -/
theorem stageLocalSeq_depth_Ω_subset {i : ℕ} (hi : i ≤ n) :
    (hX.stageLocalSeq hL 𝔫 P.depth).Ω i ⊆
      minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) i := by
  rw [hX.stageLocalSeq_depth_Ω hL 𝔫 hi]
  exact inter_subset_right

/-- **`Ω^X_{h+1}` does not meet `W_h^{∼3}`** (Core, the proof of `lem:last-tests-supports`(ii)). -/
theorem disjoint_oldNbhd_stageLocalSeq_depth_Ω :
    Disjoint (ℓ.oldNbhd X (P.oldOrder n) 3)
      ((hX.stageLocalSeq hL 𝔫 P.depth).Ω (P.oldOrder n + 1)) := by
  refine disjoint_left.2 fun x hx hxΩ ↦ ?_
  have hxX := hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hx
  refine (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_add_one _) hxX).1
    (hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 _ hxΩ) ?_
  rwa [hX.reducedRegion_oldOrder_add_one]

/-- **On `W_h^{∼3}` the domains `Ω^X_i`, `i ≤ h`, are those of the label** (Core, the proof of
`lem:last-tests-supports`(ii)). -/
theorem mem_stageLocalSeq_depth_Ω_iff {i : ℕ} (hi : i ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i ↔ x ∈ ℓ.Ω i := by
  rw [hX.stageLocalSeq_depth_Ω hL 𝔫 (hi.trans hX.oldOrder_lt.le), reducedΩ_of_le_oldOrder hi,
    mem_inter, and_iff_left]
  exact minimalDomain_anti (hi.trans (Nat.le_succ _)) (hX.oldNbhd_subset_minimalDomain
    (by norm_num) hL 𝔫.M₁_le 𝔫.eMc_add_two_le le_rfl hX.oldOrder_lt le_rfl hx)

/-- **`Ω^X_{h+1}` lies deep in the complement of `W_h^{∼1}`** (Core, the proof of
`lem:last-tests-supports`(i)): at the distance `2 M R_{h+1} a_{h+1}` from `W_h^{∼1}`, more than
`ρ_h + 27 M_c a_h`; the hypothesis of the cut sequences (`DomainSeq.cutSeq`). -/
theorem distGE_compl_compl_oldNbhd_stageLocalSeq_depth_Ω :
    DistGE (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n) +
        (27 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n + 1))
      (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜᶜ
      ((hX.stageLocalSeq hL 𝔫 P.depth).Ω (P.oldOrder n + 1)) := by
  rw [compl_compl]
  refine (distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 1 2).mono
    ((C.minimalDepthBound_add_le hL 𝔫.eMc_add_two_le _).trans (Nat.le_mul_of_pos_left _ two_pos))
    Subset.rfl fun x hx ↦ mem_compl.2 fun hx' ↦ ?_
  exact disjoint_left.1 (hX.disjoint_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫) hx' hx

end LastStage

/-! ### (i) The two sequences and their supports -/

/-- **The sequence `{Ω^Y_i}` of the complement of the old region** (Core, `eq:hole-sequence`,
`lem:last-tests-supports`(i)): the sequence `{Ω^X_i}` of the last stage made minimal, up to the
order `h`, on the complement `Y'` of `W_h^{∼1}` (`DomainSeq.cutSeq`); a sequence of domains with the
block size `M_c` and the separation `27`. -/
noncomputable def boxHoleSeq : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27 :=
  (hX.stageLocalSeq hL 𝔫 P.depth).cutSeq 𝔫.cubeTest.M₁ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ ∅
    (P.oldOrder n) le_rfl 𝔫.M₁_le le_rfl ((P.oldOrder_le n).trans ℓ.ord_le)
    (hX.distGE_compl_compl_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫)

/-- Above the order `h` the domains `Ω^Y_i` are the domains `Ω^X_i`. -/
theorem boxHoleSeq_Ω_of_gt {i : ℕ} (hi : P.oldOrder n < i) :
    (hX.boxHoleSeq hL 𝔫).Ω i = (hX.stageLocalSeq hL 𝔫 P.depth).Ω i :=
  cutΩ_of_gt hi

/-- **`Ω^Y_i ⊂ Ω^X_i`** (Core, `lem:last-tests-supports`(i)). -/
theorem boxHoleSeq_Ω_subset (i : ℕ) :
    (hX.boxHoleSeq hL 𝔫).Ω i ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i :=
  cutΩ_subset i

/-- **`Ω^Y_i = Ω^X_i ∩ Ω_{min(i,h)}(Y')`** (Core, `eq:hole-sequence`). -/
theorem boxHoleSeq_Ω (i : ℕ) :
    (hX.boxHoleSeq hL 𝔫).Ω i = (hX.stageLocalSeq hL 𝔫 P.depth).Ω i ∩
      minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ
        (min i (P.oldOrder n)) := by
  rcases le_or_gt i (P.oldOrder n) with hi | hi
  · rw [min_eq_left hi]
    refine (cutΩ_of_le hi).trans (congrArg _ ?_)
    obtain _ | i := i
    · simp
    · rw [minimalDomain_empty (Nat.succ_pos i), union_empty]
  · rw [min_eq_right hi.le, hX.boxHoleSeq_Ω_of_gt hL 𝔫 hi, eq_comm, inter_eq_left]
    refine (DomainSeq.Ω_anti _ hi).trans (subset_minimalDomain_of_distGE_two_mul 𝔫.M₁_le
      (add_le_add 𝔫.cubeTest.heMc ((P.oldOrder_le n).trans ℓ.ord_le))
      ((hX.distGE_compl_compl_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫).mono ?_ Subset.rfl Subset.rfl))
    exact Nat.le_add_right _ _

/-- **`Ω^h_i ⊂ Ω^X_i`** (Core, `lem:last-tests-supports`(i)). -/
theorem boxHalfSeq_Ω_subset (i : ℕ) :
    (ℓ.boxHalfSeq P X 𝔫).Ω i ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i := by
  obtain _ | i := i
  · rw [DomainSeq.Ω_zero, DomainSeq.Ω_zero]
  rcases le_or_gt (i + 1) (P.oldOrder n) with hi | hi
  · intro x hx
    have hx₃ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
      rw [boxHalfSeq, DomainSeq.localisedSeq_Ω_of_le hi] at hx
      exact minimalDomain_subset (Nat.succ_pos i) (mem_inter.1 hx).2
    exact (hX.mem_stageLocalSeq_depth_Ω_iff hL 𝔫 hi hx₃).2 (DomainSeq.localisedSeq_Ω_subset _ hx)
  · rw [boxHalfSeq, DomainSeq.localisedSeq_Ω_of_lt hi]
    exact empty_subset _

section Supports

variable {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} (hM₁ : 0 < 𝔫.cubeTest.M₁)
  (he₁ : eM₁ ≤ C.eM) (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ 𝔫.cubeTest.eMc)

include hX in
/-- A neighbourhood `W_h^{∼k}` is a union of cubes of every grid of side at most `M`. -/
theorem isUnion_grid_oldNbhd_oldOrder {e : ℕ} (he : e ≤ C.eM) {hg : e ≤ C.mT + C.k} (k : ℕ) :
    (C.grid e hg).IsUnion (ℓ.oldNbhd X (P.oldOrder n) k) :=
  (isUnion_oldNbhd hX.oldOrder_lt k).of_dvd (Scales.grid_side_dvd _ _ (by omega))

/-- **`Y_h` is a support of the first sequence** (Core, `lem:last-tests-supports`(i)), for `M₁ ≥ 1`
and `R₂ M₁ ≤ M_c`. -/
noncomputable def boxHalfSupport : (ℓ.boxHalfSeq P X 𝔫).Support eM₁ heM₁ R₂ :=
  DomainSeq.localisedSeqSupport (hX.isUnion_grid_oldNbhd_oldOrder he₁ 3)
    (hg := by have := 𝔫.eMc_add_two_le; have := C.eM_le_mT; omega)
    (fun _ ↦ hX.isUnion_grid_oldNbhd_oldOrder (by have := 𝔫.eMc_add_two_le; omega) 3) hM₁ hR₂

@[simp]
theorem boxHalfSupport_sites :
    (hX.boxHalfSupport 𝔫 (heM₁ := heM₁) hM₁ he₁ hR₂).sites = ℓ.oldNbhd X (P.oldOrder n) 3 :=
  rfl

/-- **`Y = X ∩ Y'` is a support of the second sequence** (Core, `lem:last-tests-supports`(i)), for
`M₁ ≥ 1` and `R₂ M₁ ≤ M_c`: `X` is a support of `{Ω^X_i}` and `Y'` one of its minimal sequence. -/
noncomputable def boxHoleSupport : (hX.boxHoleSeq hL 𝔫).Support eM₁ heM₁ R₂ :=
  have h₁ : eM₁ ≤ C.eM + C.eR (P.oldOrder n + 1) + (P.oldOrder n + 1) := by omega
  have h₂ : 𝔫.cubeTest.eMc + 1 ≤ C.eM := by have := 𝔫.eMc_add_two_le; omega
  have hr := hX.isUnion_unionSites_r_oldOrder_add_one
  ((DomainSeq.localisedSeqSupport (D := hX.stageSeq hL P.depth) (heMc := 𝔫.cubeTest.heMc)
      (heMc_le := 𝔫.eMc_le_eM) (hR := le_rfl) (hp := ℓ.ord_le)
      (hr.of_dvd (Scales.grid_side_dvd _ _ h₁)) (hg := by have := C.eM_le_mT; omega)
      (fun _ ↦ hr.of_dvd (Scales.grid_side_dvd _ _ (by omega))) hM₁ hR₂).ofΩOneSubset
        (hX.boxHoleSeq_Ω_subset hL 𝔫 1)).inter
    ((minimalSeqSupport (heMc := 𝔫.cubeTest.heMc) (hn := (P.oldOrder_le n).trans ℓ.ord_le)
      (hX.isUnion_grid_oldNbhd_oldOrder he₁ 1).compl (hg := by have := C.eM_le_mT; omega)
      (fun _ ↦ (hX.isUnion_grid_oldNbhd_oldOrder h₂ 1).compl) hM₁ hR₂).ofΩOneSubset (by
        rw [hX.boxHoleSeq_Ω hL 𝔫, min_eq_left hX.isActive.one_le_oldOrder,
          minimalSeq_Ω, minimalΩ_of_le hX.isActive.one_le_oldOrder]
        exact inter_subset_right))

@[simp]
theorem boxHoleSupport_sites :
    (hX.boxHoleSupport hL 𝔫 (heM₁ := heM₁) hM₁ he₁ hR₂).sites =
      (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ :=
  rfl

end Supports

/-! ### (ii) The boundary bonds -/

section Bonds

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- The depth `t_h + 2 a_h` of the blocks of the boundary bonds is at most `(4 M_c + 2) a_h`. -/
theorem minimalDepth_add_le (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (h : ℕ) :
    minimalDepth C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ h + 2 * C.L ^ h ≤
      (4 * C.L ^ 𝔫.cubeTest.eMc + 2) * C.L ^ h := by
  rw [add_mul]
  exact Nat.add_le_add_right (minimalDepth_le_four_mul (by omega) 𝔫.M₁_le h) _

/-- **The bonds of the layers of the first sequence** (Core, `lem:last-tests-supports`(ii)): a bond
of a layer of `{Ω^h_i}` with both ends in `Y_h = W_h^{∼3}` is a bond of the layer of the same scale
of `{Ω^X_i}` or a boundary bond, with its blocks `B^h(c')` in `boxHalfRim`. -/
theorem mem_layerBonds_or_isBoundaryBond_boxHalfSeq
    (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3)) :
    b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∨
      C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
        (ℓ.boxHalfRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b := by
  have hn := hX.oldOrder_lt
  have hdis := disjoint_left.1 (hX.disjoint_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫)
  have h := DomainSeq.mem_layerBonds_or_isBoundaryBond (D := hX.stageLocalSeq hL 𝔫 P.depth)
    (eMc := 𝔫.cubeTest.eMc) (M₁ := 𝔫.cubeTest.M₁) (A := ℓ.oldNbhd X (P.oldOrder n) 3)
    ((P.oldOrder_le n).trans ℓ.ord_le) 𝔫.cubeTest.heMc
    ((C.cells_side_dvd_cells _ (hn.trans_le ℓ.ord_le) (Nat.le_succ _)).trans (C.cells_side_dvd_r _))
    (CubeSystem.three_mul_pow_le_r_side hL _) (isUnion_oldNbhd hn 3)
    (fun j hj x hx ↦ ⟨fun h ↦ absurd h (by
        rw [boxHalfSeq, DomainSeq.localisedSeq_Ω_of_lt hj]; exact notMem_empty x),
      fun h ↦ absurd (DomainSeq.Ω_anti _ hj h) (hdis hx)⟩)
    (fun x _ hx ↦ hX.boxHalfSeq_Ω_subset hL 𝔫 _ hx)
    (fun j hj x hx ↦ ⟨fun h ↦ hX.boxHalfSeq_Ω_subset hL 𝔫 _ h, fun h ↦ ?_⟩) hb hbY
  · refine h.imp_right fun h ↦ h.mono fun x hx ↦ ?_
    obtain ⟨hx₃, hx'⟩ := mem_inter.1 hx
    have hx' := siteNbhd_mono Subset.rfl (minimalDepth_add_le hL 𝔫 _) hx'
    refine mem_inter.2 ⟨mem_sdiff.2 ⟨hx₃, fun hx₂ ↦ ?_⟩, hx'⟩
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx'
    have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hn 2 1 x hx₂ w hw
    have h₂ := C.two_mul_four_mul_add_le hL 𝔫.eMc_add_two_le (hn.trans_le ℓ.ord_le)
    have h₃ := pow_pos C.L_pos (P.oldOrder n)
    have h₆ := C.four_mul_add_mul 𝔫.cubeTest.eMc (P.oldOrder n)
    omega
  · rw [boxHalfSeq, DomainSeq.localisedSeq_Ω_of_le hj]
    refine mem_inter.2 ⟨?_, minimalDomain_anti hj hx⟩
    exact (hX.mem_stageLocalSeq_depth_Ω_iff hL 𝔫 hj
      (minimalDomain_subset hX.isActive.one_le_oldOrder hx)).1 h

/-- **The bonds of the layers of the second sequence** (Core, `lem:last-tests-supports`(ii)): a bond
of a layer of `{Ω^Y_i}` with both ends in `Y = X ∩ Y'` is a bond of the layer of the same scale of
`{Ω^X_i}` or a boundary bond, with its blocks `B^h(c')` in `boxHoleRim`. -/
theorem mem_layerBonds_or_isBoundaryBond_boxHoleSeq
    (hb : b ∈ (hX.boxHoleSeq hL 𝔫).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi
      ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)) :
    b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∨
      C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
        (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b := by
  have hn := hX.oldOrder_lt
  have h := DomainSeq.mem_layerBonds_or_isBoundaryBond (D := hX.stageLocalSeq hL 𝔫 P.depth)
    (eMc := 𝔫.cubeTest.eMc) (M₁ := 𝔫.cubeTest.M₁) (A := (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
    ((P.oldOrder_le n).trans ℓ.ord_le) 𝔫.cubeTest.heMc
    ((C.cells_side_dvd_cells _ (hn.trans_le ℓ.ord_le) (Nat.le_succ _)).trans (C.cells_side_dvd_r _))
    (CubeSystem.three_mul_pow_le_r_side hL _)
    (hX.isUnion_unionSites_r_oldOrder_add_one.inter (isUnion_oldNbhd hn 1).compl)
    (fun j hj x _ ↦ by rw [hX.boxHoleSeq_Ω_of_gt hL 𝔫 hj])
    (fun x _ hx ↦ hX.boxHoleSeq_Ω_subset hL 𝔫 _ hx)
    (fun j hj x hx ↦ by
      rw [hX.boxHoleSeq_Ω hL 𝔫, min_eq_left hj, mem_inter,
        and_iff_left (minimalDomain_anti hj hx)]) hb hbY
  refine h.imp_right fun h ↦ h.mono fun x hx ↦ ?_
  obtain ⟨hxY, hx'⟩ := mem_inter.1 hx
  rw [compl_compl] at hx'
  have hx' := siteNbhd_mono Subset.rfl (minimalDepth_add_le hL 𝔫 _) hx'
  refine mem_inter.2 ⟨mem_sdiff.2 ⟨by_contra fun hx₂ ↦ ?_, mem_compl.1 (mem_inter.1 hxY).2⟩, hx'⟩
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx'
  have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hn 1 1 w hw x (mem_compl.2 hx₂)
  have h₂ := C.two_mul_four_mul_add_le hL 𝔫.eMc_add_two_le (hn.trans_le ℓ.ord_le)
  have h₃ := pow_pos C.L_pos (P.oldOrder n)
  rw [dinf_comm] at h₁
  have h₆ := C.four_mul_add_mul 𝔫.cubeTest.eMc (P.oldOrder n)
  omega

end Bonds

/-! ### (iii) The distance from the boundary bonds -/

section Distance

variable {x y : Site C.size}

include hX hL in
/-- **The weighted distance from `W_h^{∼2}` to the boundary bonds of the first sequence is at least
`½ M R_h`** (Core, `lem:last-tests-supports`(iii)); the ends of these bonds lie in `boxHalfRim`
(`Scales.IsBoundaryBond.mem_bondsWithin`). -/
theorem le_siteDist_boxHalfSeq (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 2)
    (hy : y ∈ ℓ.boxHalfRim P.toOperationParams X 𝔫.cubeTest.eMc) :
    (C.M * C.R (P.oldOrder n) : ℝ) / 2 ≤ (ℓ.boxHalfSeq P X 𝔫).siteDist x y := by
  refine le_trans ?_ (DomainSeq.dinf_div_pow_le_siteDist _ (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫) x y)
  have hn := hX.oldOrder_lt
  obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
  have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hn 2 1 x hx w hw
  have h₂ := C.two_mul_four_mul_add_le hL 𝔫.eMc_add_two_le (hn.trans_le ℓ.ord_le)
  have h₃ := dinf_triangle x y w
  have h₄ := pow_pos C.L_pos (P.oldOrder n)
  have h₆ := C.four_mul_add_mul 𝔫.cubeTest.eMc (P.oldOrder n)
  have h₅ : C.M * C.R (P.oldOrder n) * C.L ^ P.oldOrder n ≤ 2 * dinf x y := by omega
  have h₅' : (C.M * C.R (P.oldOrder n) : ℝ) * (C.L : ℝ) ^ P.oldOrder n ≤ 2 * dinf x y := by
    exact_mod_cast h₅
  rw [le_div_iff₀ (by exact_mod_cast h₄)]
  linarith

/-- **The weighted distance to the boundary bonds of the second sequence is at least `½ M R_h`**
from every point outside of `W_h^{∼2}` or within the distance `a_h` of its complement (Core,
`lem:last-tests-supports`(iii)); the ends of these bonds lie in `boxHoleRim`.  A path from such a
point leaves the ball of the radius `M R_{h+1} a_{h+1} - (4 M_c + 3) a_h` about the end of the bond,
and this ball lies in `W_h^{∼2}`, which `Ω^Y_{h+1}` does not meet. -/
theorem le_siteDist_boxHoleSeq
    (hx : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ (C.L ^ P.oldOrder n))
    (hy : y ∈ ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) :
    (C.M * C.R (P.oldOrder n) : ℝ) / 2 ≤ (hX.boxHoleSeq hL 𝔫).siteDist x y := by
  have hn := hX.oldOrder_lt
  obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
  obtain ⟨v, hv, hxv⟩ := mem_siteNbhd.1 hx
  have h₂ := C.two_mul_four_mul_add_le hL 𝔫.eMc_add_two_le (hn.trans_le ℓ.ord_le)
  have h₄ := pow_pos C.L_pos (P.oldOrder n)
  have h₆ := C.four_mul_add_mul 𝔫.cubeTest.eMc (P.oldOrder n)
  have hfar : ∀ z ∈ (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ, C.M * C.R (P.oldOrder n + 1) *
      C.L ^ (P.oldOrder n + 1) < (4 * C.L ^ 𝔫.cubeTest.eMc + 2) * C.L ^ P.oldOrder n + dinf y z :=
    fun z hz ↦ by
      have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hn 1 1 w hw z hz
      have h₃ := dinf_triangle w y z
      rw [dinf_comm w y] at h₃
      omega
  set r := C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) -
    (4 * C.L ^ 𝔫.cubeTest.eMc + 3) * C.L ^ P.oldOrder n with hr
  refine le_trans ?_ ((hX.boxHoleSeq hL 𝔫).div_pow_le_siteDist_of_ball (m := P.oldOrder n) (r := r)
    (fun z hz hzΩ ↦ ?_) ?_)
  · have h₅ : C.M * C.R (P.oldOrder n) * C.L ^ P.oldOrder n ≤ 2 * r := by omega
    have h₅' : (C.M * C.R (P.oldOrder n) : ℝ) * (C.L : ℝ) ^ P.oldOrder n ≤ 2 * r := by
      exact_mod_cast h₅
    rw [le_div_iff₀ (by exact_mod_cast h₄)]
    linarith
  · refine disjoint_left.1 (hX.disjoint_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫)
      (oldNbhd_mono (k := 2) (by norm_num) (by_contra fun h ↦ ?_))
      (hX.boxHoleSeq_Ω_subset hL 𝔫 _ hzΩ)
    have := hfar z (mem_compl.2 h)
    omega
  · have h₁ := hfar v hv
    have h₃ := dinf_triangle y x v
    rw [dinf_comm y x] at h₃
    omega

end Distance

/-! ### (iv) The domains away from the boundary -/

/-- **Away from `W_h^{∼1}` the second sequence is the old sequence `Ω''_i`** (Core,
`lem:last-tests-supports`(iv)): a point of `X^{∼-1}`, the operation of `𝗋_n`, which lies outside of
`W_h^{∼2}` or within the distance `a_h` of its complement, lies in `Ω^Y_i` if and only if it lies in
`Ω''_i`, for `i ≤ n`.  The statement for the first sequence is
`mem_boxHalfSeq_Ω_iff_mem_reducedΩ`. -/
theorem mem_boxHoleSeq_Ω_iff_mem_reducedΩ {i : ℕ} (hi : i ≤ n) {x : Site C.size}
    (hxX : x ∈ (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 1)
    (hx : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)ᶜ (C.L ^ P.oldOrder n)) :
    x ∈ (hX.boxHoleSeq hL 𝔫).Ω i ↔ x ∈ ℓ.reducedΩ P.toOperationParams X i := by
  have hn := hX.oldOrder_lt
  rw [hX.boxHoleSeq_Ω hL 𝔫, hX.stageLocalSeq_depth_Ω hL 𝔫 hi, inter_assoc, mem_inter, and_iff_left]
  refine mem_inter.2 ⟨hX.shrinkSites_one_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hi hxX,
    minimalDomain_anti (min_le_right i (P.oldOrder n)) (mem_minimalDomain_of_distGE
      (add_le_add 𝔫.cubeTest.heMc ((P.oldOrder_le n).trans ℓ.ord_le)) ?_)⟩
  rw [compl_compl]
  intro w hw z hz
  rw [mem_singleton.1 hz]
  obtain ⟨v, hv, hxv⟩ := mem_siteNbhd.1 hx
  have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hn 1 1 w hw v hv
  have h₂ := C.two_mul_four_mul_add_le hL 𝔫.eMc_add_two_le (hn.trans_le ℓ.ord_le)
  have h₃ := dinf_triangle w x v
  have h₄ := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔫.M₁_le (P.oldOrder n)
  have h₅ := pow_pos C.L_pos (P.oldOrder n)
  have h₆ := C.four_mul_add_mul 𝔫.cubeTest.eMc (P.oldOrder n)
  omega

end IsSmallOld

end Label

end CoreLean.WilsonLoop
