module

public import CoreLean.WilsonLoop.Core.LocalisedSequenceCollar
public import CoreLean.WilsonLoop.Core.StageDeviation

/-!
# The region `𝖸_X` of a stage and its sequence — `prop:preparatory-tests`(v)

The test (v) of the Core's `prop:preparatory-tests` (`Continuum Limit Drafts/BALABAN_CORE.tex`)
reads, at the bonds which meet `Ω_{j+1}`, the localised minimiser `U_{𝖸_X}` of the region
`𝖸_X = W_j^{∼10} \ (Z_j ∩ X)`, `j = h + m`.  Its sequence is that of the label localised to `𝖸_X`,
and its data are `V_{j+1}` in `Ω_{j+1}` and `V_j` elsewhere.  This file compares them with the
localised sequence and the data of the stage `m`, on `X`.

## Main definitions

* `Label.stageBoundarySeq`, `Label.stageBoundaryData`: the sequence and the data of `U_{𝖸_X}`.

## Main statements

* `subset_minimalDomain_of_distGE_sdiff`: the domains of the minimal sequences of two sets agree
  far from the difference of the sets.
* `Label.IsSmallOld.stageBoundaryRegion_subset_Ω`, `.isUnion_stageBoundaryRegion`,
  `.distGE_compl_stageBoundaryRegion`: `𝖸_X ⊂ Ω_j`, a union of cubes of `π_j`, contains the points
  near `W_j^{∼9} \ W_j^{∼1}`.
* `Label.IsSmallOld.stageBoundaryData_eq_stageLocalData`: the data of `U_{𝖸_X}` are those of the
  stage at the bonds of the layers of both sequences.
* `Label.IsSmallOld.mem_layerBonds_stageLocalSeq_of_notMem_collarBonds`: the bonds of the layers of
  the sequence of `𝖸_X` far from the complement of `𝖸_X` are bonds of the layers of the stage.
* `Label.IsSmallOld.mem_Ω_succ_iff_of_mem_layerBonds`: a bond of a layer of the sequence of `𝖸_X`
  which is not one of the stage has both ends in `Ω_{j+1}` or none, and none for `j + 1 = n`.

## References

* Core, `prop:preparatory-tests`(v) and its proof ("the bonds which meet `Ω_{j+1}`"),
  `def:minimal-sequence`, `def:localised-sequence`, `def:boundary-field`, `eq:old-component`,
  `lem:preparatory-geometry`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes

/-! ### The minimal sequences of two sets -/

/-- **The deep cubes of two sets agree far from their difference**: a set `A` in the cubes of `P` at
the distance `d` from `Pᶜ`, which is at the distance `D ≥ d + s - 1`, `s` the side, from `P \ Q`,
lies in the cubes of `Q` at the distance `d` from `Qᶜ`.  For `P` the torus this is
`CubeGrid.subset_deep_of_distGE`. -/
theorem CubeGrid.subset_deep_of_distGE_sdiff {n : ℕ} [NeZero n] {g : CubeGrid n}
    {P Q A : Finset (Site n)} {d D : ℕ} (hd : d + g.side ≤ D + 1) (hD : 0 < D)
    (hA : A ⊆ g.deep P d) (h : DistGE D (P \ Q) A) : A ⊆ g.deep Q d := by
  intro x hx
  have hs := g.side_pos
  obtain ⟨h₁, h₂⟩ := mem_deepCubes.1 (mem_unionSites.1 (hA hx))
  refine mem_unionSites.2 (mem_deepCubes.2 ⟨fun y hy ↦ ?_, fun w hw y hy ↦ ?_⟩)
  · by_contra hyQ
    have := h y (mem_sdiff.2 ⟨h₁ hy, hyQ⟩) x hx
    have := dinf_le_side_sub_one_of_mem_sites hy (mem_sites_cubeOf x)
    omega
  · by_cases hwP : w ∈ P
    · have := h w (mem_sdiff.2 ⟨hwP, mem_compl.1 hw⟩) x hx
      have := dinf_le_side_sub_one_of_mem_sites hy (mem_sites_cubeOf x)
      have := dinf_triangle w y x
      omega
    · exact h₂ w (mem_compl.2 hwP) y hy

/-- **The domains of the minimal sequences of two sets agree far from the difference of the sets**
(Core, `def:minimal-sequence`): a set in `Ω_m(X)` at the distance `t_m` (`minimalDepth`) from
`X \ Y` lies in `Ω_m(Y)`.  For `X` the torus this is `subset_minimalDomain_of_distGE`. -/
theorem subset_minimalDomain_of_distGE_sdiff {S : Scales} {eMc M₁ m : ℕ}
    {X Y A : Finset (Site S.size)} (hA : A ⊆ minimalDomain S eMc M₁ X m)
    (h : DistGE (minimalDepth S eMc M₁ m) (X \ Y) A) : A ⊆ minimalDomain S eMc M₁ Y m := by
  induction m generalizing A with
  | zero => exact subset_univ _
  | succ m ih =>
    by_cases hfit : eMc + (m + 1) ≤ S.mT + S.k
    swap
    · rw [minimalDomain_of_lt (Nat.succ_pos m) (not_le.1 hfit)] at hA
      exact hA.trans (empty_subset _)
    obtain _ | m := m
    · have hpos := pow_pos S.L_pos (eMc + 1)
      rw [minimalDomain_one hfit] at hA ⊢
      exact CubeGrid.subset_deep_of_distGE_sdiff (by rw [Scales.grid_side, minimalDepth_one]; omega)
        (by rw [minimalDepth_one]; omega) hA h
    · have hpos := pow_pos S.L_pos (eMc + (m + 2))
      rw [minimalDomain_add_two hfit] at hA ⊢
      refine CubeGrid.subset_deep_of_distGE_sdiff
        (D := 27 * S.L ^ eMc * S.L ^ (m + 1) + S.L ^ (eMc + (m + 2)))
        (by rw [Scales.grid_side]; omega) (by omega) hA fun w hw x hx ↦ ?_
      obtain ⟨hw₁, hw₂⟩ := mem_sdiff.1 hw
      by_contra hlt
      refine hw₂ (ih (singleton_subset_iff.2 hw₁) (fun v hv y hy ↦ ?_)
        (mem_singleton_self w))
      obtain rfl := mem_singleton.1 hy
      have := h v hv x hx
      rw [minimalDepth_add_two] at this
      have := dinf_triangle v y x
      omega

/-! ### Two conditions on the block sizes -/

namespace StageNumbers

variable {C : CubeSystem} {N : ℕ} {G : GaugeGroup N} (𝔫 : StageNumbers C G)

/-- `20 M_c a_j ≤ M R_j a_j`, as `M ≥ L² M_c`. -/
theorem twenty_mul_pow_le_M_mul_R (hL : 28 ≤ C.L) (j : ℕ) :
    20 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ j ≤ C.M * C.R j * C.L ^ j := by
  refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  calc 20 * C.L ^ 𝔫.cubeTest.eMc ≤ C.L ^ 2 * C.L ^ 𝔫.cubeTest.eMc :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = C.L ^ (𝔫.cubeTest.eMc + 2) := by ring
    _ ≤ C.M := Nat.pow_le_pow_right C.L_pos 𝔫.eMc_add_two_le

/-- The points at the distance `20 M_c a_l` from the complement of a set lie in the domains of the
indices `i ≤ l` of its minimal sequence. -/
theorem mem_minimalDomain_of_distGE {i l : ℕ} (hil : i ≤ l) (hl : l ≤ C.k)
    {Y : Finset (Site C.size)} {x : Site C.size}
    (h : DistGE (20 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ l) Yᶜ {x}) :
    x ∈ minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ Y i := by
  have := 𝔫.eMc_add_two_le
  have := C.eM_le_mT
  exact WilsonLoop.mem_minimalDomain_of_distGE (by omega) (h.mono
    ((minimalDepth_le_twenty_mul (S := C.toScales) 𝔫.M₁_le i).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hil))) subset_rfl subset_rfl)

end StageNumbers

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The region `𝖸_X` -/

namespace IsSmallOld

section Region

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {j : ℕ}

include hX in
/-- `𝖸_X ⊂ X`. -/
theorem stageBoundaryRegion_subset_unionSites (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    ℓ.stageBoundaryRegion X j ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  sdiff_subset.trans (hX.oldNbhd_subset_unionSites hj hjn le_rfl)

include hX in
/-- `𝖸_X ⊂ Ω_j`, as `Ω_jᶜ ⊂ Z_j` (Core, the proof of `prop:preparatory-tests`(v)). -/
theorem stageBoundaryRegion_subset_Ω (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    ℓ.stageBoundaryRegion X j ⊆ ℓ.Ω j := by
  intro x hx
  by_contra h
  exact (mem_sdiff.1 hx).2 (mem_inter.2 ⟨ℓ.compl_Ω_subset_Z j (mem_compl.2 h),
    hX.stageBoundaryRegion_subset_unionSites hj hjn hx⟩)

include hX in
/-- The points of `𝖸_X` outside `Ω_{j+1}` lie in `W_j^{∼8}` (`eq:old-component`). -/
theorem stageBoundaryRegion_sdiff_Ω_subset (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    ℓ.stageBoundaryRegion X j \ ℓ.Ω (j + 1) ⊆ ℓ.oldNbhd X j 8 := by
  rw [← hX.sdiff_Ω j hj hjn]
  exact sdiff_subset_sdiff (hX.stageBoundaryRegion_subset_unionSites hj hjn) subset_rfl

omit hX in
/-- `𝖸_X` is a union of cubes of `π_j`. -/
theorem isUnion_stageBoundaryRegion (hjn : j < n) :
    (C.pi j (hjn.trans_le ℓ.ord_le).le).IsUnion (ℓ.stageBoundaryRegion X j) :=
  ((isUnion_oldNbhd hjn 10).of_dvd (C.pi_side_dvd_r_succ (hjn.trans_le ℓ.ord_le))).sdiff
    ((ℓ.isUnion_Z hjn.le).inter
      ((CubeGrid.isUnion_unionSites X).of_dvd (C.pi_side_dvd_pi_of_le hjn.le ℓ.ord_le)))

omit hX in
/-- **The set `W_j^{∼9} \ W_j^{∼1}` is at the distance `M R_{j+1} a_{j+1}` from the complement of
`𝖸_X`** (Core, the proof of `prop:preparatory-tests`(v)), as `Z_j ∩ X ⊂ W_j`. -/
theorem distGE_compl_stageBoundaryRegion (hjn : j < n) :
    DistGE (C.M * C.R (j + 1) * C.L ^ (j + 1)) (ℓ.stageBoundaryRegion X j)ᶜ
      (ℓ.oldNbhd X j 9 \ ℓ.oldNbhd X j 1) := by
  intro y hy x hx
  obtain ⟨hx₁, hx₂⟩ := mem_sdiff.1 hx
  by_cases hy' : y ∈ ℓ.oldNbhd X j 10
  · have h₀ : y ∈ ℓ.oldNbhd X j 0 := inter_Z_subset_oldNbhd hjn 0 (by
      by_contra h
      exact mem_compl.1 hy (mem_sdiff.2 ⟨hy', h⟩))
    simpa using distGE_oldNbhd hjn 0 1 y h₀ x (mem_compl.2 hx₂)
  · have := distGE_oldNbhd hjn 9 1 x hx₁ y (mem_compl.2 hy')
    rwa [one_mul, dinf_comm] at this

end Region

end IsSmallOld

/-! ### The sequence and the data of `U_{𝖸_X}` -/

variable {N : ℕ} {G : GaugeGroup N}

section Data

variable (ℓ) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (j : ℕ) (hj : j < n)

/-- **The sequence of `U_{𝖸_X}`** (Core, `prop:preparatory-tests`(v)): the sequence of the label
localised to `𝖸_X`, of the order `j + 1`. -/
abbrev stageBoundarySeq :
    DomainSeq C.toScales 𝔫.toBoundaryNumbers.eMc 𝔫.toBoundaryNumbers.heMc 27 :=
  ℓ.toDomainSeq.boundarySeq 𝔫.toBoundaryNumbers (ℓ.stageBoundaryRegion X j) j
    (hj.trans_le ℓ.ord_le)

/-- **The data of `U_{𝖸_X}`** (Core, `prop:preparatory-tests`(v)): the field `V_{j+1}` in `Ω_{j+1}`
and `V_j` elsewhere (`DomainSeq.boundaryData`). -/
abbrev stageBoundaryData [CompactSpace G.carrier] (V : Data G C.toScales) : Data G C.toScales :=
  ℓ.toDomainSeq.boundaryData 𝔫.toBoundaryNumbers j (hj.trans_le ℓ.ord_le) (V (j + 1)) (V j)

end Data

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ} (hm : P.oldOrder n + m < n)

include hX hm in
/-- **On `𝖸_X` the label and the `m`-th sequence have the same domains** of the indices `i ≤ j + 1`,
`j = h + m` (Core, the proof of `prop:preparatory-tests`(v)). -/
theorem mem_stageΩ_iff_of_mem_stageBoundaryRegion {x : Site C.size}
    (hx : x ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m)) {i : ℕ}
    (hi : i ≤ P.oldOrder n + m + 1) : x ∈ ℓ.stageΩ P X m i ↔ x ∈ ℓ.Ω i := by
  rcases hi.lt_or_eq with hi | rfl
  · have h := ℓ.toDomainSeq.Ω_anti (Nat.le_of_lt_succ hi)
      (hX.stageBoundaryRegion_subset_Ω (Nat.le_add_right _ _) hm hx)
    rw [stageΩ_of_le (Nat.le_of_lt_succ hi)]
    exact iff_of_true (hX.Ω_subset_reducedΩ i h) h
  · rw [stageΩ_of_gt (Nat.lt_succ_self _)]

include hX hm in
/-- The points of `𝖸_X` lie in no domain of the `m`-th sequence of an index above `j + 1`. -/
theorem le_of_mem_stageΩ_of_mem_stageBoundaryRegion {x : Site C.size}
    (hx : x ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m)) {i : ℕ} (hxi : x ∈ ℓ.stageΩ P X m i) :
    i ≤ P.oldOrder n + m + 1 := by
  by_contra! hi
  rw [stageΩ_of_gt (by omega)] at hxi
  exact hX.notMem_Ω_of_mem_oldNbhd (Nat.le_add_right _ _) hm (mem_sdiff.1 hx).1
    (ℓ.toDomainSeq.Ω_anti hi hxi)

/-- The domains of the index `i ≤ n` of the localised `m`-th sequence. -/
theorem mem_stageLocalSeq_Ω {x : Site C.size} {i : ℕ} (hi : i ≤ n) :
    x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω i ↔ x ∈ ℓ.stageΩ P X m i ∧
      x ∈ minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
        ((C.pi n ℓ.ord_le).unionSites X) i := by
  rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hi, mem_inter]
  rfl

/-- The domains of the index `i ≤ j + 1` of the sequence of `𝖸_X`. -/
theorem mem_stageBoundarySeq_Ω {j : ℕ} {hj : j < n} {x : Site C.size} {i : ℕ} (hi : i ≤ j + 1) :
    x ∈ (ℓ.stageBoundarySeq X 𝔫 j hj).Ω i ↔ x ∈ ℓ.Ω i ∧
      x ∈ minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ (ℓ.stageBoundaryRegion X j) i := by
  rw [stageBoundarySeq, DomainSeq.boundarySeq, DomainSeq.localisedSeq_Ω_of_le hi, mem_inter]
  rfl

/-- The sequence of `𝖸_X` has the order `j + 1`. -/
theorem le_of_mem_stageBoundarySeq_Ω {j : ℕ} {hj : j < n} {x : Site C.size} {i : ℕ}
    (h : x ∈ (ℓ.stageBoundarySeq X 𝔫 j hj).Ω i) : i ≤ j + 1 := by
  by_contra! hi
  rw [stageBoundarySeq, DomainSeq.boundarySeq, DomainSeq.localisedSeq_Ω_of_lt hi] at h
  exact notMem_empty x h

include hX hm in
/-- On `𝖸_X` the domains of the sequence of `𝖸_X` lie in those of the localised `m`-th sequence. -/
theorem mem_stageLocalSeq_Ω_of_mem_stageBoundarySeq_Ω {x : Site C.size}
    (hx : x ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m)) {i : ℕ}
    (h : x ∈ (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).Ω i) :
    x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω i := by
  have hi := le_of_mem_stageBoundarySeq_Ω 𝔫 h
  obtain ⟨h, h'⟩ := (mem_stageBoundarySeq_Ω 𝔫 hi).1 h
  exact (hX.mem_stageLocalSeq_Ω hL 𝔫 (hi.trans hm)).2
    ⟨(hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm hx hi).2 h,
      minimalDomain_mono (hX.stageBoundaryRegion_subset_unionSites (Nat.le_add_right _ _) hm) _ h'⟩

include hX in
/-- The domains of the sequence of `𝖸_X` lie in those of the localised `m`-th sequence. -/
theorem stageBoundarySeq_Ω_subset (i : ℕ) :
    (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).Ω i ⊆ (hX.stageLocalSeq hL 𝔫 m).Ω i := by
  obtain _ | i := i
  · intro x hx
    refine (hX.mem_stageLocalSeq_Ω hL 𝔫 (Nat.zero_le n)).2 ⟨?_, mem_univ _⟩
    rw [stageΩ_of_le (Nat.zero_le _)]
    exact hX.Ω_subset_reducedΩ 0 (DomainSeq.localisedSeq_Ω_subset 0 hx)
  · intro x hx
    refine hX.mem_stageLocalSeq_Ω_of_mem_stageBoundarySeq_Ω hL 𝔫 hm ?_ hx
    exact minimalDomain_subset (Nat.succ_pos i)
      ((mem_stageBoundarySeq_Ω 𝔫 (le_of_mem_stageBoundarySeq_Ω 𝔫 hx)).1 hx).2

include hX hm in
/-- The part of `𝖸_X` outside `Ω_{j+1}` lies in the domain of the index `j` of the localised `m`-th
sequence. -/
theorem stageBoundaryRegion_sdiff_Ω_subset_stageLocalSeq_Ω :
    ℓ.stageBoundaryRegion X (P.oldOrder n + m) \ ℓ.Ω (P.oldOrder n + m + 1) ⊆
      (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m) := fun x hx ↦ by
  have hj := Nat.le_add_right (P.oldOrder n) m
  have hxY := (mem_sdiff.1 hx).1
  exact (hX.mem_stageLocalSeq_Ω hL 𝔫 hm.le).2
    ⟨(hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm hxY (Nat.le_succ _)).2
        (hX.stageBoundaryRegion_subset_Ω hj hm hxY),
      minimalDomain_anti (Nat.le_succ _) (hX.oldNbhd_subset_minimalDomain le_rfl hL 𝔫.M₁_le
        𝔫.eMc_add_two_le hj hm le_rfl (oldNbhd_mono (by norm_num)
          (hX.stageBoundaryRegion_sdiff_Ω_subset hj hm hx)))⟩

include hX hm in
/-- For `j + 1 < n` the part of `𝖸_X` in `Ω_{j+1}` lies in the domain of the index `j + 1` of the
localised `m`-th sequence. -/
theorem stageBoundaryRegion_inter_Ω_subset_stageLocalSeq_Ω (hjn : P.oldOrder n + m + 1 < n) :
    ℓ.stageBoundaryRegion X (P.oldOrder n + m) ∩ ℓ.Ω (P.oldOrder n + m + 1) ⊆
      (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m + 1) := fun x hx ↦ by
  have hj := Nat.le_add_right (P.oldOrder n) m
  obtain ⟨hxY, hxΩ⟩ := mem_inter.1 hx
  exact (hX.mem_stageLocalSeq_Ω hL 𝔫 hm).2
    ⟨(hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm hxY le_rfl).2 hxΩ,
      hX.oldNbhd_subset_minimalDomain (Nat.zero_le 9) hL 𝔫.M₁_le 𝔫.eMc_add_two_le (by omega) hjn
        (Nat.le_succ _) (hX.oldNbhd_subset_oldNbhd_succ hj hjn le_rfl (mem_sdiff.1 hxY).1)⟩

/-! ### The bonds of the two sequences -/

include hm in
/-- **The bonds of the layers of the sequence of `𝖸_X` far from the complement of `𝖸_X` are bonds of
the layers of the localised `m`-th sequence** (Core, the proof of `prop:preparatory-tests`(v)): a
bond of the layer `i` with both ends in `𝖸_X` and no end within `20 M_c a_{j+1}` of its complement
(`DomainSeq.collarBonds`). -/
theorem mem_layerBonds_stageLocalSeq_of_notMem_collarBonds {i : ℕ} {hi : i ≤ C.k}
    {c : Fin 4 × Site (C.cellNum i)}
    (hc : c ∈ (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).layerBonds i hi)
    (h₁ : (C.cells i hi).centre c.2 ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (h₂ : (C.cells i hi).centre (c.2 + unit _ c.1) ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (hcS : c ∉ (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).collarBonds
      (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (20 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ (P.oldOrder n + m + 1)) i hi) :
    c ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi := by
  rw [DomainSeq.mem_collarBonds, not_and, Scales.mem_bondsMeeting, not_or] at hcS
  obtain ⟨hd₁, hd₂⟩ := hcS hc
  obtain ⟨hcΩ, hc₁, hc₂⟩ := (DomainSeq.mem_layerBonds _).1 hc
  -- the ends lie in the domains of the minimal sequence of `𝖸_X`
  have hdeep {x : Site C.size} (hx : x ∉ siteNbhd (ℓ.stageBoundaryRegion X (P.oldOrder n + m))ᶜ
      (20 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ (P.oldOrder n + m + 1))) {l : ℕ}
      (hl : l ≤ P.oldOrder n + m + 1) : x ∈ minimalDomain C.toScales 𝔫.cubeTest.eMc
        𝔫.cubeTest.M₁ (ℓ.stageBoundaryRegion X (P.oldOrder n + m)) l :=
    𝔫.mem_minimalDomain_of_distGE hl (hm.trans_le ℓ.ord_le) fun y hy z hz ↦ by
      obtain rfl := mem_singleton.1 hz
      by_contra! h
      exact hx (mem_siteNbhd.2 ⟨y, hy, by rw [dinf_comm]; omega⟩)
  have hnot {x : Site C.size} (hx : x ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (hxd : x ∉ siteNbhd (ℓ.stageBoundaryRegion X (P.oldOrder n + m))ᶜ
        (20 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ (P.oldOrder n + m + 1)))
      (hx' : x ∉ (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).Ω (i + 1)) :
      x ∉ (hX.stageLocalSeq hL 𝔫 m).Ω (i + 1) := fun h ↦ by
    have hs := DomainSeq.localisedSeq_Ω_subset (i + 1) h
    have hi' := hX.le_of_mem_stageΩ_of_mem_stageBoundaryRegion hm hx hs
    exact hx' ((mem_stageBoundarySeq_Ω 𝔫 hi').2
      ⟨(hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm hx hi').1 hs, hdeep hxd hi'⟩)
  exact (DomainSeq.mem_layerBonds _).2
    ⟨hcΩ.imp (hX.mem_stageLocalSeq_Ω_of_mem_stageBoundarySeq_Ω hL 𝔫 hm h₁)
      (hX.mem_stageLocalSeq_Ω_of_mem_stageBoundarySeq_Ω hL 𝔫 hm h₂),
      hnot h₁ hd₁ hc₁, hnot h₂ hd₂ hc₂⟩

include hX hL hm in
/-- **The bonds of the sequence of `𝖸_X` which are not bonds of the stage** (Core, the proof of
`prop:preparatory-tests`(v), "the other bonds, the set `S₂`"): a bond of a layer `i` of the sequence
of `𝖸_X` with both ends in `𝖸_X`, which is not a bond of that layer of the localised `m`-th
sequence, has an index `i ≤ j`, and either both of its ends lie in `Ω_{j+1}` or none does; for
`j + 1 = n` none does.

Such a bond has an end `z` in `Ω_{i+1}(X)` outside `Ω_{i+1}(𝖸_X)`, near the complement of `𝖸_X`.
A point near `Ω_{j+1}` and near `X \ Ω_{j+1} = W_j^{∼8}` is far from this complement.  For
`j + 1 = n` the complement of `𝖸_X` in `X` is `Z_j ∩ X ⊂ W_j`, so that `z` is near `W_j`. -/
theorem mem_Ω_succ_iff_of_mem_layerBonds {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
    (hc : c ∈ (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).layerBonds i hi)
    (h₁ : (C.cells i hi).centre c.2 ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (h₂ : (C.cells i hi).centre (c.2 + unit _ c.1) ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (hcX : c ∉ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) :
    i ≤ P.oldOrder n + m ∧ ((C.cells i hi).centre c.2 ∈ ℓ.Ω (P.oldOrder n + m + 1) ↔
      (C.cells i hi).centre (c.2 + unit _ c.1) ∈ ℓ.Ω (P.oldOrder n + m + 1)) ∧
      (P.oldOrder n + m + 1 = n →
        (C.cells i hi).centre c.2 ∉ ℓ.Ω (P.oldOrder n + m + 1)) := by
  obtain ⟨hcΩ, hc₁, hc₂⟩ := (DomainSeq.mem_layerBonds _).1 hc
  have hj := Nat.le_add_right (P.oldOrder n) m
  have ha : 0 < C.L ^ (P.oldOrder n + m + 1) := pow_pos C.L_pos _
  have hMR : C.L ^ (P.oldOrder n + m + 1) ≤
      C.M * C.R (P.oldOrder n + m + 1) * C.L ^ (P.oldOrder n + m + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  have h20 := 𝔫.twenty_mul_pow_le_M_mul_R hL (P.oldOrder n + m + 1)
  -- the points near `W_j^{∼k}` lie in `W_j^{∼(k+1)}`
  have hnear (k : ℕ) {p q : Site C.size} (hp : p ∈ ℓ.oldNbhd X (P.oldOrder n + m) k)
      (hpq : dinf p q ≤ C.L ^ (P.oldOrder n + m + 1)) :
      q ∈ ℓ.oldNbhd X (P.oldOrder n + m) (k + 1) := by
    by_contra h
    have := distGE_oldNbhd hm k 1 p hp q (mem_compl.2 h)
    omega
  have h₈ {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n + m) 8) :
      x ∉ ℓ.Ω (P.oldOrder n + m + 1) := by
    rw [← hX.sdiff_Ω _ hj hm] at hx
    exact (mem_sdiff.1 hx).2
  -- the end `z` near the complement of `𝖸_X`
  have key {z : Site C.size} (hz : z ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (hz₁ : z ∈ (hX.stageLocalSeq hL 𝔫 m).Ω (i + 1))
      (hz₂ : z ∉ (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).Ω (i + 1)) :
      i ≤ P.oldOrder n + m ∧ (z ∈ ℓ.oldNbhd X (P.oldOrder n + m) 9 →
        z ∈ ℓ.oldNbhd X (P.oldOrder n + m) 1) ∧
        (P.oldOrder n + m + 1 = n → z ∈ ℓ.oldNbhd X (P.oldOrder n + m) 1) := by
    have hi' := hX.le_of_mem_stageΩ_of_mem_stageBoundaryRegion hm hz
      (DomainSeq.localisedSeq_Ω_subset _ hz₁)
    obtain ⟨hzΩ, hzX⟩ := (hX.mem_stageLocalSeq_Ω hL 𝔫 (hi'.trans hm)).1 hz₁
    have hzY := fun h ↦ hz₂ ((mem_stageBoundarySeq_Ω 𝔫 hi').2
      ⟨(hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm hz hi').1 hzΩ, h⟩)
    refine ⟨Nat.le_of_succ_le_succ hi', fun h₉ ↦ ?_, fun hn ↦ ?_⟩
    · by_contra h₁
      exact hzY (𝔫.mem_minimalDomain_of_distGE hi' (hm.trans_le ℓ.ord_le)
        ((distGE_compl_stageBoundaryRegion hm).mono h20 subset_rfl
          (singleton_subset_iff.2 (mem_sdiff.2 ⟨h₉, h₁⟩))))
    · by_contra h₁
      refine hzY (subset_minimalDomain_of_distGE_sdiff (singleton_subset_iff.2 hzX) ?_
        (mem_singleton_self z))
      intro y hy x hx
      obtain rfl := mem_singleton.1 hx
      obtain ⟨hyX, hyY⟩ := mem_sdiff.1 hy
      have hy₀ : y ∈ ℓ.oldNbhd X (P.oldOrder n + m) 0 := inter_Z_subset_oldNbhd hm 0 (by
        by_contra h
        refine hyY (mem_sdiff.2 ⟨?_, h⟩)
        rwa [hX.unionSites_eq_oldNbhd, show n - 1 = P.oldOrder n + m by omega] at hyX)
      have := distGE_oldNbhd hm 0 1 y hy₀ x (mem_compl.2 h₁)
      have hd := (minimalDepth_le_twenty_mul (S := C.toScales) 𝔫.M₁_le (i + 1)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hi'))
      omega
  -- the conclusion from one end `z` of this kind and the other end `w`
  have main {z w : Site C.size} (hz : z ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (hw : w ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (hz₁ : z ∈ (hX.stageLocalSeq hL 𝔫 m).Ω (i + 1))
      (hz₂ : z ∉ (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm).Ω (i + 1))
      (hzw : dinf z w ≤ C.L ^ i) :
      i ≤ P.oldOrder n + m ∧
        (z ∈ ℓ.Ω (P.oldOrder n + m + 1) ↔ w ∈ ℓ.Ω (P.oldOrder n + m + 1)) ∧
        (P.oldOrder n + m + 1 = n → z ∉ ℓ.Ω (P.oldOrder n + m + 1)) := by
    obtain ⟨hij, hz₉, hzn⟩ := key hz hz₁ hz₂
    have hzw' := hzw.trans (Nat.pow_le_pow_right C.L_pos (Nat.le_succ_of_le hij))
    have hsub {x : Site C.size} (hx : x ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
        (hx' : x ∉ ℓ.Ω (P.oldOrder n + m + 1)) : x ∈ ℓ.oldNbhd X (P.oldOrder n + m) 8 :=
      hX.stageBoundaryRegion_sdiff_Ω_subset hj hm (mem_sdiff.2 ⟨hx, hx'⟩)
    refine ⟨hij, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun hn ↦ h₈ (oldNbhd_mono (by norm_num) (hzn hn))⟩
    · by_contra hw'
      exact h₈ (oldNbhd_mono (by norm_num)
        (hz₉ (hnear 8 (hsub hw hw') (by rwa [dinf_comm])))) h
    · by_contra hz'
      exact h₈ (oldNbhd_mono (by norm_num)
        (hnear 1 (hz₉ (oldNbhd_mono (by norm_num) (hsub hz hz'))) hzw')) h
  have hd := (C.cells i hi).dinf_centre_add_unit_le c.2 c.1
  rw [DomainSeq.mem_layerBonds, not_and, not_and_or, not_not, not_not] at hcX
  rcases hcX (hcΩ.imp (hX.mem_stageLocalSeq_Ω_of_mem_stageBoundarySeq_Ω hL 𝔫 hm h₁)
    (hX.mem_stageLocalSeq_Ω_of_mem_stageBoundarySeq_Ω hL 𝔫 hm h₂)) with h | h
  · exact main h₁ h₂ h hc₁ hd
  · obtain ⟨hij, hiff, hn⟩ := main h₂ h₁ h hc₂ (by rwa [dinf_comm])
    exact ⟨hij, hiff.symm, fun h ↦ mt hiff.2 (hn h)⟩

include hX hm in
/-- **The data of `U_{𝖸_X}` are the data of the stage** at the bonds in `𝖸_X` of the layers of the
localised `m`-th sequence (Core, the proof of `prop:preparatory-tests`(v)): these are bonds of the
layer `j + 1` or `j` of the `m`-th sequence, with the datum `V_{j+1}` or `V_j`, or, for `j + 1 = n`,
bonds near the complement of `X`, where both data are `M^i(Q^{s*}_n V_n)`. -/
theorem stageBoundaryData_eq_stageLocalData [CompactSpace G.carrier] (V : Data G C.toScales)
    {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
    (h₁ : (C.cells i hi).centre c.2 ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (h₂ : (C.cells i hi).centre (c.2 + unit _ c.1) ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (hc : c ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) :
    ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm V i c.1 c.2 =
      hX.stageLocalData hL 𝔫 m V i c.1 c.2 := by
  have hj := Nat.le_add_right (P.oldOrder n) m
  have hk := hm.trans_le ℓ.ord_le
  by_cases hcD : c ∈ (hX.stageSeq hL m).layerBonds i hi
  · -- a bond of the layer `i` of the `m`-th sequence, `i = j` or `i = j + 1`
    rw [hX.stageLocalData_of_mem hL 𝔫 hi hcD]
    obtain ⟨hcΩ, hc₁, hc₂⟩ := (DomainSeq.mem_layerBonds _).1 hcD
    have hij : i ≤ P.oldOrder n + m + 1 := by
      rcases hcΩ with h | h
      · exact hX.le_of_mem_stageΩ_of_mem_stageBoundaryRegion hm h₁ h
      · exact hX.le_of_mem_stageΩ_of_mem_stageBoundaryRegion hm h₂ h
    have hji : P.oldOrder n + m ≤ i := by
      by_contra! h
      exact hc₁ ((hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm h₁ (by omega)).2
        (ℓ.toDomainSeq.Ω_anti h (hX.stageBoundaryRegion_subset_Ω hj hm h₁)))
    obtain rfl | rfl : i = P.oldOrder n + m + 1 ∨ i = P.oldOrder n + m := by omega
    · refine (DomainSeq.boundaryData_of_mem hi (Scales.mem_bondsMeeting.2 (hcΩ.imp ?_ ?_))).trans
        (congrFun₂ (fieldAverage_straightExt_self C.toScales _ hi _) c.1 c.2)
      · exact (hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm h₁ le_rfl).1
      · exact (hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm h₂ le_rfl).1
    · refine (DomainSeq.boundaryData_of_notMem hi fun h ↦ ?_).trans
        (congrFun₂ (fieldAverage_straightExt_self C.toScales _ hi _) c.1 c.2)
      rcases Scales.mem_bondsMeeting.1 h with h | h
      · exact hc₁ ((hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm h₁ le_rfl).2 h)
      · exact hc₂ ((hX.mem_stageΩ_iff_of_mem_stageBoundaryRegion hm h₂ le_rfl).2 h)
  · -- a bond near the complement of `X`: `j + 1 = n`
    rw [hX.stageLocalData_of_notMem hL 𝔫 hi hcD]
    obtain ⟨-, y, hy, hyD, hyX⟩ := DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds
      (D := hX.stageSeq hL m) (n := n)
      (by rw [stageSeq_Ω, stageΩ_of_gt (by omega), ℓ.Ω_of_lt _ n.lt_succ_self]) hc hcD
    have hyY : (C.cells i hi).centre y ∈ ℓ.stageBoundaryRegion X (P.oldOrder n + m) := by
      rcases hy with rfl | rfl
      · exact h₁
      · exact h₂
    have hi' := hX.le_of_mem_stageΩ_of_mem_stageBoundaryRegion hm hyY hyD
    have hn : P.oldOrder n + m + 1 = n := by
      by_contra hn
      exact hyX (hX.oldNbhd_subset_minimalDomain (Nat.zero_le 9) hL 𝔫.M₁_le 𝔫.eMc_add_two_le
        (by omega) (by omega) (by omega) (hX.oldNbhd_subset_oldNbhd_succ hj (by omega) le_rfl
          (mem_sdiff.1 hyY).1))
    have hyΩ : (C.cells i hi).centre y ∈ ℓ.Ω (P.oldOrder n + m + 1) := by
      by_contra h
      exact hyX (hX.oldNbhd_subset_minimalDomain le_rfl hL 𝔫.M₁_le
        𝔫.eMc_add_two_le hj hm (Nat.le_of_succ_le_succ hi') (oldNbhd_mono (by norm_num)
          (hX.stageBoundaryRegion_sdiff_Ω_subset hj hm (mem_sdiff.2 ⟨hyY, h⟩))))
    have hcn : c ∈ C.bondsMeeting i hi (ℓ.Ω (P.oldOrder n + m + 1)) := by
      rw [Scales.mem_bondsMeeting]
      rcases hy with rfl | rfl
      · exact .inl hyΩ
      · exact .inr hyΩ
    have hcube (l : ℕ) (hl : l ≤ C.k) (h : l = n) :
        fieldAverage C.toScales 𝔫.cubeTest.hr i hi (straightExt C.toScales l hl (V l)) =
          cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (V n) i := by
      subst h
      rw [cubeData_eq_averages, Data.averages_apply_of_le]
    exact (DomainSeq.boundaryData_of_mem hi hcn).trans (congrFun₂ (hcube _ hk hn) c.1 c.2)

end IsSmallOld

end Label

end CoreLean.WilsonLoop
