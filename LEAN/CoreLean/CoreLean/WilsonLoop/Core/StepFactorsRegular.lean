module

public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.ChainOldData
public import CoreLean.WilsonLoop.Core.LabelDataStep
public import CoreLean.WilsonLoop.Core.LinkAverages
public import CoreLean.WilsonLoop.Core.PreparatoryTests

/-!
# The regularity of the data at the steps in a treated component

The function `𝟏_reg` of the step `j + 1` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-operation`) asks that the data of the layers `i ≤ j` be regular with the constant
`ε'_j`.  `lem:step-factors-component` says that in a small and old component `X`, `h ≤ j < n`, this
is a condition on the field `F` of the old region alone, at the fields where the factors of the
operation do not vanish.  This file has the bound of the plaquettes.

Let `p` be a plaquette of the data of the layer `i` of the label with its corners in `X`.

* **The conditions on `F`** are the plaquettes with all corners in `W_h^{∼1}`.  They are those of
  the layers `i < h`, as `X \ Ω_h ⊂ W_h`, and some of the layer `h`; they read the data on the bonds
  in `W_h^{∼1}` only.
* **The others** have a layer `i = h + m`, `m ≥ 0`, and all corners in `Ω''_i`, so that their data
  are the field `V^{(m)}_i` of the stage `m`.  If `p` has a bond of `𝖻(D_i)`, it is at most `2δ̄_i`,
  by `prop:preparatory-tests`(vi).  If not, it lies in `Z''_{i+1} ⊂ W_i^{∼3}`, and the test of the
  cube `□` of `𝗌_i` of a corner passes by `prop:preparatory-tests`(ii), so that `p` is at most
  `2ε_i`.
* **The excepted cubes.**  For `i = h` the cubes `□` with `□^{∼4} ∩ W_h^{∼1} ≠ ∅` are excepted in
  `prop:preparatory-tests`(ii).  This is the one place where one uses that the factors of these
  cubes in the test function `χ_h` of the step `h + 1` do not vanish (`OldCubeTestsPass`); it gives
  `2(1 + κ_s)ε_h`.

## Main definitions

* `CoreLean.WilsonLoop.IsRegularDataUpTo`: the data of the layers `i ≤ j` are regular.
* `CoreLean.WilsonLoop.Label.IsSmallOld.OldCubeTestsPass`: the excepted cubes of `𝗌_h` pass their
  tests, up to the softness.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.dataPlaqField_apply_eq_stageData`: the data of a plaquette
  which is no condition on `F` are the field `V^{(m)}_{h+m}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.EarlierTestsPass.plaqDev_dataPlaqField_le`: the bound.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isRegularDataUpTo_unionSites_iff`: in `X` the condition of
  `𝟏_reg` is that on `W_h^{∼1}`, where the excepted factors do not vanish.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isRegularDataUpTo_oldNbhd_congr`: this is a condition on the
  data in `W_h^{∼1}`.

## Implementation notes

* **The exception.**  As printed, `lem:step-factors-component` says that every factor of the steps
  which reads a field of `X` outside `W_h^{∼1}` is one or a function of the outer variable.  It
  leaves out an exception which its own source states: `prop:preparatory` excepts the cubes `□` of
  `𝗌_h` with `□^{∼4} ∩ W_h^{∼1} ≠ ∅`, and by the remark after `prop:preparatory-tests` their factors
  "are not removed" and "remain in the integrand".  With the exception the statement follows the
  source more closely; it is not weaker.
* **The proof.**  The Core bounds the plaquettes by those of the configurations `c^{(m)}_X`, with
  `lem:label-data-real`(ii) and Step 0 of the proof of `prop:wilson-local-complex`.  The proof here
  reads them from the tests of the stages instead, needs neither, and asks for no smallness of the
  couplings beyond that of `prop:preparatory-tests`.  In `W_h^{∼1} ∩ Ω_h`, where Step 0 claims a
  bound, no bound is needed: the plaquettes there are conditions on `F`.

## References

* Core, `lem:step-factors-component`, `def:step-operation`, `prop:preparatory`,
  `prop:preparatory-tests`(ii), (vi) and the remark after it, `lem:preparatory-geometry`,
  `def:regular-data`, `prop:regular-averages`(ii).
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The blocks of a plaquette of `T^{(l+1)}` with a point in `Ω_{l+1}` lie in `Ω_l`** (Core,
`lem:layer-bonds`(i)), for a sequence with `2L ≤ RM`: they are within `2La_l` of that point, less
than the distance `RMa_l` of `Ω_{l+1}` from the complement of `Ω_l` (`eq:separation`).  The blocks
of a bond are in `DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting`. -/
theorem DomainSeq.plaqCells_subset_Ω_of_mem_Ω_succ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) (hRM : 2 * S.L ≤ R * S.L ^ e) {l : ℕ} (hl : l + 1 ≤ S.k)
    {p : Site (S.cellNum (l + 1)) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) {z : Site S.size}
    (hz : z ∈ S.plaqCells hl p) (hzΩ : z ∈ D.Ω (l + 1)) : S.plaqCells hl p ⊆ D.Ω l := by
  intro x hx
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · rw [D.Ω_zero]; exact mem_univ x
  by_contra hxΩ
  have hsep := D.sep l hl0 hl x (mem_compl.2 hxΩ) z hzΩ
  have hdist := Scales.dinf_le_two_mul_of_mem_plaqCells hp hx hz
  have hle : 2 * S.L ^ (l + 1) ≤ R * S.L ^ e * S.L ^ l :=
    calc 2 * S.L ^ (l + 1) = 2 * S.L * S.L ^ l := by ring
      _ ≤ R * S.L ^ e * S.L ^ l := Nat.mul_le_mul_right _ hRM
  omega

/-- **The data of the layers `i ≤ j` are regular on `W` with the constant `ε₁`** (Core,
`def:step-operation`, the function `𝟏_reg` of the step `j + 1`): the plaquettes of the data of these
layers with their corners in `W` are at most `ε₁`.  For a sequence with `Ω_{j+1} = ∅` this is
`IsRegularData`; for the sequence of a later label it leaves out the layers above `j`. -/
def IsRegularDataUpTo {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (j : ℕ)
    (W : Finset (Site S.size)) (V : Data G S) (ε₁ : ℝ) : Prop :=
  ∀ i (hi : i ≤ S.k), i ≤ j → ∀ p ∈ D.layerPlaquettes i hi, DomainSeq.plaqCornerSites i hi p ⊆ W →
    (plaqDev (dataPlaqField hr D V i hi) p : ℝ) ≤ ε₁

namespace Label.IsSmallOld

open Cubes CubeGrid Blocks GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### Geometry -/

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The points within `a_{j+1}` of `W_j^{∼k}` lie in `W_j^{∼(k+1)}`**: a layer of cubes of
`𝗋_{j+1}` is between `W_j^{∼k}` and the complement of `W_j^{∼(k+1)}`. -/
theorem _root_.CoreLean.WilsonLoop.Label.mem_oldNbhd_succ_of_dinf_le {j k : ℕ} (hj : j < n)
    {x y : Site C.size} (hx : x ∈ ℓ.oldNbhd X j k) (hxy : dinf x y ≤ C.L ^ (j + 1)) :
    y ∈ ℓ.oldNbhd X j (k + 1) := by
  by_contra hy
  have h := distGE_oldNbhd hj k 1 x hx y (mem_compl.2 hy)
  have h₁ := C.two_mul_pow_le_M_mul_R_mul_pow (j + 1) (j + 1)
  have h₂ := pow_pos C.L_pos (j + 1)
  omega

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **`Ω_{j+1}^∼` does not meet `W_j^{∼7}`** (Core, `eq:old-component`), `h ≤ j < n`: `Ω_{j+1}`
does not meet `W_j^{∼8}`. -/
theorem notMem_enlargeSites_Ω_succ {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X j 7) :
    x ∉ (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).enlargeSites 1 (ℓ.Ω (j + 1)) := by
  intro h
  rw [enlargeSites, mem_unionSites] at h
  obtain ⟨q, hq, hq'⟩ := mem_enlargeIter.1 h
  obtain ⟨y, hy, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hq
  have h₈ : y ∈ ℓ.oldNbhd X j 8 := by
    rw [oldNbhd_of_lt hjn, mem_unionSites] at hx ⊢
    rw [enlargeIter_succ]
    exact mem_enlarge.2 ⟨_, hx, hq'.symm⟩
  exact (mem_sdiff.1 (hX.sdiff_Ω j hj hjn ▸ h₈)).2 hy

/-- **The cube of `𝗌_j` of a point of `X ∩ Ω_j ∩ W_j^{∼3}` lies in `X ∩ (Ω_j^{∼4} \ Ω_{j+1}^∼)`**
(Core, `lem:preparatory-geometry`(iii), (iv)), `h ≤ j < n`: it is one of the cubes of
`prop:preparatory-tests`(ii), as `Ω_{j+1}` does not meet `W_j^{∼8}`. -/
theorem cubeOf_mem_inner_of_mem_oldNbhd_three {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n)
    {z : Site C.size} (hzX : z ∈ (C.pi n ℓ.ord_le).unionSites X) (hz : z ∈ ℓ.Ω j)
    (hz₃ : z ∈ ℓ.oldNbhd X j 3) :
    (C.s j (hjn.trans_le ℓ.ord_le).le).cubeOf z ∈ (C.s j (hjn.trans_le ℓ.ord_le).le).inner
      ((C.pi n ℓ.ord_le).unionSites X ∩ ((C.r j (hjn.trans_le ℓ.ord_le).le).enlargeSites 4 (ℓ.Ω j) \
        (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).enlargeSites 1 (ℓ.Ω (j + 1)))) := by
  have hk := hjn.trans_le ℓ.ord_le
  have h₃ := (isUnion_oldNbhd hjn 3).of_dvd (C.s_side_dvd_r_of_le j.le_succ hk) z hz₃
  refine mem_inner.2 fun w hw ↦ mem_inter.2
    ⟨hX.isUnion_r.of_dvd (C.s_side_dvd_r_of_le hjn.le ℓ.ord_le) z hzX hw,
      mem_sdiff.2 ⟨?_, hX.notMem_enlargeSites_Ω_succ hj hjn (oldNbhd_mono (by norm_num) (h₃ hw))⟩⟩
  exact (isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk.le) z (subset_enlargeSites _ _ _ hz) hw

/-- **The corners of a plaquette which is no condition on `F`** (Core, the proof of
`lem:step-factors-component`): a plaquette of the data of the layer `i`, `h ≤ i`, with its corners
in `X`, not all of them in `W_h^{∼1}`, has its corners in `Ω''_i`.  For `i > h` the last condition
is not needed: the corners are within `a_i` of a point of `Ω_i`, which is off `W_{i-1}^{∼8}`, and
`X \ Ω''_i = Z''_i ⊂ W_{i-1}^{∼3}`. -/
theorem plaqCornerSites_subset_reducedΩ {i : ℕ} (hi : P.oldOrder n ≤ i) (hin : i ≤ n)
    {p : Site (C.cellNum i) × Fin 4 × Fin 4}
    (hp : p ∈ ℓ.toDomainSeq.layerPlaquettes i (hin.trans ℓ.ord_le))
    (hpX : DomainSeq.plaqCornerSites i (hin.trans ℓ.ord_le) p ⊆ (C.pi n ℓ.ord_le).unionSites X)
    (hpF : ¬ DomainSeq.plaqCornerSites i (hin.trans ℓ.ord_le) p ⊆ ℓ.oldNbhd X (P.oldOrder n) 1) :
    DomainSeq.plaqCornerSites i (hin.trans ℓ.ord_le) p ⊆ ℓ.reducedΩ P X i := by
  obtain ⟨hlt, ⟨z, hz, hzΩ⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  intro x hx
  by_contra hxΩ
  rcases hi.eq_or_lt with rfl | hi
  · rw [reducedΩ_of_le_oldOrder le_rfl] at hxΩ
    have hx₀ := hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hpX hx, hxΩ⟩)
    exact hpF fun y hy ↦ mem_oldNbhd_succ_of_dinf_le hX.oldOrder_lt hx₀
      ((DomainSeq.dinf_le_of_mem_plaqCornerSites hlt.ne hx hy).trans
        (Nat.pow_le_pow_right C.L_pos (Nat.le_succ _)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [mem_reducedΩ_iff_of_mem_unionSites hi (hpX hx), not_not] at hxΩ
    have h := mem_oldNbhd_succ_of_dinf_le (by omega)
      (hX.reducedRegion_succ_subset_oldNbhd (Nat.le_add_right _ j) hin hxΩ)
      (DomainSeq.dinf_le_of_mem_plaqCornerSites hlt.ne hx hz)
    exact (mem_sdiff.1 (hX.sdiff_Ω _ (Nat.le_add_right _ j) hin ▸
      oldNbhd_mono (by norm_num) h)).2 hzΩ

/-- **The corners of a plaquette without a bond of `𝖻(D_j)` lie in `W_j^{∼3}`** (Core, the proof of
`lem:step-factors-component`), for a plaquette of the data of the layer `j`, `h ≤ j < n`, with its
corners in `X`: they lie in `Z''_{j+1}`, as `D_j = X \ (Z''_{j+1} ∪ Ω_{j+1})`. -/
theorem plaqCornerSites_subset_oldNbhd_three {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n)
    {p : Site (C.cellNum j) × Fin 4 × Fin 4}
    (hp : p ∈ ℓ.toDomainSeq.layerPlaquettes j (hjn.trans_le ℓ.ord_le).le)
    (hpX : DomainSeq.plaqCornerSites j (hjn.trans_le ℓ.ord_le).le p ⊆
      (C.pi n ℓ.ord_le).unionSites X)
    (hpD : ∀ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2), b ∉ ℓ.stageFineBonds P X j hjn) :
    DomainSeq.plaqCornerSites j (hjn.trans_le ℓ.ord_le).le p ⊆ ℓ.oldNbhd X j 3 := by
  obtain ⟨-, -, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  intro w hw
  refine hX.reducedRegion_succ_subset_oldNbhd hj hjn ?_
  by_contra hwZ
  have hwD : w ∈ ℓ.stageDomain P X j := mem_inter.2 ⟨hpX hw, mem_sdiff.2
    ⟨(mem_reducedΩ_iff_of_mem_unionSites (by omega) (hpX hw)).2 hwZ, hno w hw⟩⟩
  obtain ⟨q, hq, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hw
  obtain ⟨b, hb, hqb⟩ := exists_mem_bondsIn_plaqCorners hq
  refine hpD b hb (mem_stageFineBonds.2 ⟨?_, fun h ↦ ?_⟩)
  · rw [Scales.mem_bondsMeeting]
    rcases hqb with rfl | rfl
    exacts [.inl hwD, .inr hwD]
  · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    rcases Scales.mem_bondsMeeting.1 h with h | h
    exacts [hno _ (DomainSeq.centre_mem_plaqCornerSites_of_mem _ h₁) h,
      hno _ (DomainSeq.centre_mem_plaqCornerSites_of_mem _ h₂) h]

end Geometry

/-! ### The data are the fields of the stages -/

section Data

variable [CompactSpace G.carrier] {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P X) {r : ℝ} {hr : G.IsLogRadius r}
include hX

/-- **The data of a plaquette which is no condition on `F` are the field of its stage** (Core, the
proof of `lem:step-factors-component`, `def:successive-sequences`(ii), `def:regular-data`): at the
bonds of a plaquette of the data of the layer `h + m` with its corners in `X`, not all of them in
`W_h^{∼1}`, the datum of the label is `V^{(m)}_{h+m}`.  At a bond with an end in `Ω_{h+m}` both are
`V_{h+m}`.  At a bond without one, `m ≥ 1` and both are the average of `V_{h+m-1}`. -/
theorem dataPlaqField_apply_eq_stageData (V : Data G C.toScales) {m : ℕ}
    (hm : P.oldOrder n + m ≤ n) {p : Site (C.cellNum (P.oldOrder n + m)) × Fin 4 × Fin 4}
    (hp : p ∈ ℓ.toDomainSeq.layerPlaquettes (P.oldOrder n + m) (hm.trans ℓ.ord_le))
    (hpX : DomainSeq.plaqCornerSites (P.oldOrder n + m) (hm.trans ℓ.ord_le) p ⊆
      (C.pi n ℓ.ord_le).unionSites X)
    (hpF : ¬ DomainSeq.plaqCornerSites (P.oldOrder n + m) (hm.trans ℓ.ord_le) p ⊆
      ℓ.oldNbhd X (P.oldOrder n) 1)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2)) :
    dataPlaqField hr ℓ.toDomainSeq V (P.oldOrder n + m) (hm.trans ℓ.ord_le) b.1 b.2 =
      ℓ.stageData P X hr V m (P.oldOrder n + m) b.1 b.2 := by
  have hcorn := hX.plaqCornerSites_subset_reducedΩ (Nat.le_add_right _ m) hm hp hpX hpF
  obtain ⟨hlt, ⟨z, hz, hzΩ⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  replace hb₁ := DomainSeq.centre_mem_plaqCornerSites_of_mem (hm.trans ℓ.ord_le) hb₁
  replace hb₂ := DomainSeq.centre_mem_plaqCornerSites_of_mem (hm.trans ℓ.ord_le) hb₂
  by_cases hbΩ : (C.cells (P.oldOrder n + m) (hm.trans ℓ.ord_le)).centre b.2 ∈
      ℓ.Ω (P.oldOrder n + m) ∨ (C.cells (P.oldOrder n + m) (hm.trans ℓ.ord_le)).centre
        (b.2 + unit _ b.1) ∈ ℓ.Ω (P.oldOrder n + m)
  · rw [dataPlaqField_apply_of_mem hr _ V _ hbΩ]
    exact (stageData_apply_eq m _ fun _ _ ↦ Scales.mem_bondsMeeting.2 hbΩ).symm
  obtain _ | m := m
  · rw [reducedΩ_of_le_oldOrder (Nat.add_zero _).le] at hcorn
    exact absurd (.inl (hcorn hb₁)) hbΩ
  have hbc : b ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm := by
    refine mem_stageCoarseBonds.2 ⟨Scales.mem_bondsMeeting.2 (.inl ?_),
      mt Scales.mem_bondsMeeting.1 hbΩ⟩
    exact mem_inter.2 ⟨hpX hb₁, mem_sdiff.2 ⟨hcorn hb₁, (not_or.1 hbΩ).1⟩⟩
  have hk := hm.trans ℓ.ord_le
  rw [stageData_succ hm]
  refine (dataPlaqField_succ_apply_of_not_mem hr _ V hk hbΩ).trans <|
    Eq.trans ?_ (stageNext_of_mem _ hbc).symm
  have hcells : C.plaqCells hk p ⊆ ℓ.Ω (P.oldOrder n + m) :=
    ℓ.toDomainSeq.plaqCells_subset_Ω_of_mem_Ω_succ C.two_mul_L_le_mul_pow_eM hk hlt.ne
      (C.plaqCornerSites_subset_plaqCells hk p hz) hzΩ
  refine stepAverage_apply_congr hr hk (C.isUnion_plaqCells hk p) le_rfl
    (C.plaqCornerSites_subset_plaqCells hk p hb₁) (C.plaqCornerSites_subset_plaqCells hk p hb₂)
    fun c hc ↦ congrArg Subtype.val ?_
  refine (stageData_apply_eq m (Nat.le_of_succ_le hk) fun _ _ ↦ ?_).symm
  exact Scales.mem_bondsMeeting.2 (.inl (hcells (mem_pointsIn.1 (mem_bondsIn.1 hc).1)))

end Data

/-! ### The bound of the plaquettes -/

section Bound

variable [NeZero N] [CompactSpace G.carrier] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)

omit [NeZero N] in
/-- **The excepted cubes pass their tests** (Core, the remark after `prop:preparatory-tests`), up to
the softness: `f_□(V_h) ≤ (1 + κ_s)ε_h` for the cubes `□` of `𝗌_h` in `X ∩ (Ω_h \ Ω_{h+1}^∼)` which
do not lie in `W_h^{∼1}`, but for which `□^{∼4}` meets it.  It holds where the factors of these
cubes in the function `χ_h(Ω_h \ Ω^∼_{h+1})` of the step `h + 1` do not vanish.  The operation does
not remove these factors: `prop:preparatory-tests`(ii) excepts them. -/
def OldCubeTestsPass (𝔫 : StageNumbers C G) (V : GField G (C.cellNum (P.oldOrder n))) : Prop :=
  ∀ c ∈ (C.s (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le)).inner
      (((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.Ω (P.oldOrder n) \
        (C.r (P.oldOrder n + 1) (hX.oldOrder_lt.trans_le ℓ.ord_le)).enlargeSites 1
          (ℓ.Ω (P.oldOrder n + 1)))) \ ℓ.oldNbhd X (P.oldOrder n) 1),
    ¬ Disjoint (cubeSupport C (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le) c 4)
      (ℓ.oldNbhd X (P.oldOrder n) 1) →
    𝔫.cubeTest.test (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le) c V ≤
      (1 + ENNReal.ofReal 𝔫.κs) * 𝔫.ε (P.oldOrder n)

variable {hX} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {V : Data G C.toScales} {m : ℕ}
  {hm : P.oldOrder n + m < n} {δbar : ℝ}
  {A : Fin 4 × Site (C.cellNum (P.oldOrder n + m)) → LieSpace 𝔫.cubeTest.hG}

omit [NeZero N] in
/-- **The tests of the cubes of a stage, with the excepted cubes** (Core,
`prop:preparatory-tests`(ii) and the remark after it): the cubes `□` of `𝗌_i`, `i = h + m`, in
`X ∩ (Ω_i^{∼4} \ Ω_{i+1}^∼)`, for `m = 0` those not in `W_h^{∼1}`, have
`f_□(V^{(m)}_i) ≤ (1 + κ_s)ε_i`, if for `m = 0` the excepted cubes pass their tests. -/
theorem EarlierTestsPass.test_le_of_oldCubeTestsPass
    (h : hX.EarlierTestsPass hL 𝔫 δbar m hm
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) A)
    (hold : m = 0 → hX.OldCubeTestsPass 𝔫 (V (P.oldOrder n)))
    {c : (C.s (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).Idx}
    (hc : c ∈ (C.s (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).inner
      ((C.pi n ℓ.ord_le).unionSites X ∩
        ((C.r (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).enlargeSites 4
          (ℓ.Ω (P.oldOrder n + m)) \
          (C.r (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).enlargeSites 1
            (ℓ.Ω (P.oldOrder n + m + 1)))))
    (hcF : m = 0 → ¬ (C.s (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).sites c ⊆
      ℓ.oldNbhd X (P.oldOrder n) 1) :
    𝔫.cubeTest.test (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le c
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m)) ≤
      (1 + ENNReal.ofReal 𝔫.κs) * 𝔫.ε (P.oldOrder n + m) := by
  by_cases hd : m = 0 → Disjoint
      (cubeSupport C (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le c 4)
      (ℓ.oldNbhd X (P.oldOrder n) 1)
  · exact (h.test_le c hc hd).trans (le_mul_of_one_le_left' le_self_add)
  · push Not at hd
    obtain ⟨rfl, hd⟩ := hd
    refine hold rfl c (mem_inner.2 fun w hw ↦ ?_) hd
    obtain ⟨hwX, hw'⟩ := mem_inter.1 (mem_inner.1 hc hw)
    have hwF : w ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := disjoint_left.1
      ((((isUnion_oldNbhd hX.oldOrder_lt 1).of_dvd
        (C.s_side_dvd_r_of_le (Nat.le_succ _) (hm.trans_le ℓ.ord_le))).sites_subset_or_disjoint
          c).resolve_left (hcF rfl)) hw
    exact mem_sdiff.2 ⟨mem_inter.2 ⟨hwX, mem_sdiff.2
      ⟨hX.mem_Ω_oldOrder_of_notMem_oldNbhd hwX hwF, (mem_sdiff.1 hw').2⟩⟩, hwF⟩

/-- **The plaquettes of the data of the layers `i ≥ h` which are no conditions on `F`** (Core, the
proof of `lem:step-factors-component`, the factor `𝟏_reg`).  Let the conclusions of
`prop:preparatory-tests` hold at the stage `m`, `i = h + m`, with the number `δbar = δ̄_i`, and for
`m = 0` let the excepted cubes pass their tests (`OldCubeTestsPass`).  Then every plaquette of the
data of the layer `i` of the label with its corners in `X`, not all of them in `W_h^{∼1}`, is at
most `max {2δ̄_i, 2(1 + κ_s)ε_i}`. -/
theorem EarlierTestsPass.plaqDev_dataPlaqField_le (hP : 𝔫.cubeTest.ParameterBounds)
    (hκ : 0 ≤ 𝔫.κs) (hε : 𝔫.ε (P.oldOrder n + m) ≠ ⊤) (hR : 7 ≤ C.R (P.oldOrder n + m))
    (h : hX.EarlierTestsPass hL 𝔫 δbar m hm
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) A)
    (hold : m = 0 → hX.OldCubeTestsPass 𝔫 (V (P.oldOrder n)))
    {p : Site (C.cellNum (P.oldOrder n + m)) × Fin 4 × Fin 4}
    (hp : p ∈ ℓ.toDomainSeq.layerPlaquettes (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le)
    (hpX : DomainSeq.plaqCornerSites (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le p ⊆
      (C.pi n ℓ.ord_le).unionSites X)
    (hpF : ¬ DomainSeq.plaqCornerSites (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le p ⊆
      ℓ.oldNbhd X (P.oldOrder n) 1) :
    (plaqDev (dataPlaqField 𝔫.cubeTest.hr ℓ.toDomainSeq V (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le) p : ℝ) ≤
        max (2 * δbar) (2 * ((1 + 𝔫.κs) * (𝔫.ε (P.oldOrder n + m)).toReal)) := by
  have hj := Nat.le_add_right (P.oldOrder n) m
  have hcorn := hX.plaqCornerSites_subset_reducedΩ hj hm.le hp hpX hpF
  obtain ⟨hlt, ⟨z, hz, hzΩ⟩, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  rw [plaqDev_congr (V' := ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m))
    fun b hb ↦ congrArg Subtype.val (hX.dataPlaqField_apply_eq_stageData V hm.le hp hpX hpF hb)]
  by_cases hpD : ∃ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2),
      b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm
  · -- a bond of `𝖻(D_i)`
    refine le_max_of_le_left (le_of_eq_of_le ?_ (h.plaqDev_le p ?_ hpD))
    · rw [plaqDev_dataPlaqField_of_subset]
      rwa [stageSeq_Ω, stageΩ_of_le le_rfl]
    · refine (DomainSeq.mem_layerPlaquettes _).2 ⟨hlt, ⟨z, hz, ?_⟩, fun x hx ↦ ?_⟩
      · rw [stageSeq_Ω, stageΩ_of_le le_rfl]
        exact hcorn hz
      · rw [stageSeq_Ω, stageΩ_of_gt (Nat.lt_succ_self _)]
        exact hno x hx
  · -- the plaquette lies next to a tested cube
    push Not at hpD
    refine le_max_of_le_right ?_
    have hp₃ := hX.plaqCornerSites_subset_oldNbhd_three hj hm hp hpX hpD
    obtain ⟨x, hx, hxΩ, hxF⟩ : ∃ x ∈ DomainSeq.plaqCornerSites (P.oldOrder n + m)
        (hm.trans_le ℓ.ord_le).le p, x ∈ ℓ.Ω (P.oldOrder n + m) ∧
          (m = 0 → x ∉ ℓ.oldNbhd X (P.oldOrder n) 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm₀
      · obtain ⟨x, hx, hxF⟩ := not_subset.1 hpF
        exact ⟨x, hx, hX.mem_Ω_oldOrder_of_notMem_oldNbhd (hpX hx) hxF, fun _ ↦ hxF⟩
      · exact ⟨z, hz, hzΩ, fun h₀ ↦ absurd h₀ hm₀.ne'⟩
    have hc := hX.cubeOf_mem_inner_of_mem_oldNbhd_three hj hm (hpX hx) hxΩ (hp₃ hx)
    have htest := h.test_le_of_oldCubeTestsPass hold hc fun h₀ ↦ ?_
    · rw [← ofReal_softThreshold hκ hε] at htest
      exact plaqDev_le_two_mul_of_cubeTest_le hP.M₁_le hP.eMc_le_eM₂ hR (by positivity)
        hP.a₀v_nonneg hP.a₀v_le htest (C.plaqCornerSites_subset_cubeSupport_cubeOf hlt.ne hx)
    · exact fun hsub ↦ hxF h₀ (hsub (mem_sites_cubeOf x))

/-- **The factor `𝟏_reg` of the step `j + 1` in a treated component is a condition on `F`** (Core,
`lem:step-factors-component`), `j = h + m < n`.  Let the conclusions of `prop:preparatory-tests`
hold at the stages `m' ≤ m` with the numbers `δ̄_i`, `i = h + m'`, let `δ̄_i ≤ δ̄_j` and
`ε_i ≤ δ̄_j`, and let the excepted cubes of `𝗌_h` pass their tests (`OldCubeTestsPass`: the factors
which the operation does not remove).  Then the data of the layers `i ≤ j` are regular on `X` with
the constant `ε'_j = 2L²(1 + κ_s)δ̄_j` if and only if they are on `W_h^{∼1}`.  The latter is the
condition on `F`: it reads the data on the bonds in `W_h^{∼1}` only
(`isRegularDataUpTo_oldNbhd_congr`). -/
theorem isRegularDataUpTo_unionSites_iff (hP : 𝔫.cubeTest.ParameterBounds) (hκ : 0 ≤ 𝔫.κs)
    {δ : ℕ → ℝ} {A' : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG}
    (hm : P.oldOrder n + m < n)
    (hε : ∀ m' ≤ m, 𝔫.ε (P.oldOrder n + m') ≠ ⊤) (hR : ∀ m' ≤ m, 7 ≤ C.R (P.oldOrder n + m'))
    (hδ : ∀ m' ≤ m, δ (P.oldOrder n + m') ≤ δ (P.oldOrder n + m))
    (hεδ : ∀ m' ≤ m, (𝔫.ε (P.oldOrder n + m')).toReal ≤ δ (P.oldOrder n + m))
    (h : ∀ m' ≤ m, ∀ hm' : P.oldOrder n + m' < n, hX.EarlierTestsPass hL 𝔫
      (δ (P.oldOrder n + m')) m' hm' (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m')
        (A' (P.oldOrder n + m')))
    (hold : hX.OldCubeTestsPass 𝔫 (V (P.oldOrder n))) :
    IsRegularDataUpTo 𝔫.cubeTest.hr ℓ.toDomainSeq (P.oldOrder n + m)
        ((C.pi n ℓ.ord_le).unionSites X) V (𝔫.newDataConstant (δ (P.oldOrder n + m))) ↔
      IsRegularDataUpTo 𝔫.cubeTest.hr ℓ.toDomainSeq (P.oldOrder n + m)
        (ℓ.oldNbhd X (P.oldOrder n) 1) V (𝔫.newDataConstant (δ (P.oldOrder n + m))) := by
  refine ⟨fun H i hi hij p hp hpF ↦ H i hi hij p hp (hpF.trans
    (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num))),
    fun H i hi hij p hp hpX ↦ ?_⟩
  by_cases hpF : DomainSeq.plaqCornerSites i hi p ⊆ ℓ.oldNbhd X (P.oldOrder n) 1
  · exact H i hi hij p hp hpF
  obtain ⟨m', rfl⟩ : ∃ m', i = P.oldOrder n + m' := by
    -- the layers below `h` lie in `W_h`
    refine Nat.exists_eq_add_of_le (not_lt.1 fun hih ↦ hpF fun x hx ↦ ?_)
    have hxΩ := ((DomainSeq.mem_layerPlaquettes _).1 hp).2.2 x hx
    exact oldNbhd_mono zero_le_one (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
      ⟨hpX hx, fun h' ↦ hxΩ (ℓ.toDomainSeq.Ω_anti hih h')⟩))
  have hm' : m' ≤ m := by omega
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hδ₀ : 0 ≤ δ (P.oldOrder n + m) := ENNReal.toReal_nonneg.trans (hεδ m' hm')
  refine ((h m' hm' (by omega)).plaqDev_dataPlaqField_le hP hκ (hε m' hm') (hR m' hm')
    (fun _ ↦ hold) hp hpX hpF).trans (max_le ?_ ?_)
  · calc 2 * δ (P.oldOrder n + m') ≤ 2 * δ (P.oldOrder n + m) := by linarith [hδ m' hm']
      _ ≤ 2 * (C.L : ℝ) ^ 2 * (1 + 𝔫.κs) * δ (P.oldOrder n + m) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hδ₀
  · calc 2 * ((1 + 𝔫.κs) * (𝔫.ε (P.oldOrder n + m')).toReal)
        ≤ 2 * ((1 + 𝔫.κs) * δ (P.oldOrder n + m)) := by gcongr; exact hεδ m' hm'
      _ = 2 * (1 + 𝔫.κs) * δ (P.oldOrder n + m) := by ring
      _ ≤ 2 * (C.L : ℝ) ^ 2 * (1 + 𝔫.κs) * δ (P.oldOrder n + m) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hδ₀

omit [NeZero N] in
include hX in
/-- **The condition on `F` in `𝟏_reg` reads the data in `W_h^{∼1}` only** (Core, the proof of
`lem:step-factors-component`: "a plaquette of this data in `X` which reads only the field `F` is a
condition on `F`"): data which agree on the bonds of the scales `i ≤ h` in `W_h^{∼1}` are regular
there together.  The layers above `h` have no plaquettes in `W_h^{∼1}`, as
`X \ Ω_{h+1} = W_h^{∼8}`. -/
theorem isRegularDataUpTo_oldNbhd_congr {r : ℝ} {hr : G.IsLogRadius r} {V' : Data G C.toScales}
    (hV : V.EqOnBondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 1) V') (j : ℕ) (a : ℝ) :
    IsRegularDataUpTo hr ℓ.toDomainSeq j (ℓ.oldNbhd X (P.oldOrder n) 1) V a ↔
      IsRegularDataUpTo hr ℓ.toDomainSeq j (ℓ.oldNbhd X (P.oldOrder n) 1) V' a := by
  have hh := hX.oldOrder_lt
  refine forall₃_congr fun i hi _ ↦ forall₂_congr fun p hp ↦ imp_congr_right fun hpF ↦ ?_
  have hih : i ≤ P.oldOrder n := by
    by_contra! hih
    obtain ⟨x, hx, hxΩ⟩ := ((DomainSeq.mem_layerPlaquettes _).1 hp).2.1
    exact (mem_sdiff.1 (hX.sdiff_Ω _ le_rfl hh ▸ oldNbhd_mono (by norm_num) (hpF hx))).2
      (ℓ.toDomainSeq.Ω_anti hih hxΩ)
  rw [plaqDev_congr (eqOnBondsIn_toConfig_iff.2 ((hV.eqOnBondsIn_dataPlaqField
    (hh.le.trans ℓ.ord_le) ((isUnion_oldNbhd hh 1).of_dvd
      ((C.cells_side_dvd_cells _ _ (Nat.le_succ _)).trans
        (C.cells_side_dvd_r (hh.trans_le ℓ.ord_le)))) hi hih).mono
          (Scales.plaqCorners_subset_pointsIn_iff.2 hpF)))]

end Bound

end Label.IsSmallOld

end CoreLean.WilsonLoop
