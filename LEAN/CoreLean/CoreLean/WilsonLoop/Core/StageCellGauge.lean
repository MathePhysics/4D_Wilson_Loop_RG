module

public import CoreLean.WilsonLoop.Core.BoundaryDataCovariance
public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.RegularDataLayers
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.StageCovariance

/-!
# The stages of the operation under a gauge transformation of the fine lattice

The functions of the stages of the operation `𝐑` (Core, `def:cascade`, `def:preparatory-tests`) are
invariant under the groups `𝒢_j` of the gauge fixings of the stages (Core, `lem:stage-invariance`),
and, for the invariance of the terms of a run, under the group of the gauge transformations of the
label.  Both are cases of one statement on a gauge transformation `w` of `T^{(0)}`.

The minimal configuration `U^{(l)}_{n,X}` reads its data at the points of the determining set, the
centres of the blocks of the localised sequence.  So `w` acts on it through its values there: by the
transformation `w'` which is constant on the blocks and equals `w` at their centres
(`DomainSeq.cellGauge`).  Being constant on the blocks, `w'` keeps the axial gauge.  Near the
boundary of `X` the data are formed from the field `V_n` alone
(`def:successive-sequences`(ii), (iii)), and there `w` has to be constant on the blocks of the
points of `T^{(n)}`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.cellGauge`: `w'`, the value of `w` at the centre of the block.

## Main results

Let `X` be a small and old component, and `c_n(x)` the centre of the block `B^n` of `x`.

If `w(c_n(x)) = w(x)` for all points `x` off `X \ Ω_n`, that is, in `Ω_n` or off `X`:

* `CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_gauge`: `U^{(l)}_{n,X}(V^w)` is
  `U^{(l)}_{n,X}(V)^{w'}` (`lem:stage-invariance`(i)).

If `w(c_n(x)) = w(x)` for the points `x` of `X ∩ Ω_n` only, which suffices for functions which read
the data in `X` (`IsSmallOld.mulIndicator_apply_centre`):

* `CoreLean.WilsonLoop.Label.IsSmallOld.stageRegularIndicator_gauge`: `𝟏^{(l+1)}_X` is invariant,
  without a hypothesis on the minimisers;
* `CoreLean.WilsonLoop.Label.IsSmallOld.cascadeFunction_gauge`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.stageFactor_gauge`: `χ^{(l)}_X` and `φ_l` are invariant;
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageWeight_gauge`: `𝗀_jψ_j` is invariant if besides `w` has
  the same value at the points of `T^{(j)}` of a block of a point of `T^{(j+1)}` in `D_j`.

The invariance under `𝒢_j` is deduced in `Core/StageInvariance.lean`.

## References

* Core, `lem:stage-invariance`, `lem:problem-covariance`, `lem:axial-representative`,
  `def:successive-sequences`, `def:cascade`, `def:preparatory-tests`, `eq:stage-factors`,
  `lem:preparatory-geometry`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **A function which reads the data on the bonds in `W` sees a gauge transformation in `W` only**:
it may be replaced by the one which is `1` off `W`. -/
theorem Data.DependsOnBonds.apply_gauge_mulIndicator {G : GaugeGroup N} {S : Scales} {α : Type*}
    {F : Data G S → α} {m : ℕ} {W : Finset (Site S.size)}
    (hF : Data.DependsOnBonds F (S.bondsUpTo m W)) (w : Site S.size → G.carrier) (V : Data G S) :
    F (V.gauge (Set.mulIndicator W w)) = F (V.gauge w) := by
  have h : V.gauge w = (V.gauge (Set.mulIndicator W w)).gauge (w * (Set.mulIndicator W w)⁻¹) := by
    rw [Data.gauge_gauge, inv_mul_cancel_right]
  rw [h]
  exact (hF (Data.eqOn_gauge_bondsUpTo _ fun x hx ↦
    mul_inv_eq_one.2 (Set.mulIndicator_of_mem (mem_coe.2 hx) w).symm)).symm

/-! ### A function read at the centres of the blocks of a determining set -/

namespace DomainSeq

open Blocks

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **The function `w'` of a function `w` on the fine lattice** (Core, the proof of
`lem:stage-invariance`(i)): its value at `x` is the value of `w` at the centre of the block of the
determining partition which contains `x`. -/
def cellGauge {α : Type*} (w : Site S.size → α) : Site S.size → α :=
  fun x ↦ w (SmallFieldBlocks.bc D.toDomSeq x)

variable {D}

/-- `w'` is constant on the cells of the blocks: its value at the centre of a cell of a scale
`m ≤ j(x)` of `x` is that at `x`. -/
theorem cellGauge_centre_cubeOf {α : Type*} (w : Site S.size → α) {m : ℕ} {x : Site S.size}
    (h : m ≤ D.toDomSeq.sc x) (hm : m ≤ S.k) :
    D.cellGauge w ((S.cells m hm).centre ((S.cells m hm).cubeOf x)) = D.cellGauge w x :=
  congrArg w (D.bc_centre_cubeOf h)

/-- The centre of the block of the determining partition which contains `x` lies in the cell of the
scale `n` of `x`, if the scale of `x` is at most `n`. -/
theorem cubeOf_bc_toDomSeq {n : ℕ} (hn : n ≤ S.k) {x : Site S.size} (hx : D.toDomSeq.sc x ≤ n) :
    (S.cells n hn).cubeOf (SmallFieldBlocks.bc D.toDomSeq x) = (S.cells n hn).cubeOf x := by
  rw [D.bc_toDomSeq_eq_centre_cubeOf]
  exact Scales.cubeOf_centre_cubeOf _ _ hx x

/-- The centre of the block of the determining partition which contains `x` lies in a union of cells
of the scale `n` as `x` does, if the scale of `x` is at most `n`. -/
theorem bc_toDomSeq_mem_iff {n : ℕ} (hn : n ≤ S.k) {U : Finset (Site S.size)}
    (hU : (S.cells n hn).IsUnion U) {x : Site S.size} (hx : D.toDomSeq.sc x ≤ n) :
    SmallFieldBlocks.bc D.toDomSeq x ∈ U ↔ x ∈ U := by
  rw [hU.mem_iff_centre, cubeOf_bc_toDomSeq hn hx, ← hU.mem_iff_centre]

/-- The scale of a point off `Ω_{i+1}` is at most `i`. -/
theorem sc_le_of_notMem {i : ℕ} {x : Site S.size} (hx : x ∉ D.Ω (i + 1)) :
    D.toDomSeq.sc x ≤ i :=
  not_lt.1 fun h ↦ hx (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x (i + 1)).2 h))

/-- **`w'' = w'`**: the function `cellGauge w` is constant on the blocks. -/
@[simp]
theorem cellGauge_cellGauge {α : Type*} (w : Site S.size → α) :
    D.cellGauge (D.cellGauge w) = D.cellGauge w := by
  funext x
  refine (congrArg (D.cellGauge w) (D.bc_toDomSeq_eq_centre_cubeOf x)).trans ?_
  exact cellGauge_centre_cubeOf w le_rfl _

/-- **`w' = w` at the points of `T^{(i)}` off `Ω_{i+1}`**, the ends of the bonds of the layer `i`
among them: such a point is the centre of its block. -/
theorem cellGauge_centre_of_notMem {α : Type*} (w : Site S.size → α) {i : ℕ} (hi : i ≤ S.k)
    {y : Site (S.cellNum i)} (hy : (S.cells i hi).centre y ∉ D.Ω (i + 1)) :
    D.cellGauge w ((S.cells i hi).centre y) = w ((S.cells i hi).centre y) := by
  have h := sc_le_of_notMem hy
  refine congrArg w ((D.bc_toDomSeq_eq_centre_cubeOf _).trans ?_)
  exact Scales.centre_cubeOf_centre _ _ h y

/-- **`w'` keeps the axial gauge** (Core, the proof of `lem:stage-invariance`(i): "the transports of
the axial gauge are conjugated within each block"): it is constant on the blocks. -/
theorem IsAxialGauge.gauge_cellGauge {G : GaugeGroup N} [CompactSpace G.carrier]
    {𝔱 : TransportRule G S} {r : ℝ} {hr : G.IsLogRadius r} {F : GField G S.size}
    (hF : D.IsAxialGauge 𝔱 hr F) (w : Site S.size → G.carrier) :
    D.IsAxialGauge 𝔱 hr (F.gauge (D.cellGauge w)) :=
  hF.gauge fun _ _ hm ↦ (cellGauge_centre_cubeOf w hm _).trans
    (cellGauge_centre_cubeOf w (Nat.le_of_succ_le hm) _).symm

end DomainSeq

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

namespace IsSmallOld

/-! ### The points where the data are formed from the field of the order -/

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **A bond of a scale `i ≤ n` with an end in `X \ Ω_n` lies within `W_{n-1}^{∼9}`** (Core,
`lem:preparatory-geometry`(iv)): `X \ Ω_n = W_{n-1}^{∼8}`. -/
theorem bondsMeeting_sdiff_Ω_subset {i : ℕ} (hi : i ≤ C.k) (hin : i ≤ n) :
    C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) ⊆
      C.bondsWithin i hi (ℓ.oldNbhd X (n - 1) 9) := by
  have h := hX.oldOrder_lt
  have hn : n - 1 + 1 = n := by omega
  have hsdiff := hX.sdiff_Ω (n - 1) (by omega) (by omega)
  rw [hn] at hsdiff
  rw [hsdiff]
  exact bondsMeeting_oldNbhd_subset_bondsWithin hi (by omega) 8

/-- A bond of `T^{(i)}`, `i < n`, with an end outside the domain `Ω_{i+1}(X)` of the minimal
sequence of `X` has no end in `X \ Ω_n`. -/
theorem notMem_bondsMeeting_of_notMem_minimalDomain (hL : 28 ≤ C.L) {eMc M₁ : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i : ℕ} (hin : i < n) (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : (C.cells i hi).centre b.2 ∉
        minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) (i + 1) ∨
      (C.cells i hi).centre (b.2 + unit _ b.1) ∉
        minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) (i + 1)) :
    b ∉ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) := fun h ↦ by
  have hlt := hX.oldOrder_lt
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (hX.bondsMeeting_sdiff_Ω_subset hi hin.le h)
  have hsub := hX.oldNbhd_subset_minimalDomain (k := 9) le_rfl hL hM₁ heMc
    (show P.oldOrder n ≤ n - 1 by omega) (by omega) (show i ≤ n - 1 by omega)
  exact hb.elim (fun h ↦ h (hsub h₁)) fun h ↦ h (hsub h₂)

/-- A fine bond which is not a bond of `X` has no end in `X \ Ω_n`. -/
theorem notMem_sdiff_Ω_of_notMem_bondsIn {b : Fin 4 × Site C.size}
    (hb : b ∉ bondsIn ((C.pi n ℓ.ord_le).unionSites X)) :
    b.2 ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n ∧
      b.2 + unit _ b.1 ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n := by
  have hlt := hX.oldOrder_lt
  rw [← not_or]
  intro h
  have e₁ := C.centre_cells_zero_cast b.2
  have e₂ := C.centre_cells_zero_cast_add_unit b.2 b.1
  have h' : (b.1, b.2.cast C.cellNum_zero.symm) ∈
      C.bondsMeeting 0 (Nat.zero_le _) ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) :=
    Scales.mem_bondsMeeting.2 (h.imp (congrArg (· ∈ _) e₁).mpr (congrArg (· ∈ _) e₂).mpr)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
    (hX.bondsMeeting_sdiff_Ω_subset (Nat.zero_le _) (Nat.zero_le _) h')
  have hsub := hX.oldNbhd_subset_unionSites (k := 9) (show P.oldOrder n ≤ n - 1 by omega)
    (by omega) (by norm_num)
  exact hb (mem_bondsIn.2
    ⟨(congrArg (· ∈ _) e₁).mp (hsub h₁), (congrArg (· ∈ _) e₂).mp (hsub h₂)⟩)

end Geometry

/-! ### The localised configurations at transformed data -/

section Data

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  {w : Site C.size → G.carrier}

omit [CompactSpace G.carrier] in
/-- **`w' = w` off `X \ Ω_n`** if `w` is constant on the blocks `B^n` there: the centre of the block
of `x` lies in the cell of `T^{(n)}` of `x`. -/
theorem cellGauge_eq_of_notMem (l : ℕ)
    (hw : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n,
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    {x : Site C.size} (hx : x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) :
    (hX.stageLocalSeq hL 𝔫 l).cellGauge w x = w x := by
  set D := hX.stageLocalSeq hL 𝔫 l
  have hsc : D.toDomSeq.sc x ≤ n := DomainSeq.sc_le_of_notMem fun h ↦
    notMem_empty x ((DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self).subset h)
  have hU : (C.cells n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) :=
    ((CubeGrid.isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)).sdiff
      (ℓ.toDomainSeq.isUnion_cells ℓ.ord_le)
  have hcell := DomainSeq.cubeOf_bc_toDomSeq ℓ.ord_le hsc
  have hbc : SmallFieldBlocks.bc D.toDomSeq x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n :=
    mt (DomainSeq.bc_toDomSeq_mem_iff _ hU hsc).1 hx
  exact (hw _ hbc).symm.trans ((congrArg (fun c ↦ w ((C.cells n ℓ.ord_le).centre c)) hcell).trans
    (hw x hx))

/-- **At a bond with no end in `X \ Ω_n` the data of `U^{(l)}_{n,X}` at `V^w` are those at `V`
transformed by `w'`**: they are the data `V` or the averages of the straight extension of `V_n`,
which transforms by the function of the values of `w` at the points of `T^{(n)}`
(`cubeData_gauge`). -/
theorem stageLocalData_gauge_apply_of_notMem (l : ℕ)
    (hw : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n,
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    (W : Data G C.toScales) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (h₁ : (C.cells i hi).centre b.2 ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n)
    (h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) :
    hX.stageLocalData hL 𝔫 l (W.gauge w) i b.1 b.2 =
      (hX.stageLocalData hL 𝔫 l W).gauge ((hX.stageLocalSeq hL 𝔫 l).cellGauge w) i b.1 b.2 := by
  refine Eq.trans ?_ (Data.gauge_apply_congr hi rfl
    (hX.cellGauge_eq_of_notMem hL 𝔫 l hw h₁).symm (hX.cellGauge_eq_of_notMem hL 𝔫 l hw h₂).symm)
  by_cases hb : b ∈ (hX.stageSeq hL l).layerBonds i hi
  · rw [hX.stageLocalData_of_mem hL 𝔫 hi hb]
    exact Data.gauge_apply_congr hi (hX.stageLocalData_of_mem hL 𝔫 hi hb).symm rfl rfl
  · rw [hX.stageLocalData_of_notMem hL 𝔫 hi hb, Data.gauge_apply_of_le _ _ ℓ.ord_le, cubeData_gauge]
    exact Data.gauge_apply_congr hi (hX.stageLocalData_of_notMem hL 𝔫 hi hb).symm (hw _ h₁)
      (hw _ h₂)

/-- **At a bond of `T^{(i)}` which meets the domain `i` of the localised sequence and has no end in
its next domain, the data of `U^{(l)}_{n,X}` at `V^w` are those at `V` transformed by `w'`** (Core,
the proof of `lem:stage-invariance`(i): "the data transforms at its sites by covariance of the
averages").  Either the bond belongs to the layer `i` of the `l`-th sequence, or it has an end
outside the domain `Ω_{i+1}(X)` of the minimal sequence of `X`, and then none in `X \ Ω_n`
(`notMem_bondsMeeting_of_notMem_minimalDomain`). -/
theorem stageLocalData_gauge_apply (l : ℕ)
    (hw : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n,
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    (W : Data G C.toScales) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi ((hX.stageLocalSeq hL 𝔫 l).Ω i))
    (hb₁ : (C.cells i hi).centre b.2 ∉ (hX.stageLocalSeq hL 𝔫 l).Ω (i + 1))
    (hb₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∉ (hX.stageLocalSeq hL 𝔫 l).Ω (i + 1)) :
    hX.stageLocalData hL 𝔫 l (W.gauge w) i b.1 b.2 =
      (hX.stageLocalData hL 𝔫 l W).gauge ((hX.stageLocalSeq hL 𝔫 l).cellGauge w) i b.1 b.2 := by
  by_cases hl : b ∈ (hX.stageSeq hL l).layerBonds i hi
  · rw [hX.stageLocalData_of_mem hL 𝔫 hi hl]
    exact Data.gauge_apply_congr hi (hX.stageLocalData_of_mem hL 𝔫 hi hl).symm
      (DomainSeq.cellGauge_centre_of_notMem w hi hb₁).symm
      (DomainSeq.cellGauge_centre_of_notMem w hi hb₂).symm
  have hmeet : b ∈ C.bondsMeeting i hi ((hX.stageSeq hL l).Ω i) :=
    Scales.bondsMeeting_mono (DomainSeq.localisedSeq_Ω_subset i) hb
  rw [DomainSeq.mem_layerBonds, not_and, not_and_or, not_not, not_not] at hl
  have hl := hl (Scales.mem_bondsMeeting.1 hmeet)
  have hin : i < n := by
    by_contra h
    have h0 : (hX.stageSeq hL l).Ω (i + 1) = ∅ := by
      rw [stageSeq_Ω]
      rcases le_or_gt (i + 1) (P.oldOrder n + l) with h' | h'
      · rw [stageΩ_of_le h', reducedΩ_of_gt (by omega)]
      · rw [stageΩ_of_gt h', ℓ.Ω_of_lt _ (by omega)]
    rw [h0] at hl
    exact hl.elim (notMem_empty _) (notMem_empty _)
  have hΩ : (hX.stageLocalSeq hL 𝔫 l).Ω (i + 1) = (hX.stageSeq hL l).Ω (i + 1) ∩
      minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X)
        (i + 1) :=
    DomainSeq.localisedSeq_Ω_of_le hin
  rw [hΩ, mem_inter, not_and] at hb₁ hb₂
  have h := hX.notMem_bondsMeeting_of_notMem_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hin hi
    (hl.imp hb₁ hb₂)
  rw [Scales.mem_bondsMeeting, not_or] at h
  exact hX.stageLocalData_gauge_apply_of_notMem hL 𝔫 l hw W hi h.1 h.2

/-- **The data of `U^{(l)}_{n,X}` at `V^w` agree with those at `V` transformed by `w'` on the bonds
of the layers of the localised sequence** (Core, the proof of `lem:stage-invariance`(i)). -/
theorem eqOnLayers_stageLocalData_gauge (l : ℕ)
    (hw : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n,
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    (W : Data G C.toScales) :
    (hX.stageLocalData hL 𝔫 l (W.gauge w)).EqOnLayers (hX.stageLocalSeq hL 𝔫 l) univ
      ((hX.stageLocalData hL 𝔫 l W).gauge ((hX.stageLocalSeq hL 𝔫 l).cellGauge w)) :=
  ⟨fun _ hi _ hb _ _ ↦
    let ⟨hm, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
    hX.stageLocalData_gauge_apply hL 𝔫 l hw W hi (Scales.mem_bondsMeeting.2 hm) h₁ h₂⟩

/-- **The data of `U^{(l)}_{n,X}` at `V^w` agree with those at `V` transformed by `w'` where the
localised problem on `X` reads them** (Core, the proof of `lem:stage-invariance`(i)). -/
theorem eqOnProblem_stageLocalData_gauge (l : ℕ)
    (hw : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n,
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    (W : Data G C.toScales) :
    (hX.stageLocalData hL 𝔫 l (W.gauge w)).EqOnProblem (hX.stageLocalSeq hL 𝔫 l)
      (ℓ.componentSupport X)
      ((hX.stageLocalData hL 𝔫 l W).gauge ((hX.stageLocalSeq hL 𝔫 l).cellGauge w)) := by
  refine hX.eqOnProblem_componentSupport hL 𝔫 (hX.eqOnLayers_stageLocalData_gauge hL 𝔫 l hw W) fun b
      hb ↦ ?_
  obtain ⟨h₁, h₂⟩ := hX.notMem_sdiff_Ω_of_notMem_bondsIn hb
  rw [Data.background_apply, Data.background_apply]
  exact hX.stageLocalData_gauge_apply_of_notMem hL 𝔫 l hw W (Nat.zero_le _)
    (b := (b.1, b.2.cast C.cellNum_zero.symm))
    (fun h ↦ h₁ ((congrArg (· ∈ _) (C.centre_cells_zero_cast b.2)).mp h))
    fun h ↦ h₂ ((congrArg (· ∈ _) (C.centre_cells_zero_cast_add_unit b.2 b.1)).mp h)

/-- **The regularity of the data of `U^{(l)}_{n,X}` is invariant** (Core, the proof of
`lem:stage-invariance`(iii): "the regularity tests are invariant"), on the support `X` and with
every constant, if `2L ≤ 27 M_c`: it reads the data on the bonds of the layers only
(`Data.EqOnLayers.isRegularData_iff_of_univ`). -/
theorem isRegularData_stageLocalData_gauge_iff (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc) (l : ℕ)
    (hw : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n,
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    (W : Data G C.toScales) (ε : ℝ) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 l) (ℓ.componentSupport X)
        (hX.stageLocalData hL 𝔫 l (W.gauge w)) ε ↔
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 l) (ℓ.componentSupport X)
        (hX.stageLocalData hL 𝔫 l W) ε :=
  ((hX.eqOnLayers_stageLocalData_gauge hL 𝔫 l hw W).isRegularData_iff_of_univ hRM).trans
    (isRegularData_gauge_iff _ _ _ _ _ _)

include hX in
/-- **`𝗀_j` is invariant** (Core, the proof of `lem:stage-invariance`(iii)) under a gauge
transformation of `T^{(0)}` which has the same value at the points of `T^{(j)}` of a block of a
point of `T^{(j+1)}` in `D_j`: it conjugates the tree transports. -/
theorem stageGaugeFixing_gauge {j : ℕ} (hj : j < n)
    (hD : ∀ x ∈ ℓ.stageDomain P.toOperationParams X j,
      w ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre
          ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x)) =
        w ((C.cells j (hj.trans_le ℓ.ord_le).le).centre
          ((C.cells j (hj.trans_le ℓ.ord_le).le).cubeOf x)))
    (W : Data G C.toScales) :
    ℓ.stageGaugeFixing P.toOperationParams X 𝔫 j hj (W.gauge w) =
      ℓ.stageGaugeFixing P.toOperationParams X 𝔫 j hj W := by
  have hk : j + 1 ≤ C.k := hj.trans_le ℓ.ord_le
  rw [stageGaugeFixing, stageGaugeFixing, Data.gauge_apply_of_le _ _ (Nat.le_of_succ_le hk)]
  refine 𝔫.𝔱.gaugeFixingWeight_gauge_of_blockCentre _ _ _ _ fun z hz ↦ ?_
  have hzc := CubeGrid.cubeOf_centre_eq_parent
    (Scales.cells_side_dvd_cells (Nat.le_of_succ_le hk) hk j.le_succ) z
  have hy := (mem_inter.1 (mem_stageGaugePoints.1 (Scales.mem_offCentrePoints.1 hz).1)).1
  have hDj := (hX.isUnion_stageDomain hj).of_dvd (C.cells_side_dvd_pi _)
  have h := hD ((C.cells j (Nat.le_of_succ_le hk)).centre z)
    ((hDj.mem_iff_centre _).2 (by rwa [hzc]))
  rw [hzc] at h
  exact (congrArg w (Scales.centre_cubeOf_centre _ hk j.le_succ _)).trans
    (h.trans (congrArg w (Scales.centre_cubeOf_centre _ _ le_rfl z)))

end Data

/-! ### The minimiser and the functions of the stages -/

section Functions

variable [CompactSpace G.carrier] [NeZero N] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {w : Site C.size → G.carrier} {l : ℕ} {B₃ : ℝ}

/-- **`lem:stage-invariance`(i), for the localised configurations** (Core), at a gauge
transformation `w` of `T^{(0)}`: `U^{(l)}_{n,X}(V^w) = U^{(l)}_{n,X}(V)^{w'}` where
`U^{(l)}_{n,X}(V)` is defined, if `w` is constant on the blocks of the points of `T^{(n)}` off
`X \ Ω_n`.  This is `lem:problem-covariance` with the uniqueness of the minimal configuration in the
axial gauge: the data transform by `w'` where the problem reads them
(`eqOnProblem_stageLocalData_gauge`), and `w'` keeps the axial gauge
(`DomainSeq.IsAxialGauge.gauge_cellGauge`). -/
theorem stageMinimiser_gauge
    (H : (hX.stageLocalSeq hL 𝔫 l).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (hw : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n,
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    {W : Data G C.toScales} (hW : hX.IsStageRegular hL 𝔫 l W) :
    hX.stageMinimiser hL 𝔫 l (W.gauge w) =
      (hX.stageMinimiser hL 𝔫 l W).gauge ((hX.stageLocalSeq hL 𝔫 l).cellGauge w) := by
  rw [hX.stageMinimiser_eq hL 𝔫 H, hX.stageMinimiser_eq hL 𝔫 H,
    axialMinimiser_congr ((hX.isRegularData_stageLocalData_gauge_iff hL 𝔫 H.two_mul_L_le l hw W
        _).trans (isRegularData_gauge_iff _ _ _ _ _ _).symm)
      (hX.eqOnProblem_stageLocalData_gauge hL 𝔫 l hw W)]
  exact H.axialMinimiser_gauge hW _ fun _ hF ↦ hF.gauge_cellGauge w

omit [CompactSpace G.carrier] [NeZero N] in
/-- The transformation which is `w` in `X` and `id` off `X` is constant on the blocks of the points
of `T^{(n)}` off `X \ Ω_n` if `w` is in `X ∩ Ω_n`. -/
theorem mulIndicator_apply_centre
    (hw : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.Ω n →
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x) :
    ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n,
      Set.mulIndicator ((C.pi n ℓ.ord_le).unionSites X) w
          ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) =
        Set.mulIndicator ((C.pi n ℓ.ord_le).unionSites X) w x := by
  classical
  intro x hx
  have hU : (C.cells n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X) :=
    (CubeGrid.isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
  · rw [Set.mulIndicator_of_mem (mem_coe.2 hxX),
      Set.mulIndicator_of_mem (mem_coe.2 ((hU.mem_iff_centre x).1 hxX))]
    exact hw x hxX (by_contra fun h ↦ hx (mem_sdiff.2 ⟨hxX, h⟩))
  · rw [Set.mulIndicator_of_notMem (mt mem_coe.1 hxX),
      Set.mulIndicator_of_notMem (mt mem_coe.1 (mt (hU.mem_iff_centre x).2 hxX))]

/-- **`χ^{(l)}_X` is invariant** (Core, `lem:stage-invariance`(iii)) under a gauge transformation
`w` of `T^{(0)}` which is constant on the blocks of the points of `T^{(n)}` in `X ∩ Ω_n`, as a
function of `V^{(l)}`: the configuration `U^{(l)}_{n,X}` transforms by `w'`
(`stageMinimiser_gauge`), and the tests read its plaquettes. -/
theorem cascadeFunction_gauge
    (H : (hX.stageLocalSeq hL 𝔫 l).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (hw : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.Ω n →
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    (W : Data G C.toScales) :
    hX.cascadeFunction hL 𝔫 l (W.gauge w) = hX.cascadeFunction hL 𝔫 l W := by
  classical
  rw [← ((hX.dependsOnBonds_cascadeFunction hL 𝔫 l).mono
    dataBonds_subset_bondsUpTo).apply_gauge_mulIndicator w W]
  have hv := mulIndicator_apply_centre hw
  have hreg : hX.IsStageRegular hL 𝔫 l
      (W.gauge (Set.mulIndicator ((C.pi n ℓ.ord_le).unionSites X) w)) ↔
        hX.IsStageRegular hL 𝔫 l W :=
    hX.isRegularData_stageLocalData_gauge_iff hL 𝔫 H.two_mul_L_le l hv W _
  simp only [cascadeFunction]
  refine prod_congr rfl fun i _ ↦ congrArg (fun f ↦ softProduct _ _ f _) (funext fun c ↦ ?_)
  simp only [cascadeTest, hreg]
  split_ifs with hW
  · refine sup_congr rfl fun p hp ↦ ?_
    rcases eq_or_ne (ℓ.cascadeThreshold P X 𝔫.ε l p) ⊤ with htop | htop
    · rw [htop, ENNReal.div_top, ENNReal.div_top]
    have hpX := mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 (mem_filter.1 hp).1).1,
        hX.plaqCorners_subset_componentSupport htop⟩
    rw [stageMinimiser_gauge H hv hW, SupportField.plaqDev_extend_congr 1 (GField.gauge 1 _) _ hpX,
      SupportField.extend_gauge, plaqDev_gauge]
  · rfl

omit [NeZero N] in
/-- **`𝟏^{(l+1)}_X` is invariant** (Core, the proof of `lem:stage-invariance`(iii): "the regularity
tests are invariant") under a gauge transformation of `T^{(0)}` which is constant on the blocks of
the points of `T^{(n)}` in `X ∩ Ω_n`, as a function of `V^{(l)}`, if `2L ≤ 27 M_c`. -/
theorem stageRegularIndicator_gauge (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc)
    (hl : P.oldOrder n + l < n)
    (hw : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.Ω n →
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    (W : Data G C.toScales) :
    hX.stageRegularIndicator hL 𝔫 l hl (W.gauge w) = hX.stageRegularIndicator hL 𝔫 l hl W := by
  classical
  rw [← ((hX.dependsOnBonds_stageRegularIndicator hL 𝔫 l hl).mono
    dataBonds_subset_bondsUpTo).apply_gauge_mulIndicator w W]
  unfold stageRegularIndicator
  rw [stageNext_gauge]
  exact ite_congr (propext (hX.isRegularData_stageLocalData_gauge_iff hL 𝔫 hRM _
    (mulIndicator_apply_centre hw) _ _)) (fun _ ↦ rfl) fun _ ↦ rfl

/-- **`φ_l = χ^{(l+1)}_X 𝟏^{(l+1)}_X` is invariant** (Core, `lem:stage-invariance`(iii)) under a
gauge transformation of `T^{(0)}` which is constant on the blocks of the points of `T^{(n)}` in
`X ∩ Ω_n`, as a function of `V^{(l)}`. -/
theorem stageFactor_gauge
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (hl : P.oldOrder n + l < n)
    (hw : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.Ω n →
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    (W : Data G C.toScales) :
    hX.stageFactor hL 𝔫 l hl (W.gauge w) = hX.stageFactor hL 𝔫 l hl W := by
  rw [stageFactor, stageFactor, stageRegularIndicator_gauge H'.two_mul_L_le hl hw,
    stageNext_gauge, cascadeFunction_gauge H' hw]

/-- **The reference field `V^{(j)}_X` transforms by `w'`** (Core, the proof of
`lem:stage-invariance`(iii)), where `U^{(l+1)}_{n,X}` is defined, by the covariance of the averages
(`lem:average`(iii)). -/
theorem stageReferenceField_gauge
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (hl : P.oldOrder n + l < n)
    (hw : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n,
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    {W : Data G C.toScales} (hW : hX.IsStageRegular hL 𝔫 (l + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + l) hl W)) :
    hX.stageReferenceField hL 𝔫 l hl (W.gauge w) =
      (hX.stageReferenceField hL 𝔫 l hl W).gauge fun y ↦
        (hX.stageLocalSeq hL 𝔫 (l + 1)).cellGauge w
          ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).centre y) := by
  set W' := ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + l) hl W
  have hB := (hX.eqOnProblem_stageLocalData_gauge hL 𝔫 (l + 1) hw W').background
  rw [Data.background_gauge] at hB
  rw [stageReferenceField, stageReferenceField, stageNext_gauge, stageMinimiser_gauge H' hw hW,
    SupportField.extend_congr_background hB, SupportField.extend_gauge, fieldAverage_gauge]

omit [CompactSpace G.carrier] [NeZero N] in
/-- **`w' = w` at the ends of the bonds of `D^*_j`**, for the sequence of the stage after `j`, if
`w` has the same value at the points of `T^{(j)}` of a block of a point of `T^{(j+1)}` in `D_j`: an
end lies in the layer `j + 1` of this sequence, where it lies in `D_j`, or in a lower one. -/
theorem cellGauge_centre_of_notMem_Ω (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (hl : P.oldOrder n + l < n)
    (hD : ∀ x ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + l),
      w ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).centre
          ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).cubeOf x)) =
        w ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).centre
          ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).cubeOf x)))
    {y : Site (C.cellNum (P.oldOrder n + l))}
    (hy : (C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).centre y ∉
      ℓ.Ω (P.oldOrder n + l + 1)) :
    (hX.stageLocalSeq hL 𝔫 (l + 1)).cellGauge w
        ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).centre y) =
      w ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).centre y) := by
  set D := hX.stageLocalSeq hL 𝔫 (l + 1)
  set x := (C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).centre y
  by_cases hx : x ∈ D.Ω (P.oldOrder n + l + 1)
  swap
  · exact DomainSeq.cellGauge_centre_of_notMem w _ hx
  have hxΩ : x ∈ ℓ.reducedΩ P.toOperationParams X (P.oldOrder n + l + 1) := by
    have h := DomainSeq.localisedSeq_Ω_subset _ hx
    rwa [stageSeq_Ω, stageΩ_of_le (by omega)] at h
  have hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X :=
    DomainSeq.localisedSeq_Ω_one_subset (D.Ω_anti (by omega) hx)
  -- the scale of `x` is `j + 1`
  have hsc : D.toDomSeq.sc x = P.oldOrder n + l + 1 := by
    refine le_antisymm (DomainSeq.sc_le_of_notMem fun h ↦ hy ?_)
      ((D.toDomSeq.mem_iff _ _).1 (D.mem_toDomSeq_Ω.2 hx))
    have h := DomainSeq.localisedSeq_Ω_subset _ h
    rw [stageSeq_Ω, stageΩ_of_gt (by omega)] at h
    exact ℓ.toDomainSeq.Ω_anti (Nat.le_succ _) h
  have hbc : SmallFieldBlocks.bc D.toDomSeq x =
      (C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).centre
        ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).cubeOf x) := by
    rw [SmallFieldBlocks.bc, hsc]
    exact (C.centre_cubeOf_cells _ _ x).symm
  refine (congrArg w hbc).trans ((hD x (mem_inter.2 ⟨hxX, mem_sdiff.2 ⟨hxΩ, hy⟩⟩)).trans ?_)
  exact congrArg w (Scales.centre_cubeOf_centre _ _ le_rfl y)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The transformation which is `w` in `X` and `id` off `X` has the same value at the points of
`T^{(j)}` of a block of a point of `T^{(j+1)}` in `D_j ⊂ X` if `w` has. -/
theorem mulIndicator_apply_centre_of_mem_stageDomain (hl : P.oldOrder n + l < n)
    (hD : ∀ x ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + l),
      w ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).centre
          ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).cubeOf x)) =
        w ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).centre
          ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).cubeOf x))) :
    ∀ x ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + l),
      Set.mulIndicator ((C.pi n ℓ.ord_le).unionSites X) w
          ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).centre
            ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).cubeOf x)) =
        Set.mulIndicator ((C.pi n ℓ.ord_le).unionSites X) w
          ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).centre
            ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).cubeOf x)) := by
  classical
  intro x hx
  have hU (i : ℕ) (hi : i ≤ n) : (C.cells i (hi.trans ℓ.ord_le)).IsUnion
      ((C.pi n ℓ.ord_le).unionSites X) :=
    (CubeGrid.isUnion_unionSites _).of_dvd ((Scales.cells_side_dvd_cells _ ℓ.ord_le hi).trans
      (C.cells_side_dvd_pi ℓ.ord_le))
  have hxX := (mem_inter.1 hx).1
  rw [Set.mulIndicator_of_mem (mem_coe.2 (((hU _ hl).mem_iff_centre x).1 hxX)),
    Set.mulIndicator_of_mem (mem_coe.2 (((hU _ hl.le).mem_iff_centre x).1 hxX))]
  exact hD x hx

/-- **`𝗀_jψ_j` is invariant** (Core, `lem:stage-invariance`(iii)), `j = h + l`, as a function of
`V^{(l)}` at a fixed outer variable, under a gauge transformation `w` of `T^{(0)}` which is constant
on the blocks of the points of `T^{(n)}` in `X ∩ Ω_n` and has the same value at the points of
`T^{(j)}` of a block of a point of `T^{(j+1)}` in `D_j`: "it conjugates the tree transports and
transforms the field and its reference at both ends of each bond, so the deviation and the logarithm
transform by conjugation at the starting site". -/
theorem stageWeight_gauge
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (hl : P.oldOrder n + l < n)
    (hw : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.Ω n →
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    (hD : ∀ x ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + l),
      w ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).centre
          ((C.cells (P.oldOrder n + l + 1) (hl.trans_le ℓ.ord_le)).cubeOf x)) =
        w ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).centre
          ((C.cells (P.oldOrder n + l) (hl.trans_le ℓ.ord_le).le).cubeOf x)))
    (W : Data G C.toScales) (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    hX.stageWeight hL 𝔫 l hl (W.gauge w) A = hX.stageWeight hL 𝔫 l hl W A := by
  classical
  have hj := hl.trans_le ℓ.ord_le
  rw [← ((hX.dependsOnBonds_stageWeight hL 𝔫 l hl A).mono
    dataBonds_subset_bondsUpTo).apply_gauge_mulIndicator w W]
  have hv := mulIndicator_apply_centre hw
  have hvD := mulIndicator_apply_centre_of_mem_stageDomain hl hD
  set v := Set.mulIndicator (((C.pi n ℓ.ord_le).unionSites X : Finset _) : Set (Site C.size)) w
  set W' := ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + l) hl W
  have hreg : hX.IsStageRegular hL 𝔫 (l + 1) (W'.gauge v) ↔ hX.IsStageRegular hL 𝔫 (l + 1) W' :=
    hX.isRegularData_stageLocalData_gauge_iff hL 𝔫 H'.two_mul_L_le _ hv W' _
  -- on the bonds of `D^*_j` the reference field transforms as the field does
  have href (hW : hX.IsStageRegular hL 𝔫 (l + 1) W') :
      ∀ b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + l) hl,
        hX.stageReferenceField hL 𝔫 l hl (W.gauge v) b.1 b.2 =
          (hX.stageReferenceField hL 𝔫 l hl W).gauge
            (fun y ↦ v ((C.cells (P.oldOrder n + l) hj.le).centre y)) b.1 b.2 := fun b hb ↦ by
    have hb := (mem_stageFineBonds.1 (stageStarBonds_subset _ hl hb)).2
    rw [Scales.mem_bondsMeeting, not_or] at hb
    rw [stageReferenceField_gauge H' hl hv hW]
    exact congrArg₂ (fun g g' ↦ g * hX.stageReferenceField hL 𝔫 l hl W b.1 b.2 * g'⁻¹)
      (hX.cellGauge_centre_of_notMem_Ω hL 𝔫 hl hvD hb.1)
      (hX.cellGauge_centre_of_notMem_Ω hL 𝔫 hl hvD hb.2)
  have hWv : W.gauge v (P.oldOrder n + l) = (W (P.oldOrder n + l)).gauge
      fun y ↦ v ((C.cells (P.oldOrder n + l) hj.le).centre y) := Data.gauge_apply_of_le _ _ hj.le
  have hdev : hX.stageDeviationTest hL 𝔫 l hl (W.gauge v) = hX.stageDeviationTest hL 𝔫 l hl W := by
    simp only [stageDeviationTest, stageNext_gauge]
    refine ite_congr (propext hreg) (fun hW ↦ ?_) fun _ ↦ rfl
    rw [stageDeviation, stageDeviation, hWv, bondsDeviation_congr (fun _ _ ↦ rfl) (href hW),
      bondsDeviation_gauge]
  have hcoord : hX.stageCoordinateTest hL 𝔫 l hl (W.gauge v) =
      hX.stageCoordinateTest hL 𝔫 l hl W := by
    unfold stageCoordinateTest
    rw [hdev]
    refine ite_congr (propext (and_congr_right fun h0 ↦ forall₂_congr fun b hb ↦ ?_))
      (fun _ ↦ rfl) fun _ ↦ rfl
    have hW : hX.IsStageRegular hL 𝔫 (l + 1) W' :=
      by_contra fun h ↦ h0 (hX.stageDeviationTest_of_not_isStageRegular hL 𝔫 h)
    rw [hWv, bondLog_congr rfl (href hW b hb), norm_bondLog_gauge]
  rw [stageWeight, stageWeight, stageTestFactor, stageTestFactor, hdev, hcoord,
    hX.stageGaugeFixing_gauge 𝔫 hl hvD]

end Functions

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
