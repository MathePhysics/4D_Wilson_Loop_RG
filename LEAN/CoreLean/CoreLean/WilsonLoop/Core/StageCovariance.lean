module

public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.StageLocality

/-!
# The transformations of the stages of the operation on the fine lattice

The group `𝒢_j` of the gauge fixing of a stage acts on the data by the transformation `ũ` of
`T^{(0)}` which is `u(x_j)` on the block `B^j(x_j)` of a point `x_j ∈ 𝖯'_j`
(`Label.stageGaugeTransform`).  This file collects where `ũ` is constant and where it is `1` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:stage-invariance`), the place of the
sets `W_j^{∼k}` in the minimal sequence of the component, and the behaviour of the gauge fixing and
of the deviation of two fields under a gauge transformation.

The covariance of the functions of the stages is proved in `Core/StageCellGauge.lean` for any gauge
transformation of `T^{(0)}` with two properties, and `lem:stage-invariance`(i) and (iii) are deduced
in `Core/StageInvariance.lean`.

## The geometry

At a bond of a layer of the localised sequence `{Ω^{(l)}_i ∩ Ω_i(X)}` which is not a bond of the
layer of the sequence `{Ω^{(l)}_i}` the data of `U^{(l)}_{n,X}` are the averages
`M^i(Q^{s*}_n V_n)` of the straight extension of `V_n`.  Such a bond has an end in
`Ω^{(l)}_{i+1} \ Ω_{i+1}(X)`, near the boundary of `X` (the remark after `def:minimal-sequence`,
`subset_minimalDomain_of_distGE_two_mul`, with `M₁ ≤ M_c`).  The set `W_j^{∼9}` lies at a distance
`M R_{j+1} a_{j+1}` from the complement of `X ⊇ W_j^{∼10}`, and `M ≥ L² M_c` compares the two
distances: `W_j^{∼9}` lies in the domains `Ω_{i+1}(X)`, `i ≤ j`, away from these bonds
(`IsSmallOld.oldNbhd_subset_minimalDomain`).

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_subset_minimalDomain`: `W_j^{∼k} ⊂ Ω_{i+1}(X)` for
  `k ≤ 9`, `i ≤ j`, `h ≤ j < n`.
* `CoreLean.WilsonLoop.Label.stageBlockGauge_centre_cubeOf`: `ũ` is constant on the blocks `B^i`,
  `i ≤ j`; `.stageBlockGauge_eq_one_of_mem_Ω`, `.stageBlockGauge_eq_one_of_lt_oldOrder`: where `ũ`
  is `1`.
* `CoreLean.WilsonLoop.TransportRule.gaugeFixingWeight_gauge_of_blockCentre`,
  `CoreLean.WilsonLoop.bondsDeviation_gauge`: the gauge fixing is invariant under a transformation
  constant on the blocks of the points of `𝖯'`, and the largest deviation of two fields under a
  common transformation (for `lem:stage-invariance`(iii), the weights `𝗀_iψ_i`, `i < j`).

## Implementation notes

* `TransportRule.gaugeFixingWeight_gauge_of_blockCentre` and `bondsDeviation_gauge` belong next to
  `TransportRule.gaugeFixingWeight` (`Core/StepWeights.lean`) and `bondDeviation_gauge`
  (`Core/DeviationTest.lean`), modules with many downstream modules.

## References

* Core, `lem:stage-invariance` and its proof, `lem:preparatory-geometry`(iv),
  `def:minimal-sequence` and the remark after it, `def:localised-sequence`,
  `eq:gauge-fixing-function`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Two invariances of the pieces of the weights -/

section Pieces

variable {G : GaugeGroup N}

/-- **The largest deviation of two gauge fields on a set of bonds is invariant under a common gauge
transformation** (`bondDeviation_gauge`). -/
theorem bondsDeviation_gauge {m : ℕ} (B : Finset (Fin 4 × Site m)) (V W : GField G m)
    (u : Site m → G.carrier) : bondsDeviation B (V.gauge u) (W.gauge u) = bondsDeviation B V W :=
  sup_congr rfl fun b _ ↦ bondDeviation_gauge V W u b

section GaugeFixingWeight

variable {S : Scales} (𝔱 : TransportRule G S) {j : ℕ} {hj : j + 1 ≤ S.k}
  (P : Finset (S.cells (j + 1) hj).Idx) (V : GField G (S.cellNum j))
  {u : Site (S.cellNum j) → G.carrier}

/-- **A transport `V(y, z)` is conjugated by a gauge transformation which has the same value at `z`
and at the centre `y` of its block** (Core, `def:transports`). -/
theorem TransportRule.coe_transport_gauge_of_blockCentre {z : Site (S.cellNum j)}
    (hu : u (S.blockCentre j hj z) = u z) :
    ((𝔱.transport j hj (V.gauge u) z : G.carrier) : GLN) =
      (u z : GLN) * 𝔱.transport j hj V z * (u z : GLN)⁻¹ := by
  rw [𝔱.transport_gauge, hu]
  simp

/-- **`𝐆(𝖯, V)` is invariant under the gauge transformations which are constant on the blocks of the
points of `𝖯'`** (Core, `eq:gauge-fixing-function`): the traces of the transports are. -/
theorem TransportRule.gaugeFixingFunction_gauge_of_blockCentre
    (hu : ∀ z ∈ S.offCentrePoints j hj P, u (S.blockCentre j hj z) = u z) :
    𝔱.gaugeFixingFunction j hj P (V.gauge u) = 𝔱.gaugeFixingFunction j hj P V :=
  sum_congr rfl fun z hz ↦ by
    rw [𝔱.coe_transport_gauge_of_blockCentre V (hu z hz)]
    simp only [ntr, Units.val_mul]
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]

/-- **`χ_Ax(𝖯, V)` is invariant under the gauge transformations which are constant on the blocks of
the points of `𝖯'`** (Core, `eq:gauge-fixing-function`): the operator norm is invariant under
conjugation by unitary matrices. -/
theorem TransportRule.axialCutoff_gauge_of_blockCentre (ε : ℝ)
    (hu : ∀ z ∈ S.offCentrePoints j hj P, u (S.blockCentre j hj z) = u z) :
    𝔱.axialCutoff j hj ε P (V.gauge u) = 𝔱.axialCutoff j hj ε P V :=
  prod_congr rfl fun z hz ↦ by
    have h : (((𝔱.transport j hj (V.gauge u) z : G.carrier) : GLN) : Mat) - 1 =
        Ad (u z : GLN) ((((𝔱.transport j hj V z : G.carrier) : GLN) : Mat) - 1) := by
      rw [𝔱.coe_transport_gauge_of_blockCentre V (hu z hz)]
      simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    simp only [Set.indicator, Set.mem_ofPred_eq, h, SmallPlaquettes.norm_Ad_unitary G (u z).2,
      Pi.one_apply]

/-- **The weight of the gauge fixing is invariant under the gauge transformations which are constant
on the blocks of the points of `𝖯'`** (Core, `def:transports`, `eq:gauge-fixing-function`, the proof
of `lem:stage-invariance`(iii): "for `i < j` the transformation is constant on each block of the
fixing at `i`; it conjugates its tree transports"). -/
theorem TransportRule.gaugeFixingWeight_gauge_of_blockCentre [CompactSpace G.carrier] (g ε : ℝ)
    (P : Finset (S.cells (j + 1) hj).Idx) (V : GField G (S.cellNum j))
    (hu : ∀ z ∈ S.offCentrePoints j hj P, u (S.blockCentre j hj z) = u z) :
    𝔱.gaugeFixingWeight j hj g ε P (V.gauge u) = 𝔱.gaugeFixingWeight j hj g ε P V := by
  rw [gaugeFixingWeight, gaugeFixingWeight, 𝔱.axialCutoff_gauge_of_blockCentre P V ε hu,
    𝔱.gaugeFixingFunction_gauge_of_blockCentre P V hu]

end GaugeFixingWeight

end Pieces

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-! ### Where `ũ` is `1` -/

section Support

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **`ũ` of a stage `j` is constant on the cells of `T^{(i)}`, `i ≤ j`**: its value at a point is
its value at the centre of the cell of `T^{(i)}` of the point. -/
theorem stageBlockGauge_centre_cubeOf {i j : ℕ} (hi : i ≤ C.k) {hj : j < n} (hij : i ≤ j)
    (v : ℓ.stageGaugeSites P X j hj → G.carrier) (x : Site C.size) :
    ℓ.stageBlockGauge P X j hj v ((C.cells i hi).centre ((C.cells i hi).cubeOf x)) =
      ℓ.stageBlockGauge P X j hj v x := by
  simp only [stageBlockGauge, CubeGrid.blockConst]
  rw [Scales.cubeOf_centre_cubeOf hi (hj.trans_le ℓ.ord_le).le hij]

/-- **`ũ` is `1` for `j < h`**: then `D_j = ∅` (`stageDomain_eq_empty_of_lt`), and `𝖯_j` is
empty. -/
theorem stageBlockGauge_eq_one_of_lt_oldOrder {j : ℕ} {hj : j < n} (hjh : j < P.oldOrder n)
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (x : Site C.size) :
    ℓ.stageBlockGauge P X j hj u x = 1 :=
  stageBlockGauge_eq_one_of_notMem_of_isUnion CubeGrid.isUnion_empty
    (by rw [stageDomain_eq_empty_of_lt hjh, empty_inter]) u (notMem_empty x)

/-- **`ũ` is `1` on `Ω_{j+1}`**: the points of `𝖯_j` lie in `D_j`, which does not meet `Ω_{j+1}`,
a union of cells of `T^{(j+1)}`. -/
theorem stageBlockGauge_eq_one_of_mem_Ω {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) {x : Site C.size} (hx : x ∈ ℓ.Ω (j + 1)) :
    ℓ.stageBlockGauge P X j hj u x = 1 :=
  stageBlockGauge_eq_one_of_notMem_of_isUnion
    (ℓ.toDomainSeq.isUnion_cells (hj.trans_le ℓ.ord_le)).compl
    (fun _ hy ↦ mem_compl.2 (mem_sdiff.1 (mem_inter.1 (mem_inter.1 hy).1).2).2) u
    (fun h ↦ mem_compl.1 h hx)

/-- **`W_j^{∼k}` lies in the domains `Ω_{i+1}(Y)`, `i ≤ j`, of the minimal sequence of every set
`Y ⊇ W_j^{∼(k+1)}`** (Core, `lem:preparatory-geometry`(iv) and the remark after
`def:minimal-sequence`), for `j < n`, `M₁ ≤ M_c` and `M ≥ L² M_c`: `W_j^{∼k}` lies at the distance
`M R_{j+1} a_{j+1}` from the complement of `W_j^{∼(k+1)}`, at least `2 (27 + L) M_c a_i`. -/
theorem oldNbhd_subset_minimalDomain_of_subset {k : ℕ} (hL : 28 ≤ C.L) {eMc M₁ : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i j : ℕ} (hjn : j < n) (hij : i ≤ j)
    {Y : Finset (Site C.size)} (hY : ℓ.oldNbhd X j (k + 1) ⊆ Y) :
    ℓ.oldNbhd X j k ⊆ minimalDomain C.toScales eMc M₁ Y (i + 1) := by
  have hk : j + 1 ≤ C.k := hjn.trans_le ℓ.ord_le
  refine subset_minimalDomain_of_distGE_two_mul hM₁ (by have := C.eM_le_mT; omega) ?_
  refine ((distGE_oldNbhd hjn k 1).symm).mono ?_ (compl_subset_compl.2 hY) Subset.rfl
  have hL28 : 27 + C.L ≤ C.L ^ 2 := by nlinarith
  have hM : (27 + C.L) * C.L ^ eMc ≤ C.M :=
    calc (27 + C.L) * C.L ^ eMc ≤ C.L ^ 2 * C.L ^ eMc := Nat.mul_le_mul_right _ hL28
      _ = C.L ^ (eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos heMc
  have hR : 2 * C.L ^ (i + 1 - 1) ≤ C.R (j + 1) * C.L ^ (j + 1) :=
    calc 2 * C.L ^ (i + 1 - 1) ≤ C.L * C.L ^ j :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right C.L_pos (by omega))
      _ = C.L ^ (j + 1) := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  calc 2 * (27 + C.L) * C.L ^ eMc * C.L ^ (i + 1 - 1)
      = (27 + C.L) * C.L ^ eMc * (2 * C.L ^ (i + 1 - 1)) := by ring
    _ ≤ C.M * (C.R (j + 1) * C.L ^ (j + 1)) := by gcongr
    _ = 1 * (C.M * C.R (j + 1) * C.L ^ (j + 1)) := by ring

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **`W_j^{∼k}`, `k ≤ 9`, lies in the domains `Ω_{i+1}(X)`, `i ≤ j`, of the minimal sequence of
`X`** (Core, `lem:preparatory-geometry`(iv) and the remark after `def:minimal-sequence`), for
`h ≤ j < n`, `M₁ ≤ M_c` and `M ≥ L² M_c` (`oldNbhd_subset_minimalDomain_of_subset`).  For `k = 8` it
is `D_j ⊂ Ω_{j+1}(X)` (`stageDomain_subset_oldNbhd`). -/
theorem oldNbhd_subset_minimalDomain {k : ℕ} (hk9 : k ≤ 9) (hL : 28 ≤ C.L) {eMc M₁ : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i j : ℕ} (hhj : P.oldOrder n ≤ j)
    (hjn : j < n) (hij : i ≤ j) :
    ℓ.oldNbhd X j k ⊆
      minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) (i + 1) :=
  oldNbhd_subset_minimalDomain_of_subset hL hM₁ heMc hjn hij
    (hX.oldNbhd_subset_unionSites hhj hjn (by omega))

/-- `D_j` is a union of cubes of `π_{j+1}`. -/
theorem isUnion_stageDomain {j : ℕ} (hj : j < n) :
    (C.pi (j + 1) (hj.trans_le ℓ.ord_le)).IsUnion (ℓ.stageDomain P X j) :=
  ((CubeGrid.isUnion_unionSites X).of_dvd (C.pi_side_dvd_pi_of_le hj ℓ.ord_le)).inter
    ((hX.isUnion_reducedΩ (hj.trans_le ℓ.ord_le)).sdiff
      (ℓ.toDomainSeq.isUnion (j + 1) (hj.trans_le ℓ.ord_le)))

end IsSmallOld

end Support

end Label

end WilsonLoop

end CoreLean
