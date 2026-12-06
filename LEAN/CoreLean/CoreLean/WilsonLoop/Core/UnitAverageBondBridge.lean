import CoreLean.RetainedUnitAverageBond
import CoreLean.RetainedUnitLinearisingGauge
import CoreLean.WilsonLoop.Core.UnitAverageFixedPoint

/-!
# Upstream's `lem:unit-average-bond` setting and ours: `BondHyp`, `normC`, `C̃`, `q_c`, `D̃`, `h`

Two formalisations of `lem:unit-average-bond` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) meet in the step of the Core:

* ours, on the unit lattice of a pair of lattices (`Site (L * m)` and its block lattice
  `Site m`, `Core/UnitAverage*.lean`), at a bond `c = (μ, y)` of the block lattice: the norm
  `blockNorm L c = ‖·‖_c`, the hypothesis `IsNearTrivialWith`, the objects `unitC = C̃`,
  `unitQc = q_c`, `unitD = D̃`, `unitH = h`;
* upstream's, in `CoreLean/RetainedUnit*.lean`, on a lattice `Site n` at the bond of length
  `2h + 1` from the fine site `y` in the direction `μ`: `normC`, `BondHyp`, `Ct`, `qc`, `Dt`,
  `iotaC` and `CoordSetting.hmap`.

This file identifies them, so that upstream's results (`RetainedUnit.step_bond_data`, the
coordinates of `RetainedStepSetting.lean`, the Jacobian of `RetainedFluctuationJacobian.lean`) can
be used with our API, and ours with upstream's.  The fine site is `scaleSite L y`, and `h = L / 2`
for an odd `L`.

## Main statements

* `CoreLean.RetainedUnit.lieSub_eq_lieSubmodule`: upstream's `RetainedUnit.lieSub hG`, the real
  subspace `𝔤` of `M_N(ℂ)`, is `GaugeGroup.lieSubmodule hG`, by definition.
* `CoreLean.RetainedUnit.restrictC_eq_restrictOn`, `normC_eq_supNormOn`, `deltaB_eq_single`:
  upstream's restriction to the bonds of `B¹(c)`, its norm `‖·‖_c` and its forms `δ_b Z` are
  `Form1.restrictOn`, `Form1.supNormOn` and `Form1.single` for the sites `InBc y h μ` of
  `B¹(c)`, on any lattice.
* `CoreLean.WalkLocal.retainedDivergenceSelectedFixed_spec`, `…_eq_of_existsUnique`: upstream's
  selected fixed point (the definition of `Dt`) is the unique fixed point in the ball, where there
  is one.
* `CoreLean.SequenceAverages.hS_eq_div_two`: upstream's half-width `hS S` is `L / 2`.
* `CoreLean.WilsonLoop.blockPair_eq_inBc`, `twoBlocks_scaleSite_eq_blockPair`,
  `blockNorm_eq_normC`, `unitCentralBond_eq_bZero`: the two blocks (as upstream's `InBc` and as
  its box `twoBlocks`), the norm `‖·‖_c` and the central bond `b_0(c)` of a bond of the block
  lattice;
  the `simp` lemmas `inBc_scaleSite_div_two`, `bZero_scaleSite_div_two` rewrite upstream's to ours.
* `CoreLean.WilsonLoop.r0_avgHoloRadius`, `a7_avgHoloRadius`, `Cul_avgHoloRadius`,
  `unitNearRadius_eq_r0_sq_div`: the numbers `r_0`, `a_7`, `C_ul`, `r_0²/(32L³)` of the lemma at
  `r_M = r_G/(16L)` (`avgHoloRadius`).
* `CoreLean.RetainedUnit.BondHyp.isNearTrivialWith_r0`, `BondHyp.isNearTrivialWith`,
  `CoreLean.WilsonLoop.bondHyp_iff_isNearTrivialWith`,
  `bondHyp_avgHoloRadius_iff_isNearTrivialWith`: **the hypothesis of the lemma**, upstream's
  `BondHyp` at `(scaleSite L y, L / 2)`, is `IsNearTrivialWith` together with the values of `A`
  in `𝔤^c` on the bonds of `B¹(c)`.
* `CoreLean.WilsonLoop.unitC_apply_eq_Ct`, `unitC_apply_eventuallyEq_Ct`, `unitC2_apply_eq_Ct2`,
  `IsNearTrivialWith.unitC_apply_eq_Ct`, `IsNearTrivialWith.unitC2_apply_eq_Ct2`: `C̃` and
  `C̃^{(2)}` are upstream's `Ct` and `Ct2` where the loops lie in the ball of radius `r_G`.
* `CoreLean.WilsonLoop.unitQc_eq_qc`, `single_comp_inverse_unitQc_eq_iotaC`: `q_c` is upstream's
  `qc`, and `δ_c (L q_c)⁻¹` is upstream's `iotaC`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.unitFixedMap_eq_Ct`,
  `IsNearTrivialWith.unitD_apply_eq_Dt`: the map `Φ_c` and the fixed point `D̃(B)(c)` are
  upstream's, for `‖B‖_c ≤ a_7`.
* `CoreLean.WilsonLoop.unitH_apply_eq_sum_iotaC`: `h μ = ∑_c ι_c μ(c)`, the formula of
  upstream's `CoordSetting.hmap`.

## Implementation notes

* **Same carriers.**  `blockPair L μ y` and `InBc (scaleSite L y) (L / 2) μ` are the same
  predicate, and `bondsIn (InBc y h μ)` is upstream's `BondBc y h μ`, by definition; the
  restrictions differ only in the decidability of the bonds (`if` against `Set.indicator`).
* **`𝔤^c`.**  Upstream's `BondHyp` asks that `A` have values in `𝔤^c` on the bonds of `B¹(c)`, as
  the Core does; our `IsNearTrivialWith` does not, so the bridge adds the condition
  (`Form1.ValuedIn`).  The statements here on `C̃`, `q_c` and `D̃` hold under `IsNearTrivialWith`
  alone: `D̃` is identified with upstream's `Dt` from the definition of `Dt` (the unique fixed
  point in the ball) and our existence and uniqueness, without upstream's `Dt_spec`, which asks
  for `BondHyp`.
* **The reality of `q_c`.**  Through `unitQc_eq_qc`, upstream's `qc_mem_lie` and `inv_mem_lie`
  (`RetainedUnitAverageBond.lean`) are our `unitQc_mapsTo_lie` and `inverse_unitQc_mapsTo_lie`
  (`Core/UnitAverageEstimates.lean`, `Core/UnitAverageFixedPoint.lean`); the proof of
  `inv_mem_lie` is the argument of `ContinuousLinearMap.mapsTo_ringInverse`.
* **The radius `r_M`.**  Upstream's `r_M` is free, with `r_M ≤ r_G/(16L)` where `r_G` enters;
  ours is `r_G/(16L)` (`avgHoloRadius`).  The general equivalence
  `bondHyp_iff_isNearTrivialWith` is stated for every `r_M`, with the radius of `A` written with
  upstream's `r0`.
* **The lattices.**  Upstream's lattices of a step are `Site (nn h m k j)`, with
  `nn h m k j = (2h + 1) nn h m k (j + 1)` only propositionally (`nn_succ`), and the first end of
  a coarse bond is `up h m k j y` (`up_eq_scaleSite`, `Core/MultiscaleBridge.lean`).  The
  statements here are on `Site (L * m)`; the transport along `nn_succ` is for the users at a
  step.

## References

* Core, the first sentence of `lem:lie-algebra`, `def:unit-average`, `lem:unit-average-bond`,
  `def:coordinate-setting`, `lem:average-domain`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WalkLocal

/-! ### Upstream's selected fixed point -/

variable {E X : Type*} [NormedAddCommGroup X] {Φ : E × X → X} {a : ℝ} {p : E}

/-- Where the fixed point equation `Φ(p, x) = x` has exactly one solution in the closed ball of
radius `a`, upstream's selected fixed point is that solution. -/
theorem retainedDivergenceSelectedFixed_spec (h : ∃! x, ‖x‖ ≤ a ∧ Φ (p, x) = x) :
    ‖retainedDivergenceSelectedFixed Φ a p‖ ≤ a ∧
      Φ (p, retainedDivergenceSelectedFixed Φ a p) = retainedDivergenceSelectedFixed Φ a p := by
  simp only [retainedDivergenceSelectedFixed, h, ↓reduceDIte]
  exact Classical.choose_spec h.exists

/-- Where the fixed point equation `Φ(p, x) = x` has exactly one solution in the closed ball of
radius `a`, every solution in that ball is upstream's selected fixed point. -/
theorem retainedDivergenceSelectedFixed_eq_of_existsUnique (h : ∃! x, ‖x‖ ≤ a ∧ Φ (p, x) = x)
    {x : X} (hx : ‖x‖ ≤ a) (hfix : Φ (p, x) = x) : retainedDivergenceSelectedFixed Φ a p = x :=
  h.unique (retainedDivergenceSelectedFixed_spec h) ⟨hx, hfix⟩

end WalkLocal

namespace SequenceAverages

/-- The half-width `hS S = (L - 1)/2` of upstream's sequences is `L / 2`, the half-width of our
blocks (`blockPair`), `L` being odd. -/
theorem hS_eq_div_two (S : Lattices.SeqDom) : hS S = S.L / 2 := by
  have := L_eq S
  omega

end SequenceAverages

namespace RetainedUnit

/-! ### Upstream's objects on any lattice -/

section Lattice

variable {G : GaugeGroup N}

/-- Upstream's real subspace `𝔤 = lieSub hG` of `RetainedUnitAverageBond.lean` is
`GaugeGroup.lieSubmodule hG` (the first sentence of `lem:lie-algebra`). -/
@[simp]
theorem lieSub_eq_lieSubmodule (hG : G.LieInput) : lieSub hG = GaugeGroup.lieSubmodule hG :=
  rfl

variable {n : ℕ} [NeZero n] {y : Site n} {h : ℕ} {μ : Fin 4}

omit [NeZero n] in
/-- The bonds of the sites `InBc y h μ` of `B¹(c)` are upstream's `BondBc y h μ`. -/
theorem mem_bondsIn_inBc {b : Fin 4 × Site n} :
    b ∈ Form1.bondsIn (InBc y h μ) ↔ BondBc y h μ b.1 b.2 :=
  Iff.rfl

/-- **Upstream's restriction to the bonds of `B¹(c)` is `Form1.restrictOn`** of the sites of
`B¹(c)`. -/
@[simp]
theorem restrictC_eq_restrictOn (Y : Form1 N n) :
    restrictC y h μ Y = Form1.restrictOn (InBc y h μ) Y := by
  funext ν z
  by_cases hb : BondBc y h μ ν z
  · rw [restrictC_of_bond hb, Form1.restrictOn_apply_of_mem Y (mem_bondsIn_inBc.2 hb)]
  · rw [restrictC_of_not_bond hb, Form1.restrictOn_apply_of_notMem Y (mt mem_bondsIn_inBc.1 hb)]

/-- Upstream's restriction `restrictCL`, as a continuous linear map, is `Form1.restrictOn`. -/
@[simp]
theorem restrictCL_eq_restrictOn : restrictCL (N := N) y h μ = Form1.restrictOn (InBc y h μ) :=
  ContinuousLinearMap.ext restrictC_eq_restrictOn

/-- **Upstream's norm `‖·‖_c` is the seminorm `Form1.supNormOn`** of the sites of `B¹(c)`. -/
@[simp]
theorem normC_eq_supNormOn (Y : Form1 N n) : normC y h μ Y = Form1.supNormOn (InBc y h μ) Y := by
  rw [normC, restrictC_eq_restrictOn, Form1.supNormOn_apply]

omit [NeZero n] in
/-- Upstream's form `δ_b Z` is `Form1.single b Z`, by definition. -/
@[simp]
theorem deltaB_eq_single (b : Fin 4 × Site n) : deltaB (N := N) b = Form1.single b :=
  rfl

omit [NeZero n] in
/-- A form has values in `S` on the bonds of `B¹(c)` in the sense of `Form1.ValuedIn` if and only
if it does bond by bond in upstream's sense (`BondHyp.A_lieC`). -/
theorem valuedIn_inBc_iff {S : Set Mat} {Y : Form1 N n} :
    Form1.ValuedIn (InBc y h μ) S Y ↔ ∀ ν z, BondBc y h μ ν z → Y ν z ∈ S :=
  ⟨fun hY ν z hb ↦ hY ν z hb.1 hb.2, fun hY ν z hz hz' ↦ hY ν z ⟨hz, hz'⟩⟩

end Lattice

end RetainedUnit

namespace WilsonLoop

open AverageHolo RetainedUnit

/-! ### The blocks, the norm and the central bond of a bond of the block lattice -/

section Blocks

variable {m L : ℕ} [NeZero (L * m)]

/-- **The two blocks of a bond** `(μ, y)` of the block lattice are upstream's `B¹(c)` at the fine
site `scaleSite L y`, with `h = L / 2`, by definition. -/
theorem blockPair_eq_inBc (μ : Fin 4) (y : Site m) :
    blockPair L μ y = InBc (scaleSite L y) (L / 2) μ :=
  rfl

/-- Upstream's sites of `B¹(c)` at the fine site `scaleSite L y` of a bond of the block lattice,
with `h = L / 2`, are the two blocks `blockPair L μ y`. -/
@[simp]
theorem inBc_scaleSite_div_two (μ : Fin 4) (y : Site m) :
    InBc (scaleSite L y) (L / 2) μ = blockPair L μ y :=
  rfl

/-- **Our norm `‖·‖_c` is upstream's `normC`** at the fine site `scaleSite L y`, with
`h = L / 2`. -/
theorem blockNorm_eq_normC (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c Y = normC (scaleSite L c.2) (L / 2) c.1 Y := by
  rw [normC_eq_supNormOn, blockNorm_eq_supNormOn, blockPair_eq_inBc]

/-- **The two blocks of a bond** `(μ, y)` of the block lattice are upstream's box `twoBlocks` at
the fine site `scaleSite L y`, the offsets from `c₋` in `[-h, h]³ × [-h, 3h + 1]`, `h = L / 2`,
on a lattice `Site (L m)` with `4h + 4 ≤ L m`. -/
theorem twoBlocks_scaleSite_eq_blockPair (hm : 4 * (L / 2) + 4 ≤ L * m) (μ : Fin 4)
    (y : Site m) :
    RetainedAxialSmallness.twoBlocks (scaleSite L y) (L / 2) μ = {z | blockPair L μ y z} :=
  Set.ext fun _ ↦ ⟨RetainedAxialSmallness.twoBlocks_endpoints hm,
    fun hz ↦ ⟨_, RetainedUnit.inBox_rep hz, (StraightExtension.ofs_rep _ _ _).symm⟩⟩

omit [NeZero (L * m)] in
/-- **The central bond `b_0(c)`** is upstream's `bZero` at the fine site `scaleSite L y`, with
`h = L / 2`. -/
theorem unitCentralBond_eq_bZero (c : Fin 4 × Site m) :
    unitCentralBond L c = bZero (scaleSite L c.2) c.1 (L / 2) := by
  have e := unitCentralBond_snd_add_nsmul (L := L) c 0
  rw [zero_smul, add_zero, add_zero] at e
  exact Prod.ext rfl e

omit [NeZero (L * m)] in
/-- Upstream's central bond at the fine site `scaleSite L y` of a bond `c` of the block lattice,
with `h = L / 2`, is `unitCentralBond L c`. -/
@[simp]
theorem bZero_scaleSite_div_two (c : Fin 4 × Site m) :
    bZero (scaleSite L c.2) c.1 (L / 2) = unitCentralBond L c :=
  (unitCentralBond_eq_bZero c).symm

end Blocks

/-! ### The numbers of the lemma at `r_M = r_G/(16L)` -/

section Numbers

variable {r : ℝ} {L : ℕ}

/-- `2 (L / 2) + 1 = L` as a real number, for odd `L`: upstream's `Lr (L / 2)` is `L`. -/
theorem Lr_div_two (hL : Odd L) : Lr (L / 2) = L := by
  rw [Lr, Nat.two_mul_div_two_add_one_of_odd hL]

/-- **Upstream's `r_0` at `r_M = r_G/(16L)` is our `r_0`** (`unitRadius`), for odd `L`. -/
theorem r0_avgHoloRadius (hL : Odd L) : r0 (L / 2) (avgHoloRadius r L) = unitRadius r L := by
  rw [r0, Lr_div_two hL, one_div, unitRadius]

/-- **Upstream's `a_7` at `r_M = r_G/(16L)` is our `a_7`** (`unitFixedRadius`), for odd `L`. -/
theorem a7_avgHoloRadius (hL : Odd L) :
    a7 (L / 2) (avgHoloRadius r L) = unitFixedRadius r L := by
  rw [a7, r0_avgHoloRadius hL, Lr_div_two hL, unitFixedRadius]

/-- **Upstream's `C_ul` at `r_M = r_G/(16L)` is our `C_ul`** (`unitConst`), for odd `L`. -/
theorem Cul_avgHoloRadius (hL : Odd L) : Cul (L / 2) (avgHoloRadius r L) = unitConst r L := by
  rw [Cul, r0_avgHoloRadius hL, unitConst]

/-- **Our `unitNearRadius` is the radius `r_0²/(32 L³)` of the forms `A` of `BondHyp`** at
`r_M = r_G/(16L)`, for odd `L`. -/
theorem unitNearRadius_eq_r0_sq_div (hL : Odd L) :
    unitNearRadius r L = r0 (L / 2) (avgHoloRadius r L) ^ 2 / (32 * Lr (L / 2) ^ 3) := by
  rw [r0_avgHoloRadius hL, Lr_div_two hL, unitNearRadius]

end Numbers

/-! ### The hypothesis of the lemma -/

section Hypothesis

variable {m L : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {V : Config N (L * m)}
  {c : Fin 4 × Site m} {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (L * m)}

/-- `4 ⌊L/2⌋ + 2 = 2 L` for odd `L`. -/
theorem _root_.Nat.four_mul_div_two_add_two_of_odd {L : ℕ} (hL : Odd L) :
    4 * (L / 2) + 2 = 2 * L := by
  have := Nat.two_mul_div_two_add_one_of_odd hL
  omega

omit [NeZero (L * m)] in
/-- For odd `L`, the condition `4h + 2 ≤ n` of `BondHyp` at `h = L / 2`, `n = L m` is `m ≥ 2`. -/
theorem four_mul_div_two_add_two_le_mul_iff (hL : Odd L) : 4 * (L / 2) + 2 ≤ L * m ↔ 2 ≤ m := by
  rw [Nat.four_mul_div_two_add_two_of_odd hL, mul_comm 2 L]
  exact Nat.mul_le_mul_left_iff hL.pos

/-- **Upstream's `BondHyp` gives our hypothesis of `lem:unit-average-bond`**: `BondHyp` at the fine
site `scaleSite L y` of the bond `c = (μ, y)`, with `h = L / 2` and any `r_M`, gives
`IsNearTrivialWith` with the radius `r_0²/(32 L³)` of `BondHyp` and the values of `A` in `𝔤^c` on
the bonds of the two blocks of `c`, for every `L` and `m`. -/
theorem _root_.CoreLean.RetainedUnit.BondHyp.isNearTrivialWith_r0 {rM : ℝ}
    (H : BondHyp G (L / 2) rM (scaleSite L c.2) c.1 V u A) :
    IsNearTrivialWith L G V c (r0 (L / 2) rM ^ 2 / (32 * Lr (L / 2) ^ 3)) u A ∧
      Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A := by
  refine ⟨⟨H.u_G, H.u0, ?_, fun σ w hw hw' ↦ H.gauge σ w ⟨hw, hw'⟩⟩,
    valuedIn_inBc_iff.2 H.A_lieC⟩
  rw [blockNorm_eq_normC]
  exact H.A_small

/-- **The hypothesis of `lem:unit-average-bond`, upstream's and ours**: upstream's `BondHyp` at
the fine site `scaleSite L y` of the bond `c = (μ, y)`, with `h = L / 2` and any `r_M`, holds if
and only if `IsNearTrivialWith` holds with the radius `r_0²/(32 L³)` of `BondHyp` and the form `A`
has values in `𝔤^c` on the bonds of the two blocks of `c`, for odd `L` and `m ≥ 2`. -/
theorem bondHyp_iff_isNearTrivialWith (hL : Odd L) (hm : 2 ≤ m) {rM : ℝ} :
    BondHyp G (L / 2) rM (scaleSite L c.2) c.1 V u A ↔
      IsNearTrivialWith L G V c (r0 (L / 2) rM ^ 2 / (32 * Lr (L / 2) ^ 3)) u A ∧
        Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A := by
  refine ⟨BondHyp.isNearTrivialWith_r0, fun ⟨H, hA⟩ ↦ ?_⟩
  refine ⟨(four_mul_div_two_add_two_le_mul_iff hL).2 hm, H.mem, H.apply_minus,
    valuedIn_inBc_iff.1 hA, ?_, fun σ w hw ↦ H.gauge_eq σ w hw.1 hw.2⟩
  rw [← blockNorm_eq_normC]
  exact H.blockNorm_le

/-- **The hypothesis of `lem:unit-average-bond` at `r_M = r_G/(16L)`**: upstream's `BondHyp` at
`r_M = avgHoloRadius r L` is `IsNearTrivialWith` with the radius `unitNearRadius r L` and `A`
with values in `𝔤^c` on the bonds of the two blocks of `c`, for odd `L` and `m ≥ 2`. -/
theorem bondHyp_avgHoloRadius_iff_isNearTrivialWith {r : ℝ} (hL : Odd L) (hm : 2 ≤ m) :
    BondHyp G (L / 2) (avgHoloRadius r L) (scaleSite L c.2) c.1 V u A ↔
      IsNearTrivialWith L G V c (unitNearRadius r L) u A ∧
        Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A := by
  rw [bondHyp_iff_isNearTrivialWith hL hm, ← unitNearRadius_eq_r0_sq_div hL]

/-- Upstream's `BondHyp` at a bond of the block lattice forces `m ≥ 2`, for odd `L`. -/
theorem _root_.CoreLean.RetainedUnit.BondHyp.two_le {rM : ℝ}
    (H : BondHyp G (L / 2) rM (scaleSite L c.2) c.1 V u A) (hL : Odd L) : 2 ≤ m :=
  (four_mul_div_two_add_two_le_mul_iff hL).1 H.hn

/-- Upstream's `BondHyp` at `r_M = r_G/(16L)` gives `IsNearTrivialWith` with the radius
`unitNearRadius r L`, for odd `L`. -/
theorem _root_.CoreLean.RetainedUnit.BondHyp.isNearTrivialWith {r : ℝ}
    (H : BondHyp G (L / 2) (avgHoloRadius r L) (scaleSite L c.2) c.1 V u A) (hL : Odd L) :
    IsNearTrivialWith L G V c (unitNearRadius r L) u A := by
  rw [unitNearRadius_eq_r0_sq_div hL]
  exact H.isNearTrivialWith_r0.1

/-- `IsNearTrivialWith` with the radius `unitNearRadius r L`, with `A` with values in `𝔤^c` on
the bonds of the two blocks of `c`, is upstream's `BondHyp` at `r_M = r_G/(16L)`, for odd `L` and
`m ≥ 2`. -/
theorem IsNearTrivialWith.bondHyp {r : ℝ} (H : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A) (hL : Odd L) (hm : 2 ≤ m) :
    BondHyp G (L / 2) (avgHoloRadius r L) (scaleSite L c.2) c.1 V u A :=
  (bondHyp_avgHoloRadius_iff_isNearTrivialWith hL hm).2 ⟨H, hA⟩

end Hypothesis

/-! ### `C̃`, `q_c`, `Φ_c`, `D̃` and `h` -/

section Objects

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)} {c : Fin 4 × Site m}

/-- **`C̃` is upstream's `Ct`** (Core, `def:unit-average`(i)): where the loops of the bond `c` of
`V` lie strictly inside the ball of radius `r_G` and those of `e^{iB}V` in it, `C̃(B)(c)` is
upstream's `Ct V B` at the fine site `scaleSite L y`, for odd `L`. -/
theorem unitC_apply_eq_Ct (hL : Odd L) (hV : V.AvgLoopsLtAt r L c.1 c.2) {B : Form1 N (L * m)}
    (hVB : (moveC V B).AvgLoopsAt r L c.1 c.2) :
    unitC r L V B c.1 c.2 = Ct V B (scaleSite L c.2) c.1 (L / 2) := by
  rw [unitC, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    unitAvgLog_apply_eq_unitLog hL hV.avgLoopsAt hVB, unitQ_apply_eq_Qpl hL hV, Ct, Qt,
    Nat.two_mul_div_two_add_one_of_odd hL]

/-- **`C̃` is upstream's `Ct` near `0`** (Core, `def:unit-average`(i)): where the loops of the bond
`c` of `V` lie strictly inside the ball of radius `r_G`, `C̃(·)(c)` and upstream's `Ct V ·` at the
fine site `scaleSite L y` agree on a neighbourhood of `0`, for odd `L`: the loops of `e^{iB}V` stay
in the open ball for `B` near `0` (`Config.eventually_avgLoopsLtAt`). -/
theorem unitC_apply_eventuallyEq_Ct (hL : Odd L) (hV : V.AvgLoopsLtAt r L c.1 c.2) :
    (fun B ↦ unitC r L V B c.1 c.2) =ᶠ[nhds 0] fun B ↦ Ct V B (scaleSite L c.2) c.1 (L / 2) :=
  (Config.eventually_avgLoopsLtAt (fun σ w ↦ (RelativeAverage.moveC_hV V 0 σ w).continuousAt)
    (by rwa [moveC_zero])).mono fun _ hB ↦ unitC_apply_eq_Ct hL hV hB.avgLoopsAt

/-- **`C̃^{(2)}` is upstream's `Ct2`** (Core, `def:unit-average`(i)): where the loops of the bond
`c` of `V` lie strictly inside the ball of radius `r_G`, `C̃` is upstream's `Ct` near `0`
(`unitC_apply_eventuallyEq_Ct`), so the parts of the second order at `0` agree, for odd `L`. -/
theorem unitC2_apply_eq_Ct2 (hL : Odd L) (hV : V.AvgLoopsLtAt r L c.1 c.2) (B : Form1 N (L * m)) :
    unitC2 r L V B c.1 c.2 = Ct2 V B (scaleSite L c.2) c.1 (L / 2) := by
  rw [unitC2_apply, ((unitC_apply_eventuallyEq_Ct hL hV).iteratedFDeriv ℂ 2).eq_of_nhds,
    iteratedFDeriv_two_apply, Ct2, secondPart]

/-- **`C̃` is upstream's `Ct` under the hypothesis of `lem:unit-average-bond`**, for
`‖B‖_c < r_0`, odd `L` and `m ≥ 2`. -/
theorem IsNearTrivialWith.unitC_apply_eq_Ct {G : GaugeGroup N} {ρ : ℝ}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)} (H : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    unitC r L V B c.1 c.2 = Ct V B (scaleSite L c.2) c.1 (L / 2) :=
  WilsonLoop.unitC_apply_eq_Ct hL (H.avgLoopsLtAt hr hL hm hρ)
    (H.avgLoopsLtAt_moveC hr hL hm hρ hB).avgLoopsAt

/-- **`C̃^{(2)}` is upstream's `Ct2`** (Core, `def:unit-average`(i)) under the hypothesis of
`lem:unit-average-bond`, for odd `L` and `m ≥ 2` (`unitC2_apply_eq_Ct2`). -/
theorem IsNearTrivialWith.unitC2_apply_eq_Ct2 {G : GaugeGroup N} {ρ : ℝ}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)} (H : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L)
    (B : Form1 N (L * m)) :
    unitC2 r L V B c.1 c.2 = Ct2 V B (scaleSite L c.2) c.1 (L / 2) :=
  WilsonLoop.unitC2_apply_eq_Ct2 hL (H.avgLoopsLtAt hr hL hm hρ) B

/-- **`q_c` is upstream's `qc`** (Core, `def:unit-average`(ii)): at a bond `c` whose loops lie
strictly inside the ball of radius `r_G`, at the fine site `scaleSite L y`, for odd `L`. -/
theorem unitQc_eq_qc (hL : Odd L) (hV : V.AvgLoopsLtAt r L c.1 c.2) :
    unitQc r L V c = qc V (scaleSite L c.2) c.1 (L / 2) := by
  ext1 Z
  rw [unitQc_apply_eq_Qpl hL hV, qc, ContinuousLinearMap.comp_apply, unitCentralBond_eq_bZero,
    deltaB_eq_single]

/-- **`L q_c` is upstream's `(2h + 1) qc`**, at a bond `c` whose loops lie strictly inside the
ball of radius `r_G`, for odd `L`. -/
theorem natCast_smul_unitQc_eq_smul_qc (hL : Odd L) (hV : V.AvgLoopsLtAt r L c.1 c.2) :
    (L : ℂ) • unitQc r L V c =
      ((2 * (L / 2) + 1 : ℕ) : ℂ) • qc V (scaleSite L c.2) c.1 (L / 2) := by
  rw [unitQc_eq_qc hL hV, Nat.two_mul_div_two_add_one_of_odd hL]

/-- **`δ_c (L q_c)⁻¹` is upstream's `iotaC`** (the map `ι` of the proof of
`lem:unit-average-bond`(iii)), at a bond `c` whose loops lie strictly inside the ball of radius
`r_G`, for odd `L`. -/
theorem single_comp_inverse_unitQc_eq_iotaC (hL : Odd L) (hV : V.AvgLoopsLtAt r L c.1 c.2) :
    Form1.single (unitCentralBond L c) ∘L Ring.inverse ((L : ℂ) • unitQc r L V c) =
      iotaC V (scaleSite L c.2) c.1 (L / 2) := by
  rw [iotaC, ← natCast_smul_unitQc_eq_smul_qc hL hV, unitCentralBond_eq_bZero, deltaB_eq_single]

/-- **`h μ = ∑_c ι_c μ(c)`** (Core, `def:unit-average`(ii)): the map `h` of a finite set `cs` of
bonds whose loops lie strictly inside the ball of radius `r_G` puts upstream's `iotaC` of `μ(c)`
on the central bond of each `c ∈ cs`, for odd `L`.  This is the formula of upstream's
`CoordSetting.hmap`. -/
theorem unitH_apply_eq_sum_iotaC (hL : Odd L) {cs : Finset (Fin 4 × Site m)}
    (hV : ∀ c ∈ cs, V.AvgLoopsLtAt r L c.1 c.2) (μ : Form1 N m) :
    unitH r L V cs μ = ∑ c ∈ cs, iotaC V (scaleSite L c.2) c.1 (L / 2) (μ c.1 c.2) := by
  rw [unitH_apply]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [← single_comp_inverse_unitQc_eq_iotaC hL (hV c hc), ContinuousLinearMap.comp_apply]

variable {G : GaugeGroup N} {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N (L * m)}

/-- **The map `Φ_c` is upstream's** `z ↦ Ct V (B - ι z)` (the proof of
`lem:unit-average-bond`(iii)), under the hypothesis of the lemma, for `‖B‖_c ≤ a_7`,
`‖z‖ ≤ a_7`, odd `L` and `m ≥ 2`. -/
theorem IsNearTrivialWith.unitFixedMap_eq_Ct
    (H : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat}
    (hz : ‖z‖ ≤ unitFixedRadius r L) :
    unitFixedMap r L V c B z =
      Ct V (B - iotaC V (scaleSite L c.2) c.1 (L / 2) z) (scaleSite L c.2) c.1 (L / 2) := by
  have hρ := unitNearRadius_le_unitRadius hr.pos hL.pos
  have hV := H.avgLoopsLtAt hr hL hm hρ
  have hs := (blockNorm_sub_single_inverse_unitQc_le hr hL hm H hB hz).trans_lt
    (div_lt_self (unitRadius_pos hr.pos hL.pos) (by norm_num))
  rw [unitFixedMap, H.unitC_apply_eq_Ct hr hL hm hρ hs, ← single_comp_inverse_unitQc_eq_iotaC hL hV,
    ContinuousLinearMap.comp_apply]

/-- **`D̃` is upstream's `Dt`** (Core, `lem:unit-average-bond`(iii)): under the hypothesis of the
lemma, for `‖B‖_c ≤ a_7`, odd `L` and `m ≥ 2`, the fixed point `D̃(B)(c)` is upstream's
`Dt V (scaleSite L y) μ (L / 2) a_7 B`, the unique solution `z` of `Ct V (B - ι z) = z` with
`‖z‖ ≤ a_7` (with `a_7 = a7 (L / 2) (avgHoloRadius r L)`, `a7_avgHoloRadius`).  The form `A` need
not have values in `𝔤^c`. -/
theorem IsNearTrivialWith.unitD_apply_eq_Dt
    (H : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    unitD r L V B c.1 c.2 = Dt V (scaleSite L c.2) c.1 (L / 2) (unitFixedRadius r L) B := by
  have heq z (hz : ‖z‖ ≤ unitFixedRadius r L) := H.unitFixedMap_eq_Ct hr hL hm hB hz
  obtain ⟨z, ⟨hz, hfix⟩, huniq⟩ := existsUnique_unitFixedPoint hr hL hm H hB
  have hex : ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧
      Ct V (B - iotaC V (scaleSite L c.2) c.1 (L / 2) z) (scaleSite L c.2) c.1 (L / 2) = z :=
    ⟨z, ⟨hz, ((heq z hz).symm.trans hfix.symm)⟩,
      fun z' hz' ↦ huniq z' ⟨hz'.1, ((heq z' hz'.1).trans hz'.2).symm⟩⟩
  have hspec := WalkLocal.retainedDivergenceSelectedFixed_spec (p := B)
    (Φ := fun q : Form1 N (L * m) × Mat ↦
      Ct V (q.1 - iotaC V (scaleSite L c.2) c.1 (L / 2) q.2) (scaleSite L c.2) c.1 (L / 2)) hex
  exact unitD_apply_eq_of_le hr hL hm H hB hspec.1 ((heq _ hspec.1).trans hspec.2).symm

end Objects

end WilsonLoop

end CoreLean
