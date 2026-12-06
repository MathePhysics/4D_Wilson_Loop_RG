import CoreLean.WilsonLoop.Core.LocalAverages
import CoreLean.AverageHoloLogRel
import CoreLean.WilsonLoop.Core.StepSetting
import CoreLean.WilsonLoop.Lattice.Form1SupNorm
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The average on the unit lattice: `Q̃`, `C̃`, `C̃^{(2)}`, `q_c`, `h` and `C`

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:fluctuation-field`) writes the
field of `T^{(n)}` near the background `V^{(n)}` as `e^{iB} V^{(n)}` and linearises the constraint
that its averages on `T^{(n+1)}` be fixed.  The left side of `eq:unit-average`,

`F(B)(c) = (1/i) log (M(e^{iB} V)(c) M(V)(c)⁻¹) = L (Q̃ B)(c) + C̃(B)(c)`,

defines the linear map `Q̃` (its linear part, divided by `L`) and the remainder `C̃`, which vanishes
to the second order (`def:unit-average`(i)).  The map `q_c` is `Q̃` on the forms carried by the
central bond `b_0(c)` (`def:unit-average`(ii)); `h μ` puts `(L q_c)⁻¹ μ(c)` on the central bond of
each `c`, so that `L Q̃ h = I`; and `C B = B - h L Q̃ B` (`def:unit-average`(iii)) is a projection
onto the kernel of `Q̃` which does not change `B` off the central bonds.

These objects are defined here on the *unit lattice* of a pair of lattices: the lattice with
`L * m` sites per side and its block lattice with `m` sites per side, for any configuration `V`
(complex, in `GL(N, ℂ)`) and any finite set `cs` of coarse bonds; the step of the Core takes the
background `V = V^{(n)}` and `cs = 𝖼(𝒪)` (`Core/StepBackground.lean`), the operation of
`sec:r-operation` a part of a layer (`def:coordinate-setting`).  The hypothesis of
`lem:unit-average-bond` and the bound `1/4` of the matrix under the logarithm are in
`Core/UnitAverageNearTrivial.lean`, the other estimates of the lemma in
`Core/UnitAverageEstimates.lean`, and the fixed point `D̃` in `Core/UnitAverageFixedPoint.lean`.

## Main definitions

* `CoreLean.WilsonLoop.unitAvgLog r L V B`: the left side of `eq:unit-average`, a form on the
  block lattice, with the average `M` of `def:average` (`Config.blockAverage`).
* `CoreLean.WilsonLoop.unitQ`, `unitC`, `unitC2`: `Q̃`, `C̃` and the part `C̃^{(2)}` of the second
  order of `C̃` (`def:unit-average`(i)).
* `CoreLean.WilsonLoop.unitQc`, `unitH`, `unitProj`: `q_c`, `h` and `C` (`def:unit-average`(ii),
  (iii)), continuous linear maps.

## Main statements

* `CoreLean.WilsonLoop.unitAvgLog_apply_eq_zero_iff`: `F(B)(c) = 0` iff `M(e^{iB} V)(c) = M(V)(c)`,
  where the matrix under the logarithm is within `1` of `1`.
* `CoreLean.WilsonLoop.unitAvgLog_eq_add`: `eq:unit-average`; `unitC_zero`,
  `hasFDerivAt_unitC_apply`: `C̃` vanishes to the second order; `unitC2_smul`.
* `CoreLean.WilsonLoop.unitAvgLog_congr`, `unitQ_apply_congr`, `unitC_apply_congr`,
  `unitQ_apply_eq_zero`: `F(B)(c)`, `(Q̃ B)(c)` and `C̃(B)(c)` read `B` on the bonds of `B^1(c)`
  only (from `Config.blockAverage_congr`, `lem:average`(ii)); `unitAvgLog_restrictOn`,
  `unitQ_restrictOn`, `unitC_restrictOn`: the same through the restriction `Form1.restrictOn`.
* `CoreLean.WilsonLoop.blockPair_unitCentralBond`, `blockPair_unitCentralBond_add_unit`,
  `unitCentralBond_mem_bondsIn`: the central bond of `c` is a bond of the two blocks of `c`;
  `not_blockPair_unitCentralBond`, `unitQ_single_unitCentralBond_of_ne`: the central bond of `c'`
  enters the average of `c'` alone.
* `CoreLean.WilsonLoop.fderiv_unitAvgLog_zero_comp_single`: `L q_c` is the derivative of `F(·)(c)`
  at `0` in the value at `b_0(c)`.
* `CoreLean.WilsonLoop.unitQ_unitH`: `L Q̃ h = I`; `unitQ_unitProj`: `Q̃ C = 0`;
  `unitProj_apply_of_forall_ne`: `C B̃ = B̃` off the central bonds.
* The map `C` as a projection: `unitProj_unitH` (`C h = 0`), `unitProj_eq_self` (`C B = B` on the
  kernel of `Q̃`), `eq_unitH_of_forall_ne` (a form carried by the central bonds is in the image of
  `h`), `unitProj_congr` (`C B` reads `B` off the central bonds only); `unitH_congr`.

## Implementation notes

* **Forms with values in `M_N(ℂ)`.**  The Core's `B` has values in `𝔤^c`.  The objects here are
  defined on the forms with values in all matrices (`Form1`, upstream's type of the forms of
  `RelativeAverage.Qpl`), a generalisation: the formulas are the same, and the statements of
  `Core/UnitAverageEstimates.lean` and `Core/UnitAverageFixedPoint.lean` on `𝔤^c` and `𝔤` say
  that they preserve these spaces.
* **Total definitions.**  `Q̃` is `L⁻¹` times the Fréchet derivative at `0` of each component
  of `F` (zero where it is not differentiable, which does not happen in the Core's setting by
  `lem:unit-average-bond`(i)); `(L q_c)⁻¹` is `Ring.inverse` in the normed ring
  `M_N(ℂ) →L[ℂ] M_N(ℂ)` (zero where `L q_c` is not invertible, which does not happen there
  either).  The identities `L Q̃ h = I` and `Q̃ C = 0` at a bond `c` take the invertibility of
  `L q_c` as a hypothesis, which the Core takes from `lem:unit-average-bond`(i)
  (`isUnit_unitQc`).
* `C` is defined on all forms, not only on those vanishing on the central bonds; its two
  properties hold for all forms.
* **The norm** of `M_N(ℂ)` is the operator norm (`Matrix.Norms.L2Operator`), as in
  `lem:logarithm` and upstream's `RelativeAverage`.
* **Hypotheses on the lattices.**  The Core's `L` is odd and its lattices have at least `2L`
  points per side (`Scales.two_mul_L_le_cellNum`).  The locality of the average needs an odd `L`
  and a block lattice with two points per side; the proof here that the central bond of `c'` is
  not read by the average of `c ≠ c'`, which looks at the blocks of its ends only, needs three
  (with two, `c_+ = c_- - e_μ`, and the central bonds of `(μ, c_-)` and `(μ, c_+)` join the same
  two blocks).
* **Upstream.**  `CoreLean.RelativeAverage.Qpl V y μ h` is `Q^{pl}(V)` with the average
  `avgLogU` (the logarithm series on all of `GL(N, ℂ)`); the Core says `Q̃ = Q^{pl}(V^{(n)})`.
  The two averages agree near a configuration whose loops lie strictly inside the ball of radius
  `r_G`, and there `Q̃ = Q^{pl}(V)` (`CoreLean.WilsonLoop.unitQ_apply_eq_Qpl`,
  `Core/UnitAverageBridge.lean`).

## References

* Core, `def:average`, `lem:average`(ii), `def:unit-average`, `def:relative-average`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo

/-! ### The size of the blocks -/

/-- `4 ⌊L/2⌋ + 2 = 2 L` for odd `L`. -/
theorem _root_.Nat.four_mul_div_two_add_two_of_odd {L : ℕ} (hL : Odd L) :
    4 * (L / 2) + 2 = 2 * L := by
  have := Nat.two_mul_div_two_add_one_of_odd hL
  omega

/-- For odd `L`, the condition `4h + 2 ≤ n` (two blocks of half-width `h = L / 2` fit in the
lattice, as in upstream's `BondHyp`) at `n = L m` is `m ≥ 2`. -/
theorem four_mul_div_two_add_two_le_mul_iff {L m : ℕ} (hL : Odd L) :
    4 * (L / 2) + 2 ≤ L * m ↔ 2 ≤ m := by
  rw [Nat.four_mul_div_two_add_two_of_odd hL, mul_comm 2 L]
  exact Nat.mul_le_mul_left_iff hL.pos

/-! ### The left side of `eq:unit-average`, `Q̃` and `C̃` -/

section UnitAverage

variable {m : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * m)] (V : Config N (L * m))

/-- **The left side of `eq:unit-average`** (Core, `def:unit-average`(i)): the form
`F(B)(c) = (1/i) log (M(e^{iB} V)(c) M(V)(c)⁻¹)` on the positive bonds `c` of the block lattice,
for a form `B` of the unit lattice with values in `M_N(ℂ)`, with the average `M` of
`def:average` (`Config.blockAverage`, the number `r_G` being `r`) and the logarithm series. -/
def unitAvgLog (B : Form1 N (L * m)) : Form1 N m :=
  fun μ y ↦ (1 / Complex.I : ℂ) •
    LogM (((moveC V B).blockAverage r L μ y * (V.blockAverage r L μ y)⁻¹ : GLN) : Mat)

/-- **The linear map `Q̃`** (Core, `def:unit-average`(i)): `L⁻¹` times the linear part at `B = 0`
of `F(B)(c)`, at each bond `c`.  The Core identifies it with `Q^{pl}(V^{(n)})` of
`def:relative-average`: at a bond whose loops lie strictly inside the ball of radius `r_G` it is
upstream's `RelativeAverage.Qpl`, built on the average `avgM` (`unitQ_apply_eq_Qpl`,
`Core/UnitAverageBridge.lean`). -/
def unitQ : Form1 N (L * m) →L[ℂ] Form1 N m :=
  (L : ℂ)⁻¹ • ContinuousLinearMap.pi fun μ ↦ ContinuousLinearMap.pi fun y ↦
    fderiv ℂ (fun B ↦ unitAvgLog r L V B μ y) 0

/-- **The remainder `C̃`** (Core, `def:unit-average`(i)): `C̃(B) = F(B) - L Q̃ B`. -/
def unitC (B : Form1 N (L * m)) : Form1 N m :=
  unitAvgLog r L V B - (L : ℂ) • unitQ r L V B

/-- **The part `C̃^{(2)}` of the second order of `C̃`** (Core, `def:unit-average`(i)): the
quadratic term `½ D²C̃(0)(B, B)` of its Taylor expansion at `0`, at each bond `c`. -/
def unitC2 (B : Form1 N (L * m)) : Form1 N m :=
  fun μ y ↦ (2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 (fun B ↦ unitC r L V B μ y) 0 fun _ ↦ B

variable {r L V}

@[simp]
theorem unitC2_apply (B : Form1 N (L * m)) (μ : Fin 4) (y : Site m) :
    unitC2 r L V B μ y = (2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 (fun B ↦ unitC r L V B μ y) 0 fun _ ↦ B :=
  rfl

theorem unitQ_apply (B : Form1 N (L * m)) (μ : Fin 4) (y : Site m) :
    unitQ r L V B μ y = (L : ℂ)⁻¹ • fderiv ℂ (fun B ↦ unitAvgLog r L V B μ y) 0 B := rfl

/-- **`eq:unit-average`**: `F(B) = L Q̃ B + C̃(B)`. -/
theorem unitAvgLog_eq_add (B : Form1 N (L * m)) :
    unitAvgLog r L V B = (L : ℂ) • unitQ r L V B + unitC r L V B := by
  rw [unitC, add_sub_cancel]

/-- **`eq:unit-average`** at a bond: `F(B)(c) = L (Q̃ B)(c) + C̃(B)(c)`. -/
theorem unitAvgLog_apply_eq_add (B : Form1 N (L * m)) (μ : Fin 4) (y : Site m) :
    unitAvgLog r L V B μ y = (L : ℂ) • unitQ r L V B μ y + unitC r L V B μ y :=
  congrFun₂ (unitAvgLog_eq_add B) μ y

@[simp]
theorem unitAvgLog_zero : unitAvgLog r L V 0 = 0 := by
  funext μ y
  simp [unitAvgLog, AverageHolo.moveC_zero, LogM_one]

/-- **`F(B)(c) = 0` if and only if `e^{iB} V` has the average of `V` at `c`**, where the matrix
`M(e^{iB} V)(c) M(V)(c)⁻¹` under the logarithm lies within `1` of `1`, so that `exp ∘ log` is the
identity there (`lem:chart`(iv); by `lem:unit-average-bond`(i) for `‖B‖_c < r_0`).  The Core uses
both directions in the proof of `thm:fluctuation-coordinates`(i), (ii).  Upstream proves the two
directions for its average `avgM` (`CoreLean.avgM_eq_of_unitLog_zero`,
`CoreLean.unitLog_of_avgM_eq`, `CoreLean/RetainedFluctuationCoordinates.lean`). -/
theorem unitAvgLog_apply_eq_zero_iff {B : Form1 N (L * m)} {μ : Fin 4} {y : Site m}
    (h : ‖(((moveC V B).blockAverage r L μ y * (V.blockAverage r L μ y)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    unitAvgLog r L V B μ y = 0 ↔ (moveC V B).blockAverage r L μ y = V.blockAverage r L μ y := by
  rw [← mul_inv_eq_one (a := (moveC V B).blockAverage r L μ y), unitAvgLog, smul_eq_zero,
    or_iff_right (by simp [Complex.I_ne_zero])]
  refine ⟨fun h₀ ↦ Units.ext ?_, fun h₁ ↦ by rw [h₁, Units.val_one, LogM_one]⟩
  rw [← exp_LogM h, h₀, NormedSpace.exp_zero, Units.val_one]

/-- `C̃` vanishes at `0`. -/
@[simp]
theorem unitC_zero : unitC r L V 0 = 0 := by
  simp [unitC]

/-- **`C̃` vanishes to the second order** at a bond `c` where `F(·)(c)` is differentiable at `0`
(Core, `def:unit-average`(i); by `lem:unit-average-bond`(i) at every bond of the step). -/
theorem hasFDerivAt_unitC_apply (hL : L ≠ 0) {μ : Fin 4} {y : Site m}
    (hd : DifferentiableAt ℂ (fun B ↦ unitAvgLog r L V B μ y) 0) :
    HasFDerivAt (fun B ↦ unitC r L V B μ y) (0 : Form1 N (L * m) →L[ℂ] Mat) 0 := by
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL
  have e : (fun B ↦ unitC r L V B μ y) =
      fun B ↦ unitAvgLog r L V B μ y - fderiv ℂ (fun B ↦ unitAvgLog r L V B μ y) 0 B := by
    funext B
    simp only [unitC, Pi.sub_apply, Pi.smul_apply, unitQ_apply, smul_smul,
      mul_inv_cancel₀ hL', one_smul]
  rw [e, ← sub_self (fderiv ℂ (fun B ↦ unitAvgLog r L V B μ y) 0)]
  exact hd.hasFDerivAt.sub (ContinuousLinearMap.hasFDerivAt _)

/-- `C̃^{(2)}` is quadratic. -/
theorem unitC2_smul (t : ℂ) (B : Form1 N (L * m)) :
    unitC2 r L V (t • B) = t ^ 2 • unitC2 r L V B := by
  funext μ y
  simp only [unitC2, Pi.smul_apply]
  rw [show (fun _ : Fin 2 ↦ t • B) = fun i ↦ (fun _ : Fin 2 ↦ t) i • (fun _ : Fin 2 ↦ B) i from rfl,
    ContinuousMultilinearMap.map_smul_univ, Fin.prod_const, smul_comm]

/-! ### Locality -/

/-- **Locality of `F`** (Core, the proof of `lem:unit-average-bond`, from `lem:average`(ii)):
`F(B)(c)` depends only on the values of `B` on the positive bonds with both ends in
`B^1(c_-) ∪ B^1(c_+)`. -/
theorem unitAvgLog_congr (hL : Odd L) (hm : 2 ≤ m) {B B' : Form1 N (L * m)} {μ : Fin 4}
    {y : Site m} (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → B σ w = B' σ w) :
    unitAvgLog r L V B μ y = unitAvgLog r L V B' μ y := by
  unfold unitAvgLog
  rw [Config.blockAverage_congr (U := moveC V B) (U' := moveC V B') hL hm
    fun σ w hw hw' ↦ by simp only [moveC, h σ w hw hw']]

/-- **Locality of `Q̃`**: `(Q̃ B)(c) = 0` if `B` vanishes on the positive bonds with both ends in
`B^1(c_-) ∪ B^1(c_+)`. -/
theorem unitQ_apply_eq_zero (hL : Odd L) (hm : 2 ≤ m) {B : Form1 N (L * m)} {μ : Fin 4}
    {y : Site m} (hB : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → B σ w = 0) :
    unitQ r L V B μ y = 0 := by
  rw [unitQ_apply]
  set F := fun B ↦ unitAvgLog r L V B μ y
  have hF : (F ∘ fun t : ℂ ↦ t • B) = fun _ ↦ F 0 := by
    funext t
    exact unitAvgLog_congr hL hm fun σ w hw hw' ↦ by simp [hB σ w hw hw']
  by_cases hd : DifferentiableAt ℂ F 0
  · have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      ((hasDerivAt_id' (0 : ℂ)).smul_const B) (by simp)
    rw [hF, one_smul] at h1
    rw [h1.unique (hasDerivAt_const _ _), smul_zero]
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply, smul_zero]

/-- **Locality of `Q̃`**: `(Q̃ B)(c)` depends only on the values of `B` on the positive bonds with
both ends in `B^1(c_-) ∪ B^1(c_+)`. -/
theorem unitQ_apply_congr (hL : Odd L) (hm : 2 ≤ m) {B B' : Form1 N (L * m)} {μ : Fin 4}
    {y : Site m} (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → B σ w = B' σ w) :
    unitQ r L V B μ y = unitQ r L V B' μ y := by
  have h0 := unitQ_apply_eq_zero (r := r) (V := V) hL hm (B := B - B')
    fun σ w hw hw' ↦ sub_eq_zero.2 (h σ w hw hw')
  rwa [map_sub, Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at h0

/-- **Locality of `C̃`**: `C̃(B)(c)` depends only on the values of `B` on the positive bonds with
both ends in `B^1(c_-) ∪ B^1(c_+)`. -/
theorem unitC_apply_congr (hL : Odd L) (hm : 2 ≤ m) {B B' : Form1 N (L * m)} {μ : Fin 4}
    {y : Site m} (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → B σ w = B' σ w) :
    unitC r L V B μ y = unitC r L V B' μ y := by
  simp only [unitC, Pi.sub_apply, Pi.smul_apply, unitAvgLog_congr hL hm h,
    unitQ_apply_congr hL hm h]

/-- `F(B)(c)` is `F` of the restriction of `B` to the bonds of `B^1(c)`, extended by zero. -/
@[simp]
theorem unitAvgLog_restrictOn (hL : Odd L) (hm : 2 ≤ m) (B : Form1 N (L * m)) (μ : Fin 4)
    (y : Site m) :
    unitAvgLog r L V (Form1.restrictOn (blockPair L μ y) B) μ y = unitAvgLog r L V B μ y :=
  unitAvgLog_congr hL hm fun _ _ hw hw' ↦ Form1.restrictOn_apply_of_mem B ⟨hw, hw'⟩

/-- `(Q̃ B)(c)` is `Q̃` of the restriction of `B` to the bonds of `B^1(c)`, extended by zero. -/
@[simp]
theorem unitQ_restrictOn (hL : Odd L) (hm : 2 ≤ m) (B : Form1 N (L * m)) (μ : Fin 4)
    (y : Site m) :
    unitQ r L V (Form1.restrictOn (blockPair L μ y) B) μ y = unitQ r L V B μ y :=
  unitQ_apply_congr hL hm fun _ _ hw hw' ↦ Form1.restrictOn_apply_of_mem B ⟨hw, hw'⟩

/-- `C̃(B)(c)` is `C̃` of the restriction of `B` to the bonds of `B^1(c)`, extended by zero. -/
@[simp]
theorem unitC_restrictOn (hL : Odd L) (hm : 2 ≤ m) (B : Form1 N (L * m)) (μ : Fin 4)
    (y : Site m) :
    unitC r L V (Form1.restrictOn (blockPair L μ y) B) μ y = unitC r L V B μ y :=
  unitC_apply_congr hL hm fun _ _ hw hw' ↦ Form1.restrictOn_apply_of_mem B ⟨hw, hw'⟩

/-! ### The central bond and the two blocks -/

omit [NeZero (L * m)] in
/-- The first end of the central bond is `L y + ⌊L/2⌋ e_μ` in the coordinates of the offsets from
`L y`: `z_c = L y + ⌊L/2⌋ e_μ`, and `z_c + e_μ = L y + (⌊L/2⌋ + 1) e_μ`. -/
theorem unitCentralBond_snd_add_nsmul (c : Fin 4 × Site m) (k : ℕ) :
    (unitCentralBond L c).2 + k • unit _ c.1 =
      LatticePaths.ofs (scaleSite L c.2) (Pi.single c.1 ((L / 2 + k : ℕ) : ℤ)) := by
  funext σ
  by_cases h : σ = c.1
  · subst h
    simp only [unitCentralBond, LatticePaths.ofs, Pi.add_apply, unit, nsmul_eq_mul,
      Pi.mul_apply, Pi.natCast_apply, Pi.single_eq_same, mul_one, add_assoc, Nat.cast_add,
      Int.cast_add, Int.cast_natCast]
    rfl
  · simp [unitCentralBond, LatticePaths.ofs, unit, Pi.single_apply, h]
    rfl

open AxialReference in
/-- **The first end `z_c` of the central bond lies in the block `B^1(c_-)`**, a site of the two
blocks of `c`; so a gauge transformation with values in `G` on these sites has a value in `G`
at `z_c` (`lem:unit-average-bond`(i), `Ad_{u(z_c)}`). -/
theorem blockPair_unitCentralBond (hL : Odd L) (hm : 2 ≤ m) (c : Fin 4 × Site m) :
    blockPair L c.1 c.2 (unitCentralBond L c).2 := by
  obtain ⟨k, rfl⟩ := hL
  have hk : (2 * k + 1) / 2 = k := by omega
  have hLm : 2 * (2 * k + 1) ≤ (2 * k + 1) * m := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hm
  zify at hLm
  have e := unitCentralBond_snd_add_nsmul (L := 2 * k + 1) c 0
  rw [zero_smul, add_zero] at e
  rw [blockPair, e, hk]
  left
  unfold Bm
  rw [rep_ofs _ _ fun σ ↦ by by_cases h : σ = c.1 <;> simp [h] <;> omega]
  intro σ
  by_cases h : σ = c.1 <;> simp [h]

open AxialReference in
/-- **The second end of the central bond lies in the block `B^1(c_+)`**, a site of the two blocks
of `c`, if the block lattice has two points per side. -/
theorem blockPair_unitCentralBond_add_unit (hL : Odd L) (hm : 2 ≤ m) (c : Fin 4 × Site m) :
    blockPair L c.1 c.2 ((unitCentralBond L c).2 + unit _ c.1) := by
  obtain ⟨k, rfl⟩ := hL
  have hk : (2 * k + 1) / 2 = k := by omega
  have hLm : 2 * (2 * k + 1) ≤ (2 * k + 1) * m := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hm
  zify at hLm
  have e := unitCentralBond_snd_add_nsmul (L := 2 * k + 1) c 1
  rw [one_smul] at e
  rw [blockPair, e, hk]
  right
  unfold Bp
  rw [rep_ofs _ _ fun σ ↦ by by_cases h : σ = c.1 <;> simp [h] <;> omega]
  intro σ
  by_cases h : σ = c.1
  · simp only [h, ne_eq, not_true_eq_false, IsEmpty.forall_iff, Pi.single_eq_same, true_and,
      forall_const]
    omega
  · simp [h]

/-- **The central bond of `c` is a bond of the two blocks of `c`** (Core, `def:step-setting`(ii):
it joins `B^1(c_-)` to `B^1(c_+)`). -/
theorem unitCentralBond_mem_bondsIn (hL : Odd L) (hm : 2 ≤ m) (c : Fin 4 × Site m) :
    unitCentralBond L c ∈ Form1.bondsIn (blockPair L c.1 c.2) :=
  ⟨blockPair_unitCentralBond hL hm c, blockPair_unitCentralBond_add_unit hL hm c⟩

/-- **The central bond of `c'` lies on no pair of blocks but that of `c'`** (Core, the remark
after `def:unit-average`): it does not have both ends in `B^1(c_-) ∪ B^1(c_+)` for a bond
`c ≠ c'`, if the block lattice has at least three points per side. -/
theorem not_blockPair_unitCentralBond [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    {c c' : Fin 4 × Site m} (hne : c' ≠ c) :
    ¬ (blockPair L c.1 c.2 (unitCentralBond L c').2 ∧
      blockPair L c.1 c.2 ((unitCentralBond L c').2 + unit _ c'.1)) := by
  have : Fact (1 < m) := ⟨by omega⟩
  rintro ⟨h1, h2⟩
  have e1 : c'.2 = c.2 ∨ c'.2 = c.2 + unit m c.1 := by
    rcases blockIdx_of_blockPair hL h1 with h | h
    · exact Or.inl (funext fun σ ↦ (blockIdx_unitCentralBond hL c' σ).symm.trans (h σ))
    · exact Or.inr (funext fun σ ↦ (blockIdx_unitCentralBond hL c' σ).symm.trans (h σ))
  have e2 : c'.2 + unit m c'.1 = c.2 ∨ c'.2 + unit m c'.1 = c.2 + unit m c.1 := by
    rcases blockIdx_of_blockPair hL h2 with h | h
    · exact Or.inl (funext fun σ ↦ (blockIdx_unitCentralBond_add_unit hL c' σ).symm.trans (h σ))
    · exact Or.inr (funext fun σ ↦ (blockIdx_unitCentralBond_add_unit hL c' σ).symm.trans (h σ))
  have hu : ∀ μ, unit m μ ≠ 0 := fun μ h ↦
    (one_ne_zero : (1 : ZMod m) ≠ 0) (by simpa [unit] using congrFun h μ)
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1] at e2
  · exact hu c'.1 (add_eq_left.1 e2)
  · have hμ : c'.1 = c.1 := by
      by_contra hμ
      have := congrFun (add_left_cancel e2) c'.1
      simp [unit, hμ] at this
    exact hne (Prod.ext hμ e1)
  · rw [add_assoc, add_eq_left] at e2
    have := congrFun e2 c.1
    by_cases hμ : c'.1 = c.1
    · rw [hμ] at this
      simp only [unit, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
      have h2 : ((2 : ℕ) : ZMod m) = 0 := by rw [← this]; norm_num
      rw [ZMod.natCast_eq_zero_iff] at h2
      exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
    · simp [unit, Ne.symm hμ] at this
  · exact hu c'.1 (add_eq_left.1 e2)

/-- **The central bond of `c'` enters the average of `c'` alone**: `(Q̃ B)(c) = 0` for a form
carried by `b_0(c')`, `c' ≠ c`. -/
theorem unitQ_single_unitCentralBond_of_ne [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    {c c' : Fin 4 × Site m} (hne : c' ≠ c) (Z : Mat) :
    unitQ r L V (Form1.single (unitCentralBond L c') Z) c.1 c.2 = 0 := by
  refine unitQ_apply_eq_zero hL (by omega) fun σ w hw hw' ↦ Form1.single_apply_of_ne Z ?_
  rintro he
  have h1 : σ = c'.1 := congrArg Prod.fst he
  have h2 : w = (unitCentralBond L c').2 := congrArg Prod.snd he
  subst h1 h2
  exact not_blockPair_unitCentralBond hL hm hne ⟨hw, hw'⟩

/-! ### The maps `q_c`, `h` and `C` -/

variable (r L V)

/-- **The linear map `q_c`** (Core, `def:unit-average`(ii)): `(Q̃ B)(c) = q_c B(b_0(c))` for the
forms `B` carried by the central bond `b_0(c)`. -/
def unitQc (c : Fin 4 × Site m) : Mat →L[ℂ] Mat :=
  Form1.eval c ∘L unitQ r L V ∘L Form1.single (unitCentralBond L c)

/-- **The map `h`** (Core, `def:unit-average`(ii)), for a finite set `cs` of bonds of the block
lattice (the set `𝖼(𝒪)` of a step): the form of the unit lattice with the value
`(L q_c)⁻¹ μ(c)` at the central bond `b_0(c)` of each `c ∈ cs`, and `0` on the other bonds. -/
def unitH (cs : Finset (Fin 4 × Site m)) : Form1 N m →L[ℂ] Form1 N (L * m) :=
  ∑ c ∈ cs, Form1.single (unitCentralBond L c) ∘L Ring.inverse ((L : ℂ) • unitQc r L V c) ∘L
    Form1.eval c

/-- **The map `C`** (Core, `def:unit-average`(iii)): `C B = B - h L Q̃ B`. -/
def unitProj (cs : Finset (Fin 4 × Site m)) : Form1 N (L * m) →L[ℂ] Form1 N (L * m) :=
  ContinuousLinearMap.id ℂ _ - unitH r L V cs ∘L ((L : ℂ) • unitQ r L V)

variable {r L V}

theorem unitProj_apply (cs : Finset (Fin 4 × Site m)) (B : Form1 N (L * m)) :
    unitProj r L V cs B = B - unitH r L V cs ((L : ℂ) • unitQ r L V B) :=
  rfl

theorem unitQc_apply (c : Fin 4 × Site m) (Z : Mat) :
    unitQc r L V c Z = unitQ r L V (Form1.single (unitCentralBond L c) Z) c.1 c.2 := rfl

/-- **`L q_c` is the derivative of `F(·)(c)` at `0` in the value at `b_0(c)`** (Core,
`def:unit-average`(i), (ii)): `D_B F(0)(c) ∘ δ_{b_0(c)} = L q_c`. -/
theorem fderiv_unitAvgLog_zero_comp_single (c : Fin 4 × Site m) :
    fderiv ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2) 0 ∘L Form1.single (unitCentralBond L c) =
      (L : ℂ) • unitQc r L V c := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (NeZero.ne (L * m)))
  refine ContinuousLinearMap.ext fun Z ↦ ?_
  rw [smul_apply, unitQc_apply, unitQ_apply, smul_smul, mul_inv_cancel₀ hL,
    one_smul]
  rfl

theorem unitH_apply (cs : Finset (Fin 4 × Site m)) (μ : Form1 N m) :
    unitH r L V cs μ =
      ∑ c ∈ cs, Form1.single (unitCentralBond L c)
        (Ring.inverse ((L : ℂ) • unitQc r L V c) (μ c.1 c.2)) := by
  simp [unitH]

/-- At the central bond of `c ∈ cs`, `h μ` is `(L q_c)⁻¹ μ(c)`. -/
theorem unitH_apply_unitCentralBond [NeZero m] (hL : Odd L) {cs : Finset (Fin 4 × Site m)}
    {c : Fin 4 × Site m} (hc : c ∈ cs) (μ : Form1 N m) :
    unitH r L V cs μ (unitCentralBond L c).1 (unitCentralBond L c).2 =
      Ring.inverse ((L : ℂ) • unitQc r L V c) (μ c.1 c.2) := by
  rw [unitH_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single c]
  · exact Form1.single_apply_self _ _
  · exact fun c' _ hne ↦ Form1.single_apply_of_ne _ fun h ↦
      hne (unitCentralBond_injective hL h).symm
  · exact fun h ↦ absurd hc h

/-- Off the central bonds of the bonds of `cs`, `h μ` vanishes. -/
theorem unitH_apply_of_forall_ne {cs : Finset (Fin 4 × Site m)} {σ : Fin 4} {w : Site (L * m)}
    (h : ∀ c ∈ cs, unitCentralBond L c ≠ (σ, w)) (μ : Form1 N m) : unitH r L V cs μ σ w = 0 := by
  rw [unitH_apply, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun c hc ↦ Form1.single_apply_of_ne _ (h c hc).symm

/-- **`L Q̃ h = I`** (Core, `def:unit-average`(ii)): `(L Q̃ h μ)(c) = μ(c)` at a bond `c ∈ cs`
where `L q_c` is invertible (by `lem:unit-average-bond`(i), `isUnit_unitQc`), for an odd `L` and a
block lattice with at least three points per side. -/
theorem unitQ_unitH [NeZero m] (hL : Odd L) (hm : 3 ≤ m) {cs : Finset (Fin 4 × Site m)}
    {c : Fin 4 × Site m} (hc : c ∈ cs) (hq : IsUnit ((L : ℂ) • unitQc r L V c)) (μ : Form1 N m) :
    (L : ℂ) • unitQ r L V (unitH r L V cs μ) c.1 c.2 = μ c.1 c.2 := by
  rw [unitH_apply, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single c
    (fun c' _ hne ↦ unitQ_single_unitCentralBond_of_ne hL hm hne _) (fun h ↦ absurd hc h),
    ← unitQc_apply, ← smul_apply, ← mul_apply_eq_comp,
    Ring.mul_inverse_cancel _ hq, one_apply_eq_self]

/-- **`Q̃ C = 0`** (Core, `def:unit-average`(iii)): `(Q̃ C B)(c) = 0` at a bond `c ∈ cs`, under
the hypotheses of `unitQ_unitH`. -/
theorem unitQ_unitProj [NeZero m] (hL : Odd L) (hm : 3 ≤ m) {cs : Finset (Fin 4 × Site m)}
    {c : Fin 4 × Site m} (hc : c ∈ cs) (hq : IsUnit ((L : ℂ) • unitQc r L V c))
    (B : Form1 N (L * m)) : unitQ r L V (unitProj r L V cs B) c.1 c.2 = 0 := by
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  have h := unitQ_unitH (V := V) hL hm hc hq ((L : ℂ) • unitQ r L V B)
  simp only [Pi.smul_apply] at h
  refine (smul_right_injective _ hL').eq_iff.1 ?_
  rw [unitProj_apply, map_sub, Pi.sub_apply, Pi.sub_apply, smul_sub, h, sub_self, smul_zero]

/-- **`C B = B` off the central bonds** (Core, `def:unit-average`(iii): `C B̃ = B̃` on
`𝖻^*(𝒪)`). -/
theorem unitProj_apply_of_forall_ne {cs : Finset (Fin 4 × Site m)} {σ : Fin 4}
    {w : Site (L * m)} (h : ∀ c ∈ cs, unitCentralBond L c ≠ (σ, w)) (B : Form1 N (L * m)) :
    unitProj r L V cs B σ w = B σ w := by
  rw [unitProj_apply, Pi.sub_apply, Pi.sub_apply, unitH_apply_of_forall_ne h, sub_zero]

/-- `h μ` reads `μ` on the bonds of `cs` only. -/
theorem unitH_congr {cs : Finset (Fin 4 × Site m)} {μ μ' : Form1 N m}
    (h : ∀ c ∈ cs, μ c.1 c.2 = μ' c.1 c.2) : unitH r L V cs μ = unitH r L V cs μ' := by
  rw [unitH_apply, unitH_apply]
  exact Finset.sum_congr rfl fun c hc ↦ by rw [h c hc]

/-- **`C h = 0`**: `C` vanishes on the image of `h`, where the maps `L q_c`, `c ∈ cs`, are
invertible (`L Q̃ h = I`, `unitQ_unitH`). -/
theorem unitProj_unitH [NeZero m] (hL : Odd L) (hm : 3 ≤ m) {cs : Finset (Fin 4 × Site m)}
    (hq : ∀ c ∈ cs, IsUnit ((L : ℂ) • unitQc r L V c)) (μ : Form1 N m) :
    unitProj r L V cs (unitH r L V cs μ) = 0 := by
  rw [unitProj_apply, sub_eq_zero]
  exact (unitH_congr fun c hc ↦ unitQ_unitH hL hm hc (hq c hc) μ).symm

/-- **`C B = B` on the kernel of `Q̃`**: if `(Q̃ B)(c) = 0` at every `c ∈ cs`, then `C B = B`. -/
theorem unitProj_eq_self {cs : Finset (Fin 4 × Site m)} {B : Form1 N (L * m)}
    (hB : ∀ c ∈ cs, unitQ r L V B c.1 c.2 = 0) : unitProj r L V cs B = B := by
  rw [unitProj_apply, unitH_congr (μ' := 0) fun c hc ↦ by simp [hB c hc], map_zero, sub_zero]

/-- **A form carried by the central bonds is in the image of `h`**: a form `Z` which vanishes off
the central bonds of the bonds of `cs` is `h ν`, with `ν(c) = L q_c Z(b_0(c))`, where the maps
`L q_c`, `c ∈ cs`, are invertible (Core, the proof of `thm:fluctuation-coordinates`(ii):
`B = B̃ + h μ`). -/
theorem eq_unitH_of_forall_ne [NeZero m] (hL : Odd L) {cs : Finset (Fin 4 × Site m)}
    (hq : ∀ c ∈ cs, IsUnit ((L : ℂ) • unitQc r L V c)) {Z : Form1 N (L * m)}
    (hZ : ∀ σ w, (∀ c ∈ cs, unitCentralBond L c ≠ (σ, w)) → Z σ w = 0) :
    Z = unitH r L V cs fun μ y ↦ ((L : ℂ) • unitQc r L V (μ, y))
      (Z (unitCentralBond L (μ, y)).1 (unitCentralBond L (μ, y)).2) := by
  funext σ w
  by_cases h : ∃ c ∈ cs, unitCentralBond L c = (σ, w)
  · obtain ⟨⟨μ, y⟩, hc, he⟩ := h
    have h₁ := unitH_apply_unitCentralBond (r := r) (V := V) hL hc fun μ y ↦
      ((L : ℂ) • unitQc r L V (μ, y)) (Z (unitCentralBond L (μ, y)).1 (unitCentralBond L (μ, y)).2)
    rw [ContinuousLinearMap.ringInverse_apply_apply (hq _ hc), he] at h₁
    exact h₁.symm
  · push Not at h
    rw [hZ σ w h, unitH_apply_of_forall_ne h]

/-- **`C` reads a form off the central bonds only** (Core, `def:unit-average`(iii): `C B̃` is
defined for the functions `B̃` on `𝖻^*(𝒪)`): two forms which agree off the central bonds of the
bonds of `cs` have the same image under `C`, where the maps `L q_c`, `c ∈ cs`, are invertible, since
their difference lies in the image of `h` (`eq_unitH_of_forall_ne`, `unitProj_unitH`). -/
theorem unitProj_congr [NeZero m] (hL : Odd L) (hm : 3 ≤ m) {cs : Finset (Fin 4 × Site m)}
    (hq : ∀ c ∈ cs, IsUnit ((L : ℂ) • unitQc r L V c)) {B B' : Form1 N (L * m)}
    (h : ∀ σ w, (∀ c ∈ cs, unitCentralBond L c ≠ (σ, w)) → B σ w = B' σ w) :
    unitProj r L V cs B = unitProj r L V cs B' := by
  rw [← sub_eq_zero, ← map_sub, eq_unitH_of_forall_ne hL hq (Z := B - B')
    fun σ w hσ ↦ sub_eq_zero.2 (h σ w hσ), unitProj_unitH hL hm hq]

end UnitAverage

end WilsonLoop

end CoreLean
