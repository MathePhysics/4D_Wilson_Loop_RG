module

public import CoreLean.WilsonLoop.Core.LieForm
public import CoreLean.WilsonLoop.Core.RealUnitAverage
public import CoreLean.WilsonLoop.Lattice.Glue

/-!
# The coordinates of the fluctuation

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:fluctuation-field`) integrates
the field `V_j` on a set `𝖻'` of bonds of the unit lattice with its averages `W` on a set `𝖼'` of
bonds of the block lattice held fixed.  It does so in the coordinates

`B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)`, `Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W`
(`eq:fluctuation-coordinates`),

where `B̃` is a function on `𝖻'^*` with values in `𝔤` and `V^ref_W` a reference field with the
averages `W`; the averages of `Ψ(W, B̃)` are `W`, `Ψ` is injective, and the Haar measure of `V_j`
is the image of `𝒥(W, B̃) dB̃ dW` (`thm:fluctuation-coordinates`, `eq:fluctuation-jacobian`).  This
file defines the coordinates and proves parts (i) and (ii) of the theorem; the Jacobian and part
(iii) are in `Core/FluctuationJacobian.lean`, the functions on sets of bonds with values in `𝔤`
(`lieForm`, `lieRestrict`) in `Core/LieForm.lean`.

## Main definitions

* `CoreLean.WilsonLoop.linearisedForm`, `linearisedField`: `B'_W(B̃)`, as a form and as a function
  on `𝖻'` with values in `𝔤`; `fluctCoord`: `Ψ(W, B̃)`, a gauge field on `𝖻'`
  (`eq:fluctuation-coordinates`).
* `CoreLean.WilsonLoop.coarseAverage`: the averages on `𝖼'` of a gauge field.
* `CoreLean.WilsonLoop.IsReferenceFamily`: the hypotheses of `thm:fluctuation-coordinates` on the
  family `W ↦ V^ref_W`; `IsReferenceFamily.glue_restrict` builds one from a family read on `𝖻'`
  and completed by the fixed field, `IsCoordinateSetting.isReferenceFamily_singleton` from one
  reference field.

## Main statements

* `thm:fluctuation-coordinates`: (i) `coarseAverage_glue_fluctCoord`, (ii) `injOn_fluctCoord`,
  `exists_fluctCoord_eq`.
* `IsCoordinateSetting.self`, `isCoordinateSetting_self_iff`: the reference field is a setting of
  the coordinates with itself as the fixed field; for a gauge field this is the hypothesis of
  `lem:unit-average-bond` at every `c ∈ 𝖼'`.
* The steps of the proof of (i), (ii):
  `IsCoordinateSetting.norm_unitProj_le_unitFixedRadius_div_two`,
  `IsCoordinateSetting.norm_linearisedForm_le` (`‖C_W B̃‖_∞ ≤ a_7/2`, `‖B'_W(B̃)‖_∞ ≤ a_7`),
  `IsCoordinateSetting.unitAvgLog_unitLinearising` (`F(B') = L Q̃ B`),
  `IsCoordinateSetting.unitAvgLog_linearisedForm` (`F(B'_W(B̃)) = 0`),
  `IsCoordinateSetting.unitProj_lieForm_lieRestrict` (a form in the kernel of `Q̃` is `C` of its
  restriction to `𝖻'^*`), and `IsCoordinateSetting.blockAverage_glue_eq_iff` (the averages of
  `e^{iX} V^ref`, completed by the fixed field, are those of `V^ref` iff `F(X) = 0`); in a real
  setting (`IsRealCoordinateSetting`), `IsRealCoordinateSetting.linearisedForm_apply_mem_lie`,
  `IsRealCoordinateSetting.lieForm_linearisedField` (`B'_W(B̃)` has values in `𝔤`),
  `IsRealCoordinateSetting.norm_lieForm_linearisedField_le` (and, at a gauge field,
  `IsCoordinateSetting.norm_lieForm_linearisedField_le`) and
  `IsRealCoordinateSetting.add_unitH_unitC_apply_mem_lie` (the inverse of the linearising
  transformation is real).

## Implementation notes

* **Values in `𝔤`.**  The Core's `B'_W(B̃)` has values in `𝔤` by `prop:unit-linearising`(ii)
  (reality of `D̃`) and `lem:unit-average-bond`(iv) (reality of `q_c`).  To have `Ψ(W, B̃)` a gauge
  field by definition, `linearisedField` projects the values of the form `linearisedForm` onto
  `𝔤` (`GaugeGroup.LieSpace.proj`), which changes nothing where they lie in `𝔤`: in a real setting
  `linearisedForm` is the extension by zero of `linearisedField`
  (`IsRealCoordinateSetting.lieForm_linearisedField`).
* **Fields on sets of bonds.**  A gauge field on `𝖻'` is a function `𝖻' → G`, with the product
  `Measure.pi` of the Haar measures; its averages on `𝖼'` are taken after gluing it with the fixed
  field off `𝖻'` (`GField.glue`), as in the Core.  A function on `𝖻'^*` with values in `𝔤` is a
  function `𝖻'^* → 𝔤` with the product of the Lebesgue measures of `𝔤` (`volume`).
* **The number `a_8`.**  The Core fixes a number `a_8` subject to the conditions
  `eq:coordinates-constant`, of which only the first, `(2 + 4 L³ C_ul) a_8 ≤ a_7`, is used in the
  proof of (i)–(iii) (the others serve `prop:action-fluctuation`).  The statements here hold for
  every `a_8` with this first condition, positive for the image in (ii), which includes the
  Core's `a_8`; (i), the injectivity in (ii) and (iii) do not need `a_8 > 0`.
* **The proof of (i), (ii)** follows the Core.  The reference fields are gauge fields, so that the
  setting is real (`IsRealCoordinateSetting.of_gField`, `Core/RealUnitAverage.lean`) and
  `B'_W(B̃)` has values in `𝔤`; the averages of `Ψ(W, B̃)` are those of `e^{iB'} V^ref`
  (`IsCoordinateSetting.blockAverage_glue_eq_iff`), and `prop:unit-linearising`(iii) gives (i).
  For the image, `B = B'' + h C̃(B'')` (`IsCoordinateSetting.eq_unitLinearising_add_unitH_unitC`)
  lies in the kernel of `Q̃` and has values in `𝔤`, and `C` reads `B` off the central bonds only
  (`unitProj_congr`), so that `B = C B̃` with `B̃` the restriction of `B` to `𝖻'^*`
  (`IsCoordinateSetting.unitProj_lieForm_lieRestrict`).  Upstream's
  proof (`CoreLean.RetainedUnit.fluct_avg`, `Bprime_inj`, `Bprime_surj`, `fluct_image`,
  `RetainedFluctuationCoordinates.lean`) is on the multiscale lattices and on configurations; the
  proofs here hold on every lattice `L m` with `m ≥ 3` and for the fields with values in `G`.
* **Lattice size.**  As in `Core/CoordinateSetting.lean`, the block lattice has at least three
  points per side.
* **The case of a step.**  The paragraph "the case of a step" of the proof of
  `thm:fluctuation-coordinates` (`V^ref_W = V^{(n)}_W` is a reference family) is
  `HistoryTests.exists_isStepReferenceFamily` in `Core/StepReferenceFamily.lean`; the reference
  field there is glued from `V^{(n)}_W` and the fixed field, a reference family by
  `IsReferenceFamily.glue_restrict` of this file.

## References

* Core, `def:group`, `def:unit-average`, `def:coordinate-setting`, `prop:unit-linearising`,
  `thm:fluctuation-coordinates`, `eq:fluctuation-coordinates`.
-/

@[expose] public section

open Function MeasureTheory Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open GaugeGroup

namespace WilsonLoop

/-! ### The exponential chart of the fields on a set of bonds, completed by a field -/

section GlueChart

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The exponential chart of the fields on a set `B` of bonds, completed by a field**: `e^{iX} z`
completed by `F` off `B` is the configuration `e^{iX}` times `z` completed by `F`, with `X`
extended by zero (`lieForm`). -/
theorem GField.toConfig_glue_expChartAt (B : Finset (Fin 4 × Site n)) (z : B → G.carrier)
    (X : B → LieSpace hG) (F : GField G n) :
    (GField.glue B (LieSpace.expChartAt z X) F).toConfig =
      AverageHolo.moveC (GField.glue B z F).toConfig (lieForm hG B X) := by
  funext σ w
  by_cases hb : (σ, w) ∈ B
  · simp only [GField.toConfig, GField.glue_of_mem hb, AverageHolo.moveC,
      lieForm_apply_of_mem X hb, LieSpace.expChartAt_apply, Subgroup.coe_mul,
      LieSpace.coe_expChart]
  · simp only [GField.toConfig, GField.glue_of_notMem hb, AverageHolo.moveC,
      lieForm_apply_of_notMem X hb, smul_zero, expU_zero, one_mul]

end GlueChart

/-! ### The coordinates `Ψ(W, B̃)` (`eq:fluctuation-coordinates`) -/

section Coordinates

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ)
  [NeZero (L * m)] (S : CoordinateSets L m)

/-- **The form `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)`** (Core, `eq:fluctuation-coordinates`), at the
reference configuration `V = V^ref_W`, for a function `B̃` on `𝖻'^*` with values in `𝔤` extended by
zero: the linearising transformation (`unitLinearising`) of `C_W B̃`. -/
def linearisedForm (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) : Form1 N (L * m) :=
  unitLinearising r L V S.coarse (unitProj r L V S.coarse (lieForm hG S.starBonds B))

/-- **`B'_W(B̃)` as a function on `𝖻'` with values in `𝔤`** (Core, `eq:fluctuation-coordinates`):
the values of `linearisedForm` on `𝖻'`, projected onto `𝔤` (`lieRestrict`).  In a real setting
they lie in `𝔤` (by `prop:unit-linearising`(ii) and `lem:unit-average-bond`(iv)), and the
extension by zero of `linearisedField` is `linearisedForm`
(`IsRealCoordinateSetting.lieForm_linearisedField`; see the module docstring). -/
def linearisedField (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) :
    S.fine → LieSpace hG :=
  fun b ↦ LieSpace.proj hG (linearisedForm hG r L S V B b.1.1 b.1.2)

theorem linearisedField_eq_lieRestrict (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) :
    linearisedField hG r L S V B = lieRestrict hG S.fine (linearisedForm hG r L S V B) :=
  rfl

/-- **The coordinates `Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W`** (Core, `eq:fluctuation-coordinates`), a
gauge field on `𝖻'`, for the reference field `V = V^ref_W`. -/
def fluctCoord (V : GField G (L * m)) (B : S.starBonds → LieSpace hG) : S.fine → G.carrier :=
  fun b ↦ LieSpace.expChart (linearisedField hG r L S V.toConfig B b) * V b.1.1 b.1.2

theorem fluctCoord_apply (V : GField G (L * m)) (B : S.starBonds → LieSpace hG) (b : S.fine) :
    fluctCoord hG r L S V B b =
      LieSpace.expChart (linearisedField hG r L S V.toConfig B b) * V b.1.1 b.1.2 :=
  rfl

variable {hG r L S}

/-- **Off the central bonds, `B'_W(B̃) = B̃`** (Core, after `thm:fluctuation-coordinates`):
`C_W B̃ = B̃` on `𝖻'^*`, and `h_W` vanishes there. -/
theorem linearisedForm_apply_of_mem_starBonds (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) {μ : Fin 4} {x : Site (L * m)} (h : (μ, x) ∈ S.starBonds) :
    linearisedForm hG r L S V B μ x = LieSpace.val (B ⟨(μ, x), h⟩) := by
  have hne := (CoordinateSets.mem_starBonds.1 h).2
  rw [linearisedForm, unitLinearising_apply, Pi.sub_apply, Pi.sub_apply,
    unitH_apply_of_forall_ne hne, sub_zero, unitProj_apply_of_forall_ne hne,
    lieForm_apply_of_mem B h]

/-- **`B'_W(B̃)` vanishes off `𝖻'`**: `C_W B̃` and `h_W D̃_W(C_W B̃)` are carried by `𝖻'^*` and by
the central bonds of `𝖼'`, which lie in `𝖻'`. -/
theorem linearisedForm_apply_of_notMem_fine (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) {μ : Fin 4} {x : Site (L * m)} (h : (μ, x) ∉ S.fine) :
    linearisedForm hG r L S V B μ x = 0 := by
  rw [linearisedForm, unitLinearising_apply, Pi.sub_apply, Pi.sub_apply,
    unitH_apply_of_forall_ne (fun c hc he ↦ h (he ▸ S.unitCentralBond_mem c hc)), sub_zero,
    unitProj_lieForm_apply_of_notMem_fine subset_rfl B h]

/-- **Off the central bonds, `B'_W(B̃)(b) = B̃(b)`**, as elements of `𝔤`. -/
theorem linearisedField_apply_of_mem_starBonds (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) (b : S.fine) (h : b.1 ∈ S.starBonds) :
    linearisedField hG r L S V B b = B ⟨b.1, h⟩ := by
  rw [linearisedField, linearisedForm_apply_of_mem_starBonds V B h, LieSpace.proj_val]

/-- **Off the central bonds, `Ψ(W, B̃)` is the exponential chart** `B̃ ↦ e^{iB̃} V^ref_W` (Core,
after `thm:fluctuation-coordinates`). -/
theorem fluctCoord_apply_of_mem_starBonds (V : GField G (L * m))
    (B : S.starBonds → LieSpace hG) (b : S.fine) (h : b.1 ∈ S.starBonds) :
    fluctCoord hG r L S V B b = LieSpace.expChart (B ⟨b.1, h⟩) * V b.1.1 b.1.2 := by
  rw [fluctCoord_apply, linearisedField_apply_of_mem_starBonds _ B b h]

end Coordinates

/-! ### The coordinates in a setting of the coordinates -/

section RealSetting

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {S : CoordinateSets L m} {F V : Config N (L * m)} (hr : G.IsLogRadius r) (hL : Odd L)

/-- **The reference field is a setting of the coordinates with itself as the fixed field** (Core,
`def:coordinate-setting`(ii), (iii)): `V^ref` equals the fixed field on `𝖿'`, so that its values
there lie in `G`.  The statements about the coordinates `Ψ(W, B̃)` at one reference field that do
not glue with the fixed field read it only through this setting. -/
theorem IsCoordinateSetting.self (hS : IsCoordinateSetting G r S F V) :
    IsCoordinateSetting G r S V V where
  fixed_mem b hb := hS.eq_fixed b hb ▸ hS.fixed_mem b hb
  eq_fixed _ _ := rfl
  near := hS.near

/-- **A gauge field is a setting of the coordinates with itself as the fixed field iff it
satisfies the hypothesis of `lem:unit-average-bond` at every `c ∈ 𝖼'`** (Core,
`def:coordinate-setting`(iii)): its values lie in `G` everywhere. -/
theorem isCoordinateSetting_self_iff {V : GField G (L * m)} :
    IsCoordinateSetting G r S V.toConfig V.toConfig ↔
      ∀ c ∈ S.coarse, ∃ (u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N (L * m)),
        IsNearTrivialWith L G V.toConfig c (unitNearRadius r L) u A :=
  ⟨IsCoordinateSetting.near, fun h ↦ ⟨fun b _ ↦ (V b.1 b.2).2, fun _ _ ↦ rfl, h⟩⟩

section Setting

variable (hS : IsCoordinateSetting G r S F V)
include hS hr hL

/-- **The bound of `C_W B̃`** (Core, the proof of `thm:fluctuation-coordinates`):
`‖C B‖_∞ ≤ (1 + 2 L³ C_ul) ‖B‖_∞ ≤ a_7/2` for `‖B‖_∞ ≤ a_8`, by the first condition of
`eq:coordinates-constant`. -/
theorem IsCoordinateSetting.norm_unitProj_le_unitFixedRadius_div_two (hm : 2 ≤ m) {a₈ : ℝ}
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ a₈) : ‖unitProj r L V S.coarse B‖ ≤ unitFixedRadius r L / 2 := by
  have : NeZero m := ⟨by omega⟩
  have hC := (unitConst_pos hr.pos hL.pos).le
  calc ‖unitProj r L V S.coarse B‖ ≤ (1 + 2 * L ^ 3 * unitConst r L) * ‖B‖ :=
        hS.norm_unitProj_le hr hL hm B
    _ ≤ (1 + 2 * L ^ 3 * unitConst r L) * a₈ := by gcongr
    _ ≤ unitFixedRadius r L / 2 := by linarith

/-- **The bound of `B'_W(B̃)`** (Core, the proof of `thm:fluctuation-coordinates`):
`‖B'_W(B̃)‖_∞ ≤ a_7` for `‖C_W B̃‖_∞ ≤ a_7/2`. -/
theorem IsCoordinateSetting.norm_linearisedForm_le (hm : 2 ≤ m) {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L / 2) :
    ‖linearisedForm hG r L S V B‖ ≤ unitFixedRadius r L := by
  have : NeZero m := ⟨by omega⟩
  exact hS.norm_unitLinearising_le hr hL hm hB

/-- **The left side of `eq:unit-average` at `B' = B - h D̃(B)` is `L Q̃ B`** (Core, the proof of
`thm:fluctuation-coordinates`(i), (ii)): `F(B')(c) = L (Q̃ B')(c) + C̃(B')(c) = L (Q̃ B)(c)` at
every `c ∈ 𝖼'`, for `‖B‖_∞ ≤ a_7` (`eq:unit-average`, `prop:unit-linearising`(iii)). -/
theorem IsCoordinateSetting.unitAvgLog_unitLinearising (hm : 3 ≤ m) {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ unitFixedRadius r L) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    unitAvgLog r L V (unitLinearising r L V S.coarse B) c.1 c.2 =
      (L : ℂ) • unitQ r L V B c.1 c.2 := by
  have : NeZero m := ⟨by omega⟩
  rw [unitAvgLog_apply_eq_add, hS.unitQ_unitLinearising_add_unitC hr hL hm hB hc]

/-- **`F(B'_W(B̃)) = 0` on `𝖼'`** (Core, the proof of `thm:fluctuation-coordinates`(i)): since
`C_W B̃` lies in the kernel of `Q̃`, `F(B') = L Q̃ C_W B̃ = 0`
(`IsCoordinateSetting.unitAvgLog_unitLinearising`). -/
theorem IsCoordinateSetting.unitAvgLog_linearisedForm (hm : 3 ≤ m)
    {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L)
    {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    unitAvgLog r L V (linearisedForm hG r L S V B) c.1 c.2 = 0 := by
  have : NeZero m := ⟨by omega⟩
  rw [linearisedForm, hS.unitAvgLog_unitLinearising hr hL hm hB hc,
    unitQ_unitProj hL hm hc (hS.isUnit_unitQc hr hL (by omega) hc), smul_zero]

/-- **A form in the kernel of `Q̃` is `C` of its restriction to `𝖻'^*`** (Core, the proof of
`thm:fluctuation-coordinates`(ii): `B = C B̃`): if `(Q̃ B)(c) = 0` at every `c ∈ 𝖼'`, `B` vanishes
off `𝖻'` and has values in `𝔤` on `𝖻'^*`, then `B = C B̃` with `B̃` the restriction of `B` to
`𝖻'^*`, since `C` reads `B` off the central bonds only (`unitProj_congr`) and fixes the kernel of
`Q̃` (`unitProj_eq_self`). -/
theorem IsCoordinateSetting.unitProj_lieForm_lieRestrict (hm : 3 ≤ m) {B : Form1 N (L * m)}
    (hQ : ∀ c ∈ S.coarse, unitQ r L V B c.1 c.2 = 0) (h₀ : ∀ μ x, (μ, x) ∉ S.fine → B μ x = 0)
    (hBg : ∀ b ∈ S.starBonds, B b.1 b.2 ∈ G.lie) :
    unitProj r L V S.coarse (lieForm hG S.starBonds (lieRestrict hG S.starBonds B)) = B := by
  have : NeZero m := ⟨by omega⟩
  refine (unitProj_congr hL hm (fun c hc ↦ hS.isUnit_unitQc hr hL (by omega) hc)
    fun σ w hσ ↦ ?_).trans (unitProj_eq_self hQ)
  by_cases h : (σ, w) ∈ S.starBonds
  · rw [lieForm_apply_of_mem _ h, val_lieRestrict_apply_of_mem (hBg _ h)]
  · rw [lieForm_apply_of_notMem _ h,
      h₀ σ w fun hf ↦ h (CoordinateSets.mem_starBonds.2 ⟨hf, hσ⟩)]

end Setting

namespace IsRealCoordinateSetting

variable (hS : IsRealCoordinateSetting G r S F V)
include hS hr hL

/-- **`B'_W(B̃)` has values in `𝔤`** (Core, the proof of `thm:fluctuation-coordinates`, by
`prop:unit-linearising`(ii)) in a real setting, for `‖C_W B̃‖_∞ ≤ a_7`: `C_W B̃` has values in
`𝔤`, `q_c` and `h` preserving `𝔤`, and so has `h D̃(C_W B̃)`. -/
theorem linearisedForm_apply_mem_lie (hm : 2 ≤ m) {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L)
    (σ : Fin 4) (w : Site (L * m)) : linearisedForm hG r L S V B σ w ∈ G.lie :=
  hS.unitLinearising_apply_mem_lie hG hr hL hm hB
    ((hS.isRealUnitAverage hG hr hL hm).unitProj_apply_mem_lie hG (lieForm_apply_mem B)) σ w

/-- **`B'_W(B̃)` as a form is the extension by zero of the function `B'_W(B̃)` on `𝖻'`** in a real
setting, for `‖C_W B̃‖_∞ ≤ a_7`: `linearisedField` changes nothing on `𝖻'`, where the values lie in
`𝔤`, and the form vanishes off `𝖻'`. -/
theorem lieForm_linearisedField (hm : 2 ≤ m) {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L) :
    lieForm hG S.fine (linearisedField hG r L S V B) = linearisedForm hG r L S V B := by
  rw [linearisedField_eq_lieRestrict]
  exact lieForm_lieRestrict (fun b _ ↦ hS.linearisedForm_apply_mem_lie hr hL hm hB b.1 b.2)
    fun _ _ ↦ linearisedForm_apply_of_notMem_fine _ _

/-- **`B'_W(B̃)` is small** (Core, the proof of `thm:fluctuation-coordinates`): in a real setting,
the function `B'_W(B̃)` on `𝖻'` has `‖B'_W(B̃)‖_∞ ≤ a_7` for `‖C_W B̃‖_∞ ≤ a_7/2`. -/
theorem norm_lieForm_linearisedField_le (hm : 2 ≤ m) {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L / 2) :
    ‖lieForm hG S.fine (linearisedField hG r L S V B)‖ ≤ unitFixedRadius r L := by
  rw [hS.lieForm_linearisedField hr hL hm
    (hB.trans (half_le_self (unitFixedRadius_pos hr.pos hL.pos).le))]
  exact hS.norm_linearisedForm_le hr hL hm hB

/-- **The inverse of the linearising transformation is real** (Core, the proof of
`thm:fluctuation-coordinates`(ii)): in a real setting, for a form `B'` with values in `𝔤` and
`‖B'‖_∞ < r_0`, `B' + h C̃(B')` has values in `𝔤` (`lem:unit-average-bond`(iv)). -/
theorem add_unitH_unitC_apply_mem_lie (hG : G.LieInput) (hm : 2 ≤ m) {B' : Form1 N (L * m)}
    (hB' : ‖B'‖ < unitRadius r L) (hBg : ∀ σ w, B' σ w ∈ G.lie) (σ : Fin 4) (w : Site (L * m)) :
    (B' + unitH r L V S.coarse (unitC r L V B')) σ w ∈ G.lie := by
  refine (lieSubmodule hG).add_mem (hBg σ w)
    ((hS.isRealUnitAverage hG hr hL hm).unitH_apply_mem_lie hG (fun c hc ↦ ?_) σ w)
  obtain ⟨u, A, h⟩ := hS.near c hc
  exact unitC_apply_mem_lie hG hr hL hm h (hS.valuedIn_lie hr hL hc h) (fun σ w _ _ ↦ hBg σ w)
    ((blockNorm_le_norm c _).trans_lt hB')

end IsRealCoordinateSetting

end RealSetting

/-! ### `thm:fluctuation-coordinates` -/

section Theorem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ} {r : ℝ}
  (hr : G.IsLogRadius r) {L : ℕ} [NeZero (L * m)] (S : CoordinateSets L m)

/-- **The averages on `𝖼'` of a gauge field of the unit lattice**: `c ↦ M(V)(c)`, a gauge field
on `𝖼'`. -/
def coarseAverage (V : GField G (L * m)) : S.coarse → G.carrier :=
  fun c ↦ blockAverage G hr L V c.1.1 c.1.2

variable {S} in
omit [CompactSpace G.carrier] in
/-- **A field completed by the fixed field off `𝖻'`, on the two blocks of `c ∈ 𝖼'`**: a gauge field
`X` which equals the fixed field `F` on `𝖿'`, with its values off `𝖻'` replaced by those of `F`, is
`X` on the bonds of the two blocks of every `c ∈ 𝖼'`, which lie in `𝖻' ∪ 𝖿'`
(`CoordinateSets.mem_fine_or_mem_fixedBonds`). -/
theorem CoordinateSets.glue_restrict_apply_of_mem_bondsIn {F X : GField G (L * m)}
    (hX : ∀ b ∈ S.fixedBonds, X b.1 b.2 = F b.1 b.2) {c : Fin 4 × Site m} (hc : c ∈ S.coarse)
    {b : Fin 4 × Site (L * m)} (hb : b ∈ Form1.bondsIn (blockPair L c.1 c.2)) :
    GField.glue S.fine (GField.restrict S.fine X) F b.1 b.2 = X b.1 b.2 := by
  rcases S.mem_fine_or_mem_fixedBonds hc hb with h | h
  · rw [GField.glue_of_mem h, GField.restrict_apply]
  · rw [GField.glue_of_notMem h.1, hX b h]

variable {S} in
omit [CompactSpace G.carrier] in
/-- **A setting of the coordinates, completed by the fixed field off `𝖻'`, is a setting**: the
coordinates read the reference field on the bonds of the two blocks of the bonds of `𝖼'` only
(`IsNearTrivialWith.congr_config`), where the completed field is the field
(`CoordinateSets.glue_restrict_apply_of_mem_bondsIn`). -/
theorem IsCoordinateSetting.glue_restrict {F X : GField G (L * m)}
    (hX : IsCoordinateSetting G r S F.toConfig X.toConfig) :
    IsCoordinateSetting G r S F.toConfig
      (GField.glue S.fine (GField.restrict S.fine X) F).toConfig where
  fixed_mem := hX.fixed_mem
  eq_fixed b hb := by simp only [GField.toConfig, GField.glue_of_notMem hb.1]
  near c hc := by
    obtain ⟨u, A, h⟩ := hX.near c hc
    refine ⟨u, A, h.congr_config fun σ w hw hw' ↦ ?_⟩
    simp only [GField.toConfig]
    rw [CoordinateSets.glue_restrict_apply_of_mem_bondsIn (b := (σ, w))
      (fun b hb ↦ Subtype.ext (hX.eq_fixed b hb)) hc ⟨hw, hw'⟩]

variable {hr S} in
/-- **The averages on `𝖼'` of a field completed by the fixed field off `𝖻'`** are those of the
field, if it equals the fixed field on `𝖿'`: the average at `c` reads the bonds of the two blocks
of `c` (`lem:average`(ii), `Config.blockAverage_congr`), for an odd `L` and `m ≥ 2`. -/
theorem coarseAverage_glue_restrict (hL : Odd L) (hm : 2 ≤ m) {F X : GField G (L * m)}
    (hX : ∀ b ∈ S.fixedBonds, X b.1 b.2 = F b.1 b.2) :
    coarseAverage hr S (GField.glue S.fine (GField.restrict S.fine X) F) =
      coarseAverage hr S X := by
  funext c
  refine Subtype.ext ?_
  simp only [coarseAverage, coe_blockAverage_apply]
  exact Config.blockAverage_congr hL hm fun σ w hw hw' ↦ by
    simp only [GField.toConfig]
    rw [CoordinateSets.glue_restrict_apply_of_mem_bondsIn (b := (σ, w)) hX c.2 ⟨hw, hw'⟩]

/-- **The hypotheses of `thm:fluctuation-coordinates` on the reference fields**: `𝒲` is a Borel
set of gauge fields on `𝖼'`, and for `W ∈ 𝒲` the gauge field `V^ref_W = Vref W` depends
continuously on `W`, forms with the sets `S` and the fixed field `F` a setting of the coordinates
(`IsCoordinateSetting`), and has the averages `M(V^ref_W)(c) = W(c)` on `𝖼'`. -/
structure IsReferenceFamily (F : GField G (L * m)) (𝒲 : Set (S.coarse → G.carrier))
    (Vref : (S.coarse → G.carrier) → GField G (L * m)) : Prop where
  /-- `𝒲` is a Borel set. -/
  measurableSet : MeasurableSet 𝒲
  /-- `V^ref_W` depends continuously on `W ∈ 𝒲`. -/
  continuousOn : ContinuousOn Vref 𝒲
  /-- `V^ref_W` forms a setting of the coordinates with the fixed field. -/
  isCoordinateSetting : ∀ W ∈ 𝒲, IsCoordinateSetting G r S F.toConfig (Vref W).toConfig
  /-- `V^ref_W` has the averages `W` on `𝖼'`. -/
  coarseAverage_eq : ∀ W ∈ 𝒲, coarseAverage hr S (Vref W) = W

variable {hr S} {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)}
  {Vref : (S.coarse → G.carrier) → GField G (L * m)} {a₈ : ℝ}

/-- **A reference family on a Borel subset of `𝒲`**: the Core's `𝒲` is any Borel set of fields
`W` with the hypotheses of `thm:fluctuation-coordinates`. -/
theorem IsReferenceFamily.mono (h : IsReferenceFamily hr S F 𝒲 Vref)
    {𝒲' : Set (S.coarse → G.carrier)} (h𝒲' : MeasurableSet 𝒲') (hsub : 𝒲' ⊆ 𝒲) :
    IsReferenceFamily hr S F 𝒲' Vref :=
  ⟨h𝒲', h.continuousOn.mono hsub, fun W hW ↦ h.isCoordinateSetting W (hsub hW),
    fun W hW ↦ h.coarseAverage_eq W (hsub hW)⟩

variable (hr) in
/-- **A single reference field is a reference family on the point of its averages**: a gauge
field `V` which forms a setting of the coordinates with the fixed field is the constant family on
`{M(V)}`.  This is how the statements about a family `W ↦ V^ref_W` (`IsReferenceFamily`) apply to
one reference field. -/
theorem IsCoordinateSetting.isReferenceFamily_singleton {V : GField G (L * m)}
    (hS : IsCoordinateSetting G r S F.toConfig V.toConfig) :
    IsReferenceFamily hr S F {coarseAverage hr S V} fun _ ↦ V :=
  ⟨measurableSet_singleton _, continuousOn_const, fun _ _ ↦ hS, fun _ hW ↦ hW.symm ▸ rfl⟩

/-- **A family completed by the fixed field off `𝖻'` is a reference family** (Core,
`thm:fluctuation-coordinates`: `V^ref_W` is a gauge field on `𝖻' ∪ 𝖿'`): if `𝒲` is a Borel set,
the values of `Vref W` on `𝖻'` depend continuously on `W ∈ 𝒲`, and `Vref W` forms a setting of the
coordinates with the fixed field and has the averages `W` on `𝖼'`, then `Vref W` on `𝖻'`, completed
by the fixed field `F` on the other bonds, is a reference family
(`IsCoordinateSetting.glue_restrict`, `coarseAverage_glue_restrict`), for an odd `L` and
`m ≥ 2`. -/
theorem IsReferenceFamily.glue_restrict (hL : Odd L) (hm : 2 ≤ m) (h𝒲 : MeasurableSet 𝒲)
    (hcont : ContinuousOn (fun W ↦ GField.restrict S.fine (Vref W)) 𝒲)
    (hset : ∀ W ∈ 𝒲, IsCoordinateSetting G r S F.toConfig (Vref W).toConfig)
    (havg : ∀ W ∈ 𝒲, coarseAverage hr S (Vref W) = W) :
    IsReferenceFamily hr S F 𝒲 fun W ↦ GField.glue S.fine (GField.restrict S.fine (Vref W)) F where
  measurableSet := h𝒲
  continuousOn := (GField.continuous_glue_left _ F).comp_continuousOn hcont
  isCoordinateSetting W hW := (hset W hW).glue_restrict
  coarseAverage_eq W hW := by
    rw [coarseAverage_glue_restrict hL hm fun b hb ↦ Subtype.ext ((hset W hW).eq_fixed b hb),
      havg W hW]

omit [CompactSpace G.carrier] in
/-- **`e^{iX} V^ref` completed by the fixed field, on the two blocks of `c ∈ 𝖼'`** (Core, the proof
of `thm:fluctuation-coordinates`, "the fixed field"): for a gauge field `v = e^{iX} V^ref` on `𝖻'`,
with a function `X` on `𝖻'` with values in `𝔤`, `v` completed by the fixed field is the
configuration `e^{iX} V^ref` (`X` extended by zero) on the bonds of `B^1(c)`, which lie in
`𝖻' ∪ 𝖿'`, since `V^ref` is the fixed field on `𝖿'`. -/
theorem IsCoordinateSetting.toConfig_glue_apply_eq_moveC {V : GField G (L * m)}
    (hS : IsCoordinateSetting G r S F.toConfig V.toConfig) {v : S.fine → G.carrier}
    {X : S.fine → LieSpace hG} (hv : ∀ b, v b = LieSpace.expChart (X b) * V b.1.1 b.1.2)
    {c : Fin 4 × Site m} (hc : c ∈ S.coarse) {σ : Fin 4} {w : Site (L * m)}
    (hw : blockPair L c.1 c.2 w) (hw' : blockPair L c.1 c.2 (w + unit _ σ)) :
    (GField.glue S.fine v F).toConfig σ w =
      AverageHolo.moveC V.toConfig (lieForm hG S.fine X) σ w := by
  rw [show v = LieSpace.expChartAt (GField.restrict S.fine V) X from funext hv,
    GField.toConfig_glue_expChartAt]
  simp only [AverageHolo.moveC]
  congr 1
  by_cases hb : (σ, w) ∈ S.fine
  · simp only [GField.toConfig, GField.glue_of_mem hb, GField.restrict_apply]
  · have hf := hS.eq_fixed (σ, w) ⟨hb, c, hc, hw, hw'⟩
    simp only [GField.toConfig] at hf
    simp only [GField.toConfig, GField.glue_of_notMem hb, hf]

/-- **The averages of `e^{iX} V^ref` on `𝖼'`, completed by the fixed field** (Core, the proof of
`thm:fluctuation-coordinates`, "the fixed field"): for a gauge field `v = e^{iX} V^ref` on `𝖻'`,
with a function `X` on `𝖻'` with values in `𝔤` and `‖X‖_∞ < r_0`, the average at `c ∈ 𝖼'` of `v`
completed by the fixed field is that of `V^ref` if and only if `F(X)(c) = 0` (`eq:unit-average`,
`X` extended by zero).  The average at `c` reads the bonds of `B^1(c)` (`lem:average`(ii)), where
`v` completed by the fixed field is `e^{iX} V^ref` (`toConfig_glue_apply_eq_moveC`), and the matrix
under the logarithm of `eq:unit-average` is within `1/4` of `1` (`lem:unit-average-bond`(i)). -/
theorem IsCoordinateSetting.blockAverage_glue_eq_iff {V : GField G (L * m)}
    (hS : IsCoordinateSetting G r S F.toConfig V.toConfig) (hL : Odd L) (hm : 2 ≤ m)
    {v : S.fine → G.carrier} {X : S.fine → LieSpace hG}
    (hv : ∀ b, v b = LieSpace.expChart (X b) * V b.1.1 b.1.2)
    (hX : ‖lieForm hG S.fine X‖ < unitRadius r L) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    blockAverage G hr L (GField.glue S.fine v F) c.1 c.2 = blockAverage G hr L V c.1 c.2 ↔
      unitAvgLog r L V.toConfig (lieForm hG S.fine X) c.1 c.2 = 0 := by
  have e : (GField.glue S.fine v F).toConfig.blockAverage r L c.1 c.2 =
      (AverageHolo.moveC V.toConfig (lieForm hG S.fine X)).blockAverage r L c.1 c.2 :=
    Config.blockAverage_congr hL hm fun _ _ hw hw' ↦ hS.toConfig_glue_apply_eq_moveC hv hc hw hw'
  obtain ⟨u, A, h⟩ := hS.near c hc
  rw [Subtype.ext_iff, coe_blockAverage_apply, coe_blockAverage_apply, e,
    unitAvgLog_apply_eq_zero_iff ((norm_blockAverage_mul_inv_sub_one_le hr hL hm h
      ((blockNorm_le_norm c _).trans_lt hX)).trans_lt (by norm_num))]

omit [CompactSpace G.carrier] in
/-- **`‖B'_V(B̃)‖_∞ ≤ a_7`** (Core, the proof of `thm:fluctuation-coordinates`, "the number
`a_8`"), at a reference field `V` which is a gauge field forming a setting of the coordinates, for
`‖B̃‖_∞ ≤ a_8`. -/
theorem IsCoordinateSetting.norm_lieForm_linearisedField_le (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) {V : GField G (L * m)} (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B : S.starBonds → LieSpace hG} (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    ‖lieForm hG S.fine (linearisedField hG r L S V.toConfig B)‖ ≤ unitFixedRadius r L :=
  have hR := IsRealCoordinateSetting.of_gField hS
  hR.norm_lieForm_linearisedField_le hr hL hm
    (hR.norm_unitProj_le_unitFixedRadius_div_two hr hL hm ha₈' hB)

/-- **`‖B'_W(B̃)‖_∞ ≤ a_7`** (Core, the proof of `thm:fluctuation-coordinates`, "the number
`a_8`"), for `W ∈ 𝒲` and `‖B̃‖_∞ ≤ a_8`. -/
theorem IsReferenceFamily.norm_lieForm_linearisedField_le (hL : Odd L) (hm : 2 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    ‖lieForm hG S.fine (linearisedField hG r L S (Vref W).toConfig B)‖ ≤ unitFixedRadius r L :=
  (hV.isCoordinateSetting W hW).norm_lieForm_linearisedField_le hr hL hm ha₈' hB

/-- **`a_7 < π`** (`unitFixedRadius_le_one_div_192`): the exponential chart is injective on the ball
of the radius `a_7`. -/
theorem unitFixedRadius_lt_pi (hr₀ : 0 < r) (hL : 0 < L) : unitFixedRadius r L < Real.pi := by
  linarith [unitFixedRadius_le_one_div_192 hr₀ hL, Real.pi_gt_three]

/-- **`a_8 < log 2`**: under the first condition of `eq:coordinates-constant`, the functions `B̃`
with `‖B̃‖_∞ ≤ a_8` have values in the ball `‖X‖ < log 2` of `lem:haar-density`, since
`a_8 ≤ a_7/2 ≤ r_0/4 ≤ 1/4`. -/
theorem lt_log_two_of_mul_le_unitFixedRadius (hr₀ : 0 < r) (hL : 0 < L)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) : a₈ < Real.log 2 := by
  have h7 := unitFixedRadius_le_unitRadius_div_two hr₀ hL
  have h1 := unitRadius_le_one (r := r) hL
  have hC := unitConst_pos hr₀ hL
  have hlog := Real.log_two_gt_d9
  rcases lt_or_ge a₈ 0 with ha | ha
  · linarith
  · nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 3) hC.le) ha]

/-- **`thm:fluctuation-coordinates`(i)**: the averages of `Ψ(W, B̃)` on `𝖼'`, taken with the fixed
field on `𝖿'`, are `W`, for `W ∈ 𝒲` and `‖B̃‖_∞ ≤ a_8`. -/
theorem coarseAverage_glue_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    coarseAverage hr S (GField.glue S.fine (fluctCoord hG r L S (Vref W) B) F) = W := by
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W hW)
  have hC := hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB
  have hC' := hC.trans (half_le_self (unitFixedRadius_pos hr.pos hL.pos).le)
  have hX := (hV.norm_lieForm_linearisedField_le hL (by omega) ha₈' hW hB).trans_lt
    ((unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos).trans_lt
      (half_lt_self (unitRadius_pos hr.pos hL.pos)))
  conv_rhs => rw [← hV.coarseAverage_eq W hW]
  funext c
  refine (hS.blockAverage_glue_eq_iff hL (by omega) (fun b ↦ fluctCoord_apply hG r L S _ B b) hX
    c.2).2 ?_
  rw [hS.lieForm_linearisedField hr hL (by omega) hC']
  exact hS.unitAvgLog_linearisedForm hr hL hm hC' c.2

/-- **`thm:fluctuation-coordinates`(ii), injectivity**: `(W, B̃) ↦ Ψ(W, B̃)` is injective on the
pairs with `W ∈ 𝒲` and `‖B̃‖_∞ ≤ a_8`. -/
theorem injOn_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    Set.InjOn (fun p : (S.coarse → G.carrier) × (S.starBonds → LieSpace hG) ↦
        fluctCoord hG r L S (Vref p.1) p.2)
      (𝒲 ×ˢ {B | ‖lieForm hG S.starBonds B‖ ≤ a₈}) := by
  have : NeZero m := ⟨by omega⟩
  rintro ⟨W₁, B₁⟩ ⟨hW₁, hB₁⟩ ⟨W₂, B₂⟩ ⟨hW₂, hB₂⟩ he
  simp only [Set.mem_ofPred_eq] at hW₁ hW₂ hB₁ hB₂ he
  -- the averages: `W₁ = W₂` by (i)
  obtain rfl : W₁ = W₂ := by
    rw [← coarseAverage_glue_fluctCoord hL hm hV ha₈' hW₁ hB₁, he,
      coarseAverage_glue_fluctCoord hL hm hV ha₈' hW₂ hB₂]
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W₁ hW₁)
  have hC₁ := hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB₁
  have hC₂ := hS.norm_unitProj_le_unitFixedRadius_div_two hr hL (by omega) ha₈' hB₂
  have ha₇ := unitFixedRadius_pos hr.pos hL.pos
  -- `B'` is small, so that the exponential chart is injective there
  have hπ := unitFixedRadius_lt_pi hr.pos hL.pos
  -- `e^{iB'₁} = e^{iB'₂}` on every bond gives `B'₁ = B'₂`
  have hfield : linearisedField hG r L S (Vref W₁).toConfig B₁ =
      linearisedField hG r L S (Vref W₁).toConfig B₂ := funext fun b ↦
    LieSpace.injOn_expChart
      ((norm_val_le_norm_lieForm _ b).trans_lt
        ((hS.norm_lieForm_linearisedField_le hr hL (by omega) hC₁).trans_lt hπ))
      ((norm_val_le_norm_lieForm _ b).trans_lt
        ((hS.norm_lieForm_linearisedField_le hr hL (by omega) hC₂).trans_lt hπ))
      (mul_right_cancel (congrFun he b))
  have hform : linearisedForm hG r L S (Vref W₁).toConfig B₁ =
      linearisedForm hG r L S (Vref W₁).toConfig B₂ := by
    rw [← hS.lieForm_linearisedField hr hL (by omega) (hC₁.trans (half_le_self ha₇.le)), hfield,
      hS.lieForm_linearisedField hr hL (by omega) (hC₂.trans (half_le_self ha₇.le))]
  -- the injectivity of the linearising transformation gives `C B̃₁ = C B̃₂`, and `B̃` is the
  -- restriction of `C B̃` to `𝖻'^*`
  have hC := hS.injOn_unitLinearising hr hL hm
    (mem_closedBall_zero_iff.2 (hC₁.trans (half_le_self ha₇.le)))
    (mem_closedBall_zero_iff.2 (hC₂.trans (half_le_self ha₇.le))) hform
  refine Prod.ext rfl ?_
  rw [← lieRestrict_unitProj_lieForm (r := r) (V := (Vref W₁).toConfig) subset_rfl B₁, hC,
    lieRestrict_unitProj_lieForm subset_rfl]

/-- **`thm:fluctuation-coordinates`(ii), the image**: a gauge field `V_j` on `𝖻'` whose averages
`W` on `𝖼'` (with the fixed field) lie in `𝒲` and which satisfies
`‖(1/i) log(V_j(b) V^ref_W(b)⁻¹)‖ ≤ a_8/4` on `𝖻'` is `Ψ(W, B̃)` for some `B̃` with
`‖B̃‖_∞ ≤ a_8`.  The hypothesis on `V_j` is stated as `V_j(b) = e^{iX} V^ref_W(b)` with `X ∈ 𝔤`,
`‖X‖ ≤ a_8/4` in the operator norm (the norm of the Core): this is the Core's hypothesis, since
`log e^{iX} = iX` for `‖X‖ < log 2` (`lem:logarithm`(i)) and the logarithm of an element of `G`
near `1` is `i` times an element of `𝔤` (`lem:logarithm`(ii)); it does not read the logarithm
series `LogM` outside its domain, where `LogM` has no meaning. -/
theorem exists_fluctCoord_eq (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref) (ha₈ : 0 < a₈)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {Vj : S.fine → G.carrier} (hW : coarseAverage hr S (GField.glue S.fine Vj F) ∈ 𝒲)
    (hVj : ∀ b : S.fine, ∃ X : LieSpace hG, ‖LieSpace.val X‖ ≤ a₈ / 4 ∧
      Vj b = LieSpace.expChart X *
        Vref (coarseAverage hr S (GField.glue S.fine Vj F)) b.1.1 b.1.2) :
    ∃ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ ∧
      fluctCoord hG r L S (Vref (coarseAverage hr S (GField.glue S.fine Vj F))) B = Vj := by
  have : NeZero m := ⟨by omega⟩
  set W := coarseAverage hr S (GField.glue S.fine Vj F)
  choose X hX hXe using hVj
  have hS := IsRealCoordinateSetting.of_gField (hV.isCoordinateSetting W hW)
  have ha : a₈ ≤ unitFixedRadius r L / 2 := by
    have : 0 ≤ 4 * (L : ℝ) ^ 3 * unitConst r L * a₈ :=
      mul_nonneg (by have := unitConst_pos hr.pos hL.pos; positivity) ha₈.le
    linarith
  -- `B'' = (1/i) log(V_j V^ref_W⁻¹)`, a function on `𝖻'` with values in `𝔤`
  have hB'' : ‖lieForm hG S.fine X‖ ≤ a₈ / 4 := (norm_lieForm_le_iff (by positivity)).2 hX
  have hB''r : ‖lieForm hG S.fine X‖ < unitRadius r L := by
    linarith [unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos]
  -- `B = B'' + h C̃(B'')`, the preimage of `B''` under the linearising transformation
  obtain ⟨B, hB, hBe⟩ := hS.exists_unitLinearising_eq hr hL hm (B' := lieForm hG S.fine X)
    (by linarith)
  have hBdef := hS.eq_unitLinearising_add_unitH_unitC hr hL hm hB
  rw [hBe] at hBdef
  -- `M(e^{iB''} V^ref)(c) = W(c) = M(V^ref)(c)`, so `L Q̃ B = F(B'') = 0` on `𝖼'`
  have hQ : ∀ c ∈ S.coarse, unitQ r L (Vref W).toConfig B c.1 c.2 = 0 := fun c hc ↦ by
    have hF := (hS.blockAverage_glue_eq_iff hL (by omega) hXe hB''r hc).1
      (congrFun (hV.coarseAverage_eq W hW) ⟨c, hc⟩).symm
    rw [← hBe, hS.unitAvgLog_unitLinearising hr hL hm hB hc] at hF
    exact (smul_eq_zero.1 hF).resolve_left (Nat.cast_ne_zero.2 hL.pos.ne')
  -- `‖B‖_∞ ≤ ‖B''‖_∞ + ‖B‖_∞/6`, so `‖B‖_∞ ≤ a_8`
  have hBn : ‖B‖ ≤ a₈ := by
    have h₁ := hS.norm_unitLinearising_sub_le_div_six hr hL (by omega) hB
    rw [hBe] at h₁
    have h₂ := norm_sub_le (lieForm hG S.fine X) (lieForm hG S.fine X - B)
    rw [sub_sub_cancel] at h₂
    linarith
  -- `B` has values in `𝔤`
  have hBg : ∀ σ w, B σ w ∈ G.lie := fun σ w ↦ by
    rw [hBdef]
    exact hS.add_unitH_unitC_apply_mem_lie hr hL hG (by omega) hB''r (lieForm_apply_mem X) σ w
  -- `B = C B̃` with `B̃` the restriction of `B` to `𝖻'^*`, so that `B'_W(B̃) = B''`
  have hCB := hS.unitProj_lieForm_lieRestrict (hG := hG) hr hL hm hQ
    (fun σ w hf ↦ by
      rw [hBdef, Pi.add_apply, Pi.add_apply, lieForm_apply_of_notMem _ hf,
        unitH_apply_of_forall_ne (fun c hc e ↦ hf (e ▸ S.unitCentralBond_mem c hc)), add_zero])
    fun b _ ↦ hBg b.1 b.2
  refine ⟨lieRestrict hG S.starBonds B, (norm_lieForm_le_iff ha₈.le).2 fun b ↦ ?_,
    funext fun b ↦ ?_⟩
  · rw [val_lieRestrict_apply_of_mem (hBg _ _)]
    exact (Form1.norm_apply_le _ _ _).trans hBn
  · rw [fluctCoord_apply, hXe b, linearisedField, linearisedForm, hCB, hBe,
      lieForm_apply_of_mem X b.2, LieSpace.proj_val]

end Theorem

end WilsonLoop

end CoreLean
