module

public import CoreLean.GridGoodExists
public import CoreLean.StepTorusExist
public import CoreLean.WilsonLoop.Core.BlockSizeGrowth
public import CoreLean.WilsonLoop.Core.LevelRegularFamily

/-!
# The numbers of the families for the small-field step

The families of regular terms along the chain are formed with numbers chosen before the regime
(`RegularFamilyNumbers`: the constants `P₀` of `def:derived-minimiser`, the numbers `A` of a pair
setting, and the decay rate `κ`).  Upstream's `small_field_step` (Core `thm:small-field-step`) asks
more of them: conditions on `P₀` for the grid maps (`RetainedUnit.GridGood`), a pair setting formed
with given numbers `ν` and with `κ₁ = 2^{10} κ` (`PairSetting.HasNumbers`), and `κ ≥ 2^{15}`.  This
file gives numbers with all of these, in the order of the choices of that theorem.

## Main definitions

* `PairSettingNumbers.HasNumbers`: the numbers `A` are those of `ν` and `κ`; upstream's
  `PairSetting.HasNumbers` before the torus is chosen.

## Main statements

* `PairSettingNumbers.blockThreshold_le_affine`: the threshold of the block size is at most
  `L max {1, T(0)} + L 2¹⁴ κ₁ / δ_M + 2 (27 + L) M_c`, affine in `κ₁`; with the numbers of `ν` and
  `κ`, affine in `κ` (`PairSettingNumbers.HasNumbers.blockThreshold_le_affine`).
* `exists_good_gridGood`: the constants `P₀` exist, for every `β_b ∈ (0, 1)`.
* `exists_regularFamilyNumbers`: for these constants, `β_d ≤ β_b`, all `R_W`, `m_w` and `δ₁ > 0`,
  there are numbers `ν` with the conditions of `small_field_step`, such that for all `κ ≥ 2^{15}`
  and `B_r ≥ 1` there are numbers of families with `P₀`, `κ`, `B_r` and `ν`.
* `ZeroCouplingSetting.hasNumbers_levelPairSetting`: the pair settings of the levels of the chain
  then have the numbers `P₀`, `ν` and `κ`.

## Implementation notes

* **The order of the choices.**  In `small_field_step` the number `β_d` comes after `P₀`; then
  `R_W`, `m_w` and `δ₁`, which depend on `P₀` and `β_d`; then `ν`; then `κ`, and `B_r` after `κ`.
  So `exists_regularFamilyNumbers` gives `ν` before `κ` and `B_r`.
* The threshold `2^{15}` (upstream's `kappaL`) is above that of `cor:infinite-volume-coefficient`,
  which `RegularFamilyNumbers` asks (`polarisationKappa_le_kappaL`).

## References

* Core `def:derived-minimiser`, `def:minimal-sequence`, `def:block-size`, `def:grid-maps`,
  `thm:small-field-step`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages RetainedSmallField RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace RetainedSmallField

/-- **The threshold `2^{15}` of the small-field step is above that of the polarisation** (Core
`thm:small-field-step`, `cor:infinite-volume-coefficient`). -/
theorem polarisationKappa_le_kappaL : polarisationKappa ≤ kappaL := by
  unfold polarisationKappa kappaL
  linarith [Real.log_two_lt_d9]

variable {hG : G.LieInput} {L : ℕ}

/-- **The numbers `A` of a pair setting are those of `ν` and `κ`** (Core `def:block-size`, with
`κ₁ = 2^{10} κ`): the conditions of upstream's `PairSetting.HasNumbers` on the numbers which do not
depend on the torus. -/
structure PairSettingNumbers.HasNumbers {P₀ : DerivedConstants hG L} (A : PairSettingNumbers P₀)
    (ν : SettingNumbers) (κ : ℝ) : Prop where
  βd_eq : A.βd = ν.βd
  layer_eq : A.layer = ν.layer
  block_eq : A.block = ν.block
  mc_eq : A.mc = ν.mc
  κ₁_eq : A.κ₁ = 2 ^ 10 * κ

/-- The pair setting of the numbers `A` on a torus has the numbers of `A`. -/
theorem PairSettingNumbers.HasNumbers.toPairSetting {S : SeqDom} {P₀ : DerivedConstants hG S.L}
    {A : PairSettingNumbers P₀} {ν : SettingNumbers} {κ : ℝ} (h : A.HasNumbers ν κ)
    (hM : A.blockThreshold ≤ S.L ^ S.mM) :
    (PairSettingNumbers.toPairSetting S A hM).HasNumbers P₀ ν κ :=
  ⟨.refl P₀, h.βd_eq, h.layer_eq, h.block_eq, h.mc_eq, h.κ₁_eq⟩

/-- **The threshold of the block size is affine in `κ₁`** (Core `def:block-size`; [WL]
`app:conditions`, stage 3): `max {M_*(κ₁), 2 (27 + L) M_c} ≤ L max {1, T(0)} + L 2¹⁴ κ₁ / δ_M +
2 (27 + L) M_c`, with the threshold `T` of `eq:block-size` (`BlockSizeData.Mstar_le_affine`). -/
theorem PairSettingNumbers.blockThreshold_le_affine {P₀ : DerivedConstants hG L}
    (A : PairSettingNumbers P₀) :
    (A.blockThreshold : ℝ) ≤ L * max 1 (A.block.threshold 0) +
      L * 2 ^ 14 * A.κ₁ / A.block.rates.δM + 2 * (27 + L) * L ^ A.mc := by
  have hδ := A.block.rates.δM_pos
  have hκ₁ : 0 ≤ A.κ₁ := zero_le_one.trans A.one_le_κ₁
  have h₀ : (0 : ℝ) ≤ L * max 1 (A.block.threshold 0) :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_left _ _))
  have h₁ : (0 : ℝ) ≤ L * 2 ^ 14 * A.κ₁ / A.block.rates.δM := by positivity
  have hM := A.block.Mstar_le_affine hκ₁
  change (A.block.Mstar A.κ₁ : ℝ) ≤ L * (max 1 (A.block.threshold 0) +
    2 ^ 14 * A.κ₁ / A.block.rates.δM) at hM
  unfold blockThreshold
  push_cast
  refine max_le (hM.trans_eq (by ring) |>.trans (le_add_of_nonneg_right (by positivity)))
    (le_add_of_nonneg_left (add_nonneg h₀ h₁))

/-- **The threshold of the block size is affine in `κ`** for the numbers of `ν` and `κ`
(`κ₁ = 2¹⁰ κ`; Core `def:block-size`, `thm:small-field-step`; [WL] `app:conditions`, stage 3):
`max {M_*(2¹⁰ κ), 2 (27 + L) M_c} ≤ L max {1, T(0)} + (L 2²⁴ / δ_M) κ + 2 (27 + L) M_c`. -/
theorem PairSettingNumbers.HasNumbers.blockThreshold_le_affine {P₀ : DerivedConstants hG L}
    {A : PairSettingNumbers P₀} {ν : SettingNumbers} {κ : ℝ} (h : A.HasNumbers ν κ) :
    (A.blockThreshold : ℝ) ≤ L * max 1 (ν.block.threshold 0) +
      L * 2 ^ 24 / ν.block.rates.δM * κ + 2 * (27 + L) * L ^ ν.mc := by
  refine A.blockThreshold_le_affine.trans_eq ?_
  rw [h.block_eq, h.κ₁_eq, h.mc_eq]
  ring

end RetainedSmallField

namespace WilsonLoop

variable [CompactSpace G.carrier]

/-- **The constants of the derived minimiser for the small-field step exist** (Core
`def:derived-minimiser`, `def:grid-maps`): for every `β_b ∈ (0, 1)` there are constants `P₀` with
this exponent which are good and satisfy the conditions of the grid maps.  It is upstream's
`exists_gridGood` for a compact connected group, with the choices `C_d = C'_d = 1` for the constants
of `def:derived-minimiser` and with no lower bound for `m₁`; `small_field_step` takes any good
constants with these conditions. -/
theorem exists_good_gridGood [ConnectedSpace G.carrier] (R₀ : SeqDom) {βb : ℝ} (hβb : 0 < βb)
    (hβb' : βb < 1) :
    ∃ P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L, P₀.βb = βb ∧ P₀.Good ∧
      GridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier (hS R₀)
        (SFBounds.one_le_hS R₀ R₀.three_le_L) P₀ := by
  obtain ⟨P₀, -, -, h, -, hP₀, hgrid⟩ := exists_gridGood R₀ G G.lieInput_of_compactSpace
    G.isClosed_mats G.isConnected_carrier (hS R₀) (SFBounds.one_le_hS R₀ R₀.three_le_L) 0 le_rfl
    one_pos hβb hβb'
  exact ⟨P₀, h, hP₀, hgrid⟩

/-- **The numbers of the families for the small-field step** (Core `thm:small-field-step`,
`def:minimal-sequence`, `def:block-size`): let `P₀` be good constants, `0 < β_d ≤ β_b`, `R_W` and
`m_w` integers and `δ₁ > 0`.  There are numbers `ν` of settings with `β_d`, `L`, `R_W`, `m_w`, the
rate at most `δ₁` and `ϱ ≤ ϱ_b`, such that for all `κ ≥ 2^{15}` and `B_r ≥ 1` there are numbers of
families of regular terms with the constants `P₀`, the decay rate `κ`, the number `B_r` and the
numbers `ν`. -/
theorem exists_regularFamilyNumbers {L : ℕ} (hL : 3 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ} (hβd : 0 < βd)
    (hβb : βd ≤ P₀.βb) (RW mw : ℕ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ ν : SettingNumbers, (ν.βd = βd ∧ ν.block.L = L ∧ ν.RW = RW ∧ ν.mw = mw ∧
        ν.block.rates.δM ≤ δ₁ ∧ P₀.ϱ ≤ ν.layer.ϱb) ∧
      ∀ {κ Br : ℝ}, kappaL ≤ κ → 1 ≤ Br →
        ∃ K : RegularFamilyNumbers G L, K.P₀ = P₀ ∧ K.κ = κ ∧ K.A.Br = Br ∧
          K.A.HasNumbers ν κ := by
  obtain ⟨ν, h₁, h₂, h₃, h₄, h₅, h₆, h⟩ := exists_settingNumbers hL P₀
    (by have := hP₀.2.2.1; omega) βd hβd hβb RW mw δ₁ hδ₁
  refine ⟨ν, ⟨h₁, h₂, h₃, h₄, h₅, h₆.ge⟩, fun {κ Br} hκ hBr ↦ ?_⟩
  have hκ' : 1 ≤ 2 ^ 10 * κ := by
    unfold kappaL at hκ
    linarith
  obtain ⟨A, a₁, a₂, a₃, a₄, a₅, a₆⟩ := h Br κ hBr hκ'
  exact ⟨{ P₀ := P₀
           A := A
           isAdmissible := ⟨hP₀, by rw [a₃, h₆], (a₁.trans h₁).trans_le hβb⟩
           κ := κ
           le_κ := polarisationKappa_le_kappaL.trans hκ }, rfl, rfl, a₂, a₁, a₃, a₄, a₅, a₆⟩

/-- **The pair settings of the levels of the chain have the numbers of the small-field step**
(upstream's `PairSetting.HasNumbers`, a field of `StepGeometry`). -/
theorem ZeroCouplingSetting.hasNumbers_levelPairSetting {L : ℕ} (P : ZeroCouplingSetting G L)
    {K : RegularFamilyNumbers G L} {ν : SettingNumbers} (h : K.A.HasNumbers ν K.κ)
    (hM : K.A.blockThreshold ≤ L ^ P.e) (n m j : ℕ) (hj : j ≤ n) :
    (P.levelPairSetting K.A hM n m j hj).HasNumbers K.P₀ ν K.κ :=
  h.toPairSetting (S := P.levelSeqDom n m j hj) hM

end WilsonLoop

end CoreLean

end
