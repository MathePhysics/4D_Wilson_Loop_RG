module

public import CoreLean.P3S1

/-!
# Pair settings from numbers that do not depend on the torus

Upstream's `PairSetting` (`CoreLean/RetainedPairSpace.lean`) is the fixed data of Section 10 of the
Core on a torus `S`: the exponent `β_d`, the number `B_r`, the constants `P` of
`def:derived-minimiser`, the block size `M_c = L^{m_c}` of the minimal sequences
(`def:minimal-sequence`) with the numbers of its conditions (`LayerConditionData`), and the data of
`def:block-size` (`BlockSizeData`) with `κ₁`, met by the block size `M = L^{m_M}` of `S`.  Upstream
has no theorem that such data exist.  Only `L`, `m_𝕋` and `m_M` of `S` enter it: the numbers depend
on `L` (and `G`, `β_d`) only, `M_c` is determined by them, and `S` enters through
`m_c ≤ m_𝕋` and `M ≥ M_*(κ₁)`.  This file separates the two parts: the numbers of a setting for the
constants `P` (`PairSettingNumbers`) determine `m_c` and a threshold, and every torus with the same
`L` and a block size above the threshold carries the pair setting of these numbers.

## Main definitions

* `PairSettingNumbers`: the numbers of a pair setting for the constants `P` other than the torus.
* `PairSettingNumbers.mc`: the exponent of `M_c`, the least power of `L` with the conditions of
  `def:minimal-sequence`.
* `PairSettingNumbers.block`, `PairSettingNumbers.blockThreshold`: the data of `def:block-size`, and
  the threshold `max{M_*(κ₁), 2(27 + L)M_c}` for the block size.
* `PairSettingNumbers.toPairSetting`: upstream's `PairSetting` of the numbers on a torus whose block
  size is above the threshold.
* `PairSettingNumbers.IsAdmissible`: the conditions on the numbers under which upstream's
  `prop_polarisation` applies: `P` good, `ϱ ≤ ϱ_b` and `β_d ≤ β_b`.
* `polarisationKappa`: the threshold of the decay rate `κ` of the families of regular terms in
  upstream's `Cover.infinite_volume_coefficient`.

## Main statements

* `LayerConditionData.eventually_condition`, `LayerConditionData.exists_condition_pow`: the
  conditions of `def:minimal-sequence` hold for every large `M_c` when the rates `δ₀, δ₁, δ₂, δ_w`
  and the number `c'₅` are positive; so `M_c` is defined.
* `LayerConditionData.IsLayerBlockSize.unique`, `PairSettingNumbers.mc_eq_of_layer_eq`: `M_c` is
  determined by the numbers.
* `PairSettingNumbers.m₁_lt_mc`: `M₁ < M_c`.
* `PairSettingNumbers.mc_lt_of_blockThreshold_le`: a block size above the threshold is larger than
  `M_c`.
* `PairSettingNumbers.two_mul_pow_mc_le_pow_mM`: `2(27 + L)M_c ≤ M`, the condition on the block
  size of upstream's `prop_polarisation` and `zone_chart_univ`.
* `PairSettingNumbers.exists_isAdmissible_le_mc`: for good constants admissible numbers exist, with
  `M_c` as large as wanted.

## Implementation notes

* The rates `δ₀, δ₁, δ_w` and the number `c'₅` are free fields of upstream's `LayerConditionData`.
  If one of the three rates is `≤ 0`, no power of `L` satisfies the conditions
  (`8 log L ≤ 27δ_⋆M_c` or `16 log L ≤ 27δ_wM_c` fails) and no `PairSetting` exists.  For `c'₅`
  this is not so: `a₅ = -1`, `c'₅ = 0` satisfy its condition.  The positivity fields are the
  source's (the Core takes these numbers from its theorems, where they are positive), and they
  give the existence of `M_c` (`exists_condition_pow`), which `Nat.find` needs.  `R₂ ≥ 1` (which
  `P.Good` gives) makes `M₁ < M_c`.
* `M_c` is the least power for the numbers, but every larger power is the `M_c` of other numbers:
  `ϱ_b` enters only through `ϱ_b ≤ 27 M_c` (`exists_isAdmissible_le_mc`).  The Core's results need
  the block size `M` large compared with `M_c` (`def:block-size`), and their proofs hold for every
  `M_c` large enough.
* The pair spaces of a setting (`pairSpace`) read `β_d`, `B_r`, `P` and `m_c` only; the other
  numbers enter through `m_c` (`PairSettingNumbers.mc_eq_of_layer_eq`).

## References

* Core `def:minimal-sequence`, `eq:layer-condition`, `eq:layer-condition-operators`,
  `eq:layer-condition-walks`, `def:block-size`, `def:pair-space`, `def:derived-minimiser`.
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices

/-! ### The least power with the conditions on `M_c` -/

namespace LayerConditionData

variable (D : LayerConditionData) {L : ℕ}

/-- `δ_⋆ > 0` when the three rates are positive. -/
theorem δStar_pos (h₀ : 0 < D.δ₀) (h₁ : 0 < D.δ₁) (h₂ : 0 < D.δ₂) : 0 < D.δStar := by
  unfold δStar
  positivity

/-- **The conditions of `def:minimal-sequence` hold for every large `M_c`**, when the rates
`δ₀, δ₁, δ₂, δ_w` and the number `c'₅` are positive: each is a lower bound on `M_c`. -/
theorem eventually_condition (h₀ : 0 < D.δ₀) (h₁ : 0 < D.δ₁) (h₂ : 0 < D.δ₂) (hw : 0 < D.δw)
    (hc : 0 < D.c₅') : ∀ᶠ Mc in atTop, D.Condition L Mc := by
  have h27 : Tendsto (fun M : ℝ ↦ 27 * M) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have hstar : Tendsto (fun M : ℝ ↦ 27 * D.δStar * M) atTop atTop :=
    tendsto_id.const_mul_atTop (by have := D.δStar_pos h₀ h₁ h₂; positivity)
  have hw' : Tendsto (fun M : ℝ ↦ 27 * D.δw * M) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hc' : Tendsto (fun M : ℝ ↦ D.c₅' * (M + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_id).const_mul_atTop hc
  have hk : ∀ᶠ M in atTop, ∀ k ∈ {k : ℕ | k ≤ 32},
      blockR1 L (1 / 4) ((2⁻¹ : ℝ) ^ k * ((1 / 4) * D.δ₀)) ≤ 27 * M ∧
        blockR1 L (1 / 2) ((2⁻¹ : ℝ) ^ (k + 1) * ((1 / 4) * D.δ₀)) ≤ 27 * M :=
    (Set.finite_le_nat 32).eventually_all.2 fun _ _ ↦
      (h27.eventually_ge_atTop _).and (h27.eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (L * D.R₂ * D.M₁), hstar.eventually_ge_atTop (8 * Real.log L),
    h27.eventually_ge_atTop (blockR1 L (1 / 2) ((1 / 8) * D.δStar)),
    eventually_ge_atTop ((D.M₁ + 1) * D.Cpf),
    hc'.eventually_ge_atTop (D.a₅ * (20 * L + 3 * D.R₁) * D.M₁ * (L : ℝ) ^ 3),
    h27.eventually_ge_atTop (max D.ϱb (blockR1 L (1 / 2) ((1 / 2) * D.θb))),
    eventually_ge_atTop (6 * D.R₁ * D.M₁),
    eventually_ge_atTop (max ((20 + 2 * D.RW) * L) D.R₁ * D.Mw),
    hw'.eventually_ge_atTop (16 * Real.log L),
    h27.eventually_ge_atTop (blockR1 L (1 / 2) ((1 / 8) * D.δ₅)), hk]
    with M e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁
  exact ⟨e₁, e₂, e₃, by linarith, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁⟩

/-- **A power of `L` satisfies the conditions of `def:minimal-sequence`**, when the rates
`δ₀, δ₁, δ₂, δ_w` and the number `c'₅` are positive. -/
theorem exists_condition_pow (h₀ : 0 < D.δ₀) (h₁ : 0 < D.δ₁) (h₂ : 0 < D.δ₂) (hw : 0 < D.δw)
    (hc : 0 < D.c₅') (hL : 1 < L) : ∃ m : ℕ, D.Condition L ((L : ℝ) ^ m) :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hL)).eventually
    (D.eventually_condition h₀ h₁ h₂ hw hc)).exists

open Classical in
/-- The least power of `L` with the conditions is `M_c`. -/
theorem isLayerBlockSize_find (h : ∃ m : ℕ, D.Condition L ((L : ℝ) ^ m)) :
    D.IsLayerBlockSize L (Nat.find h) :=
  ⟨Nat.find_spec h, fun _ ↦ Nat.find_min h⟩

variable {D} in
/-- **`M_c` is determined by the numbers.** -/
theorem IsLayerBlockSize.unique {mc mc' : ℕ} (h : D.IsLayerBlockSize L mc)
    (h' : D.IsLayerBlockSize L mc') : mc = mc' :=
  le_antisymm (not_lt.1 fun hlt ↦ h.2 _ hlt h'.1) (not_lt.1 fun hlt ↦ h'.2 _ hlt h.1)

end LayerConditionData

/-! ### The numbers of a pair setting -/

namespace DerivedConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {L : ℕ}

/-- A set of constants has the numbers of itself. -/
@[refl]
theorem SameNumbers.refl (P : DerivedConstants hG L) : P.SameNumbers P :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DerivedConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {L : ℕ}

/-- **The numbers of a pair setting for the constants `P`** which do not depend on the torus
(the fixed data of Section 10 of the Core, upstream's `PairSetting` without the torus): the
exponent `β_d ∈ (0, 1)`, the number `B_r ≥ 1`, the numbers of the conditions on `M_c`
(`def:minimal-sequence`) with `M₁ = L^{m₁}`, `R₂`, `R₁` and `δ₂ = δ` those of `P`, the rates of
`def:block-size`, and `κ₁ ≥ 1`.  The rates `δ₀, δ₁, δ_w` and the number `c'₅` are positive, as in
the Core, and `L ≥ 3`, `R₂ ≥ 1`; the block size `M_c` is then determined
(`PairSettingNumbers.mc`).

`L ≥ 3` and `R₂ ≥ 1` are fields rather than hypotheses so that `M_c`, the data of `def:block-size`
(whose structure `BlockSizeData` carries `L ≥ 3`) and the threshold of the block size are functions
of the numbers alone, as in the Core, and the pair setting needs no proof beyond the block size of
the torus.  They are conditions on `L` and `P` which every torus and good constants satisfy
(`SeqDom.three_le_L`, `DerivedConstants.Good`). -/
structure PairSettingNumbers (P : DerivedConstants hG L) where
  /-- The blocking factor is at least `3`. -/
  three_le_L : 3 ≤ L
  /-- `R₂ ≥ 1`, so that `M₁ < M_c`. -/
  one_le_R₂ : 1 ≤ P.R₂
  /-- The exponent `β_d` of the second entries. -/
  βd : ℝ
  βd_pos : 0 < βd
  βd_lt_one : βd < 1
  /-- The number `B_r` of the gauges of `def:pair-space`(i). -/
  Br : ℝ
  one_le_Br : 1 ≤ Br
  /-- The numbers of the conditions on `M_c`. -/
  layer : LayerConditionData
  layer_M₁ : layer.M₁ = (L : ℝ) ^ P.m₁
  layer_R₂ : layer.R₂ = P.R₂
  layer_R₁ : layer.R₁ = P.R₁
  layer_δ₂ : layer.δ₂ = P.δ
  layer_δ₀_pos : 0 < layer.δ₀
  layer_δ₁_pos : 0 < layer.δ₁
  layer_δw_pos : 0 < layer.δw
  layer_c₅'_pos : 0 < layer.c₅'
  /-- The rates of `def:block-size`. -/
  rates : BlockSizeRates
  /-- The number `κ₁` of `def:block-size`. -/
  κ₁ : ℝ
  one_le_κ₁ : 1 ≤ κ₁

namespace PairSettingNumbers

variable {P : DerivedConstants hG L} (A : PairSettingNumbers P)

include A in
theorem one_lt_L : 1 < L := by
  have := A.three_le_L
  omega

theorem exists_condition_pow : ∃ m : ℕ, A.layer.Condition L ((L : ℝ) ^ m) :=
  A.layer.exists_condition_pow A.layer_δ₀_pos A.layer_δ₁_pos (A.layer_δ₂ ▸ P.δ_pos)
    A.layer_δw_pos A.layer_c₅'_pos A.one_lt_L

open Classical in
/-- **The exponent `m_c` of `M_c`**: the least `m` such that `L^m` satisfies the conditions of
`def:minimal-sequence`. -/
def mc : ℕ := Nat.find A.exists_condition_pow

theorem isLayerBlockSize_mc : A.layer.IsLayerBlockSize L A.mc :=
  A.layer.isLayerBlockSize_find _

/-- **`M₁ < M_c`**: `L M₁ ≤ L R₂ M₁ ≤ M_c`, the first condition of `eq:layer-condition`. -/
theorem m₁_lt_mc : P.m₁ < A.mc := by
  have h := A.isLayerBlockSize_mc.1.L_mul_R₂_mul_M₁_le
  rw [A.layer_R₂, A.layer_M₁] at h
  have hR : (1 : ℝ) ≤ P.R₂ := by exact_mod_cast A.one_le_R₂
  have hL : (1 : ℝ) < L := by exact_mod_cast A.one_lt_L
  have hpow : (L : ℝ) ^ (P.m₁ + 1) ≤ (L : ℝ) ^ A.mc :=
    calc (L : ℝ) ^ (P.m₁ + 1) = L * 1 * (L : ℝ) ^ P.m₁ := by ring
      _ ≤ L * P.R₂ * (L : ℝ) ^ P.m₁ := by gcongr
      _ ≤ _ := h
  exact (pow_le_pow_iff_right₀ hL).1 hpow

/-- **The data of `def:block-size`** of the numbers: `L`, the rates, `R_W` and `M_w` of the
conditions on `M_c`, `R₁` of `P`, and `M_c`. -/
def block : BlockSizeData where
  L := L
  three_le_L := A.three_le_L
  rates := A.rates
  RW := A.layer.RW
  R₁ := P.R₁
  Mw := A.layer.Mw
  Mc := (L : ℝ) ^ A.mc

/-- **The threshold of the block size**: `max{M_*(κ₁), 2(27 + L)M_c}`.  A block size `M = L^{m_M}`
above it satisfies `def:block-size` and the condition `2(27 + L)M_c ≤ M` of upstream's
`prop_polarisation`. -/
def blockThreshold : ℕ := max (A.block.Mstar A.κ₁) (2 * (27 + L) * L ^ A.mc)

theorem mstar_le_blockThreshold : A.block.Mstar A.κ₁ ≤ A.blockThreshold :=
  le_max_left _ _

theorem two_mul_pow_mc_le_blockThreshold : 2 * (27 + L) * L ^ A.mc ≤ A.blockThreshold :=
  le_max_right _ _

/-- A power of `L` above the threshold is larger than `M_c`. -/
theorem mc_lt_of_blockThreshold_le {m : ℕ} (h : A.blockThreshold ≤ L ^ m) : A.mc < m := by
  refine (Nat.pow_lt_pow_iff_right A.one_lt_L).1 ?_
  have := A.two_mul_pow_mc_le_blockThreshold
  have := pow_pos (zero_lt_one.trans A.one_lt_L) A.mc
  nlinarith

/-- **The pair setting of the numbers** on a torus `S` with the same `L` and a block size above
the threshold: upstream's `PairSetting` with the constants `P` and `M_c` of the numbers
(`m_c < m_M ≤ m_𝕋`), and the block size of `S` satisfies `def:block-size`. -/
def toPairSetting (S : SeqDom) {P : DerivedConstants hG S.L} (A : PairSettingNumbers P)
    (hM : A.blockThreshold ≤ S.L ^ S.mM) : PairSetting hG S where
  βd := A.βd
  βd_pos := A.βd_pos
  βd_lt_one := A.βd_lt_one
  Br := A.Br
  one_le_Br := A.one_le_Br
  P := P
  mc := A.mc
  mc_le := (A.mc_lt_of_blockThreshold_le hM).le.trans S.mM_le
  m₁_le := A.m₁_lt_mc.le
  layer := A.layer
  layer_M₁ := A.layer_M₁
  layer_R₂ := A.layer_R₂
  layer_R₁ := A.layer_R₁
  isMc := A.isLayerBlockSize_mc
  layer_δ₂ := A.layer_δ₂
  block := A.block
  κ₁ := A.κ₁
  one_le_κ₁ := A.one_le_κ₁
  block_L := rfl
  block_Mc := rfl
  block_R₁ := rfl
  block_Mw := rfl
  block_RW := rfl
  isBlock := ⟨⟨S.mM, rfl⟩, A.mstar_le_blockThreshold.trans hM⟩

section toPairSetting

variable (S : SeqDom) {P : DerivedConstants hG S.L} (A : PairSettingNumbers P)
  (hM : A.blockThreshold ≤ S.L ^ S.mM)

@[simp] theorem toPairSetting_P : (toPairSetting S A hM).P = P := rfl

@[simp] theorem toPairSetting_βd : (toPairSetting S A hM).βd = A.βd := rfl

@[simp] theorem toPairSetting_Br : (toPairSetting S A hM).Br = A.Br := rfl

@[simp] theorem toPairSetting_mc : (toPairSetting S A hM).mc = A.mc := rfl

@[simp] theorem toPairSetting_layer : (toPairSetting S A hM).layer = A.layer := rfl

@[simp] theorem toPairSetting_κ₁ : (toPairSetting S A hM).κ₁ = A.κ₁ := rfl

/-- **The block size of the setting of the numbers**: `2(27 + L)M_c ≤ M`, the condition of
upstream's `prop_polarisation` and `zone_chart_univ`. -/
theorem two_mul_pow_mc_le_pow_mM :
    2 * (27 + S.L) * S.L ^ (toPairSetting S A hM).mc ≤ S.L ^ S.mM :=
  A.two_mul_pow_mc_le_blockThreshold.trans hM

/-- **The block size `M_c` of a pair setting is determined by its numbers**: a pair setting with
the numbers of the conditions on `M_c` of `A` has the exponent `m_c` of `A`
(`IsLayerBlockSize.unique`).  The pair spaces of a setting read the other numbers of
`LayerConditionData` only through `m_c`. -/
theorem mc_eq_of_layer_eq (Q : PairSetting hG S) (h : Q.layer = A.layer) : Q.mc = A.mc :=
  (h ▸ Q.isMc).unique A.isLayerBlockSize_mc

end toPairSetting

end PairSettingNumbers

/-! ### The conditions of the polarisation -/

/-- **The numbers `A` of a pair setting for the constants `P` are admissible**: the conditions of
upstream's `prop_polarisation` and `Cover.infinite_volume_coefficient` (Core `prop:polarisation`,
`cor:infinite-volume-coefficient`) which do not involve the torus: the derived constants are good,
`ϱ ≤ ϱ_b` and `β_d ≤ β_b`. -/
structure PairSettingNumbers.IsAdmissible {P : DerivedConstants hG L} (A : PairSettingNumbers P) :
    Prop where
  /-- The derived constants are good. -/
  good : P.Good
  /-- `ϱ ≤ ϱ_b`. -/
  ϱ_le : P.ϱ ≤ A.layer.ϱb
  /-- `β_d ≤ β_b`. -/
  βd_le : A.βd ≤ P.βb

/-- **The threshold `2⁹(6 log 2 + 1) + 2 + 2⁷` of the decay rate `κ`** of a family of regular terms
in Core `lem:polarisation-covering` and `cor:infinite-volume-coefficient` (upstream's
`Cover.infinite_volume_coefficient`).  It is `2⁷` more than the threshold of `prop:polarisation`.
The Core's families have `κ ≥ κ₃ = max{10κ₂, 2¹⁵}` (`thm:small-field-step`), above it.  It is not
related to the rate `PairSettingNumbers.κ₁` of `def:block-size`. -/
def polarisationKappa : ℝ := 2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7

/-- The threshold is above that of Core `prop:polarisation` (upstream's `prop_polarisation`). -/
theorem le_polarisationKappa : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ polarisationKappa :=
  le_add_of_nonneg_right (by positivity)

/-- **Admissible numbers with `M_c ≥ L^m` exist** for good constants and `L ≥ 3`, for every `m`: the
conditions of upstream's `prop_polarisation` on the numbers, with a block size `M_c` as large as
wanted.  The free numbers are chosen as `1`, except `ϱ_b = max{ϱ, 27 L^m}` (then `ϱ_b ≤ 27 M_c`
gives `M_c ≥ L^m`), `β_d = β_b`, and those identified with the numbers of `P`. -/
theorem PairSettingNumbers.exists_isAdmissible_le_mc {P : DerivedConstants hG L} (hP : P.Good)
    (h3 : 3 ≤ L) (m : ℕ) : ∃ A : PairSettingNumbers P, A.IsAdmissible ∧ m ≤ A.mc := by
  have hR₂ : 1 ≤ P.R₂ := by have := hP.2.2.1; omega
  let A : PairSettingNumbers P :=
    { three_le_L := h3
      one_le_R₂ := hR₂
      βd := P.βb
      βd_pos := P.βb_pos
      βd_lt_one := P.βb_lt_one
      Br := 1
      one_le_Br := le_rfl
      layer := ⟨(L : ℝ) ^ P.m₁, P.R₂, P.R₁, 1, 1, P.δ, 1, 1, 1, max P.ϱ (27 * (L : ℝ) ^ m), 1, 1,
        1, 1, 1⟩
      layer_M₁ := rfl
      layer_R₂ := rfl
      layer_R₁ := rfl
      layer_δ₂ := rfl
      layer_δ₀_pos := one_pos
      layer_δ₁_pos := one_pos
      layer_δw_pos := one_pos
      layer_c₅'_pos := one_pos
      rates := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos,
        one_pos, one_pos, one_pos, one_pos⟩
      κ₁ := 1
      one_le_κ₁ := le_rfl }
  refine ⟨A, ⟨hP, le_max_left _ _, le_rfl⟩, ?_⟩
  have h : 27 * (L : ℝ) ^ m ≤ 27 * (L : ℝ) ^ A.mc :=
    (le_max_right _ _).trans A.isLayerBlockSize_mc.1.ϱb_le
  have hL : (1 : ℝ) < L := by exact_mod_cast A.one_lt_L
  exact (pow_le_pow_iff_right₀ hL).1 (by linarith)

end CoreLean.RetainedSmallField
