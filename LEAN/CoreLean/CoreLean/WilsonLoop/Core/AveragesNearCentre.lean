module

public import CoreLean.WilsonLoop.Core.FlowBaseFamily
public import CoreLean.WilsonLoop.Core.FlowSteps

/-!
# The averages of a move of a reference field

Core, `lem:collar-flow`, with `prop:relative-average-order`(vi) and `lem:average-domain`(ii): the
averages of `e^{ia₀X}U` on the bonds of the layers in `Y'` are defined, and they are a move of the
data of the centre of `U` by a multiple of `sup b‖X‖`.  Only the size of `X` is used, not its first
differences, so that the statement applies to the product `e^{isa₀𝒜}W₀` and to the data `𝖣_s` for
complex `s`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_isMoveOn_averages_of_form`: the averages of `e^{ia₀X}U`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_isMoveOn_dataAt`: the data `𝖣_s` of the flow.

## References

* Core `lem:collar-flow`, `prop:relative-average-order`, `lem:average-domain`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset SequenceIndex RetainedVariational Transports Blocks LatticePaths LatticeKappa
  SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The averages of a move of a reference field** (Core, `prop:relative-average-order`(vi),
`lem:average-domain`(ii)): there are `c > 0` and `K ≥ 1`, which depend on `G`, `r` and `L` only, such
that for a reference field `U` with a constant `t ≤ c`, its centre `Z`, and a configuration
`W = e^{ia₀A}U` on the bonds of `Y'` with values of `A` in `𝔤^c` and `b(x)‖A_μ(x)‖ ≤ τ ≤ c` on `Y'`,
the averages of `W` on the bonds of the layers in `Y'` are defined and are a move of the data of `Z`
by at most `Kτ`. -/
theorem exists_isMoveOn_averages_of_form [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT}
      {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {ν : FlowNumbers},
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {U : SupportField G 𝔖.X}
        {Z : MinimiserCentre G S} {t τ : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ τ → τ ≤ c → ∀ {A : Form1 N S.size} {W : Config N S.size},
        (∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lieC) →
        (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖A μ x‖ ≤ τ) →
        EqOnBondsIn 𝔖.Y W (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig) →
        (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
          S.IsAverageDefined i hi W b) ∧
        ∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
          (Z.data.toComplex i) (K * τ) (S.complexAverages W i) := by
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨c₁, hc₁, hreal⟩ := exists_fieldAverage_eq_complexAverage hr hL0
  obtain ⟨c₂, hc₂, K, hK, hexp⟩ := exists_isAverageExponent (N := N) G.isClosed_mats hL0
  obtain ⟨c₃, hc₃, hdef⟩ := exists_isAverageDefined_gauge_moveC (G := G) hL0
  have hK₁ : 1 ≤ K * L + 1 := le_add_of_nonneg_left (by positivity)
  refine ⟨min c₁ (min c₂ c₃) / (L : ℝ) ^ 2, K * L + 1, by positivity, hK₁, ?_⟩
  intro S hS hmT e e' he he' R R' _ 𝔖 ν hRM hcol U Z t τ hU ht htc hZ hτ hτc A W hAl hAτ hW
  subst hS
  have hrad : S.blockRadius = S.L / 2 := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  have hscale {q : ℝ} (hq : q ≤ min c₁ (min c₂ c₃) / (S.L : ℝ) ^ 2) :
      (S.L : ℝ) ^ 2 * q ≤ c₁ ∧ (S.L : ℝ) ^ 2 * q ≤ c₂ ∧ (S.L : ℝ) ^ 2 * q ≤ c₃ := by
    rw [le_div_iff₀ (by positivity), mul_comm] at hq
    simpa only [le_min_iff] using hq
  obtain ⟨t₁, t₂, t₃⟩ := hscale htc
  obtain ⟨-, τ₂, τ₃⟩ := hscale hτc
  have hLτ : S.L * τ ≤ (S.L : ℝ) ^ 2 * τ :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hL two_ne_zero) hτ
  have hα : 0 ≤ (S.L : ℝ) ^ 2 * t := by positivity
  have hplaqU : 𝔖.D'.PlaqDevLE 𝔖.Y t (U.extend 1) := fun j hj p hp ↦
    hU.mem_regularFields.1 j hj p
      (plaquettesIn_mono (Finset.inter_subset_inter 𝔖.Y_subset_X (𝔖.Ω_subset j)) hp)
  -- one bond of a layer
  have hbond (i) (hi : i ≤ S.k) (b) (hb : b ∈ 𝔖.D'.layerBonds i hi)
      (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) : S.IsAverageDefined i hi W b ∧
        ∃ E ∈ G.lieC, ‖E‖ ≤ (K * S.L + 1) * τ ∧
          S.complexAverage i hi W b.1 b.2 = expU (Complex.I • E) * Z.data.toComplex i b.1 b.2 := by
    have hbΩ : b ∈ S.bondsMeeting i hi (𝔖.D'.Ω i) :=
      Scales.mem_bondsMeeting.2 (𝔖.D'.mem_layerBonds.1 hb).1
    have hbW : S.bondCells hi b ⊆ 𝔖.Y := hcol.containsLayerBlocks hRM i hi b hb
      (Scales.mem_bondsWithin.1 hbY).1 (Scales.mem_bondsWithin.1 hbY).2
    have hplaq := 𝔖.D'.plaqLeOnBlocks_of_plaqDev_le hRM ht hplaqU hi hbΩ hbW
    have hlie (d) (hd : d ∈ bondsIn (S.bondCells hi b)) :
        ((S.spacing 0 : ℂ) • A) d.1 d.2 ∈ G.lieC :=
      (GaugeGroup.lieCSubmodule hG).smul_mem _ (hAl d (bondsIn_mono hbW hd))
    have hnorm : S.NormLeOnBlocks hi b ((S.spacing 0 : ℂ) • A) (S.L * τ) := by
      refine Scales.normLeOnBlocks_spacing_smul_iff.2 fun μ x hx _ ↦ ?_
      have hxΩ := 𝔖.D'.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi hbΩ hx
      have hsc : i - 1 ≤ 𝔖.D'.toDomSeq.sc x :=
        (𝔖.D'.toDomSeq.mem_iff x _).1 (𝔖.D'.mem_toDomSeq_Ω.2 hxΩ)
      have hsp : S.spacing i ≤ S.L * 𝔖.D'.spacingAt x := by
        refine (S.spacing_monotone (by omega : i ≤ i - 1 + 1)).trans ?_
        rw [S.spacing_succ]
        exact mul_le_mul_of_nonneg_left (S.spacing_monotone hsc) (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hAτ x (hbW hx) μ) (Nat.cast_nonneg _)
    have hEq : EqOnBondsIn (S.bondCells hi b) W
        (AverageHolo.moveC (U.extend 1).toConfig ((S.spacing 0 : ℂ) • A)) := fun d hd ↦ by
      rw [hW d (bondsIn_mono hbW hd), expMul, AverageHolo.moveC, Pi.smul_apply, Pi.smul_apply,
        smul_smul]
    have hE := hexp hrad hmT (hn := hi) hα t₂ (hLτ.trans τ₂) hplaq hlie hnorm
    refine ⟨(Scales.isAverageDefined_congr hEq).2 ?_, _, hE.mem_lieC, hE.norm_le.trans ?_, ?_⟩
    · have h := hdef hrad hmT (hn := hi) hα t₃ (hLτ.trans τ₃) hplaq hlie hnorm 1 fun x _ ↦ by
        rw [Pi.one_apply, Units.val_one, sub_self, norm_zero]
        norm_num
      rwa [Config.gauge_one] at h
    · rw [add_mul, one_mul, ← mul_assoc]
      exact le_add_of_nonneg_right hτ
    · rw [Scales.complexAverage_congr hEq, hE.complexAverage_eq, ← hreal hrad hα t₁ hplaq]
      congr 1
      refine congrArg Subtype.val ?_
      rw [hZ.data_eq i hi b hb hbY, Data.averages_apply_of_le (hr := hr) (U.extend 1) hi]
  refine ⟨fun i hi b hb hbY ↦ (hbond i hi b hb hbY).1, fun i hi b hb ↦ ?_⟩
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
  obtain ⟨E, hE₁, hE₂, hE₃⟩ := (hbond i hi b hb₁ hb₂).2
  exact ⟨E, hE₁, hE₂, by rw [Scales.complexAverages_of_le _ hi, hE₃]⟩

omit [NeZero N] in
/-- The exponent of the data of the flow is at most `ϑ` on the bonds of the layers in `Y'`. -/
theorem IsFlowSource.norm_exponent_le {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ ϑ : ℝ} {U : SupportField G 𝔖.X}
    {A : Form1 N S.size} {E : LayerValues Mat S} (h : 𝔖.IsFlowSource δ ϑ U A E) {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi)
    (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) : ‖E i b.1 b.2‖ ≤ ϑ := by
  have hz : (S.cells i hi).centre b.2 ∈ 𝔖.Y :=
    (Scales.mem_bondsWithin.1 hbY).1
  have h₁ := (dataNorm_le_iff (𝔖 := 𝔖) (δ := δ) (E := E) (x := (S.cells i hi).centre b.2)
    dataNorm_nonneg).1 le_rfl i hi b hb hbY
  rw [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h₁
  have h₂ := h.norm_le _ hz
  have h₃ := weightedUnitNorm_nonneg (𝔖 := 𝔖) (δ := δ) (U := (U.extend 1).toConfig) (c := A)
    (x := (S.cells i hi).centre b.2)
  linarith only [h₁, h₂, h₃]

omit [NeZero N] in
/-- The form `𝒜` in the unit of the spacing is at most `ϑ` on `Y'`. -/
theorem IsFlowSource.mul_norm_move_le {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ ϑ : ℝ} {U : SupportField G 𝔖.X}
    {A : Form1 N S.size} {E : LayerValues Mat S} (h : 𝔖.IsFlowSource δ ϑ U A E) {x : Site S.size}
    (hx : x ∈ 𝔖.Y) (μ : Fin 4) : 𝔖.D'.spacingAt x * ‖A μ x‖ ≤ ϑ := by
  have h₁ := le_weightedUnitNorm (𝔖 := 𝔖) (δ := δ) (U := (U.extend 1).toConfig) (c := A) (x := x)
    (𝔖.Y_subset_plusSites hx)
  rw [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h₁
  have h₂ := h.norm_le x hx
  have h₃ := dataNorm_nonneg (𝔖 := 𝔖) (δ := δ) (E := E) (x := x)
  have h₄ := mul_norm_le_unitNorm (U := (U.extend 1).toConfig) (c := A) (x := x)
    (𝔖.D.spacingAt_pos x).le μ
  have h₅ := mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) (norm_nonneg (A μ x))
  linarith only [h₁, h₂, h₃, h₄, h₅]

/-- **The data `𝖣_s` near the data of the centre** (Core, `lem:collar-flow`): there are `c > 0` and
`K ≥ 1`, which depend on `G`, `r` and `L` only, such that for a base with the constant `τ₀ ≤ q`, sources
with the bound `m`, and every complex `s` with `|s|m ≤ q`, where `q ≤ c`, the averages of `e^{isa₀𝒜}W₀`
on the bonds of the layers in `Y'` are defined, and `𝖣_s` is a move of the data of the centre by at
most `Kq`. -/
theorem exists_isMoveOn_dataAt [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT}
      {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {ν : FlowNumbers},
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {U : SupportField G 𝔖.X}
        {Z : MinimiserCentre G S} {t τ₀ δ m q : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ q → q ≤ c → ∀ {I : FlowArgument N S},
        IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config → τ₀ ≤ q →
        𝔖.IsFlowSource δ m U I.move I.exponent → ∀ {s : ℂ}, ‖s‖ * m ≤ q →
        (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
          S.IsAverageDefined i hi (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) b) ∧
        ∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
          (Z.data.toComplex i) (K * q) (I.dataAt s i) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_isMoveOn_averages_of_form (N := N) hr hG L
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨min (c / 4) (1 / (256 * K)), 3 / 2 * (4 * K + 1), by positivity, by linarith only [hK], ?_⟩
  intro S hS hmT e e' he he' R R' _ 𝔖 ν hRM hcol U Z t τ₀ δ m q hU ht htc hZ hq₀ hs I hbase hτ₀ hsrc s hsϑ
  rw [le_min_iff] at htc hs
  have hKq : K * q ≤ 1 / 256 := by
    have h := hs.2
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hq₁ : q ≤ 1 / 256 := (le_mul_of_one_le_left hq₀ hK).trans hKq
  have hs₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hYX : bondsIn 𝔖.Y ⊆ bondsIn 𝔖.X := bondsIn_mono 𝔖.Y_subset_X
  -- the two forms on `Y'`
  have hm (x) (hx : x ∈ 𝔖.Y) (μ : Fin 4) : 𝔖.D'.spacingAt x * ‖(s • I.move) μ x‖ ≤ q := by
    have h := mul_le_mul_of_nonneg_left (hsrc.mul_norm_move_le hx μ) (norm_nonneg s)
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul]
    linarith only [h, hsϑ]
  have hf (x) (hx : x ∈ 𝔖.Y) (μ : Fin 4) : 𝔖.D'.spacingAt x * ‖I.form μ x‖ ≤ q :=
    ((mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans (hbase.unitNorm_le x hx))).trans
      hτ₀
  have hsmall {A : Form1 N S.size} {x : Site S.size} {μ : Fin 4}
      (h : 𝔖.D'.spacingAt x * ‖A μ x‖ ≤ q) : S.spacing 0 * ‖A μ x‖ ≤ q :=
    (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans h
  have hprod : EqOnBondsIn 𝔖.Y (expMul (S.spacing 0 : ℂ) (s • I.move) I.config)
      (expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) (s • I.move) I.form)
        (U.extend 1).toConfig) := fun b hb ↦ by
    have hx : b.2 ∈ 𝔖.Y := (mem_bondsIn.1 hb).1
    have h₁ : S.spacing 0 * ‖(s • I.move) b.1 b.2‖ < 1 / 4 :=
      (hsmall (hm b.2 hx b.1)).trans_lt (by linarith only [hq₁])
    have h₂ : S.spacing 0 * ‖I.form b.1 b.2‖ < 1 / 4 :=
      (hsmall (hf b.2 hx b.1)).trans_lt (by linarith only [hq₁])
    change expU ((Complex.I * (S.spacing 0 : ℂ)) • (s • I.move) b.1 b.2) * I.config b.1 b.2 =
      expU ((Complex.I * (S.spacing 0 : ℂ)) •
        movedForm (S.spacing 0) (s • I.move) I.form b.1 b.2) * (U.extend 1).toConfig b.1 b.2
    rw [hbase.eq b (hYX hb), expU_movedForm h₁ h₂, mul_assoc]
    rfl
  have hlie (b) (hb : b ∈ bondsIn 𝔖.Y) :
      movedForm (S.spacing 0) (s • I.move) I.form b.1 b.2 ∈ G.lieC := by
    have hx : b.2 ∈ 𝔖.Y := (mem_bondsIn.1 hb).1
    have hn (B : Mat) : ‖((S.spacing 0 : ℝ) : ℂ) • B‖ = S.spacing 0 * ‖B‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
    have h₁ : ((S.spacing 0 : ℝ) : ℂ) • (s • I.move) b.1 b.2 ∈ G.lieC :=
      (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).smul_mem s
        (hsrc.move_mem b (hYX hb)))
    have h₂ : ((S.spacing 0 : ℝ) : ℂ) • I.form b.1 b.2 ∈ G.lieC :=
      (G.lieCSubmodule hG).smul_mem _ (hbase.form_mem b (hYX hb))
    rw [movedForm_apply]
    refine (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG h₁ h₂ ?_ ?_)
    · rw [hn]; exact (hsmall (hm b.2 hx b.1)).trans_lt (by linarith only [hq₁])
    · rw [hn]; exact (hsmall (hf b.2 hx b.1)).trans_lt (by linarith only [hq₁])
  obtain ⟨hdef, hmove⟩ := H hS hmT 𝔖 (ν := ν) hRM hcol (τ := 4 * q) hU ht
    (htc.1.trans (by linarith only [hc])) hZ (by positivity)
    (by linarith only [hs.1]) hlie (fun x hx μ ↦ (mul_norm_movedForm_le (S.spacing_monotone (Nat.zero_le _))
      (hm x hx μ) (hf x hx μ) hq₁ hq₁).trans_eq (by ring)) hprod
  refine ⟨hdef, fun i hi ↦ ?_⟩
  have hE : G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
      (S.complexAverages (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) i) q (I.dataAt s i) :=
    fun b hb ↦ by
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
    refine ⟨s • I.exponent i b.1 b.2, (G.lieCSubmodule hG).smul_mem s
      (hsrc.exponent_mem i hi b hb₁ hb₂), ?_, ?_⟩
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hsrc.norm_exponent_le hb₁ hb₂)
        (norm_nonneg s)).trans hsϑ
    · rw [FlowArgument.dataAt, smul_comm s Complex.I]
  refine ((hmove i hi).trans hG hE ?_).mono subset_rfl ?_
  · linarith only [hKq, hq₁]
  · linarith only [hq₀]

end CoreLean.WilsonLoop.LocalisedSetting
