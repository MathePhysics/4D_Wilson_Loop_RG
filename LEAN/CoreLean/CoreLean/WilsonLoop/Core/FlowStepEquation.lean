module

public import CoreLean.WilsonLoop.Core.BaseDataChart
public import CoreLean.WilsonLoop.Core.FlowStepData
public import CoreLean.WilsonLoop.Core.MinimiserDerivative
public import CoreLean.WilsonLoop.Core.ReferenceCentreAverages
public import CoreLean.WilsonLoop.Core.StepOfCurve
public import CoreLean.WilsonLoop.Core.StepPointBounds

/-!
# The step equation of the flow

One step of the flow from the parameter `s` to `s + h` multiplies the configuration `W_s` by
`e^{ia₀X}` with `X = hδ_s + O((hm)²)`, where `m` bounds the sources (Core, `lem:collar-flow`,
`eq:flow-gauge-equation`, `eq:flow-equation`).

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_flowConfig_step`.

## References

* Core `lem:collar-flow`, `eq:flow-datum`, `eq:flow-equation`, `lem:complex-minimisers`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks SmallFieldBlocks SequenceAverages SequenceIndex RetainedVariational WalkLocal
  BlockFormDirichlet Filter Metric

/-- **The step equation** (Core, `lem:collar-flow`, `eq:flow-equation`).  For the constants `C` of the
operators, numbers `K` of the minimiser with a large block size, a gauge function `𝔨` of
`lem:complex-minimisers` with the constant `C_m`, and a bound `C_δ`, there are `ϑ > 0` and `K_s` with the
following property.  Let `W_s = U_{Y'}(𝖣_s)^g` be a base with a constant at most `ϑ` at which the operators
are defined, let the sources be at most `m > 0` with `|s| m ≤ ϑ`, and let `a‖δ_s‖ ≤ C_δ m` on `Y'`.  Then for
`K_s |h| m ≤ 1` the configuration after the step of length `h` is `e^{ia₀X}W_s` on the bonds of `X`, with a
form `X` in `𝔤^c` such that `a₀‖X - hδ_s‖ ≤ K_s (|h| m)²`, and `X = h𝒜` off the bonds of `Y'`.  The function
`κ` of the step has its values in `𝔤^c`, and `‖κ(x)‖ ≤ C_m b(x) m'` if `‖δ_s‖ ≤ m'` on the bonds of `Y'` which start in
the block of `x`. -/
theorem exists_flowConfig_step {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 3 ≤ L) (hodd : Odd L) (C : BaseConstants N L) :
    ∃ n₁ : ℕ, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd → n₁ ≤ K.eM₁ →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound →
      ∀ {ϑk Cm Cδ : ℝ}, 0 < ϑk → 0 ≤ Cm → 0 ≤ Cδ →
    ∃ ϱ ϑ Ks : ℝ, 0 < ϑ ∧ 0 < Ks ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'],
      ∀ (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
        ϱ ≤ (S.L : ℝ) ^ e' → ∀ (he₁ : C.P.size.m₁ ≤ e') {heM₁ : K.eM₁ ≤ S.mT + S.k},
        𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
        (∀ i, ∀ x ∈ 𝔖.Y, x ∈ 𝔖.D.Ω i → ∀ y, dinf y x ≤ S.L ^ e' * S.L ^ i → y ∈ 𝔖.X) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {𝔨 : ComplexData N S → (Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Form1 N S.size →
        Site S.size → Matrix (Fin N) (Fin N) ℂ}, 𝔖.IsGaugeFunction hG C ν he₁ ϑk Cm U Z 𝔨 →
      ∀ {τ₀ δ m : ℝ} {I : FlowArgument N S}, 0 < m →
        IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config → τ₀ ≤ ϑ →
        𝔖.IsFlowSource δ m U I.move I.exponent →
      ∀ {s : ℂ}, ‖s‖ * m ≤ ϑ → ∀ {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
        (∀ x ∈ 𝔖.Y, g x ∈ G.complexified) →
        (∀ x ∈ 𝔖.Y, ∀ X : Matrix (Fin N) (Fin N) ℂ,
          ‖Ad (g x) X‖ ≤ 3 * ‖X‖ ∧ ‖Ad (g x)⁻¹ X‖ ≤ 3 * ‖X‖) →
      ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ϑ →
        IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig
          (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g)) (𝔖.flowConfig hG Z I s g) →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g))).cast
            (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG (𝔖.flowConfig hG Z I s g)).cast
            (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (3 * τ) ((1 + ν.βd) / 2) τ →
        (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt x *
          ‖𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g μ x‖ ≤ Cδ * m) →
      (∀ x, 𝔨 (I.dataAt s) g (Form1.restrictOn (· ∈ 𝔖.Y)
        (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g)) x ∈ G.lieC) ∧
      (∀ x ∈ 𝔖.Y, ∀ m' : ℝ, 0 ≤ m' →
        (∀ b ∈ bondsIn 𝔖.Y, bc 𝔖.D'.toDomSeq b.2 = bc 𝔖.D'.toDomSeq x →
          ‖𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g b.1 b.2‖ ≤ m') →
        ‖𝔨 (I.dataAt s) g (Form1.restrictOn (· ∈ 𝔖.Y)
          (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g)) x‖ ≤ Cm * 𝔖.D'.spacingAt x * m') ∧
      ∀ {h : ℂ}, Ks * (‖h‖ * m) ≤ 1 →
      ∃ X : Form1 N S.size, (∀ b ∈ bondsIn 𝔖.X, X b.1 b.2 ∈ G.lieC) ∧
        EqOnBondsIn 𝔖.X (𝔖.flowConfig hG Z I (s + h)
            (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I h s g))
          (expMul (S.spacing 0 : ℂ) X (𝔖.flowConfig hG Z I s g)) ∧
        (∀ b ∈ bondsIn 𝔖.Y, S.spacing 0 *
          ‖X b.1 b.2 - h • 𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g b.1 b.2‖ ≤
            Ks * (‖h‖ * m) ^ 2) ∧
        ∀ b ∉ bondsIn 𝔖.Y,
          X b.1 b.2 = h • 𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g b.1 b.2 := by
  obtain ⟨cM, KM, hcM, hKM, hdat⟩ := exists_isMoveOn_dataAt_gauge (N := N) hr hG L
  obtain ⟨cF, KF, hcF, hKF, hform⟩ := exists_isMoveOn_averages_of_form (N := N) hr hG L
  obtain ⟨cΛ, CΛ, hcΛ, hCΛ, hΛ⟩ := exists_moveGaugeDeriv_bounds (N := N) G hG hL
  obtain ⟨cS, hcS, hstep⟩ := exists_hasDerivAt_dataConstraint_step (N := N) G hG hL
  obtain ⟨n₂, hsec⟩ := exists_norm_minimiserAt_sub_le (N := N) hr hG hL hodd
  obtain ⟨ε, hε, hlie⟩ := Metric.eventually_nhds_iff.1
    (G.eventually_logM_mem_lieC_of_mem_complexified)
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : ℝ, ρ₁ = min (1 / 2) (ε / 2) := ⟨_, rfl⟩
  have hρ₁p : 0 < ρ₁ := by rw [hρ₁]; positivity
  have hρ₁h : ρ₁ ≤ 1 / 2 := hρ₁ ▸ min_le_left _ _
  have hρ₁ε : ρ₁ < ε := (hρ₁ ▸ min_le_right (1 / 2 : ℝ) (ε / 2)).trans_lt (by linarith only [hε])
  refine ⟨n₂, ?_⟩
  intro K hK Kd hS hKn ν hν₀ hν₁ hνr hνb ϑk Cm Cδ hϑk hCm hCδ
  obtain ⟨ϱ, hgauge⟩ := exists_minimiserAt_gauge_eq (hr := hr) (hG := hG) hL hK hS
  obtain ⟨ϑP, CD, hϑP, -, hpair⟩ := exists_constraintPair_baseData (N := N) hr hG hL hK
  obtain ⟨ϑ₂, hϑ₂, hsec⟩ := hsec hK hS hKn hν₀ hν₁ hνr hνb
  obtain ⟨ϑ₃, hϑ₃, hgauge⟩ := hgauge hν₀ hν₁ hνr hνb
  obtain ⟨ϑ₄, hϑ₄, hav⟩ :=
    exists_complexAverages_minimiserAt_of_reference (N := N) hr hG hL hK hν₀ hν₁ hνr hνb
  -- the threshold
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = min (min (min cM cF) (min cΛ (cS / 4)))
    (min (min (1 / 256) ϑP) (min (min ϑ₂ ϑ₃) (min ϑ₄ ϑk))) := ⟨_, rfl⟩
  have hpp : 0 < p := by rw [hp]; positivity
  have hpl := hp.le
  simp only [le_min_iff] at hpl
  obtain ⟨⟨⟨p₁, p₂⟩, p₃, p₄⟩, ⟨p₅, p₆⟩, ⟨p₇, p₈⟩, p₉, p₁₀⟩ := hpl
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 + 3 * CΛ := ⟨_, rfl⟩
  have hQ₂ : 2 ≤ Q := by rw [hQ]; linarith only [hCΛ]
  have hKM₀ : 0 < KM := zero_lt_one.trans_le hKM
  have hKF₀ : 0 < KF := zero_lt_one.trans_le hKF
  have hQ₀ : 0 < Q := by linarith only [hQ₂]
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (p / (Q * KM * KF)) (1 / (16 * (Cm * Cδ + 1))) := ⟨_, rfl⟩
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have hϑD : Q * KM * KF * ϑ ≤ p := (le_div_iff₀' (by positivity)).1 (hϑ ▸ min_le_left _ _)
  have hϑC : Cm * Cδ * ϑ ≤ 1 / 16 := by
    have h₁ : ϑ ≤ 1 / (16 * (Cm * Cδ + 1)) := hϑ ▸ min_le_right _ _
    rw [le_div_iff₀' (by positivity)] at h₁
    linarith only [h₁, hϑp]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Q * ϑ := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  have hKMq : KM * q ≤ p := by
    have h₁ : KM * q * 1 ≤ KM * q * KF := mul_le_mul_of_nonneg_left hKF (by positivity)
    have h₂ : KM * q * KF = Q * KM * KF * ϑ := by rw [hq]; ring
    linarith only [h₁, h₂, hϑD]
  have hqp : q ≤ p := (le_mul_of_one_le_left hq₀.le hKM).trans hKMq
  have hϑq : 2 * ϑ ≤ q := by rw [hq]; exact mul_le_mul_of_nonneg_right hQ₂ hϑp.le
  have hϑ₀p : ϑ ≤ p := by linarith only [hϑq, hqp, hϑp]
  have hKFϑ : KF * ϑ ≤ p := by
    have h₁ : KF * ϑ * 1 ≤ KF * ϑ * (Q * KM) := mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le (by linarith only [hQ₂]) hKM) (by positivity)
    have h₂ : KF * ϑ * (Q * KM) = Q * KM * KF * ϑ := by ring
    linarith only [h₁, h₂, hϑD]
  have hCΛq : 3 * CΛ * ϑ ≤ q := by rw [hq, hQ]; linarith only [hϑp]
  obtain ⟨Ks, hKs⟩ : ∃ Ks : ℝ, Ks = 10 ^ 6 / (ρ₁ * ϑ) ^ 2 + 864 / (ρ₁ * ϑ) := ⟨_, rfl⟩
  have hKsp : 0 < Ks := by rw [hKs]; positivity
  refine ⟨ϱ, ϑ, Ks, hϑp, hKsp, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hR' hsize hϱ he₁ heM₁ hsupp hG2 t ht htϑ U hU Z hZ 𝔨 h𝔨 τ₀ δ m I hm
    hI hτ₀ hsrc s hs g hg hgAd τ hτ hτϑ hW hops hδ
  obtain rfl := hSL
  -- the sizes
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have hmT : 2 ≤ S.mT := K.two_le_eM₁.trans (hfit.eM₁_le.trans he')
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := H.hasCollar
  have hRM := H.two_mul_L_le
  have hwide₀ : 𝔖.D'.toSeqDom.IsWide (S.toTorus 𝔖.Y) := hsupp.toSupport.isWide hR₂
  have hwide : (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.IsWide (S.toTorus 𝔖.Y) := hwide₀
  have hϱ' : ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) := by
    refine hϱ.trans ?_
    have h₁ : S.L ^ e' ≤ R' * S.L ^ e' := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast h₁
  have hUt := hU.mem_regularFields
  have hYX : bondsIn 𝔖.Y ⊆ bondsIn 𝔖.X := bondsIn_mono 𝔖.Y_subset_X
  have hs₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have ha₀ : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast hs₀.ne'
  -- the data of the base and the configuration
  obtain ⟨W, hWdef⟩ : ∃ W : Config N S.size, W = 𝔖.flowConfig hG Z I s g := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : Form1 N S.size, A = logForm (U.extend 1).toConfig W := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Site S.size → Matrix (Fin N) (Fin N) ℂ,
    n = 𝔖.stepPoint hG he₁ (U.extend 1).toConfig Z I s g := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Form1 N S.size,
    Δ = 𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g := ⟨_, rfl⟩
  have hWY : EqOnBondsIn 𝔖.Y W ((𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt s)).gauge g) := fun b hb ↦ by
    rw [hWdef]; exact ite_eq_left hb
  rw [← hWdef, ← hAdef] at hW hops
  rw [← hΔ] at hδ ⊢
  have hAlie : ∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lieC := fun b hb ↦ hW.form_mem b (hYX hb)
  have hAs : ∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖A μ x‖ ≤ τ := fun x hx μ ↦
    (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans (hW.unitNorm_le x hx))
  have hWA : EqOnBondsIn 𝔖.Y W (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig) :=
    fun b hb ↦ hW.eq b (hYX hb)
  have hcutA : EqOnBondsIn 𝔖.Y (𝔖.cutConfig (U.extend 1).toConfig A) W :=
    fun b hb ↦ (𝔖.cutConfig_eq_expMul _ _ b hb).trans (hWA b hb).symm
  -- the curve of data
  obtain ⟨V, hV⟩ : ∃ V : ℂ → ComplexData N S, V = fun σ ↦ (I.dataAt (s + σ)).gauge
    (𝔖.D'.cellGauge fun x ↦ expU (σ • (-Complex.I) • n x)) := ⟨_, rfl⟩
  have hV₀ : V 0 = I.dataAt s := by
    rw [hV]
    funext i
    by_cases hi : i ≤ S.k
    · funext μ y
      simp only [add_zero, zero_smul, expU_zero]
      rw [ComplexData.gauge_apply_of_le _ _ hi]
      change (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) * _ * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ = _
      rw [one_mul, inv_one, mul_one]
    · simp only [add_zero, zero_smul, expU_zero]
      exact dite_eq_right hi
  have hnb (x : Site S.size) (hx : x ∈ 𝔖.Y) : n x ∈ G.lieC ∧ ‖n x‖ ≤ 3 * CΛ * m := by
    obtain ⟨k₁, k₂, -⟩ := hΛ 𝔖 rfl hRM hcol he₁ ht (htϑ.trans (hϑ₀p.trans p₃)) hU hAlie
      (fun b hb ↦ hsrc.move_mem b (hYX hb))
      (fun x hx μ ↦ (hAs x hx μ).trans (hτϑ.trans (hϑ₀p.trans p₃))) hm.le x hx
      (fun y hy _ μ ↦ hsrc.mul_norm_move_le hy μ)
    rw [hn]
    unfold stepPoint
    rw [← hWdef, ← hAdef]
    refine ⟨GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hg x hx))
      ((G.lieCSubmodule hG).neg_mem k₁), ?_⟩
    refine ((hgAd x hx _).2).trans ?_
    rw [norm_neg]
    linarith only [k₂]
  obtain ⟨ϱ', hϱ'd⟩ : ∃ ϱ' : ℝ, ϱ' = ϑ / m := ⟨_, rfl⟩
  have hϱ'p : 0 < ϱ' := by rw [hϱ'd]; positivity
  have hϱ'm : ϱ' * m = ϑ := by rw [hϱ'd]; exact div_mul_cancel₀ ϑ hm.ne'
  have hball {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) ϱ') : ‖σ‖ * m ≤ ϑ := by
    rw [← hϱ'm]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hσ).le hm.le
  have hdat' {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) ϱ') := hdat (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht
    (htϑ.trans (hϑ₀p.trans p₁)) hZ hq₀.le (hqp.trans p₁) hI
    (hτ₀.trans (by linarith only [hϑq, hϑp])) hsrc (z := s + σ) (by
      have h₁ := mul_le_mul_of_nonneg_right (norm_add_le s σ) hm.le
      have h₂ := hball hσ
      linarith only [h₁, h₂, hs, hϑq])
  have hmove {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) ϱ') (i : ℕ) (hi : i ≤ S.k) :
      G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) (KM * q)
        (V σ i) := by
    rw [hV]
    refine (hdat' hσ).2 (fun x hx ↦ ⟨(hnb x hx).1, ?_⟩) i hi
    have h₁ := mul_le_mul_of_nonneg_left (hnb x hx).2 (norm_nonneg σ)
    have h₂ := mul_le_mul_of_nonneg_left (hball hσ) (by positivity : 0 ≤ 3 * CΛ)
    linarith only [h₁, h₂, hCΛq]
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) ϱ' := mem_ball_self hϱ'p
  have hmono {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) ϱ') {c : ℝ} (hc : p ≤ c) (i : ℕ) (hi : i ≤ S.k) :
      G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) c (V σ i) :=
    (hmove hσ i hi).mono subset_rfl (hKMq.trans hc)
  have hdiff {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) ϱ') (i : ℕ) (hi : i ≤ S.k)
      (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) :
      DifferentiableAt ℂ (fun σ ↦ (V σ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) σ := by
    rw [hV]
    exact 𝔖.differentiableAt_dataAt_gauge
      ((hdat' hσ).1 i hi b (Finset.mem_inter.1 hb).1 (Finset.mem_inter.1 hb).2) n
  have hmemV {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) ϱ') (i : ℕ) (hi : i ≤ S.k)
      (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) :
      V σ i b.1 b.2 ∈ G.complexified := by
    obtain ⟨B, hB, -, hVB⟩ := hmove hσ i hi b hb
    rw [hVB]
    exact G.complexified.mul_mem (Subgroup.subset_closure ⟨B, hB, rfl⟩)
      (G.carrier_le_complexified (Z.data i b.1 b.2).2)
  -- the averages of the configuration
  have hmove₀ : ∀ c : ℝ, p ≤ c → ∀ i (hi : i ≤ S.k), G.IsMoveOn
      (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) c (I.dataAt s i) :=
    fun c hc i hi ↦ by rw [← hV₀]; exact hmono h0b hc i hi
  have havW := 𝔖.complexAverages_eq_gauge_of_eq
    (fun i hi b hb hbY ↦ H.containsLayerBlocks i hi b hb (Scales.mem_bondsWithin.1 hbY).1
      (Scales.mem_bondsWithin.1 hbY).2)
    (hav 𝔖 hmT hfit hsupp (regularFields_mono (htϑ.trans (hϑ₀p.trans p₉)) hUt) hZ (hmove₀ ϑ₄ p₉)) hWY
  have hmoveW := (hform (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht (htϑ.trans (hϑ₀p.trans p₂)) hZ
    hϑp.le (hϑ₀p.trans p₂) hAlie (fun x hx μ ↦ (hAs x hx μ).trans hτϑ) hWA).2
  have hpairW := (hpair 𝔖 hfit hsupp he₁ (regularFields_mono (htϑ.trans (hϑ₀p.trans p₆)) hUt) hZ
    (W := W) fun i hi ↦ (hmoveW i hi).mono subset_rfl (hKFϑ.trans p₆)).1
  -- the derivative of the datum
  obtain ⟨hA₂W, hA₂⟩ := 𝔖.logForm_expMul_move hI hsrc (hqp.trans p₅)
    (hτ₀.trans (by linarith only [hϑq, hϑp])) (hs.trans (by linarith only [hϑq, hϑp]))
  have hdd := hstep 𝔖 rfl hmT hRM hcol he₁ hwide ht
    (htϑ.trans (hϑ₀p.trans (p₄.trans (by linarith only [hcS])))) hU (W := W) (I := I) (s := s) (g := g)
    (fun b hb ↦ ⟨hAlie b hb, (hA₂ b.2 (mem_bondsIn.1 hb).1 b.1).1⟩)
    (fun x hx μ ↦ ⟨(hAs x hx μ).trans (hτϑ.trans (hϑ₀p.trans (p₄.trans (by linarith only [hcS])))),
      (hA₂ x hx μ).2.trans (by linarith only [hqp, p₄])⟩) hcutA hA₂W havW
    (V := 𝔖.baseData he₁ Z W) hpairW (fun c hc ↦ by
      exact ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi 𝔖.Y)
        (W := S.complexAverages W) (W' := Z.data.toComplex) c.2.1
        (b := (c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c))
        (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc))
    (υ := fun σ x ↦ expU (σ • (-Complex.I) • n x)) (fun σ x ↦ by
      rw [hn]; unfold stepPoint; rw [← hWdef, ← hAdef])
  -- the derivative of the minimiser
  have hRM₁ : 2 * S.L ≤ (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.R *
      S.L ^ (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.mM :=
    hRM.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  have hresΔ := 𝔖.restrictOn_flowForm (hG := hG) (he₁ := he₁) hRM₁
    (retainedFluctuation_wideDom_of_isWide hwide) (U := (U.extend 1).toConfig) (W := W) (A := A)
    (A₂ := logForm (U.extend 1).toConfig (expMul (S.spacing 0 : ℂ) (s • I.move) I.config))
    (H := I.move) (V := 𝔖.baseData he₁ Z W) (θ := g) (E := 𝔖.layerExponent he₁ I) (s := s)
  rw [𝔖.moveC_cast_cutForm] at hresΔ
  obtain ⟨d, hd⟩ : ∃ d : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ,
    (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      HasDerivAt (fun σ ↦ 𝔖.dataConstraint he₁ ((V σ).gauge (𝔖.D'.cellGauge g))
        ((I.dataAt s).gauge (𝔖.D'.cellGauge g)) c) (d c) 0) ∧
    Form1.restrictOn (· ∈ 𝔖.Y) Δ = 𝔖.lift hG he₁ (U.extend 1).toConfig A W d := by
    refine ⟨fun c ↦ Qseq (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (fun _ ↦ True)
          (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))
          ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          (I.move.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) c +
        dataDeriv (𝔖.baseData he₁ Z W) (fun b ↦ 𝔖.layerExponent he₁ I b +
          flowRemainder (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom
            ((𝔖.cutConfig (U.extend 1).toConfig (logForm (U.extend 1).toConfig
              (expMul (S.spacing 0 : ℂ) (s • I.move) I.config))).cast
                (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
            ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
            (fun z ↦ g (z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0.symm))
            (I.move.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
            (I.move.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (𝔖.layerExponent he₁ I) s b) 0 c,
      fun c hc ↦ ?_, ?_⟩
    · rw [hV]
      exact hdd c hc
    · rw [hΔ]
      unfold stepForm
      rw [← hWdef, ← hAdef]
      exact hresΔ
  obtain ⟨hdd', hlift⟩ := hd
  obtain ⟨κ, hκ⟩ : ∃ κ : Site S.size → Matrix (Fin N) (Fin N) ℂ,
    κ = 𝔨 (I.dataAt s) g (𝔖.lift hG he₁ (U.extend 1).toConfig A W d) := ⟨_, rfl⟩
  obtain ⟨hκl, -, hκb, -, hder⟩ := h𝔨.derivative hτ (hτϑ.trans (hϑ₀p.trans p₁₀)) (hmove₀ ϑk p₁₀) hg
    hgAd hW hWY hops (V := V) hV₀ (fun i hi b hb ↦ hdiff h0b i hi b hb)
    (by
      filter_upwards [isOpen_ball.mem_nhds h0b] with σ hσ i hi b hb
      exact hmemV hσ i hi b hb) (d := d) hdd' (κ := κ) hκ
  have hliftb (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.Y) :
      𝔖.lift hG he₁ (U.extend 1).toConfig A W d b.1 b.2 = Δ b.1 b.2 := by
    rw [← hlift]
    exact Form1.restrictOn_apply_of_mem _ (mem_bondsIn.1 hb)
  have hκn (x : Site S.size) (hx : x ∈ 𝔖.Y) : ‖κ x‖ ≤ Cm * Cδ * m := by
    have hbx : 0 < 𝔖.D'.spacingAt x := 𝔖.D'.spacingAt_pos x
    have h₁ := hκb x hx (Cδ * m / 𝔖.D'.spacingAt x) (by positivity) fun b hb hbc ↦ by
      have hby : b.2 ∈ 𝔖.Y := (mem_bondsIn.1 hb).1
      have h₂ : 𝔖.D'.spacingAt b.2 = 𝔖.D'.spacingAt x := by
        unfold DomainSeq.spacingAt
        rw [← SmallFieldBlocks.sc_bc (S := 𝔖.D'.toDomSeq) b.2, hbc,
          SmallFieldBlocks.sc_bc (S := 𝔖.D'.toDomSeq) x]
      rw [hliftb b hb, le_div_iff₀' hbx, ← h₂]
      exact (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le b.2) (norm_nonneg _)).trans (hδ b.2 hby b.1)
    refine h₁.trans_eq ?_
    field_simp
  have hκ' : 𝔨 (I.dataAt s) g (Form1.restrictOn (· ∈ 𝔖.Y) Δ) = κ := by rw [hκ, ← hlift]
  refine ⟨fun x ↦ by rw [hκ']; exact hκl x, fun x hx m' hm' h₁ ↦ ?_, fun {h} hh ↦ ?_⟩
  · rw [hκ']
    refine hκb x hx m' hm' fun b hb hbc ↦ ?_
    rw [hliftb b hb]
    exact h₁ b hb hbc
  -- the length of the step
  have hhm : 864 * ‖h‖ ≤ ρ₁ * ϱ' := by
    have h₁ : 864 / (ρ₁ * ϑ) * (‖h‖ * m) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hh
      rw [hKs]
      exact le_add_of_nonneg_left (by positivity)
    rw [div_mul_eq_mul_div, div_le_one (by positivity), ← hϱ'm] at h₁
    refine le_of_mul_le_mul_right ?_ hm
    linarith only [h₁]
  have hhb : h ∈ ball (0 : ℂ) ϱ' := by
    rw [mem_ball_zero_iff]
    have h₁ : ρ₁ * ϱ' ≤ 1 / 2 * ϱ' := mul_le_mul_of_nonneg_right hρ₁h hϱ'p.le
    linarith only [h₁, hhm, hϱ'p, norm_nonneg h]
  have hexpm {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y ∈ G.lieC) :
      expU (h • (-Complex.I) • Y) ∈ G.complexified := by
    have h₁ : h • (-Complex.I) • Y = Complex.I • ((-h) • Y) := by module
    rw [h₁]
    exact expU_mem_complexified hG ((G.lieCSubmodule hG).smul_mem _ hY)
  -- the configuration after the step
  have hnew (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.Y) :
      𝔖.flowConfig hG Z I (s + h) (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I h s g) b.1 b.2 =
        expU (h • (-Complex.I) • κ b.2) *
          (g b.2 * 𝔖.D'.minimiserAt hG 𝔖.Y Z (V h) b.1 b.2 * (g (b.2 + unit _ b.1))⁻¹) *
            (expU (h • (-Complex.I) • κ (b.2 + unit _ b.1)))⁻¹ := by
    classical
    have hdath (i : ℕ) (hi : i ≤ S.k) : G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
        (Z.data.toComplex i) ϑ₃ (I.dataAt (s + h) i) := by
      have h₁ := (hdat' hhb).2 (n := fun _ ↦ 0) (σ := 0) (fun x _ ↦
        ⟨(G.lieCSubmodule hG).zero_mem, by rw [norm_zero, zero_mul]; exact hq₀.le⟩) i hi
      have h₂ : (I.dataAt (s + h)).gauge (𝔖.D'.cellGauge fun _ ↦
          expU ((0 : ℂ) • (-Complex.I) • (0 : Matrix (Fin N) (Fin N) ℂ))) i = I.dataAt (s + h) i := by
        funext μ y
        rw [ComplexData.gauge_apply_of_le _ _ hi]
        simp only [zero_smul, expU_zero]
        change (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) * _ * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ = _
        rw [one_mul, inv_one, mul_one]
      rw [h₂] at h₁
      exact h₁.mono subset_rfl (hKMq.trans p₈)
    have h₁ := (hgauge 𝔖 hmT hfit hϱ' hsize hR' hsupp
      (regularFields_mono (htϑ.trans (hϑ₀p.trans p₈)) hUt) hZ hdath
      (υ := fun x ↦ if x ∈ 𝔖.Y then expU (h • (-Complex.I) • n x) else 1) (fun x ↦ by
        by_cases hx : x ∈ 𝔖.Y
        · refine ⟨(-h) • n x, (G.lieCSubmodule hG).smul_mem _ (hnb x hx).1, ?_, ?_⟩
          · rw [norm_smul, norm_neg]
            have h₂ := mul_le_mul_of_nonneg_left (hnb x hx).2 (norm_nonneg h)
            have h₃ := mul_le_mul_of_nonneg_left (hball hhb) (by positivity : 0 ≤ 3 * CΛ)
            linarith only [h₂, h₃, hCΛq, hqp, p₈]
          · simp only [ite_eq_left hx]
            congr 1
            module
        · refine ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; exact hϑ₃.le, ?_⟩
          simp only [ite_eq_right hx, smul_zero, expU_zero])).2 b hb
    obtain ⟨hbY, hbY'⟩ := mem_bondsIn.1 hb
    have h₂ : 𝔖.D'.minimiserAt hG 𝔖.Y Z (V h) b.1 b.2 =
        expU (h • (-Complex.I) • n (bc 𝔖.D'.toDomSeq b.2)) *
          𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt (s + h)) b.1 b.2 *
            (expU (h • (-Complex.I) • n (bc 𝔖.D'.toDomSeq (b.2 + unit _ b.1))))⁻¹ := by
      rw [hV]
      refine (congrFun (congrFun (DomainSeq.minimiserAt_gauge_congr hcol fun x hx ↦
        (ite_eq_left hx).symm) b.1) b.2).trans (h₁.trans ?_)
      exact congrArg₂ (fun u v : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
        u * 𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt (s + h)) b.1 b.2 * v⁻¹)
        (ite_eq_left (hcol.bc_mem hbY)) (ite_eq_left (hcol.bc_mem hbY'))
    have h₃ (x : Site S.size) : 𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I h s g x =
        expU (h • (-Complex.I) • κ x) * g x * expU (h • (-Complex.I) • n (bc 𝔖.D'.toDomSeq x)) := by
      rw [hκ, ← hlift, hn, hΔ]
      rfl
    have h₄ : 𝔖.flowConfig hG Z I (s + h)
        (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I h s g) b.1 b.2 =
        𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I h s g b.2 *
          𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt (s + h)) b.1 b.2 *
            (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I h s g (b.2 + unit _ b.1))⁻¹ :=
      ite_eq_left hb
    rw [h₄, h₂, h₃, h₃]
    simp only [mul_inv_rev, mul_assoc]
  -- the form of the step at the bonds of `Y'`
  have hWc (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.Y) : W b.1 b.2 ∈ G.complexified := by
    rw [hWA b hb]
    change expU ((Complex.I * (S.spacing 0 : ℂ)) • A b.1 b.2) * (U.extend 1).toConfig b.1 b.2 ∈ _
    rw [mul_smul]
    exact G.complexified.mul_mem (expU_mem_complexified hG
      ((G.lieCSubmodule hG).smul_mem _ (hAlie b hb)))
      (G.carrier_le_complexified ((U.extend 1).isGField_toConfig b.1 b.2))
  have hform (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.Y) : ∃ X : Matrix (Fin N) (Fin N) ℂ,
      X ∈ G.lieC ∧
      𝔖.flowConfig hG Z I (s + h) (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I h s g) b.1 b.2 =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • X) * W b.1 b.2 ∧
      S.spacing 0 * ‖X - h • Δ b.1 b.2‖ ≤ Ks * (‖h‖ * m) ^ 2 := by
    obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
    obtain ⟨hmin₁, hmin₂, -⟩ := hsec 𝔖 rfl hR' hsize hsupp hG2 (htϑ.trans (hϑ₀p.trans p₇)) hU hZ
      (V := V) hϱ'p (fun σ hσ ↦ hmono hσ p₇)
      (fun i hi b hb σ hσ ↦ (hdiff hσ i hi b hb).differentiableWithinAt) b hb
    have hWb : W b.1 b.2 = g b.2 * 𝔖.D'.minimiserAt hG 𝔖.Y Z (V 0) b.1 b.2 *
        (g (b.2 + unit _ b.1))⁻¹ := by rw [hV₀]; exact hWY b hb
    have hκ₁ : ϱ' * ‖κ b.2‖ ≤ 1 / 4 := by
      have h₁ := mul_le_mul_of_nonneg_left (hκn b.2 hx) hϱ'p.le
      have h₂ : ϱ' * (Cm * Cδ * m) = Cm * Cδ * ϑ := by rw [← hϱ'm]; ring
      linarith only [h₁, h₂, hϑC]
    have hκ₂ : ϱ' * ‖Ad (W b.1 b.2) (κ (b.2 + unit _ b.1))‖ ≤ 1 / 4 := by
      have h₁ := mul_le_mul_of_nonneg_left (hκn _ hx') hϱ'p.le
      have h₂ : ϱ' * (Cm * Cδ * m) = Cm * Cδ * ϑ := by rw [← hϱ'm]; ring
      have hAb : ‖(Complex.I * (S.spacing 0 : ℂ)) • A b.1 b.2‖ ≤ 1 / 4 := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hs₀.le]
        have h₃ : S.spacing 0 * ‖A b.1 b.2‖ ≤ 𝔖.D'.spacingAt b.2 * ‖A b.1 b.2‖ :=
          mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)
        linarith only [h₃, hAs b.2 hx b.1, hτϑ, hϑ₀p, p₅]
      have h₃ := norm_expU_mul_le_two (G := G) hAb ((U.extend 1).isGField_toConfig b.1 b.2)
      have h₄ : W b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • A b.1 b.2) *
        (U.extend 1).toConfig b.1 b.2 := hWA b hb
      rw [← h₄] at h₃
      have h₅ : ‖Ad (W b.1 b.2) (κ (b.2 + unit _ b.1))‖ ≤ 2 * ‖κ (b.2 + unit _ b.1)‖ * 2 := by
        rw [Ad]
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right h₃.1 (norm_nonneg _))) h₃.2 (norm_nonneg _) (by positivity))
      have h₆ := mul_le_mul_of_nonneg_left h₅ hϱ'p.le
      linarith only [h₁, h₂, h₆, hϑC]
    have hd' := hder b hb
    rw [hliftb b hb] at hd'
    obtain ⟨k₁, X, hX, k₂, k₃⟩ := exists_form_of_curve
      (u := fun σ ↦ 𝔖.D'.minimiserAt hG 𝔖.Y Z (V σ) b.1 b.2) (g := g b.2)
      (g' := g (b.2 + unit _ b.1)) (W := W b.1 b.2) (κ := κ b.2) (κ' := κ (b.2 + unit _ b.1))
      (ℓ := Δ b.1 b.2) (a := (S.spacing 0 : ℂ)) ha₀ hϱ'p hρ₁p hρ₁h hmin₁
      (fun σ hσ ↦ (hmin₂ σ hσ).2.1) (hmin₂ 0 h0b).2.2 hWb (fun X ↦ (hgAd b.2 hx X).1) hκ₁ hκ₂ hd' hhm
    rw [← hnew b hb] at k₁ k₂ hX
    refine ⟨(S.spacing 0 : ℂ)⁻¹ • X, ?_, ?_, ?_⟩
    · refine (G.lieCSubmodule hG).smul_mem _ ?_
      rw [hX]
      refine (G.lieCSubmodule hG).smul_mem _ (hlie (by
        rw [dist_eq_norm]; exact k₁.trans_lt hρ₁ε) _ ?_ rfl)
      refine G.complexified.mul_mem ?_ (G.complexified.inv_mem (hWc b hb))
      rw [hnew b hb]
      exact G.complexified.mul_mem (G.complexified.mul_mem (hexpm (hκl _))
        (G.complexified.mul_mem (G.complexified.mul_mem (hg _ hx) (hmin₂ h hhb).1)
          (G.complexified.inv_mem (hg _ hx')))) (G.complexified.inv_mem (hexpm (hκl _)))
    · rw [← k₂, smul_smul, mul_assoc, mul_inv_cancel₀ ha₀, mul_one]
    · have h₁ : S.spacing 0 * ‖(S.spacing 0 : ℂ)⁻¹ • X - h • Δ b.1 b.2‖ =
          ‖X - (h * (S.spacing 0 : ℂ)) • Δ b.1 b.2‖ := by
        have h₂ : X - (h * (S.spacing 0 : ℂ)) • Δ b.1 b.2 =
            (S.spacing 0 : ℂ) • ((S.spacing 0 : ℂ)⁻¹ • X - h • Δ b.1 b.2) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ ha₀, one_smul, smul_smul, mul_comm h]
        rw [h₂, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
      rw [h₁]
      refine k₃.trans ?_
      have h₂ : ‖h‖ / (ρ₁ * ϱ') = ‖h‖ * m / (ρ₁ * ϑ) := by
        rw [← hϱ'm]
        field_simp
      rw [h₂, div_pow, ← mul_div_assoc, mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hKs]
      exact le_add_of_nonneg_right (by positivity)
  classical
  choose! X hXl hXe hXn using hform
  refine ⟨fun μ x ↦ if (μ, x) ∈ bondsIn 𝔖.Y then X (μ, x) else h • Δ μ x, fun b hb ↦ ?_, fun b hb ↦ ?_,
    fun b hb ↦ ?_, fun b hb ↦ ite_eq_right hb⟩
  rotate_left 2
  · simp only [Prod.mk.eta, ite_eq_left hb]
    exact hXn b hb
  · by_cases hbY : b ∈ bondsIn 𝔖.Y
    · simp only [Prod.mk.eta, ite_eq_left hbY]
      exact hXl b hbY
    · simp only [Prod.mk.eta, ite_eq_right hbY]
      have h₁ : Δ b.1 b.2 = I.move b.1 b.2 := by
        rw [hΔ]; exact flowForm_apply_of_notMem hbY
      rw [h₁]
      exact (G.lieCSubmodule hG).smul_mem _ (hsrc.move_mem b hb)
  · rw [← hWdef]
    change _ = expU ((Complex.I * (S.spacing 0 : ℂ)) •
      (if (b.1, b.2) ∈ bondsIn 𝔖.Y then X (b.1, b.2) else h • Δ b.1 b.2)) * W b.1 b.2
    by_cases hbY : b ∈ bondsIn 𝔖.Y
    · simp only [Prod.mk.eta, ite_eq_left hbY]
      exact hXe b hbY
    · simp only [Prod.mk.eta, ite_eq_right hbY]
      have h₁ : Δ b.1 b.2 = I.move b.1 b.2 := by
        rw [hΔ]; exact flowForm_apply_of_notMem hbY
      have h₂ : W b.1 b.2 = expMul (S.spacing 0 : ℂ) (s • I.move) I.config b.1 b.2 := by
        rw [hWdef]; exact ite_eq_right hbY
      have h₃ : 𝔖.flowConfig hG Z I (s + h)
          (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I h s g) b.1 b.2 =
          expMul (S.spacing 0 : ℂ) ((s + h) • I.move) I.config b.1 b.2 := ite_eq_right hbY
      rw [h₁, h₂, h₃, expMul_add_smul, mul_smul]

end CoreLean.WilsonLoop.LocalisedSetting
