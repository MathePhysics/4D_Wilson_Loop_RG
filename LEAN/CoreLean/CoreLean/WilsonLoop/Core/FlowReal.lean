module

public import CoreLean.WilsonLoop.Core.FlowRealStep
public import CoreLean.WilsonLoop.Core.FlowStates

/-!
# The flow at real arguments

Core, `lem:collar-flow` (the last sentence of (i)): for a gauge field `W₀` and a transformation `g₀` with values in
`G` and for `𝒜`, `E` with values in `𝔤`, the transformation after each of the `n` steps has values in `G`, and the
form of the configuration over `W₀` has values in `𝔤`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_flowGauge_mem`.

## References

* Core `lem:collar-flow`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open BlockFormDirichlet Blocks SequenceIndex

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The flow has real values at real arguments** (Core, `lem:collar-flow`(i)): for `W₀` and `g₀` with values in
`G` and `𝒜`, `E` with values in `𝔤`, if the configurations after the `n` steps satisfy the bounds of a state, then
after each step the transformation is in `G` on `Y'` and the form over `W₀` is in `𝔤` on the bonds of `X`. -/
theorem exists_flowGauge_mem [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (C : BaseConstants N L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v)
    (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) (hδ : 0 ≤ ν.rate)
    (hβ₁ : ν.βd < 1) {ϑk Cy c : ℝ} (hϑk : 0 < ϑk) (hCy : 0 ≤ Cy) (hc : 0 ≤ c) :
    ∃ ϑ ϱ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
        ϱ ≤ (S.L : ℝ) ^ e' → S.L ≤ R * S.L ^ e → (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
      ∀ (he₁ : C.P.size.m₁ ≤ e') {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      (∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ϑk → ∀ {A : Form1 N S.size} {W : Config N S.size},
        IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig A W →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          (3 * τ) ((1 + ν.βd) / 2) τ) →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {Cm : ℝ} {𝔨 : ComplexData N S → (Site S.size → (Mat)ˣ) → Form1 N S.size → Site S.size → Mat},
        𝔖.IsGaugeFunction hG C ν he₁ ϑk Cm U Z 𝔨 →
      ∀ {ϑ' : ℝ}, 0 ≤ ϑ' → ϑ' ≤ ϑ → ∀ {n : ℕ}, 0 < n → ∀ {τ₀ : ℝ} {I : FlowArgument N S},
        𝔖.IsFlowArgument hG ν ϑ' U Z τ₀ I →
        (∀ k ≤ n, 𝔖.IsFlowState hG ν.rate ν.βd Cy c (U.extend 1).toConfig Z I ((k : ℝ) / n)
          (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k)) →
        (∀ b ∈ bondsIn 𝔖.X, I.config b.1 b.2 ∈ G.carrier) → (∀ x ∈ 𝔖.Y, I.gauge x ∈ G.carrier) →
        (∀ b ∈ bondsIn 𝔖.X, I.move b.1 b.2 ∈ G.lie) →
        (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
          I.exponent i b.1 b.2 ∈ G.lie) → ∀ k ≤ n,
        (∀ x ∈ 𝔖.Y, 𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k x ∈ G.carrier) ∧
        ∀ b ∈ bondsIn 𝔖.X, logForm I.config (𝔖.flowConfig hG Z I ((k : ℝ) / n : ℝ)
          (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k)) b.1 b.2 ∈ G.lie := by
  obtain ⟨ϑB, Cτ, ϱ, hϑB, hCτ, hbase⟩ := exists_isBaseRep_of_isFlowState (N := N) hr hG hL hK hS
    hν₀ hν₁ hνr hνb hδ hβ₁ hCy hc
  obtain ⟨ϑ₂, hϑ₂, hstep⟩ :=
    exists_stepGauge_mem (N := N) hr hG hL C hK hν₀ hν₁ hνr hνb (ϑk := ϑk) hϑk
  -- the threshold
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ, p₀ = min (min ϑk (1 / 8)) ϑ₂ := ⟨_, rfl⟩
  have hpp : 0 < p₀ := by rw [hp₀]; positivity
  have hpl := hp₀.le
  simp only [le_min_iff] at hpl
  obtain ⟨⟨p₁, p₂⟩, p₄⟩ := hpl
  have hCτ₀ : 0 < Cτ := zero_lt_one.trans_le hCτ
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min ϑB (p₀ / (2 * Cτ + 2 * (Cy + 1))) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑB' : ϑ ≤ ϑB := by rw [hϑ]; exact min_le_left _ _
  have hϑQ : (2 * Cτ + 2 * (Cy + 1)) * ϑ ≤ p₀ := by
    rw [← le_div_iff₀' (by positivity), hϑ]; exact min_le_right _ _
  have r₁ : Cτ * (ϑ + ϑ) ≤ p₀ := by
    have h₁ : 0 ≤ 2 * (Cy + 1) * ϑ := by positivity
    linarith only [hϑQ, h₁]
  have r₂ : 2 * (Cy + 1) * ϑ ≤ p₀ := by
    have h₁ : 0 ≤ 2 * Cτ * ϑ := by positivity
    linarith only [hϑQ, h₁]
  have r₃ : ϑ ≤ p₀ := by
    have h₁ : 0 ≤ Cy * ϑ := by positivity
    linarith only [r₂, h₁, hϑ₀]
  refine ⟨ϑ, ϱ, hϑ₀, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hR' hsize hϱ hRM₁ hX he₁ heM₁ hsupp t ht htϑ U hU hops Z hZ Cm 𝔨 h𝔨 ϑ'
    hϑ'₀ hϑ' n hn τ₀ I hI hst hconfG hgG hmoveG hexpG
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- the numbers of a step
  have hsk {k : ℕ} (hk : k ≤ n) : 0 ≤ (k : ℝ) / n ∧ (k : ℝ) / n ≤ 1 :=
    ⟨by positivity, by rw [div_le_one hnR]; exact_mod_cast hk⟩
  have hsn {k : ℕ} (hk : k ≤ n) : ‖(((k : ℝ) / n : ℝ) : ℂ)‖ * ϑ' ≤ p₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hsk hk).1]
    exact ((mul_le_mul_of_nonneg_right (hsk hk).2 hϑ'₀).trans_eq (one_mul ϑ')).trans (hϑ'.trans r₃)
  have hτ : Cτ * (t + ϑ') ≤ p₀ :=
    (mul_le_mul_of_nonneg_left (add_le_add htϑ hϑ') hCτ₀.le).trans r₁
  have hτ₀ : 0 ≤ Cτ * (t + ϑ') := by positivity
  have hone {k : ℕ} (hk : k ≤ n) (h : ℝ)
      (hg : ∀ x ∈ 𝔖.Y, 𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k x ∈ G.carrier) :=
    have h₁ := (hbase 𝔖 hSL hR' hsize hϱ hRM₁ hX hsupp ht (htϑ.trans hϑB') hU hZ hϑ'₀
      (hϑ'.trans hϑB') hI (hsk hk).1 (hsk hk).2 (hst k hk)).1
    hstep 𝔖 hSL hR' hsize he₁ hsupp ht (htϑ.trans (r₃.trans p₄)) hU hZ h𝔨 (I := I)
      (g := 𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k) (s := (k : ℝ) / n) (h := h)
      (δ := ν.rate) hϑ'₀ ((hsn hk).trans p₄) hτ₀ (hτ.trans p₄) (hI.le.trans (hϑ'.trans (r₃.trans p₄)))
      hI.isFlowBase.isBaseRep hI.isFlowSource h₁ (hops hτ₀ (hτ.trans p₁) h₁) hconfG hg hmoveG hexpG
  -- the transformation after `k` steps
  have hgauge : ∀ k ≤ n, ∀ x ∈ 𝔖.Y,
      𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k x ∈ G.carrier := by
    intro k
    induction k with
    | zero => exact fun _ ↦ hgG
    | succ k ih =>
      intro hk x hx
      have hk' : k ≤ n := by omega
      have h₁ := (hone hk' (n : ℝ)⁻¹ (ih hk')).2 x hx
      have e₃ : (((k : ℝ) / n : ℝ) : ℂ) = (k : ℂ) / n := by push_cast; rfl
      have e₄ : (((n : ℝ)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by push_cast; rfl
      rw [e₃, e₄] at h₁
      exact h₁
  refine fun k hk ↦ ⟨hgauge k hk, fun b hb ↦ ?_⟩
  -- the form over the base
  have h₁ := (hst k hk).mul_norm_form_le hG hCy hϑ'₀ (hϑ'.trans (r₃.trans (p₂.trans (by norm_num))))
    (hsk hk).1 (hsk hk).2 hI.isFlowSource.norm_le (fun b hb ↦ by
      have h₂ := hI.norm_le b hb
      rw [mul_add] at h₂
      have h₃ : 0 ≤ S.spacing 0 * ‖I.form b.1 b.2‖ :=
        mul_nonneg (S.spacing_pos 0).le (norm_nonneg _)
      linarith only [h₂, h₃]) b hb
  refine mem_lie_of_eq_expU_smul_mul hG (S.spacing_pos 0) ((hst k hk).form_mem b hb) ?_
    ((hone hk 0 (hgauge k hk)).1 b hb) (hconfG b hb) ((hst k hk).eq_expMul b hb)
  have h₅ : (Cy + 1) * ϑ' ≤ (Cy + 1) * ϑ := mul_le_mul_of_nonneg_left hϑ' (by positivity)
  linarith only [h₁, h₅, r₂, p₂, Real.log_two_gt_d9]

end CoreLean.WilsonLoop.LocalisedSetting
