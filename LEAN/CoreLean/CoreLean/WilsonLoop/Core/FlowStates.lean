module

public import CoreLean.WilsonLoop.Core.FlowStateStep

/-!
# The bounds of the collar flow after every step

Core, `lem:collar-flow`, "The continuity argument": for a large number `n` of steps the bounds of the
flow hold after each of them.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.isFlowState_zero`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_isFlowState_flowGauge`.

## References

* Core `lem:collar-flow`, `eq:flow`, `eq:flow-equation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks Lattices SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedVariational SmallFieldBlocks WalkLocal BlockFormDirichlet

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace LocalisedSetting

variable [NeZero N] (hG : G.LieInput)
  {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- At the parameter `0` the configuration of the flow is the base `W₀` of the argument. -/
theorem flowConfig_zero [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {U : SupportField G 𝔖.X}
    {ν : FlowNumbers} {Z : MinimiserCentre G S} {τ₀ : ℝ} {I : FlowArgument N S}
    (hI : 𝔖.IsFlowBase hG ν U Z τ₀ I.toFlowBase) : 𝔖.flowConfig hG Z I 0 I.gauge = I.config := by
  have h₁ : expMul (S.spacing 0 : ℂ) ((0 : ℂ) • I.move) I.config = I.config := by
    funext μ x
    rw [expMul, zero_smul, Pi.zero_apply, Pi.zero_apply, smul_zero, expU_zero, one_mul]
  have h₂ : I.dataAt 0 = S.complexAverages I.config := by
    funext i μ y
    rw [FlowArgument.dataAt, h₁, zero_smul, expU_zero, one_mul]
  funext μ x
  by_cases hb : (μ, x) ∈ bondsIn 𝔖.Y
  · refine (ite_eq_left hb).trans ?_
    rw [h₂]
    exact (hI.eq_gauge (μ, x) hb).symm
  · refine (ite_eq_right hb).trans ?_
    rw [h₁]

/-- The bounds of the flow hold at the parameter `0`, where `𝔶 = 0` and `θ = 1`. -/
theorem isFlowState_zero [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {U : SupportField G 𝔖.X}
    {ν : FlowNumbers} {Z : MinimiserCentre G S} {τ₀ : ℝ} {I : FlowArgument N S}
    (hI : 𝔖.IsFlowBase hG ν U Z τ₀ I.toFlowBase) (δ βd C c : ℝ) :
    𝔖.IsFlowState hG δ βd C c (U.extend 1).toConfig Z I 0 I.gauge := by
  have h₀ : 𝔖.flowConfig hG Z I ((0 : ℝ) : ℂ) I.gauge = I.config := by
    rw [Complex.ofReal_zero]; exact flowConfig_zero hG hI
  have h₁ : logForm I.config I.config = 0 := by
    funext μ x
    rw [logForm, mul_inv_cancel, Units.val_one, LogM_one, smul_zero, smul_zero]
    rfl
  refine ⟨?_, ?_, ?_, hI.gauge_mem, fun x hx m hm ↦ ?_⟩
  · rw [h₀, h₁]
    intro b hb
    change I.config b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • (0 : Mat)) * I.config b.1 b.2
    rw [smul_zero, expU_zero, one_mul]
  · rw [h₀, h₁]
    exact fun b _ ↦ (G.lieCSubmodule hG).zero_mem
  · rw [h₀, h₁]
    intro x _
    rw [mul_zero, zero_mul]
    refine ⟨(unitNorm_zero).le, fun z _ γ _ _ ↦ ?_⟩
    rw [gradIncrement_zero, mul_zero, zero_mul]
  · rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero, mul_zero, zero_mul, zero_mul]

/-- **The flow in `n` steps** (Core, `lem:collar-flow`, the continuity argument).  For the constants `C` of
the operators there are a rate `δ₀` and, for a rate `ν.rate ≤ δ₀`, numbers `ϑ > 0`, `C_y`, `c` and `ϱ`
with the following property.  In a localised setting with a refinement, at a reference field `U` with
a constant at most `ϑ`, its centre `Z`, and a gauge function `𝔨` of the derivative of the minimiser,
there is a number `n₀` such that for every `n ≥ n₀`, for all arguments of the lemma with the bound
`ϑ`, the bounds of the flow hold after each of the `n` steps. -/
theorem exists_isFlowState_flowGauge [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L) (C : BaseConstants N L) {βd : ℝ}
    (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∃ n₁ : ℕ, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd → n₁ ≤ K.eM₁ →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound → ν.βd = βd →
        0 < ν.rate → ν.rate ≤ δ₀ → ∀ {ϑk Cm : ℝ}, 0 < ϑk → 0 ≤ Cm →
    ∃ ϑ Cy c ϱ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑk ∧ 0 ≤ Cy ∧ 0 ≤ c ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → e' ≤ e → 27 ≤ R → 27 ≤ R' →
        L * K.R₂ * K.M₁ ≤ S.L ^ e' → ϱ ≤ (S.L : ℝ) ^ e' →
      ∀ (he₁ : C.P.size.m₁ ≤ e') {M₁ m₀ : ℕ} {gd : CubeGrid S.size} {Y₀ : Finset (Site S.size)},
        m₀ ≤ S.k → 𝔖.IsRefinement M₁ m₀ gd Y₀ →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      (∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ϑk → ∀ {A : Form1 N S.size} {W : Config N S.size},
        IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          (3 * τ) ((1 + βd) / 2) τ) →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {𝔨 : ComplexData N S → (Site S.size → (Mat)ˣ) → Form1 N S.size → Site S.size → Mat},
        𝔖.IsGaugeFunction hG C ν he₁ ϑk Cm U Z 𝔨 →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n, n₀ ≤ n → ∀ {τ₀ : ℝ} {I : FlowArgument N S},
        𝔖.IsFlowArgument hG ν ϑ U Z τ₀ I → ∀ k ≤ n,
          𝔖.IsFlowState hG ν.rate βd Cy c (U.extend 1).toConfig Z I ((k : ℝ) / n)
            (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k) := by
  obtain ⟨δ₀, hδ₀, n₁, hstep⟩ := exists_isFlowState_step (N := N) hr hG hL hodd C hβ hβ₁
  refine ⟨δ₀, hδ₀, n₁, ?_⟩
  intro K hK Kd hS hn₁ ν hν₀ hν₁ hνr hνb hνβ hδ hδ' ϑk Cm hϑk hCm
  obtain ⟨ϑ, Cy, c, ϱ, hϑ, hϑϑk, hCy, hc, hstep⟩ :=
    hstep hK hS hn₁ hν₀ hν₁ hνr hνb hνβ hδ hδ' hϑk hCm
  refine ⟨ϑ, Cy, c, ϱ, hϑ, hϑϑk, hCy, hc, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR hR' hsize hϱ he₁ M₁ m₀ gd Y₀ hm₀ hr' heM₁ hsupp t ht htϑ U
    hU hops Z hZ 𝔨 h𝔨
  obtain ⟨h₀, hh₀, hstep⟩ := hstep 𝔖 hSL hee' hR hR' hsize hϱ he₁ hm₀ hr' hsupp ht htϑ hU hops hZ h𝔨
  refine ⟨⌈1 / h₀⌉₊ + 1, Nat.succ_pos _, fun n hn τ₀ I hI k ↦ ?_⟩
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hh : (1 : ℝ) / n ≤ h₀ := by
    have h₁ : 1 / h₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / h₀⌉₊ ≤ n))
    rw [div_le_iff₀ hh₀] at h₁
    rw [div_le_iff₀ hnR]
    linarith only [h₁]
  induction k with
  | zero =>
    intro _
    rw [Nat.cast_zero, zero_div]
    exact isFlowState_zero hG hI.isFlowBase ν.rate βd Cy c
  | succ k ih =>
    intro hk
    have e₁ : (((k + 1 : ℕ) : ℝ)) / n = (k : ℝ) / n + 1 / n := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
    have h₂ : (k : ℝ) / n + 1 / n ≤ 1 := by
      rw [← e₁, div_le_one hnR]; exact_mod_cast hk
    have h₃ := hstep hI (s := (k : ℝ) / n) (h := 1 / n) (by positivity) (by positivity) hh h₂
      (ih (by omega))
    have e₂ : ((1 / n : ℝ) : ℂ) = (n : ℂ)⁻¹ := by push_cast; rw [one_div]
    have e₃ : (((k : ℝ) / n : ℝ) : ℂ) = (k : ℂ) / n := by push_cast; rfl
    rw [e₁]
    rw [e₂, e₃] at h₃
    exact h₃

end LocalisedSetting

end CoreLean.WilsonLoop
