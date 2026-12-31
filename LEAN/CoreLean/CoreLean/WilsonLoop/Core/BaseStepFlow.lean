module

public import CoreLean.WilsonLoop.Core.BaseStepLayer
public import CoreLean.WilsonLoop.Core.BaseStepForms
public import CoreLean.WilsonLoop.Core.TwoMovesCurl
public import CoreLean.WilsonLoop.Core.MinimalSequence
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict

/-!
# The step for the second flow and the relative field

Core, `prop:third-configuration`, `eq:link-product` and `prop:membership-chain`.
Use the common unit for the relative field and the localised spacing for
the flow. Both bounds gain a spacing ratio in the layer of the term.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa Metric RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {A B E P : Form1 N S.size} {β k l h : ℝ} {j : ℕ} {x z : Site S.size}
  {γ : List (Bond S.size)}

/-- The logarithm of the two successive changes on the bonds of a set
(`eq:link-product`). -/
theorem baseStepForm {X : Finset (Site S.size)} {V : GField G S.size}
    {W W₀ : Config N S.size} (hG : G.LieInput)
    (h₀ : EqOnBondsIn X W₀ (expMul (S.spacing 0 : ℂ) B V.toConfig))
    (hw : EqOnBondsIn X W (expMul (S.spacing 0 : ℂ) A (expMul (S.spacing 0 : ℂ) E W₀)))
    (hm : ∀ F ∈ [A, E, B], ∀ d ∈ bondsIn X,
      F d.1 d.2 ∈ G.lieC ∧ S.spacing 0 * ‖F d.1 d.2‖ ≤ 1 / 1024) :
    let F := movedForm (S.spacing 0) A (movedForm (S.spacing 0) E B)
    EqOnBondsIn X W (expMul (S.spacing 0 : ℂ) F V.toConfig) ∧
      ∀ d ∈ bondsIn X, F d.1 d.2 ∈ G.lieC := by
  intro F
  have h₁ := baseStepProduct hG le_rfl h₀ (hm B (by simp)) (hm E (by simp))
    (by norm_num) (by norm_num)
  have h₂ := baseStepProduct hG le_rfl h₁.1 h₁.2 (hm A (by simp)) (by norm_num) (by norm_num)
  exact ⟨hw.trans h₂.1, fun d hd ↦ (h₂.2 d hd).1⟩

/-- The layer bound for the explicit form of `prop:third-configuration`.
Here `D` is the common sequence, `𝔖` the second setting and `m` the
layer of the argument. The two costs are measured in layer `i`. -/
theorem holderStepOfFlow [NeZero N] {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R)
    {f f' P P' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT} [NeZero P']
    {𝔖 : LocalisedSetting hf P hf' P'} {hG : G.LieInput} {ν : FlowNumbers}
    {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {V : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {t τ₀ : ℝ} {I : FlowArgument N S}
    {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hflow : 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Z t τ₀ I E g)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hx : x ∈ 𝔖.Y)
    {i m n : ℕ} {θ b τ : ℝ} (hL : 28 ≤ S.L) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 4) (hτ : 0 ≤ τ)
    (hij : i ≤ j) (hjn : j ≤ n) (him : i ≤ m)
    (hi : i ≤ D.toDomSeq.sc x) (hD : D.toDomSeq.sc x ≤ 𝔖.D'.toDomSeq.sc x)
    (hp : S.L ≤ P * S.L ^ f) (hsmall : (S.L : ℝ) ^ 2 * τ₀ ≤ 1 / 2048)
    (hsize : ∀ y, d1 x y ≤ S.L ^ i →
      unitNorm (V.extend 1).toConfig I.form (𝔖.D.spacingAt y) y ≤ τ₀)
    (hz : d1 x z ≤ S.L ^ i) (hγ : IsShortest x z γ) :
    let U := (V.extend 1).toConfig
    let β := (1 + ν.βd) / 2
    let e₁ := S.spacing i / D.spacingAt x * k
    let e₂ := S.spacing i / 𝔖.D'.spacingAt x *
      (5 * (Cfl * 𝔖.linkSource ν.rate β U I.move I.exponent x))
    0 ≤ β → β ≤ 1 → IsLinkBound U (D.spacingAt x) (D.toDomSeq.sc x) β x A k →
    e₁ + e₂ ≤ 1 / 65536 →
    S.spacing m ^ 2 * gradIncrement U I.form x z γ ≤
      θ * layerFactor b n m * τ * ((d1 x z : ℝ) / S.L ^ m) ^ β →
    (i = m → 32768 * (1 + τ) * (e₁ + e₂) ≤
      min (b * θ / 2) ((1 - θ) * (1 - b)) * 2⁻¹ ^ (n - m) * τ) →
    (i < m → 32768 * (1 + τ) * (e₁ + e₂) ≤
      min (b * θ / 2) ((1 - θ) * (1 - b)) * τ) →
    S.spacing i ^ 2 * gradIncrement U
      (movedForm (S.spacing 0) A (movedForm (S.spacing 0) E I.form)) x z γ ≤
      (if j < n then θ * layerFactor b j i else layerFactorPlus θ b n i) * τ *
        ((d1 x z : ℝ) / S.L ^ i) ^ β := by
  intro U β e₁ e₂ hβ hβ₁ hA hs hI ht ht'
  have hi' := hi.trans hD
  have hE := (hflow.isLinkBound_linkSource hδ hC hβ hx).smallerUnit hβ hi'
  refine holderProductLayer D hL hθ hθ₁ hb hb₁ hτ hij hjn him (V.extend 1).isGField_toConfig
    hβ hβ₁ (hA.smallerUnit hβ hi) hE hs (fun y hy ↦ ?_) hz hγ hI ht ht'
  have hl := hi'.trans (𝔖.sc_le x)
  have hd := (dinf_comm y x).trans_le
    ((dinf_le_d1 x y).trans (hy.trans (Nat.pow_le_pow_right S.L_pos hl)))
  have ha := (S.spacing_monotone hl).trans (𝔖.D.spacingAt_le_mul_spacingAt hp hd)
  exact (unitNorm_le_sq_mul (S.spacing_pos i).le (𝔖.D.spacingAt_pos y).le
    (Nat.one_le_cast.2 S.L_pos) ha).trans
      ((mul_le_mul_of_nonneg_left (hsize y hy) (sq_nonneg _)).trans hsmall)
/-- The form of the second configuration on the cells of a bond of a
finer sequence (`lem:frame-base`). The old Hölder and current constants
do not enter the estimate. -/
theorem LocalisedSetting.IsCollarFlow.baseStepCell [NeZero N]
    {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
    {f f' P P' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT} [NeZero P']
    {𝔖 : LocalisedSetting hf P hf' P'} {hG : G.LieInput} {ν : FlowNumbers}
    {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {V : GField G S.size}
    {Z : MinimiserCentre G S} {t τ₀ s q : ℝ} {I : FlowArgument N S}
    {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hflow : 𝔖.IsCollarFlow hG ν Cfl cg Cβ (SupportField.restrict 𝔖.X V) Z t τ₀ I E g)
    (hbase : IsBaseRep 𝔖 hG ν.βd τ₀
      ((SupportField.restrict 𝔖.X V).extend 1).toConfig I.form I.config)
    (hsrc : 𝔖.IsFlowSource ν.rate s (SupportField.restrict 𝔖.X V) I.move I.exponent)
    (hC : 0 ≤ Cfl)
    {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hb : b ∈ D.layerBonds i hi)
    (hΩ : D.Ω (i - 1) ⊆ 𝔖.D.Ω (i - 1)) (hY : S.bondCells hi b ⊆ 𝔖.Y)
    (hq : ∀ d ∈ bondsIn (S.bondCells hi b), 𝔖.D.spacingAt d.2 * ‖I.form d.1 d.2‖ ≤ q)
    (hs : S.L * (Cfl * s) ≤ 1 / 256) (hq' : S.L * q ≤ 1 / 256) :
    let F := movedForm (S.spacing 0) E I.form
    EqOnBondsIn (S.bondCells hi b) (expMul (S.spacing 0 : ℂ) E I.config)
      (expMul (S.spacing 0 : ℂ) F V.toConfig) ∧
    ∀ d ∈ bondsIn (S.bondCells hi b),
      F d.1 d.2 ∈ G.lieC ∧ S.spacing i * ‖F d.1 d.2‖ ≤ 2 * (S.L * (Cfl * s) + S.L * q) := by
  let T := S.bondCells hi b
  have hX := hY.trans 𝔖.Y_subset_X
  have hl : 0 ≤ (S.L : ℝ) := by positivity
  have hd (d) (hd : d ∈ bondsIn T) {M : Matrix (Fin N) (Fin N) ℂ} {m : ℝ}
      (hm : 𝔖.D.spacingAt d.2 * ‖M‖ ≤ m) : S.spacing i * ‖M‖ ≤ S.L * m := by
    have h₁ := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi
      (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1) (mem_bondsIn.1 hd).1
    have h₂ := (𝔖.D.toDomSeq.mem_iff d.2 _).1 (𝔖.D.mem_toDomSeq_Ω.2 (hΩ h₁))
    have h₃ : S.spacing i ≤ S.L * 𝔖.D.spacingAt d.2 := by
      refine (S.spacing_monotone (by omega : i ≤ i - 1 + 1)).trans ?_
      rw [S.spacing_succ]
      exact mul_le_mul_of_nonneg_left (S.spacing_monotone h₂) hl
    refine (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hm hl
  refine baseStepProduct (B := I.form) hG (S.spacing_monotone (Nat.zero_le _))
    (fun d h ↦ ?_) (fun d h ↦ ?_) (fun d h ↦ ?_) hq' hs
  · have h' := bondsIn_mono hX h
    rw [hbase.eq d h', expMul, expMul,
      SupportField.eqOnBondsIn_toConfig_extend_restrict 𝔖.X V 1 d h']
  · exact ⟨hbase.form_mem d (bondsIn_mono hX h), hd d h (hq d h)⟩
  · have hy := hY (mem_bondsIn.1 h).1
    exact ⟨hflow.form_mem d (bondsIn_mono hX h), hd d h
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le d.1).trans
        ((hflow.isFormBoundAt d.2 hy).1.trans (mul_le_mul_of_nonneg_left
          (hsrc.norm_le d.2 hy) hC)))⟩

end CoreLean.WilsonLoop

end
