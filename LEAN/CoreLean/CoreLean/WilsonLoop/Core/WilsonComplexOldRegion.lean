module

public import CoreLean.WilsonLoop.Core.WilsonComplexPoint

/-!
# The local Wilson part near the old region — `prop:wilson-local-complex`, Step A

Step A of the proof of `prop:wilson-local-complex` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) as statements on the class `IsWilsonComplexTerm`: the
actions of the label and of the box on the plaquettes in `Y_h = W_h^{∼3}` change by a term with a
bound of the form of `η_c` between the averages `V` and `e^{i𝔠}V`.

## Main statements

In the namespace `CoreLean.WilsonLoop.HasSupportMovedMinimiser`:

* `isWilsonComplexTerm_label`: the action of `c^{(0)}_X`, with the coupling function.
* `isWilsonComplexTerm_box`: the action of the background of the box.

## Implementation notes

The plaquettes with a corner in `W_h^{∼1}` are not tested by `f_{h,1/2}`.  They are treated here by
the stationarity of the real configuration, and not by the first claim of the printed Step 0
(MathePhysics/4D_Wilson_Loop_RG#67), in
`HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le`.

## References

* Core, `prop:wilson-local-complex`, `lem:treated-coupling`.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ : ℝ}

variable {c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **Step A for the label** (Core, `prop:wilson-local-complex`): the change of the action of
`c^{(0)}_X` on the plaquettes in `W_h^{∼3}`, with the weight `γ`.  The weight differs from `g_n⁻²`
by at most `(N + 1)β` outside `W_h`, and by at most `oldCouplingBound` in the layers of `W_h`. -/
theorem HasSupportMovedMinimiser.isWilsonComplexTerm_label [ConnectedSpace G.carrier]
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      IsWilsonComplexTerm C₂₄ fun p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ ↦
        ‖plaquetteActionOn (p.ℓ.oldNbhd p.X (p.P.oldOrder p.n) 3) (fun q ↦ p.weight q.1)
            (p.labelConfig (p.𝔠, p.x)) -
          plaquetteActionOn (p.ℓ.oldNbhd p.X (p.P.oldOrder p.n) 3) (fun q ↦ p.weight q.1)
            (p.labelConfig (0, p.x))‖ := by
  obtain ⟨C₁, ϱ, hC₁, H⟩ := hS.exists_norm_action_labelConfigFamily_sub_le hL28 hK
  refine ⟨ϱ, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox Kd' Q hQ
  obtain ⟨Kc₁, a₁, δ₁, C₀, hKc₁, ha₁, hδ₁, hC₀, H⟩ := H hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  have hD : 0 ≤ Label.treatedCouplingConst L := by unfold Label.treatedCouplingConst; positivity
  refine ⟨Kc₁, C₀ * (2 * C₁ * (2 * C₁ + 3 + Label.treatedCouplingConst L)), δ₁, min a₁ 1, hKc₁,
    by positivity, hδ₁, by positivity, fun Kc hKc δ _ hδ a ha haa ↦ ?_⟩
  obtain ⟨haa₁, ha1⟩ := le_min_iff.1 haa
  obtain ⟨c₁, cX, c₀, hc₁, -, -, hcX, hc₀, H⟩ := H a ha haa₁
  refine ⟨min (min c₁ cX) (min c₀ 1), by positivity, fun c hc p hp ↦ ?_⟩
  simp only [le_min_iff] at hc
  obtain ⟨⟨hd₁, hdX⟩, hd₀, hd⟩ := hc
  have hsm := hp.isWilsonComplexSmall
  have hZ := hp.isPairCentre hd₁
  have hΓ := p.lastWeight_nonneg
  have hκ := p.κs_nonneg
  have hκ₁ := p.κs_le_one
  have hεh := p.εh_nonneg
  have hβ := p.β_nonneg
  have hu : (1 + p.𝔫.κs) / 2 * p.εh ≤ c₀ :=
    (mul_le_of_le_one_left hεh (by linarith)).trans (hsm.threshold_le.trans hd₀)
  have hY : p.ℓ.oldNbhd p.X (p.P.oldOrder p.n) 3 ⊆ (p.C.pi p.n p.ℓ.ord_le).unionSites p.X :=
    p.hX.oldNbhd_subset_unionSites le_rfl p.hX.oldOrder_lt (by norm_num)
  refine (H p.hL p.setting p.usesMean p.hX hp.aStar_eq p.ε_pos p.ε_le hZ.pow_sixteen hZ.pow_five
    (hp.size_le hδ hdX) (hp.move_le (by linarith) (by linarith) hKc hd₀) p.isRealFields
    (hp.aStar_eq ▸ p.isRealPoint) hp.norm_lt (by positivity) hu p.boxHalfTest_le p.ρ_pos p.ρ_lt
    p.norm_𝔠_le (w := fun q ↦ p.weight q.1) hΓ (w₁ := (p.P.depth + 1) * p.β) (by positivity)
    (wl := oldCouplingBound (p.𝔫.g p.n) p.P.depth (p.P.oldOrder p.n))
    (fun j ↦ oldCouplingBound_nonneg _ _ _ j)
    (fun q hq hqW ↦ p.abs_invCouplingSq_sub_le _
      (hY ((mem_plaquettesIn.1 hq).2 (mem_plaqCorners_self ..))) hqW)
    fun j hj q _ hqj ↦ ?_).trans ?_
  · have h₁ := p.invCouplingSq_nonneg q.1
    have h₂ := p.invCouplingSq_le j hj _ hqj
    have h₃ := p.lastWeight_le_oldCouplingBound j
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · have hrow : labelRowBound p.C p.P.toOperationParams C₁ C₂₄ Kc₁ p.rd p.ρ ‖p.x‖
        ((p.C.L : ℝ) ^ p.P.depth)⁻¹ ≤
        labelRowBound p.C p.P.toOperationParams C₁ C₂₄ Kc₁ p.rd p.ρ ‖p.x‖ 1 := by
      have hρ := p.ρ_pos
      have hC := zero_le_one.trans hC₁
      have hC' := zero_le_one.trans hC₂₄
      unfold labelRowBound
      gcongr
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast p.C.L_pos))
    refine le_trans ?_ (hsm.labelAction_le (u₀ := (1 + p.𝔫.κs) / 2 * p.εh)
      (q := ∑ j : Fin (p.P.oldOrder p.n + 1),
        (#(p.ℓ.oldLayerPoints p.P.toOperationParams p.X j) : ℝ) *
        oldLayerDecay p.C.L (p.P.oldOrder p.n) j *
        oldCouplingBound (p.𝔫.g p.n) p.P.depth (p.P.oldOrder p.n) j) hd hC₂₄ (hKc₁.trans hKc) hκ hεh hβ p.ε_pos.le p.rd_pos p.ρ_pos.le
      p.ρ_lt.le hδ hC₀ hC₁ hKc₁ hKc (hp.aStar_eq.trans_le ha1) (norm_nonneg _) hp.norm_le
      ?_ hD (sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_)
        (oldCouplingBound_nonneg _ _ _ _)) ?_)
    · unfold WilsonComplexPoint.lastWeight
      linear_combination C₀ * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1) : ℝ) ^ 4 *
        (p.𝔫.g p.n ^ 2)⁻¹ * Real.exp (-(δ₁ * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)))) * hrow
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p.𝔫.κs) hεh]
    · unfold oldLayerDecay; positivity
    · rw [show Label.treatedCouplingConst L = Label.treatedCouplingConst p.C.L from
        congrArg _ p.setting.L_eq.symm]
      exact p.hX.sum_card_oldLayerPoints_mul_le _

/-- **Step A for the box** (Core, `prop:wilson-local-complex`): the change of the action of
`U^r_0[e^{i𝔠}V]` on the plaquettes in `W_h^{∼3}`, with the factor `g_n⁻²`. -/
theorem HasSupportMovedMinimiser.isWilsonComplexTerm_box (hL28 : 28 ≤ L)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) :
    IsWilsonComplexTerm C₂₄ fun p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ ↦
      p.lastWeight * ‖plaquetteActionOn (p.ℓ.oldNbhd p.X (p.P.oldOrder p.n) 3) 1 (p.boxConfig p.𝔠) -
        plaquetteActionOn (p.ℓ.oldNbhd p.X (p.P.oldOrder p.n) 3) 1 (p.boxConfig 0)‖ := by
  obtain ⟨c₁, c₀, C₀, hc₁, -, -, hc₀, hC₀, H⟩ :=
    hS.exists_norm_action_pairBoxConfig_sub_le hL28 hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  refine ⟨1, C₀, 1, 1, le_rfl, hC₀, one_pos, one_pos, fun Kc hKc δ _ _ a _ _ ↦ ?_⟩
  refine ⟨min c₁ c₀, by positivity, fun c hc p hp ↦ ?_⟩
  obtain ⟨hd₁, hd₀⟩ := le_min_iff.1 hc
  have hZ := hp.isPairCentre hd₁
  have hM₇ : (p.C.M : ℝ) ^ 7 * p.rd ≤ c₀ := by
    refine le_trans ?_ ((le_labelMoveSize (C := p.C) (P := p.P.toOperationParams)
      hKc (by linarith) p.rd_pos.le).trans (hp.isWilsonComplexSmall.move_le.trans hd₀))
    have hM : (0 : ℝ) ≤ (p.C.M : ℝ) ^ 7 := by positivity
    gcongr
    · exact p.rd_pos.le
    · nlinarith
  have h := H p.hL p.setting p.usesMean p.hX p.ε_pos p.ε_le p.ρ_pos p.ρ_lt.le hZ.pow_sixteen
    hZ.pow_five hM₇ p.isRealFields.plaqSmallOn p.R (W := p.𝔠.move p.V) fun b _ ↦
      ⟨_, extendLieC_mem_lieC p.𝔠 b,
        (norm_le_pi_norm _ b).trans ((norm_extendLieC_le p.𝔠).trans p.norm_𝔠_le), rfl⟩
  have h₀ : p.boxConfig 0 = p.ℓ.pairBoxConfig p.P p.X p.𝔫 K Kd p.R c₉ B₈ p.rd p.V p.V.toConfig := by
    rw [WilsonComplexPoint.boxConfig, Label.OuterCoordinates.move_zero]
  beta_reduce
  rw [h₀]
  exact (mul_le_mul_of_nonneg_left h p.lastWeight_nonneg).trans
    (wilsonBoxAction_le hC₂₄ hKc p.κs_nonneg p.εh_nonneg p.β_nonneg p.ε_pos.le
      p.rd_pos p.ρ_pos.le hC₀)

end CoreLean.WilsonLoop
