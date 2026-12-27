module

public import CoreLean.WilsonLoop.Core.LumpedActionCollar
public import CoreLean.WilsonLoop.Core.LumpedActionFirstOrderSum
public import CoreLean.WilsonLoop.Core.PreparatoryTests
public import CoreLean.WilsonLoop.Core.WilsonComplexFarRegion
public import CoreLean.WilsonLoop.Core.WilsonComplexOldRegion
public import CoreLean.WilsonLoop.Core.WilsonComplexSplit
public import CoreLean.WilsonLoop.Core.WilsonLocalComplex

/-!
# The local Wilson part at a complex pair, the estimate — `prop:wilson-local-complex`

The integral of a treated component is read at complex pairs, whose averages are `e^{i𝔠}V` with a
real field `V` and a small complex `𝔠`.  The local Wilson part of the component changes between the
averages `V` and `e^{i𝔠}V` by at most the number `η_c` (`wilsonComplexBound`) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`).

The steps of the proof are proved, and the proposition cites them.  Open is their combination.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_localWilsonFamily_sub_le`: the
  proposition (`sorry`).

## References

* Core, `prop:wilson-local-complex`, `lem:label-data-real`, `lem:label-data-complex`,
  `cor:label-data-orders`, `lem:wilson-tail`, `lem:treated-coupling`.
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  [ConnectedSpace G.carrier] {hr : G.IsLogRadius r} {hG : G.LieInput}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The local Wilson part at a complex pair** (Core, `prop:wilson-local-complex`):
`|W^loc_X(e^{i𝔠}V; f) - W^loc_X(V; f)| ≤ η_c` for `‖𝔠‖_∞ ≤ ρ_c ≤ ¼r_⋄`, `r_⋄ = ĝ_n^{1/2}`, with
`η_c` as `wilsonComplexBound`.

The order of the constants: the numbers `K`, `Kd` of `thm:minimiser` and
`lem:support-moved-minimiser`; a bound `ϱ` of the block size `M_c`; the numbers of `prop:free-data`,
`prop:box-general`, `prop:box-pair` and `lem:two-minimisers`(ii) at `M_c`; then `K_⋄`, `C` (`C₀`),
the rate `c` of `ω'` (`δ`) and the bound `a₀` of `a_⋆`, which therefore depend on `L` and `G` only;
then `a_⋆`, the constants `a` of `def:admissible`, `M` and the bound `b = b̄` of the decrements;
and last `γ₀`.  "For `γ` small" is `ĝ_k ≤ γ₀`.

The hypotheses are the setting of the Core: the system is admissible, the depth and the thresholds
`δ'_j` are those of `def:admissible`; `X` is small and old; the plaquettes of `V` in `X` are at most
`ε ≤ r_⋄`; the real fields have the bounds of `lem:label-data-real` (`IsRealFields`), and `F` lies
in the support of `χ_{h,1/2}`.  The smallness conditions of the Core on `ε`, `r_⋄` and `t_X` hold
for small `γ` and are not hypotheses.  The first conclusion is that the configurations at the real
point are defined.

* The bound `b` of the decrements is the number `b̄` of the Core, "`β_max ≤ B_β := b̄` for the
  densities of the construction" (`lem:treated-coupling`(iii)).  The bound itself needs it, and not
  only the limit: in Step A the change `e` of the coupling gives a term
  `(N + 1)β_max(LMR_{h+1})⁴b_+` of the first order in the bound `b_+ ≤ Cϑ_cL^{-N}` of the complex
  rows.  It is absorbed in the first term of `η_c` by `(N + 1)b ≤ g_n⁻²ε_h`, which holds for `γ`
  small after `b`.
* The local part is `Label.localWilsonPartInner`, with the change `e = g''(·)⁻² - g_n⁻²` of the
  coupling on the inner plaquettes only.  With `eχ_X` the second and the third term of `η_c` would
  need the number of the sites of `X` in the units of their layers to be at most `C(LMR_n)⁴N`, which
  is false next to the complement of `X`.
* **Step 0 and Step A follow another route than the Core.**  The first bound of the printed Step 0
  is not available for the plaquettes with a corner in `W_h^{∼1}`, where `f_{h,1/2}` does not test
  (MathePhysics/4D_Wilson_Loop_RG#67).  The proof uses that the real configuration is stationary:
  the first order of the action near `W_h^{∼1}` is minus that on the tested plaquettes
  (`HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le`).

`sorry`: open, issue #339; it follows from the theorems on the Steps A, (B1), (B2) and from
`HasSupportMovedMinimiser.exists_norm_lumpedAction_sub_pairBoxConfig_le` and
`HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le`. -/
theorem HasSupportMovedMinimiser.exists_norm_localWilsonFamily_sub_le
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ Kc C₀ δ a₀ : ℝ, 1 ≤ Kc ∧ 0 ≤ C₀ ∧ 0 < δ ∧ 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
      ∀ (a : AdmissibleConstants) (M : ℕ) (b : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      ∀ (hL : 28 ≤ S.L) {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
        {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X),
      𝔫.HasSystemNumbers n → P.aStar = aStar → P.depth = S.depth a ĝ n →
      (∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j = a.opThreshold ĝ j) →
      ℓ.Separated → ∀ {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ →
      ∀ {β : ℝ}, β ≤ b → (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ √(ĝ n) →
      ∀ {V : GField G (S.cellNum n)} {F : Data G S.toScales} {x : hX.OrderCoordinates hL hG}
        {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsRealFields hL 𝔫 ε V F x.1.toField B → x.2.toForms = B.toForms →
      softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 F / 𝔫.ε (P.oldOrder n)) ≠ 0 →
      ∀ R : SignedPerm (Fin 4),
      (∃ Z W, hX.IsRealPoint hL 𝔫 Kd (2 * aStar) V
        (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ √(ĝ n) V) F.toComplex Z x B W) ∧
      ∀ {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {W : Data G S.toScales},
      hX.IsRealPoint hL 𝔫 Kd (2 * aStar) V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ √(ĝ n) V)
        F.toComplex Z x B W →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG} {ρ : ℝ}, 0 < ρ → ρ ≤ √(ĝ n) / 4 →
      ‖𝔠‖ ≤ ρ →
      ‖hX.localWilsonFamily hL 𝔫 K Kd R c₉ B₈ √(ĝ n) φ Z V F (𝔠, x) -
          hX.localWilsonFamily hL 𝔫 K Kd R c₉ B₈ √(ĝ n) φ Z V F (0, x)‖ ≤
        wilsonComplexBound S.toCubeSystem P n C₀ δ C₂₄ Kc S.κs (S.coupling n) (S.ε (P.oldOrder n))
          β ε √(ĝ n) ρ := by
  -- the configurations at the real point
  have _ := @HasSupportMovedMinimiser.exists_realLabelData
  have _ := @HasSupportMovedMinimiser.exists_lastStageData_pairReference_eq
  -- the parts of the local Wilson part, and the splitting of `B'` at the distance `½σ`
  have _ := @Label.IsSmallOld.norm_localWilsonPartInner_sub_le
  have _ := @Label.IsSmallOld.BoxCoordinates.exists_add_eq
  -- Step A: the actions of the label and of the box in `W_h^{∼3}`, with the coupling function
  have _ := @HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le
  have _ := @HasSupportMovedMinimiser.exists_norm_action_pairBoxConfig_sub_le
  have _ := @Label.boxHalfTest_le_half_of_softChi_ne_zero
  have _ := @Label.IsSmallOld.abs_invCouplingSq_sub_le
  have _ := @Label.IsSmallOld.sum_card_oldLayerPoints_mul_le
  -- (B2)
  have _ := @HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le_of_base_mem
  -- (B0)
  have _ := @HasSupportMovedMinimiser.exists_norm_lumpedAction_sub_pairBoxConfig_le
  -- (B1): the parts (i) and (iii)-(v) and their sum, and the part (ii)
  have _ := @HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_inner_le
  have _ := @HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le
  -- the outer collar, the number of the inner sites in the units of the layers
  have _ := @HasSupportMovedMinimiser.exists_norm_lumpedAction_collar_sub_le
  have _ := @Label.IsSmallOld.scaledSiteCount_sdiff_oldNbhd_le
  -- the conditions for small `γ`, and the terms of the steps in the bound `η_c`
  have _ := @AdmissibleConstants.exists_isWilsonComplexSmall
  have _ := @IsWilsonComplexSmall.labelAction_le
  have _ := @IsWilsonComplexSmall.boxAction_le
  have _ := @IsWilsonComplexSmall.wilsonFarBound_le
  have _ := @IsWilsonComplexSmall.lumpedActionBoundOn_le
  have _ := @IsWilsonComplexSmall.decrement_le_bound
  have _ := @IsWilsonComplexSmall.quadratic_le
  have _ := @IsWilsonComplexSmall.collar_le
  have _ := @mul_wilsonComplexBound_one_le
  -- the terms of the Steps A and B in this form, and their sum
  have _ := @HasSupportMovedMinimiser.isWilsonComplexTerm_label
  have _ := @HasSupportMovedMinimiser.isWilsonComplexTerm_box
  have _ := @HasSupportMovedMinimiser.isWilsonComplexTerm_quadraticTail
  have _ := @HasSupportMovedMinimiser.isWilsonComplexTerm_fderiv
  have _ := @HasSupportMovedMinimiser.isWilsonComplexTerm_far
  have _ := @HasSupportMovedMinimiser.isWilsonComplexTerm_decrement
  have _ := @HasSupportMovedMinimiser.isWilsonComplexTerm_collar
  have _ := @IsWilsonComplexTerm.add
  have _ := @IsWilsonComplexTerm.mono
  sorry

end CoreLean.WilsonLoop
