module

public import CoreLean.WilsonLoop.Core.ConstraintFieldCurve
public import CoreLean.WilsonLoop.Core.FlowSteps
public import CoreLean.WilsonLoop.Core.ReferenceCentreRegular

/-!
# The constraint field at the data of a base

Core, `lem:collar-flow`, `eq:linear-maps`.  The averages of a base in `Y'`, continued by the data of the
centre, are a small complex move of regular data of the gauge group.  At these data the constraint
field is holomorphic, and its derivative `𝔏` is bounded at each bond.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_constraintPair_baseData`.

## References

* Core `lem:collar-flow`, `eq:linear-maps`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open SequenceIndex RetainedVariational BlockFormDirichlet

/-- **The linear map `𝔏` at the data of a base** (Core, `lem:collar-flow`, `eq:linear-maps`): there are
`ϑ > 0` and `C_𝔏` with the following property.  Let `Z` be a centre of a field which is regular with the
constant `ϑ`, and let the averages of `W` on the bonds of the layers in `Y'` be a move of the data of
`Z` by at most `ϑ`.  Then at the data `V` which are these averages in `Y'` and the data of `Z` elsewhere
the constraint field is holomorphic, and `|𝔏_V(d)(c)| ≤ C_𝔏 b(c)⁻¹m` if `|d| ≤ m` on the bonds which
the constraint field reads at `c`. -/
theorem exists_constraintPair_baseData {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϑ CD : ℝ, 0 < ϑ ∧ 0 < CD ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), K.Fits 𝔖.D' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {e₁ : ℕ} (he₁ : e₁ ≤ e') {ν : FlowNumbers} {U : SupportField G 𝔖.X},
        U ∈ regularFields 𝔖.D 𝔖.X hG ϑ → ∀ {Z : MinimiserCentre G S},
        𝔖.IsReferenceCentre hr hG ν U Z → ∀ {W : Config N S.size},
        (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
          (Z.data.toComplex i) ϑ (S.complexAverages W i)) →
        AnalyticAt ℂ (constraintPair (𝔖.baseData he₁ Z W)) (0, 0) ∧
        ∀ (c : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom)
          (d : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ) (m : ℝ), 0 ≤ m →
          (∀ b, criticalRegularConstraintUses (𝔖.D'.reblock e₁ he₁).toSeqDom c b → ‖d b‖ ≤ m) →
          ‖dataDeriv (𝔖.baseData he₁ Z W) d 0 c‖ ≤ CD * (c.ac⁻¹ * m) := by
  obtain ⟨ε₀, ρ, CD, hε₀, hρ, hCD, hdata⟩ := exists_dataDeriv_at_move (N := N) G hL
  obtain ⟨ϑ₁, s, hϑ₁, -, -, -, hreg⟩ := exists_regular_and_minimiser_eq (G := G) hr hG hL hK
    (ε₀ := ε₀) (M := 0) (ρm := 1) hε₀ le_rfl one_pos
  refine ⟨min ϑ₁ ρ, CD, by positivity, hCD, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hfit heM₁ hsupp e₁ he₁ ν U hU Z hZ W hW
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hwide : 𝔖.D'.toSeqDom.IsWide (S.toTorus 𝔖.Y) := hsupp.toSupport.isWide hR₂
  obtain ⟨-, -, hdatareg, -⟩ := hreg 𝔖 hfit hsupp (regularFields_mono (min_le_left _ _) hU) hZ.data_eq
  -- the exponent of the move
  have hex (c : LBond 𝔖.D'.toSeqDom) : ∃ B : Matrix (Fin N) (Fin N) ℂ, ‖B‖ ≤ ρ ∧
      expU (Complex.I • B) * Z.data.toLayer 𝔖.D' c =
        (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (S.complexAverages W)
          Z.data.toComplex).toLayer 𝔖.D' c := by
    have hcl : ((c.1.2.2, 𝔖.D'.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈
      𝔖.D'.layerBonds c.scale c.2.1 := 𝔖.D'.mem_layerBonds_lbondSite c
    by_cases hc : ((c.1.2.2, 𝔖.D'.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈
        S.bondsWithin c.scale c.2.1 𝔖.Y
    · obtain ⟨B, -, hB, hBW⟩ := hW c.scale c.2.1 (c.1.2.2, 𝔖.D'.lbondSite c)
        (Finset.mem_inter.2 ⟨hcl, hc⟩)
      exact ⟨B, hB.trans (min_le_right _ _), hBW.symm.trans (ComplexData.piecewise_apply_of_mem
        (B := fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (W := S.complexAverages W)
        (W' := Z.data.toComplex) (b := (c.1.2.2, 𝔖.D'.lbondSite c)) c.2.1 hc).symm⟩
    · refine ⟨0, norm_zero.trans_le hρ.le, ?_⟩
      rw [smul_zero, expU_zero, one_mul]
      exact (ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi 𝔖.Y)
        (W := S.complexAverages W) (W' := Z.data.toComplex)
        (b := (c.1.2.2, 𝔖.D'.lbondSite c)) c.2.1 hc).symm
  choose B₀ hB₀ hB₀V using hex
  have hB₀n : ‖B₀‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ.le).2 hB₀
  have hV : retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B₀ =
      (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (S.complexAverages W)
        Z.data.toComplex).toLayer 𝔖.D' := funext hB₀V
  have h := hdata 𝔖.D'.toSeqDom hfit.L_eq H.two_mul_L_le (S.toTorus 𝔖.Y) hwide (Z.data.toLayer 𝔖.D')
    ε₀ hε₀.le le_rfl hdatareg (Z.data.toLayer_mem 𝔖.D') B₀ hB₀n
  rw [hV] at h
  exact h

end CoreLean.WilsonLoop.LocalisedSetting
