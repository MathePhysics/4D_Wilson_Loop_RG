module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.ChainCentreReference
public import CoreLean.WilsonLoop.Core.WilsonTailAtRealPair

/-!
# The centre at the averages of a regular gauge field

Core, `lem:collar-flow`, `def:chain-base`: a gauge field which is regular for the given sequence has averages on the layers of the localised sequence which are regular data, and these data have a centre.

* `LocalisedSetting.exists_isReferenceCentre_of_mem_regularFields`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceAverages RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **A regular gauge field has a reference centre** (Core, `lem:collar-flow`, `def:chain-base`): let `U` be regular for the given sequence of a setting on `N`, with a constant `α`, `L²α ≤ c₂`, and let `2L²α ≤ ε`, `C'_dε ≤ a^v_1`. The averages of `U` on the layers of the localised sequence are regular with the constant `ε`,
and the minimal configuration for them is a centre with the radius `C_dε` and the bound `B₆`. The field `U` need not be critical. -/
theorem LocalisedSetting.exists_isReferenceCentre_of_mem_regularFields (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {S : Scales} (hSL : S.L = L) {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
    {𝔖 : LocalisedSetting he R he' R'} {heM₁ : K.eM₁ ≤ S.mT + S.k} (T : 𝔖.D'.Support K.eM₁ heM₁ K.R₂) (hT : T.sites = 𝔖.Y) (hfit : K.Fits 𝔖.D') (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e') (hR : 27 ≤ R') {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v)
    {ε : ℝ} (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v) (hνr : ν.radius ≤ Kd.Cd * ε) (hνb : ν.bound = Kd.B₆) {U : SupportField G 𝔖.X} {α : ℝ} (hα : 0 ≤ α) (hc : (S.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r S.L) (hαε : 2 * ((S.L : ℝ) ^ 2 * α) ≤ ε)
    (hU : U ∈ regularFields 𝔖.D 𝔖.X hG α) :
    ∃ Zr : MinimiserCentre G S, IsRegularData hr 𝔖.D' 𝔖.Y Zr.data ε ∧ 𝔖.D'.IsCentreAt hr hG 𝔖.Y K.a₀v K.a₁v Kd ε Zr.data Zr ∧ 𝔖.IsReferenceCentre hr hG ν U Zr := by
  have H : 𝔖.D'.MinimiserHyp hr T.sites hG K.a₀v K.a₁v K.B₃ := hK.minimiserHyp hfit T
  have hreg : IsRegularData hr 𝔖.D' T.sites (Data.averages hr (U.extend 1)) ε :=
    (isRegularData_averages_extend_of_mem_regularFields (hr := hr) (D' := 𝔖.D') (hRM := H.two_mul_L_le) (W' := T.sites) (hW' := H.hasCollar) (D := 𝔖.D) (hΩ := 𝔖.Ω_subset) (W := 𝔖.X) (hWW' := hT ▸ 𝔖.Y_subset_X) (hG := hG) (hα := hα) (hc := hc) (hU := hU) (B := 1)).mono hαε
  obtain ⟨Zr, hZ⟩ := 𝔖.D'.exists_isCentreAt hr hG T.sites K.a₀v K.a₁v Kd ε (Data.averages hr (U.extend 1))
  have hcen : 𝔖.D'.IsRegularCentre hr hG T.sites K.a₀v K.a₁v Zr := hZ.isRegularCentre hS hK hfit hM hR hε hCd' hreg
  have hdata : Zr.data = Data.averages hr (U.extend 1) := hZ.data_eq
  rw [hT] at hreg hZ hcen
  refine ⟨Zr, hdata ▸ hreg, hdata ▸ hZ, ?_, fun i hi b _ _ ↦ by rw [hdata], hνr.trans_eq hZ.radius_eq.symm, hZ.bound_eq.trans hνb.symm⟩
  rw [hν₀, hν₁]
  exact hcen

end CoreLean.WilsonLoop

end
