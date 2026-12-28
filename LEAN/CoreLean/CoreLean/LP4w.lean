module

public import CoreLean.LP4l

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4w: `𝐔^Y(z)` at the real points, on `□₀`

The points of `□₀` lie in `Ω_l` and in the domain `l` of `𝖲_Y` (`cube_localised`). At a real point `z` of the polydisc
of a chart `d` of `𝖲_Y` at which the moved data have an orbit of small constant `α`, `𝒜_z` takes values in `𝔤` and
`𝐔^Y(z)` is critical and regular on `Y` (`chart_criticalB_real`, with the covariance of
`retained_support_problem_covariance`), hence minimal on `□₀` with an orbit of constant `2B₃L²α`
(`cube_restrict_minimal`): `chart_real_cube`.
* `cube_localised`, `chart_real_cube`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The points of `□₀` lie in `Ω_l` and in the domain `l` of the sequence localised to `Y`. -/
theorem cube_localised {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S) (hn : n < S.k)
    (hmc : Q.mc ≤ S.mM) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (Y : Set (Tor (ellT S.L S.mT))) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n + 1)
    {Qc : Set (Tor (ellT S.L S.mT))}
    (h8 : tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 8 Qc ⊆ S.Ω l)
    (h5 : tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y)
    (y : Tor (ellT S.L S.mT)) (hy : y ∈ tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc) :
    y ∈ S.Ω l ∧ y ∈ localisedDomain S Q.P.m₁ Q.mc (n + 1) Y l := by
  have hgs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hyΩ : y ∈ S.Ω l := h8 (tildeIter_mono S _ Qc (by norm_num) hy)
  have hy1 : y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y :=
    tilde_tildeNeg_two S hgs hMpos hp Y (Or.inl (h5 hy))
  exact ⟨hyΩ, localised_layer_of_tildeNeg S hn Q.m₁_le hmc hM hy1 hl1 hln hyΩ⟩

open Classical in
/-- **At a real point of the polydisc of a chart of `𝖲_Y`, `𝐔^Y(z)` is minimal on `□₀` with an orbit.** -/
theorem chart_real_cube (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cR : ℝ, 0 < cR ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → (hn : n < S.k) → S.Ω (n + 2) = ∅ → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ (U V : SupportedConfig TY Yf N) (d : SupportChart hG SY Q.P Q.m₁_le Ys U V),
    ∀ (l : ℕ), 1 ≤ l → l ≤ n + 1 → ∀ (hl : l ≤ S.k) (Qc : Set (Tor (ellT S.L S.mT))), IsScaleCube S (l - 1) Qc →
      tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 8 Qc ⊆ S.Ω l →
      tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
    let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
    let TQ := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
    let Xf := SeqDom.ef TQ ⁻¹' Q0
    ∀ z : LBond TY → Mat, ‖z‖ < Q.P.C_d * d.ε₁ → (∀ c, z c ∈ G.lie) → ∀ α : ℝ, 0 ≤ α →
      (S.L : ℝ) ^ 2 * α ≤ cR →
      RetainedSupportedMinimalOrbitAt hG TY Yf
        (retainedBackgroundMovedData (supportData hG SY Q.P Q.m₁_le Ys U) z) Q.P.aV0 α →
      (∀ μ x, d.formB z μ x ∈ G.lie) ∧
      SupportedMinimalField TQ hG Xf Q.P.aV0 (layerData TQ (d.criticalB z)) (restrictSupport TQ Xf (d.criticalB z)) ∧
      RetainedSupportedMinimalOrbitAt hG TQ Xf (layerData TQ (d.criticalB z)) Q.P.aV0
        (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * α))) := by
  obtain ⟨cK, hcK, hK4⟩ := cube_restrict_minimal G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨δ, hδ, hCov⟩ := retained_support_problem_covariance hG hGc hconn R₀.L R₀.three_le_L
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, -, -, -⟩ := hP₀'
  refine ⟨min (min cK δ) P₀.aV0, lt_min (lt_min hcK hδ) haV0, ?_⟩
  intro S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs SY TY Yf U V d l hl1 hln hl Qc hQc h8 h5 Q0 TQ Xf z hz hzr α hα
    hαc hO
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hαL : α ≤ (S.L : ℝ) ^ 2 * α := le_mul_of_one_le_left hα (one_le_pow₀ hL1)
  have hαR : α ≤ min (min cK δ) P₀.aV0 := hαL.trans hαc
  have hαK : α ≤ cK := hαR.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαδ : α ≤ δ := hαR.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hαa : α ≤ Q.P.aV0 := by rw [e_aV0]; exact hαR.trans (min_le_right _ _)
  obtain ⟨hcol, hRM, -, -, -, -⟩ := setting_facts G hG R₀ P₀ hP₀ S n Q hSL hSame hϱ hn h27 hmc hM Y Ys hY hYs
  have hcov : ∀ (V₀ : LBond TY → Matˣ) (u : Site (SequenceAverages.N0 TY) → Matˣ), (∀ x, u x ∈ G.carrier) →
      ∀ X : SupportedConfig TY Yf N, X ∈ SupportedDataFibre TY Yf V₀ → SupportedRegularField TY hG Yf X α →
        SupportedCriticalField TY hG Yf X → SupportedCriticalField TY hG Yf (gaugeSupportedConfig TY Yf u X) :=
    fun V₀ u hu X hX hXr hXc => (hCov TY hSL hRM Yf hcol α hα hαδ V₀ u hu).2.2.1 X ⟨hX, hXr⟩ hXc
  obtain ⟨hcY, hrY, -, hAlie⟩ := chart_criticalB_real hComplex d z hz hzr hO hcov
  obtain ⟨hmin, horb⟩ := hK4 S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs l hl1 hln hl Qc hQc h8 h5 (d.criticalB z) α
    hα hαK hαa hcY hrY
  exact ⟨hAlie, hmin, horb⟩

end RetainedSmallField
end CoreLean

end
