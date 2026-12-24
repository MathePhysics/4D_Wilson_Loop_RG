module

public import CoreLean.RetainedSupportCovariance
public import CoreLean.RetainedSupportOrbit
import all CoreLean.RetainedSupportCovariance

@[expose] public section

/-! # `lem:permuted-grid-maps`: the averages of a small supported field are good on its chains

The transports `𝐔(y, x)` of a configuration permute with the directions where the paths from `y` are close to one
another (`GoodAt`, `trans_agreeP`). For the axial gauge of a supported field this is needed at the chain sites of the
determining blocks; a small regular field has it, since its averages lie in the open charts of the admissible
transformations there (`AdmissiblePairAt.open_charts`, `BlockTransportChart`).
* `AxGood`; `retained_support_axial_good`: the constant of `retained_support_axial_chart` gives both properties;
* `regular_of_orbit`, `axGood_of_orbit`: the minimal fields of data with one critical orbit have the regularity of the
  field of the orbit, so they are good on the chains. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  LatticePaths RelativeAverage PairConcrete SupportCont SmallFieldBlocks SFBounds RetainedAxialRepresentative
  RetainedAdmissiblePair MultiscaleAverages

variable {N : ℕ} [NeZero N]

/-- **The averages of `F` are good at the chain sites of the determining blocks.** -/
def AxGood (S : SeqDom) (F : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ (p : BPt S) (j : ℕ), j < p.val.1 → ∀ z : Site (nn (hS S) S.mT S.k (j + 1)),
    levelPoint S (j + 1) z ∈ S.Δy p.val → GoodAt (averaged S F j) (up (hS S) S.mT S.k j z) (hS S)

/-- **A small supported regular field** supplies the transport charts of axial uniqueness, and its averages are good on
the chains. -/
theorem retained_support_axial_good (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (W : Set (Site (SequenceAverages.N0 S))), SupportCollar S W → ∀ (U : SupportedConfig S W N) (α : ℝ),
      0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ c → SupportedRegularField S hG W U α →
      AxialTransportData G S .mean (supportedConfigValue S W U) ∧ AxGood S (supportedConfigValue S W U) := by
  obtain ⟨c₄, _, c, C₁, C₂, _, _, hc, _, _, _, _, _, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1) zero_lt_one
  refine ⟨c, hc, ?_⟩
  intro S hS' hRM W hW U α hα hαc hU
  have hLinks := supportedConfigValue_isGField S G W U hU.1
  have hPlaq := support_determining_plaquettes S hW hRM U hα (gauge_supported_chart_plaquettes S hG W U hU)
  have hAt : AdmissiblePairAt G S (supportedConfigValue S W U) 0 0 c₄ C₁ C₂ :=
    (hPair S hS' (supportedConfigValue S W U) 0 0 α hα hαc hLinks hPlaq (fun _ _ => by
      simp only [Pi.zero_apply, norm_zero, mul_zero]
      have h : 0 ≤ c / 2 := div_nonneg hc.le (by norm_num)
      exact ⟨h, h⟩)).1
  have hTrans := (hAt.mean_transports (fun _ _ => G.zero_mem_lie) (fun _ _ => G.zero_mem_lie)).1
  refine ⟨by simpa only [smul_zero, moveC_zero] using hTrans, fun p j hj z hz => ?_⟩
  have hO := (hAt.open_charts p j hj).2.2.2.1 z hz
  simpa only [smul_zero, moveC_zero] using hO

/-- **The minimal fields of data with one critical orbit** are as regular as the field of the orbit. -/
theorem regular_of_orbit {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))}
    {V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {a α : ℝ} (hComplex : G.carrier ≤ G.complexified)
    (hOrbit : RetainedSupportedMinimalOrbitAt hG S W V a α) {X : SupportedConfig S W N}
    (hX : SupportedMinimalField S hG W a V X) : SupportedRegularField S hG W X α := by
  obtain ⟨Y₀, hY₀, -, hRep, hCrit⟩ := hOrbit
  obtain ⟨u, hu, -, rfl⟩ := (hRep X).mp ⟨hX.1, hX.2.1, hCrit _ hX⟩
  exact gauge_supported_regular (S := S) hG W hComplex u hu Y₀ hY₀

/-- **The minimal fields of data with one critical orbit of a small field** are good on the chains. -/
theorem axGood_of_orbit {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))}
    {V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {a α c : ℝ} (hComplex : G.carrier ≤ G.complexified)
    (hA : ∀ (X : SupportedConfig S W N) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ c →
      SupportedRegularField S hG W X α → AxGood S (supportedConfigValue S W X))
    (hα : 0 ≤ α) (hαc : (S.L : ℝ) ^ 2 * α ≤ c) (hOrbit : RetainedSupportedMinimalOrbitAt hG S W V a α)
    (X : SupportedConfig S W N) (hX : SupportedMinimalField S hG W a V X) :
    AxGood S (supportedConfigValue S W X) :=
  hA X α hα hαc (regular_of_orbit hComplex hOrbit hX)

end CoreLean.RetainedVariational

end

end
