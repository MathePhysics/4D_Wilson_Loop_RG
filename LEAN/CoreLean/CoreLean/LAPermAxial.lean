module

import all CoreLean.RetainedSupportCovariance
public import CoreLean.AverageHoloLogRel
public import CoreLean.P3B6
public import CoreLean.GridAxGood
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The averages of a real pair are good on the chains of the minimal sequence

BALABAN_CORE.tex, `lem:permuted-grid-maps`. The condition `AxGood` for a `G`-valued configuration `F` supported on `Z` with plaquettes at
most `α(a₀/a_{n+1})²` on `Z`, and for the reblocked minimal sequence of a set `Y ⊂ Z` with the wide collar: the plaquettes on
`Z ∩ Ω_j(Y)`, `j ≤ n + 1`, are at most `α(a₀/a_j)²`, and `Ω_j(Y) = ∅` for `j > n + 1`; these are the bounds of the determining blocks
(`support_determining_plaquettes`), which give the charts of the transports (`retained_admissible_pair_small_fields_of_block_charts`), as
in `retained_support_axial_good`, where the bound on the current is not used.
* `axGood_of_chart_plaquettes`, `axGood_minimal`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal RetainedSmallField PairConcrete MultiscaleAverages RetainedAdmissiblePair RetainedAxialRepresentative
  RegularAverages RelativeAverage AverageHolo LatticePaths

variable {N : ℕ} [NeZero N]

/-- **A supported field with small plaquettes** has good averages on the chains. -/
theorem axGood_of_chart_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (W : Set (Site (SequenceAverages.N0 S))), SupportCollar S W → ∀ (U : SupportedConfig S W N) (α : ℝ),
      0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ c → (∀ b, U b ∈ G.carrier) → SupportedChartPlaquettes S W U α →
      AxGood S (supportedConfigValue S W U) := by
  obtain ⟨c₄, _, c, C₁, C₂, _, _, hc, _, _, _, _, _, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1) zero_lt_one
  refine ⟨c, hc, ?_⟩
  intro S hS' hRM W hW U α hα hαc hU hP
  have hLinks := supportedConfigValue_isGField S G W U hU
  have hPlaq := support_determining_plaquettes S hW hRM U hα hP
  have hAt : AdmissiblePairAt G S (supportedConfigValue S W U) 0 0 c₄ C₁ C₂ :=
    (hPair S hS' (supportedConfigValue S W U) 0 0 α hα hαc hLinks hPlaq (fun _ _ => by
      simp only [Pi.zero_apply, norm_zero, mul_zero]
      have h : 0 ≤ c / 2 := div_nonneg hc.le (by norm_num)
      exact ⟨h, h⟩)).1
  intro p j hj z hz
  have hO := (hAt.open_charts p j hj).2.2.2.1 z hz
  simpa only [smul_zero, AverageHolo.moveC_zero] using hO

/-- **A configuration supported on `Z` with small plaquettes** is good on the chains of the minimal sequence of `Y ⊂ Z`. -/
theorem axGood_minimal (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : SeqDom, hS T = h → ∀ {m₁ mc n R₂ : ℕ} (hn : n + 1 ≤ T.k) (hmc : mc ≤ T.mT) (hm : m₁ ≤ mc) (_ : 1 ≤ mc)
      {Y Z : Set (Tor (ellT T.L T.mT))} (hC : WalkLocal.RetainedBaseCells (minimalSeq T m₁ mc Y (n + 1) hn hmc) m₁),
      RetainedSupportWideCollar (minimalSeq T m₁ mc Y (n + 1) hn hmc) m₁ R₂ Y → 2 ≤ R₂ → Y ⊆ Z →
      ∀ (U : SupportedConfig T (fineSet T Z) N) (F : Config N (SequenceAverages.N0 T)), F = supportedConfigValue T (fineSet T Z) U →
      ∀ (α : ℝ), 0 ≤ α → (T.L : ℝ) ^ 2 * α ≤ c → (∀ b, U b ∈ G.carrier) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet T Z) μ ν x →
        hs (((plaq F μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          α * (a0 T / sp T.L T.k (n + 1)) ^ 2) →
      AxGood (retainedBaseReblock (minimalSeq T m₁ mc Y (n + 1) hn hmc) m₁ hm hC) F := by
  obtain ⟨c, hc, H⟩ := axGood_of_chart_plaquettes G hGc h hh
  refine ⟨c, hc, ?_⟩
  intro T hT m₁ mc n R₂ hn hmc hm hmc1 Y Z hC hW hR₂ hYZ U F hF α hα hαc hU hP
  have hcol := WalkFamilies.supportCollar_of_wide (minimalSeq T m₁ mc Y (n + 1) hn hmc) hm hC hW hR₂
  subst hF
  refine H (retainedBaseReblock (minimalSeq T m₁ mc Y (n + 1) hn hmc) m₁ hm hC) hT
    (WalkFamilies.reblock_two_L_le _ hm hC (by change 2 ≤ 27; norm_num) hmc1) (fineSet T Z) (fun x y hy hd => hYZ (hcol x y hy hd)) U α hα hαc hU ?_
  intro j hj μ ν x hμν hPl
  by_cases hjn : j ≤ n + 1
  · have h1 := hP μ ν x hμν ⟨hPl.1.1, hPl.2.1.1, hPl.2.2.1.1, hPl.2.2.2.1⟩
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hα)
    have h0 : 0 < sp T.L T.k j := Lattices.sp_pos T.Lpos _
    have h2 : sp T.L T.k j ≤ sp T.L T.k (n + 1) := by
      unfold sp
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast T.Lpos) hjn) (Lattices.sp_pos (L := T.L) (k := T.k) T.Lpos 0 |> fun h => by simpa [sp] using h.le)
    exact pow_le_pow_left₀ (div_nonneg (a0_pos T).le (h0.trans_le h2).le) (div_le_div_of_nonneg_left (a0_pos T).le h0 h2) 2
  · have h3 : T.ef x ∈ (minimalSeq T m₁ mc Y (n + 1) hn hmc).Ω j := hPl.1.2
    rw [minimalSeq_Ω_of_lt hn hmc (by omega)] at h3
    exact absurd h3 (Set.notMem_empty _)

end CoreLean.RetainedVariational

end
