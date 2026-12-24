module

public import CoreLean.LAPermPair1
public import CoreLean.LAPermGood1
public import CoreLean.LASpaceLayer
public import CoreLean.LAPairDef
public import CoreLean.LAChartDefs
public import CoreLean.LP4i
public import CoreLean.LP3d

@[expose] public section

/-! # The critical configuration of a real pair of the step

BALABAN_CORE.tex, proof of `lem:permuted-grid-maps`: at a pair `q` with values in `G` and `𝔤` and a choice `c` of its
representative, the critical configuration of the chart of the restriction to `Y` takes values in `G`, its form in `𝔤`
(`pair_critical_real`, `rep_layer_hyps_S`), and its averages near `Y^{∼-2}` are good (`BgGood`, `bgGood_layers`: in `Y^{∼-1}`
the domains of the localised sequence are those of the step, `layer_iff_of_tildeNeg`): `choice_critical_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity MultiscaleAverages
  LatticePaths WalkFamilies RetainedSmallField GridMaps RetainedVariational

variable {N : ℕ} [NeZero N]

theorem choice_critical_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cA : ℝ, 0 < cA ∧ ∀ (W : WGrid) (Q : PairSetting hG W.S), W.S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → ∀ (hmc : Q.mc ≤ W.S.mM) (hRS : 27 ≤ W.S.R),
      2 * (27 + W.S.L) * W.S.L ^ Q.mc ≤ W.S.L ^ W.S.mM → W.S.Ω (W.n + 2) = ∅ →
      W.S.mM + W.n ≤ W.T.mT + W.T.k →
    ∀ (Y Z : Set (Tor (ellT W.S.L W.S.mT))), IsCubeUnion W.S (gridSide W.S (W.S.L ^ W.S.mM) W.n) Y → Y ⊆ Z →
    ∀ (q : PairOn (N := N) W.S Z), (∀ b, q.1 b ∈ G.carrier) →
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (W.S.L : ℝ) ^ W.S.mM * (α₀ + α₁) ≤ cA →
    ∀ c : SpaceChoice hG W.S W.n Q W.hn hmc hRS Y q α₀ α₁,
      (∀ μ x, chartCritical W.S W.n W.mw W.hmw W.hC Q W.hn hmc hRS Y c.chart μ x ∈ G.carrier) ∧
      (∀ μ x, chartField W.S W.n Q W.hn hmc hRS Y c.chart μ x ∈ G.lie) ∧
      W.BgGood (tildeNeg W.T (piSide (S := W.T) W.S.mM W.n) 2 Y)
        (chartCritical W.S W.n W.mw W.hmw W.hC Q W.hn hmc hRS Y c.chart) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cg, hcg, HG⟩ := WGrid.bgGood_layers (N := N) G hGc hN (hS R₀) hh
  obtain ⟨cA, hcA, HA⟩ := pair_critical_real G hG hGc hconn R₀ P₀ hP₀ hcg
  refine ⟨cA, hcA, ?_⟩
  intro W Q hSL hSame hϱ hmc hRS hM hΩ2 hmn Y Z hY hYZ q hq α₀ α₁ hα₀ hα₁ hsm c
  obtain ⟨hUG, hA'l, hPl, hA0, hrep⟩ := rep_layer_hyps_S W.S Q W.n W.hn hmc hRS hYZ hα₀.le c.rep
  have hqG : ∀ μ x, pairConfig W.S q μ x ∈ G.carrier := fun μ x => by
    unfold pairConfig supportedConfigValue
    split_ifs
    · exact hq _
    · exact G.carrier.one_mem
  obtain ⟨hcr, hfr, α, hα, hαc, hreg⟩ := HA W.S W.n Q hSL hSame hϱ W.hn hRS hmc hM Y hY α₀ α₁ hα₀ hα₁ hsm _ _ hUG
    hA'l hPl hA0 _ (funext fun b => (hrep b).symm) (fun b => hqG _ _) c.chart
  refine ⟨hcr, hfr, ?_⟩
  have hTh : hS W.T = hS R₀ := by
    show (W.S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  refine HG W hTh hmn (F := chartCritical W.S W.n W.mw W.hmw W.hC Q W.hn hmc hRS Y c.chart) hcr hα hαc Y ?_
  intro j hj μ ν x hP
  have hside : piSide (S := W.T) W.S.mM W.n = gridSide W.S (W.S.L ^ W.S.mM) W.n := (gridSide_eq_piSide W.S W.S.mM W.n).symm
  have hs : 0 < gridSide W.S (W.S.L ^ W.S.mM) W.n := by rw [← hside]; exact piSide_pos W.S.mM W.n
  have hsub1 : tildeNeg W.S (gridSide W.S (W.S.L ^ W.S.mM) W.n) 1 Y ⊆ Y :=
    tildeNeg_subset W.S hs (show 0 < 2 * (W.T).L ^ ((W.T).mT + (W.T).k - (W.S.mM + W.n)) by
      have := (W.T).Lpos; positivity) (by rw [← hside]; exact_mod_cast ellT_eq_piSide W.T hmn) Y
  -- the corners lie in the support and in the domain of the localised sequence
  have hcor : ∀ y : Site (SequenceAverages.N0 W.S),
      y ∈ W.T.ef ⁻¹' tildeNeg W.T (piSide (S := W.T) W.S.mM W.n) 1 Y ∩ W.T.toDomSeq.Ω j →
      W.S.ef y ∈ Y ∧ W.S.ef y ∈ localisedDomain W.S Q.P.m₁ Q.mc (W.n + 1) Y j := fun y hy => by
    have h1 : W.S.ef y ∈ tildeNeg W.S (gridSide W.S (W.S.L ^ W.S.mM) W.n) 1 Y := by
      have := hy.1
      rw [hside] at this; exact this
    have h2 : W.S.ef y ∈ W.S.Ω j := by
      have h3 : W.S.ef y ∈ (oldSeq W.S W.n).Ω j := hy.2
      by_cases hjn : j ≤ W.n
      · rwa [oldSeq_Ω_le W.S hjn] at h3
      · rw [oldSeq_Ω_gt W.S (not_le.1 hjn)] at h3; exact absurd h3 (Set.notMem_empty _)
    exact ⟨hsub1 h1, (layer_iff_of_tildeNeg W.S W.n Q W.hn hΩ2 hmc hM Y h1 j).2 h2⟩
  obtain ⟨p1, p2, p3, p4⟩ := hP
  have hb := (hreg.2 j hj).1 μ ν x
    ⟨⟨(hcor _ p1).1, (hcor _ p1).2⟩, ⟨(hcor _ p2).1, (hcor _ p2).2⟩, ⟨(hcor _ p3).1, (hcor _ p3).2⟩,
      ⟨(hcor _ p4).1, (hcor _ p4).2⟩⟩
  refine (le_of_eq (congrArg (fun M : (Matrix (Fin N) (Fin N) ℂ)ˣ => CoreLean.hs ((M : Matrix (Fin N) (Fin N) ℂ) - 1))
    (plaq_restrict_eq' _ _ _ ⟨(hcor _ p1).1, (hcor _ p2).1, (hcor _ p3).1, (hcor _ p4).1⟩).symm)).trans
      (hb.trans (le_of_eq ?_))
  congr 1
  have ha := a0_pos W.S
  show (a0 W.S / sp W.S.L W.S.k j) ^ 2 = (((W.S.L : ℝ) ^ 2)⁻¹) ^ j
  have hL : (0 : ℝ) < W.S.L := by exact_mod_cast W.S.Lpos
  rw [WalkFamilies.sp_eq_a0 j, div_mul_cancel_right₀ ha.ne', inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

end RetainedUnit
end CoreLean
