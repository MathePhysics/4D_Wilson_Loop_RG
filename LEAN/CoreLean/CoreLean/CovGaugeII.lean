module

public import CoreLean.CubeBlockClause
public import CoreLean.CubeGaugeParts
public import CoreLean.CovariantGaugeStatement
public import CoreLean.DT4b
public import CoreLean.CovGaugeCharts
public import CoreLean.LIIr

@[expose] public section

/-! # `lem:covariant-gauge`, CVG4: the part (ii)

Proof of `lem:covariant-gauge`(ii): "`T_{𝐔^k}(x) = k(y)T_𝐔(x)k(x)^{−1}`, so that, with `ū(x) = k(y)` on the block `Δ(y)`
(Proposition `prop:cube-gauge`), `Θ(𝐔^k)(x) = k(x_□)w(𝐔)ū(x)^{−1}·ū(x)T_𝐔(x)k(x)^{−1} = k(x_□)Θ(𝐔)(x)k(x)^{−1}`."

The transport of `𝐔^k` at a representative is `k̄T_𝐔k^{−1}` (`W_supportGauge_complex`) on the reblocked sequence `T_□`,
with the real part and the form of the representative and the radii `α'₀` and `ρ = 2α'₁ + c₁₁/M` (`cube_move_setup`);
the configurations agree on the bonds of `□₀` with those of `q` and `q^k` (`restrict_pair_eq_move`,
`pairConfig_gaugePair`), and the transports depend only on these bonds (`derived_blockChainTransport_eq`,
`derived_blockChainTransport_local`): `cube_transport_gauge`. With `ū = k̄` on `□₀` (`cube_block_clause`) and the
covariance of `w` (`CubeGauge.cov`) the identity follows: `cube_theta_cov`.
* `cube_transport_gauge`, `cube_theta_cov`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

open Classical in
/-- **`T_{𝐔^k} = k̄T_𝐔k^{−1}`** at representatives, for `k` with values in `G`. -/
theorem cube_transport_gauge (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
    ∀ v : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, v x ∈ G.carrier) → ∀ x,
      blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (pairConfig S (gaugePair S v q)) x =
        blockConst (cubeT S Q n hn k) v x *
          blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (pairConfig S q) x *
          (v x)⁻¹ := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨cW, hcW, hWg⟩ := W_supportGauge_complex G hG hGc hComplex (hS R₀) hh
  obtain ⟨c₀, hc₀, hSet⟩ := cube_move_setup G hG R₀ P₀ hP₀ hcW
  refine ⟨c₀, hc₀, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k α₀ α₁ hα₀ hα₁ hsm q U A' hq v hv x
  obtain ⟨hcol, hRM, hTh, hmT, hUG, ρ, hρ0, h1, -, h2, hPl, hAT, hpair⟩ :=
    hSet c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq
  have hW := hWg (cubeT S Q n hn k) hTh hmT _ hcol hRM _ hUG v hv (formT S Q n hn k A')
    (formT_mem Q n hn k hq.form_mem) α₀ ρ hα₀ hρ0 h1 h2 hPl hAT x
  rw [← hpair] at hW
  -- the transports of the configurations of `q` and `q^k`
  have hT0 := cube_transport_restrict Q n hn k (pairConfig S q) x
  have hT1 : blockChainTransport (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
      (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (supportGauge (restrictSupport (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) v)) x =
      blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k))
        (pairConfig S (gaugePair S v q)) x := by
    refine (derived_blockChainTransport_eq S Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k) _ x).trans
      (derived_blockChainTransport_local S Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k) _ _ (fun ν z h1 h2 => ?_) x)
    unfold supportGauge
    rw [support_config_value_on (cubeT S Q n hn k) _ _ ν z ⟨h1, h2⟩,
      pairConfig_gaugePair S q v (c := (ν, z)) ⟨h1, h2⟩]
    show v z * _ * (v (z + unit (SequenceAverages.N0 S) ν))⁻¹ =
      v z * _ * (v (z + unit (SequenceAverages.N0 S) ν))⁻¹
    rw [support_config_value_on (cubeT S Q n hn k) _ (pairConfig S q) ν z ⟨h1, h2⟩]
  rw [← hT0, ← hT1]
  exact hW

open Classical in
/-- **`lem:covariant-gauge`(ii)**: `Θ(q^k)(x) = k(x_□)Θ(q)(x)k(x)^{−1}` at the sites of `□₀`. -/
theorem cube_theta_cov (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ {xb : Site (SequenceAverages.N0 S)} (g : CubeGauge Q n hn k α₀ α₁ xb)
      q U A' (v : Site (SequenceAverages.N0 S) → Matˣ) U' A'', (∀ x, v x ∈ G.carrier) →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ (gaugePair S v q) U' A'' →
      ∀ x ∈ fineSet S (cube0 S n k),
        cubeTheta g (gaugePair S v q) U' A'' x = v xb * cubeTheta g q U A' x * (v x)⁻¹ := by
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨c₁, hc₁, hTG⟩ := cube_transport_gauge G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₂, hc₂, hBC⟩ := cube_block_clause G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k α₀ α₁ hα₀ hα₁ hsm xb g q U A' v U' A'' hv hq hq' x hx
  obtain ⟨ub, hfix, hgauge, -, hw, -⟩ := g.cov q U A' v U' A'' (fun z => hComplex (hv z)) hq hq'
  obtain ⟨cc⟩ := cube_chart_nonempty hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM n hn k
  have hub : ub x = blockConst (cubeT S Q n hn k) v x :=
    hBC c₁₁ hc₁₁ (hc₁₁₀.trans (min_le_right _ _)) S Q hSL hSame hϱ hM h10 n hn k cc hα₀ hα₁ hsm q U A' v U' A''
      ub hq hq' hfix hgauge (determiningBlockOfFine (cubeT S Q n hn k) x) x
      (mem_determiningBlockOfFine (cubeT S Q n hn k) x)
  have hT := hTG c₁₁ hc₁₁ (hc₁₁₀.trans (min_le_left _ _)) S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq v hv x
  show g.w (gaugePair S v q) U' A'' x * _ = v xb * (g.w q U A' x * _) * (v x)⁻¹
  rw [hw x hx, hT, ← hub]
  group

end RetainedSmallField
end CoreLean

end
