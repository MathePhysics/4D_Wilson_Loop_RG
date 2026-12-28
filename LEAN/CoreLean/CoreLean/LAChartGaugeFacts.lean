module

public import CoreLean.LIIu

@[expose] public section

/-! # Charts of a restriction and of its gauge transform: existence, the transports

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the invariance of the fourth term. For the data `(U, A')` of
`lem:layer-pair` on `Y` with `M(α₀ + α₁)` small, `lem:layer-pair`(i) gives a chart of `(U, 𝐔)` and the bound
`‖Ad_{T(x)}^{±1}Z‖ ⩽ 3‖Z‖` of its transports; for `k` with values in `G` the transformed data `(U^k, Ad_kA')` are data
of `lem:layer-pair` with the same `α₀`, `α₁` (`supportGauge_supportMove`, `supportGauge_plaq_hs`, `opNorm_Ad`), so a
chart of `(U^k, 𝐔^k)` exists, and `lem:layer-pair`(ii) relates the transports of the two charts:
`T_k = uTk⁻¹`, `u = w_{B_k}^{−1}k̄w_B`.
* `chart_gauge_facts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **Charts of a restriction and of its gauge transform** (see the module documentation). -/
theorem chart_gauge_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ ct : ℝ, 0 < ct ∧
    ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      (hn : n < S.k) → S.Ω (n + 2) = ∅ →
      (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
    ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ ct →
    ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
        sp S.L S.k i * ‖A' b‖ ≤ α₁) →
      Nonempty (SupportChart hG SY Q.P Q.m₁_le Ys U V) ∧
      (∀ (d : SupportChart hG SY Q.P Q.m₁_le Ys U V) x (Z : Mat), ‖Ad (d.transport x) Z‖ ≤ 3 * ‖Z‖) ∧
      ∀ k : Site (SequenceAverages.N0 TY) → Matˣ, (∀ x, k x ∈ G.carrier) →
        Nonempty (SupportChart hG SY Q.P Q.m₁_le Ys (supportGauge U k) (supportGauge V k)) ∧
        ∀ (d : SupportChart hG SY Q.P Q.m₁_le Ys U V)
          (dk : SupportChart hG SY Q.P Q.m₁_le Ys (supportGauge U k) (supportGauge V k)) x,
          dk.transport x = (dk.wB x)⁻¹ * blockConst TY k x * d.wB x * d.transport x * (k x)⁻¹ := by
  obtain ⟨cdl, Cdl, hcdl, hCdl, hLP⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, hcdl, ?_⟩
  intro S n Q hSL hSame hϱ hn hΩ2 h27 hmc hM Y hY Ys hYs SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV hPl hA0
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨⟨hNE, hI⟩, hII, -, -, -⟩ := hLP S n Q hSL hSame hϱ hn hΩ2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall
    U V A' hUG hA'l hV hPl hA0
  refine ⟨hNE, fun d x Z => ?_, fun k hk => ⟨?_, fun d dk x => ?_⟩⟩
  · obtain ⟨-, -, -, -, -, hAd, -⟩ := hI d
    exact (hAd x Z).1
  · -- the transformed data
    have hVk : supportGauge V k = supportMove (supportGauge U k) (adK TY k A') := by
      rw [hV, supportGauge_supportMove]
    have hUkG : ∀ b, supportGauge U k b ∈ G.carrier := fun b => by
      rw [supportGauge_apply]
      exact G.carrier.mul_mem (G.carrier.mul_mem (hk _) (hUG b)) (G.carrier.inv_mem (hk _))
    have hAkl : ∀ b, adK TY k A' b ∈ G.lieC := fun b => GaugeGroup.Ad_mem_lieC hG (hComplex (hk _)) (hA'l b)
    have hPlk : ∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf (supportGauge U k)) μ ν x : Mat) - 1) ≤
          α₀ * (a0 S / sp S.L S.k i) ^ 2 := fun i hi μ ν x hμν hP => by
      have hsub : SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i) ⊆ Yf := fun z hz => hz.1
      rw [supportGauge_plaq_hs TY hsub U k hP (hk x)]
      exact hPl i hi μ ν x hμν hP
    have hAkb : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf,
        b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) → sp S.L S.k i * ‖adK TY k A' b‖ ≤ α₁ :=
      fun i hi b hb => by
        rw [adK, GaugeGroup.opNorm_Ad (hk _)]
        exact hA0 i hi b hb
    exact (hLP S n Q hSL hSame hϱ hn hΩ2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall (supportGauge U k)
      (supportGauge V k) (adK TY k A') hUkG hAkl hVk hPlk hAkb).1.1
  · obtain ⟨-, -, e3, -⟩ := hII k hk d dk
    exact e3 x

end RetainedSmallField
end CoreLean
