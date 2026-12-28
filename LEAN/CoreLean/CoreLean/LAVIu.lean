module

public import CoreLean.LATransBound
public import CoreLean.LAVIh
public import CoreLean.LAVIj

@[expose] public section

/-! # `prop:localised-action`(vi): the transports of the chart of a pair in the layers

BALABAN_CORE.tex, proof of `prop:localised-action`(vi): the transports of the critical pair of `Y` in the layers are
those of `lem:layer-pair`(i) at the restrictions of `U` and `𝐔 = e^{ia₀A'}U` to `Y`, which satisfy
`‖Ad_{T(x)}^{±1}Z‖ ⩽ 3‖Z‖`. For a datum of `LayerChoice` the hypotheses of `lem:layer-pair`(i) hold with the radii
`α₀ = α₁ = c` (`layer_hyps_vi`, `t, n' ⩽ c`), so `L^M(c + c) ⩽ c_t` gives the bound for the chart of every datum
(`layer_chart_Ad_bound`), and with it `‖gA^T‖ ⩽ 3‖gA‖` (`norm_transA_le`); with `vi_quad_admissible` the
quadruple of every datum is admissible and its transported field small (`layer_hall`), as `VlayerDef_eq` needs.
* `layer_chart_Ad_bound`, `layer_hall`, `layer_hall_named`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open RetainedSmallField SequenceOperators in
/-- **The transports of the chart of a datum of `LayerChoice` satisfy `‖Ad_{T(x)}^{±1}Z‖ ⩽ 3‖Z‖`** (see the module
documentation). -/
theorem layer_chart_Ad_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ ct : ℝ, 0 < ct ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
      (Y : Finset (Tor (ellT (TT).L (TT).mT))) {W : Set (Site (SequenceAverages.N0 S))} (hWn : SupportNear S W) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
      (c : ℝ) (hc : (S.L : ℝ) ^ S.mM * (c + c) ≤ ct)
      (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q)
      (x : Site (SequenceAverages.N0 (TT))) (Z : Mat),
      ‖Ad (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart x) Z‖ ≤ 3 * ‖Z‖ ∧
      ‖Ad (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart x)⁻¹ Z‖ ≤ 3 * ‖Z‖ := by
  obtain ⟨cdl₀, Cdl₀, hcdl₀, hCdl₀, hLP⟩ := layerPair_i G hG hGc hconn R₀ P₀ hP₀
  set cdl : ℝ := min cdl₀ (1 / (8 * Cdl₀)) with hcdl
  have hcdl0 : 0 < cdl := lt_min hcdl₀ (by positivity)
  have hprod : Cdl₀ * cdl ≤ 1 / 8 := by
    have h1 : cdl ≤ 1 / (8 * Cdl₀) := min_le_right _ _
    have h2 : Cdl₀ * cdl ≤ Cdl₀ * (1 / (8 * Cdl₀)) := mul_le_mul_of_nonneg_left h1 hCdl₀.le
    have h3 : Cdl₀ * (1 / (8 * Cdl₀)) = 1 / 8 := by field_simp
    linarith only [h2, h3]
  refine ⟨cdl, hcdl0, ?_⟩
  intro S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y W hWn hYL c hc q d x Z
  have hYcube : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  have hc0 : 0 < c := by linarith only [d.hsum, d.ht, d.hn', d.hγ₀]
  obtain ⟨h1, h2, h3, h4⟩ := layer_hyps_vi (Yt := tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W)
    S n Q hn hmc hRS (fun x (hx : x ∈ centreYc S n mw hmw' hC Y ∩ latSupport S W) => ⟨Or.inl hx.1, hx.2⟩) d.hU d.ha d.hA'l d.hb
  have htc : d.t ≤ c := by linarith only [d.hsum, d.hn', d.hγ₀]
  have hnc : d.n' ≤ c := by linarith only [d.hsum, d.ht, d.hγ₀]
  have hV : restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn
        hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le))
      (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
        Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) ⁻¹'
        (centreYc S n mw hmw' hC Y ∩ latSupport S W)) (pairConfig S q) =
      supportMove (restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1)
        (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
          Q.P.m₁ Q.m₁_le (retained_base_cells
            (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) ⁻¹'
          (centreYc S n mw hmw' hC Y ∩ latSupport S W)) d.U) (fun b => d.A' b.val.1 b.val.2) := by
    funext b
    have e1 : pairConfig S q b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), ⟨b.2.1.1, b.2.2.1⟩⟩ :=
      dite_eq_left (⟨b.2.1.1, b.2.2.1⟩ : _ ∧ _)
    show pairConfig S q b.val.1 b.val.2 = _
    rw [e1, d.hq1]
    rfl
  obtain ⟨-, hall⟩ := hLP cdl Cdl₀ hcdl0 (min_le_left _ _) le_rfl hprod S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ
    (centreYc S n mw hmw' hC Y) hYcube _ (layerSupport_inter S hWn _) c c hc0 hc0 hc _ _ _ h1 h2 hV
    (fun i hi μ ν x hμν hP => (h3 i hi μ ν x hμν hP).trans (mul_le_mul_of_nonneg_right htc (sq_nonneg _)))
    (fun i hi b hb' => (h4 i hi b hb').trans hnc)
  obtain ⟨-, -, -, -, -, hAd, -⟩ := hall d.chart
  exact hAd x Z

open RetainedSmallField SequenceOperators in
/-- **Every datum of `LayerChoice` has an admissible quadruple and a small transported field** (see the
module documentation): the quadruple by `vi_quad_admissible` with `t, n', γ₀ ⩽ c`, the
field by `‖gA^T‖ ⩽ 3‖gA‖` (`layer_chart_Ad_bound`, `norm_transA_le`) and the monotonicity of the two smallness
expressions. -/
theorem layer_hall (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ (ct c5' B2' : ℝ) (m₁ : ℕ), 0 < ct ∧ 0 < c5' ∧ 0 ≤ B2' ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
      (hR2 : 2 ≤ S.R * S.L ^ S.mM) (RW : ℕ) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
      (hm1 : 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw)
      {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)]
      (ccube cE cGam cGam' γ : ℝ) (RX : ℕ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE)
      (hcE : cE ≤ ccube) (hc48 : ccube ≤ 1 / 48) (hγ : 0 < γ) (hβ0 : 0 < Q.βd) (hβ1 : Q.βd < 1)
      (hmn : S.mM + n ≤ (TT).mT + (TT).k)
      (Y : Finset (Tor (ellT (TT).L (TT).mT))) {W : Set (Site (SequenceAverages.N0 S))}
      (hWs : IsWalkSupport S n mw RW ΩD W) (hWn : SupportNear S W) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
      (c : ℝ) (hc : (S.L : ℝ) ^ S.mM * (c + c) ≤ ct)
      (hc5 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * c) ≤ c5')
      (hcG : 2 * (S.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) *
        ((S.L : ℝ) ^ (3 : ℕ) * c) + (S.L : ℝ) ^ (2 : ℕ) * c < cGam')
      (hγc : 16 * (S.L : ℝ) ^ (3 : ℕ) * c < γ)
      (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (rM g κ₁ c₁₂ Cbd : ℝ) (hCbd : 0 ≤ Cbd)
      (A : Form1 N (nn (hS S) S.mT S.k n))
      (hs1 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) ≤ a7 (hS S) rM)
      (hs2 : Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
        (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
          (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂)
      (c' : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q),
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ Q.βd)
        ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y))
        (repQuad S n mw hmw' hC q (restrictSupport S (fineSet S (centreYc S n mw hmw' hC Y)) c'.U) c'.K c'.ψ c'.p) ∧
      (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (transA S n (chartTransport S n mw hmw' hC Q hn hmc hRS
        (centreYc S n mw hmw' hC Y) c'.chart) A) ≤ a7 (hS S) rM ∧
      Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (transA S n
        (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c'.chart) A) +
        2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (transA S n
          (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c'.chart) A)) ^ (2 : ℕ)))) ≤ c₁₂ := by
  obtain ⟨ct, hct, hAdB⟩ := layer_chart_Ad_bound G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c5', B2', m₁, hc5', hB2', hAA⟩ := vi_quad_admissible G hG hGc hconn R₀ hR₀
  refine ⟨ct, c5', B2', m₁, hct, hc5', hB2', ?_⟩
  intro S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ h10 hR2 RW hsz hm1 hM hR ΩD hD hWD ccube cE cGam cGam' γ RX hcG0
    hcG1 hcG2 hcE hc48 hγ hβ0 hβ1 hmn Y W hWs hWn hYL c hc hc5 hcG hγc q rM g κ₁ c₁₂ Cbd hCbd A hs1 hs2 c'
  have htc : c'.t ≤ c := by linarith only [c'.hsum, c'.hn', c'.hγ₀]
  have hnc : c'.n' ≤ c := by linarith only [c'.hsum, c'.ht, c'.hγ₀]
  have hγ₀c : c'.γ₀ ≤ c := by linarith only [c'.hsum, c'.ht, c'.hn']
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁ := by positivity
  have hL3t : (S.L : ℝ) ^ 3 * c'.t ≤ (S.L : ℝ) ^ 3 * c := mul_le_mul_of_nonneg_left htc (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hL3t hX
  have hB : (0 : ℝ) ≤ 2 * (S.L : ℝ) ^ 2 * B2' := mul_nonneg (by positivity) hB2'
  have h2a := mul_le_mul_of_nonneg_left h1 hB
  have h2b : (S.L : ℝ) ^ 2 * c'.n' ≤ (S.L : ℝ) ^ 2 * c := mul_le_mul_of_nonneg_left hnc (by positivity)
  have h3 : 16 * (S.L : ℝ) ^ 3 * c'.γ₀ ≤ 16 * (S.L : ℝ) ^ 3 * c := mul_le_mul_of_nonneg_left hγ₀c (by positivity)
  refine ⟨hAA S n hSL hn hΩ2 h10 hR2 mw RW hmw' hsz hm1 hC hD ccube cE cGam cGam' γ Q.βd Q.βd RX hcG0 hcG1 hcG2 hcE
    hc48 hγ hβ0 le_rfl hβ1 hmn Y hYL W hWs c'.U c'.A' c'.K c'.ψ c'.p c'.t c'.n' c'.γ₀ c'.ht.le c'.hU c'.hA'l c'.skew c'.ha
    c'.hb c'.hc q (restrictSupport S (fineSet S (centreYc S n mw hmw' hC Y)) c'.U)
    (fun b => c'.A' b.val.1 b.val.2) (fun _ => rfl) (fun _ => rfl) c'.hq1 (h1.trans hc5)
    (by linarith only [h2a, h2b, hcG]) (by linarith only [h3, hγc]), ?_, ?_⟩
  all_goals
    have hT := norm_transA_le S n (fun x Z => (hAdB S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y hWn hYL c hc
      q c' x Z).1) g A
    have hx0 : 0 ≤ gFormNorm S n g (transA S n (chartTransport S n mw hmw' hC Q hn hmc hRS
      (centreYc S n mw hmw' hC Y) c'.chart) A) := norm_nonneg _
    have ha0 : (0 : ℝ) ≤ 1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd := by have := Lr_pos (hS S); positivity
  · exact (mul_le_mul_of_nonneg_left hT ha0).trans hs1
  · refine (small_mono_three (norm_nonneg _) ha0 (by have := Lr_pos (hS S); positivity)
      (by unfold Cul; positivity) (Real.exp_pos _).le hx0 hT).trans hs2

namespace LAc

/-- The constant `ct` of `layer_hall`. -/
def lct (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) : ℝ :=
  Classical.choose (layer_hall G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The constant `c5'` of `layer_hall`. -/
def vqc5 (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) : ℝ :=
  Classical.choose (Classical.choose_spec (layer_hall G hG hGc hconn R₀ hR₀ P₀ hP₀))

/-- The constant `B2'` of `layer_hall`. -/
def vqB2 (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (layer_hall G hG hGc hconn R₀ hR₀ P₀ hP₀)))

/-- The exponent `m₁` of `layer_hall`. -/
def vqm1 (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (layer_hall G hG hGc hconn R₀ hR₀ P₀ hP₀))))

end LAc

open RetainedSmallField SequenceOperators in
/-- `layer_hall` with its constants named (`LAc.lct`, `LAc.vqc5`, `LAc.vqB2`, `LAc.vqm1`). -/
theorem layer_hall_named (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    0 < LAc.lct G hG hGc hconn R₀ hR₀ P₀ hP₀ ∧ 0 < LAc.vqc5 G hG hGc hconn R₀ hR₀ P₀ hP₀ ∧ 0 ≤ LAc.vqB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
      (hR2 : 2 ≤ S.R * S.L ^ S.mM) (RW : ℕ) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
      (hm1 : 6 * S.L * (21 * S.L) * S.L ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀ ≤ S.L ^ mw)
      {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)]
      (ccube cE cGam cGam' γ : ℝ) (RX : ℕ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE)
      (hcE : cE ≤ ccube) (hc48 : ccube ≤ 1 / 48) (hγ : 0 < γ) (hβ0 : 0 < Q.βd) (hβ1 : Q.βd < 1)
      (hmn : S.mM + n ≤ (TT).mT + (TT).k)
      (Y : Finset (Tor (ellT (TT).L (TT).mT))) {W : Set (Site (SequenceAverages.N0 S))}
      (hWs : IsWalkSupport S n mw RW ΩD W) (hWn : SupportNear S W) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
      (c : ℝ) (hc : (S.L : ℝ) ^ S.mM * (c + c) ≤ LAc.lct G hG hGc hconn R₀ hR₀ P₀ hP₀)
      (hc5 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) * ((S.L : ℝ) ^ (3 : ℕ) * c) ≤ LAc.vqc5 G hG hGc hconn R₀ hR₀ P₀ hP₀)
      (hcG : 2 * (S.L : ℝ) ^ (2 : ℕ) * LAc.vqB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) *
        ((S.L : ℝ) ^ (3 : ℕ) * c) + (S.L : ℝ) ^ (2 : ℕ) * c < cGam')
      (hγc : 16 * (S.L : ℝ) ^ (3 : ℕ) * c < γ)
      (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (rM g κ₁ c₁₂ Cbd : ℝ) (hCbd : 0 ≤ Cbd)
      (A : Form1 N (nn (hS S) S.mT S.k n))
      (hs1 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) ≤ a7 (hS S) rM)
      (hs2 : Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
        (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
          (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂)
      (c' : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q),
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ Q.βd)
        ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y))
        (repQuad S n mw hmw' hC q (restrictSupport S (fineSet S (centreYc S n mw hmw' hC Y)) c'.U) c'.K c'.ψ c'.p) ∧
      (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (transA S n (chartTransport S n mw hmw' hC Q hn hmc hRS
        (centreYc S n mw hmw' hC Y) c'.chart) A) ≤ a7 (hS S) rM ∧
      Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (transA S n
        (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c'.chart) A) +
        2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (transA S n
          (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c'.chart) A)) ^ (2 : ℕ)))) ≤ c₁₂ :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (layer_hall G hG hGc hconn R₀ hR₀ P₀ hP₀))))

end RetainedUnit
end CoreLean

end
