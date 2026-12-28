module

public import CoreLean.DomainPair5
public import CoreLean.DomainPair6
public import CoreLean.RegMem1

@[expose] public section

/-! # `lem:domain-pair`(i), (ii), (v)

BALABAN_CORE.tex (`959793639893`), `lem:domain-pair`(i), (ii), (v), under the hypotheses of the lemma: `Y ⊂ X` a union
of cubes of `π_n`, `M(α₀ + α₁) ⩽ c_dp`, and `(𝐔, 𝐉)` the restriction to `Y` of a representative of
`𝔘^c_{n+1}(X; α₀, α₁)` with the real part `U` (`PairSpaceRep`). The minimal sequence of `Y` of the order `n + 1` is the
sequence localised to `Y` of `univSeq S n` (`localisedSeq_univ`), whose layers up to `n + 1` are the torus and whose unit
is `a_{n+1}` (`vectorBlockSpacing_univSeq`); the restriction satisfies the hypotheses of `lem:layer-pair`
(`rep_layer_hyps`), and (i), (ii), (v) are those of `lem:layer-pair` (`layerPair_ItoV_R`) for this sequence, with
`eq:domain-pair-bounds` from `domainPair_U0_bounds` and `domainPair_critical_bounds`. In (v) the second real part `U'`
belongs to a second representative of `𝔘^c_{n+1}(X; α₀, α₁)` of the same pair. (ii) is stated in the repaired form of
`lem:layer-pair`(ii) (`LayerPairItoVStatementR`; FINDINGS, 10 Dec 2026, 04:21 and 04:59): the gauge of the transformed
pair is `u_k = w'_B^{−1}k̄w_B = k̄e^{iμ}`, `‖μ‖_∞ ⩽ 6C_dpα₁`, for `k` with values in `G` at every site.
* `domainPair_i_ii_v`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:domain-pair`(i), (ii), (v)** (see the module documentation). -/
theorem domainPair_i_ii_v (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdp Cdp : ℝ, 0 < cdp ∧ 0 < Cdp ∧
    ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      (hn : n + 1 ≤ S.k) → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (X Y : Set (Tor (ellT S.L S.mT))), Y ⊆ X → IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdp →
    ∀ (q : PairOn (N := N) S X) (Ux : SupportedConfig S (fineSet S X) N) (A'X : XBonds S X → Mat),
      PairSpaceRep Q (n + 1) X α₀ α₁ α₀ q Ux A'X →
    let SY := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    let Ym1 := SeqDom.ef TY ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y
    let U : SupportedConfig TY Yf N := restrictSupport TY Yf (supportedConfigValue S (fineSet S X) Ux)
    let V : SupportedConfig TY Yf N := restrictSupport TY Yf (pairConfig S q)
    let A' : supportBondSet TY Yf → Mat := fun b => formValue S X A'X b.val.1 b.val.2
    -- (i)
    (Nonempty (SupportChart hG SY Q.P Q.m₁_le Y U V) ∧
      ∀ d : SupportChart hG SY Q.P Q.m₁_le Y U V,
        let U₀ : Config N (SequenceAverages.N0 S) := supportedConfigValue TY Yf d.U₀
        (∀ μ x, AnalyticAt ℂ (fun A'' : supportBondSet TY Yf → Mat =>
          ((d.criticalAt (supportMove U A'') μ x : Matˣ) : Mat)) A') ∧
        (∀ x, AnalyticAt ℂ (fun A'' : supportBondSet TY Yf → Mat =>
          ((d.transportAt (supportMove U A'') x : Matˣ) : Mat)) A') ∧
        ((∀ b, A' b ∈ G.lie) →
          (∀ b : supportBondSet TY Yf, d.critical b.val.1 b.val.2 ∈ G.carrier) ∧ ∀ x, d.transport x ∈ G.carrier) ∧
        (∀ x, ‖((d.wB x : Matˣ) : Mat) - 1‖ ≤ Cdp * α₁) ∧ Cdp * α₁ ≤ 1 / 8 ∧
        (∀ x (Z : Mat), ‖Ad (d.transport x) Z‖ ≤ 3 * ‖Z‖ ∧ ‖Ad (d.transport x)⁻¹ Z‖ ≤ 3 * ‖Z‖) ∧
        (∀ x ∈ Ym1, ∀ μ ν, sp S.L S.k (n + 1) * ‖d.field μ x‖ + sp S.L S.k (n + 1) ^ 2 *
          ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ ν x) (d.field μ (x + unit _ ν)) - d.field μ x)‖ ≤
            Cdp * α₁) ∧
        (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y)) μ ν x →
          hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2 ∧
          hs ((plaq d.critical μ ν x : Mat) - 1) ≤ (1 + Cdp * α₁) * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) ∧
        (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y)) μ →
          sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG U₀ μ x‖ ≤ α₀ ∧
          sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG d.critical μ x‖ ≤ (1 + Cdp * α₁) * α₀)) ∧
    -- (ii)
    (∀ k : Site (SequenceAverages.N0 TY) → Matˣ, (∀ x, k x ∈ G.carrier) →
      ∀ (d : SupportChart hG SY Q.P Q.m₁_le Y U V)
        (dk : SupportChart hG SY Q.P Q.m₁_le Y (supportGauge U k) (supportGauge V k)),
        let u : Site (SequenceAverages.N0 TY) → Matˣ := fun x => (dk.wB x)⁻¹ * blockConst TY k x * d.wB x
        (∀ b : supportBondSet TY Yf, dk.critical b.val.1 b.val.2 = (d.critical.gauge u) b.val.1 b.val.2) ∧
        (∀ μ x, IsInteriorBond TY Yf μ x →
          current (aC TY) hG dk.critical μ x = Ad (u x) (current (aC TY) hG d.critical μ x)) ∧
        (∀ x, dk.transport x = u x * d.transport x * (k x)⁻¹) ∧
        (∀ A : Form1 N (SequenceAverages.N0 TY), transportForm dk.transport (fun μ x => Ad (k x) (A μ x)) =
          fun μ x => Ad (u x) (transportForm d.transport A μ x)) ∧
        (∃ μk : Site (SequenceAverages.N0 TY) → Mat,
          ∀ x, μk x ∈ G.lieC ∧ ‖μk x‖ ≤ 6 * Cdp * α₁ ∧ u x = blockConst TY k x * expU (Complex.I • μk x)) ∧
        ((∀ b, V b ∈ G.carrier) → ∀ x, u x ∈ G.carrier)) ∧
    -- (v)
    (∀ (Ux' : SupportedConfig S (fineSet S X) N) (A'X' : XBonds S X → Mat),
      PairSpaceRep Q (n + 1) X α₀ α₁ α₀ q Ux' A'X' →
      let U' : SupportedConfig TY Yf N := restrictSupport TY Yf (supportedConfigValue S (fineSet S X) Ux')
      ∀ (d : SupportChart hG SY Q.P Q.m₁_le Y U V) (d' : SupportChart hG SY Q.P Q.m₁_le Y U' V),
        let v : Site (SequenceAverages.N0 TY) → Matˣ := fun x => (d'.wB x)⁻¹ * d.wB x
        (∀ b : supportBondSet TY Yf, d'.critical b.val.1 b.val.2 = (d.critical.gauge v) b.val.1 b.val.2) ∧
        (∀ μ x, IsInteriorBond TY Yf μ x →
          current (aC TY) hG d'.critical μ x = Ad (v x) (current (aC TY) hG d.critical μ x)) ∧
        (∀ x, d'.transport x = v x * d.transport x) ∧
        (∀ A : Form1 N (SequenceAverages.N0 TY),
          transportForm d'.transport A = fun μ x => Ad (v x) (transportForm d.transport A μ x)) ∧
        (∀ x, ‖((v x : Matˣ) : Mat) - 1‖ ≤ 3 * Cdp * α₁) ∧
        (∃ μv : Site (SequenceAverages.N0 TY) → Mat,
          ∀ x, μv x ∈ G.lieC ∧ ‖μv x‖ ≤ 6 * Cdp * α₁ ∧ v x = expU (Complex.I • μv x)) ∧
        ((∀ b, V b ∈ G.carrier) → ∀ x, v x ∈ G.carrier)) := by
  classical
  obtain ⟨cdl, Cdl, hcdl, hCdl, hLP⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨c5, C5, hc5, hC5, h5⟩ := domainPair_critical_bounds G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨c6, hc6, h6⟩ := domainPair_U0_bounds G hG hGc hconn R₀ hR₀ P₀ hP₀
  set Cdp : ℝ := Cdl + C5 with hCdpdef
  have hCdp : 0 < Cdp := by positivity
  set cdp : ℝ := min (min cdl c5) (min c6 (1 / (8 * Cdp))) with hcdpdef
  have k1 : cdp ≤ cdl := (min_le_left _ _).trans (min_le_left _ _)
  have k5 : cdp ≤ c5 := (min_le_left _ _).trans (min_le_right _ _)
  have k6 : cdp ≤ c6 := (min_le_right _ _).trans (min_le_left _ _)
  have k8 : cdp ≤ 1 / (8 * Cdp) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cdp, Cdp, lt_min (lt_min hcdl hc5) (lt_min hc6 (by positivity)), hCdp, ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM X Y hYX hY α₀ α₁ hα₀ hα₁ hsmall q Ux A'X hR SY TY Yf Ym1 U V A'
  obtain ⟨hUG, hA'l, hPl, hA'b, hVeq⟩ := rep_layer_hyps S Q n hn hmc h27 hYX hα₀.le hR
  have hVeq' : V = supportMove U A' := funext fun b => (hVeq b).symm
  have hΩ2 : (univSeq S n hn).Ω (n + 2) = ∅ := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
  obtain ⟨⟨hNE, hI⟩, hII, -, -, hV⟩ := hLP (univSeq S n hn) n (Q.toUniv n hn) hSL hSame hϱ hn hΩ2 h27 hmc hM
    Y hY Y (layerSupport_self (univSeq S n hn) Y) α₀ α₁ hα₀ hα₁ (hsmall.trans k1) U V A' hUG hA'l hVeq' hPl hA'b
  -- the smallness
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have hα₁c : α₁ ≤ cdp := by nlinarith only [hsmall, hM1, hα₀, hα₁]
  have hC8 : Cdp * α₁ ≤ 1 / 8 := by
    have h1 : α₁ ≤ 1 / (8 * Cdp) := hα₁c.trans k8
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hCl : Cdl * α₁ ≤ Cdp * α₁ := mul_le_mul_of_nonneg_right (by linarith only [hC5]) hα₁.le
  have hC5l : C5 * α₁ ≤ Cdp * α₁ := mul_le_mul_of_nonneg_right (by linarith only [hCdl]) hα₁.le
  refine ⟨⟨hNE, fun d => ?_⟩, fun kk hk d dk => ?_, fun Ux' A'X' hR' => ?_⟩
  · obtain ⟨hA1, hA2, hreal, hw, -, hAd, hfield, -, -⟩ := hI d
    obtain ⟨hU0P, hU0J⟩ := h6 S n Q hSL hSame hϱ hn h27 hmc hM X Y hYX hY α₀ α₁ hα₀ hα₁ (hsmall.trans k6) q Ux A'X
      hR d
    obtain ⟨hUYP, hUYJ⟩ := h5 S n Q hSL hSame hϱ hn h27 hmc hM X Y hYX hY α₀ α₁ hα₀ hα₁ (hsmall.trans k5) q Ux A'X
      hR d
    refine ⟨hA1, hA2, hreal, fun x => (hw x).trans hCl, hC8, hAd, fun x hx μ ν => ?_, fun μ ν x hμν hP => ?_,
      fun μ x hx => ?_⟩
    · have h1 := hfield x ⟨hx, tildeNeg_subset S (gridSide_pos S S.mM n)
        (by have := S.Lpos; positivity : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)))
        (ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)) Y hx⟩ μ ν
      rw [vectorBlockSpacing_univSeq S n hn x] at h1
      exact h1.trans hCl
    · refine ⟨hU0P μ ν x hμν hP, (hUYP μ ν x hμν hP).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by linarith only [hC5l]) (by positivity)
    · refine ⟨hU0J μ x hx, (hUYJ μ x hx).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by linarith only [hC5l]) hα₀.le
  · obtain ⟨e1, e2, e3, e4, ⟨μk, hμk⟩, e6⟩ := hII kk hk d dk
    have h6' : 6 * Cdl * α₁ ≤ 6 * Cdp * α₁ := by linarith only [hCl]
    exact ⟨e1, e2, e3, e4, ⟨μk, fun x => ⟨(hμk x).1, (hμk x).2.1.trans h6', (hμk x).2.2⟩⟩, e6⟩
  · intro U' d d'
    obtain ⟨hUG', hA'l', hPl', hA'b', hVeq2⟩ := rep_layer_hyps S Q n hn hmc h27 hYX hα₀.le hR'
    have hVeq2' : V = supportMove U' (fun b => formValue S X A'X' b.val.1 b.val.2) :=
      funext fun b => (hVeq2 b).symm
    obtain ⟨e1, e2, e3, e4, e5, ⟨μv, hμv⟩, e7⟩ := hV U' (fun b => formValue S X A'X' b.val.1 b.val.2) hUG' hA'l'
      hVeq2' hPl' hA'b' d d'
    have h3 : 3 * Cdl * α₁ ≤ 3 * Cdp * α₁ := by linarith only [hCl]
    have h6' : 6 * Cdl * α₁ ≤ 6 * Cdp * α₁ := by linarith only [hCl]
    exact ⟨e1, e2, e3, e4, fun x => (e5 x).trans h3,
      ⟨μv, fun x => ⟨(hμv x).1, (hμv x).2.1.trans h6', (hμv x).2.2⟩⟩, e7⟩

end RetainedSmallField
end CoreLean

end
