module

public import CoreLean.FieldPairMem
public import CoreLean.CoverOrbit
public import CoreLean.CoverCount

@[expose] public section

/-! # The small domains in the polarisations of the two tori

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The sums": "The pairs of `U_j(e^{iB})` and of
`U'_j(e^{iB ∘ p})` on the domains lie in the sets `𝔘^c_j`, … and so does the pull-back of the first, a transform of the
second by a gauge transformation with values in `G`. By Definition `def:regular-terms`(ii), the last step, and
`eq:small-domain-agreement`, `Φ'(B) − Φ'_l(B) = N⁴(Φ(B) − Φ_l(B))` for real `B`".

The sums over the small domains (`polPhiSm`, small relative to `ℓ_𝕋` on both tori) of the terms of the families at the
configurations `E(B) = e^{ia₀𝓗(B)}` and `E'(B ∘ p)` of the charts satisfy, for real data `B` near `0`,
`Φ'_s(B ∘ p) = DΦ_s(B)` with `D` the number of the deck translations (`cover_small_terms`):
* `E'(B ∘ p) = (E(B) ∘ p)^w` with `w` with values in `G` (`cover_orbit`), and the pair of `E(B) ∘ p` on a set `X'` is a
  pair `(e^{ia₀𝐀}, J(e^{ia₀𝐀}))|_{X'}` (`pullC_expMul`), in `𝔘^c_j(X'; α₀, α₁)` (`field_pair_mem`), so the terms at
  the two pairs agree (`currentPair_gauge`, `OldFamily.gauge_inv`);
* the pair of `E(B) ∘ p` is the pull-back of the pair of `E(B)` on `p(X')` (`currentPair_pull`), which lies in
  `𝔘^c_j(p(X'); α₀, α₁)` (`field_pair_mem`), so the agreement on the small domains applies;
* the sum over the small domains of `𝕋'` of a function of the images is `D` times the sum on `𝕋`
  (`sum_small_cover`).
* `polPhiSm`, `liftData`, `pullC_expMul`, `cover_small_terms`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Cover

open Lattices DomainGrid SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- The sum of the terms over the domains small relative to `ℓ`. -/
def polPhiSm (S : SeqDom) {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} (c : ZoneChart S Q univ j hj)
    (E : TermFamily (N := N) S) (ℓ : ℝ) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : ℂ :=
  ∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (SmallIn (ellT S.L S.mT) ℓ),
    nearTerm c E X (levelPoint S j y) B

/-- The pulled-back data `B ∘ p`. -/
def liftData {S S' : SeqDom} {d : ℕ} {hG : G.LieInput} (Q : PairSetting hG S) (Q' : PairSetting hG S') {j : ℕ}
    (hj : j ≤ S.k) (hj' : j ≤ S'.k) (hc : IsCover S S' d) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    LBond (zoneT S' Q' univ j hj') → G.lieCSubmodule hG :=
  fun c'' => B (coverBond Q Q' hj hj' hc c'')

omit [NeZero N] in
/-- **The pull-back of `e^{ia₀𝐀}` is `e^{ia₀(𝐀 ∘ p)}`.** -/
lemma pullC_expMul {n n' : ℕ} (hd : n ∣ n') (a : ℂ) (A : Form1 N n) :
    pullC hd (expMul a A (fun _ _ => 1)) = expMul a (pullF1 hd A) (fun _ _ => 1) := rfl

/-- **`Φ'_s(B ∘ p) = DΦ_s(B)` for real data `B` near `0`** (see the module documentation). -/
theorem cover_small_terms (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (S' : SeqDom) (Q' : PairSetting hG S'), S'.L = R₀.L → Q'.P.SameNumbers P₀ → Q'.P.ϱ ≤ Q'.layer.ϱb →
      2 * (27 + S'.L) * S'.L ^ Q'.mc ≤ S'.L ^ S'.mM →
    ∀ {d : ℕ} (hc : IsCover S S' d) {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (hj' : j ≤ S'.k)
      (c : ZoneChart S Q univ j hj) (c' : ZoneChart S' Q' univ j hj') {α₀ α₁ E₀ κ E₀' κ' : ℝ},
      0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      ∀ (F : OldFamily Q j α₀ α₁ E₀ κ) (F' : OldFamily Q' j α₀ α₁ E₀' κ'),
      gridSide S (S.L ^ S.mM) j < ellT S.L S.mT / 2 →
      (∀ X' : Set (Tor (ellT S'.L S'.mT)), IsLocDomain S' j X' → SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT) X' →
        IsLocDomain S j (torCovT (coverMul hc) '' X') ∧
        ∀ z' ∈ S'.TL j ∩ X', ∀ q ∈ F.dom.set (torCovT (coverMul hc) '' X'),
          pullPair hc X' q ∈ F'.dom.set X' →
          F'.E X' (pullPair hc X' q) z' = F.E (torCovT (coverMul hc) '' X') q (torCovT (coverMul hc) z')) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ε →
      polPhiSm S' c' F'.E (ellT S.L S.mT) (liftData Q Q' hj hj' hc B) =
        ((Finset.univ.filter fun y' : Site (nn (hS S') S'.mT S'.k j) =>
          criticalRegularPeriodReduction (coverDvd hc j) y' = 0).card : ℂ) * polPhiSm S c F.E (ellT S.L S.mT) B := by
  classical
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hFPM⟩ := field_pair_mem_dom G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃, hr₃, hOrb⟩ := cover_orbit G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨a₆, ha₆, ?_⟩
  intro S Q hSL hSame hϱ hM S' Q' hSL' hSame' hϱ' hM' d hc j hj1 hj hj' c c' α₀ α₁ E₀ κ E₀' κ' hα₀ hα₁ hα₀a hα₁a
    F F' hss hagree
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  have hr' : 0 < Q'.P.C_d * cubeEps S' Q' := by
    have := Q'.P.one_le_C_d; have := Q'.P.C_d'_pos; have := Q'.P.aV1'_pos; unfold cubeEps; positivity
  set K := max (xNormK S j) (xNormK S' j) with hKd
  have hK0 : 0 ≤ K := le_max_of_le_left (le_max_of_le_left (Lattices.sp_pos (k := S.k) S.Lpos j).le)
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = c₁₅ * min α₀ α₁ / (K + 1) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact div_pos (mul_pos hc₁₅ (lt_min hα₀ hα₁)) (by linarith only [hK0])
  obtain ⟨δH, hδH, hH⟩ := Metric.continuousAt_iff.1
    (zoneHK_analyticAt c (B := 0) (by rw [norm_zero]; exact hr)).continuousAt η hη
  refine ⟨min (min r₃ (Q.P.C_d * cubeEps S Q)) (min (Q'.P.C_d * cubeEps S' Q') δH),
    lt_min (lt_min hr₃ hr) (lt_min hr' hδH), ?_⟩
  intro B hBl hBn
  have h₁ : ‖B‖ < r₃ := hBn.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : ‖B‖ < Q.P.C_d * cubeEps S Q := hBn.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : ‖B‖ < Q'.P.C_d * cubeEps S' Q' := hBn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : ‖B‖ < δH := hBn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set A := zoneHK c B with hA
  have hsmall : K * ‖A‖ ≤ c₁₅ * min α₀ α₁ := by
    have h := hH (show dist B 0 < δH by rw [dist_zero_right]; exact h₄)
    rw [zoneHK_zero c, dist_zero_right] at h
    have e : c₁₅ * min α₀ α₁ = (K + 1) * η := by rw [hηd]; field_simp
    rw [e]
    nlinarith only [h, hK0, norm_nonneg A]
  have hβ0 : 0 ≤ Q.βd := Q.βd_pos.le
  have hβ1 : Q.βd ≤ 1 := Q.βd_lt_one.le
  have hβ0' : 0 ≤ Q'.βd := Q'.βd_pos.le
  have hβ1' : Q'.βd ≤ 1 := Q'.βd_lt_one.le
  -- the pairs of `E(B)` on `𝕋`
  have hE : zoneE (S := S) c (dataL hG _ B) = expMul (aC S) (liftForm hG A) (fun _ _ => 1) := zoneE_eq c h₂
  have hm1 : ∀ X, IsLocDomain S j X → currentPair S hG X (zoneE (S := S) c (dataL hG _ B)) ∈ F.dom.set X := fun X hX => by
    rw [hE]
    refine hFPM S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀a hα₁a F.dom X A (fieldBounds_of_xNormF S ?_) |>.2 hX
    refine (xNormF_le_norm S X j hβ0 hβ1 _).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_liftForm_le S hG A)
      ((Lattices.sp_pos (k := S.k) S.Lpos j).le.trans (le_max_left _ _))).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans hsmall
  -- the pairs of `E(B) ∘ p` on `𝕋'`
  set red := criticalRegularPeriodReduction (coverDvd hc 0) with hred
  let A' : Fin 4 → Site (SequenceAverages.N0 S') → G.lieCSubmodule hG := fun μ x => A μ (red x)
  have haC : aC S' = aC S := by unfold aC a0; rw [hc.hL, hc.hk]
  have hpull : pullC (coverDvd hc 0) (zoneE (S := S) c (dataL hG _ B)) =
      expMul (aC S') (liftForm hG A') (fun _ _ => 1) := by
    rw [hE, pullC_expMul, haC]; rfl
  have hA'n : ‖A'‖ ≤ ‖A‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => (norm_le_pi_norm (A μ) (red x)).trans (norm_le_pi_norm A μ)
  have hm2 : ∀ X', IsLocDomain S' j X' → currentPair S' hG X' (pullC (coverDvd hc 0) (zoneE (S := S) c (dataL hG _ B))) ∈
      F'.dom.set X' := fun X' hX' => by
    rw [hpull]
    refine hFPM S' Q' hSL' hSame' hϱ' hM' hj' hα₀.le hα₁.le hα₀a hα₁a F'.dom X' A' (fieldBounds_of_xNormF S' ?_) |>.2 hX'
    refine (xNormF_le_norm S' X' j hβ0' hβ1' _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((norm_liftForm_le S' hG A').trans hA'n)
      ((Lattices.sp_pos (k := S'.k) S'.Lpos j).le.trans (le_max_left _ _))).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans hsmall
  -- the orbit
  obtain ⟨w, hwG, hw⟩ := hOrb S Q hSL hSame hϱ hM S' Q' hSL' hSame' hϱ' hM' hc hj1 hj hj' c c' (dataL hG _ B) hBl
    (by rw [norm_dataL]; exact h₁.le) (by rw [norm_dataL]; exact h₂) (by rw [norm_dataL]; exact h₃)
  -- the terms on the small domains
  have hterm : ∀ y' : Site (nn (hS S') S'.mT S'.k j), ∀ X' ∈ (polDomains S' hj' (levelPoint S' j y')).filter
      (SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT)), nearTerm c' F'.E X' (levelPoint S' j y') (liftData Q Q' hj hj' hc B) =
        F.E (torCovT (coverMul hc) '' X') (currentPair S hG (torCovT (coverMul hc) '' X')
          (zoneE (S := S) c (dataL hG _ B))) (torCovT (coverMul hc) (levelPoint S' j y')) := by
    intro y' X' hX'
    rw [Finset.mem_filter, mem_polDomains] at hX'
    obtain ⟨⟨hXl, hyX⟩, hsm⟩ := hX'
    obtain ⟨hXi, hag⟩ := hagree X' hXl hsm
    have hr : _ ∧ _ := currentPair_real hG X' (S := S') (U := pullC (coverDvd hc 0) (zoneE (S := S) c (dataL hG _ B))) fun μ x => by
      show (zoneE (S := S) c (dataL hG _ B) : Config N (SequenceAverages.N0 S)) μ (red x) ∈ G.carrier
      rw [hE]
      exact expMul_mem_carrier' (fun _ _ => G.carrier.one_mem) (fun μ x => zoneHK_mem_lie c h₂ hBl μ x) μ _
    have hz : levelPoint S' j y' ∈ S'.TL j ∩ X' := ⟨levelPoint_mem_lattice S' hj' y', hyX⟩
    show F'.E X' (currentPair S' hG X' (zoneE (S := S') c' (dataL hG _ (liftData Q Q' hj hj' hc B))))
      (levelPoint S' j y') = _
    have e1 : (zoneE (S := S') c' (dataL hG _ (liftData Q Q' hj hj' hc B)) : Config N (SequenceAverages.N0 S')) =
        (pullC (coverDvd hc 0) (zoneE (S := S) c (dataL hG _ B))).gauge w := hw
    rw [e1, ← currentPair_gauge S' hG X' _ w fun x => hComplex (hwG x),
      F'.gauge_inv X' hXl _ hz _ (hm2 X' hXl) hr.1 hr.2 w hwG, currentPair_pull hc hG X']
    refine hag _ hz _ (hm1 _ hXi) ?_
    rw [← currentPair_pull hc hG X']
    exact hm2 X' hXl
  unfold polPhiSm
  rw [Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun X' hX' => hterm y' X' hX']
  exact sum_small_cover hc hj hj' hss (fun X' h1 h2 => (hagree X' h1 h2).1)
    (fun X z => F.E X (currentPair S hG X (zoneE (S := S) c (dataL hG _ B))) z)

end Cover
end CoreLean

end
