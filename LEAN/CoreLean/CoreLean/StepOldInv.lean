module

public import CoreLean.MinSums12
public import CoreLean.PolarisationChart
public import CoreLean.CloseTransports
public import CoreLean.GroupMeanII
public import CoreLean.WilsonLoop.Core.LevelRegularFamily

@[expose] public section

/-! # The invariance of the sums of the old regular terms under the isometries of the torus

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The covariance". Let `U` be minimal at the scale `n + 1` on the torus
for the data `e^{iB}`, and `U_n` minimal at the scale `n` for the data `e^{iβ}M^n(U)`, with `B`, `β` small and `𝔤`-valued.
For an isometry `r` which maps `T^{(n+1)}` onto itself and `1 ≤ j ≤ n`, the sums `Σ_{z ∈ T^{(j)}}𝐄^{(j)}(·, z)` take the same
values at `rU` and `U`, and at `rU_n` and `U_n` (`old_sums_iso`).

For `U` this is `lem:minimal-sums`(iii). By `lem:minimal-sums`(ii), `M^n(U) = (e^{iB_n})^w`; so `Û_n = U_n^{w⁻¹}` is minimal for
`e^{iAd_{w⁻¹}β}e^{iB_n} = e^{iB̂}` with `B̂` small and `𝔤`-valued, and `lem:minimal-sums`(iii) applies to `Û_n`. The pairs of
`Û_n` and `rÛ_n` lie in the spaces, where the terms are gauge invariant.

The same representation gives the first step of part (iv), "Reality": if `𝗌_j(B) - 𝗌_j(0)` is real for the real `B` near `0`
(`RealSums`), it is real on the ball of `lem:minimal-sums`(iv), where the sums at `U_n` and `U` are values of `𝗌_j`; so their
difference is real. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The product of two exponentials** of small elements of `𝔤`. -/
theorem exists_lie_mul (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ c : ℝ, 0 < c ∧ ∀ X Y : Mat, X ∈ G.lie → Y ∈ G.lie → ‖X‖ ≤ c → ‖Y‖ ≤ c →
      ∃ Z ∈ G.lie, expU (Complex.I • X) * expU (Complex.I • Y) = expU (Complex.I • Z) ∧ ‖Z‖ ≤ 9 * (‖X‖ + ‖Y‖) := by
  obtain ⟨c, hc, h⟩ := GroupMean.psi_mem_lie G hGc
  have hl : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  refine ⟨min c (1 / 32), lt_min hc (by norm_num), fun X Y hX hY hXc hYc => ?_⟩
  have hX' := hXc.trans (min_le_right _ _)
  have hY' := hYc.trans (min_le_right _ _)
  have h1 := h X (-Y) hX (G.neg_mem_lie hY) (hXc.trans (min_le_left _ _)) (by rw [norm_neg]; exact hYc.trans (min_le_left _ _))
  rw [neg_neg] at h1
  refine ⟨_, h1, LatticeKappa.expU_mul_expU (by linarith only [hX', hY', hl]), (LatticeKappa.norm_psi_le' hX' hY').trans ?_⟩
  have h2 : ‖X‖ * ‖Y‖ ≤ ‖X‖ * (1 / 32) := mul_le_mul_of_nonneg_left hY' (norm_nonneg _)
  linarith only [h2, norm_nonneg X, norm_nonneg Y]

/-- **The sums of a family at the minimal configurations of the torus are real up to their value at the trivial data**, for
small real data: the hypothesis and the conclusion of `thm:small-field-step`(iv), with the function
`𝗌_j(B) = Σ_{z ∈ T^{(j)}}𝐄(U, z)` of `lem:minimal-sums` at a minimal configuration `U` for `e^{iB}`. -/
def RealSums {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (aV0 : ℝ) (j : ℕ) (hj : j ≤ S.k) (E : TermFamily (N := N) S) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ B : LBond (fullSeq S j hj) → Mat, (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
    ∀ U U₁ : Config N (SequenceAverages.N0 S), MinimalField (fullSeq S j hj) hG aV0 (fun c => expU (Complex.I • B c)) U →
      MinimalField (fullSeq S j hj) hG aV0 (fun _ => 1) U₁ →
      (∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E U z -
        ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E U₁ z).im = 0

/-- **The sums of the old regular terms are invariant**, and their differences real (see the module documentation). -/
theorem old_sums_iso (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₀ ρ₀ : ℝ, 0 < a₆ ∧ 0 < c₀ ∧ 0 < ρ₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ c₀ * min α₀ α₁ → ρ ≤ ρ₀ → ρ ≤ c₀ * (Q.P.C_d * cubeEps S Q) →
    ∀ B : LBond (fullSeq S (n + 1) hn) → Mat, (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ρ) →
    ∀ U : Config N (SequenceAverages.N0 S), MinimalField (fullSeq S (n + 1) hn) hG Q.P.aV0 (fun c => expU (Complex.I • B c)) U →
    ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 S)), S.ef t ∈ S.TL (n + 1) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ {E₀ κ : ℝ} (F : OldFamily Q j α₀ α₁ E₀ κ),
        ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E (P.config t U) z =
          ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E U z) ∧
      ∀ β : LBond (fullSeq S n (Nat.le_of_succ_le hn)) → Mat, (∀ c, β c ∈ G.lie) → (∀ c, ‖β c‖ ≤ ρ) →
      ∀ Un : Config N (SequenceAverages.N0 S), MinimalField (fullSeq S n (Nat.le_of_succ_le hn)) hG Q.P.aV0
          (fun c => expU (Complex.I • β c) * layerData (fullSeq S n (Nat.le_of_succ_le hn)) U c) Un →
        ∀ j, 1 ≤ j → ∀ hjn : j ≤ n, ∀ {E₀ κ : ℝ} (F : OldFamily Q j α₀ α₁ E₀ κ),
          ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E (P.config t Un) z =
            ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E Un z ∧
          (RealSums hG S Q.P.aV0 j (hjn.trans (Nat.le_of_succ_le hn)) F.E →
            (∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E Un z -
              ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E U z).im = 0) := by
  classical
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨a₆, κs, K, κ', ρ', ρr, ha₆, hκs, hK, hκ', hρ', hρr, H⟩ := minimal_sums_complete G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cm, hcm, hMul⟩ := exists_lie_mul G hGc
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 9 * (1 + K) := ⟨_, rfl⟩
  have hA9 : 9 ≤ A := by rw [hA]; linarith only [hK]
  have hA0 : 0 < A := by linarith only [hA9]
  have hK1 : 0 < K + 1 := by linarith only [hK]
  obtain ⟨c₀, hc₀, hc1, hc2⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ 2 * A * c₀ ≤ κ' ∧ 2 * A * (K + 1) * c₀ ≤ min κs 1 := by
    have h1 : 0 < min κs 1 := lt_min hκs one_pos
    refine ⟨min (κ' / (2 * A)) (min κs 1 / (2 * A * (K + 1))), by positivity, ?_, ?_⟩
    · exact (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
    · exact (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  obtain ⟨ρ₀, hρ₀, hr1, hr2, hr3⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ 2 * A * ρ₀ ≤ ρ' ∧ 2 * A * ρ₀ ≤ ρr ∧ 2 * A * ρ₀ ≤ cm := by
    refine ⟨min (ρ' / (2 * A)) (min (ρr / (2 * A)) (cm / (2 * A))), by positivity, ?_, ?_, ?_⟩
    · exact (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
    · exact (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a₆, c₀, ρ₀, ha₆, hc₀, hρ₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn α₀ α₁ hα₀ hα₁ hα₀a hα₁a ρ hρ hρ1 hρ2 hρ3 B hB hBn U hU P t ht
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hm0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hr0 : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  -- the smallness of `Aρ`
  have hs1 : A * ρ < κ' * min α₀ α₁ := by
    have h1 : 2 * (A * ρ) ≤ κ' * min α₀ α₁ := by
      calc 2 * (A * ρ) = 2 * A * ρ := by ring
        _ ≤ 2 * A * (c₀ * min α₀ α₁) := mul_le_mul_of_nonneg_left hρ1 (by positivity)
        _ = 2 * A * c₀ * min α₀ α₁ := by ring
        _ ≤ κ' * min α₀ α₁ := mul_le_mul_of_nonneg_right hc1 hm0.le
    linarith only [h1, mul_pos hκ' hm0]
  have hs' : ∀ x : ℝ, 0 < x → 2 * A * ρ₀ ≤ x → A * ρ < x := fun x hx h => by
    have h1 : 2 * A * ρ ≤ 2 * A * ρ₀ := mul_le_mul_of_nonneg_left hρ2 (by positivity)
    linarith only [h1, h, hx]
  have hs4 : A * ρ < Q.P.C_d * cubeEps S Q / (K + 1) := by
    rw [lt_div_iff₀ hK1]
    have h1 : 2 * (A * ρ * (K + 1)) ≤ Q.P.C_d * cubeEps S Q := by
      calc 2 * (A * ρ * (K + 1)) = 2 * A * (K + 1) * ρ := by ring
        _ ≤ 2 * A * (K + 1) * (c₀ * (Q.P.C_d * cubeEps S Q)) := mul_le_mul_of_nonneg_left hρ3 (by positivity)
        _ = 2 * A * (K + 1) * c₀ * (Q.P.C_d * cubeEps S Q) := by ring
        _ ≤ 1 * (Q.P.C_d * cubeEps S Q) := mul_le_mul_of_nonneg_right (hc2.trans (min_le_right _ _)) hr0.le
        _ = Q.P.C_d * cubeEps S Q := one_mul _
    linarith only [h1, hr0]
  have hs6 : K * (A * ρ) < min (κs * min α₀ α₁) (Q.P.C_d * cubeEps S Q) := by
    have hAρ : 0 ≤ A * ρ := by positivity
    refine lt_min ?_ ?_
    · have h1 : 2 * (A * ρ * (K + 1)) ≤ κs * min α₀ α₁ := by
        calc 2 * (A * ρ * (K + 1)) = 2 * A * (K + 1) * ρ := by ring
          _ ≤ 2 * A * (K + 1) * (c₀ * min α₀ α₁) := mul_le_mul_of_nonneg_left hρ1 (by positivity)
          _ = 2 * A * (K + 1) * c₀ * min α₀ α₁ := by ring
          _ ≤ κs * min α₀ α₁ := mul_le_mul_of_nonneg_right (hc2.trans (min_le_left _ _)) hm0.le
      linarith only [h1, hAρ, mul_nonneg hAρ hK, mul_pos hκs hm0]
    · have h1 := (lt_div_iff₀ hK1).1 hs4
      linarith only [h1, hAρ]
  have hs5 : A * ρ < Q.P.C_d * cubeEps S Q := hs4.trans_le (div_le_self hr0.le (by linarith only [hK]))
  have hsm : A * ρ < min (min (κ' * min α₀ α₁) ρ') (Q.P.C_d * cubeEps S Q / (K + 1)) :=
    lt_min (lt_min hs1 (hs' _ hρ' hr1)) hs4
  have hρA : ρ ≤ A * ρ := le_mul_of_one_le_left hρ (by linarith only [hA9])
  -- the data on the bonds of the minimal sequences
  have hdat : ∀ {m : ℕ} (hm : m ≤ S.k) (β : LBond (fullSeq S m hm) → Mat), (∀ c, β c ∈ G.lie) → ∀ s : ℝ, 0 ≤ s → (∀ c, ‖β c‖ ≤ s) →
      ∃ β' : LBond (zoneT S Q univ m hm) → G.lieCSubmodule hG, (∀ cb, (β' cb : Mat) ∈ G.lie) ∧ ‖β'‖ ≤ s ∧
        (fun c' => expU (Complex.I • dataL hG _ β' ((zoneFullBond S Q hm).symm c'))) = fun c' => expU (Complex.I • β c') := by
    intro m hm β hβ s hs hβs
    refine ⟨fun cb => ⟨β (zoneFullBond S Q hm cb), GaugeGroup.lie_subset_lieC (hβ _)⟩, fun cb => hβ _,
      (pi_norm_le_iff_of_nonneg hs).2 fun cb => hβs _, funext fun c' => ?_⟩
    rw [dataL_apply]
    show expU (Complex.I • β (zoneFullBond S Q hm ((zoneFullBond S Q hm).symm c'))) = _
    rw [Equiv.apply_symm_apply]
  have hchart : ∀ {m : ℕ} (_ : 1 ≤ m) (hm : m ≤ S.k), Nonempty (ZoneChart S Q univ m hm) := fun h1 hm =>
    zone_chart_univ hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM h1 hm
  obtain ⟨cm₁⟩ := hchart (Nat.succ_pos n) hn
  obtain ⟨B₁, hB₁, hB₁n, hB₁e⟩ := hdat hn B hB ρ hρ hBn
  have hU' := hU
  rw [← hB₁e] at hU'
  have hB₁s := (hB₁n.trans hρA).trans_lt hsm
  refine ⟨fun j hj1 hjn {E₀ κ} F => ?_, fun β hβ hβn Un hUn j hj1 hjn {E₀ κ} F => ?_⟩
  · obtain ⟨c⟩ := hchart hj1 (hjn.trans hnk)
    exact ((H S Q hSL hSame hϱ hM hβd hj1 (hjn.trans hnk) c hα₀ hα₁ hα₀a hα₁a).2.2 (Nat.le_succ_of_le hjn) hn cm₁ B₁ hB₁
      hB₁s U hU').2 ⟨P, t, ht⟩ F
  have hn1 : 1 ≤ n := hj1.trans hjn
  obtain ⟨cn⟩ := hchart hn1 hnk
  obtain ⟨c⟩ := hchart hj1 (hjn.trans hnk)
  have Hn := H S Q hSL hSame hϱ hM hβd hn1 hnk cn hα₀ hα₁ hα₀a hα₁a
  -- the averages `M^n(U) = (e^{iB_n})^w`
  obtain ⟨⟨⟨w, hw, hUw⟩, Bn, hBnl, hBnn, hBne, -, -, -⟩, -⟩ := Hn.2.2 (Nat.le_succ n) hn cm₁ B₁ hB₁ hB₁s U hU'
  have hBnρ : ∀ cb, ‖(Bn cb : Mat)‖ ≤ K * ρ := fun cb =>
    (norm_le_pi_norm Bn cb).trans (hBnn.trans (mul_le_mul_of_nonneg_left hB₁n hK))
  have hLU : ∀ c' : LBond (fullSeq S n hnk), layerData (fullSeq S n hnk) U c' =
      w (crd S 0 c'.val.2.1) * expU (Complex.I • (Bn ((zoneFullBond S Q hnk).symm c') : Mat)) *
        (w (crd S 0 (S.bend c'.scale c'.val.2.1 c'.val.2.2)))⁻¹ := fun c' => by
    obtain ⟨cb, rfl⟩ := (zoneFullBond S Q hnk).surjective c'
    rw [Equiv.symm_apply_apply, ← hBne cb]
    have h1 : layerData (fullSeq S n hnk) U (zoneFullBond S Q hnk cb) = layerData (zoneT S Q univ n hnk) U cb := rfl
    have h2 : layerData (zoneT S Q univ n hnk) U cb =
        gaugeLayerData (zoneT S Q univ n hnk) (layerData (zoneT S Q univ n hnk) (zoneE (S := S) cm₁ (dataL hG _ B₁))) w cb :=
      (congrArg (fun W : Config N (SequenceAverages.N0 S) => layerData (zoneT S Q univ n hnk) W cb) hUw).trans
        (congrFun (layerData_gauge (zoneT S Q univ n hnk) (zoneE (S := S) cm₁ (dataL hG _ B₁)) w) cb)
    exact h1.trans h2
  -- the data of `Û_n = U_n^{w⁻¹}`
  have hcA : ∀ x : ℝ, x ≤ A * ρ → x ≤ cm := fun x hx => hx.trans (hs' _ hcm hr3).le
  have hKρ : K * ρ ≤ A * ρ := mul_le_mul_of_nonneg_right (by rw [hA]; linarith only [hK]) hρ
  have hZ : ∀ c' : LBond (fullSeq S n hnk), ∃ Z ∈ G.lie,
      (w (crd S 0 c'.val.2.1))⁻¹ * (expU (Complex.I • β c') * layerData (fullSeq S n hnk) U c') *
        ((w (crd S 0 (S.bend c'.scale c'.val.2.1 c'.val.2.2)))⁻¹)⁻¹ = expU (Complex.I • Z) ∧ ‖Z‖ ≤ A * ρ := fun c' => by
    have hu := G.carrier.inv_mem (hw (crd S 0 c'.val.2.1))
    have hXn : ‖Ad (w (crd S 0 c'.val.2.1))⁻¹ (β c')‖ ≤ ρ := by
      rw [SmallPlaquettes.norm_Ad_unitary G hu]; exact hβn c'
    obtain ⟨Z, hZl, hZe, hZn⟩ := hMul (Ad (w (crd S 0 c'.val.2.1))⁻¹ (β c')) (Bn ((zoneFullBond S Q hnk).symm c') : Mat)
      (GaugeGroup.Ad_mem_lie hu (hβ c')) (hBnl _) (hcA _ (hXn.trans hρA)) (hcA _ ((hBnρ _).trans hKρ))
    refine ⟨Z, hZl, ?_, hZn.trans ?_⟩
    · rw [← hZe, hLU c', ← Ad_smul, RelativeAverage.expU_Ad]
      group
    · rw [hA]
      calc 9 * (‖Ad (w (crd S 0 c'.val.2.1))⁻¹ (β c')‖ + ‖(Bn ((zoneFullBond S Q hnk).symm c') : Mat)‖) ≤ 9 * (ρ + K * ρ) :=
            mul_le_mul_of_nonneg_left (add_le_add hXn (hBnρ _)) (by norm_num)
        _ = 9 * (1 + K) * ρ := by ring
  choose Z hZl hZe hZn using hZ
  have hw' : ∀ x, (w x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (hw x)
  have hUh : MinimalField (fullSeq S n hnk) hG Q.P.aV0 (fun c' => expU (Complex.I • Z c')) (Un.gauge fun x => (w x)⁻¹) := by
    have h := MinimalField.gauge hUn hComplex (fun x => (w x)⁻¹) hw'
    have e : gaugeLayerData (fullSeq S n hnk) (fun c => expU (Complex.I • β c) * layerData (fullSeq S n hnk) U c) (fun x => (w x)⁻¹) =
        fun c' => expU (Complex.I • Z c') := funext fun c' => hZe c'
    rwa [e] at h
  obtain ⟨Bh, hBhl, hBhn, hBhe⟩ := hdat hnk Z hZl (A * ρ) (by positivity) hZn
  rw [← hBhe] at hUh
  have hUhG : ∀ μ x, (Un.gauge fun x => (w x)⁻¹) μ x ∈ G.carrier := hUh.1.1
  have htn : S.ef t ∈ S.TL n := SignedPerm.TL_anti S (Nat.le_succ n) ht
  obtain ⟨⟨ϱ, hϱe, hϱ0, -, hmin, -, hF⟩, -, HJ⟩ := H S Q hSL hSame hϱ hM hβd hj1 (hjn.trans hnk) c hα₀ hα₁ hα₀a hα₁a
  have Hj := HJ hjn hnk cn
  have h1 := Hj Bh hBhl (hBhn.trans_lt hsm) _ hUh
  obtain ⟨-, B₂, hB₂, hB₂n, -, -, hpU, hB₂s⟩ := h1.1
  -- the pairs of `rÛ_n`
  have h2 := (Hn.2.1 Bh hBhl (hBhn.trans_lt (lt_min (hs' _ hρr hr2) hs5)) ⟨P, t, htn⟩).1 _ hUh
  have hRl : ∀ cb, (isoData P (zoneT S Q univ n hnk) (zone_isoData S Q hnk P htn) Bh cb : Mat) ∈ G.lie := fun cb' => by
    obtain ⟨cb, rfl⟩ := (P.lbEquiv (zoneT S Q univ n hnk) (zone_isoData S Q hnk P htn)).surjective cb'
    have e := isoData_lbImg P (zoneT S Q univ n hnk) (zone_isoData S Q hnk P htn) Bh cb
    show ((isoData P (zoneT S Q univ n hnk) (zone_isoData S Q hnk P htn) Bh
      (P.lbImg (zoneT S Q univ n hnk) (zone_isoData S Q hnk P htn) cb) : G.lieCSubmodule hG) : Mat) ∈ G.lie
    rw [e]
    unfold lbSign
    split_ifs
    · rw [Submodule.coe_smul, neg_one_smul]; exact G.neg_mem_lie (hBhl cb)
    · rw [Submodule.coe_smul, one_smul]; exact hBhl cb
  obtain ⟨-, _, -, -, -, -, hpR, -⟩ := (Hj _ hRl (((norm_isoData_le _ _ _ Bh).trans hBhn).trans_lt hsm) _ h2).1
  have h3 := h1.2 ⟨P, t, htn⟩ F
  -- the gauge transformation `w`
  have hUnw : Un = (Un.gauge fun x => (w x)⁻¹).gauge w := by
    funext μ x
    simp only [Config.gauge]
    group
  have e1 : ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E Un z =
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E (Un.gauge fun x => (w x)⁻¹) z := by
    refine finsum_congr fun z => finsum_congr fun hz => ?_
    conv_lhs => rw [hUnw]
    exact F.regularSumAt_gauge hGc hconn hUhG hpU hw hz
  have e2 : ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E (P.config t Un) z =
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E (P.config t (Un.gauge fun x => (w x)⁻¹)) z := by
    have e : P.config t Un = (P.config t (Un.gauge fun x => (w x)⁻¹)).gauge (fun y => w (P.inv (y - t))) :=
      (congrArg (P.config t) hUnw).trans (P.config_gauge t _ w)
    refine finsum_congr fun z => finsum_congr fun hz => ?_
    conv_lhs => rw [e]
    exact F.regularSumAt_gauge hGc hconn (config_isGField P t hUhG) hpR (fun y => hw _) hz
  refine ⟨by rw [e1, e2]; exact h3, fun hR => ?_⟩
  -- the reality: both sums are values of `𝗌_j` on the ball
  obtain ⟨⟨-, B₃, hB₃, hB₃n, -, -, -, hB₃s⟩, -⟩ := HJ (Nat.le_succ_of_le hjn) hn cm₁ B₁ hB₁ hB₁s U hU'
  obtain ⟨-, hsum, -, hre⟩ := hF F
  obtain ⟨ε, hε, hR⟩ := hR
  have h0 : ‖(0 : LBond (zoneT S Q univ j (hjn.trans hnk)) → G.lieCSubmodule hG)‖ < ϱ := by rw [norm_zero]; exact hϱ0
  have h0l : ∀ cb, ((0 : LBond (zoneT S Q univ j (hjn.trans hnk)) → G.lieCSubmodule hG) cb : Mat) ∈ G.lie := fun _ => G.zero_mem_lie
  have hball := (hre (lt_min hε hϱ0) fun B' hB' hB'n => by
    have hm1 := hmin B' hB' (hB'n.trans_le (min_le_right _ _))
    have hm0 := hmin 0 h0l h0
    have e : (fun c' => expU (Complex.I • dataL hG _ (0 : LBond (zoneT S Q univ j (hjn.trans hnk)) → G.lieCSubmodule hG)
        ((zoneFullBond S Q (hjn.trans hnk)).symm c'))) = fun _ => (1 : GLN) := funext fun c' => by
      rw [dataL_apply]
      show expU (Complex.I • (0 : Mat)) = 1
      rw [smul_zero, expU_zero]
    rw [← (hsum B' hB' (hB'n.trans_le (min_le_right _ _)) _ hm1).2, ← (hsum 0 h0l h0 _ hm0).2]
    rw [e] at hm0
    refine hR (fun c' => dataL hG _ B' ((zoneFullBond S Q (hjn.trans hnk)).symm c')) (fun c' => ?_) (fun c' => ?_) _ _ hm1 hm0
    · rw [dataL_apply]; exact hB' _
    · rw [dataL_apply]; exact (norm_le_pi_norm B' _).trans (hB'n.le.trans (min_le_left _ _))).1
  have h4 := hball B₂ hB₂ ((hB₂n.trans (mul_le_mul_of_nonneg_left hBhn hK)).trans_lt (hs6.trans_eq hϱe.symm))
  have h5 := hball B₃ hB₃ ((hB₃n.trans (mul_le_mul_of_nonneg_left (hB₁n.trans hρA) hK)).trans_lt (hs6.trans_eq hϱe.symm))
  rw [e1, hB₂s F, hB₃s F]
  rw [Complex.sub_im] at h4 h5 ⊢
  linarith only [h4, h5]

end RetainedSmallField
end CoreLean

end

end
