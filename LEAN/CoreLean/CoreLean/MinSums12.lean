module

public import CoreLean.MinSums10
public import CoreLean.MinSums11
public import CoreLean.MinSums3

@[expose] public section

/-! # `lem:minimal-sums`: the statement

BALABAN_CORE.tex, `lem:minimal-sums`, all four parts with one number `a₆`:
* (i) on the polydisc `‖B‖_∞ < ϱ`, `ϱ = min{κ min{α₀, α₁}, C_dε_*}` (`minimal_sums`, `minimal_pairs_mem`): the pairs
  `𝔭_X(B)` lie in the spaces, `𝗌` is holomorphic, `U_j(e^{iB})` is a minimal configuration of `𝖲_j` for real `B`, every
  minimal configuration `U` for `e^{iB}` is `(e^{ia₀𝓗_j(B)})^w`, has its pairs in the spaces, and `Σ_z𝐄(U, z) = 𝗌(B)`;
* (ii) on a polydisc `‖B_m‖_∞ < ϱ'` (`minimal_sums_ii`);
* (iii) `𝗌(rB) = 𝗌(B)` on the polydisc of (i) (`minimal_sums`); the isometries map the minimal configurations for `e^{iB}`
  onto those for `e^{iRB}` for `‖B‖_∞ < ϱ_r` (`minimal_sums_iii_map`); `Σ_z𝐄(rU, z) = Σ_z𝐄(U, z)` for `U` as in (ii)
  (`minimal_sums_iii_sum`);
* (iv) on the polydisc of (i) (`minimal_sums`).

The radii. `ϱ` has the core's form `min{α₂/max{B₆, C_K}, C_dε_*}` with `α₂/max{B₆, C_K}` replaced by `κ min{α₀, α₁}`:
`κ = min{c₁₅/C_H, 2c₂₀, κ'}` with the number `c₁₅` of `prop:space-stability`(ii), the constant `C_H` of the linear bound of
the field (`zone_field_linear`, from `prop:near-derivatives`(vi)), the number `c₂₀` of the holomorphy of the terms
(`polarisation_ward_data`), and the number `κ'` of `minimal_pairs_mem`; `κ` depends on `L`, `G`, and the constants `P₀`
only. All radii are chosen before the setting, the torus, `n`, and the charts, and depend on the setting only through
`C_dε_*` (as the core's): (ii) and the last statement of (iii) hold for `‖B_m‖_∞ < min{κ' min{α₀, α₁}, ρ', C_dε_*/(K + 1)}`
(`minimal_sums_ii`, `minimal_sums_iii_sum`), and the first statement of (iii) for `‖B‖_∞ < min{ρ_r, C_dε_*}`
(`minimal_sums_iii_map`), with numbers `κ'`, `ρ'`, `ρ_r`, `K` of `L`, `G`, `P₀`; the cone conditions of the chart enter
through `zone_seqIso_unif` and `zone_cone_iso_unif`, whose radius `min{C_dε_*, ε₀}` has `ε₀` chosen before the chart.
* `minimal_sums_complete`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:minimal-sums`** (see the module documentation). -/
theorem minimal_sums_complete (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ κ K κ' ρ' ρr : ℝ, 0 < a₆ ∧ 0 < κ ∧ 0 ≤ K ∧ 0 < κ' ∧ 0 < ρ' ∧ 0 < ρr ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ →
      α₀ ≤ a₆ → α₁ ≤ a₆ →
    -- (i), (iii) on `𝗌`, (iv)
    (∃ ϱ : ℝ, ϱ = min (κ * min α₀ α₁) (Q.P.C_d * cubeEps S Q) ∧ 0 < ϱ ∧
      (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ϱ →
        ∀ X, InClasses Q j X α₀ α₁ (currentPair S hG X (zoneE (S := S) c (dataL hG _ B)))) ∧
      (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
        MinimalField (fullSeq S j hj) hG Q.P.aV0
          (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c')))
          ((zoneEc c (dataL hG _ B)).gauge (zoneU S Q hj c (dataL hG _ B)))) ∧
      (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
        ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
          MinimalField (fullSeq S j hj) hG Q.P.aV0
            (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) U →
          ∀ X, InClasses Q j X α₀ α₁ (currentPair S hG X U)) ∧
      ∀ {E₀ κ' : ℝ} (F : OldFamily Q j α₀ α₁ E₀ κ'),
        (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ϱ → AnalyticAt ℂ (polPhi S c F.E) B) ∧
        (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
          ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
            MinimalField (fullSeq S j hj) hG Q.P.aV0
              (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) U →
            (∃ w : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
              U = (zoneEc c (dataL hG _ B)).gauge w) ∧
            ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E U z = polPhi S c F.E B) ∧
        (∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
          (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j)
          (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG), ‖B‖ < ϱ →
          polPhi S c F.E (isoData P (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) B) = polPhi S c F.E B) ∧
        ∀ {ϱ₀ : ℝ}, 0 < ϱ₀ →
          (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ₀ →
            (polPhi S c F.E B - polPhi S c F.E 0).im = 0) →
          (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
            (polPhi S c F.E B - polPhi S c F.E 0).im = 0) ∧
          (SimpleLie hG → ∀ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
            (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
              polForm S c F.E B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
            (∀ b b', P b b' = P b' b) →
            (∀ b b', (P b b').im = 0) ∧ (Cover.polBeta S Q hj P).im = 0)) ∧
    -- (iii), the first statement
    (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) →
        ‖B‖ < min ρr (Q.P.C_d * cubeEps S Q) →
      ∀ r : TorusIsometry S j,
        (∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
          MinimalField (fullSeq S j hj) hG Q.P.aV0
            (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) U →
          MinimalField (fullSeq S j hj) hG Q.P.aV0
            (fun c' => expU (Complex.I • dataL hG _
              (isoData r.P (zoneT S Q univ j hj) (zone_isoData S Q hj r.P r.t_mem) B) ((zoneFullBond S Q hj).symm c')))
            (isometryConfig S r U)) ∧
        ∀ V : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
          MinimalField (fullSeq S j hj) hG Q.P.aV0
            (fun c' => expU (Complex.I • dataL hG _
              (isoData r.P (zoneT S Q univ j hj) (zone_isoData S Q hj r.P r.t_mem) B) ((zoneFullBond S Q hj).symm c'))) V →
          ∃ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
            MinimalField (fullSeq S j hj) hG Q.P.aV0
              (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) U ∧
            isometryConfig S r U = V) ∧
    -- (ii) and (iii), the last statement
    ∀ {m : ℕ}, j ≤ m → ∀ (hm : m ≤ S.k) (cm : ZoneChart S Q univ m hm),
      ∀ Bm : LBond (zoneT S Q univ m hm) → G.lieCSubmodule hG, (∀ cb, (Bm cb : Mat) ∈ G.lie) →
        ‖Bm‖ < min (min (κ' * min α₀ α₁) ρ') (Q.P.C_d * cubeEps S Q / (K + 1)) →
      ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ m hm)),
        MinimalField (fullSeq S m hm) hG Q.P.aV0
          (fun c' => expU (Complex.I • dataL hG _ Bm ((zoneFullBond S Q hm).symm c'))) U →
        ((∃ w : Site (SequenceAverages.N0 (zoneT S Q univ m hm)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
          U = (zoneEc cm (dataL hG _ Bm)).gauge w) ∧
        ∃ Bj : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (Bj cb : Mat) ∈ G.lie) ∧
          ‖Bj‖ ≤ K * ‖Bm‖ ∧
          (∀ cb, layerData (zoneT S Q univ j hj) (zoneE (S := S) cm (dataL hG _ Bm)) cb =
            expU (Complex.I • (Bj cb : Mat))) ∧
          MinimalField (fullSeq S j hj) hG Q.P.aV0
            (fun c' => expU (Complex.I • dataL hG _ Bj ((zoneFullBond S Q hj).symm c')))
            (zoneE (S := S) cm (dataL hG _ Bm) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) ∧
          (∀ X, InClasses Q j X α₀ α₁ (currentPair S hG X U)) ∧
          ∀ {E₀ κ' : ℝ} (F : OldFamily Q j α₀ α₁ E₀ κ'),
            ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E U z = polPhi S c F.E Bj) ∧
        ∀ (r : TorusIsometry S m) {E₀ κ' : ℝ} (F : OldFamily Q j α₀ α₁ E₀ κ'),
          ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E (isometryConfig S r U) z =
            ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E U z := by
  classical
  obtain ⟨a₆s, κs, ha₆s, hκs, hMS⟩ := minimal_sums G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆p, κp, ha₆p, hκp, hMP⟩ := minimal_pairs_mem G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆ii, K₁, κ₁, ρ₁, ha₆ii, hK₁, hκ₁, hρ₁, hII⟩ := minimal_sums_ii G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆l, K₂, κ₂, ρ₂, ha₆l, hK₂, hκ₂, hρ₂, hIIIs⟩ := minimal_sums_iii_sum G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨ρr, hρr, hIIIm⟩ := minimal_sums_iii_map G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min (min a₆s a₆p) (min a₆ii a₆l), min κs κp, max K₁ K₂, min κ₁ κ₂, min ρ₁ ρ₂, ρr,
    lt_min (lt_min ha₆s ha₆p) (lt_min ha₆ii ha₆l), lt_min hκs hκp, le_max_of_le_left hK₁, lt_min hκ₁ hκ₂,
    lt_min hρ₁ hρ₂, hρr, ?_⟩
  intro S Q hSL hSame hϱb hM hβd j hj1 hj c α₀ α₁ hα₀ hα₁ hα₀a hα₁a
  have hα₀s : α₀ ≤ a₆s := hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₁s : α₁ ≤ a₆s := hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₀p : α₀ ≤ a₆p := hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₁p : α₁ ≤ a₆p := hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₀ii : α₀ ≤ a₆ii := hα₀a.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₁ii : α₁ ≤ a₆ii := hα₁a.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₀l : α₀ ≤ a₆l := hα₀a.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα₁l : α₁ ≤ a₆l := hα₁a.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  obtain ⟨ϱs, hϱsd, -, hmem, hmin, hF⟩ := hMS S Q hSL hSame hϱb hM hβd hj1 hj c hα₀ hα₁ hα₀s hα₁s
  have hP := hMP S Q hSL hSame hϱb hM hβd hj1 hj c hα₀ hα₁ hα₀p hα₁p
  -- the radius of (i)
  set ϱ : ℝ := min (min κs κp * min α₀ α₁) (Q.P.C_d * cubeEps S Q) with hϱd
  have hϱ : 0 < ϱ := lt_min (mul_pos (lt_min hκs hκp) hm0) hr
  have hϱs : ϱ ≤ ϱs := by
    rw [hϱsd]
    exact min_le_min_right _ (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0.le)
  have hϱp : ϱ ≤ min (κp * min α₀ α₁) (Q.P.C_d * cubeEps S Q) :=
    min_le_min_right _ (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0.le)
  refine ⟨⟨ϱ, rfl, hϱ, fun B hB => hmem B (hB.trans_le hϱs), fun B hBl hB => hmin B hBl (hB.trans_le hϱs),
    fun B hBl hB => hP B hBl (hB.trans_le hϱp), fun {E₀ κ'} F => ?_⟩, ?_, fun {m} hjm hm cm => ?_⟩
  · obtain ⟨hAn, hU, hiso, hiv⟩ := hF F
    refine ⟨fun B hB => hAn B (hB.trans_le hϱs), fun B hBl hB => hU B hBl (hB.trans_le hϱs),
      fun P {t} ht B hB => hiso P ht B (hB.trans_le hϱs), fun {ϱ₀} hϱ₀ h0 => ?_⟩
    obtain ⟨h1, h2⟩ := hiv hϱ₀ h0
    exact ⟨fun B hBl hB => h1 B hBl (hB.trans_le hϱs), h2⟩
  · exact hIIIm S Q hSL hSame hϱb hM hβd hj1 hj c
  · intro Bm hBml hBm U hU
    have hC : ∀ K₀ : ℝ, 0 ≤ K₀ → K₀ ≤ max K₁ K₂ →
        Q.P.C_d * cubeEps S Q / (max K₁ K₂ + 1) ≤ Q.P.C_d * cubeEps S Q / (K₀ + 1) := fun K₀ h0 h1 =>
      div_le_div_of_nonneg_left hr.le (by linarith only [h0]) (by linarith only [h1])
    have hB₁ : ‖Bm‖ < min (min (κ₁ * min α₀ α₁) ρ₁) (Q.P.C_d * cubeEps S Q / (K₁ + 1)) :=
      hBm.trans_le (min_le_min (min_le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0.le)
        (min_le_left _ _)) (hC K₁ hK₁ (le_max_left _ _)))
    have hB₂ : ‖Bm‖ < min (min (κ₂ * min α₀ α₁) ρ₂) (Q.P.C_d * cubeEps S Q / (K₂ + 1)) :=
      hBm.trans_le (min_le_min (min_le_min (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0.le)
        (min_le_right _ _)) (hC K₂ hK₂ (le_max_right _ _)))
    obtain ⟨hw, Bj, h1, h2, h3, h4, h5, h6⟩ :=
      hII S Q hSL hSame hϱb hM hβd hj1 hjm hj hm c cm hα₀ hα₁ hα₀ii hα₁ii Bm hBml hB₁ U hU
    refine ⟨⟨hw, Bj, h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), h3, h4, h5, h6⟩,
      fun r {E₀ κ'} F => ?_⟩
    exact hIIIs S Q hSL hSame hϱb hM hβd hj1 hjm hj hm c cm hα₀ hα₁ hα₀l hα₁l Bm hBml hB₂ U hU r F

end RetainedSmallField
end CoreLean

end
