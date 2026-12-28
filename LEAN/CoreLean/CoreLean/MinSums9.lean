module

public import CoreLean.MinSums6
public import CoreLean.MinSums8

@[expose] public section

/-! # `lem:minimal-sums`(ii)

BALABAN_CORE.tex, `lem:minimal-sums`(ii): "Let `m ⩾ j`, let `B_m` be a real function on the positive bonds of `T^{(m)}`
with `‖B_m‖_∞ < ϱ'`, and let `U` be a minimal configuration of `𝖲_m` for `e^{iB_m}`. Then `U = (e^{ia₀𝓗_m(B_m)})^w` with a
gauge transformation `w` with values in `G`; for `i ⩽ m` the averages `M^i(e^{ia₀𝓗_m(B_m)})` are `e^{iB_i}` with real `B_i`
and `‖B_i‖_∞ ⩽ 2C'₃B₆‖B_m‖_∞`; the configuration `e^{ia₀𝓗_m(B_m)}` is a minimal configuration of `𝖲_j` for `e^{iB_j}`; and
consequently the pairs of `U` on the domains `X ∈ 𝐃_j` lie in the spaces `𝔘^c_j(X; α₀, α₁)`, and
`Σ_z𝐄(U, z) = 𝗌(B_j)`."

Proof, as in the core:
* `U = (e^{ia₀𝓗_m(B_m)})^w`: `zone_minimal_orbit` at the order `m`.
* `M^i(e^{ia₀𝓗_m(B_m)}) = e^{iB_i}`, `B_i` real, `‖B_i‖_∞ ⩽ K‖B_m‖_∞`, and `e^{ia₀𝓗_m(B_m)}` minimal for `𝖲_i` and `e^{iB_i}`:
  `zone_comparison` (MS8), for every `1 ⩽ i ⩽ m`; at `i = j` below.
* `e^{ia₀𝓗_m(B_m)} = (e^{ia₀𝓗_j(B_j)})^{w'}` with `w'` with values in `G` (`zone_minimal_orbit` at the order `j`), so that
  `U = (e^{ia₀𝓗_j(B_j)})^{ww'}`; its pairs lie in the spaces (`gauge_pairs_mem`, MS6), and by `def:regular-terms`(ii) at
  the pairs `𝔭_X(B_j)`, which lie in the spaces (`minimal_sums_i`), `Σ_z𝐄(U, z) = 𝗌(B_j)`.

The constant of the bound on `B_i` is `K = K_d L (C_mm + 1)`, with the number `K_d` of `supportDeviation_bound_lieC` and the
constant `C_mm` of the moved minimiser (in place of `2C'₃B₆`: the averages are bounded through the deviation of the moved
trivial configuration, `lem:layer-pair`(i), rather than through `prop:relative-average-order`(vi); `B₆ ⩽ C_mm`). The
radius is `ϱ' = min{κ' min{α₀, α₁}, ρ₀, C_dε_*/(K + 1)}`, chosen before the setting and the charts:
`κ' = min{κ_i, κ_p}/(K + 1)` with the numbers `κ_i` of (i) and `κ_p` of `gauge_pairs_mem`, and
`ρ₀ = min{ρ_c, r₃/(K + 1)}` with the numbers `ρ_c` (`zone_comparison`) and `r₃` (`zone_minimal_orbit`); all are numbers
of `L`, `G`, `P₀`. It makes `‖B_m‖_∞` small for the order `m` and `K‖B_m‖_∞ ⩾ ‖B_j‖_∞` small for the order `j`.
* `minimal_sums_ii`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:minimal-sums`(ii)** (see the module documentation). -/
theorem minimal_sums_ii (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ K κ' ρ₀ : ℝ, 0 < a₆ ∧ 0 ≤ K ∧ 0 < κ' ∧ 0 < ρ₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j m : ℕ}, 1 ≤ j → j ≤ m → ∀ (hj : j ≤ S.k) (hm : m ≤ S.k) (cj : ZoneChart S Q univ j hj)
      (cm : ZoneChart S Q univ m hm) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      ∀ Bm : LBond (zoneT S Q univ m hm) → G.lieCSubmodule hG, (∀ cb, (Bm cb : Mat) ∈ G.lie) →
        ‖Bm‖ < min (min (κ' * min α₀ α₁) ρ₀) (Q.P.C_d * cubeEps S Q / (K + 1)) →
      ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ m hm)),
        MinimalField (fullSeq S m hm) hG Q.P.aV0
          (fun c' => expU (Complex.I • dataL hG _ Bm ((zoneFullBond S Q hm).symm c'))) U →
        (∃ w : Site (SequenceAverages.N0 (zoneT S Q univ m hm)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
          U = (zoneEc cm (dataL hG _ Bm)).gauge w) ∧
        ∃ Bj : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (Bj cb : Mat) ∈ G.lie) ∧
          ‖Bj‖ ≤ K * ‖Bm‖ ∧
          (∀ cb, layerData (zoneT S Q univ j hj) (zoneE (S := S) cm (dataL hG _ Bm)) cb =
            expU (Complex.I • (Bj cb : Mat))) ∧
          MinimalField (fullSeq S j hj) hG Q.P.aV0
            (fun c' => expU (Complex.I • dataL hG _ Bj ((zoneFullBond S Q hj).symm c')))
            (zoneE (S := S) cm (dataL hG _ Bm) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) ∧
          (∀ X, InClasses Q j X α₀ α₁ (currentPair S hG X U)) ∧
          ∀ {E₀ κ : ℝ} (F : OldFamily Q j α₀ α₁ E₀ κ),
            ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E U z = polPhi S cj F.E Bj := by
  classical
  obtain ⟨a₆i, κi, ha₆i, hκi, hI⟩ := minimal_sums_i G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆p, κp, ha₆p, hκp, hGP⟩ := gauge_pairs_mem G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_minimal_orbit G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨ρc, K, hρc, hK, hComp⟩ := zone_comparison G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hK1 : 0 < K + 1 := by linarith only [hK]
  refine ⟨min a₆i a₆p, K, min κi κp / (K + 1), min ρc (r₃ / (K + 1)), lt_min ha₆i ha₆p, hK,
    div_pos (lt_min hκi hκp) hK1, lt_min hρc (div_pos hr₃ hK1), ?_⟩
  intro S Q hSL hSame hϱb hM hβd j m hj1 hjm hj hm cj cm α₀ α₁ hα₀ hα₁ hα₀a hα₁a Bm hBml hBm U hU
  have hm1 : 1 ≤ m := hj1.trans hjm
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  have haV0 : 0 ≤ Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    have hP₀' := hP₀
    obtain ⟨-, -, -, h, -⟩ := hP₀'
    rw [e]; exact h.le
  -- (i) at the order `j`
  obtain ⟨ϱi, hϱieq, hϱi, hmemi, -, -⟩ := hI S Q hSL hSame hϱb hM hβd hj1 hj cj hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _))
  have hP := hGP S Q hSL hSame hϱb hM hβd hj1 hj cj hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _))
  -- the radius `ϱ' = min{κ' min{α₀, α₁}, ρ₀, C_dε_*/(K + 1)}`
  have hm0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have aux : ∀ y : ℝ, 0 < y → ‖Bm‖ ≤ y / (K + 1) → K * ‖Bm‖ < y := fun y hy hxy => by
    have h1 : K * ‖Bm‖ ≤ K * (y / (K + 1)) := mul_le_mul_of_nonneg_left hxy hK
    have h2 : K * (y / (K + 1)) < y := by
      rw [mul_div_assoc', div_lt_iff₀ hK1]; linarith only [hy]
    linarith only [h1, h2]
  have hBκ : ∀ κ₁ : ℝ, min κi κp ≤ κ₁ → ‖Bm‖ ≤ κ₁ * min α₀ α₁ / (K + 1) := fun κ₁ hκ₁ => by
    refine (hBm.le.trans ((min_le_left _ _).trans (min_le_left _ _))).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ₁ hm0.le) hK1.le
  have hBρ : ‖Bm‖ ≤ min ρc (r₃ / (K + 1)) := hBm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hBC : ‖Bm‖ ≤ Q.P.C_d * cubeEps S Q / (K + 1) := hBm.le.trans (min_le_right _ _)
  have hBmr : ‖Bm‖ < Q.P.C_d * cubeEps S Q :=
    hBm.trans_le ((min_le_right _ _).trans (div_le_self hr.le (by linarith only [hK])))
  have hBmc : ‖Bm‖ < ρc := hBm.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hBm3 : ‖Bm‖ ≤ r₃ := hBρ.trans ((min_le_right _ _).trans (div_le_self hr₃.le (by linarith only [hK])))
  have hBmr' : ‖dataL hG _ Bm‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hBmr
  -- `U = (e^{ia₀𝓗_m(B_m)})^w`
  have hdatam : (fun c' => expU (Complex.I • dataL hG _ Bm ((zoneFullBond S Q hm).symm c'))) =
      fun c' => retainedBackgroundMovedData (zoneV0 S Q univ m hm) (dataL hG _ Bm)
        ((zoneFullBond S Q hm).symm c') := funext fun c' => by
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
  rw [hdatam] at hU
  obtain ⟨w, hwG, hUw⟩ := hOrb S Q hSL hSame hϱb hM hm1 hm cm (dataL hG _ Bm) hBml
    (by rw [norm_dataL]; exact hBm3) hBmr' U (zone_of_minimalField_full S Q hm haV0 hU)
  refine ⟨⟨w, hwG, hUw⟩, ?_⟩
  -- `B_j` and the minimality of `e^{ia₀𝓗_m(B_m)}` for `𝖲_j`
  obtain ⟨Bj, hBjl, hBjn, hexp, hminj⟩ := hComp S Q hSL hSame hϱb hM hj1 hjm hj hm cm Bm hBml
    hBmc hBmr
  refine ⟨Bj, hBjl, hBjn, hexp, hminj, ?_⟩
  have hBjC : ‖Bj‖ < Q.P.C_d * cubeEps S Q := hBjn.trans_lt (aux _ hr hBC)
  have hBji : ‖Bj‖ < ϱi := by
    rw [hϱieq]
    exact lt_min (hBjn.trans_lt (aux _ (mul_pos hκi hm0) (hBκ κi (min_le_left _ _)))) hBjC
  have hBjp : ‖Bj‖ < min (κp * min α₀ α₁) (Q.P.C_d * cubeEps S Q) :=
    lt_min (hBjn.trans_lt (aux _ (mul_pos hκp hm0) (hBκ κp (min_le_right _ _)))) hBjC
  have hBj3 : ‖Bj‖ ≤ r₃ := hBjn.trans (aux _ hr₃ (hBρ.trans (min_le_right _ _))).le
  have hBjr' : ‖dataL hG _ Bj‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hBjC
  -- `e^{ia₀𝓗_m(B_m)} = (e^{ia₀𝓗_j(B_j)})^{w'}`
  have hdataj : (fun c' => expU (Complex.I • dataL hG _ Bj ((zoneFullBond S Q hj).symm c'))) =
      fun c' => retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ Bj)
        ((zoneFullBond S Q hj).symm c') := funext fun c' => by
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
  rw [hdataj] at hminj
  obtain ⟨w', hw'G, hEw'⟩ := hOrb S Q hSL hSame hϱb hM hj1 hj cj (dataL hG _ Bj) hBjl
    (by rw [norm_dataL]; exact hBj3) hBjr' _ (zone_of_minimalField_full S Q hj haV0 hminj)
  -- `U = (e^{ia₀𝓗_j(B_j)})^{ww'}`
  have hUj : (U : Config N (SequenceAverages.N0 S)) =
      (zoneE (S := S) cj (dataL hG _ Bj)).gauge (fun x => w x * w' x) := by
    have e1 : (U : Config N (SequenceAverages.N0 S)) =
        (zoneE (S := S) cm (dataL hG _ Bm) : Config N (SequenceAverages.N0 S)).gauge w := hUw
    have e2 : (zoneE (S := S) cm (dataL hG _ Bm) : Config N (SequenceAverages.N0 S)) =
        (zoneE (S := S) cj (dataL hG _ Bj)).gauge w' := hEw'
    rw [e1, e2]
    funext μ x
    simp only [Config.gauge, mul_inv_rev, mul_assoc]
  have hww : ∀ x, w x * w' x ∈ G.carrier := fun x => G.carrier.mul_mem (hwG x) (hw'G x)
  refine ⟨fun X => ?_, fun {E₀ κ} F => ?_⟩
  · show InClasses Q j X α₀ α₁ (currentPair S hG X (U : Config N (SequenceAverages.N0 S)))
    rw [hUj]
    exact hP Bj hBjp _ hww X
  · unfold polPhi
    rw [sum_levelPoint S hj]
    refine finsum_congr fun z => finsum_congr fun hz => ?_
    unfold regularSumAt
    refine finsum_congr fun X => finsum_congr fun hX => ?_
    show F.E X (currentPair S hG X (U : Config N (SequenceAverages.N0 S))) z = _
    rw [hUj]
    exact F.gauge_currentPair hGc hconn hX.1 ⟨hz, hX.2⟩ (real_of_gauge hww hUj hU.1.1) (hmemi Bj hBji X) hww

end RetainedSmallField
end CoreLean

end
