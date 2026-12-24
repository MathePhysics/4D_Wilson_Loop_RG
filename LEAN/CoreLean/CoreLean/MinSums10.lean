module

public import CoreLean.MinSums9
public import CoreLean.MinSums2
public import CoreLean.ZoneSumIso

@[expose] public section

/-! # `lem:minimal-sums`(iii), the last statement

BALABAN_CORE.tex, `lem:minimal-sums`(iii): "Let `m ⩾ j`, let `r` be an isometry of the torus which maps `T^{(m)}` onto
itself […]. If `𝐄` has the property (iv) of Definition `def:regular-terms`, then […] `Σ_z𝐄(rU, z) = Σ_z𝐄(U, z)` for `U` as in
(ii)."

The isometry is a `TorusIsometry S m` (a signed permutation and a translation by a point of `T^{(m)}`); it maps `T^{(j)}`
onto itself (`SignedPerm.TL_anti`), and `rU = isometryConfig S r U`.

Proof. By (ii) (`minimal_sums_ii`), `Σ_z𝐄(U, z) = 𝗌(B_j)`, and `U = (e^{ia₀𝓗_j(B_j)})^v` with `v` with values in `G` (the
minimal configuration `e^{ia₀𝓗_m(B_m)}` of `𝖲_j` for `e^{iB_j}` is in the orbit of the chart, `zone_minimal_orbit`). So
`rU = (rE_j)^{v'}`, `E_j = e^{ia₀𝓗_j(B_j)}`, `v'(y) = v(r^{−1}y)` (`config_gauge`). The pairs of `rE_j` lie in the spaces
(below), so that `Σ_z𝐄(rU, z) = Σ_z𝐄(rE_j, z)` by `def:regular-terms`(ii). The configuration `E_j(RB_j)` of the transported data `RB_j`
(`isoData`) is `(rE_j)^{w}` with `w` with values in `G` (`zone_iso_orbit`, with the conditions `zone_seqIso_unif`,
`zone_cone_iso_unif` of the chart at `B_j`), so `Σ_z𝐄(rE_j, z) = Σ_z𝐄(E_j(RB_j), z) = 𝗌(RB_j)`, and `𝗌(RB_j) = 𝗌(B_j)` on the
polydisc of (i) (`polPhi_iso_ball`).

This route uses the property (ii) of the terms and the identity `𝗌(rB) = 𝗌(B)` of (iii), which is proved from the
property (iv); it does not use the first statement of (iii). The radius is
`min{κ'' min{α₀, α₁}, ρ'', C_dε_*/(K + 1)}` with numbers `κ''`, `ρ''`, `K` of `L`, `G`, `P₀` chosen before the setting and
the charts (those of (ii), of (i), of `gauge_pairs_mem`, and the radii of `zone_minimal_orbit`, `zone_iso_orbit`,
`zone_seqIso_unif`, `zone_cone_iso_unif`); the pairs of `rE_j = E_j(RB_j)^{w^{−1}}` are those of a `G`-transform
(`gauge_pairs_mem`).
* `minimal_sums_iii_sum`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:minimal-sums`(iii), the last statement** (see the module documentation). -/
theorem minimal_sums_iii_sum (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ K κ'' ρ'' : ℝ, 0 < a₆ ∧ 0 ≤ K ∧ 0 < κ'' ∧ 0 < ρ'' ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j m : ℕ}, 1 ≤ j → j ≤ m → ∀ (hj : j ≤ S.k) (hm : m ≤ S.k) (cj : ZoneChart S Q univ j hj)
      (cm : ZoneChart S Q univ m hm) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      ∀ Bm : LBond (zoneT S Q univ m hm) → G.lieCSubmodule hG, (∀ cb, (Bm cb : Mat) ∈ G.lie) →
        ‖Bm‖ < min (min (κ'' * min α₀ α₁) ρ'') (Q.P.C_d * cubeEps S Q / (K + 1)) →
      ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ m hm)),
        MinimalField (fullSeq S m hm) hG Q.P.aV0
          (fun c' => expU (Complex.I • dataL hG _ Bm ((zoneFullBond S Q hm).symm c'))) U →
      ∀ (r : TorusIsometry S m) {E₀ κ : ℝ} (F : RegularTerms Q j α₀ α₁ E₀ κ),
        ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E (isometryConfig S r U) z =
          ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E U z := by
  classical
  obtain ⟨a₆ii, K, κ', ρ₀, ha₆ii, hK, hκ', hρ₀, hII⟩ := minimal_sums_ii G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆i, κi, ha₆i, hκi, hI⟩ := minimal_sums_i G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆p, κp, ha₆p, hκp, hGP⟩ := gauge_pairs_mem G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃o, hr₃o, hIso⟩ := zone_iso_orbit G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_minimal_orbit G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨εs, hεs, hSeqU⟩ := zone_seqIso_unif G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨εk, hεk, hConeU⟩ := zone_cone_iso_unif G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hK1 : 0 < K + 1 := by linarith only [hK]
  have hM₀ : 0 < min (min r₃ r₃o) (min εs εk) := lt_min (lt_min hr₃ hr₃o) (lt_min hεs hεk)
  refine ⟨min a₆ii (min a₆i a₆p), K, min κ' (min κi κp / (K + 1)),
    min ρ₀ (min (min r₃ r₃o) (min εs εk) / (K + 1)), lt_min ha₆ii (lt_min ha₆i ha₆p), hK,
    lt_min hκ' (div_pos (lt_min hκi hκp) hK1), lt_min hρ₀ (div_pos hM₀ hK1), ?_⟩
  intro S Q hSL hSame hϱb hM hβd j m hj1 hjm hj hm cj cm α₀ α₁ hα₀ hα₁ hα₀a hα₁a Bm hBml hBm U hU r E₀ κ F
  have hα₀ii : α₀ ≤ a₆ii := hα₀a.trans (min_le_left _ _)
  have hα₁ii : α₁ ≤ a₆ii := hα₁a.trans (min_le_left _ _)
  have hα₀i : α₀ ≤ a₆i := hα₀a.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₁i : α₁ ≤ a₆i := hα₁a.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₀p : α₀ ≤ a₆p := hα₀a.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα₁p : α₁ ≤ a₆p := hα₁a.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  have haV0 : 0 ≤ Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    have hP₀' := hP₀
    obtain ⟨-, -, -, h, -⟩ := hP₀'
    rw [e]; exact h.le
  have hm0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  -- (ii) and (i) at the order `j`
  obtain ⟨⟨w, hwG, hUw⟩, Bj, hBjl, hBjn, -, hminj, -, hsum⟩ :=
    hII S Q hSL hSame hϱb hM hβd hj1 hjm hj hm cj cm hα₀ hα₁ hα₀ii hα₁ii Bm hBml
      (hBm.trans_le (min_le_min (min_le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0.le)
        (min_le_left _ _)) le_rfl)) U hU
  obtain ⟨ϱi, hϱieq, hϱi, hmemi, -, hFi⟩ := hI S Q hSL hSame hϱb hM hβd hj1 hj cj hα₀ hα₁ hα₀i hα₁i
  have hGPj := hGP S Q hSL hSame hϱb hM hβd hj1 hj cj hα₀ hα₁ hα₀p hα₁p
  have hSeq := hSeqU S Q hSL hSame hϱb hM hβd hj1 hj cj
  have hCone := hConeU S Q hSL hSame hϱb hM hβd hj1 hj cj
  -- the bounds on `B_j`: `‖B_j‖ ≤ K‖B_m‖`, and `‖B_m‖ ≤ y/(K + 1)` gives `K‖B_m‖ < y`
  have aux : ∀ y : ℝ, 0 < y → ‖Bm‖ ≤ y / (K + 1) → ‖Bj‖ < y := fun y hy hxy => by
    have h1 : K * ‖Bm‖ ≤ K * (y / (K + 1)) := mul_le_mul_of_nonneg_left hxy hK
    have h2 : K * (y / (K + 1)) < y := by
      rw [mul_div_assoc', div_lt_iff₀ hK1]; linarith only [hy]
    linarith only [hBjn, h1, h2]
  have hBκ : ∀ κ₁ : ℝ, min κi κp ≤ κ₁ → ‖Bm‖ ≤ κ₁ * min α₀ α₁ / (K + 1) := fun κ₁ hκ₁ => by
    refine (hBm.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0.le)))).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ₁ hm0.le) hK1.le
  have hBρ : ∀ y : ℝ, min (min r₃ r₃o) (min εs εk) ≤ y → ‖Bm‖ ≤ y / (K + 1) := fun y hy =>
    (hBm.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans
      (div_le_div_of_nonneg_right hy hK1.le)
  have hBr : ‖Bj‖ < Q.P.C_d * cubeEps S Q := aux _ hr (hBm.le.trans (min_le_right _ _))
  have hBi : ‖Bj‖ < ϱi := by
    rw [hϱieq]; exact lt_min (aux _ (mul_pos hκi hm0) (hBκ κi (min_le_left _ _))) hBr
  have hBp : ‖Bj‖ < min (κp * min α₀ α₁) (Q.P.C_d * cubeEps S Q) :=
    lt_min (aux _ (mul_pos hκp hm0) (hBκ κp (min_le_right _ _))) hBr
  have hB3 : ‖Bj‖ < r₃ := aux _ hr₃ (hBρ _ ((min_le_left _ _).trans (min_le_left _ _)))
  have hB3o : ‖Bj‖ < r₃o := aux _ hr₃o (hBρ _ ((min_le_left _ _).trans (min_le_right _ _)))
  have hBs : ‖Bj‖ < min (Q.P.C_d * cubeEps S Q) εs :=
    lt_min hBr (aux _ hεs (hBρ _ ((min_le_right _ _).trans (min_le_left _ _))))
  have hBk : ‖Bj‖ < min (Q.P.C_d * cubeEps S Q) εk :=
    lt_min hBr (aux _ hεk (hBρ _ ((min_le_right _ _).trans (min_le_right _ _))))
  have hBjr' : ‖dataL hG _ Bj‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hBr
  -- `U = (e^{ia₀𝓗_j(B_j)})^v`
  have hdataj : (fun c' => expU (Complex.I • dataL hG _ Bj ((zoneFullBond S Q hj).symm c'))) =
      fun c' => retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ Bj)
        ((zoneFullBond S Q hj).symm c') := funext fun c' => by
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
  rw [hdataj] at hminj
  obtain ⟨w', hw'G, hEw'⟩ := hOrb S Q hSL hSame hϱb hM hj1 hj cj (dataL hG _ Bj) hBjl
    (by rw [norm_dataL]; exact hB3.le) hBjr' _ (zone_of_minimalField_full S Q hj haV0 hminj)
  set Ej : Config N (SequenceAverages.N0 S) := zoneE (S := S) cj (dataL hG _ Bj) with hEjd
  have hUj : (U : Config N (SequenceAverages.N0 S)) = Ej.gauge (fun x => w x * w' x) := by
    have e1 : (U : Config N (SequenceAverages.N0 S)) =
        (zoneE (S := S) cm (dataL hG _ Bm) : Config N (SequenceAverages.N0 S)).gauge w := hUw
    have e2 : (zoneE (S := S) cm (dataL hG _ Bm) : Config N (SequenceAverages.N0 S)) = Ej.gauge w' := hEw'
    rw [e1, e2]
    funext μ x
    simp only [Config.gauge, mul_inv_rev, mul_assoc]
  have hv : ∀ x, w x * w' x ∈ G.carrier := fun x => G.carrier.mul_mem (hwG x) (hw'G x)
  -- the isometry at the order `j`
  obtain ⟨P, hPd⟩ : ∃ P : SignedPerm, P = r.P := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : Site (SequenceAverages.N0 (zoneT S Q univ j hj)), t = r.t := ⟨_, rfl⟩
  have ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j := by
    rw [htd]; exact SignedPerm.TL_anti S hjm r.t_mem
  -- `E_j(RB_j) = (rE_j)^{w₁}`
  set RB := isoData (hG := hG) P (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) Bj with hRBd
  have hRBn : ‖RB‖ ≤ ‖Bj‖ := norm_isoData_le _ _ _ Bj
  have hRBl : ∀ cb, (RB cb : Mat) ∈ G.lie := fun cb' => by
    obtain ⟨cb, rfl⟩ := (P.lbEquiv (zoneT S Q univ j hj) (zone_isoData S Q hj P ht)).surjective cb'
    rw [P.lbEquiv_apply, hRBd, isoData_lbImg]
    unfold lbSign
    split_ifs
    · rw [Submodule.coe_smul, neg_one_smul]; exact G.neg_mem_lie (hBjl cb)
    · rw [Submodule.coe_smul, one_smul]; exact hBjl cb
  obtain ⟨w₁, hw₁G, hw₁⟩ := hIso S Q hSL hSame hϱb hM hj1 hj cj (dataL hG _ Bj) (dataL hG _ RB) hBjl hRBl
    (by rw [norm_dataL]; exact hB3o.le) (by rw [norm_dataL]; exact (hRBn.trans_lt hB3o).le)
    hBjr' (by rw [norm_dataL]; exact hRBn.trans_lt hBr) P ht (hSeq Bj hBs P ht)
    (fun cb => (hCone Bj hBk P _).1 cb) (fun y κ => by
      rw [hRBd, dataL_apply, isoData_lbImg]
      show ((lbSign P (zoneT S Q univ j hj) (zoneBond S Q hj y κ) • Bj (zoneBond S Q hj y κ) :
        G.lieCSubmodule hG) : Mat) = _
      unfold lbSign
      show (((if P.neg κ then (-1 : ℂ) else 1) • Bj (zoneBond S Q hj y κ) : G.lieCSubmodule hG) : Mat) = _
      split_ifs
      · rw [Submodule.coe_smul, neg_one_smul]; rfl
      · rw [Submodule.coe_smul, one_smul]; rfl)
  have hcfg : (zoneE (S := S) cj (dataL hG _ RB) : Config N (SequenceAverages.N0 S)) =
      (P.config (n := SequenceAverages.N0 S) t Ej).gauge w₁ := by
    have h := congrArg (supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)) hw₁
    rw [← restrictSupport_gauge, supportedConfigValue_univ, supportedConfigValue_univ] at h
    exact h
  -- the pairs of `rE_j = E_j(RB_j)^{w₁⁻¹}` lie in the spaces
  have hrE : P.config (n := SequenceAverages.N0 S) t Ej =
      (zoneE (S := S) cj (dataL hG _ RB) : Config N (SequenceAverages.N0 S)).gauge (fun x => (w₁ x)⁻¹) := by
    rw [hcfg]
    funext μ x
    simp only [Config.gauge]
    group
  have hmemR : ∀ X, currentPair S hG X (P.config (n := SequenceAverages.N0 S) t Ej) ∈ pairSpace₂ Q j X α₀ α₁ := by
    intro X
    rw [hrE]
    exact hGPj RB (hRBn.trans_lt hBp) _ (fun x => G.carrier.inv_mem (hw₁G x)) X
  -- `Σ_z𝐄(rU, z) = Σ_z𝐄(rE_j, z)`
  obtain ⟨u, hUeq, huG⟩ : ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
      isometryConfig S r (U : Config N (SequenceAverages.N0 S)) =
        (P.config (n := SequenceAverages.N0 S) t Ej).gauge u ∧ ∀ y, u y ∈ G.carrier :=
    ⟨_, by
      show r.P.config (n := SequenceAverages.N0 S) r.t (U : Config N (SequenceAverages.N0 S)) = _
      rw [← hPd, ← htd, hUj]
      exact P.config_gauge (n := SequenceAverages.N0 S) t Ej (fun x => w x * w' x), fun y => hv _⟩
  have h1 : ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j),
      regularSumAt hG j F.E (isometryConfig S r (U : Config N (SequenceAverages.N0 S))) z =
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j),
        regularSumAt hG j F.E (P.config (n := SequenceAverages.N0 S) t Ej) z := by
    rw [hUeq]
    refine finsum_congr fun z => finsum_congr fun hz => ?_
    unfold regularSumAt
    refine finsum_congr fun X => finsum_congr fun hX => ?_
    rw [← currentPair_gauge S hG X _ u fun y => hComplex (huG y)]
    exact F.gauge_inv X hX.1 z ⟨hz, hX.2⟩ _ (hmemR X) u huG
  have h2 : ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j),
      regularSumAt hG j F.E (P.config (n := SequenceAverages.N0 S) t Ej) z = polPhi S cj F.E RB := by
    unfold polPhi
    rw [sum_levelPoint S hj]
    refine finsum_congr fun z => finsum_congr fun hz => ?_
    unfold regularSumAt
    refine finsum_congr fun X => finsum_congr fun hX => ?_
    show _ = F.E X (currentPair S hG X (zoneE (S := S) cj (dataL hG _ RB))) z
    rw [hcfg, ← currentPair_gauge S hG X _ w₁ fun x => hComplex (hw₁G x)]
    exact (F.gauge_inv X hX.1 z ⟨hz, hX.2⟩ _ (hmemR X) w₁ hw₁G).symm
  -- `𝗌(RB_j) = 𝗌(B_j) = Σ_z𝐄(U, z)`
  have h3 : polPhi S cj F.E RB = polPhi S cj F.E Bj :=
    polPhi_iso_ball G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱb hM hβd hj1 hj cj hα₀ hα₁ F (hFi F).1 P ht Bj hBi
  rw [h1, h2, h3, hsum F]

end RetainedSmallField
end CoreLean

end
