module

public import CoreLean.NearDataMap
public import CoreLean.NearTorusCube2
public import CoreLean.NearActionV
public import CoreLean.P3B29e
public import CoreLean.P3B13a
public import CoreLean.LP3a
public import CoreLean.LP4i

@[expose] public section

/-! # The data map at the trivial data, on the retained bonds, and at real data

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "`𝓑(B)` … holomorphic in `B`,
vanishing at `B = 0`".

* `cube2_far`: the cube `□^{∼2}` lies at the distance `3s ≥ ½Ma_n` from the complement of `□₀ = □^{∼5}` (`s` the
  side of the step), the hypothesis of `prop:near-derivatives` for its subsets.
* `calB_zero`: `𝓑(0) = 0`, the configuration of the chart at `0` being trivial (`supportDeviation_self`).
* `calB_data`: on the retained bonds of the layers of `□₀`, `e^{i𝓑(B)}V₀ = M^i(e^{ia₀𝓗(B)})`: the exponential of the
  principal logarithm is its argument (`exp_principalLog`), and the data of the moved trivial configuration on the
  support are those of `e^{ia₀𝓗(B)}` (`supportSetting_restricted_data`).
* `calB_small`: `‖𝓑(B)‖ ⩽ (M/ρ)‖B‖`, by Schwarz's lemma.
* `calB_real`: `𝓑(B) ∈ 𝔤` for small real `B`.
* `cube2_far`, `zoneH_zero'`, `calB_zero`, `supportMove_zoneE`, `calB_data`, `calB_small`, `calB_real`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **`□^{∼2}` lies at the distance `½Ma_n` from the complement of `□₀`.** -/
lemma cube2_far (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    ∀ p ∈ cube2 S n k, ∀ w ∉ cube0 S n k, gridSide S (S.L ^ S.mM) n / 2 ≤ dist p w := by
  intro p hp w hw
  have h2 : cube2 S n k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hn k 2
  rw [h2, mem_cell] at hp
  rw [cube0_eq_cell S hn k, mem_cell] at hw
  push Not at hw
  push_cast at hp hw
  rw [gridSide_eq_stepSide, dist_eq_norm]
  have hs : 0 < stepSide S n := by rw [← gridSide_eq_stepSide]; exact gridSide_pos S S.mM n
  have htri : ‖w - cornerPt S n k‖ ≤ ‖p - w‖ + ‖p - cornerPt S n k‖ := by
    have e : w - cornerPt S n k = -(p - w) + (p - cornerPt S n k) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

variable {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
  {hj : j ≤ S.k}

/-- The field of a chart at `0` vanishes. -/
lemma zoneH_zero' {Z : Set (Tor (ellT S.L S.mT))} (c : ZoneChart S Q Z j hj) :
    zoneH c (0 : LBond (zoneT S Q Z j hj) → Mat) = 0 := c.move.1

/-- **`𝓑(0) = 0`.** -/
lemma calB_zero (c_u : ZoneChart S Q univ j hj) : calB (k := k) c_u 0 = 0 := by
  unfold calB
  have h0 : (fun b : supportBondSet (zoneT S Q (cube0 S n k) j hj)
      (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k) =>
      zoneH c_u (dataL hG _ (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)) b.val.1 b.val.2) = 0 := by
    funext b
    rw [map_zero, zoneH_zero']
    rfl
  have hU : supportMove (zoneOne S Q (cube0 S n k) j hj) 0 = zoneOne S Q (cube0 S n k) j hj := by
    funext b
    simp only [supportMove, Pi.zero_apply, smul_zero, expU_zero, one_mul]
  rw [h0, hU]
  exact supportDeviation_self _

/-- The moved trivial configuration on the support is the restriction of `e^{ia₀𝓗(B)}`. -/
lemma supportMove_zoneE (c_u : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    supportMove (zoneOne S Q (cube0 S n k) j hj)
        (fun b => zoneH c_u (dataL hG _ B) b.val.1 b.val.2) =
      restrictSupport (zoneT S Q (cube0 S n k) j hj) (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k)
        (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj))) := by
  funext b
  have h1 : supportedConfigValue (zoneT S Q univ j hj) (SeqDom.ef (zoneT S Q univ j hj) ⁻¹' univ)
      (zoneOne S Q univ j hj) b.val.1 b.val.2 = 1 := by
    exact (congrFun (congrFun (zoneOne_value S Q univ hj) _) _).trans rfl
  show expU ((Complex.I * aC (zoneT S Q (cube0 S n k) j hj)) • zoneH c_u (dataL hG _ B) b.val.1 b.val.2) * 1 =
    expU (Complex.I • (aC (zoneT S Q univ j hj) • zoneH c_u (dataL hG _ B)) b.val.1 b.val.2) *
      supportedConfigValue (zoneT S Q univ j hj) (SeqDom.ef (zoneT S Q univ j hj) ⁻¹' univ)
        (zoneOne S Q univ j hj) b.val.1 b.val.2
  rw [h1, show (aC (zoneT S Q univ j hj) • zoneH c_u (dataL hG _ B)) b.val.1 b.val.2 =
    aC (zoneT S Q univ j hj) • zoneH c_u (dataL hG _ B) b.val.1 b.val.2 from rfl, smul_smul]
  rfl

/-- **The data of `e^{ia₀𝓗(B)}` on the retained bonds are `e^{i𝓑(B)}V₀`.** -/
lemma calB_data (c_u : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
    (hcol : SupportCollar (zoneT S Q (cube0 S n k) j hj)
      (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k))
    (hRM : 2 * (zoneT S Q (cube0 S n k) j hj).L ≤
      (zoneT S Q (cube0 S n k) j hj).R * (zoneT S Q (cube0 S n k) j hj).L ^ (zoneT S Q (cube0 S n k) j hj).mM)
    (hdef : SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
      (cube0 S n k) (zoneOne S Q (cube0 S n k) j hj)
      (supportMove (zoneOne S Q (cube0 S n k) j hj) fun b => zoneH c_u (dataL hG _ B) b.val.1 b.val.2)) :
    ∀ cb ∈ retainedLayerBonds (zoneT S Q (cube0 S n k) j hj)
        ((zoneT S Q (cube0 S n k) j hj).ef '' ((zoneT S Q (cube0 S n k) j hj).ef ⁻¹' cube0 S n k)),
      layerData (zoneT S Q (cube0 S n k) j hj)
          (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj))) cb =
        retainedBackgroundMovedData (zoneV0 S Q (cube0 S n k) j hj) (calB (k := k) c_u B) cb := by
  classical
  intro cb hcb
  have hexp := exp_principalLog (hdef cb hcb)
  unfold retainedBackgroundMovedData calB supportDeviation
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcb)]
  refine Units.ext ?_
  rw [Units.val_mul, expU_val, smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
    one_smul, hexp]
  unfold supportDeviationMatrix
  rw [mul_assoc, ← Units.val_mul, show (supportData hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P
      Q.m₁_le (cube0 S n k) (zoneOne S Q (cube0 S n k) j hj) cb)⁻¹ * zoneV0 S Q (cube0 S n k) j hj cb = 1 from
      inv_mul_cancel _, Units.val_one, mul_one, supportMove_zoneE]
  exact congrArg Units.val (supportSetting_restricted_data (zoneT S Q (cube0 S n k) j hj) _ hcol hRM
    (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj))) cb hcb).symm

/-- **The Schwarz bound of `𝓑`.** -/
lemma calB_small (c_u : ZoneChart S Q univ j hj) {ρ M : ℝ}
    (hAn : ∀ B, ‖B‖ < ρ → AnalyticAt ℂ (calB (k := k) c_u) B) (hbd : ∀ B, ‖B‖ < ρ → ‖calB (k := k) c_u B‖ ≤ M) :
    ∀ B, ‖B‖ < ρ → ‖calB (k := k) c_u B‖ ≤ M / ρ * ‖B‖ := by
  intro B hB
  have hd : DifferentiableOn ℂ (calB (k := k) c_u) (ball 0 ρ) := fun B' hB' =>
    (hAn B' (mem_ball_zero_iff.1 hB')).differentiableAt.differentiableWithinAt
  have h := SchwarzCauchy.schwarz_one hd (K := M) (fun y hy => by
    rw [calB_zero, sub_zero]; exact hbd y (mem_ball_zero_iff.1 hy)) (mem_ball_zero_iff.2 hB)
  rwa [calB_zero, sub_zero, sub_zero] at h

open Classical in
/-- **`𝓑(B) ∈ 𝔤` for small real `B`**: the deviation of a configuration with values in `G` and small plaquettes
(`torus_zoneE_facts`, `plaq_restrict_eq'`, `layerData_mem`) which is small (`calB_small`) lies in `𝔤`
(`supportDeviation_mem_lie`). -/
theorem calB_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r : ℝ, 0 < r ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c_u : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
      (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < r → ∀ cb, calB (k := k) c_u B cb ∈ G.lie := by
  classical
  obtain ⟨ρ, M, hρ, hM, hCB⟩ := calB_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rZ, CZ, hrZ, hCZ, -, hZE⟩ := torus_zoneE_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rl, hrl, hlie⟩ := supportDeviation_mem_lie G hGc
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨clm, hclm, hLM⟩ := layerData_mem G hGc (hS R₀) hh
  have hL2 : (0 : ℝ) < (R₀.L : ℝ) ^ 2 := pow_pos (by exact_mod_cast R₀.Lpos) 2
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = min ρ (min rZ (min (rl * ρ / (M + 1)) (clm / ((R₀.L : ℝ) ^ 2 * (CZ + 1))))) :=
    ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrd]; exact lt_min hρ (lt_min hrZ (lt_min (by positivity) (by positivity)))
  have hrρ : r ≤ ρ := by rw [hrd]; exact min_le_left _ _
  have hrZ' : r ≤ rZ := by rw [hrd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrl' : M / ρ * r ≤ rl := by
    have h1 : r ≤ rl * ρ / (M + 1) := by
      rw [hrd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc M / ρ * r ≤ M / ρ * (rl * ρ / (M + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = rl * (M / (M + 1)) := by field_simp
      _ ≤ rl * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hrl.le
      _ = rl := mul_one rl
  have hrc : (R₀.L : ℝ) ^ 2 * (CZ * r) ≤ clm := by
    have h1 : r ≤ clm / ((R₀.L : ℝ) ^ 2 * (CZ + 1)) := by
      rw [hrd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith only [h1, hCZ, hr, hL2]
  refine ⟨r, hr, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn hj c_u B hBl hBr
  obtain ⟨hρC, hBf⟩ := hCB S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u
  have hBρ : ‖B‖ < ρ := hBr.trans_le hrρ
  obtain ⟨-, -, -, hdef⟩ := hBf B hBρ
  have hsmall : ‖calB (k := k) c_u B‖ ≤ rl :=
    (calB_small c_u (fun B' hB' => (hBf B' hB').1) (fun B' hB' => (hBf B' hB').2.1) B hBρ).trans
      ((mul_le_mul_of_nonneg_left hBr.le (by positivity)).trans hrl')
  have hBd : ‖dataL hG _ B‖ = ‖B‖ := norm_dataL hG _ B
  -- the configuration of the torus chart: links in `G`, small plaquettes
  obtain ⟨-, hreg⟩ := hZE S Q hSL hSame hϱ hM hj1 hj c_u (dataL hG _ B) (fun cb => hBl cb)
    (by rw [hBd]; exact hBr.le.trans hrZ') (by rw [hBd]; exact hBρ.trans hρC)
  -- the minimal sequence of `□₀`
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, hempty, -⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj (cube0_isCubeUnion_lower S hn k hj1 (by omega))
  obtain ⟨hV0G, -, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj
    (cube0_isCubeUnion_lower S hn k hj1 (by omega))
  have hW₁ : ∀ x, x ∈ (zoneT S Q univ j hj).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT))) := fun _ => Set.mem_univ _
  have hlinks : ∀ μ x, (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 S)) μ x ∈ G.carrier :=
    fun μ x => hreg.1 ⟨(μ, x), ⟨trivial, trivial⟩⟩
  have hbd := hreg.2
  erw [supportedConfigValue_restrict_all _ hW₁] at hbd
  have hplaq : ∀ μ ν x, μ ≠ ν →
      hs (((plaq (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 S)) μ ν x : Matˣ) : Mat) - 1) ≤
        CZ * ‖B‖ * (a0 S / sp S.L S.k j) ^ 2 := by
    intro μ ν x _
    have hP : PlaqIn ((zoneT S Q univ j hj).ef ⁻¹' univ ∩ (zoneT S Q univ j hj).toDomSeq.Ω j) μ ν x := by
      have hall : ∀ y, y ∈ (zoneT S Q univ j hj).ef ⁻¹' univ ∩ (zoneT S Q univ j hj).toDomSeq.Ω j := fun y => by
        refine ⟨trivial, ?_⟩
        show _ ∈ (if j ≤ j then minimalDomain S Q.P.m₁ Q.mc univ j else ∅)
        rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl), minimalDomain_univ]
        trivial
      exact ⟨hall _, hall _, hall _, hall _⟩
    have h := (hbd j hj).1 μ ν x hP
    rw [hBd] at h
    exact h
  -- the data of the moved trivial configuration are in `G`
  have hdataG : ∀ cb, layerData (zoneT S Q (cube0 S n k) j hj)
      (supportedConfigValue (zoneT S Q (cube0 S n k) j hj) (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k)
        (supportMove (zoneOne S Q (cube0 S n k) j hj) fun b => zoneH c_u (dataL hG _ B) b.val.1 b.val.2)) cb ∈
        G.carrier := by
    rw [supportMove_zoneE]
    refine hLM (zoneT S Q (cube0 S n k) j hj) hTh _ hcol hRM _ ?_ (CZ * ‖B‖) (by positivity) ?_ ?_
    · intro μ x
      unfold supportedConfigValue
      split_ifs
      · exact hlinks _ _
      · exact G.carrier.one_mem
    · have : (zoneT S Q (cube0 S n k) j hj).L = R₀.L := hSL
      rw [this]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr.le hCZ) (by positivity)).trans hrc
    · intro i μ ν x hμν hP
      have hij : i ≤ j := by
        by_contra hlt'
        have h1 := hP.1.1
        rw [show (zoneT S Q (cube0 S n k) j hj).Ω i = ∅ from hempty i (by omega)] at h1
        exact h1
      have hpe := plaq_restrict_eq' (zoneT S Q (cube0 S n k) j hj)
        ((zoneT S Q (cube0 S n k) j hj).ef ⁻¹' cube0 S n k)
        (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj)))
        ⟨hP.1.2, hP.2.1.2, hP.2.2.1.2, hP.2.2.2.2⟩
      erw [hpe]
      refine (hplaq μ ν x hμν).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have ha := a0_pos S
      have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
      have hsj : sp S.L S.k i ≤ sp S.L S.k j := sp_mono (S := S) hij
      have hsj0 : 0 < sp S.L S.k j := Lattices.sp_pos (k := S.k) S.Lpos j
      exact pow_le_pow_left₀ (div_pos ha hsj0).le (div_le_div_of_nonneg_left ha.le hsi hsj) 2
  exact hlie hdef hdataG hV0G hsmall

end RetainedSmallField
end CoreLean

end
