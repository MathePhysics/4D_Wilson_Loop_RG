module

public import CoreLean.StepOldInv
public import CoreLean.StepPairMin
public import CoreLean.StepFullSeq
public import CoreLean.StepMinIso

@[expose] public section

/-! # The backgrounds along the path of data `e^{isB}`

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The covariance": the identity of the exponentials of the two sums
holds for all small data, and the sums are compared along the path `s ↦ e^{isB}`, `0 ≤ s ≤ 1`, from the trivial data to the
given data. This file has the backgrounds of the steps on this path (`data_path`), for the sequences with
`Ω_1 = ⋯ = Ω_{n+1} = 𝕋` and a small `𝔤`-valued `B` on the bonds of `T^{(n+1)}`:
* the step data `D_s` for `e^{isB}`, whose backgrounds `U_s` are continuous in `s`;
* for an isometry `r` which maps `T^{(n+1)}` onto itself, step data with the background `rU_s`; and `rU_0 = U_0`;
* the pairs of `U_s` and `rU_s` lie in the spaces with small radii (`lem:minimal-sums`(i), (iii));
* a minimal configuration for `e^{iB}` is a transform of `U_1` by a gauge transformation with values in `G`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages RetainedUnit AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A minimal configuration for small real data**: `W` is a minimal configuration of the sequence whose domains `Ω_1, …, Ω_j` are the torus
for data `e^{iB}` with `B` real and `‖B‖_∞ ≤ ε`. -/
def SmallMin {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (aV0 : ℝ) (j : ℕ) (hj : j ≤ S.k) (ε : ℝ)
    (W : Config N (SequenceAverages.N0 S)) : Prop :=
  ∃ B : LBond (fullSeq S j hj) → Mat, (∀ c, B c ∈ G.lie) ∧ (∀ c, ‖B c‖ ≤ ε) ∧
    MinimalField (fullSeq S j hj) hG aV0 (fun c => expU (Complex.I • B c)) W

theorem SmallMin.mono {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {aV0 : ℝ} {j : ℕ} {hj : j ≤ S.k} {ε ε' : ℝ} (h : ε ≤ ε')
    {W : Config N (SequenceAverages.N0 S)} (hW : SmallMin hG S aV0 j hj ε W) : SmallMin hG S aV0 j hj ε' W :=
  let ⟨B, h1, h2, h3⟩ := hW
  ⟨B, h1, fun c => (h2 c).trans h, h3⟩

/-- **The pairs of the minimal configurations for small real data lie in every class of pairs** (`lem:minimal-sums`(i)). -/
theorem smallMin_classes (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : Config N (SequenceAverages.N0 S), SmallMin hG S Q.P.aV0 j hj ε W →
      ∀ X, InClasses Q j X α₀ α₁ (currentPair S hG X W) := by
  obtain ⟨a₆, κ, ha₆, hκ, H⟩ := minimal_pairs_mem G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, ha₆, fun S Q hSL hSame hϱ hM hβd j hj1 hj α₀ α₁ hα₀ hα₁ hα₀a hα₁a => ?_⟩
  obtain ⟨c⟩ := zone_chart_univ hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj
  have hy : 0 < min (κ * min α₀ α₁) (Q.P.C_d * cubeEps S Q) := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; have := lt_min hα₀ hα₁
    unfold cubeEps; positivity
  refine ⟨_, half_pos hy, fun W ⟨B, hB, hBn, hW⟩ X => ?_⟩
  have e : (fun c' => expU (Complex.I • dataL hG _ (fun cb => ⟨B (zoneFullBond S Q hj cb), GaugeGroup.lie_subset_lieC (hB _)⟩)
      ((zoneFullBond S Q hj).symm c'))) = fun c' => expU (Complex.I • B c') := funext fun c' => by
    rw [dataL_apply]
    show expU (Complex.I • B (zoneFullBond S Q hj ((zoneFullBond S Q hj).symm c'))) = _
    rw [Equiv.apply_symm_apply]
  exact H S Q hSL hSame hϱ hM hβd hj1 hj c hα₀ hα₁ hα₀a hα₁a (fun cb => ⟨B (zoneFullBond S Q hj cb), GaugeGroup.lie_subset_lieC (hB _)⟩)
    (fun cb => hB _) (((pi_norm_le_iff_of_nonneg (half_pos hy).le).2 fun cb => hBn _).trans_lt (half_lt_self hy)) W (e ▸ hW) X

/-- **The backgrounds along the path of data** (see the module documentation). -/
theorem data_path (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {aV0 aV1 B₃ εBF : ℝ} (hB₃1 : 1 ≤ B₃) (hData : StepDataExist hG R₀.L aV0 aV1 B₃ εBF) :
    ∃ (m R : ℕ) (a₆ : ℝ), 0 < a₆ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → m ≤ S.mM → R ≤ S.L ^ (S.mM - m) →
      27 ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k), (∀ i ≤ n + 1, S.Ω i = univ) → (∀ i, n + 1 < i → S.Ω i = ∅) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → ∀ e : ℝ, 0 < e →
    ∃ ε : ℝ, 0 < ε ∧
    ∀ B : LBond (fullSeq S (n + 1) hn) → Mat, (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
    ∃ D : ℝ → StepData hG S aV0 aV1 B₃ εBF, (Continuous fun s => (D s).U) ∧ (∀ s, (D s).ε₁ ≤ e) ∧
      (∀ s, ∃ β : Form1 N (nn (hS S) S.mT S.k (n + 1)), (∀ μ x, β μ x ∈ G.lie) ∧ ‖β‖ ≤ e ∧
        ∀ μ x, averaged S (D s).U (n + 1) μ x = expU (Complex.I • β μ x)) ∧
      (∀ s, (∀ X, InClasses Q (n + 1) X α₀ α₁ (currentPair S hG X (D s).U)) ∧ SmallMin hG S Q.P.aV0 (n + 1) hn e (D s).U) ∧
      (∀ U : Config N (SequenceAverages.N0 S),
        MinimalField (fullSeq S (n + 1) hn) hG Q.P.aV0 (fun c => expU (Complex.I • B c)) U →
        ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧ U = (D 1).U.gauge w) ∧
      (∀ U : Config N (SequenceAverages.N0 S), MinimalField (fullSeq S (n + 1) hn) hG Q.P.aV0 (fun _ => 1) U →
        ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧ U = (D 0).U.gauge w) ∧
      ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 S)), S.ef t ∈ S.TL (n + 1) →
        P.config t (D 0).U = (D 0).U ∧
        ∀ s, ((∀ X, InClasses Q (n + 1) X α₀ α₁ (currentPair S hG X (P.config t (D s).U))) ∧
            SmallMin hG S Q.P.aV0 (n + 1) hn e (P.config t (D s).U)) ∧
          ∃ D' : StepData hG S aV0 aV1 B₃ εBF, D'.ε₁ ≤ e ∧ D'.U = P.config t (D s).U := by
  classical
  have hB₃ : 0 < B₃ := zero_lt_one.trans_le hB₃1
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hh : 1 ≤ hS R₀ := by have := SequenceAverages.L_eq R₀; have := R₀.three_le_L; omega
  have haP : 0 < P₀.aV0 := by have h := hP₀; exact h.2.2.2.1
  obtain ⟨m₀, R₀', a₀, ha₀, hAvG⟩ := SignedPerm.step_minimal_iso hG hGc hconn R₀ hB₃1 hData
  obtain ⟨m₁, R₁, a₁, ha₁, hEx⟩ := hData
  obtain ⟨m₂, R₂, a₂, ha₂, hAx⟩ := SignedPerm.axial_minimiser_iso hG hGc hconn R₀
  obtain ⟨m₃, R₃, hCt⟩ := axial_minimiser_continuousOn hG hGc hconn R₀
  obtain ⟨a₃, ha₃, hCt⟩ := hCt P₀.aV0 haP
  obtain ⟨cP, hcP, hPlaqData⟩ := regularData_of_plaq G hGc (hS R₀) hh
  obtain ⟨r₄, C₄, hr₄, hC₄, hMv⟩ := retained_background_moved_data_regular G hGc R₀.L
  obtain ⟨a₅, ha₅, hPM⟩ := pair_minimal_of_critical G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆, κs, K, κ', ρ', ρr, ha₆, hκs, hK, hκ', hρ', hρr, H⟩ := minimal_sums_complete G hG hGc hconn R₀ P₀ hP₀
  have hC₄0 : 0 < C₄ := by linarith only [hC₄]
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  have hL2 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ 2 := one_le_pow₀ hL1
  refine ⟨max (max m₀ m₁) (max m₂ m₃) + 2, max (max R₀' R₁) (max R₂ R₃), a₆, ha₆, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hm hR hR27 h10 n hn hΩ hΩ' α₀ α₁ hα₀ hα₁ hα₀a hα₁a e he
  -- the constant of the regularity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * ((R₀.L : ℝ) ^ 2 * B₃) := ⟨_, rfl⟩
  have hLB : 1 ≤ (R₀.L : ℝ) ^ 2 * B₃ := one_le_mul_of_one_le_of_one_le hL2 hB₃1
  have hA1 : 1 ≤ A := by rw [hA]; linarith only [hLB]
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  obtain ⟨x, hx, hx1, hx2, hx3⟩ : ∃ x : ℝ, 0 < x ∧ A * x ≤ min e (min a₁ a₂) ∧ B₃ * (A * x) ≤ min (min a₀ a₂) (min a₃ a₅) ∧
      A * x ≤ cP := by
    refine ⟨min (min e (min a₁ a₂) / A) (min (min (min a₀ a₂) (min a₃ a₅) / (B₃ * A)) (cP / A)), by positivity, ?_, ?_, ?_⟩
    · exact (le_div_iff₀' hA0).1 (min_le_left _ _)
    · rw [← mul_assoc]
      exact (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀' hA0).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hxA : x ≤ A * x := le_mul_of_one_le_left hx.le hA1
  have hBx : B₃ * x ≤ B₃ * (A * x) := mul_le_mul_of_nonneg_left hxA hB₃.le
  have hxB : x ≤ B₃ * x := le_mul_of_one_le_left hx.le hB₃1
  obtain ⟨hxe, hx1'⟩ := le_min_iff.1 hx1
  obtain ⟨hxa₁, hxa₂⟩ := le_min_iff.1 hx1'
  obtain ⟨hx2', hx2''⟩ := le_min_iff.1 hx2
  obtain ⟨hBa₀, hBa₂⟩ := le_min_iff.1 hx2'
  obtain ⟨hBa₃, hBa₅⟩ := le_min_iff.1 hx2''
  -- the sizes of the data
  have hm0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hr0 : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  have hK1 : 0 < K + 1 := by linarith only [hK]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = min (min (κs * min α₀ α₁) (Q.P.C_d * cubeEps S Q))
      (min (min ρr (Q.P.C_d * cubeEps S Q)) (min (min (κ' * min α₀ α₁) ρ') (Q.P.C_d * cubeEps S Q / (K + 1)))) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ min (κs * min α₀ α₁) (Q.P.C_d * cubeEps S Q) := hy.trans_le (min_le_left _ _)
  have hy2 : y ≤ min ρr (Q.P.C_d * cubeEps S Q) := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy3 : y ≤ min (min (κ' * min α₀ α₁) ρ') (Q.P.C_d * cubeEps S Q / (K + 1)) :=
    hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε, hε, hεy, hεe, hεr, hεx⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < y ∧ ε ≤ e ∧ ε ≤ r₄ ∧ C₄ * ε ≤ x := by
    refine ⟨min (y / 2) (min e (min r₄ (x / C₄))), by positivity, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (half_lt_self hy0)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀' hC₄0).1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ε, hε, fun B hB hBn => ?_⟩
  -- the sequence
  have hRge : ∀ {m' R' : ℕ}, m' + 2 ≤ S.mM → R' ≤ max (max R₀' R₁) (max R₂ R₃) →
      max (max m₀ m₁) (max m₂ m₃) + 2 ≥ m' → R' ≤ S.L ^ (S.mM - m') := fun h1 h2 h3 =>
    (h2.trans hR).trans (Nat.pow_le_pow_right S.Lpos (by omega))
  have hR0 : R₀' ≤ S.L ^ (S.mM - m₀) := hRge (by omega) (le_max_of_le_left (le_max_left _ _)) (by omega)
  have hR1 : R₁ ≤ S.L ^ (S.mM - m₁) := hRge (by omega) (le_max_of_le_left (le_max_right _ _)) (by omega)
  have hR2 : R₂ ≤ S.L ^ (S.mM - m₂) := hRge (by omega) (le_max_of_le_right (le_max_left _ _)) (by omega)
  have hR3 : R₃ ≤ S.L ^ (S.mM - m₃) := hRge (by omega) (le_max_of_le_right (le_max_right _ _)) (by omega)
  have hRM2 : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    calc 2 * S.L ≤ S.L * S.L := Nat.mul_le_mul_right _ (by have := S.three_le_L; omega)
      _ = S.L ^ 2 := (sq _).symm
      _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos (by omega)
      _ ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ S.one_le_R
  have hΩe : S.Ω = (fullSeq S (n + 1) hn).Ω := full_Ω hn hΩ hΩ'
  have hΩo : (oldSeq S (n + 1)).Ω = (fullSeq S (n + 1) hn).Ω :=
    full_Ω (S := oldSeq S (n + 1)) hn (fun i hi => (oldSeq_Ω_le S hi).trans (hΩ i hi)) fun i hi => oldSeq_Ω_gt S hi
  have hbd : ∀ μ (z : Site (nn (hS S) S.mT S.k (n + 1))), SequenceIndex.IsLayerBond (fullSeq S (n + 1) hn) (n + 1, levelPoint S (n + 1) z, μ) :=
    fun μ z => (layerBond_full (S := oldSeq S (n + 1)) hn hΩo).1 (SignedPerm.old_bond hn hΩ μ z)
  have hsc : ∀ c : LBond S, c.val.1 ≤ n + 1 := fun c => by
    by_contra h
    have h1 := c.property.2.2.1
    rw [hΩ' _ (not_le.1 h)] at h1
    exact h1.elim (Set.notMem_empty _) (Set.notMem_empty _)
  -- the path of the data
  obtain ⟨cl, hcl, hcl0, hcl1, hclc⟩ : ∃ cl : ℝ → ℝ, (∀ s, 0 ≤ cl s ∧ cl s ≤ 1) ∧ cl 0 = 0 ∧ cl 1 = 1 ∧ Continuous cl :=
    ⟨fun s => max 0 (min 1 s), fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      by show max (0 : ℝ) (min 1 0) = 0; rw [min_eq_right zero_le_one, max_self],
      by show max (0 : ℝ) (min 1 1) = 1; rw [min_self, max_eq_right zero_le_one],
      continuous_const.max (continuous_const.min continuous_id)⟩
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℝ → LBond (fullSeq S (n + 1) hn) → Mat, Bs = fun s c => (cl s : ℝ) • B c := ⟨_, rfl⟩
  have hBsl : ∀ s c, Bs s c ∈ G.lie := fun s c => by rw [hBs]; exact G.smul_mem_lie (hB c) (cl s)
  have hBsn : ∀ s c, ‖Bs s c‖ ≤ ε := fun s c => by
    rw [hBs]
    show ‖cl s • B c‖ ≤ ε
    rw [norm_smul, Real.norm_of_nonneg (hcl s).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hcl s).2).trans (hBn c)
  obtain ⟨V, hV⟩ : ∃ V : ℝ → LBond S → GLN, V = fun s c => expU (Complex.I • Bs s ⟨c.val, (layerBond_full hn hΩe).1 c.2⟩) :=
    ⟨_, rfl⟩
  have hVreg : ∀ s, (∀ c, V s c ∈ G.carrier) ∧ RegularData S (V s) x := fun s => by
    have h1 : RegularData S (1 : LBond S → GLN) ε := fun j μ ν z _ => by
      have e1 : (plaq (dataAtLevel S (1 : LBond S → GLN) j) μ ν z : Mat) - 1 = 0 := by
        rw [dataAtLevel_one]
        have e0 : plaq (1 : Config N (nn (hS S) S.mT S.k j)) μ ν z = 1 := plaq_oneC μ ν z
        rw [e0, Units.val_one, sub_self]
      rw [e1, SupportCont.hs_zero]
      exact hε.le
    obtain ⟨h2, h3⟩ := hMv S hSL hRM2 1 ε hε.le hεr h1 (fun _ => G.carrier.one_mem)
      (fun c => Bs s ⟨c.val, (layerBond_full hn hΩe).1 c.2⟩) ((pi_norm_le_iff_of_nonneg hε.le).2 fun c => hBsn s _)
      fun c => hBsl s _
    have e2 : retainedBackgroundMovedData (1 : LBond S → GLN) (fun c => Bs s ⟨c.val, (layerBond_full hn hΩe).1 c.2⟩) = V s := by
      rw [hV]
      funext c
      show expU (Complex.I • Bs s ⟨c.val, (layerBond_full hn hΩe).1 c.2⟩) * 1 = _
      rw [mul_one]
    rw [e2] at h2 h3
    exact ⟨h2, fun j μ ν z hz => (h3 j μ ν z hz).trans hεx⟩
  have hVc : Continuous V := by
    rw [hV, hBs]
    exact continuous_pi fun c => continuous_expU.comp
      (show Continuous fun s => Complex.I • (cl s • B ⟨c.val, (layerBond_full hn hΩe).1 c.2⟩) from
        (hclc.smul continuous_const).const_smul Complex.I)
  have hEx' : ∀ (W : LBond S → GLN) (z : ℝ), (∀ c, W c ∈ G.carrier) → 0 ≤ z → z ≤ a₁ → RegularData S W z →
      ∃ D : StepData hG S aV0 aV1 B₃ εBF, D.V = W ∧ D.ε₁ = z :=
    hEx S hSL (by omega) (hR1.trans (Nat.le_mul_of_pos_left _ S.one_le_R)) h10 hRM2
  have hD₀ : ∀ W : Set.range V, ∃ D : StepData hG S aV0 aV1 B₃ εBF, D.V = W ∧ D.ε₁ = x := by
    rintro ⟨_, s, rfl⟩
    exact hEx' _ x (hVreg s).1 hx.le (hxA.trans hxa₁) (hVreg s).2
  choose D₀ hD₀V hD₀ε using hD₀
  obtain ⟨D, hD⟩ : ∃ D : ℝ → StepData hG S aV0 aV1 B₃ εBF, D = fun s => D₀ ⟨V s, s, rfl⟩ := ⟨_, rfl⟩
  have hDV : ∀ s, (D s).V = V s := fun s => by rw [hD]; exact hD₀V _
  have hDε : ∀ s, (D s).ε₁ = x := fun s => by rw [hD]; exact hD₀ε _
  have hDr : ∀ s, RegularField S hG (D s).U (B₃ * x) := fun s => hDε s ▸ (D s).U_regular
  have hDl : ∀ s, layerData S (D s).U = V s := fun s => (D s).minimal.1.2.trans (hDV s)
  -- the averages of the backgrounds are gauge fields
  have hAv : ∀ W : Config N (SequenceAverages.N0 S), RegularField S hG W (B₃ * x) → ∀ i ≤ n + 1, ∀ μ z, averaged S W i μ z ∈ G.carrier :=
    fun W hW => (hAvG S hSL (by omega) hR0 h10 hn hΩ hΩ' W (B₃ * x) (by positivity) (hBx.trans hBa₀) hW).1
  have hfl : ∀ s, layerData (fullSeq S (n + 1) hn) (D s).U = fun c => expU (Complex.I • Bs s c) := fun s => funext fun c => by
    have h := congrFun (hDl s) ⟨c.val, (layerBond_full hn hΩe).2 c.2⟩
    rw [hV] at h
    exact h
  have hfull : ∀ s, MinimalField (fullSeq S (n + 1) hn) hG Q.P.aV0 (fun c => expU (Complex.I • Bs s c)) (D s).U := fun s => by
    have h := hPM S Q hSL hSame hϱ hM (Nat.succ_pos n) hn (D s).U
      (regular_full hG hn hΩe (regularField_mono (hDr s) (hBx.trans hBa₅))) (critical_full hG hn hΩe (D s).critical)
      fun c => hAv _ (hDr s) c.val.1 (full_scale hn c).le _ _
    rwa [hfl s] at h
  have haQ : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have hmin : ∀ s, MinimalField S hG P₀.aV0 (V s) (D s).U := fun s => by
    have h := hfull s
    rw [← hfl s, haQ] at h
    have h' := (setΩ_transfer S (domOK_full S hn) hΩe
      fun Ω'' h'' => MinimalField (setΩ S Ω'' h'') hG P₀.aV0 (layerData (setΩ S Ω'' h'') (D s).U) (D s).U).2 h
    exact hDl s ▸ h'
  -- the continuity of the backgrounds
  have hcont : Continuous fun s => (D s).U := by
    obtain ⟨Uf, hUf⟩ : ∃ Uf : (LBond S → GLN) → Config N (SequenceAverages.N0 S),
        Uf = fun W => if h : W ∈ Set.range V then (D₀ ⟨W, h⟩).U else 1 := ⟨_, rfl⟩
    have hUV : ∀ s, Uf (V s) = (D s).U := fun s => by
      rw [hUf, hD]
      exact dite_eq_left ⟨s, rfl⟩
    have h := hCt S hSL (by omega) hR3 hR27 h10 (Set.range V) Uf (by
      rintro _ ⟨s, rfl⟩
      rw [hUV s]
      refine ⟨(hVreg s).1, fun j μ ν z hz => ((hVreg s).2 j μ ν z hz).trans (hxB.trans (hBx.trans hBa₃)),
        regularField_mono (hDr s) (hBx.trans hBa₃), hmin s, (D s).critical, (D s).axial⟩)
    have h2 := h.comp_continuous hVc fun s => ⟨s, rfl⟩
    exact h2.congr hUV
  -- the averages at the last scale
  have hlast : ∀ s μ z, averaged S (D s).U (n + 1) μ z = expU (Complex.I • Bs s ⟨_, hbd μ z⟩) := fun s μ z => by
    have h : averaged S (D s).U (n + 1) μ (crd S (n + 1) (levelPoint S (n + 1) z)) = expU (Complex.I • Bs s ⟨_, hbd μ z⟩) :=
      congrFun (hfl s) ⟨_, hbd μ z⟩
    rwa [RetainedInteriorStraddling.levelCoordinates S hn z] at h
  -- the data on the bonds of the minimal sequences
  have hdat : ∀ s, ∃ β' : LBond (zoneT S Q univ (n + 1) hn) → G.lieCSubmodule hG, (∀ cb, (β' cb : Mat) ∈ G.lie) ∧ ‖β'‖ ≤ ε ∧
        (fun c' => expU (Complex.I • dataL hG _ β' ((zoneFullBond S Q hn).symm c'))) = fun c' => expU (Complex.I • Bs s c') := by
    intro s
    refine ⟨fun cb => ⟨Bs s (zoneFullBond S Q hn cb), GaugeGroup.lie_subset_lieC (hBsl s _)⟩, fun cb => hBsl s _,
      (pi_norm_le_iff_of_nonneg hε.le).2 fun cb => hBsn s _, funext fun c' => ?_⟩
    rw [dataL_apply]
    show expU (Complex.I • Bs s (zoneFullBond S Q hn ((zoneFullBond S Q hn).symm c'))) = _
    rw [Equiv.apply_symm_apply]
  obtain ⟨c⟩ := zone_chart_univ hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM (Nat.succ_pos n) hn
  obtain ⟨⟨ϱ, hϱe, -, -, -, hSp, -⟩, hIso, hOrb⟩ :=
    H S Q hSL hSame hϱ hM hβd (Nat.succ_pos n) hn c hα₀ hα₁ hα₀a hα₁a
  have hεϱ : ε < ϱ := hϱe ▸ hεy.trans_le hy1
  -- the minimal configurations for the data of the path
  have horb : ∀ s, ∀ U : Config N (SequenceAverages.N0 S),
      MinimalField (fullSeq S (n + 1) hn) hG Q.P.aV0 (fun c => expU (Complex.I • Bs s c)) U →
      ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧ U = (D s).U.gauge w := fun s U hU => by
    obtain ⟨β', hβl, hβn, hβe⟩ := hdat s
    have h := hfull s
    rw [← hβe] at h
    have hU' := hU
    rw [← hβe] at hU'
    obtain ⟨w₁, hw₁, h₁⟩ := (hOrb le_rfl hn c β' hβl (hβn.trans_lt (hεy.trans_le hy3)) _ h).1.1
    obtain ⟨w, hw, h₂⟩ := (hOrb le_rfl hn c β' hβl (hβn.trans_lt (hεy.trans_le hy3)) _ hU').1.1
    refine ⟨fun z => w z * (w₁ z)⁻¹, fun z => G.carrier.mul_mem (hw z) (G.carrier.inv_mem (hw₁ z)), ?_⟩
    have hg : ∀ E : Config N (SequenceAverages.N0 S), E.gauge w = (E.gauge w₁).gauge fun z => w z * (w₁ z)⁻¹ := fun E => by
      funext μ z
      simp only [Config.gauge]
      group
    exact h₂.trans ((hg _).trans (congrArg (fun W : Config N (SequenceAverages.N0 S) => W.gauge fun z => w z * (w₁ z)⁻¹) h₁.symm))
  refine ⟨D, hcont, fun s => (hDε s).trans_le (hxA.trans hxe), fun s => ?_, fun s => ⟨fun X => ?_, Bs s, hBsl s, fun c => (hBsn s c).trans hεe, hfull s⟩,
    fun U hU => ?_, fun U hU => ?_, fun P t ht => ⟨?_, fun s => ⟨?_, ?_⟩⟩⟩
  · refine ⟨fun μ z => Bs s ⟨_, hbd μ z⟩, fun μ z => hBsl s _, ?_, hlast s⟩
    exact (pi_norm_le_iff_of_nonneg he.le).2 fun μ => (pi_norm_le_iff_of_nonneg he.le).2 fun z => (hBsn s _).trans hεe
  · -- the pairs of `U_s`
    obtain ⟨β', hβl, hβn, hβe⟩ := hdat s
    have h := hfull s
    rw [← hβe] at h
    exact hSp β' hβl (hβn.trans_lt hεϱ) _ h X
  · -- the minimal configurations for the given data
    have e1 : Bs 1 = B := by rw [hBs]; funext c; show cl 1 • B c = _; rw [hcl1, one_smul]
    exact horb 1 U (by rw [e1]; exact hU)
  · -- the minimal configurations for the trivial data
    have e0 : (fun c => expU (Complex.I • Bs 0 c)) = fun _ => (1 : GLN) := funext fun c => by
      rw [hBs]
      show expU (Complex.I • (cl 0 • B c)) = 1
      rw [hcl0, zero_smul, smul_zero, CoreLean.expU_zero]
    exact horb 0 U (by rw [e0]; exact hU)
  · -- the trivial data
    obtain ⟨hg, hu⟩ := hAx S hSL (by omega) hR2 h10 hn hΩ hΩ' (D 0).U (regularField_mono (hDr 0) (hBx.trans hBa₂)) P t ht
    have hV0 : ∀ c, V 0 c = 1 := fun c => by
      rw [hV, hBs]
      show expU (Complex.I • (cl 0 • B _)) = 1
      rw [hcl0, zero_smul, smul_zero, CoreLean.expU_zero]
    have hU1 : averaged S (D 0).U (n + 1) = 1 := funext fun μ => funext fun z => by
      have h := (congrFun (hDl 0) ⟨_, (layerBond_full hn hΩe).2 (hbd μ z)⟩).trans (hV0 _)
      change averaged S (D 0).U (n + 1) μ (crd S (n + 1) (levelPoint S (n + 1) z)) = 1 at h
      rwa [RetainedInteriorStraddling.levelCoordinates S hn z] at h
    have hrA := P.averaged_iso hn ht hg (n + 1) le_rfl
    have hdata : layerData S (P.config t (D 0).U) = V 0 := funext fun c' => by
      obtain ⟨⟨j, y, μ⟩, hc⟩ := c'
      obtain rfl : j = n + 1 := full_scale hn ⟨⟨j, y, μ⟩, (layerBond_full hn hΩe).1 hc⟩
      refine Eq.trans ?_ (hV0 _).symm
      show averaged S (P.config t (D 0).U) (n + 1) μ _ = 1
      rw [hrA, hU1]
      unfold SignedPerm.config
      simp only [Pi.one_apply, inv_one, ite_self]
    refine (hu (D 0).critical (D 0).axial (V 0) (hVreg 0).1 (fun j μ ν z hz => ((hVreg 0).2 j μ ν z hz).trans (hxA.trans hxa₂))
      hdata (D 0).U ⟨(D 0).minimal.1.1, hDl 0⟩ (regularField_mono (hDr 0) (hBx.trans hBa₂)) (D 0).critical (D 0).axial).symm
  · -- the pairs of `rU_s`
    obtain ⟨β', hβl, hβn, hβe⟩ := hdat s
    have h := hfull s
    rw [← hβe] at h
    have h2 := (hIso β' hβl (hβn.trans_lt (hεy.trans_le hy2)) ⟨P, t, ht⟩).1 _ h
    have hRl : ∀ cb, (isoData P (zoneT S Q univ (n + 1) hn) (zone_isoData S Q hn P ht) β' cb : Mat) ∈ G.lie := fun cb' => by
      obtain ⟨cb, rfl⟩ := (P.lbEquiv (zoneT S Q univ (n + 1) hn) (zone_isoData S Q hn P ht)).surjective cb'
      have e := isoData_lbImg P (zoneT S Q univ (n + 1) hn) (zone_isoData S Q hn P ht) β' cb
      show ((isoData P (zoneT S Q univ (n + 1) hn) (zone_isoData S Q hn P ht) β'
        (P.lbImg (zoneT S Q univ (n + 1) hn) (zone_isoData S Q hn P ht) cb) : G.lieCSubmodule hG) : Mat) ∈ G.lie
      rw [e]
      unfold lbSign
      split_ifs
      · rw [Submodule.coe_smul, neg_one_smul]; exact G.neg_mem_lie (hβl cb)
      · rw [Submodule.coe_smul, one_smul]; exact hβl cb
    refine ⟨fun X => hSp _ hRl (((norm_isoData_le _ _ _ β').trans hβn).trans_lt hεϱ) _ h2 X, _, fun c' => ?_, fun c' => ?_, h2⟩
    · rw [dataL_apply]; exact hRl _
    · rw [dataL_apply]
      exact (norm_le_pi_norm (isoData P (zoneT S Q univ (n + 1) hn) (zone_isoData S Q hn P ht) β') _).trans (((norm_isoData_le _ _ _ β').trans hβn).trans hεe)
  · -- the step data at `rU_s`
    obtain ⟨-, hu⟩ := hAx S hSL (by omega) hR2 h10 hn hΩ hΩ' (D s).U (regularField_mono (hDr s) (hBx.trans hBa₂)) P t ht
    have hrU : RegularField S hG (P.config t (D s).U) (B₃ * x) := P.regularField_iso hComplex hΩ hΩ' t (hDr s)
    have hAx2 : 2 * ((S.L : ℝ) ^ 2 * (B₃ * x)) = A * x := by rw [hA, hSL]; ring
    have hreg := hPlaqData S (hS_eq_of_L hSL) hRM2 (P.config t (D s).U) hrU.1 (B₃ * x) (by positivity)
      (by have h0 : 0 ≤ (S.L : ℝ) ^ 2 * (B₃ * x) := by positivity
          linarith only [hAx2, h0, hx3])
      (fun i μ ν z hμν hP => by
        by_cases hi : i ≤ S.k
        · exact (hrU.2 i hi).1 μ ν z hμν hP
        · have h := hP.1
          rw [Set.mem_preimage, S.Ω_top i (not_le.1 hi)] at h
          exact absurd h (Set.notMem_empty _))
    rw [hAx2] at hreg
    have hG' : ∀ c, layerData S (P.config t (D s).U) c ∈ G.carrier := fun c => hAv _ hrU c.val.1 (hsc c) _ _
    obtain ⟨D', hD'V, hD'ε⟩ := hEx' _ (A * x) hG' (by positivity) hxa₁ hreg
    have hD'r : RegularField S hG D'.U (B₃ * (A * x)) := hD'ε ▸ D'.U_regular
    refine ⟨D', hD'ε.trans_le hxe, ?_⟩
    exact hu (D s).critical (D s).axial _ hG' (fun j μ ν z hz => (hreg j μ ν z hz).trans hxa₂) rfl D'.U
      ⟨D'.minimal.1.1, D'.minimal.1.2.trans hD'V⟩ (regularField_mono hD'r hBa₂) D'.critical D'.axial

end RetainedSmallField
end CoreLean

end

end
