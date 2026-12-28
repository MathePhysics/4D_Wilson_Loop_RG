module

public import CoreLean.StepIso
public import CoreLean.StepIsoCoords
public import CoreLean.CubeCovGc
public import CoreLean.StepDataExist
public import CoreLean.RAF3
public import CoreLean.RAF6
public import CoreLean.RAF10
public import CoreLean.RAF28
public import CoreLean.LABoxTermBg

@[expose] public section

/-! # The minimal configurations `U_n` of a step under the isometries

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The covariance": on a sequence with `Ω_1 = ⋯ = Ω_{n+1} = 𝕋` let `U` be
regular and `r` an isometry of the torus onto itself which maps `T^{(n+1)}` onto itself. Then `M^n(rU) = rM^n(U)`, and for
small `B'` there is a minimal configuration `U_n` for the data `e^{iB'}M^n(U)` such that `rU_n` is minimal for the data
`e^{i rB'}M^n(rU)` (`step_minimal_iso`): both are the minimal configurations in the axial gauge (`StepDataExist`), and these
correspond by `axial_minimiser_iso`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField
namespace SignedPerm

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedVariational RetainedUnit
  WalkLocal AverageHolo

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

section Full

variable {S : SeqDom} {n : ℕ}

/-- The bonds of the layers of the old sequence have the scale `n` if `Ω_1 = ⋯ = Ω_n = 𝕋`. -/
lemma old_scale (hΩ : ∀ i ≤ n, S.Ω i = Set.univ) (c : LBond (oldSeq S n)) : ¬ c.scale < n := fun h => by
  have h1 : c.val.2.1 ∉ (oldSeq S n).Ω (c.scale + 1) := c.property.2.2.2.1
  rw [oldSeq_Ω_le S (Nat.succ_le_of_lt h), hΩ _ (Nat.succ_le_of_lt h)] at h1
  exact h1 (Set.mem_univ _)

/-- Every bond of `T^{(n)}` is a bond of the layers of the old sequence. -/
lemma old_bond (hn : n ≤ S.k) (hΩ : ∀ i ≤ n, S.Ω i = Set.univ) (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k n)) :
    SequenceIndex.IsLayerBond (oldSeq S n) (n, levelPoint S n z, ν) := by
  have h1 : (oldSeq S n).Ω n = Set.univ := (oldSeq_Ω_le S le_rfl).trans (hΩ n le_rfl)
  have h2 : (oldSeq S n).Ω (n + 1) = ∅ := oldSeq_Ω_gt S (Nat.lt_succ_self n)
  exact ⟨hn, levelPoint_mem_lattice S hn z, Or.inl (by rw [h1]; trivial), by rw [h2]; exact Set.notMem_empty _,
    by rw [h2]; exact Set.notMem_empty _⟩

/-- The averages of a configuration with the moved data. -/
lemma averaged_of_moved (hn : n ≤ S.k) (hΩ : ∀ i ≤ n, S.Ω i = Set.univ) {U Un : Cfg[S]}
    {B' : Form1 N (nn (hS S) S.mT S.k n)} (h : layerData (oldSeq S n) Un = movedData S n U B') :
    averaged S Un n = moveC (averaged S U n) B' := by
  funext ν z
  have h1 := (congrFun h ⟨_, old_bond hn hΩ ν z⟩).trans
    (oldData_scale_n S n (layerData S U) (moveC (averaged S U n) B') ⟨_, old_bond hn hΩ ν z⟩ (old_scale hΩ _))
  change averaged S Un n ν (crd S n (levelPoint S n z)) = moveC (averaged S U n) B' ν (crd S n (levelPoint S n z)) at h1
  rwa [RetainedInteriorStraddling.levelCoordinates S hn z] at h1

/-- A configuration with the averages `e^{iB'}M^n(U)` has the moved data. -/
lemma moved_of_averaged (hΩ : ∀ i ≤ n, S.Ω i = Set.univ) {U Un : Cfg[S]}
    {B' : Form1 N (nn (hS S) S.mT S.k n)} (h : averaged S Un n = moveC (averaged S U n) B') :
    layerData (oldSeq S n) Un = movedData S n U B' := by
  rw [layerData_oldSeq]
  funext c
  unfold movedData
  rw [oldData_scale_n S n _ _ _ (old_scale hΩ _), oldData_scale_n S n _ _ _ (old_scale hΩ _), h]

end Full

/-- **The minimal configurations of a step under an isometry** (see the module documentation). -/
theorem step_minimal_iso {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) {aV0 aV1 B₃ εBF : ℝ} (hB₃1 : 1 ≤ B₃)
    (hData : StepDataExist hG R₀.L aV0 aV1 B₃ εBF) :
    ∃ (m R : ℕ) (a : ℝ), 0 < a ∧ ∀ S : SeqDom, S.L = R₀.L → m ≤ S.mM → R ≤ S.L ^ (S.mM - m) →
      10 * S.L ^ S.mM < S.L ^ S.mT → ∀ {n : ℕ}, n + 1 ≤ S.k → (∀ i ≤ n + 1, S.Ω i = Set.univ) → (∀ i, n + 1 < i → S.Ω i = ∅) →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ a → RegularField S hG U α → (∀ i ≤ n + 1, ∀ μ x, averaged S U i μ x ∈ G.carrier) ∧
      ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 S)), S.ef t ∈ S.TL (n + 1) →
        averaged S (P.config t U) n = P.config (levelTrans S n t) (averaged S U n) ∧
        ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → ‖B'‖ ≤ a →
          ∃ Un : Cfg[S], RegularField (oldSeq S n) hG Un (B₃ * (2 * ((S.L : ℝ) ^ 2 * α) + 8 * ‖B'‖)) ∧
            RegularField (oldSeq S n) hG (P.config t Un) (B₃ * (2 * ((S.L : ℝ) ^ 2 * α) + 8 * ‖B'‖)) ∧
            CriticalField (oldSeq S n) hG Un ∧ CriticalField (oldSeq S n) hG (P.config t Un) ∧
            MinimalField (oldSeq S n) hG aV0 (movedData S n U B') Un ∧
            MinimalField (oldSeq S n) hG aV0 (movedData S n (P.config t U)
              (RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) B')) (P.config t Un) := by
  have hB₃ : 0 < B₃ := zero_lt_one.trans_le hB₃1
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hh : 1 ≤ hS R₀ := by have := SequenceAverages.L_eq R₀; have := R₀.three_le_L; omega
  obtain ⟨m₁, R₁, a₁, ha₁, hEx⟩ := hData
  obtain ⟨m₂, R₂, a₂, ha₂, hAx⟩ := axial_minimiser_iso hG hGc hconn R₀
  obtain ⟨εR, hεR, hReg⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc (hS R₀) hh
  obtain ⟨cP, hcP, hPlaqData⟩ := regularData_of_plaq G hGc (hS R₀) hh
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  have hL2 : (0 : ℝ) < (R₀.L : ℝ) ^ 2 := by positivity
  -- the constant
  obtain ⟨e₀, he₀, he1, he2⟩ : ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ a₁ ∧ B₃ * e₀ ≤ a₂ :=
    ⟨min a₁ (a₂ / B₃), lt_min ha₁ (div_pos ha₂ hB₃), min_le_left _ _, by
      have h := mul_le_mul_of_nonneg_left (min_le_right a₁ (a₂ / B₃)) hB₃.le
      rwa [mul_div_cancel₀ _ hB₃.ne'] at h⟩
  obtain ⟨a, ha, h1, h2, h3, h4, h5⟩ : ∃ a : ℝ, 0 < a ∧ (R₀.L : ℝ) ^ 2 * a ≤ εR ∧ (R₀.L : ℝ) ^ 2 * a ≤ cP ∧ a ≤ a₂ ∧
      2 * ((R₀.L : ℝ) ^ 2 * a) + 8 * a ≤ e₀ ∧ a ≤ 1 := by
    have hd : (0 : ℝ) < 2 * (R₀.L : ℝ) ^ 2 + 8 := by positivity
    refine ⟨min (min (εR / (R₀.L : ℝ) ^ 2) (cP / (R₀.L : ℝ) ^ 2)) (min a₂ (min (e₀ / (2 * (R₀.L : ℝ) ^ 2 + 8)) 1)),
      by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · exact (le_div_iff₀' hL2).1 ((min_le_left _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀' hL2).1 ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have h := (le_div_iff₀' hd).1 (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _) :
        min (min (εR / (R₀.L : ℝ) ^ 2) (cP / (R₀.L : ℝ) ^ 2)) (min a₂ (min (e₀ / (2 * (R₀.L : ℝ) ^ 2 + 8)) 1)) ≤
          e₀ / (2 * (R₀.L : ℝ) ^ 2 + 8))
      linarith only [h]
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨max m₁ m₂ + 3, max R₁ R₂, a, ha, ?_⟩
  intro S hSL hm hR h10 n hn hΩ hΩ' U α hα0 hαa hU
  have hhS : hS S = hS R₀ := hS_eq_of_L hSL
  have hnk : n ≤ S.k := by omega
  have hΩn : ∀ i ≤ n, S.Ω i = Set.univ := fun i hi => hΩ i (by omega)
  have hm1 : m₁ ≤ S.mM := by omega
  have hR1 : R₁ ≤ S.L ^ (S.mM - m₁) :=
    ((le_max_left _ _).trans hR).trans (Nat.pow_le_pow_right S.Lpos (by omega))
  have hR2 : R₂ ≤ S.L ^ (S.mM - m₂) :=
    ((le_max_right _ _).trans hR).trans (Nat.pow_le_pow_right S.Lpos (by omega))
  have hReg' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εR := by rw [hhS]; exact hReg
  have hLα : (S.L : ℝ) ^ 2 * α ≤ (R₀.L : ℝ) ^ 2 * a := by rw [hSL]; exact mul_le_mul_of_nonneg_left hαa hL2.le
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have h3L := S.three_le_L
    calc 4 * S.L ≤ (S.L * S.L) * S.L := Nat.mul_le_mul_right _ (by
            calc 4 ≤ 3 * 3 := by norm_num
              _ ≤ S.L * S.L := Nat.mul_le_mul h3L h3L)
      _ = S.L ^ 3 := by ring
      _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos (by omega)
      _ ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ S.one_le_R
  have hRM2 : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hTL : (oldSeq S n).L = R₀.L := hSL
  have hT : ∀ i ≤ n, (oldSeq S n).Ω i = Set.univ := fun i hi => (oldSeq_Ω_le S hi).trans (hΩn i hi)
  have hT' : ∀ i, n < i → (oldSeq S n).Ω i = ∅ := fun i hi => oldSeq_Ω_gt S hi
  -- the averages of regular configurations
  have hAvg : ∀ W : Cfg[S], RegularField S hG W α → ∀ i ≤ n + 1, ∀ μ x, averaged S W i μ x ∈ G.carrier := fun W hW i hi μ x =>
    RetainedStraddlingRegularity.retained_average_mem_G_on_domain_bond S hG W hReg' hW hα0 (hLα.trans h1) hRM4 (hi.trans hn) x μ
      (Or.inl (by rw [hΩ i hi]; trivial))
  refine ⟨hAvg U hU, fun P t ht => ?_⟩
  obtain ⟨hgU, -⟩ := hAx S hSL (by omega) hR2 h10 hn hΩ hΩ' U
    (retained_regularField_mono hG S _ (hαa.trans h3) hU) P t ht
  have hrA : averaged S (P.config t U) n = P.config (levelTrans S n t) (averaged S U n) :=
    P.averaged_iso hn ht hgU n (Nat.le_succ n)
  have hrU : RegularField S hG (P.config t U) α := P.regularField_iso hComplex hΩ hΩ' t hU
  refine ⟨hrA, fun B' hB' hB'a => ?_⟩
  have htn : (oldSeq S n).ef t ∈ (oldSeq S n).TL n := TL_anti S (Nat.le_succ n) ht
  have hBn : ∀ (B : Form1 N (nn (hS S) S.mT S.k n)) μ x, ‖B μ x‖ ≤ ‖B‖ := fun B μ x =>
    (norm_le_pi_norm (B μ) x).trans (norm_le_pi_norm B μ)
  -- the step data for the old sequence and the moved data
  have hEx' : ∀ W : Cfg[S], RegularField S hG W α → ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B μ x ∈ G.lie) →
      ‖B‖ ≤ ‖B'‖ → ∃ D : StepData hG (oldSeq S n) aV0 aV1 B₃ εBF, D.V = movedData S n W B ∧
        D.ε₁ = 2 * ((S.L : ℝ) ^ 2 * α) + 8 * ‖B'‖ := fun W hW B hB hBb => by
    have hWT := regular_oldSeq (n := n) hW
    have hD := hPlaqData (oldSeq S n) hhS hRM2 W hW.1 α hα0 (hLα.trans h2) (fun i μ ν x hμν hP => by
      by_cases hi : i ≤ n
      · exact (hWT.2 i (hi.trans hnk)).1 μ ν x hμν hP
      · have h := hP.1
        rw [Set.mem_preimage, hT' i (not_le.1 hi)] at h
        exact absurd h (Set.notMem_empty _))
    have hChart : RetainedStraddlingRegularity.ParentAveragingChart S G W α :=
      parentChart_of_support hG (W := Set.univ) (fun _ _ _ _ => Set.mem_univ _) hReg' hW.1
        (regularField_baseBounds S W hα0 hW) hα0 (hLα.trans h1) hRM4
    have hmv := (supportedRegularData_univ_iff (oldSeq S n) _ _).1 (regularData_moved S (Nat.lt_of_succ_le hn) hRM4 W hChart
      (W := Set.univ) ((supportedRegularData_univ_iff (oldSeq S n) _ _).2 hD) B hB
      (b := ‖B'‖) (fun μ x => (hBn B μ x).trans hBb) (hB'a.trans h5) fun μ x _ => Or.inl (by rw [hΩ _ le_rfl]; trivial))
    have hVG : ∀ c, movedData S n W B c ∈ G.carrier := fun c => by
      unfold movedData
      rw [oldData_scale_n S n _ _ _ (old_scale hΩn _)]
      exact G.carrier.mul_mem (expU_mem_of_lie (hB _ _)) (hAvg W hW n (Nat.le_succ n) _ _)
    refine hEx (oldSeq S n) hTL hm1 (hR1.trans (Nat.le_mul_of_pos_left _ S.one_le_R)) h10 hRM2 _ _ hVG (by positivity) ?_ hmv
    refine (add_le_add (mul_le_mul_of_nonneg_left hLα zero_le_two) (mul_le_mul_of_nonneg_left hB'a (by norm_num))).trans (h4.trans he1)
  have hτ : ∀ μ x, RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) B' μ x ∈ G.lie :=
    P.isoForm_lie hG (levelTrans S n t) (hAvg U hU n (Nat.le_succ n)) hB'
  have hτn : ‖RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) B'‖ ≤ ‖B'‖ :=
    P.norm_isoForm_le' (levelTrans S n t) (hAvg U hU n (Nat.le_succ n)) B'
  obtain ⟨D, hDV, hDε⟩ := hEx' U hU B' hB' le_rfl
  obtain ⟨D', hDV', hDε'⟩ := hEx' (P.config t U) hrU _ hτ hτn
  have hεa : B₃ * (2 * ((S.L : ℝ) ^ 2 * α) + 8 * ‖B'‖) ≤ a₂ := by
    refine (mul_le_mul_of_nonneg_left ?_ hB₃.le).trans he2
    exact (add_le_add (mul_le_mul_of_nonneg_left hLα zero_le_two) (mul_le_mul_of_nonneg_left hB'a (by norm_num))).trans h4
  have hDr := D.U_regular
  rw [hDε] at hDr
  have hDr' := D'.U_regular
  rw [hDε'] at hDr'
  obtain ⟨hg, hu⟩ := hAx (oldSeq S n) hTL (by show m₂ ≤ S.mM; omega) hR2 h10 (J := n) hnk hT hT' D.U
    (retained_regularField_mono hG _ _ hεa hDr) P t htn
  have hdata : layerData (oldSeq S n) (P.config t D.U) = D'.V := by
    rw [hDV']
    refine moved_of_averaged hΩn ?_
    have h8 : averaged S D.U n = moveC (averaged S U n) B' := averaged_of_moved hnk hΩn (D.minimal.1.2.trans hDV)
    have h9 : averaged (oldSeq S n) (P.config t D.U) n = P.config (levelTrans (oldSeq S n) n t) (averaged (oldSeq S n) D.U n) :=
      P.averaged_iso (S := oldSeq S n) hnk htn hg n le_rfl
    refine Eq.trans h9 ?_
    show P.config (levelTrans S n t) (averaged S D.U n) = _
    rw [h8, P.moveC_config, hrA]
  have hreg' : RegularData (oldSeq S n) D'.V a₂ := fun j μ ν x hx => (D'.regular j μ ν x hx).trans (by
    rw [hDε']
    refine le_trans ?_ hεa
    exact le_mul_of_one_le_left (by positivity) hB₃1)
  have hEq := hu D.critical D.axial D'.V D'.V_G hreg' hdata D'.U ⟨D'.minimal.1.1, D'.minimal.1.2⟩
    (retained_regularField_mono hG _ _ hεa hDr') D'.critical D'.axial
  refine ⟨D.U, hDr, hEq ▸ hDr', D.critical, hEq ▸ D'.critical, hDV ▸ D.minimal, ?_⟩
  rw [← hEq, ← hDV']
  exact D'.minimal

end SignedPerm
end RetainedSmallField
end CoreLean

end

end
