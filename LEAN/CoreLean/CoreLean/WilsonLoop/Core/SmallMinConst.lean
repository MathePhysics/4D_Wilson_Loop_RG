module

public import CoreLean.WilsonLoop.Core.SmallMinimisers
public import CoreLean.WilsonLoop.Core.PairSpaceConj
public import CoreLean.WilsonLoop.Core.LocalRegularTerms
public import CoreLean.WilsonLoop.Lattice.WeightedAction
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
public import CoreLean.CubicBound
public import CoreLean.MinSums1
public import CoreLean.WilsonLoop.Core.RegularSumCovariant

@[expose] public section

/-!
# The Constant of the Class of the Minimal Configurations

A minimal configuration has the least action among the configurations with its averages which are regular with a constant `a`. For small data this configuration does not depend on `a`: there
is a configuration with these averages and with a small action, so the minimal configuration has a small action, and a gauge field with a small action is regular with every constant.

## Main Statements

* `regularField_of_action_le`: a gauge field with a small action is regular.
* `exists_dataFibre_action_le`: small data are the averages of a gauge field with a small action.
* `smallMin_change_const`: **the minimal configurations for small data for two constants `a`, `a'` are the same.**
* `RegularFamily.SumCovariant.change_const`: the covariance of the sums for one constant gives that for the other.
-/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal ConjAlgebra

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The deviation of a plaquette of a gauge field from the identity is bounded by the action. -/
theorem hs_plaq_sq_le_action {n : ℕ} [NeZero n] {U : Config N n} (hU : LatticeKappa.IsGField G U) {μ ν : Fin 4} (h : μ ≠ ν) (x : Site n) :
    1 / 2 * hs ((plaq U μ ν x : Mat) - 1) ^ 2 ≤ (action U).re := by
  have key : ∀ {μ ν : Fin 4}, μ < ν → 1 / 2 * hs ((plaq U μ ν x : Mat) - 1) ^ 2 ≤ (action U).re := fun {μ ν} hlt => by
    have hp : ∀ μ ν x, 0 ≤ (if μ < ν then actionTerm U μ ν x else 0).re := fun μ ν x => by
      split_ifs
      · exact re_actionTerm_nonneg (plaq_mem_unitary hU.gauge μ ν x)
      · exact le_rfl
    rw [← re_actionTerm_eq_half_mul_hs_sq (plaq_mem_unitary hU.gauge μ ν x)]
    simp only [action, Complex.re_sum]
    have h1 := Finset.single_le_sum (f := fun ν => (if μ < ν then actionTerm U μ ν x else 0).re) (fun ν _ => hp μ ν x) (Finset.mem_univ ν)
    have h2 := Finset.single_le_sum (f := fun μ => ∑ ν, (if μ < ν then actionTerm U μ ν x else 0).re) (fun μ _ => Finset.sum_nonneg fun ν _ => hp μ ν x) (Finset.mem_univ μ)
    have h3 := Finset.single_le_sum (f := fun x => ∑ μ, ∑ ν, (if μ < ν then actionTerm U μ ν x else 0).re)
      (fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => hp μ ν x) (Finset.mem_univ x)
    exact ((congrArg Complex.re (ite_eq_left hlt)).ge.trans h1).trans (h2.trans h3)
  rcases lt_or_gt_of_ne h with h | h
  · exact key h
  · have e := hs_plaq_conjC U μ ν x
    rw [conjC_of_isGField hU] at e
    rw [e]
    exact key h

/-- **A gauge field with a small action is regular** with a given constant. -/
theorem regularField_of_action_le (hG : G.LieInput) (S : SeqDom) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U → (action U).re ≤ δ → RegularField S hG U a := by
  have hsk : 0 < sp S.L S.k S.k := Lattices.sp_pos S.Lpos S.k
  have ha0 := a0_pos S
  obtain ⟨K, hKe⟩ : ∃ K, K = 27 / 2 * Real.sqrt N * ‖aC S‖⁻¹ ^ 3 * Real.sqrt N := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKe]; positivity
  obtain ⟨ω, hω, h1, h2, h3⟩ : ∃ ω : ℝ, 0 < ω ∧ Real.sqrt N * ω ≤ 1 / 48 ∧ ω ≤ a * (a0 S / sp S.L S.k S.k) ^ 2 ∧ K * ω ≤ a / sp S.L S.k S.k ^ 3 := by
    have hN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    refine ⟨min (1 / 48 / (Real.sqrt N + 1)) (min (a * (a0 S / sp S.L S.k S.k) ^ 2) (a / sp S.L S.k S.k ^ 3 / (K + 1))), by positivity, ?_, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · have h4 := (le_div_iff₀' (by positivity : 0 < Real.sqrt N + 1)).1 (min_le_left (1 / 48 / (Real.sqrt N + 1)) (min (a * (a0 S / sp S.L S.k S.k) ^ 2) (a / sp S.L S.k S.k ^ 3 / (K + 1))))
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans h4
    · have h4 := (le_div_iff₀' (by positivity : 0 < K + 1)).1 ((min_le_right (1 / 48 / (Real.sqrt N + 1)) (min (a * (a0 S / sp S.L S.k S.k) ^ 2) (a / sp S.L S.k S.k ^ 3 / (K + 1)))).trans (min_le_right _ _))
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans h4
  refine ⟨1 / 2 * ω ^ 2, by positivity, fun U hU hA => ⟨hU, fun j hj => ⟨fun μ ν x hμν _ => ?_, fun μ x _ _ => ?_⟩⟩⟩
  · have h5 := le_of_mul_le_mul_left ((hs_plaq_sq_le_action hU hμν x).trans hA) (by norm_num : (0 : ℝ) < 1 / 2)
    refine (abs_le_of_sq_le_sq' h5 hω.le).2.trans (h2.trans ?_)
    have hsj : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left ha0.le hsj (sp_mono S hj)) 2) ha.le
  · have hsj : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
    have h5 : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit (SequenceAverages.N0 S) ν} : Finset (Site (SequenceAverages.N0 S))), ‖((plaq U ν μ y : GLN) : Mat) - 1‖ ≤ Real.sqrt N * ω := fun ν hν y _ =>
      (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left
        (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ((hs_plaq_sq_le_action hU hν y).trans hA) (by norm_num : (0 : ℝ) < 1 / 2)) hω.le).2 (Real.sqrt_nonneg _))
    refine (norm_current_le (a := aC S) hG U μ x h1 h5 fun ν _ Z => ?_).trans ?_
    · rw [SmallPlaquettes.norm_Ad_unitary G (hU.val_mem _) Z]
      exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
    · have e : 27 / 2 * Real.sqrt N * ‖aC S‖⁻¹ ^ 3 * (Real.sqrt N * ω) = K * ω := by rw [hKe]; ring
      rw [e]
      exact h3.trans (div_le_div_of_nonneg_left ha.le (pow_pos hsj 3) (pow_le_pow_left₀ hsj.le (sp_mono S hj) 3))

/-- The action of `e^{ia₀H}` is small for a small form `H`. -/
theorem exists_action_expMul_le (S : SeqDom) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, ‖H μ x‖ ≤ η) → (action (expMul (aC S) H fun _ _ => 1)).re ≤ δ := by
  have hc : Continuous fun H : Form1 N (SequenceAverages.N0 S) => (action (expMul (aC S) H fun _ _ => 1)).re := by
    refine Complex.continuous_re.comp (continuous_action.comp (continuous_pi fun μ => continuous_pi fun x => ?_))
    have h1 : ∀ z : ℂ, Continuous fun H : Form1 N (SequenceAverages.N0 S) => z • H μ x := fun z => (continuous_apply_apply μ x).const_smul z
    exact (continuous_expU.comp (h1 _)).mul continuous_const
  have h0 : (action (expMul (aC S) (0 : Form1 N (SequenceAverages.N0 S)) fun _ _ => 1)).re = 0 := by
    rw [CoreLean.RetainedSmallField.expMul_zero']
    have h1 : ∀ μ ν x, plaq (fun _ _ => 1 : Config N (SequenceAverages.N0 S)) μ ν x = 1 := fun μ ν x => plaq_one μ ν x
    simp only [action, actionTerm, h1, Complex.re_sum]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    split_ifs
    · rw [reW_one, ntr_one, sub_self, Complex.zero_re]
    · exact Complex.zero_re
  obtain ⟨η, hη, H⟩ := Metric.continuous_iff.1 hc 0 δ hδ
  refine ⟨η / 2, half_pos hη, fun A hA => ?_⟩
  have h1 := H A ((dist_zero_right A).trans_lt (((pi_norm_le_iff_of_nonneg (half_pos hη).le).2 fun μ => (pi_norm_le_iff_of_nonneg (half_pos hη).le).2 (hA μ)).trans_lt (half_lt_self hη)))
  rw [Real.dist_eq, h0, sub_zero] at h1
  exact (le_abs_self _).trans h1.le

/-- **Small data are the averages of a gauge field with a small action.** -/
theorem exists_dataFibre_action_le (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : LBond (fullSeq S j hj) → Mat, (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
      ∃ W ∈ DataFibre (fullSeq S j hj) G (fun c => expU (Complex.I • B c)), (action W).re ≤ δ := by
  obtain ⟨η, hη, hA⟩ := exists_action_expMul_le (N := N) S hδ
  obtain ⟨ε₁, hε₁, H₁⟩ := smallMin_exp G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj hη
  obtain ⟨a₆, κ, ha₆, -, H₂⟩ := minimal_sums_i G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c⟩ := zone_chart_univ hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj
  obtain ⟨ϱ, -, hϱ0, -, H₃, -⟩ := H₂ S Q hSL hSame hϱ hM hβd hj1 hj c ha₆ ha₆ le_rfl le_rfl
  refine ⟨min ε₁ (ϱ / 2), lt_min hε₁ (half_pos hϱ0), fun B hB hBn => ?_⟩
  let B' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG := fun cb => ⟨B (zoneFullBond S Q hj cb), GaugeGroup.lie_subset_lieC (hB _)⟩
  have hB' : ‖B'‖ < ϱ := ((pi_norm_le_iff_of_nonneg (half_pos hϱ0).le).2 fun cb => (hBn _).trans (min_le_right _ _)).trans_lt (half_lt_self hϱ0)
  have h1 := H₃ B' (fun cb => hB _) hB'
  have hdata : (fun c' => expU (Complex.I • dataL hG _ B' ((zoneFullBond S Q hj).symm c'))) = fun c => expU (Complex.I • B c) := funext fun c' => by
    rw [dataL_apply]
    show expU (Complex.I • B (zoneFullBond S Q hj ((zoneFullBond S Q hj).symm c'))) = _
    rw [Equiv.apply_symm_apply]
  rw [hdata] at h1
  obtain ⟨H, w, -, hHn, -, e⟩ := H₁ _ ⟨B, hB, fun c => (hBn c).trans (min_le_left _ _), h1⟩
  refine ⟨_, h1.1, ?_⟩
  rw [e]
  exact (congrArg Complex.re (CoreLean.action_gauge _ w)).trans_le (hA H hHn)

/-- **A minimal configuration for small data does not depend on the constant of the regular configurations.** -/
theorem minimalField_change_const (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k)
    {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ B : LBond (fullSeq S j hj) → Mat, (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε₀) → ∀ U : Config N (SequenceAverages.N0 S),
      MinimalField (fullSeq S j hj) hG a (fun c => expU (Complex.I • B c)) U → MinimalField (fullSeq S j hj) hG a' (fun c => expU (Complex.I • B c)) U := by
  obtain ⟨δ, hδ, H⟩ := regularField_of_action_le hG (fullSeq S j hj) ha
  obtain ⟨δ', hδ', H'⟩ := regularField_of_action_le hG (fullSeq S j hj) ha'
  obtain ⟨ε₀, hε₀, HW⟩ := exists_dataFibre_action_le G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj (lt_min hδ hδ')
  refine ⟨ε₀, hε₀, fun B hB hBn U ⟨hU, _, hmin⟩ => ⟨hU, ?_⟩⟩
  obtain ⟨W, hW, hWA⟩ := HW B hB hBn
  have h1 : (action U).re ≤ min δ δ' := (hmin W hW (H W hW.1 (hWA.trans (min_le_left _ _)))).trans hWA
  refine ⟨H' U hU.1 (h1.trans (min_le_right _ _)), fun U' hU' _ => ?_⟩
  by_contra hlt
  exact hlt (hmin U' hU' (H U' hU'.1 ((not_le.1 hlt).le.trans (h1.trans (min_le_left _ _)))))

/-- **The minimal configurations for small data for two constants are the same.** -/
theorem smallMin_change_const (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k)
    {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ≤ ε₀, ∀ U : Config N (SequenceAverages.N0 S), SmallMin hG S a j hj ε U → SmallMin hG S a' j hj ε U := by
  obtain ⟨ε₀, hε₀, H⟩ := minimalField_change_const G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj ha ha'
  exact ⟨ε₀, hε₀, fun ε hε U ⟨B, hB, hBn, hU⟩ => ⟨B, hB, hBn, H B hB (fun c => (hBn c).trans hε) U hU⟩⟩

omit [NeZero N] in
/-- **The covariance of the sums does not depend on the constant** of the class of the minimal configurations, if these are the same for small data. -/
theorem RegularFamily.SumCovariant.change_const {C : CubeSystem} {hG : G.LieInput} {j : ℕ} {hj : j ≤ C.k} {a a' : ℝ} {𝔘 : PairSets N (C.pi j hj)}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} (h : E.SumCovariant hG hj a' 𝔘)
    (hm : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ≤ ε₀, ∀ U, IsSmallMinimal C.seqDom hG j hj a ε U → IsSmallMinimal C.seqDom hG j hj a' ε U) : E.SumCovariant hG hj a 𝔘 := by
  obtain ⟨ε, hε, H⟩ := h
  obtain ⟨ε₀, hε₀, H₀⟩ := hm
  exact ⟨min ε ε₀, lt_min hε hε₀, fun r U U' hU hU' => H r U U' ((H₀ _ (min_le_right _ _) _ hU).mono (min_le_left _ _)) hU'⟩

end CoreLean.WilsonLoop

end
