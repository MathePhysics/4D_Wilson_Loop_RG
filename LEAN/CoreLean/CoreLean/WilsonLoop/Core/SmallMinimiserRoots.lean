module

public import CoreLean.WilsonLoop.Core.SmallMinConst
public import CoreLean.WilsonLoop.Core.MinimiserRoots
public import CoreLean.WilsonLoop.Core.SmallMinimisers
public import CoreLean.StepPairMin

@[expose] public section

/-!
# The minimal configurations for small data are roots of a step

Core (`BALABAN_CORE.tex`), `def:chain-pairs`, `thm:collected-step`: the minimal configurations `W` of the torus for small real data `e^{iB}` are among the roots of the pairs of the
constructions. They are critical for the sequence whose domains are the torus, by the uniqueness of the minimal orbit, and their plaquettes are as small as we want, since their action is
at most that of a configuration near `1` with the same data.

* `zone_minimal_critical`: a minimal configuration of the torus for small data is critical.
* `hasSmallMinimisers_stepRoots`: **`HasSmallMinimisers` for the class `stepRoots`.**
-/

open Set Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Matˣ" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A minimal configuration of the torus for small real data is critical.** -/
theorem zone_minimal_critical (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (B : LBond (zoneT S Q univ j hj) → Mat),
      (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r₃ →
    ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
      SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
        (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) (restrictSupport (zoneT S Q univ j hj) _ U) →
      SupportedCriticalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) (restrictSupport (zoneT S Q univ j hj) _ U) := by
  classical
  obtain ⟨rM, CM, hrM, hCM5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, -, haV1, hB₃, -⟩ := hP₀'
  have hCM : 0 < CM := by linarith only [hCM5]
  obtain ⟨r₃, hr₃d⟩ : ∃ r : ℝ, r = min rM (P₀.aV1 / CM) := ⟨_, rfl⟩
  have hr₃ : 0 < r₃ := by rw [hr₃d]; exact lt_min hrM (div_pos haV1 hCM)
  have hr₃M : r₃ ≤ rM := by rw [hr₃d]; exact min_le_left _ _
  have hr₃V1 : CM * r₃ ≤ P₀.aV1 := by
    have : r₃ ≤ P₀.aV1 / CM := by rw [hr₃d]; exact min_le_right _ _
    rw [le_div_iff₀ hCM] at this; linarith only [this]
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM j hj1 hj B hB hBr U hU
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have hZ := isCubeUnion_univ S S.mM (j - 1)
  obtain ⟨-, hRM, -, -, hWide, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  have hTL : (zoneT S Q univ j hj).L = R₀.L := hSL
  -- the orbit at the data `e^{iB}`
  obtain ⟨hG', hreg⟩ := hMD (zoneT S Q univ j hj) hTL hRM univ hWide (zoneV0 S Q univ j hj) ‖B‖ (norm_nonneg _)
    (hBr.trans hr₃M) (hV0reg _ (norm_nonneg _)) hV0G B le_rfl hB
  have horb : RetainedSupportedMinimalOrbitAt hG (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) Q.P.aV0 (Q.P.B₃ * (CM * ‖B‖)) :=
    hOrbC _ _ (by positivity) (by
      rw [e_aV1]; exact (mul_le_mul_of_nonneg_left hBr hCM.le).trans hr₃V1) hG' hreg
  obtain ⟨U₁, -, -, hiff, hcrit⟩ := horb
  exact hcrit _ hU

/-- **The minimal configurations for small data are roots of a step** (`stepRoots`), for every positive sequence of constants. -/
theorem hasSmallMinimisers_stepRoots (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (h4 : 4 ≤ S.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ S.k)
    {α : ℕ → ℝ} (hα : ∀ l ≤ m, 0 < α l) {𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S)) (Config N (SequenceAverages.N0 S))}
    (h𝔅 : 𝔅.support 27 (fun l => if l ≤ m then univ else ∅) univ) :
    ∃ ε : ℝ, 0 < ε ∧ HasSmallMinimisers Q (stepRoots hG S α 𝔅) m hm ε := by
  obtain ⟨r₃, hr₃, hcrit⟩ := zone_minimal_critical G hG hGc hconn R₀ P₀ hP₀
  have haV0 : 0 ≤ Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    rw [e]; exact hP₀.2.2.2.1.le
  have hL := S.Lpos
  -- one bound for the plaquettes of all scales
  have ha0 : 0 < a0 S := SequenceAverages.a0_pos S
  obtain ⟨ω, hω, hωl⟩ : ∃ ω : ℝ, 0 < ω ∧ ∀ l ≤ m, ω ≤ α l * (a0 S / sp S.L S.k l) ^ 2 := by
    have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.2 m.succ_pos⟩
    refine ⟨(Finset.range (m + 1)).inf' hne fun l => α l * (a0 S / sp S.L S.k l) ^ 2, (Finset.lt_inf'_iff _).2 fun l hl => ?_,
      fun l hl => Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hl))⟩
    exact mul_pos (hα l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) (pow_pos (div_pos ha0 (Lattices.sp_pos S.Lpos l)) 2)
  have hδ : 0 < 1 / 2 * ω ^ 2 := by positivity
  have haV0' : 0 < Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    rw [e]; exact hP₀.2.2.2.1
  obtain ⟨δ', hδ', hreg⟩ := regularField_of_action_le hG (fullSeq S m hm) haV0'
  obtain ⟨ε₂, hε₂, hact⟩ := exists_dataFibre_action_le G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hm1 hm (lt_min hδ hδ')
  refine ⟨min ε₂ r₃, lt_min hε₂ hr₃, fun W ⟨B, hB, hBn, hW⟩ => ⟨selfRoot hG S m (fun _ => univ) univ W, criticalRoots_subset_stepRoots 𝔅 ?_, rfl, rfl⟩⟩
  have hWG : LatticeKappa.IsGField G W := hW.1.1
  -- the action, and the plaquettes
  obtain ⟨W₁, hW₁, hA₁⟩ := hact B hB fun c => (hBn c).trans (min_le_left _ _)
  have hA : (action W).re ≤ 1 / 2 * ω ^ 2 := (hW.2.2 W₁ hW₁ (hreg W₁ hW₁.1 (hA₁.trans (min_le_right _ _)))).trans (hA₁.trans (min_le_left _ _))
  have hpl : ∀ μ ν x, hs (((plaq W μ ν x : GLN) : Mat) - 1) ≤ ω := fun μ ν x => by
    by_cases hμν : μ = ν
    · subst hμν
      rw [LatticePaths.plaq_self μ x, Units.val_one, sub_self, SupportCont.hs_zero]
      exact hω.le
    · exact (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ((hs_plaq_sq_le_action hWG hμν x).trans hA) (by norm_num : (0 : ℝ) < 1 / 2)) hω.le).2
  -- the criticality for the sequence whose domains are the torus
  let B' : LBond (zoneT S Q univ m hm) → Mat := fun cb => B (zoneFullBond S Q hm cb)
  have hB' : ‖B'‖ ≤ r₃ := (pi_norm_le_iff_of_nonneg hr₃.le).2 fun cb => (hBn _).trans (min_le_right _ _)
  have hdata : (fun c => expU (Complex.I • B c)) = fun c' => retainedBackgroundMovedData (zoneV0 S Q univ m hm) B' ((zoneFullBond S Q hm).symm c') := funext fun c' => by
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
    show _ = expU (Complex.I • B (zoneFullBond S Q hm ((zoneFullBond S Q hm).symm c')))
    rw [Equiv.apply_symm_apply]
  rw [hdata] at hW
  have hC := hcrit S Q hSL hSame hϱ hM hm1 hm B' (fun cb => hB _) hB' W (zone_of_minimalField_full S Q hm haV0 hW)
  have hΩ : (zoneT S Q univ m hm).Ω = (fullSeq (zoneT S Q univ m hm) m hm).Ω := funext fun l => zone_univ_Ω_eq S Q hm l
  have hC₁ : CriticalField (fullSeq S m hm) hG W := critical_full (S := zoneT S Q univ m hm) hG hm hΩ ((supportedCritical_univ_iff (zoneT S Q univ m hm) hG W).1 hC)
  have hC₂ := (supportedCritical_univ_iff (fullSeq S m hm) hG W).2 hC₁
  -- the size of the cubes
  have hsize : 4 * S.L ≤ 27 * S.L ^ S.mM := by
    have h1 : 1 ≤ S.L ^ Q.mc := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 * (27 + S.L) ≤ S.L ^ S.mM := (Nat.le_mul_of_pos_right _ h1).trans hM
    have h3 : 1 < S.mM := by
      by_contra h
      have h5 : S.L ^ S.mM ≤ S.L ^ 1 := Nat.pow_le_pow_right (by omega) (not_lt.1 h)
      rw [pow_one] at h5
      omega
    have h5 : S.L ^ 2 ≤ S.L ^ S.mM := Nat.pow_le_pow_right (by omega) h3
    calc 4 * S.L ≤ S.L * S.L := Nat.mul_le_mul_right _ h4
      _ = S.L ^ 2 := (sq _).symm
      _ ≤ S.L ^ S.mM := h5
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
  -- the separation is no condition for the torus
  have hsep : ∀ j, 1 ≤ j → j < S.k → ((fullSeq S m hm).Ω j)ᶜ.Nonempty → ((fullSeq S m hm).Ω (j + 1)).Nonempty →
      ((27 * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist ((fullSeq S m hm).Ω j)ᶜ ((fullSeq S m hm).Ω (j + 1)) := fun j _ _ h1 h2 => by
    exfalso
    have e : ∀ l, (fullSeq S m hm).Ω l = if l ≤ m then univ else ∅ := fun _ => rfl
    by_cases hj : j ≤ m
    · rw [e, if_pos hj, Set.compl_univ] at h1
      exact Set.not_nonempty_empty h1
    · rw [e, if_neg fun h => hj ((Nat.le_succ j).trans h)] at h2
      exact Set.not_nonempty_empty h2
  refine ⟨m, fun _ => univ, univ, W, rfl, rfl, fun _ _ => Subset.rfl, Or.inr ⟨27, by norm_num, (fullSeq S m hm).Ω,
    (fullSeq S m hm).Ω_zero, (fullSeq S m hm).Ω_succ, (fullSeq S m hm).Ω_top, (fullSeq S m hm).cubes, hsep, hsize,
    fun l hl => (ite_eq_left hl : (if l ≤ m then univ else ∅) = univ).ge, univ, h𝔅, ⟨hm, fun _ _ _ _ => mem_univ _, hWG, fun l hl μ ν x _ => (hpl μ ν x).trans (hωl l hl), hC₂⟩, fun x _ => mem_univ x⟩⟩

end CoreLean.WilsonLoop

end
