module

public import CoreLean.RetainedStepFamily
public import CoreLean.AverageHoloLogRel
public import CoreLean.RetainedStepMinimiser

@[expose] public section

/-! # The minimal configuration in the axial gauge depends continuously on the data

For regular data `V` with a small regularity constant the minimal configuration `U(V)` in the axial gauge is a continuous
function of `V` (`thm:background-field`: near `V₀` it is `(e^{ia₀φ(B)}U(V₀))^{w_B}` with `B = (1/i)log(V V₀⁻¹)`, `φ` and `w`
holomorphic). It is used for the density of the averages in the proof of `thm:small-field-step`.
* `axial_minimiser_continuousOn`;
* `axial_critical_unique`: uniqueness, which gives the covariance under isometries and the comparison of the constants. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages WalkLocal
open AverageHolo RelativeAverage
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- A map into the invertible matrices is continuous at a point if its matrices are. -/
lemma continuousAt_units {X : Type*} [TopologicalSpace X] {f : X → GLN} {x : X}
    (h : ContinuousAt (fun y => (f y : Mat)) x) : ContinuousAt f x :=
  Units.isOpenEmbedding_val.isEmbedding.continuousAt_iff.2 h

/-- **The minimal configuration in the axial gauge is continuous in the data**, on every set of regular data with a small
regularity constant, for the minimal configurations in a class with any constant `a'`. -/
theorem axial_minimiser_continuousOn {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) :
    ∃ m R : ℕ, ∀ a' : ℝ, 0 < a' → ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = R₀.L → m ≤ S.mM → R ≤ S.L ^ (S.mM - m) →
      27 ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ (𝒟 : Set (LBond S → GLN)) (U : (LBond S → GLN) → Config N (SequenceAverages.N0 S)),
        (∀ V ∈ 𝒟, (∀ c, V c ∈ G.carrier) ∧ RegularData S V a ∧ RegularField S hG (U V) a ∧ MinimalField S hG a' V (U V) ∧
          CriticalField S hG (U V) ∧ ∀ p : BPt S, RetainedGaugedBound.AxialOnBlock S p (U V)) →
        ContinuousOn U 𝒟 := by
  obtain ⟨m₁, R₂, aV0, aV1, B₃, Cpf, a₄, B_H, C₆, a₅, B₅, haV0, haV1, hB₃, -, hRBFT, mOld, RMin, hEx⟩ :=
    retained_step_background R₀ hG hGc hconn (βd := 1 / 2) (δMax := 1) (by norm_num) (by norm_num) one_pos
  obtain ⟨C_d, C_d', Ccf, B₆, B₆', aV1', δ₂, hCd1, hCd', -, -, -, haV1', -, -, -, -, hBF⟩ := hRBFT
  have hB₃p : 0 < B₃ := zero_lt_one.trans_le hB₃
  have hCd'p : 0 < C_d' := by linarith only [hCd1, hCd']
  have hL1 : 1 ≤ R₀.L := R₀.Lpos
  refine ⟨m₁ + mOld, R₀.L * R₂ + RMin, fun a' ha' => ⟨min (min (aV1' / C_d') aV1) (min aV0 a' / B₃),
    lt_min (lt_min (by positivity) haV1) (div_pos (lt_min haV0 ha') hB₃p), ?_⟩⟩
  intro S hSL hm hR hR27 h10 𝒟 U hU
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min (aV1' / C_d') aV1) (min aV0 a' / B₃) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (lt_min (by positivity) haV1) (div_pos (lt_min haV0 ha') hB₃p)
  have hε1 : C_d' * ε ≤ aV1' := by
    have h := (le_div_iff₀ hCd'p).1 (hε.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rwa [mul_comm] at h
  have hε2 : ε ≤ aV1 := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : B₃ * ε ≤ min aV0 a' := by
    have h := (le_div_iff₀ hB₃p).1 (hε.trans_le (min_le_right _ _))
    rwa [mul_comm] at h
  rw [← hε] at hU
  have hεB : ε ≤ B₃ * ε := le_mul_of_one_le_left hε0.le hB₃
  -- the sizes of the sequence
  have hm1 : m₁ ≤ S.mM := (Nat.le_add_right _ _).trans hm
  have hmO : mOld ≤ S.mM := (Nat.le_add_left _ _).trans hm
  have hbig : S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM := by
    have h1 : S.L * R₂ ≤ S.L ^ (S.mM - m₁) := by
      rw [hSL] at hR ⊢
      exact ((Nat.le_add_right _ _).trans hR).trans (Nat.pow_le_pow_right R₀.Lpos (by omega))
    calc S.L * R₂ * S.L ^ m₁ ≤ S.L ^ (S.mM - m₁) * S.L ^ m₁ := Nat.mul_le_mul_right _ h1
      _ = S.L ^ S.mM := by rw [← pow_add, Nat.sub_add_cancel hm1]
  have hRO : RMin ≤ (retainedBaseReblock S mOld hmO (retained_base_cells hmO)).R := by
    show RMin ≤ S.R * S.L ^ (S.mM - mOld)
    have h1 : RMin ≤ S.L ^ (S.mM - mOld) :=
      ((Nat.le_add_left _ _).trans hR).trans (Nat.pow_le_pow_right S.Lpos (by omega))
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h10O : 10 * S.L ^ mOld < S.L ^ S.mT := (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hmO)).trans_lt h10
  obtain ⟨-, hEx⟩ := hEx (retainedBaseReblock S mOld hmO (retained_base_cells hmO)) hSL le_rfl hRO h10O
  -- the configurations are minimal in the class of the constant `a^v₀`
  have hMin : ∀ V ∈ 𝒟, MinimalField S hG aV0 V (U V) := fun V hV => by
    obtain ⟨hVG, hreg, hUreg, hUmin, -, -⟩ := hU V hV
    obtain ⟨U₁, hU₁, hM₁, -, -⟩ := hEx V ε hVG hε0.le hε2 hreg
    refine ⟨hUmin.1, retained_regularField_mono hG S (U V) (hεB.trans (hε3.trans (min_le_left _ _))) hUreg, fun W hW hRW => ?_⟩
    exact (hUmin.2.2 U₁ hM₁.1 (retained_regularField_mono hG S U₁ (hε3.trans (min_le_right _ _)) hU₁)).trans (hM₁.2.2 W hW hRW)
  obtain ⟨rl, hrl, hrl4, hlog⟩ := log_mem_lie G hGc
  intro V₀ hV₀
  obtain ⟨hVG₀, hreg₀, hUreg₀, -, hcrit₀, hax₀⟩ := hU V₀ hV₀
  obtain ⟨d, -, hAt⟩ := hBF S hSL hm1 hbig hR27 h10 V₀ (U V₀) ε hε0.le hε1 hreg₀ hVG₀
    (retained_regularField_mono hG S (U V₀) hεB hUreg₀) (hMin V₀ hV₀) hcrit₀
  have hCd : 0 < C_d * ε := mul_pos (zero_lt_one.trans_le hCd1) hε0
  -- the deviation of the data
  obtain ⟨dev, hdev⟩ : ∃ f : (LBond S → GLN) → LBond S → Mat,
      f = fun V b => (1 / Complex.I : ℂ) • LogM ((V b * (V₀ b)⁻¹ : GLN) : Mat) := ⟨_, rfl⟩
  have hdev0 : dev V₀ = 0 := by
    rw [hdev]; funext b
    simp only [mul_inv_cancel, Units.val_one, CoreLean.LogM_one, smul_zero, Pi.zero_apply]
  have hquot : ∀ b : LBond S, Continuous fun V : LBond S → GLN => ((V b * (V₀ b)⁻¹ : GLN) : Mat) := fun b =>
    Units.continuous_val.comp ((continuous_apply b).mul continuous_const)
  have hquot0 : ∀ b : LBond S, ((V₀ b * (V₀ b)⁻¹ : GLN) : Mat) = 1 := fun b => by rw [mul_inv_cancel, Units.val_one]
  have hdevc : ContinuousAt dev V₀ := by
    rw [hdev]
    refine continuousAt_pi.2 fun b => ?_
    have hLog : ContinuousAt (LogM (N := N)) (1 : Mat) := (analyticOnNhd_LogM (N := N) 1 (by simp)).continuousAt
    exact (continuousAt_const (y := (1 / Complex.I : ℂ))).smul
      (hLog.comp_of_eq (hquot b).continuousAt (hquot0 b))
  have hq : ∀ᶠ V in 𝓝 V₀, ∀ b : LBond S, ‖((V b * (V₀ b)⁻¹ : GLN) : Mat) - 1‖ < rl :=
    Filter.eventually_all.2 fun b => by
      have h := (hquot b).continuousAt (x := V₀)
      rw [ContinuousAt, hquot0 b] at h
      exact (h.eventually (Metric.ball_mem_nhds _ hrl)).mono fun V hV => by
        rwa [← dist_eq_norm]
  have hB : ∀ᶠ V in 𝓝 V₀, ‖dev V‖ < C_d * ε := by
    have h := hdevc
    rw [ContinuousAt, hdev0] at h
    exact (h.eventually (Metric.ball_mem_nhds _ hCd)).mono fun V hV => by
      rwa [← dist_zero_right]
  -- the moved configuration
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = retainedBackgroundSolution d V₀ := ⟨_, rfl⟩
  obtain ⟨Fm, hFm⟩ : ∃ Fm : (LBond S → Mat) → Config N (SequenceAverages.N0 S), Fm = fun B =>
      (moveC (U V₀) (PairConcrete.aC S • φ B)).gauge
        (principalAdmissibleTransformation (retainedBaseReblock S m₁ hm1 (retained_base_cells hm1)) .mean (U V₀)
          (moveC (U V₀) (PairConcrete.aC S • φ B))) := ⟨_, rfl⟩
  have hrep : ∀ᶠ V in 𝓝[𝒟] V₀, U V = Fm (dev V) := by
    filter_upwards [nhdsWithin_le_nhds hq, nhdsWithin_le_nhds hB, self_mem_nhdsWithin] with V hVq hVB hV
    obtain ⟨hVG, -, -, -, hcrit, hax⟩ := hU V hV
    have hlie : ∀ b, dev V b ∈ G.lie := fun b => by
      rw [hdev]
      exact (hlog _ (G.carrier.mul_mem (hVG b) (G.carrier.inv_mem (hVG₀ b))) rl (hVq b).le le_rfl).1
    have hmoved : retainedBackgroundMovedData V₀ (dev V) = V := by
      funext b
      apply Units.ext
      have h := exp_LogM ((hVq b).trans_le (hrl4.trans (by norm_num)))
      rw [Units.val_mul] at h
      simp only [retainedBackgroundMovedData, hdev, Units.val_mul, expU_val]
      rw [smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, h, mul_assoc, Units.inv_mul, mul_one]
    have hM : MinimalField S hG aV0 (retainedBackgroundMovedData V₀ (dev V)) (U V) := by rw [hmoved]; exact hMin V hV
    rw [hFm, hφ]
    exact moved_rep_of_clause (T := retainedBaseReblock S m₁ hm1 (retained_base_cells hm1)) hG d V₀ hAt (dev V) hlie
      hVB.le hax₀ (U V) hM hcrit hax
  -- its continuity at `0`
  have hFmc : ContinuousAt Fm 0 := by
    obtain ⟨hφa, -, -, -, hw, -⟩ := hAt.2.2 0 (fun _ => CoreLean.GaugeGroup.lie_subset_lieC G.zero_mem_lie)
      (by rw [norm_zero]; exact hCd.le)
    rw [← hφ] at hφa
    rw [hFm]
    refine continuousAt_pi.2 fun μ => continuousAt_pi.2 fun x => ?_
    have h1 : ContinuousAt (fun B => moveC (U V₀) (PairConcrete.aC S • φ B) μ x) 0 := by
      have h2 : ContinuousAt (fun B => φ B μ x) 0 :=
        continuousAt_pi.1 (continuousAt_pi.1 hφa.continuousAt μ) x
      have h4 : ContinuousAt (fun B => Complex.I • (PairConcrete.aC S • φ B) μ x) 0 :=
        (h2.const_smul (PairConcrete.aC S)).const_smul Complex.I
      exact (ContinuousAt.comp (g := fun X : Mat => expU X) continuous_expU.continuousAt h4).mul continuousAt_const
    have h3 : ∀ y, ContinuousAt (fun B => principalAdmissibleTransformation
        (retainedBaseReblock S m₁ hm1 (retained_base_cells hm1)) .mean (U V₀)
          (moveC (U V₀) (PairConcrete.aC S • φ B)) y) 0 := fun y => by
      rw [hφ]
      exact continuousAt_units (hw y).continuousAt
    exact ((h3 x).mul h1).mul (h3 _).inv
  have hcomp : ContinuousAt (fun V => Fm (dev V)) V₀ := by
    refine ContinuousAt.comp (g := Fm) ?_ hdevc
    rw [hdev0]; exact hFmc
  exact hcomp.continuousWithinAt.congr_of_eventuallyEq_of_mem hrep hV₀

/-- **The axial minimal configuration is unique in the class of a small constant** (`thm:minimiser`(ii),
`lem:axial-representative`): two critical configurations in the axial gauge with the same regular data, regular with a
constant below a threshold, are equal.  It gives the covariance `U(rV) = rU(V)` under the isometries and the independence
of the constant `a^V_0` of the class. -/
theorem axial_critical_unique {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) :
    ∃ (m R : ℕ) (a : ℝ), 0 < a ∧ ∀ S : SeqDom, S.L = R₀.L → m ≤ S.mM → R ≤ S.L ^ (S.mM - m) →
      10 * S.L ^ S.mM < S.L ^ S.mT → ∀ V : LBond S → GLN, (∀ c, V c ∈ G.carrier) → RegularData S V a →
      ∀ U U' : Config N (SequenceAverages.N0 S),
        (U ∈ DataFibre S G V ∧ RegularField S hG U a ∧ CriticalField S hG U ∧
          ∀ p : BPt S, RetainedGaugedBound.AxialOnBlock S p U) →
        (U' ∈ DataFibre S G V ∧ RegularField S hG U' a ∧ CriticalField S hG U' ∧
          ∀ p : BPt S, RetainedGaugedBound.AxialOnBlock S p U') → U' = U := by
  obtain ⟨m₁, R₂, aV0, aV1, B₃, Cpf, a₄, B_H, C₆, a₅, B₅, haV0, haV1, -, -, -, mOld, RMin, hEx⟩ :=
    retained_step_background R₀ hG hGc hconn (βd := 1 / 2) (δMax := 1) (by norm_num) (by norm_num) one_pos
  refine ⟨mOld, RMin, min aV0 aV1, lt_min haV0 haV1, ?_⟩
  intro S hSL hmO hR h10 V hV hreg U U' ⟨hF, hRU, hC, hAx⟩ ⟨hF', hRU', hC', hAx'⟩
  have hRO : RMin ≤ (retainedBaseReblock S mOld hmO (retained_base_cells hmO)).R := by
    show RMin ≤ S.R * S.L ^ (S.mM - mOld)
    exact hR.trans (Nat.le_mul_of_pos_left _ S.one_le_R)
  have h10O : 10 * S.L ^ mOld < S.L ^ S.mT := (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hmO)).trans_lt h10
  obtain ⟨hGauge, hEx⟩ := hEx (retainedBaseReblock S mOld hmO (retained_base_cells hmO)) hSL le_rfl hRO h10O
  obtain ⟨U₁, -, -, -, hOrb⟩ := hEx V (min aV0 aV1) hV (lt_min haV0 haV1).le (min_le_right _ _) hreg
  have hRa : RegularField S hG U aV0 := retained_regularField_mono hG S U (min_le_left _ _) hRU
  have hRa' : RegularField S hG U' aV0 := retained_regularField_mono hG S U' (min_le_left _ _) hRU'
  obtain ⟨u, hu, hfix, hUu⟩ := hOrb U hF hRa hC
  refine axial_minimiser_unique hG (retainedBaseReblock S mOld hmO (retained_base_cells hmO)) V hGauge haV0.le U U' hRa
    hAx (fun W hW hRW hCW => ?_) hF' hRa' hC' hAx'
  obtain ⟨w, hw, hwfix, hWw⟩ := hOrb W hW hRW hCW
  refine ⟨fun x => w x * (u x)⁻¹, fun x => G.carrier.mul_mem (hw x) (G.carrier.inv_mem (hu x)), fun p => ?_, ?_⟩
  · show w _ * (u _)⁻¹ = 1
    rw [hwfix p, hfix p, mul_inv_cancel]
  · rw [hWw, hUu]
    funext μ x
    simp only [Config.gauge]
    group

end

end RetainedUnit
end CoreLean

end
