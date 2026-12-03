import CoreLean.WalkVectorDirichletWideMixedL2
import CoreLean.WalkVectorDirichletWideSecondL2

/-! Common vector Green block Hilbert–Schmidt estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  VecUnits CompressedInverse BlockCalc PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The six block (L^2) profiles of the compressed vector inverse. -/
def VectorWalkL2Claims (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (C r : ℝ) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let a := SequenceAverages.a0 S
  let P := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let F := cinv P Δ
  ∀ (y p : Bp S) (J : Form1 N (SequenceAverages.N0 S)),
    SuppIn (↑(Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : Set (Site (SequenceAverages.N0 S))) J →
    ∀ (b d : Bool) (κ ν : Fin 4),
      let Y := (↑(Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) : Set (Site (SequenceAverages.N0 S)))
      let D₁ := vectorSignedDiff b (a : ℂ) V κ
      let D₂ := vectorSignedDiff d (a : ℂ) V ν
      let E := C * Real.exp (-(r * dB S y p)) * n2 J
      n2 (restr Y (F J)) ≤ (a * aB S y) ^ (2 : ℕ) * E ∧
      n2 (restr Y (D₁ (F J))) ≤ (a * aB S y) * E ∧
      n2 (restr Y (F (D₂ J))) ≤ (a * aB S y) * E ∧
      n2 (restr Y (D₁ (D₂ (F J)))) ≤ E ∧
      n2 (restr Y (D₁ (F (D₂ J)))) ≤ E ∧
      n2 (restr Y (F (D₁ (D₂ J)))) ≤ E

/-- Enlarging the constant preserves all six vector block estimates. -/
theorem VectorWalkL2Claims.mono (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) {C C' r : ℝ}
    (hC : C ≤ C') (h : VectorWalkL2Claims S hG ΩD V C r) :
    VectorWalkL2Claims S hG ΩD V C' r := by
  unfold VectorWalkL2Claims
  intro D a P Δ F y p J hJ b d κ ν Y D₁ D₂ E
  obtain ⟨hV, hGrad, hSource, hSecond, hMix, hSource₂⟩ := h y p J hJ b d κ ν
  have hE : C * Real.exp (-(r * dB S y p)) * n2 J ≤ E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) (n2_nonneg J)
  have hs : 0 ≤ a * aB S y := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hs' := mul_le_mul_of_nonneg_left hE hs
  exact ⟨hV.trans (mul_le_mul_of_nonneg_left hE (pow_nonneg hs 2)), hGrad.trans hs', hSource.trans hs',
    hSecond.trans hE, hMix.trans hE, hSource₂.trans hE⟩

set_option maxRecDepth 5800 in
set_option maxHeartbeats 3900000 in
/-- The value and all signed first and second vector (L^2) profiles
have a common rate, coefficient and wide-field thresholds. -/
theorem retained_vector_walk_plain_l2_bounds (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧ ∃ a_w σ C : ℝ, 0 < a_w ∧ 0 < σ ∧ 0 ≤ C ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
        21 * L ≤ S.L ^ (e - m') →
        (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
          LatticeKappa.IsGField G U₀ →
          S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
        ∀ (A : Form1 N (SequenceAverages.N0 S)),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
        ∀ U : Config N (SequenceAverages.N0 S),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
          (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
        ∀ r : ℝ, r ≤ σ →
          VectorWalkL2Claims S hG ΩD
            (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) C r := by
  obtain ⟨mM, eM, mwM, hmM, hmwM, aM, rM, CV, CF, CM, haM, hrM, hCV, hCF, hCM, hMixed⟩ :=
    retained_vector_walk_mixed_l2_of_boundary G hGc hG hconn L hL
  obtain ⟨mS, eS, mwS, _, _, aS, rS, CS, haS, hrS, hCS, hSecond⟩ :=
    retained_vector_walk_all_pure_second_l2_of_boundary G hGc hG hconn L hL
  let σ := min rM rS
  let C := max CV (max CF (max CM CS))
  have hC : 0 ≤ C := hCV.trans (le_max_left _ _)
  refine ⟨max mM mS, max eM eS, max mwM mwS, hmM.trans (le_max_left _ _),
    hmwM.trans (le_max_left _ _), min aM aS, σ, C, lt_min haM haS, lt_min hrM hrS, hC, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm he₀ hmw hRe hn hRM ΩD hD hWide
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall r hr
  obtain ⟨VM, hVM, _, hMix⟩ := hMixed S hSL hM hR hme heM hTor he
    ((le_max_left _ _).trans hm) ((le_max_left _ _).trans he₀) ((le_max_left _ _).trans hmw)
    hRe hn hRM hD hWide U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  obtain ⟨VS, hVS, _, hSec⟩ := hSecond S hSL hM hR hme heM hTor he
    ((le_max_right _ _).trans hm) ((le_max_right _ _).trans he₀) ((le_max_right _ _).trans hmw)
    hRe hn hRM hD hWide U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_right _ _))
  unfold VectorWalkL2Claims
  intro D a P Δ F y p J hJ b d κ ν Y D₁ D₂ E
  let V : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
  change VM = V at hVM
  change VS = V at hVS
  subst VM
  subst VS
  obtain ⟨hv, hf, hm⟩ := hMix y p J hJ
  obtain ⟨ho, hi⟩ := hSec b d y p κ ν J hJ
  have ha : 0 ≤ a * aB S y := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hbound {K τ : ℝ} (hK : K ≤ C) (hτ : r ≤ τ) :
      K * Real.exp (-(τ * dB S y p)) * n2 J ≤ E :=
    mul_le_mul_of_nonneg_right (mul_le_mul hK
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hτ (dB_nonneg S _ _))))
      (Real.exp_pos _).le hC) (n2_nonneg _)
  have hbV := hbound (le_max_left _ _) (hr.trans (min_le_left _ _))
  have hbF := hbound ((le_max_left _ _).trans (le_max_right _ _)) (hr.trans (min_le_left _ _))
  have hbM := hbound ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (hr.trans (min_le_left _ _))
  have hbS := hbound ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (hr.trans (min_le_right _ _))
  refine ⟨hv.trans ?_, (hf κ b).1.trans ?_, (hf ν d).2.trans ?_, ho.trans hbS, (hm κ ν b d).trans hbM,
    hi.trans hbS⟩
  · calc
      _ = (a * aB S y) ^ (2 : ℕ) * (CV * Real.exp (-(rM * dB S y p)) * n2 J) := by
        dsimp only [a, dB]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbV (pow_nonneg ha 2)
  · calc
      _ = (a * aB S y) * (CF * Real.exp (-(rM * dB S y p)) * n2 J) := by
        dsimp only [a, dB]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbF ha
  · calc
      _ = (a * aB S y) * (CF * Real.exp (-(rM * dB S y p)) * n2 J) := by
        dsimp only [a, dB]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbF ha

end CoreLean.WalkLocal
