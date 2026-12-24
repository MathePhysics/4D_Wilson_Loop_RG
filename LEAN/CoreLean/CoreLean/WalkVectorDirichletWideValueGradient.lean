module

public import CoreLean.WalkVectorDirichletWideContraction
public import CoreLean.WalkVectorDirichletBackwardSeries
public import CoreLean.WalkVectorDirichletScaledWeight
public import CoreLean.WalkClippedVectorSignedSecondL2
public import CoreLean.WalkVectorDirichletValueWeighted

@[expose] public section

/-! The undifferentiated and signed-output Green estimates under wide-field regularity. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
-- Join the pointwise clipped kernels to the weighted Neumann bound.
/-- The actual compressed Green operator has the quadratic value
profile and both signed first-gradient profiles for any exponentially
bounded source. All three Neumann series are absolutely summable at
each site. The thresholds and coefficients depend only on the lattice
ratio and the gauge group. -/
theorem retained_vector_walk_value_and_gradient
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w δ Bv Bg : ℝ, 0 < a_w ∧ 0 < δ ∧ 0 ≤ Bv ∧ 0 ≤ Bg ∧
      ∀ S : SeqDom, S.L = L →
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
          {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
          10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
          21 * L ≤ S.L ^ (e - m') →
          (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
          21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U₀ →
            (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
            ∀ (A : Form1 N (SequenceAverages.N0 S)),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
              ∀ α₁ : ℝ, 0 ≤ α₁ →
              RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
              ∀ U : Config N (SequenceAverages.N0 S),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
              (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
              ∃ V : Config N (SequenceAverages.N0 S),
                V = (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) ∧
                (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) ∧
                let D := S.ef ⁻¹' ΩD
                let a := SequenceAverages.a0 S
                let Forms := Form1 N (SequenceAverages.N0 S)
                let Op := Module.End ℂ Forms
                let P : Op := piF1 hG D
                let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
                  (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
                let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
                let F := vectorCubeGreen hM hR hme heM hD hG V
                let G₀ := WalkIdentities.G0 H F
                let R : Op := P * WalkIdentities.RG (Asop S hG V) (Asop S hG V - Δ)
                  (vectorCubeProjectionPart hM hR hme heM hD hG V) H F * P
                let Rc := LinearMap.toContinuousLinearMap R
                IsUnit (ckern P Δ) ∧
                ∀ σ : ℝ, 0 ≤ σ → σ ≤ δ → ∀ (p : Bp S) (J : Forms) (m : ℝ), 0 ≤ m →
                  (∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1))) →
                  ∀ i x,
                    let h := vectorBlockSpacing S x
                    let E := Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))
                    Summable (fun n : ℕ => ‖G₀ ((Rc ^ n) J) i x‖) ∧
                    ‖cinv P Δ J i x‖ ≤ Bv * h ^ 2 * E * m ∧
                    ∀ (b : Bool) (κ : Fin 4),
                      let Dκ := vectorSignedDiff b (a : ℂ) V κ
                      Summable (fun n : ℕ => ‖Dκ (G₀ ((Rc ^ n) J)) i x‖) ∧
                      ‖Dκ (cinv P Δ J) i x‖ ≤ Bg * h * E * m := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, 0, 3, le_rfl, le_rfl, 1, 1, 0, 0, one_pos, one_pos, le_rfl, le_rfl,
      fun S hS => (hex ⟨S, hS⟩).elim⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨mC, eC, mwC, hmC, hmwC, aC, τ, CR, cR, haC, hτ, hCR, hcR, hCon⟩ :=
    retained_vector_walk_contraction_and_series G hGc hG hconn L hL
  obtain ⟨mV, _, aV, Bv, Bg, haV, hBv, hBg, hValue⟩ :=
    retained_vector_walk_kernel_uniform_of_boundary G hGc hG hconn L hL
  let m₀ := max mC mV
  let aw := min aC aV
  let ρ := dsf1 S₀ N / 2
  have hρ : 0 < ρ := div_pos (dsf1_pos S₀ N) (by norm_num)
  let δ := min (τ / 2) (ρ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδτ : δ ≤ τ / 2 := min_le_left _ _
  have hδρ : δ ≤ ρ / 2 := min_le_right _ _
  obtain ⟨RM, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hδ hδ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hL₀ : (0 : ℝ) ≤ L := (zero_lt_one.trans hL').le
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt RM hL'
  obtain ⟨mHalf, hmHalf⟩ := pow_unbounded_of_one_lt (2 * CR * cR) hL'
  obtain ⟨C, hC, hLip⟩ := prof_lip
  let k := vectorCutoffGradientConstant S₀ N Bv Bg ρ C
  have hk : 0 ≤ k := by dsimp only [k, vectorCutoffGradientConstant]; positivity
  let Bval := 96 * (8 * Real.sqrt N * Bv) * c
  let Bgrad := 192 * (L : ℝ) * Real.exp (5 * δ) * k * c
  let mw := max mwC (max mSum mHalf)
  refine ⟨m₀, eC, mw, hmC.trans (le_max_left _ _), hmwC.trans (le_max_left _ _),
    aw, δ, Bval, Bgrad, lt_min haC haV, hδ, by dsimp only [Bval]; positivity,
    by dsimp only [Bgrad]; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmwC' : mwC ≤ S.mM := (le_max_left _ _).trans hmw
  have hM3 : 3 ≤ S.mM := hmwC.trans hmwC'
  obtain ⟨V, hV, hAgree, hConData⟩ :=
    hCon S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hm') he₀ hmwC'
      hRe hn hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  obtain ⟨VP, hVP, _, _, hAd, hP⟩ :=
    hValue S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hm') hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_right _ _))
  rw [hVP.trans hV.symm] at hAd hP
  obtain ⟨hNorm, hUnit, hInv, _, hSumR, hRemainder, _⟩ := hConData
  have hKernel (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T V (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hT : dsf1 T N = dsf1 S₀ N := dsf1_congr (hSL.trans hS₀.symm) N
    have hρT : ρ ≤ 7 / 8 * dsf1 T N := by rw [hT]; dsimp only [ρ]; linarith [dsf1_pos S₀ N]
    exact ⟨hρT, hP q hq⟩
  have hPow (n : ℕ) (hn : n ≤ S.mM) : (L : ℝ) ^ n ≤ (S.L : ℝ) ^ S.mM := by
    rw [hSL]
    exact pow_le_pow_right₀ hL'.le hn
  have hMp : 0 < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hasR : (1 : ℝ) ≤ S.R := by exact_mod_cast S.one_le_R
  have hSize : RM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hmSum.le.trans ((hPow _ ((le_max_left _ _).trans ((le_max_right _ _).trans hmw))).trans
      (le_mul_of_one_le_left hMp.le hasR))
  let bR := CR / (S.L : ℝ) ^ S.mM
  have hbR : 0 ≤ bR := div_nonneg hCR hMp.le
  have hHalf : bR * cR ≤ 1 / 2 := by
    have he := hmHalf.le.trans (hPow _ ((le_max_right _ _).trans ((le_max_right _ _).trans hmw)))
    calc
      _ = (CR * cR) / (S.L : ℝ) ^ S.mM := by dsimp only [bR]; ring
      _ ≤ _ := (div_le_iff₀ hMp).2 (by linarith only [he])
  have hSSum := (hSum S hSL hSize).2 (ρ / 2) hδρ
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM₁ : 1 ≤ (S.L : ℝ) ^ S.mM := by exact one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hM₁), hLr]
  have hkEq : vectorCutoffGradientConstant S N Bv Bg ρ C = k := by
    have hL := hSL.trans hS₀.symm
    simp only [k, vectorCutoffGradientConstant, hL]
  refine ⟨V, hV, hAgree, hUnit, ?_⟩
  dsimp only
  intro σ hσ hδσ p J m hm hJ i x
  have hστ := hδσ.trans hδτ
  have hσρ := hδσ.trans hδρ
  obtain ⟨hVS, hV⟩ := vector_dirichlet_green_value_weighted hG hM hR hme heM hD V hM3
    hBv hρ.le hKernel hτ.le hσ hσρ hστ hbR hcR hHalf hSSum hSumR
    p J hm hJ i x hNorm hInv hRemainder
  refine ⟨hVS, hV.trans_eq ?_, ?_⟩
  · dsimp only [Bval, vectorBlockSpacing]
    ring
  intro b κ
  cases b
  · obtain ⟨hBS, hB⟩ := vector_dirichlet_green_Dbw_weighted hG hM hR hme heM hD
      V hM3 hRMS (fun μ z X => (hAd μ z X).2) hBv hBg hρ.le hC hLip hKernel
      hτ.le hσ hσρ hστ hbR hcR hHalf hSSum hSumR p J hm hJ i κ x hNorm hInv hRemainder
    simp only [vectorSignedDiff, Bool.false_eq_true, ite_false]
    refine ⟨hBS, hB.trans ?_⟩
    let W := (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x) *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m
    have hW : 0 ≤ W := mul_nonneg (mul_nonneg
      (mul_nonneg (SequenceAverages.a0_pos S).le (pow_nonneg hLr.le _)) (Real.exp_pos _).le) hm
    have hExp : Real.exp (5 * σ) ≤ Real.exp (5 * δ) :=
      Real.exp_le_exp.mpr (by linarith only [hδσ])
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ 192 * (L : ℝ)))
      (show 0 ≤ k * c * W by positivity)
    rw [hkEq]
    calc
      _ = 192 * (L : ℝ) * Real.exp (5 * σ) * (k * c * W) := by
        rw [← hSL]
        dsimp only [W]
        ring
      _ ≤ _ := he
      _ = _ := by dsimp only [Bgrad, W, vectorBlockSpacing]; ring
  · obtain ⟨hFS, hF⟩ := vector_dirichlet_green_Dfw_weighted hG hM hR hme heM hD
      V hM3 hBv hBg hρ.le hC hLip hKernel hτ.le hσ hσρ hστ hbR hcR hHalf
      hSSum hSumR p J hm hJ i κ x hNorm hInv hRemainder
    simp only [vectorSignedDiff, ite_true]
    refine ⟨hFS, hF.trans ?_⟩
    have hexp : 1 ≤ Real.exp (5 * δ) := Real.one_le_exp (by positivity)
    have hL₁ : (1 : ℝ) ≤ L := hL'.le
    have hFac : (96 : ℝ) ≤ 192 * (L : ℝ) * Real.exp (5 * δ) := by
      have hmul := mul_le_mul hL₁ hexp (by norm_num : (0 : ℝ) ≤ 1) hL₀
      nlinarith only [hmul]
    rw [hkEq]
    let a := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x
    have ha : 0 ≤ a := by
      dsimp only [a]
      exact mul_nonneg (SequenceAverages.a0_pos S).le (pow_nonneg hLr.le _)
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hFac hk) ha) hc) (Real.exp_pos (-(σ * S.dF
          (bc S.toDomSeq x) p.1))).le) hm
    calc
      _ = 96 * k * a * c * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m := by
        dsimp only [a]; ring
      _ ≤ _ := he
      _ = _ := by dsimp only [Bgrad, vectorBlockSpacing, a]; ring

end WalkLocal
end CoreLean
