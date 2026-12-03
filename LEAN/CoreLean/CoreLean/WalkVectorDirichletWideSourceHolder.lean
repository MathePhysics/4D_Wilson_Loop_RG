import CoreLean.WalkVectorDirichletWideTransposeHolder
import CoreLean.WalkVectorDirichletWideLeftL2
import CoreLean.WalkVectorDirichletHolderSourceGreen

/-! The source Hölder estimates for the actual retained Green inverse. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SmallFieldDecay SFBox
  SequenceOperators CompressedInverse BlockCalc Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 5500 in
set_option maxHeartbeats 4500000 in
/-- The left Green series gives the source Hölder estimate at every
positive output scale, with absolute summability for both signed
source differences. -/
theorem retained_vector_walk_source_holder_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w σ : ℝ, 0 < a_w ∧ 0 < σ ∧
      ∀ βlo βhi : ℝ, 0 < βlo → βhi < 1 → ∃ B₀ Bβ : ℝ, 0 ≤ B₀ ∧ 0 ≤ Bβ ∧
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
                let Rt : Op := ∑ q, P * vectorDirichletFactorT hG hM hR hme heM hD V q * P
                let Rc := LinearMap.toContinuousLinearMap Rt
                ∀ (d : Bool) (β : ℝ), βlo ≤ β → β ≤ βhi → ∀ (y p : Bp S), 1 ≤ S.toDomSeq.sc y.1 →
                  ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) (Z₀ Zβ : ℝ),
                    0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
                  ∀ (i ν : Fin 4) (J : Forms) (m : ℝ), 0 ≤ m →
                    (∀ i x, ‖J i x‖ ≤ m) → (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
                  let Jd := vectorSignedDiff d (a : ℂ) V ν J
                  Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) V β
                    (fun (_ : Unit) x => (ζ x : ℂ) • ((Rc ^ n) (G₀ Jd)) i x)) ∧
                  holderNorm S.L (S.toDomSeq.sc y.1) V β
                    (fun (_ : Unit) x => (ζ x : ℂ) • cinv P Δ Jd i x) ≤
                    (B₀ * Z₀ + Bβ * Zβ) * (a * aB S y) * Real.exp (-(σ * dB S y p)) * m := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, 0, 3, le_rfl, le_rfl, 1, 1, one_pos, one_pos,
      fun _ _ _ _ => ⟨0, 0, le_rfl, le_rfl, fun S hS => (hex ⟨S, hS⟩).elim⟩⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨mL, eL, mwL, hmL, hmwL, aL, haL, hLeft⟩ :=
    retained_vector_walk_left_series_and_remainder_l2 G hGc hG hconn L hL
  obtain ⟨mT, eT, mwT, _, _, aT, τ, BT, cR, haT, hτ, hBT, hcR, hTranspose⟩ :=
    retained_vector_walk_transposed_remainder G hGc hG hconn L hL
  obtain ⟨mR, eR, mwR, _, _, aR, η, haR, hη, hHolder⟩ :=
    retained_vector_walk_transposed_remainder_holder G hGc hG hconn L hL
  obtain ⟨mE, _, aE, Bv, Bg, haE, hBv, hBg, hElliptic⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  obtain ⟨mO, _, aO, haO, hOne⟩ :=
    retained_vector_walk_one_sided_holder_uniform_of_boundary G hGc hG hconn L hL
  let ρ := dsf1 S₀ N / 2
  have hρ : 0 < ρ := div_pos (dsf1_pos S₀ N) (by norm_num)
  let σ := min (η / 4) (min (τ / 4) (ρ / 4))
  have hσ : 0 < σ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hση : σ ≤ η / 4 := min_le_left _ _
  have hστ : σ ≤ τ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hσρ : σ ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R₀, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hσ hσ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  let m₀ := max (max mL mT) (max mR (max mE mO))
  let e₀ := max (max eL eT) (max eR mSum)
  let mw := max (max mwL mwT) (max mwR mSum)
  let aw := min (min aL aT) (min aR (min aE aO))
  refine ⟨m₀, e₀, mw, hmL.trans ((le_max_left _ _).trans (le_max_left _ _)),
    hmwL.trans ((le_max_left _ _).trans (le_max_left _ _)), aw,
    σ, lt_min (lt_min haL haT) (lt_min haR (lt_min haE haO)), hσ, ?_⟩
  intro βlo βhi hlo hhi
  obtain ⟨R₀', Rβ, hR₀, hRβ, hRows⟩ := hHolder βlo βhi hlo hhi
  obtain ⟨B, hB, hOneSide⟩ := hOne βlo βhi hlo hhi
  let k := vectorCutoffSourceConstant S₀ N Bv ρ σ C₁
  let T₀ := 96 * k * c * Real.exp (σ * (8 * L + 2))
  let H₀ (Z₀ Zβ : ℝ) := R₀' * Z₀ + Rβ * Zβ
  let A₀ (Z₀ Zβ : ℝ) := 48 * vectorSourceHolderFactorConstant L N C₁ ρ σ Bv Bg B 2 c Z₀ Zβ
  let K (Z₀ Zβ : ℝ) := A₀ Z₀ Zβ + 2 * (H₀ Z₀ Zβ * L * c * T₀)
  have hK (Z₀ Zβ : ℝ) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) : 0 ≤ K Z₀ Zβ := by
    dsimp only [K, A₀, H₀, T₀, k, vectorCutoffSourceConstant, vectorSourceHolderFactorConstant]
    positivity
  have hLinear (Z₀ Zβ : ℝ) : K Z₀ Zβ = K 1 0 * Z₀ + K 0 1 * Zβ := by
    dsimp only [K, A₀, H₀, vectorSourceHolderFactorConstant]
    ring
  refine ⟨K 1 0, K 0 1, hK _ _ zero_le_one le_rfl, hK _ _ le_rfl zero_le_one, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmLT : max mL mT ≤ m' := (le_max_left _ _).trans hm'
  have hmREO : max mR (max mE mO) ≤ m' := (le_max_right _ _).trans hm'
  have hmEO : max mE mO ≤ m' := (le_max_right _ _).trans hmREO
  have heLT : max eL eT ≤ e := (le_max_left _ _).trans he₀
  have heRS : max eR mSum ≤ e := (le_max_right _ _).trans he₀
  have hwLT : max mwL mwT ≤ S.mM := (le_max_left _ _).trans hmw
  have hwRS : max mwR mSum ≤ S.mM := (le_max_right _ _).trans hmw
  have hM3 := hmwL.trans ((le_max_left _ _).trans hwLT)
  have haLT := hSmall.trans (min_le_left _ _)
  have haREO := hSmall.trans (min_le_right _ _)
  have haEO := haREO.trans (min_le_right _ _)
  obtain ⟨V, hV, hAgree, hLData⟩ :=
    hLeft S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hmLT) ((le_max_left _ _).trans heLT)
      ((le_max_left _ _).trans hwLT) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haLT.trans (min_le_left _ _))
  obtain ⟨VT, hVT, _, _, hTData⟩ :=
    hTranspose S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hmLT) ((le_max_right _ _).trans heLT)
      ((le_max_right _ _).trans hwLT) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haLT.trans (min_le_right _ _))
  obtain ⟨VR, hVR, _, hRData⟩ :=
    hRows S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hmREO) ((le_max_left _ _).trans heRS)
      ((le_max_left _ _).trans hwRS) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haREO.trans (min_le_left _ _))
  obtain ⟨VE, hVE, _, _, hAd, hEl⟩ :=
    hElliptic S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hmEO) hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haEO.trans (min_le_left _ _))
  obtain ⟨VO, hVO, _, _, _, hPaths, hOData⟩ :=
    hOneSide S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hmEO) hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haEO.trans (min_le_right _ _))
  rw [hVT.trans hV.symm] at hTData
  rw [hVR.trans hV.symm] at hRData
  rw [hVE.trans hV.symm] at hAd hEl
  rw [hVO.trans hV.symm] at hPaths hOData
  obtain ⟨hRatio, hNorm, hSumR, hRem⟩ := hTData
  let M := (S.L : ℝ) ^ S.mM
  let bR := BT / M
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hLr : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hMpos : 0 < M := pow_pos hLr _
  have hM₁ : 1 ≤ M := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hb : 0 ≤ bR := div_nonneg hBT hMpos.le
  have hPow (n : ℕ) (hn : n ≤ S.mM) : (L : ℝ) ^ n ≤ M := by
    dsimp only [M]
    rw [hSL]
    exact pow_le_pow_right₀ hL'.le hn
  have hSize : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hmSum.le.trans ((hPow _ ((le_max_right _ _).trans hwRS)).trans
      (le_mul_of_one_le_left hMpos.le (by exact_mod_cast S.one_le_R)))
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hM₁), hLr]
  have hLoss : ε ≤ σ := by
    have h := (hSum S hSL hSize).1.2
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at h
    exact h.trans (by linarith only [hσ])
  have hRate : σ ≤ (η - ε) / 2 := by linarith only [hLoss, hση, hσ]
  have hRateR : σ + ε ≤ τ / 2 := by linarith only [hLoss, hστ]
  have hLocal (d : Bool) (β : ℝ) (hβlo : βlo ≤ β) (hβhi : β ≤ βhi)
      (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let F := vectorCubeGreen hM hR hme heM hD hG V q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T V F Bv Bg ∧
      ClippedVectorSignedSourceHolderKernel T V F d β σ B ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c) := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hTSize : R₀ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      change R₀ ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      rw [← pow_add, show e - m' + m' = e by omega, Nat.cast_pow, hSL]
      exact hmSum.le.trans (pow_le_pow_right₀ hL'.le ((le_max_right _ _).trans heRS))
    have hRMT : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      have hR' : 2 * S.L ≤ S.L ^ (e - m') := by rw [← hSL] at hRe; omega
      change 2 * (S.L : ℝ) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      exact_mod_cast hR'.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
    have hdT : dsf1 T N = dsf1 S₀ N := dsf1_congr (hSL.trans hS₀.symm) N
    have hρT : ρ ≤ 7 / 8 * dsf1 T N := by
      rw [hdT]
      dsimp only [ρ]
      linarith only [dsf1_pos S₀ N]
    exact ⟨hRMT, hρT, (hEl q hq).1, clipped_signed_source_holder_rate_mono hB
      (by linarith only [hσρ, hρT, hρ]) ((hOData q hq).2 d β hβlo hβhi).2,
      (hSum T hSL hTSize).2 _ (by linarith only [hσρ, hρ])⟩
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro d β hβlo hβhi y p hy ζ Z₀ Zβ hZ₀ hZβ hζ i ν J m hm hJ hSrc
  let BH := H₀ Z₀ Zβ
  have hBH : 0 ≤ BH := by dsimp only [BH, H₀]; positivity
  have h := vector_dirichlet_green_signed_source_holder_of_rows hG hM hR hme heM hD V d hM3 hRMS
    (hlo.trans_le hβlo) (hβhi.trans hhi.le) hρ.le hσ.le (by linarith only [hσρ, hρ])
    hC₁ hBv hBg hB hc (by norm_num : (1 : ℝ) ≤ 2) hZ₀ hZβ hLip hAd
    y p hy (hPaths y) ζ hζ (hLocal d β hβlo hβhi) hb hcR hBH hc hRate hRateR
    (hRatio.trans_lt (by norm_num)) hSumR ((hSum S hSL hSize).2 _ hRate y)
    i ν J m hm hJ hSrc (hNorm.trans_lt (by norm_num)) hLData.2.1 hRem
    (fun z f n hn hf hs =>
      (hRData β hβlo hβhi y z hy ζ Z₀ Zβ hZ₀ hZβ hζ f n hn hf hs i).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_self hBH hM₁) (Real.exp_pos _).le) hn))
  refine ⟨h.1, h.2.trans ?_⟩
  let s := SequenceAverages.a0 S * aB S y
  let E := Real.exp (-(σ * dB S y p))
  let M₀ := A₀ Z₀ Zβ * s * E * m
  let X := (BH * (S.L : ℝ) * s) * c * E * (T₀ * m)
  let θ := bR * (S.L : ℝ) * cR
  have hs : 0 ≤ s := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hX : 0 ≤ X := by dsimp only [X, T₀, k, vectorCutoffSourceConstant, E]; positivity
  have hDen : 0 < 1 - θ := by linarith only [hRatio]
  have hTail : X / (1 - θ) ≤ 2 * X := by
    apply (div_le_iff₀ hDen).2
    nlinarith only [mul_le_mul_of_nonneg_left hRatio hX]
  have hkEq : vectorCutoffSourceConstant S N Bv ρ σ C₁ = k := by
    simp only [vectorCutoffSourceConstant, k, hSL, hS₀]
  have hLeadEq : vectorSourceHolderFactorConstant S.L N C₁ ρ σ Bv Bg B 2 c Z₀ Zβ =
      vectorSourceHolderFactorConstant L N C₁ ρ σ Bv Bg B 2 c Z₀ Zβ := by rw [hSL]
  calc
    _ = M₀ + X / (1 - θ) := by
      rw [hkEq, hLeadEq]
      dsimp only [M₀, A₀, X, T₀, θ, bR, M, s, E]
      rw [hSL]
      ring
    _ ≤ M₀ + 2 * X := add_le_add le_rfl hTail
    _ = K Z₀ Zβ * s * E * m := by
      dsimp only [M₀, X, BH, K]
      rw [hSL]
      ring
    _ = _ := by rw [hLinear]

end CoreLean.WalkLocal
