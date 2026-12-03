import CoreLean.WalkVectorDirichletWideLeftL2
import CoreLean.WalkVectorDirichletForwardSourceSeries
import CoreLean.WalkClippedVectorSignedSecondL2

/-! Weighted pointwise estimates for a source difference of Green. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse BlockCalc ConcretePairing PairConcrete SequenceSymmetry
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 5300 in
set_option maxHeartbeats 3900000 in
/-- Both signed source differences of the actual retained Green inverse
have the weighted order-one pointwise profile. The left series is
absolutely summable in the weighted supremum norm. -/
theorem retained_vector_walk_source_gradient_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w σ C : ℝ, 0 < a_w ∧ 0 < σ ∧ 0 ≤ C ∧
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
                let Rtc := LinearMap.toContinuousLinearMap Rt
                ∀ (d : Bool) (p : Bp S) (J : Forms) (m : ℝ), 0 ≤ m →
                  (∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) →
                  ∀ κ : Fin 4,
                  let Jd := vectorSignedDiff d (a : ℂ) V κ J
                  let w (x : Site (SequenceAverages.N0 S)) :=
                    Real.exp (σ * S.dF (bc S.toDomSeq x) p.1) / vectorBlockSpacing S x
                  Summable (fun n : ℕ => ‖(fun i x => (w x : ℂ) • ((Rtc ^ n) (G₀ Jd)) i x : Forms)‖) ∧
                  ∀ i x, ‖cinv P Δ Jd i x‖ ≤ C * m * vectorBlockSpacing S x *
                    Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
  obtain ⟨mC, eC, mwC, hmC, hmwC, aC, _, _, _, haC, _, _, _, hForward⟩ :=
    retained_vector_walk_contraction_and_series G hGc hG hconn L hL
  obtain ⟨mT, eT, mwT, _, _, aT, τ, BT, cR, haT, hτ, hBT, hcR, hTranspose⟩ :=
    retained_vector_walk_transposed_remainder G hGc hG hconn L hL
  obtain ⟨mP, eP, mwP, _, _, aP, δ, _, _, _, haP, hδ, _, _, _, hProjection⟩ :=
    retained_vector_walk_projection_of_boundary G hGc hG hconn L hL
  obtain ⟨mE, _, aE, Bv, Bg, haE, hBv, hBg, hElliptic⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  let ρ := δ / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let σ := min (τ / 4) (ρ / 2)
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hστ : σ ≤ τ / 4 := min_le_left _ _
  have hσρ : σ ≤ ρ / 2 := min_le_right _ _
  obtain ⟨R₀, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hσ hσ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  let k := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ) * Real.exp (ρ + 2 * σ) *
    (1 + 2 * (776 * max C₁ 3 * (L : ℝ) + 3) * L * Real.exp (5 * σ))
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  let C := 192 * Real.exp (5 * σ) * k * c
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let m₀ := max (max mC mT) (max mP mE)
  let e₀ := max (max eC eT) (max eP mSum)
  let mw := max (max mwC mwT) (max mwP mSum)
  let aw := min (min aC aT) (min aP aE)
  refine ⟨m₀, e₀, mw, hmC.trans ((le_max_left _ _).trans (le_max_left _ _)),
    hmwC.trans ((le_max_left _ _).trans (le_max_left _ _)),
    aw, σ, C, lt_min (lt_min haC haT) (lt_min haP haE), hσ, hC, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmCT : max mC mT ≤ m' := (le_max_left _ _).trans hm'
  have hmPE : max mP mE ≤ m' := (le_max_right _ _).trans hm'
  have heCT : max eC eT ≤ e := (le_max_left _ _).trans he₀
  have hePS : max eP mSum ≤ e := (le_max_right _ _).trans he₀
  have hwCT : max mwC mwT ≤ S.mM := (le_max_left _ _).trans hmw
  have hwP : mwP ≤ S.mM := (le_max_left _ _).trans ((le_max_right _ _).trans hmw)
  have hw : mSum ≤ S.mM := (le_max_right _ _).trans ((le_max_right _ _).trans hmw)
  have h3 : 3 ≤ S.mM := hmwC.trans ((le_max_left _ _).trans hwCT)
  have hSmallCT := hSmall.trans (min_le_left _ _)
  have hSmallPE := hSmall.trans (min_le_right _ _)
  obtain ⟨V, hV, hAgree, hForwardData⟩ :=
    hForward S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hmCT)
      ((le_max_left _ _).trans heCT) ((le_max_left _ _).trans hwCT) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmallCT.trans (min_le_left _ _))
  obtain ⟨VT, hVT, _, hGroup, hTransposeData⟩ :=
    hTranspose S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hmCT)
      ((le_max_right _ _).trans heCT) ((le_max_right _ _).trans hwCT) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmallCT.trans (min_le_right _ _))
  obtain ⟨VP, hVP, _, _, _, hδS, hUnits, hProj⟩ :=
    hProjection S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hmPE)
      ((le_max_left _ _).trans hePS) hwP hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmallPE.trans (min_le_left _ _))
  obtain ⟨VE, hVE, _, _, hLocalAd, hLocal⟩ :=
    hElliptic S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hmPE) hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmallPE.trans (min_le_right _ _))
  rw [hVT.trans hV.symm] at hGroup hTransposeData
  rw [hVP.trans hV.symm] at hUnits hProj
  rw [hVE.trans hV.symm] at hLocal hLocalAd
  obtain ⟨_, hVunit, _, _, _, _, _⟩ := hForwardData
  obtain ⟨hHalf, _, hSumR, hProfT⟩ := hTransposeData
  let Forms := Form1 N (SequenceAverages.N0 S)
  let Op := Module.End ℂ Forms
  let M := (S.L : ℝ) ^ S.mM
  let b := BT / M
  have hLr : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hMpos : 0 < M := pow_pos hLr _
  have hb : 0 ≤ b := div_nonneg hBT hMpos.le
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hPow : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hPow), hLr]
  have hPow (n : ℕ) (hn : n ≤ S.mM) : (L : ℝ) ^ n ≤ M := by
    dsimp only [M]
    rw [hSL]
    exact pow_le_pow_right₀ hL'.le hn
  have hSize : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hmSum.le.trans ((hPow _ hw).trans (le_mul_of_one_le_left hMpos.le (by exact_mod_cast S.one_le_R)))
  have hRate : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ τ / 2 := by
    have hε := (hSum S hSL hSize).1.2
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hε
    linarith only [hε, hστ, hσ]
  have hRMT (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hR' : 2 * S.L ≤ S.L ^ (e - m') := by rw [← hSL] at hRe; omega
    change 2 * (S.L : ℝ) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
    exact_mod_cast hR'.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hCube (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), V, 0, 1, Dq⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG Dq) (vectorCubeOp hM hR hme heM hD hG V q)) := by
    obtain ⟨_, _, _, _, hScalar, hBlock, _⟩ := hProj q hq
    refine ⟨hScalar, hBlock, ?_⟩
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Δq : Op := DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1
      (scalarCubeDir (S := S) hM hR hme heM hD q) (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
    have hΔq : vectorCubeOp hM hR hme heM hD hG V q = Δq := by
      unfold vectorCubeOp
      exact dite_eq_left hq
    rw [hΔq]
    exact (hLocal q hq).2.2.1
  have hKernel₀ (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T V (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg ∧
        ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hTSize : R₀ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      change R₀ ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      rw [← pow_add, show e - m' + m' = e by omega, Nat.cast_pow, hSL]
      exact hmSum.le.trans (pow_le_pow_right₀ hL'.le ((le_max_right _ _).trans hePS))
    have hδT : δ ≤ dsf1 T N := by
      simpa only [dsf1_congr (show S.L = T.L from rfl) N] using hδS
    have hρT : ρ ≤ 7 / 8 * dsf1 T N := by
      dsimp only [ρ]
      linarith only [hδT, dsf1_pos T N]
    exact ⟨hρT, (hLocal q hq).1, (hSum T hSL hTSize).2 _ hσρ⟩
  have hkEq : vectorCutoffSourceConstant S N Bv ρ σ C₁ = k := by
    simp only [vectorCutoffSourceConstant, k, hSL]
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro d p J m hm hJ κ
  cases d
  · obtain ⟨hs, hv⟩ := vector_dirichlet_green_source_Dbw hG hM hR hme heM hD V hGroup
      h3 hRMS hn hRMT hBv hBg hρ.le hσ.le hσρ hC₁ hc hLip
      (fun μ x Z => (hLocalAd μ x Z).2) hKernel₀ hb hcR hRate hSumR hHalf
      p J hm hJ κ hUnits.1 hUnits.2 hVunit hCube hProfT
    simp only [vectorSignedDiff, Bool.false_eq_true, ite_false]
    refine ⟨hs, ?_⟩
    intro i x
    have hE := Real.one_le_exp (show 0 ≤ 5 * σ by positivity)
    have hNum : (96 : ℝ) ≤ 192 * Real.exp (5 * σ) := by linarith only [hE]
    have hCoeff : 96 * k * c ≤ C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNum hk) hc
    have he := hv i x
    rw [hkEq] at he
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCoeff hm) (vectorBlockSpacing_pos S x).le) (Real.exp_pos _).le)
  · obtain ⟨hs, hv⟩ := vector_dirichlet_green_source_Dfw hG hM hR hme heM hD V hGroup
      h3 hRMS hn hRMT hBv hBg hρ.le hσ.le hσρ hC₁ hc hLip hLocalAd
      hKernel₀ hb hcR hRate hSumR hHalf p J hm hJ κ hUnits.1 hUnits.2 hVunit hCube hProfT
    simp only [vectorSignedDiff, ite_true]
    refine ⟨hs, ?_⟩
    intro i x
    simpa only [C, hkEq] using hv i x

end CoreLean.WalkLocal
