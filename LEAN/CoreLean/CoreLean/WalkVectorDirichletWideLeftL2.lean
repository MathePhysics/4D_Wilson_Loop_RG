import CoreLean.WalkVectorDirichletWideContraction
import CoreLean.WalkVectorDirichletWideTransposeRemainder
import CoreLean.WalkVectorDirichletSeriesLeft

/-! The physical Hilbert–Schmidt contraction and the left vector Green series. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  CompressedInverse BlockCalc ConcretePairing PairConcrete SequenceSymmetry
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2700000 in
/-- On the canonical wide-field extension the weighted forward and
transposed profiles give the half contraction in the physical
Hilbert–Schmidt norm. The actual inverse also has the left Neumann series. -/
theorem retained_vector_walk_left_series_and_remainder_l2
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w : ℝ, 0 < a_w ∧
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
                let Rt : Op := ∑ q, P * vectorDirichletFactorT hG hM hR hme heM hD V q * P
                let Rtc := LinearMap.toContinuousLinearMap Rt
                ‖Rtc‖ ≤ 1 / 2 ∧
                cinv P Δ = ((∑' n : ℕ, Rtc ^ n : Forms →L[ℂ] Forms) : Op) * G₀ ∧
                ∀ f : Forms,
                  √(∑ x, SequenceAverages.a0 S ^ 4 * ∑ i, hs2 (R f i x)) ≤
                    (1 / 2) * √(∑ x, SequenceAverages.a0 S ^ 4 * ∑ i, hs2 (f i x)) := by
  classical
  obtain ⟨mC, eC, mwC, hmC, hmwC, aForward, τC, BC, _, haC, hτC, hBC, _, hForward⟩ :=
    retained_vector_walk_contraction_and_series G hGc hG hconn L hL
  obtain ⟨mT, eT, mwT, _, _, aT, τT, BT, _, haT, hτT, hBT, _, hTranspose⟩ :=
    retained_vector_walk_transposed_remainder G hGc hG hconn L hL
  obtain ⟨mP, eP, mwP, _, _, aP, _, _, _, _, haP, _, _, _, _, hProjection⟩ :=
    retained_vector_walk_projection_of_boundary G hGc hG hconn L hL
  obtain ⟨mE, _, aE, _, _, haE, _, _, hElliptic⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  let σ := min τC τT
  have hσ : 0 < σ := lt_min hτC hτT
  obtain ⟨R₀, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hσ hσ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  let B := max BC BT
  have hB : 0 ≤ B := hBC.trans (le_max_left _ _)
  obtain ⟨mHalf, hmHalf⟩ := pow_unbounded_of_one_lt (2 * (N : ℝ) ^ 2 * B * c) hL'
  let m₀ := max (max mC mT) (max mP mE)
  let e₀ := max (max eC eT) eP
  let mw := max (max mwC mwT) (max mwP (max mSum mHalf))
  let aw := min (min aForward aT) (min aP aE)
  refine ⟨m₀, e₀, mw, hmC.trans ((le_max_left _ _).trans (le_max_left _ _)),
    hmwC.trans ((le_max_left _ _).trans (le_max_left _ _)),
    aw, lt_min (lt_min haC haT) (lt_min haP haE), ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmCT : max mC mT ≤ m' := (le_max_left _ _).trans hm'
  have hmPE : max mP mE ≤ m' := (le_max_right _ _).trans hm'
  have heCT : max eC eT ≤ e := (le_max_left _ _).trans he₀
  have hwCT : max mwC mwT ≤ S.mM := (le_max_left _ _).trans hmw
  have hwP : mwP ≤ S.mM := (le_max_left _ _).trans ((le_max_right _ _).trans hmw)
  have hw : max mSum mHalf ≤ S.mM := (le_max_right _ _).trans ((le_max_right _ _).trans hmw)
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
  obtain ⟨VP, hVP, _, _, _, _, hUnits, hProj⟩ :=
    hProjection S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hmPE)
      ((le_max_right _ _).trans he₀) hwP hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmallPE.trans (min_le_left _ _))
  obtain ⟨VE, hVE, _, _, _, hLocal⟩ :=
    hElliptic S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hmPE) hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmallPE.trans (min_le_right _ _))
  rw [hVT.trans hV.symm] at hGroup hTransposeData
  rw [hVP.trans hV.symm] at hUnits hProj
  rw [hVE.trans hV.symm] at hLocal
  obtain ⟨_, hVunit, _, _, _, hProf, _⟩ := hForwardData
  obtain ⟨_, hNormT, _, hProfT⟩ := hTransposeData
  let Fine := Site (SequenceAverages.N0 S)
  let Forms := Form1 N (SequenceAverages.N0 S)
  let Op := Module.End ℂ Forms
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG V
  let R : Op := P * WalkIdentities.RG (Asop S hG V) (Asop S hG V - Δ)
    (vectorCubeProjectionPart hM hR hme heM hD hG V) H F * P
  let Rt : Op := ∑ q, P * vectorDirichletFactorT hG hM hR hme heM hD V q * P
  let a := SequenceAverages.a0 S
  have hLr : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hMpos : 0 < (S.L : ℝ) ^ S.mM := pow_pos hLr _
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hPow : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hPow), hLr]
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
  have hLeft := vector_dirichlet_series_left hG hM hR hme heM hD V hGroup
    (show 2 ≤ S.mM by omega) hRMS hn hRMT hUnits.1 hUnits.2 hVunit hCube (hNormT.trans_lt (by norm_num))
  refine ⟨V, hV, hAgree, hNormT, hLeft, ?_⟩
  let Lq (q : (WalkBridge.toScales S hM hR).Idx) : Op := P * vectorDirichletFactor hM hR hme heM hD hG V q * P
  have hSumR : ∑ q, Lq q = R := by
    dsimp only [Lq, R, WalkIdentities.RG]
    rw [Finset.mul_sum, Finset.sum_mul]
    rfl
  have hAdj := WalkIdentities.IsAdj.sum Finset.univ
    (vector_dirichlet_factor_families_adjoint hG hM hR hme heM hD V hGroup hUnits.1 hUnits.2 hCube)
  have hPair (f g : Forms) : ∑ x, ∑ i, ntr (R f i x * g i x) = ∑ x, ∑ i, ntr (f i x * Rt g i x) := by
    have he (f g : Forms) : pairForm1 (aC S) f g = (aC S) ^ 4 * ∑ x, ∑ i, ntr (f i x * g i x) := by
      simp only [pairForm1_apply', wpair_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hp := hAdj f g
    change pairForm1 (aC S) ((∑ q, Lq q) f) g = pairForm1 (aC S) f (Rt g) at hp
    rw [hSumR, he, he] at hp
    exact mul_left_cancel₀ (pow_ne_zero _ (aC_ne S)) hp
  have hPow (n : ℕ) (hn : n ≤ S.mM) : (L : ℝ) ^ n ≤ (S.L : ℝ) ^ S.mM := by
    rw [hSL]
    exact pow_le_pow_right₀ hL'.le hn
  have hSize : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hmSum.le.trans ((hPow _ ((le_max_left _ _).trans hw)).trans
      (le_mul_of_one_le_left hMpos.le (by exact_mod_cast S.one_le_R)))
  let b := B / (S.L : ℝ) ^ S.mM
  have hb : 0 ≤ b := div_nonneg hB hMpos.le
  have hHalf : (N : ℝ) ^ 2 * (b * c) ≤ 1 / 2 := by
    have h := hmHalf.le.trans (hPow _ ((le_max_right _ _).trans hw))
    calc
      _ = ((N : ℝ) ^ 2 * B * c) / (S.L : ℝ) ^ S.mM := by dsimp only [b]; ring
      _ ≤ _ := (div_le_iff₀ hMpos).2 (by linarith only [h])
  let bl (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hProfile (p : Bp S) (J : Forms) (m : ℝ) (hJ : ∀ i x, ‖J i x‖ ≤ m)
      (hSrc : ∀ i x, bl x ≠ p → J i x = 0) (i : Fin 4) (x : Fine) :
      ‖R J i x‖ ≤ b * Real.exp (-(σ * dB S (bl x) p)) * m ∧
      ‖Rt J i x‖ ≤ b * Real.exp (-(σ * dB S (bl x) p)) * m := by
    have hm : 0 ≤ m := (norm_nonneg _).trans (hJ i x)
    have hs j z (hz : bc S.toDomSeq z ≠ p.1) : J j z = 0 :=
      hSrc j z (fun hz' => hz (congrArg Subtype.val hz'))
    have hRate (τ : ℝ) (hτ : σ ≤ τ) : Real.exp (-(τ * dB S (bl x) p)) ≤
        Real.exp (-(σ * dB S (bl x) p)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hτ (dB_nonneg S _ _)))
    have hFinal (C τ : ℝ) (hC : C ≤ B) (hτ : σ ≤ τ) :
        C / (S.L : ℝ) ^ S.mM * Real.exp (-(τ * dB S (bl x) p)) * m ≤
          b * Real.exp (-(σ * dB S (bl x) p)) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_right hC hMpos.le)
        (hRate τ hτ) (Real.exp_pos _).le hb) hm
    exact ⟨(hProf p J m hJ hs i x).trans (hFinal BC τC (le_max_left _ _) (min_le_left _ _)),
      (hProfT p J m hJ hs i x).trans (hFinal BT τT (le_max_right _ _) (min_le_right _ _))⟩
  intro f
  have hL2 := WalkGSeries.L2_of_blocks (a ^ 4) (by positivity) R Rt hPair bl (dB S) hb hc
    ((hSum S hSL hSize).2 σ le_rfl)
    (fun p J m hJ hS i x => (hProfile p J m hJ hS i x).1)
    (fun p J m hJ hS i x => (hProfile p J m hJ hS i x).2) f
  let squareNorm := ∑ x, a ^ 4 * ∑ i, hs2 (f i x)
  have hnon : 0 ≤ squareNorm := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hs2_nonneg _)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hNpow : (N : ℝ) ^ 3 ≤ ((N : ℝ) ^ 2) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hN (by decide)
  have hS : (N : ℝ) ^ 3 * (b * c) ^ 2 ≤ 1 / 4 := by
    calc
      _ ≤ ((N : ℝ) ^ 2) ^ 2 * (b * c) ^ 2 := mul_le_mul_of_nonneg_right hNpow (sq_nonneg (b * c))
      _ = ((N : ℝ) ^ 2 * (b * c)) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hHalf _
      _ = _ := by norm_num
  have hS' : (N : ℝ) ^ 3 * (b * c) * (b * c) ≤ 1 / 4 := by
    calc
      _ = (N : ℝ) ^ 3 * (b * c) ^ 2 := by ring
      _ ≤ _ := hS
  have hBound := hL2.trans (mul_le_mul_of_nonneg_right hS' hnon)
  refine (Real.sqrt_le_sqrt hBound).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end CoreLean.WalkLocal
