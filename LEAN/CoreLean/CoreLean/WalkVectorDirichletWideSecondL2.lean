import CoreLean.WalkVectorDirichletWideContraction
import CoreLean.WalkVectorDirichletWideTranspose
import CoreLean.WalkVectorDirichletWideSecondL2Kernel
import CoreLean.WalkVectorDirichletSecondSourceL2

/-! The physical second-difference bounds on one side of the Green inverse. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SmallPlaquettes
  SequenceOperators BlockCalc SequenceSymmetry ConcretePairing PairConcrete VecUnits CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 5400 in
set_option maxHeartbeats 3700000 in
/-- The actual wide-field Green inverse has the uniform physical
second-difference estimate on either side, for the specified signs. -/
theorem retained_vector_walk_pure_second_l2_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (outSign inSign : Bool) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w r C : ℝ, 0 < a_w ∧ 0 < r ∧ 0 ≤ C ∧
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
                let P := piF1 hG D
                let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
                  (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
                ∀ (y p : Bp S) (κ ν : Fin 4) (J : Form1 N (SequenceAverages.N0 S)),
                  SuppIn (↑(Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : Set (Site (SequenceAverages.N0 S))) J →
                  let Y := (↑(Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) : Set (Site (SequenceAverages.N0 S)))
                  let u := cinv P Δ
                  let D₁ := vectorSignedDiff outSign (a : ℂ) V κ
                  let D₂ := vectorSignedDiff inSign (a : ℂ) V ν
                  let E := C * Real.exp (-(r * S.dF y.1 p.1)) * n2 J
                  n2 (restr Y (D₁ (D₂ (u J)))) ≤ E ∧
                    n2 (restr Y (u (D₁ (D₂ J)))) ≤ E := by
  classical
  obtain ⟨mF, eF, mwF, hmF, hmwF, aF, τF, BF, _, haF, hτF, hBF, _, hForward⟩ :=
    retained_vector_walk_contraction_and_series G hGc hG hconn L hL
  obtain ⟨mT, eT, mwT, _, _, aT, τT, BT, haT, hτT, hBT, hTranspose⟩ :=
    retained_vector_walk_transposed_factor G hGc hG hconn L hL
  obtain ⟨mP, eP, mwP, _, _, aP, _, _, _, _, haP, _, _, _, _, hProjection⟩ :=
    retained_vector_walk_projection_of_boundary G hGc hG hconn L hL
  obtain ⟨mK, _, aK, ρ, Cv, haK, hρ, hCv, hKernel⟩ :=
    retained_vector_walk_l2_kernel_of_boundary G hGc hG hconn L hL
  obtain ⟨mE, _, aE, _, _, haE, _, _, hElliptic⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  obtain ⟨mO, _, aO, ρO, BO, haO, hρO, hBO, hOut⟩ :=
    retained_vector_walk_second_l2_kernel_of_boundary G hGc hG outSign inSign hconn L hL
  obtain ⟨mI, _, aI, ρI, BI, haI, hρI, hBI, hIn⟩ :=
    retained_vector_walk_second_l2_kernel_of_boundary G hGc hG (!inSign) (!outSign) hconn L hL
  let τ := min τF τT
  have hτ : 0 < τ := lt_min hτF hτT
  let r := min (τ / 4) (min (ρ / 4) (min (ρO / 4) (ρI / 4)))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hrτ : r ≤ τ / 4 := min_le_left _ _
  have hrρ : r ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hrO : r ≤ ρO / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrI : r ≤ ρI / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R₀, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hr hr
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  let B := max BF BT
  have hB : 0 ≤ B := hBF.trans (le_max_left _ _)
  obtain ⟨mHalf, hmHalf⟩ := pow_unbounded_of_one_lt (2 * (48 * (N : ℝ) ^ 2 * B) * c) hL'
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  obtain ⟨C₂, hC₂, hDiff⟩ := prof_second
  let γ := max 1 (2 * Real.exp (2 * ρ * ((L : ℝ) + 4)) * c)
  have hγ : 1 ≤ γ := le_max_left _ _
  let K (l C : ℝ) := C + Cv * Real.exp (4 * ρ) * l *
    (6 * l * γ * ((776 * max C₁ 3 * l + 3) * l) +
      ((1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * l ^ 2) * l ^ 2)
  let K₀ := K L (max BO BI)
  let C := 96 * K₀ * c
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀, K, γ]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let mBase := max (max mF mT) (max mP (max mK mE))
  let m₀ := max mBase (max mO mI)
  let e₀ := max (max eF eT) (max eP mSum)
  let mw := max (max (max mwF mwT) mwP) (max mSum mHalf)
  let awBase := min (min aF aT) (min aP (min aK aE))
  let aw := min awBase (min aO aI)
  refine ⟨m₀, e₀, mw, hmF.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    hmwF.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    aw, r, C, lt_min (lt_min (lt_min haF haT) (lt_min haP (lt_min haK haE))) (lt_min haO haI),
    hr, hC, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmBase : mBase ≤ m' := (le_max_left _ _).trans hm'
  have hmOI : max mO mI ≤ m' := (le_max_right _ _).trans hm'
  have hmFT : max mF mT ≤ m' := (le_max_left _ _).trans hmBase
  have hmPKE : max mP (max mK mE) ≤ m' := (le_max_right _ _).trans hmBase
  have hmKE : max mK mE ≤ m' := (le_max_right _ _).trans hmPKE
  have heFT : max eF eT ≤ e := (le_max_left _ _).trans he₀
  have hePS : max eP mSum ≤ e := (le_max_right _ _).trans he₀
  have hwFTP : max (max mwF mwT) mwP ≤ S.mM := (le_max_left _ _).trans hmw
  have hwFT : max mwF mwT ≤ S.mM := (le_max_left _ _).trans hwFTP
  have hwSH : max mSum mHalf ≤ S.mM := (le_max_right _ _).trans hmw
  have hM3 := hmwF.trans ((le_max_left _ _).trans hwFT)
  have haBase := hSmall.trans (min_le_left _ _)
  have haOI := hSmall.trans (min_le_right _ _)
  have haFT := haBase.trans (min_le_left _ _)
  have haPKE := haBase.trans (min_le_right _ _)
  have haKE := haPKE.trans (min_le_right _ _)
  obtain ⟨V, hV, hAgree, hFData⟩ :=
    hForward S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hmFT) ((le_max_left _ _).trans heFT)
      ((le_max_left _ _).trans hwFT) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haFT.trans (min_le_left _ _))
  obtain ⟨VT, hVT, _, hGroup, hTData⟩ :=
    hTranspose S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hmFT) ((le_max_right _ _).trans heFT)
      ((le_max_right _ _).trans hwFT) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haFT.trans (min_le_right _ _))
  obtain ⟨VP, hVP, _, _, _, _, hUnits, hProj⟩ :=
    hProjection S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hmPKE) ((le_max_left _ _).trans hePS)
      ((le_max_right _ _).trans hwFTP) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haPKE.trans (min_le_left _ _))
  obtain ⟨VK, hVK, _, _, hAd, hAdHS, hKData⟩ :=
    hKernel S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hmKE) hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haKE.trans (min_le_left _ _))
  obtain ⟨VE, hVE, _, _, _, hEData⟩ :=
    hElliptic S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hmKE) hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haKE.trans (min_le_right _ _))
  rw [hVT.trans hV.symm] at hGroup hTData
  rw [hVP.trans hV.symm] at hUnits hProj
  rw [hVK.trans hV.symm] at hAd hAdHS hKData
  rw [hVE.trans hV.symm] at hEData
  obtain ⟨VO, hVO, _, _, _, _, hOData⟩ :=
    hOut S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hmOI) hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haOI.trans (min_le_left _ _))
  obtain ⟨VI, hVI, _, _, _, _, hIData⟩ :=
    hIn S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hmOI) hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (haOI.trans (min_le_right _ _))
  rw [hVO.trans hV.symm] at hOData
  rw [hVI.trans hV.symm] at hIData
  obtain ⟨_, _, _, _, _, _, hF, _⟩ := hFData
  let Fine := Site (SequenceAverages.N0 S)
  let Forms := Form1 N (SequenceAverages.N0 S)
  let Op := Module.End ℂ Forms
  let D : Set Fine := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let M := (S.L : ℝ) ^ S.mM
  let bR := B / M
  have hLr : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hMpos : 0 < M := pow_pos hLr _
  have hM₁ : 1 ≤ M := one_le_pow₀ hL₁
  have hbR : 0 ≤ bR := div_nonneg hB hMpos.le
  have hPow (n : ℕ) (hn : n ≤ S.mM) : (L : ℝ) ^ n ≤ M := by
    dsimp only [M]
    rw [hSL]
    exact pow_le_pow_right₀ hL'.le hn
  have hSizeE : mSum ≤ e := (le_max_right _ _).trans hePS
  have hSize : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hmSum.le.trans ((hPow _ ((le_max_left _ _).trans hwSH)).trans
      (le_mul_of_one_le_left hMpos.le (by exact_mod_cast S.one_le_R)))
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hM₁), hLr]
  let θ := (48 * (N : ℝ) ^ 2 * bR) * c
  have hHalf : θ ≤ 1 / 2 := by
    have h := hmHalf.le.trans (hPow _ ((le_max_right _ _).trans hwSH))
    calc
      _ = ((48 * (N : ℝ) ^ 2 * B) * c) / M := by dsimp only [θ, bR]; ring
      _ ≤ _ := (div_le_iff₀ hMpos).2 (by linarith only [h])
  have hRate : 2 * r ≤ τ := by linarith only [hrτ, hr]
  have hLocal (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let F := vectorCubeGreen hM hR hme heM hD hG V q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      2 * r + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T V F ρ Cv ∧
      ∀ b, ClippedVectorGradientL2Kernel T V F b ρ
        (SequenceAverages.a0 T ^ 2 * Cv * Real.exp (4 * ρ) * (3 * T.L * γ)) := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hTSize : R₀ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      change R₀ ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      rw [← pow_add, show e - m' + m' = e by omega, Nat.cast_pow, hSL]
      exact hmSum.le.trans (pow_le_pow_right₀ hL'.le hSizeE)
    have hRMT : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      have hR' : 2 * S.L ≤ S.L ^ (e - m') := by rw [← hSL] at hRe; omega
      change 2 * (S.L : ℝ) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      exact_mod_cast hR'.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
    have hTS : T.L = L := hSL
    obtain ⟨⟨_, hLoss⟩, hS⟩ := hSum T hTS hTSize
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hLoss
    have hLoss' : 2 * r + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ := by
      linarith only [hLoss, hrρ, hr]
    have hR₁ : 1 ≤ T.R * T.L ^ T.mM :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt (zero_lt_one.trans_le T.one_le_R))
        (pow_ne_zero _ T.Lpos.ne'))
    refine ⟨hRMT, hLoss', hKData q hq, ?_⟩
    intro b
    exact clipped_vector_signed_gradient_row (S := T) V _ b hρ.le hCv hγ
      (by rw [hTS]; exact le_max_right _ _) hR₁ (hS ρ (by linarith only [hrρ, hr]))
      (fun i x Z => (hAdHS i x Z).2) (hKData q hq)
  have hCube (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), V, 0, 1, Dq⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG Dq) (vectorCubeOp hM hR hme heM hD hG V q)) := by
    obtain ⟨_, _, _, _, hGt, hMt, _⟩ := hProj q hq
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Δq : Op := DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1
      (scalarCubeDir (S := S) hM hR hme heM hD q) (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
    have hΔq : vectorCubeOp hM hR hme heM hD hG V q = Δq := by
      unfold vectorCubeOp
      exact dite_eq_left hq
    refine ⟨hGt, hMt, ?_⟩
    rw [hΔq]
    exact (hEData q hq).2.2.1
  have hDecay (D₀ τ₀ s : ℝ) (hD₀ : D₀ ≤ B) (hτ₀ : τ ≤ τ₀) (hs : 0 ≤ s) (m : ℝ) (hm : 0 ≤ m) :
      (D₀ / M) * Real.exp (-(τ₀ * s)) * m ≤ bR * Real.exp (-(τ * s)) * m :=
    mul_le_mul_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_right hD₀ hMpos.le)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hτ₀ hs))) (Real.exp_pos _).le hbR) hm
  have hForward (q p J m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
      (hSrc : ∀ i x, bc S.toDomSeq x ≠ (p : Bp S).1 → J i x = 0) (i x) :
      ‖(P * vectorDirichletFactor hM hR hme heM hD hG V q) J i x‖ ≤
        bR * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m :=
    (hF q p J m hJ hSrc i x).trans (hDecay BF τF _ (le_max_left _ _) (min_le_left _ _)
      (S.dF_nonneg _ _) m ((norm_nonneg _).trans (hJ i x)))
  have hTranspose (q p J m) (hRet : P J = J) (hJ : ∀ i x, ‖J i x‖ ≤ m)
      (hSrc : ∀ i x, bc S.toDomSeq x ≠ (p : Bp S).1 → J i x = 0) (i x) :
      ‖(P * vectorDirichletFactorT hG hM hR hme heM hD V q) J i x‖ ≤
        bR * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m := by
    have hm : 0 ≤ m := (norm_nonneg _).trans (hJ i x)
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · exact (hTData q hq p J m hm hJ hSrc hRet i x).trans
        (hDecay BT τT _ (le_max_right _ _) (min_le_right _ _) (S.dF_nonneg _ _) m hm)
    · have h0 (f : Forms) : HL (hWDir S hM hR hD q) f = 0 := by
        funext j z
        change (hWDir S hM hR hD q z : ℂ) • f j z = 0
        simp [hWDir, Domains.hpu, hq]
      have hv : vectorDirichletFactorT hG hM hR hme heM hD V q J = 0 := by
        simp only [vectorDirichletFactorT, mul_apply_eq_comp, h0]
      rw [mul_apply_eq_comp, hv, map_zero, Pi.zero_apply, Pi.zero_apply, norm_zero]
      positivity
  have hSum₀ := (hSum S hSL hSize).2 r le_rfl
  have hDen : 0 < 1 - θ := by linarith only [hHalf]
  have hCoeff (B₂ : ℝ) (hB₂ : B₂ ≤ max BO BI) : 48 * K S.L B₂ * c / (1 - θ) ≤ C := by
    have hK' : K S.L B₂ ≤ K₀ := by
      dsimp only [K, K₀]
      rw [hSL]
      exact add_le_add hB₂ le_rfl
    have hAmp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK' (by norm_num : (0 : ℝ) ≤ 48)) hc
    apply (div_le_iff₀ hDen).2
    dsimp only [C]
    nlinarith only [hAmp, mul_le_mul_of_nonneg_left hHalf (show 0 ≤ 96 * K₀ * c by positivity)]
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro y p κ ν J hJ
  have hO := vector_dirichlet_green_signed_second_l2_of_factors hG hM hR hme heM hD V hGroup
    hM3 hRMS hn outSign inSign hC₁ hC₂ hLip hDiff hr.le (show 2 * r ≤ ρO by linarith only [hrO, hr]) hCv hBO
    (zero_le_one.trans hγ) hbR hc hHalf hRate hSum₀
    (fun q hq => by
      obtain ⟨hRT, hRateT, hK, hGrad⟩ := hLocal q hq
      exact ⟨hRT, hRateT, hK, hGrad outSign, hGrad inSign, hOData q hq⟩)
    y p κ ν J hJ hUnits.1 hUnits.2 hCube hForward hTranspose
  have hI := vector_dirichlet_green_signed_second_source_l2_of_factors hG hM hR hme heM hD V hGroup
    hM3 hRMS hn outSign inSign hC₁ hC₂ hLip hDiff hr.le (show 2 * r ≤ ρI by linarith only [hrI, hr]) hCv hBI
    (zero_le_one.trans hγ) hbR hc hHalf hRate hSum₀
    (fun q hq => by
      obtain ⟨hRT, hRateT, hK, hGrad⟩ := hLocal q hq
      exact ⟨hRT, hRateT, hK, hGrad (!inSign), hGrad (!outSign), hIData q hq⟩)
    y p κ ν J hJ hUnits.1 hUnits.2 hCube hForward hTranspose
  constructor
  · exact hO.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCoeff BO (le_max_left _ _)) (Real.exp_pos _).le) (n2_nonneg _))
  · exact hI.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCoeff BI (le_max_right _ _)) (Real.exp_pos _).le) (n2_nonneg _))


/-- A single size threshold, field threshold, decay rate, and coefficient
serve all signed, two-difference block bounds on either side of Green. -/
theorem retained_vector_walk_all_pure_second_l2_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w r C : ℝ, 0 < a_w ∧ 0 < r ∧ 0 ≤ C ∧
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
                let P := piF1 hG D
                let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
                  (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
                ∀ (outSign inSign : Bool) (y p : Bp S) (κ ν : Fin 4) (J : Form1 N (SequenceAverages.N0 S)),
                  SuppIn (↑(Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : Set (Site (SequenceAverages.N0 S))) J →
                  let Y := (↑(Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) : Set (Site (SequenceAverages.N0 S)))
                  let u := cinv P Δ
                  let D₁ := vectorSignedDiff outSign (a : ℂ) V κ
                  let D₂ := vectorSignedDiff inSign (a : ℂ) V ν
                  let E := C * Real.exp (-(r * S.dF y.1 p.1)) * n2 J
                  n2 (restr Y (D₁ (D₂ (u J)))) ≤ E ∧
                    n2 (restr Y (u (D₁ (D₂ J)))) ≤ E := by
  classical
  have hSigns (q : Bool × Bool) :=
    retained_vector_walk_pure_second_l2_of_boundary G hGc hG q.1 q.2 hconn L hL
  choose m e mw hm hmw a r C ha hr hC hData using hSigns
  let m₀ := Finset.univ.sup m
  let e₀ := Finset.univ.sup e
  let mw₀ := Finset.univ.sup mw
  let aw := Finset.univ.inf' Finset.univ_nonempty a
  let r₀ := Finset.univ.inf' Finset.univ_nonempty r
  let C₀ := Finset.univ.sup' Finset.univ_nonempty C
  let q₀ : Bool × Bool := (false, false)
  have hm₀ (q : Bool × Bool) : m q ≤ m₀ := Finset.le_sup (Finset.mem_univ q)
  have he₀ (q : Bool × Bool) : e q ≤ e₀ := Finset.le_sup (Finset.mem_univ q)
  have hmw₀ (q : Bool × Bool) : mw q ≤ mw₀ := Finset.le_sup (Finset.mem_univ q)
  have ha₀ (q : Bool × Bool) : aw ≤ a q := Finset.inf'_le _ (Finset.mem_univ q)
  have hr₀ (q : Bool × Bool) : r₀ ≤ r q := Finset.inf'_le _ (Finset.mem_univ q)
  have hC₀ (q : Bool × Bool) : C q ≤ C₀ := Finset.le_sup' _ (Finset.mem_univ q)
  have hCnon : 0 ≤ C₀ := (hC q₀).trans (hC₀ q₀)
  refine ⟨m₀, e₀, mw₀, (hm q₀).trans (hm₀ q₀), (hmw q₀).trans (hmw₀ q₀),
    aw, r₀, C₀, (Finset.lt_inf'_iff _).2 (fun q _ => ha q),
    (Finset.lt_inf'_iff _).2 (fun q _ => hr q), hCnon, ?_⟩
  intro S hSL hM hR e' m' hme heM hTor he hm' he₀' hmw' hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hCase (q : Bool × Bool) := hData q S hSL hM hR hme heM hTor he
    ((hm₀ q).trans hm') ((he₀ q).trans he₀') ((hmw₀ q).trans hmw') hRe hn hRM hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (ha₀ q))
  obtain ⟨V₀, hV₀, hAgree, _⟩ := hCase q₀
  refine ⟨V₀, hV₀, hAgree, ?_⟩
  dsimp only
  intro b d y p κ ν J hJ
  let q : Bool × Bool := (b, d)
  obtain ⟨V, hV, _, hBound⟩ := hCase q
  rw [hV.trans hV₀.symm] at hBound
  have hDecay : Real.exp (-(r q * S.dF y.1 p.1)) ≤ Real.exp (-(r₀ * S.dF y.1 p.1)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hr₀ q) (S.dF_nonneg _ _)))
  have h := mul_le_mul_of_nonneg_right (mul_le_mul (hC₀ q) hDecay
    (Real.exp_pos _).le hCnon) (n2_nonneg J)
  exact ⟨(hBound y p κ ν J hJ).1.trans h, (hBound y p κ ν J hJ).2.trans h⟩

end CoreLean.WalkLocal
