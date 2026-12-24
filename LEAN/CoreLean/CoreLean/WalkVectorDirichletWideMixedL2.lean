module

public import CoreLean.WalkVectorDirichletWideContraction
public import CoreLean.WalkVectorDirichletWideTranspose
public import CoreLean.WalkVectorDirichletWideL2Kernel
public import CoreLean.WalkVectorDirichletGreenMixedConcreteL2
public import CoreLean.WalkVectorDirichletSignedMixedL2
public import CoreLean.WalkClippedVectorSignedSecondL2
public import CoreLean.WalkVectorDirichletGreenValueL2
public import CoreLean.WalkVectorDirichletGreenFirstL2

@[expose] public section

/-! The physical mixed Green estimate under wide-field regularity. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SmallPlaquettes
  SequenceOperators BlockCalc SequenceSymmetry ConcretePairing PairConcrete VecUnits CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem scalar_projection_rows_rate_mono {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (V : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {b bG bL ρ σ : ℝ} (hb : 0 ≤ b) (hbG : 0 ≤ bG) (hbL : 0 ≤ bL) (hσ : σ ≤ ρ)
    (h : ScalarProjectionRows hG hM hR hme heM hD V q hq b bG bL ρ) :
    ScalarProjectionRows hG hM hR hme heM hD V q hq b bG bL σ := by
  intro i j
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h i j
  have hp (y : Bp S) : 0 ≤ b / (S.L : ℝ) ^ S.mM * aB S y ^ (-2 : ℤ) :=
    mul_nonneg (div_nonneg hb (by positivity)) (zpow_pos (aB_pos S y) _).le
  have hr : σ / 4 ≤ ρ / 4 := by linarith only [hσ]
  exact ⟨BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y) (fun y _ => hp y) hr h₁,
    BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y) (fun y _ => hp y) hr h₂,
    BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
      (fun y _ => mul_nonneg hbG (zpow_pos (aB_pos S y) _).le) hσ h₃,
    BB_rate_mono (dB_nonneg _) (fun f y => nrmB_nonneg f y)
      (fun y _ => mul_nonneg hbL (zpow_pos (aB_pos _ y) _).le) hσ h₄⟩

set_option linter.constructorNameAsVariable false in
/-- The retained Green operator has the physical block bounds for its
values, both signed first derivatives, and all mixed sign pairs. -/
theorem retained_vector_walk_mixed_l2_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w r C_value C_first C : ℝ, 0 < a_w ∧ 0 < r ∧ 0 ≤ C_value ∧ 0 ≤ C_first ∧ 0 ≤ C ∧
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
                ∀ (y p : Bp S) (J : Form1 N (SequenceAverages.N0 S)),
                  SuppIn (↑(Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : Set (Site (SequenceAverages.N0 S))) J →
                  let Y := (↑(Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) : Set (Site (SequenceAverages.N0 S)))
                  let s := a * aB S y
                  let E := Real.exp (-(r * S.dF y.1 p.1))
                  let u := cinv P Δ
                  n2 (restr Y (u J)) ≤ C_value * s ^ 2 * E * n2 J ∧
                  (∀ (ν : Fin 4) (b : Bool),
                    n2 (restr Y (vectorSignedDiff b (a : ℂ) V ν (u J))) ≤ C_first * s * E * n2 J ∧
                    n2 (restr Y (u (vectorSignedDiff b (a : ℂ) V ν J))) ≤ C_first * s * E * n2 J) ∧
                  ∀ (ν κ : Fin 4) (outForward inForward : Bool),
                    n2 (restr Y (vectorSignedDiff outForward (a : ℂ) V ν
                      (u (vectorSignedDiff inForward (a : ℂ) V κ J)))) ≤
                      C * E * n2 J := by
  classical
  obtain ⟨mF, eF, mwF, hmF, hmwF, aF, τF, BF, _, haF, hτF, hBF, _, hForward⟩ :=
    retained_vector_walk_contraction_and_series G hGc hG hconn L hL
  obtain ⟨mT, eT, mwT, _, _, aT, τT, BT, haT, hτT, hBT, hTranspose⟩ :=
    retained_vector_walk_transposed_factor G hGc hG hconn L hL
  obtain ⟨mP, eP, mwP, _, _, aP, δP, bP, bQ, bG, haP, hδP, hbP, hbQ, hbG, hProjection⟩ :=
    retained_vector_walk_projection_of_boundary G hGc hG hconn L hL
  obtain ⟨mK, _, aK, ρ, Cv, haK, hρ, hCv, hKernel⟩ :=
    retained_vector_walk_l2_kernel_of_boundary G hGc hG hconn L hL
  obtain ⟨mE, _, aE, _, _, haE, _, _, hElliptic⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  let τ := min τF τT
  have hτ : 0 < τ := lt_min hτF hτT
  let r := min (τ / 8) (min (δP / 192) (ρ / 8))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrτ : r ≤ τ / 8 := min_le_left _ _
  have hrP : r ≤ δP / 192 := (min_le_right _ _).trans (min_le_left _ _)
  have hrK : r ≤ ρ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R₀, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hr hr
  obtain ⟨mGeom, hmGeom, _, _, hGeometry, _⟩ :=
    exists_vector_walk_size_thresholds L hL (b := 0) (c := 0) hr
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  let B := max BF BT
  have hB : 0 ≤ B := hBF.trans (le_max_left _ _)
  obtain ⟨mHalf, hmHalf⟩ := pow_unbounded_of_one_lt
    (2 * (48 * (N : ℝ) ^ 2 * B) * (L : ℝ) * c) hL'
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  obtain ⟨C₂, hC₂, hDiff⟩ := prof_second
  let W := vectorDirichletDifferentiatedRemainderCoeff (L : ℝ) N C₁ C₂ 3 (1 / 96)
    ρ Cv r bP bG bQ c c r
  have hW₀ : 0 ≤ W := by
    dsimp only [W, vectorDirichletDifferentiatedRemainderCoeff]
    have hDen : 0 < 2 * r - r := by linarith only [hr]
    positivity
  let g (l : ℝ) := max 1 ((776 * max C₁ 3 * l + 3) * l)
  let E (l : ℝ) := Real.exp (r * (8 * l + 2))
  let B₀ (l : ℝ) := 48 * (6 * (E l * c) * (g l) ^ 2 * (l * E l) *
    (3 * l * Cv * Real.exp (4 * ρ)))
  let B₁ (l : ℝ) := 48 * Cv * Real.exp (4 * ρ) * (3 * l + (776 * max C₁ 3 * l + 3) * l)
  let C := B₀ L + B₁ L * c * (96 * W)
  have hC : 0 ≤ C := by dsimp only [C, B₀, B₁, E, g]; positivity
  let K₀ := max 1 (2 * Real.exp (2 * r * ((L : ℝ) + 4)) * c)
  let C_signed := K₀ ^ 2 * C
  have hC_signed : 0 ≤ C_signed := mul_nonneg (sq_nonneg _) hC
  let Kv := 48 * Cv * Real.exp (4 * ρ) * c
  let C_value := 2 * Kv * L
  let C_first := 2 * (K₀ * B₁ L * c) * L
  have hC_value : 0 ≤ C_value := by dsimp only [C_value, Kv]; positivity
  have hC_first : 0 ≤ C_first := by dsimp only [C_first, K₀, B₁]; positivity
  let m₀ := max (max mF mT) (max mP (max mK mE))
  let e₀ := max (max eF eT) (max eP mSum)
  let mw := max (max (max mwF mwT) mwP) (max mGeom (max mSum mHalf))
  let aw := min (min aF aT) (min aP (min aK aE))
  refine ⟨m₀, e₀, mw, hmF.trans ((le_max_left _ _).trans (le_max_left _ _)),
    hmwF.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    aw, r / 2, C_value, C_first, C_signed,
    lt_min (lt_min haF haT) (lt_min haP (lt_min haK haE)), by positivity,
    hC_value, hC_first, hC_signed, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmFT : max mF mT ≤ m' := (le_max_left _ _).trans hm'
  have hmPKE : max mP (max mK mE) ≤ m' := (le_max_right _ _).trans hm'
  have hmKE : max mK mE ≤ m' := (le_max_right _ _).trans hmPKE
  have heFT : max eF eT ≤ e := (le_max_left _ _).trans he₀
  have hePS : max eP mSum ≤ e := (le_max_right _ _).trans he₀
  have hwFTP : max (max mwF mwT) mwP ≤ S.mM := (le_max_left _ _).trans hmw
  have hwFT : max mwF mwT ≤ S.mM := (le_max_left _ _).trans hwFTP
  have hwGH : max mGeom (max mSum mHalf) ≤ S.mM := (le_max_right _ _).trans hmw
  have hwSH : max mSum mHalf ≤ S.mM := (le_max_right _ _).trans hwGH
  have hM3 := hmGeom.trans ((le_max_left _ _).trans hwGH)
  have hML := (hGeometry S hSL ((le_max_left _ _).trans hwGH)).2.1
  have haFT := hSmall.trans (min_le_left _ _)
  have haPKE := hSmall.trans (min_le_right _ _)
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
  obtain ⟨_, _, _, _, _, _, hF, _⟩ := hFData
  let Fine := Site (SequenceAverages.N0 S)
  let Forms := Form1 N (SequenceAverages.N0 S)
  let Op := Module.End ℂ Forms
  let D : Set Fine := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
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
  have hRMS : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hM₁), hLr]
  have hFine : 1 < SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]
    have hPow := Nat.one_le_pow (S.mT + S.k) S.L S.Lpos
    omega
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hε : ε ≤ r := by
    have h := (hSum S hSL hSize).1.2
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at h
    exact h.trans (by linarith only [hr])
  have hRate : ε + 2 * r ≤ τ := by linarith only [hε, hrτ, hr]
  let θ := (48 * (N : ℝ) ^ 2 * bR) * (S.L : ℝ) * c
  have hHalf : θ ≤ 1 / 2 := by
    have h := hmHalf.le.trans (hPow _ ((le_max_right _ _).trans hwSH))
    calc
      _ = ((48 * (N : ℝ) ^ 2 * B) * (L : ℝ) * c) / M := by dsimp only [θ, bR]; rw [hSL]; ring
      _ ≤ _ := (div_le_iff₀ hMpos).2 (by linarith only [h])
  have hRateP : 12 * r ≤ δP / 16 := by linarith only [hrP]
  have hRho : 4 * r ≤ ρ := by linarith only [hrK, hr]
  have hRaw (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :=
    scalar_projection_rows_rate_mono hG hM hR hme heM hD V q hq hbP hbG hbQ hRateP
      (hProj q hq).2.2.2.2.2.2
  have hQat := retained_vector_qat_of_clipped hM hR hme heM hD (show 1 ≤ S.mM by omega)
    hW hn V (fun q hq => (hEData q hq).2.2.2.2.2.2.1)
  have hCurv := retained_vector_global_curvature_at_site hM hR hme heM hD V
    (fun q hq => (hEData q hq).2.2.2.2.2.2.2.2.2.1)
  have hLocal (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), V, 0, 1, Dq⟩
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ r ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(r * T.dF y.1 z.1)) ≤ c) ∧
      ClippedVectorL2Kernel T V (vectorCubeGreen hM hR hme heM hD hG V q) ρ Cv ∧
      UnitG' T hG dT ∧ UnitMD T hG dT := by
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
    obtain ⟨_, _, _, _, hGt, hMt, _⟩ := hProj q hq
    exact ⟨hRMT, hLoss.trans (by linarith only [hr]), hS r le_rfl, hKData q hq, hGt, hMt⟩
  have hUnit (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG V q)) := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Δq : Op := DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1
      (scalarCubeDir (S := S) hM hR hme heM hD q) (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
    have hΔq : vectorCubeOp hM hR hme heM hD hG V q = Δq := by
      unfold vectorCubeOp
      exact dite_eq_left hq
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
  have hBase (ν κ : Fin 4) (y p : Bp S) (J : Forms)
      (hJ : SuppIn (↑(Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : Set Fine) J) :
      n2 (restr (↑(Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) : Set Fine)
        (vectorDfw ((SequenceAverages.a0 S : ℝ) : ℂ) V ν
          (cinv P Δ (vectorDbw ((SequenceAverages.a0 S : ℝ) : ℂ) V κ J)))) ≤
      C * Real.exp (-(r * S.dF y.1 p.1)) * n2 J := by
    by_cases hEmpty : D = ∅
    · have hPzero : P = 0 := LinearMap.ext fun f => by
        funext i x
        change (bondsOf D i).indicator (fun z => piProj hG (f i z)) x = 0
        simp [hEmpty, bondsOf]
      have hZero : cinv P Δ = 0 := by simp only [cinv, hPzero, zero_mul]
      change n2 (restr _ (vectorDfw _ V ν ((cinv P Δ) _))) ≤ _
      rw [hZero]
      simp only [LinearMap.zero_apply, map_zero]
      have hRestriction : restr (↑(Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) : Set Fine)
          (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
        funext i x
        simp [restr]
      rw [hRestriction, n2_zero]
      exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    have hExists : ∃ q, hWDir S hM hR hD q z ≠ 0 := by
      by_contra h
      push Not at h
      have he := hWDir_sum S hM hR hD hz
      simp [h] at he
    obtain ⟨q, hq⟩ := hExists
    have hqD : (toDomainsDirichlet S hM hR hD).InD q := by
      by_contra h
      exact hq (by simp [hWDir, Domains.hpu, h])
    have hProjG i j := (hRaw q hqD i j).2.2.1
    have hResult := vector_dirichlet_green_mixed_l2 hG hM hR hme heM hD V hGroup
      hFine hM3 hRMS hML hn hC₁ hC₂ (by norm_num : 0 ≤ (3 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 96) le_rfl hr hRho hCv hbP hbG hbQ hc hc hε
      hbR hHalf hRate hLip hDiff hAd (fun i x Z => (hAdHS i x Z).2)
      (fun i x hx μ ν z _ h => hCurv i μ ν x z hx h) hQat hUnit
      ((hSum S hSL hSize).2 r le_rfl) y p ν κ J hJ
      hUnits.1 hUnits.2 hProjG (fun q hq => by
        obtain ⟨hRMT, hεT, hSumT, hK, hGt, hMt⟩ := hLocal q hq
        exact ⟨hRMT, hεT, hSumT, hK, hGt, hMt,
          fun i j => ⟨(hRaw q hq i j).1, (hRaw q hq i j).2.1, (hRaw q hq i j).2.2.2⟩⟩)
      hForward hTranspose
    refine hResult.trans ?_
    let W₀ := vectorDirichletDifferentiatedRemainderConstant S N C₁ C₂ 3 (1 / 96)
      ρ Cv r bP bG bQ c c
    have hWcmp : W₀ ≤ W := by
      dsimp only [W₀, W, vectorDirichletDifferentiatedRemainderConstant]
      rw [← hSL]
      exact vector_dirichlet_differentiated_remainder_coeff_mono hLr.le hC₂
        (by norm_num) hCv hr hbP hbG hbQ hc hc hε (by linarith only [hr])
    have hDen : 0 < 1 - θ := by linarith only [hHalf]
    have hFrac : (48 * W₀ / M) / (1 - θ) ≤ 96 * W := by
      have hNum : 48 * W₀ / M ≤ 48 * W :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWcmp (by norm_num)) hMpos.le).trans
          (div_le_self (by positivity) hM₁)
      apply (div_le_iff₀ hDen).2
      nlinarith only [hNum, mul_le_mul_of_nonneg_left hHalf (show 0 ≤ 96 * W by positivity)]
    change (B₀ S.L + B₁ S.L * c * (48 * W₀ / M) / (1 - θ)) *
        Real.exp (-(r * S.dF y.1 p.1)) * n2 J ≤ _
    rw [mul_div_assoc, hSL]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFrac (by dsimp only [B₁]; positivity)))
      (Real.exp_pos _).le) (by unfold n2; positivity)
  let bL2 := 48 * (N : ℝ) ^ 2 * bR
  have hbL2 : 0 ≤ bL2 := by dsimp only [bL2]; positivity
  have hConc : bL2 * c ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hbL2 hL₁) hc).trans hHalf
  have hSumR := (hSum S hSL hSize).2 τ (by linarith only [hrτ, hτ, hr])
  obtain ⟨hNorm, hRows⟩ := vector_dirichlet_remainder_contracting_rows hG hM hR hme heM hD V hGroup
    hM3 hbR hc hConc hSumR hUnits.1 hUnits.2 (fun q hq =>
      ⟨(hLocal q hq).2.2.2.2.1, (hLocal q hq).2.2.2.2.2, hUnit q hq⟩) hForward hTranspose
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith only [hRMS, hLr]
  have hKernel₀ (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
        ClippedVectorL2Kernel T V (vectorCubeGreen hM hR hme heM hD hG V q) ρ Cv :=
    ⟨(hLocal q hq).1, hKData q hq⟩
  have hSum₀ := (hSum S hSL hSize).2 r le_rfl
  let K := 2 * Real.exp (2 * r * ((S.L : ℝ) + 4)) * c
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hK' : K ≤ K₀ := by
    dsimp only [K, K₀]
    rw [hSL]
    exact le_max_right _ _
  have hGamma₀ (b : Bool) : 0 ≤ (if b then (1 : ℝ) else K) := by
    split_ifs <;> positivity
  have hGamma (b : Bool) : (if b then (1 : ℝ) else K) ≤ K₀ := by
    split_ifs
    · exact le_max_left _ _
    · exact hK'
  have hDen : 0 < 1 - θ := by linarith only [hHalf]
  have hDiv (t : ℝ) (ht : 0 ≤ t) : t / (1 - θ) ≤ 2 * t := by
    apply (div_le_iff₀ hDen).2
    nlinarith only [mul_le_mul_of_nonneg_left hHalf ht]
  have hεHalf : ε ≤ r / 2 := by
    have h := (hSum S hSL hSize).1.2
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at h
    exact h.trans (by linarith only [hr])
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro y p J hJ
  let a := SequenceAverages.a0 S
  let s (z : Bp S) := a * aB S z
  let d := S.dF y.1 p.1
  let W₁ := Real.exp (-(r * d))
  let W₂ := Real.exp (-(r / 2 * d))
  have hs (z : Bp S) : 0 ≤ s z := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S z).le
  have hW₁ : 0 ≤ W₁ := Real.exp_nonneg _
  have hW₂ : 0 ≤ W₂ := Real.exp_nonneg _
  have hW' : W₁ ≤ W₂ := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hr]) (S.dF_nonneg _ _)))
  have hSpacing : s p * W₁ ≤ (L : ℝ) * s y * W₂ := by
    have he := aB_up S y p
    have hExp : Real.exp ((ε - r) * d) ≤ W₂ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (-(r / 2)) * d :=
          mul_le_mul_of_nonneg_right (by linarith only [hεHalf]) (S.dF_nonneg _ _)
        _ = _ := by ring
    calc
      _ ≤ (a * ((S.L : ℝ) * aB S y * Real.exp (ε * d))) * W₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (SequenceAverages.a0_pos S).le) hW₁
      _ = (L : ℝ) * s y * (Real.exp (ε * d) * W₁) := by dsimp only [s]; rw [hSL]; ring
      _ = (L : ℝ) * s y * Real.exp ((ε - r) * d) := by
        dsimp only [W₁]
        rw [← Real.exp_add, sub_mul, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp (mul_nonneg (Nat.cast_nonneg L) (hs y))
  have hnJ : 0 ≤ n2 J := n2_nonneg _
  have hRate₀ : 2 * r ≤ ρ := by linarith only [hRho, hr]
  have hStrict : bL2 * (S.L : ℝ) * c < 1 := hHalf.trans_lt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hV := vector_dirichlet_green_value_l2_of_remainder hM hR hme heM hD hG V hM3 hRM₂ hn
      hUnit hr.le hRate₀ hCv hbL2 hc hStrict hRate hSum₀ hKernel₀ y p J hJ hNorm hRows
    change _ ≤ (s y * (48 * Cv * Real.exp (4 * ρ))) * c / (1 - θ) * s p * W₁ * n2 J at hV
    refine hV.trans ?_
    calc
      _ = Kv / (1 - θ) * (s y * (s p * W₁) * n2 J) := by
        dsimp only [Kv]
        ring
      _ ≤ (2 * Kv) * (s y * ((L : ℝ) * s y * W₂) * n2 J) :=
        mul_le_mul (hDiv Kv (by dsimp only [Kv]; positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSpacing (hs y)) hnJ)
          (mul_nonneg (mul_nonneg (hs y) (mul_nonneg (hs p) hW₁)) hnJ)
          (by dsimp only [Kv]; positivity)
      _ = _ := by dsimp only [C_value, s, W₂, d]; ring
  · intro ν b
    have hF := vector_dirichlet_green_gradient_l2_of_remainder hG hM hR hme heM hD V hM3 hRM₂ hn
      hUnit hC₁ hLip hr.le hRate₀ hCv hbL2 hc hStrict hRate hSum₀ hKernel₀
      (fun i x Z => (hAdHS i x Z).2) y p b ν J hJ hNorm hRows
    have hT := vector_dirichlet_green_source_gradient_l2_of_remainder hG hM hR hme heM hD V hM3 hRM₂ hn
      hUnit hC₁ hLip hr.le hRate₀ hCv hbL2 hc hStrict hRate hSum₀ hKernel₀
      (fun i x Z => (hAdHS i x Z).2) y p b ν J hJ hUnits.1 hUnits.2 hNorm hRows
    change _ ≤ (if b then 1 else K) * B₁ S.L * c / (1 - θ) * s p * W₁ * n2 J at hF
    change _ ≤ (if !b then 1 else K) * B₁ S.L * c / (1 - θ) * s y * W₁ * n2 J at hT
    have hB₁_eq : B₁ S.L = B₁ L := congrArg (fun l : ℕ => B₁ l) hSL
    rw [hB₁_eq] at hF hT
    have hB₁ : 0 ≤ B₁ L := by dsimp only [B₁]; positivity
    have hK₀ : 0 ≤ K₀ := zero_le_one.trans (le_max_left _ _)
    have hCoeff (b : Bool) :
        (if b then 1 else K) * B₁ L * c / (1 - θ) ≤ 2 * (K₀ * B₁ L * c) :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hGamma b) hB₁) hc) hDen.le).trans
        (hDiv _ (by positivity))
    constructor
    · refine hF.trans ?_
      calc
        _ = ((if b then 1 else K) * B₁ L * c / (1 - θ)) * (s p * W₁) * n2 J := by ring
        _ ≤ (2 * (K₀ * B₁ L * c)) * ((L : ℝ) * s y * W₂) * n2 J :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hCoeff b) hSpacing
            (mul_nonneg (hs p) hW₁) (by positivity)) hnJ
        _ = _ := by dsimp only [C_first, s, W₂, d]; ring
    · refine hT.trans ?_
      have hStep : (s y * W₁) ≤ (L : ℝ) * s y * W₂ :=
        (mul_le_mul_of_nonneg_left hW' (hs y)).trans
          ((le_mul_of_one_le_left (mul_nonneg (hs y) hW₂) hL'.le).trans_eq (by ring))
      calc
        _ = ((if !b then 1 else K) * B₁ L * c / (1 - θ)) * (s y * W₁) * n2 J := by ring
        _ ≤ (2 * (K₀ * B₁ L * c)) * ((L : ℝ) * s y * W₂) * n2 J :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hCoeff (!b)) hStep
            (mul_nonneg (hs y) hW₁) (by positivity)) hnJ
        _ = _ := by dsimp only [C_first, s, W₂, d]; ring
  · intro ν κ outForward inForward
    have hRMS₁ : 1 ≤ S.R * S.L ^ S.mM :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt (zero_lt_one.trans_le S.one_le_R))
        (pow_ne_zero _ S.Lpos.ne'))
    have hSigned := vector_mixed_l2_signed (cinv P Δ) V (a : ℂ)
      ν κ hRMS₁ hC hr.le hc hSum₀
      (fun x Z => (hAdHS κ x Z).1) (fun x Z => (hAdHS ν x Z).2)
      (hBase ν κ) y p J hJ outForward inForward
    have hIn : (if inForward then K else 1) ≤ K₀ := by
      cases inForward <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · exact le_max_left _ _
      · exact hK'
    have hIn₀ : 0 ≤ (if inForward then K else 1) := by split_ifs <;> positivity
    have hB := mul_le_mul_of_nonneg_right (mul_le_mul (hGamma outForward) hIn hIn₀
      (zero_le_one.trans (le_max_left _ _))) hC
    exact hSigned.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hB.trans_eq (by dsimp only [C_signed]; rw [pow_two])) hW' hW₁ hC_signed) hnJ)

end CoreLean.WalkLocal
