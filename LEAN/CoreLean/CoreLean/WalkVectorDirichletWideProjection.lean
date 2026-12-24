module

public import CoreLean.WalkVectorDirichletProjectionAssembly
public import CoreLean.WalkDirichletProjectionThreshold
public import CoreLean.WalkDirichletWideTransport
public import CoreLean.WalkDirichletWideBlockData
public import CoreLean.WalkDirichletRegularity

@[expose] public section

/-! Directed projection kernels for wide Dirichlet configurations. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators SequenceSymmetry PairConcrete BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option linter.constructorNameAsVariable false in
/-- Wide-field regularity gives the two directed projection difference
bounds and the clipped and global projection bounds at uniform coefficients
and rates. -/
theorem retained_vector_walk_projection_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w δ bP bQ bG : ℝ, 0 < a_w ∧ 0 < δ ∧ 0 ≤ bP ∧ 0 ≤ bQ ∧ 0 ≤ bG ∧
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
              let D := S.ef ⁻¹' ΩD
              let a := SequenceAverages.a0 S
              let M := (S.L : ℝ) ^ S.mM
              let Op := Module.End ℂ (Form1 N (SequenceAverages.N0 S))
              ∃ V : Config N (SequenceAverages.N0 S),
                V = (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) ∧
                (∀ μ x, x ∈ nearD S D → U μ x = V μ x) ∧
                (∀ μ x, V μ x ∈ G.complexified) ∧
                (∀ μ x Z, ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
                δ ≤ dsf1 S N ∧
                (let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, 0, 1, D⟩
                 UnitG' S hG d ∧ UnitMD S hG d) ∧
                ∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
                  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
                  let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
                  let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), V, 0, 1, Dq⟩
                  let I := ptsB hM hR q
                  let Q : Op := vectorDirichletDP hG T V Dq
                  let E : Op := vectorDirichletDP hG S V D - Q
                  BB (aB S) (dB S) (E * HL (blkI S I) : Op)
                    (nrmB1 S) (nrmB1 S) Finset.univ I (((a ^ 2)⁻¹ * bP) / M) (-2) (δ / 64) ∧
                  BB (aB S) (dB S) (HL (blkI S I) * E : Op)
                    (nrmB1 S) (nrmB1 S) I Finset.univ (((a ^ 2)⁻¹ * bP) / M) (-2) (δ / 64) ∧
                  BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T)
                    Finset.univ Finset.univ ((a ^ 2)⁻¹ * bQ) (-2) (δ / 64) ∧
                  (∀ κ ν : Fin 4, BB (aB S) (dB S)
                    (DfwL S V κ * PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D *
                      DbwL S V ν : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
                    (nrmB S) (nrmB S) Finset.univ Finset.univ bG (-2) (δ / 16)) ∧
                  UnitG' T hG dT ∧ UnitMD T hG dT ∧
                  ScalarProjectionRows hG hM hR hme heM hD V q hq bP bG bQ (δ / 16) := by
  classical
  by_cases hS₀ : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, 0, 3, le_rfl, le_rfl, 1, 1, 0, 0, 0, zero_lt_one, zero_lt_one, le_rfl, le_rfl, le_rfl,
      fun S hSL => (hS₀ ⟨S, hSL⟩).elim⟩
  obtain ⟨S₀, hS₀⟩ := hS₀
  obtain ⟨mU, mwU, _, aU, _, haU, _, hScalar⟩ :=
    scalar_dirichlet_series_of_boundary G hGc hG hconn L hL
  obtain ⟨m₀, eb, mwb, hm₀, A, hA, hBlock⟩ :=
    retained_scalar_projection_block_data G hGc hG hconn L hL
  obtain ⟨aT, haT, hTrans⟩ :=
    retained_walk_average_transports_of_boundary ((L - 1) / 2) (by omega) G hGc hG hconn L hL
  obtain ⟨C₁, hC₁, hprof₁⟩ := prof_lip
  obtain ⟨C₂, hC₂, hprof₂⟩ := prof_second
  obtain ⟨eS, mwS, hmS, hSizes⟩ := exists_dirichlet_block_sizes_half L N hL A C₁ C₂ hC₂
  obtain ⟨δ, R₀, c, hδ, hR₀, hc, hRate⟩ := exists_walk_projection_size_threshold L N hL
  have hL₁ : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max 12 R₀) hL₁
  obtain ⟨mGeom, hmGeom, _, _, hGeom, _⟩ :=
    exists_vector_walk_size_thresholds L hL (b := 0) (c := 0) hδ
  let e₀ := max eb (max eS m)
  let m_w := max mGeom (max mwb (max mwS (max eS m)))
  let C := 20 * (L : ℝ) ^ 3
  let aw := min aT (min ((1 / 32) / C) (A / (18 * (L : ℝ) ^ 2 * C)))
  have hC : 0 < C := by dsimp only [C]; positivity
  have haw : 0 < aw := lt_min haT (lt_min (by positivity) (by positivity))
  let kl := Real.sqrt N * (2 / xiC N)
  let k := 96 * kl
  have hk : 0 ≤ k := by dsimp only [k, kl]; positivity
  have hkl : 0 ≤ kl := by dsimp only [kl]; positivity
  let bP := walkProjectionDifferenceCoefficient S₀ N A C₁ k kl δ c
  let bQ := walkClippedProjectionCoefficient S₀ N A kl c
  let globalCoeff (T : SeqDom) := projectionMixedCoefficient T c (projectionGlobalGradientCoefficient T N A C₁)
    k (projectionGlobalSourceCoefficient T N)
  have hFR := scalarFirstGradientCoeff_nonneg S₀ N A (dsf0 S₀) C₁
  have hB : 0 ≤ globalCoeff S₀ := by
    unfold globalCoeff projectionMixedCoefficient projectionGlobalGradientCoefficient
      projectionGlobalSourceCoefficient Summation.ContSeq.c1
    positivity
  have hbQ : 0 ≤ bQ := by dsimp only [bQ, walkClippedProjectionCoefficient, projectionMixedCoefficient]; positivity
  have hbP : 0 ≤ bP := by
    let v := Real.sqrt N * max 0 (scalarValueCoeff S₀ N (dsf0 S₀))
    let vg := 96 * v * S₀.toContSeq.c1 (7 / 16) (dsf0 S₀)
    let x := projectionBlockCoefficient S₀ N c vg
    let xl := projectionBlockCoefficient S₀ N c v
    have hx : 0 ≤ x := by dsimp only [x, projectionBlockCoefficient]; positivity
    have hxl : 0 ≤ xl := by dsimp only [xl, projectionBlockCoefficient]; positivity
    have hI := projectionDifferenceConstant_nonneg S₀ N A C₁ x xl k kl δ c c
      hA.le hx hxl hk hkl hδ.le hc hc
    have hGcoef : 0 ≤ projectionMixedCoefficient S₀ c (projectionGlobalGradientCoefficient S₀ N A C₁)
      k (projectionGlobalSourceCoefficient S₀ N) := hB
    have hLcoef : 0 ≤ projectionMixedCoefficient S₀ c
        (Real.sqrt N * max 0 (scalarGradientCoeff S₀ N A (dsf0 S₀))) kl v := by
      dsimp only [projectionMixedCoefficient, v]
      positivity
    change 0 ≤ 4 * (projectionDifferenceConstant S₀ N A C₁ x xl k kl δ c c +
      (16 * (S₀.L : ℝ) ^ 3 / (δ / 16)) *
        (projectionMixedCoefficient S₀ c (projectionGlobalGradientCoefficient S₀ N A C₁)
          k (projectionGlobalSourceCoefficient S₀ N) +
          projectionMixedCoefficient S₀ c (Real.sqrt N * max 0 (scalarGradientCoeff S₀ N A (dsf0 S₀))) kl v *
            ((S₀.L : ℝ) ^ 4 * Real.exp (3 * (δ / 16)) + Real.exp (2 * (δ / 16)) * c)))
    positivity
  refine ⟨max m₀ mU, e₀, max m_w mwU, hm₀.trans (le_max_left _ _),
    hmGeom.trans ((le_max_left _ _).trans (le_max_left _ _)),
    min aw aU, δ, bP, bQ, globalCoeff S₀, lt_min haw haU, hδ, hbP, hbQ, hB, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg B hBc α₁ hα₁ hB U hU hSmall
  have hwU : mwU ≤ S.mM := (le_max_right _ _).trans hmw
  have hmU : mU ≤ m' := (le_max_right _ _).trans hm'
  have hSmallU := hSmall.trans (min_le_right _ _)
  have hmw : m_w ≤ S.mM := (le_max_left _ _).trans hmw
  have hm' : m₀ ≤ m' := (le_max_left _ _).trans hm'
  have hSmall := hSmall.trans (min_le_left _ _)
  have hRsmall := hSmall.trans (min_le_right _ _)
  have hSmall' :
      (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ min ((1 / 32) / (20 * (S.L : ℝ) ^ 3))
        (A / (18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ 3))) := by
    simpa only [C, hSL] using hRsmall
  obtain ⟨V, hCanonical, hAgree, hGroup, hAd, hβ₀, hβ₁, hβ, hαA, hCube⟩ :=
    retained_vector_walk_frame_of_boundary G hGc hconn hM hR hTor hRM hD hW U₀ hU₀ hα₀ hα₁
      hA hreg B hBc hB U hU hSmall'
  have hV (μ x) (hx : x ∈ nearD S (S.ef ⁻¹' ΩD)) :=
    (hAgree μ x hx).symm.trans (hU μ x hx)
  have hHalf : SequenceAverages.hS S = (L - 1) / 2 := by simp only [SequenceAverages.hS, hSL]
  obtain ⟨hWS, hComm, hWT⟩ :=
    hTrans S hSL hHalf hM hR hme heM hRM hn hD hW U₀ α₀ hα₀ hU₀ hreg B hBc α₁ hα₁ hB
      V hGroup hV (hSmall.trans (min_le_left _ _))
  let β₀ := 20 * (S.L : ℝ) ^ (S.mM + 3) * α₀
  let β₁ := (S.L : ℝ) ^ 2 * α₁
  let α := 18 * (S.L : ℝ) ^ 2 * (β₀ + β₁)
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hR₁ : 1 ≤ S.R := by have := S.Lpos; omega
  have hmE : m ≤ e := (le_max_right _ _).trans ((le_max_right _ _).trans he₀)
  have hmM : m ≤ S.mM := by omega
  have hpow (i : ℕ) (hi : m ≤ i) : max 12 R₀ ≤ (S.L : ℝ) ^ i := by
    rw [hSL]
    exact hm.le.trans (pow_le_pow_right₀ hL₁.le hi)
  have hRM₀ : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (le_max_right _ _).trans ((hpow _ hmM).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hR₁)))
  obtain ⟨hδInv, hδS, hδV, hSizedS⟩ := hRate S hSL
  obtain ⟨hSsum, hSsum', _, hεS, hSumKernelS⟩ := hSizedS hRM₀
  have hmb : mwb ≤ S.mM := (le_max_left _ _).trans ((le_max_right _ _).trans hmw)
  have heb : eb ≤ e := (le_max_left _ _).trans he₀
  have hmeS : eS ≤ e := (le_max_left _ _).trans ((le_max_right _ _).trans he₀)
  have hmwS : mwS ≤ S.mM := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hmw))
  have heS : eS ≤ S.mM := by omega
  obtain ⟨_, _, hSmallScalar, _⟩ := hSizes S hSL heS hmwS hR₁ e hmeS α hαA
  have hLarge : mGeom ≤ S.mM := (le_max_left _ _).trans hmw
  have hM3 : 3 ≤ S.mM := hmGeom.trans hLarge
  have hGeo := (hGeom S hSL hLarge).2.1
  obtain ⟨hUnitS, hInvS, hLocal⟩ := hBlock S hSL hM hR hme heM he heb hm' hRe hmb hD hW V V
    (fun _ _ _ => rfl) β₀ β₁ hβ₀ hβ₁ hβ hαA hCube hComm hAd
    (fun y hy x _ => hWS y hy x) (fun q hq y hy x _ => (hWT q hq).1 y hy x)
    (fun q hq => (hWT q hq).2)
  have hFrame (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) := (hLocal q hq).2.1
  have hKL (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q)) := by
    rw [scalarCubeOp, dite_eq_left hq]
    exact (hLocal q hq).1
  have hLocalSize (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      R₀ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    dsimp only
    change R₀ ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
    rw [← pow_add, show e - m' + m' = e by omega, Nat.cast_pow]
    exact (le_max_right _ _).trans (hpow _ hmE)
  have hLocalSpacing (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S := by
    dsimp only
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have he := ((hRate T hSL).2.2.2 (hLocalSize q hq)).2.2.2.1
    change Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at he
    linarith only [he, hδS, dsf0_pos S]
  have hGlobalScalar := hScalar S hM hR hme heM hSL hwU hTor he hmU hRe hRM hD hW
    U₀ α₀ hα₀ hU₀ hreg B hBc α₁ hα₁ hB V hV hSmallU
  have hGlobalUnit := Gp_exists_dir S hG V (S.ef ⁻¹' ΩD) hComm hGlobalScalar.2.1
  refine ⟨V, hCanonical, hAgree, hGroup, hAd, hδV, ⟨hGlobalUnit, hUnitS⟩, ?_⟩
  intro q hq
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dt := scalarCubeDir (S := S) hM hR hme heM hD q
  let a := SequenceAverages.a0 S
  obtain ⟨hTsum, _, _, hεT, hSumKernelT⟩ := (hRate T hSL).2.2.2 (hLocalSize q hq)
  have hRateS : δ / 2 ≤ thetaC S N / 4 := by linarith only [hδ, hδInv]
  have hRateT : δ ≤ thetaC S N := by linarith only [hδInv, thetaC_pos S N]
  have hCS := BB_rate_mono (dB_nonneg S) (nrmD_nonneg S)
    (fun y _ => mul_nonneg (by positivity : 0 ≤ (a ^ 4)⁻¹ * k) (zpow_pos (aB_pos S y) _).le)
    hRateS hInvS
  have hCT := BB_rate_mono (dB_nonneg T) (nrmD_nonneg T)
    (fun y _ => mul_nonneg (by positivity : 0 ≤ (a ^ 4)⁻¹ * kl) (zpow_pos (aB_pos T y) _).le)
    hRateT (hLocal q hq).2.2.2
  have hεS' : 64 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8 := by
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hεS
    linarith only [hεS, hδ]
  have hεT' : 64 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8 := by
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hεT
    linarith only [hεT, hδ]
  have hKernels := retained_vector_walk_projection_bounds hG hM hR hme heM hD V
    hM3 hα hαA hC₁ hprof₁ hC₂ hprof₂ hSsum hFrame hKL hSmallScalar hGroup hComm hAd
    (fun y hy x _ => hWS y hy x) (fun q hq y hy x _ => (hWT q hq).1 y hy x)
    (fun q hq => (hWT q hq).2) hLocalSpacing q hq hGeo hδ hδS hc hk hkl hεS' hεT'
    hSsum' hTsum hUnitS (hLocal q hq).2.2.1 hCS hCT hSumKernelS hSumKernelT
  have hCoeffs := walk_projection_coefficients_congr (hSL.trans hS₀.symm) N A C₁ k kl δ c
  change _ ∧ _ ∧ BB (aB T) (dB T) (vectorDirichletDP hG T V Dt)
    (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ ((a ^ 2)⁻¹ * bQ) (-2) (δ / 64) ∧ _ ∧ _ ∧ _ ∧ _
  have hbP_eq : bP = walkProjectionDifferenceCoefficient S N A C₁ k kl δ c := hCoeffs.1.symm
  have hbQ_eq : bQ = walkClippedProjectionCoefficient S N A kl c := hCoeffs.2.symm
  have hB_eq : globalCoeff S₀ = globalCoeff S := by
    have hL : S₀.L = S.L := hS₀.trans hSL.symm
    have hCont (W : SeqDom) : W.toContSeq.L = W.L := rfl
    simp only [globalCoeff, projectionMixedCoefficient, projectionGlobalGradientCoefficient,
      projectionGlobalSourceCoefficient, scalarFirstGradientCoeff, scalarValueCoeff, scalarGradientCoeff,
      Cv, Cg, Cd, SFBounds.C2, CTh, CF, Csc, dsf0, Summation.ContSeq.c1, hCont, hL]
  rw [hbP_eq, hbQ_eq, hB_eq]
  have hRows := hKernels.2.2.2
  exact ⟨hKernels.1, hKernels.2.1, hKernels.2.2.1, fun κ ν => (hRows κ ν).2.2.1,
    Gp_exists_dir T hG V Dt (hWT q hq).2 (hLocal q hq).1, (hLocal q hq).2.2.1, hRows⟩

end WalkLocal
end CoreLean
