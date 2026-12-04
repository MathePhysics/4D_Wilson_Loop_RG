import CoreLean.WalkVectorDirichletWideProjection
import CoreLean.WalkVectorDirichletWideElliptic
import CoreLean.WalkVectorDirichletMixedSummation
import CoreLean.WalkVectorDirichletProjectionForwardCompose
import CoreLean.WalkVectorDirichletContraction

/-! Wide-field contraction and the compressed vector Green series. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  CompressedInverse BlockCalc SmallPlaquettes SFBox SmallFieldDecay PairConcrete SequenceSymmetry
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 1900000 in
-- Summing the projected factors uses the stencil overlap of the source block.
private theorem forward_remainder_single_block {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (V : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM) {r b : ℝ} (hb : 0 ≤ b) :
    let Forms := Form1 N (SequenceAverages.N0 S)
    let Op := Module.End ℂ Forms
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let A := Asop S hG V
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let Q := vectorCubeProjectionPart hM hR hme heM hD hG V
    let F := vectorCubeGreen hM hR hme heM hD hG V
    (∀ q (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖(P * vectorDirichletFactor hM hR hme heM hD hG V q) J i x‖ ≤
        b * Real.exp (-(r * S.dF (bc S.toDomSeq x) p.1)) * m) →
    ∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖((P * WalkIdentities.RG A (A - Δ) Q H F) * P) J i x‖ ≤
        48 * b * Real.sqrt N * Real.exp (-(r * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  dsimp only
  intro hBound p J m hJ hSrc i x
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let F := vectorDirichletFactor hM hR hme heM hD hG V
  let Tq (q : (WalkBridge.toScales S hM hR).Idx) := P * F q
  let bl (x : Site (SequenceAverages.N0 S)) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hP (j z) : ‖P J j z‖ ≤ Real.sqrt N * m := by
    change ‖(bondsOf (S.ef ⁻¹' ΩD) j).indicator (fun z => piProj hG (J j z)) z‖ ≤ _
    by_cases h : z ∈ bondsOf (S.ef ⁻¹' ΩD) j
    · rw [Set.indicator_of_mem h]
      exact (WalkGSeries.norm_piProj_le hG _).trans
        (mul_le_mul_of_nonneg_left (hJ j z) (Real.sqrt_nonneg _))
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans (hJ j z))
  have hPS (j z) (hz : bl z ≠ p) : P J j z = 0 := by
    have hp' : bc S.toDomSeq z ≠ p.1 := fun he => hz (Subtype.ext he)
    change (bondsOf (S.ef ⁻¹' ΩD) j).indicator (fun z => piProj hG (J j z)) z = 0
    by_cases h : z ∈ bondsOf (S.ef ⁻¹' ΩD) j
    · rw [Set.indicator_of_mem h, hSrc j z hp']
      simpa only [zero_smul] using proj_smul hG (0 : ℂ) (0 : Mat)
    · rw [Set.indicator_of_notMem h]
  have hs := WalkGSeries.sum_blocks Tq (ptsB hM hR) bl (dB S) hb (card_ptsB_le hM hR hM3)
    (fun q z f n hf hfs => ⟨fun hz => by
      change P (F q f) = 0
      rw [vector_dirichlet_factor_vanish hM hR hme heM hD hG V q hz f hfs, map_zero],
      hBound q z f n hf (fun j t ht => hfs j t (fun e => ht (congrArg Subtype.val e)))⟩)
    p (P J) (Real.sqrt N * m) hP hPS i x
  dsimp only [Tq] at hs
  rw [← Finset.mul_sum] at hs
  simp only [dB, bl] at hs
  simp only [WalkIdentities.RG, mul_apply_eq_comp]
  exact hs.trans_eq (by ring)

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 2600000 in
-- The local factor estimate uses the common clipped projection and Green kernels.
/-- The canonical wide-field extension has a contractive compressed
vector remainder and an invertible compressed vector operator. Its
Neumann series has the actual cutoff first approximation as prefactor. -/
theorem retained_vector_walk_contraction_and_series
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w r C c : ℝ, 0 < a_w ∧ 0 < r ∧ 0 ≤ C ∧ 0 ≤ c ∧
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
                let Gq := vectorCubeGreen hM hR hme heM hD hG V
                let R := (P * WalkIdentities.RG (Asop S hG V) (Asop S hG V - Δ)
                  (vectorCubeProjectionPart hM hR hme heM hD hG V) H Gq) * P
                ‖LinearMap.toContinuousLinearMap R‖ < 1 ∧ IsUnit (ckern P Δ) ∧
                (cinv P Δ = WalkIdentities.G0 H Gq *
                    ((∑' n : ℕ, LinearMap.toContinuousLinearMap R ^ n : Forms →L[ℂ] Forms) : Op)) ∧
                (C / (S.L : ℝ) ^ S.mM) * (S.L : ℝ) * c < 1 ∧
                (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(r / 2 * dB S y z)) ≤ c) ∧
                (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
                  (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
                  ∀ i x, ‖R J i x‖ ≤ (C / (S.L : ℝ) ^ S.mM) *
                    Real.exp (-(r * S.dF (bc S.toDomSeq x) p.1)) * m) ∧
                (∀ q (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
                  (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
                  ∀ i x, ‖(P * vectorDirichletFactor hM hR hme heM hD hG V q) J i x‖ ≤
                    (C / (S.L : ℝ) ^ S.mM) * Real.exp (-(r * S.dF (bc S.toDomSeq x) p.1)) * m) ∧
                let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, 0, 1, D⟩
                UnitG' S hG d ∧ UnitMD S hG d := by
  classical
  by_cases hSeq : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, 0, 3, le_rfl, le_rfl, 1, 1, 0, 0, one_pos, one_pos, le_rfl, le_rfl,
      fun S hS => (hSeq ⟨S, hS⟩).elim⟩
  obtain ⟨S₀, hS₀⟩ := hSeq
  obtain ⟨mE, hmE, aE, Bv, Bg, haE, hBv, hBg, hElliptic⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  obtain ⟨mP, eP, mwP, _, _, aP, rateP, bP, bQ, _, haP, hRateP, hbP, hbQ, _, hProjection⟩ :=
    retained_vector_walk_projection_of_boundary G hGc hG hconn L hL
  let ρ := rateP / 64
  let γ := ρ / 8
  let rSum := ρ / 2 ^ 10
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hrSum : 0 < rSum := by dsimp only [rSum]; positivity
  obtain ⟨R₀, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hρ hrSum
  obtain ⟨mGeom, hmGeom, _, _, hGeometry, _⟩ :=
    exists_vector_walk_size_thresholds L hL (b := 0) (c := 0) hρ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  obtain ⟨C₂, hC₂, hDiff⟩ := prof_second
  let bPF := c * (L : ℝ) ^ 2 * (8 * Real.sqrt N * bP * Bv)
  have hbPF : 0 ≤ bPF := by dsimp only [bPF]; positivity
  let C := 48 * (N : ℝ) *
    (vectorEllipticConstant S₀ N (1 / 48) 3 ρ C₁ C₂ Bv Bg + 4 * bPF +
      vectorProjectionCommutatorConstant S₀ N bQ Bv C₁ ρ γ c)
  have hC : 0 ≤ C := by dsimp only [C, vectorEllipticConstant, vectorProjectionCommutatorConstant]; positivity
  let cR := (L : ℝ) * c
  have hcR : 0 ≤ cR := by dsimp only [cR]; positivity
  obtain ⟨mwC, _, hContract⟩ := exists_vector_dirichlet_contraction_size L N hL
    bPF bQ Bv Bg (1 / 48) 3 ρ γ c cR C₁ C₂
  let m₀ := max mE mP
  let e₀ := max eP mSum
  let mw := max mwP (max mGeom mwC)
  let a_w := min aE aP
  refine ⟨m₀, e₀, mw, hmE.trans (le_max_left _ _),
    hmGeom.trans ((le_max_left _ _).trans (le_max_right _ _)), a_w, ρ / 4, C, c,
    lt_min haE haP, by positivity, hC, hc, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmE' : mE ≤ m' := (le_max_left _ _).trans hm'
  have hmP' : mP ≤ m' := (le_max_right _ _).trans hm'
  have hmwP : mwP ≤ S.mM := (le_max_left _ _).trans hmw
  have hmwG : mGeom ≤ S.mM := ((le_max_left _ _).trans (le_max_right _ _)).trans hmw
  have hmwC : mwC ≤ S.mM := ((le_max_right _ _).trans (le_max_right _ _)).trans hmw
  have hM3 := hmGeom.trans hmwG
  have hML := (hGeometry S hSL hmwG).1
  have hSizeE : mSum ≤ e := (le_max_right _ _).trans he₀
  have hSizeM : mSum ≤ S.mM := by omega
  have hPow (n : ℕ) (hn : mSum ≤ n) : R₀ ≤ (S.L : ℝ) ^ n := by
    rw [hSL]
    exact hmSum.le.trans (pow_le_pow_right₀ hL'.le hn)
  have hR₁ : (1 : ℝ) ≤ S.R := by exact_mod_cast (show 1 ≤ S.R by omega)
  have hRM₀ : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (hPow _ hSizeM).trans (le_mul_of_one_le_left (by positivity) hR₁)
  have hRMloc (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      R₀ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    change R₀ ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
    rw [← pow_add, show e - m' + m' = e by omega, Nat.cast_pow]
    exact hPow _ hSizeE
  have hL₁ := S.Lpos
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast hL₁
  have hPow₁ : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast hL₁)
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hPow₁), hLr]
  have hFine : 1 < SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]
    have hPow := Nat.one_le_pow (S.mT + S.k) S.L S.Lpos
    omega
  obtain ⟨V, hV, hAgree, hGroup, hAd, hElli⟩ :=
    hElliptic S hSL hM hR hme heM hTor he hmE' hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  obtain ⟨VP, hVP, _, _, _, hRateV, hUnits, hProj⟩ :=
    hProjection S hSL hM hR hme heM hTor he hmP' ((le_max_left _ _).trans he₀) hmwP
      hRe hn hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans (min_le_right _ _))
  rw [hVP.trans hV.symm] at hUnits hProj
  refine ⟨V, hV, hAgree, ?_⟩
  obtain ⟨⟨_, hεS⟩, hSumS⟩ := hSum S hSL hRM₀
  have hεS' := hεS
  norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hεS'
  have hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ γ / 2 := by
    dsimp only [γ]; linarith only [hεS', hρ]
  have hεPS : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4 := by
    linarith only [hεS', hρ]
  have hγρ : γ ≤ ρ / 2 := by dsimp only [γ]; linarith only [hρ]
  have hSumRate : rSum ≤ ρ / 8 := by dsimp only [rSum]; norm_num; linarith only [hρ]
  have hSumRate' : rSum ≤ ρ / 4 := hSumRate.trans (by linarith only [hρ])
  have hCurv := retained_vector_global_curvature hM hR hme heM hD V
    (by norm_num : (0 : ℝ) ≤ 1 / 48) (fun q hq => (hElli q hq).2.2.2.2.2.2.2.2.1)
  have hLocal : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let Forms := Form1 N (SequenceAverages.N0 S)
      let Op := Module.End ℂ Forms
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := S.ef ⁻¹' ΩD
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let H : Op := HL (hWDir S hM hR hD q)
      let F := vectorCubeGreen hM hR hme heM hD hG V q
      let P := vectorDirichletDP hG S V D
      let Q : Op := vectorDirichletDP hG T V C
      let M := (S.L : ℝ) ^ S.mM
      18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG V q)) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T V F Bv Bg ∧
      2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8 ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c) ∧
      BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ
        ((SequenceAverages.a0 T ^ 2)⁻¹ * bQ) (-2) ρ ∧
      BB (aB S) (dB S) ((P - Q) * H * F * H : Op) (nrmB1 S) (nrmB1 S)
        Finset.univ Finset.univ (bPF / M) 0 (ρ / 4) ∧
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
        ‖((plaq V μ' ν' y : Matˣ) : Mat) - 1‖ ≤ (1 / 48 : ℝ) * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) ∧
      (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        q ∈ QB T → ‖Qat T V F q‖ ≤ 3 * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) := by
    intro q hq
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dt := scalarCubeDir (S := S) hM hR hme heM hD q
    let a := SequenceAverages.a0 S
    let M := (S.L : ℝ) ^ S.mM
    obtain ⟨⟨_, hεT⟩, hSumT⟩ := hSum T hSL (hRMloc q hq)
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hεT
    have hεPT : 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8 := by
      linarith only [hεT, hρ]
    have hRMT : 18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      have hR' : 18 * S.L ≤ S.L ^ (e - m') := by rw [← hSL] at hRe; omega
      have hp : 1 ≤ S.L ^ m' := Nat.one_le_pow _ _ S.Lpos
      change 18 * (S.L : ℝ) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      exact_mod_cast hR'.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hRateT : rateP ≤ dsf1 T N := by
      simpa only [dsf1_congr (show S.L = T.L from rfl) N] using hRateV
    have hρT : ρ ≤ 7 / 8 * dsf1 T N := by
      dsimp only [ρ]
      linarith only [hRateT, dsf1_pos T N]
    have hE := hElli q hq
    have hP := hProj q hq
    have hF := hP.1
    have hCoeff : ((a ^ 2)⁻¹ * bP) / M = (a ^ 2)⁻¹ * (bP / M) := by ring
    rw [hCoeff] at hF
    have hB : 0 ≤ bP / M := by dsimp only [M]; positivity
    have hComp := vector_projection_forward_comp_of_BB hG hM hR hme heM hD
      V hM3 q hq hBv hB hρ.le hεPS (hSumS _ hSumRate') hρT hE.1 hF
    have hBComp : c * (S.L : ℝ) ^ 2 * (8 * Real.sqrt N * (bP / M) * Bv) = bPF / M := by
      rw [hSL]; dsimp only [bPF]; ring
    rw [hBComp] at hComp
    have hComp' := BB_rate_mono (dB_nonneg S)
      (fun f y => Finset.sum_nonneg fun _ _ => nrmB_nonneg _ _)
      (fun y _ => mul_nonneg (by dsimp only [M]; positivity : 0 ≤ bPF / M)
        (zpow_pos (aB_pos S y) _).le) (by linarith only [hρ] : ρ / 4 ≤ ρ / 2) hComp
    refine ⟨hRMT, ?_, hρT, hE.1, hεPT, hSumT _ hSumRate, hP.2.2.1, hComp', ?_, hE.2.2.2.2.2.2.1⟩
    · let Δq : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
        DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 Dt
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
      have hΔq : vectorCubeOp hM hR hme heM hD hG V q = Δq := by
        unfold vectorCubeOp
        exact dite_eq_left hq
      rw [hΔq]
      exact hE.2.2.1
    · intro μ x hx hx' μ' ν' y _ hContains
      exact (hCurv μ μ' ν' x y hx hx' hContains).2 q hq
  have hcL : c ≤ cR := by
    have hL₁' : (1 : ℝ) ≤ L := hL'.le
    exact le_mul_of_one_le_left hc hL₁'
  have hNorm := vector_dirichlet_contraction_and_series hM hR hme heM hD hG
    V hGroup hM3 hML hRMS hn hFine hbPF hbQ hBv hBg hc hcR
    (by norm_num : (0 : ℝ) ≤ 1 / 48) (by norm_num : (1 / 48 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 3) hρ.le hγ hγρ hγS hC₁ hLip hC₂ hDiff
    hAd (fun y => (hSumS _ hSumRate' y).trans hcL) (hContract S hSL hmwC) hLocal
  let B := vectorEllipticConstant S N (1 / 48) 3 ρ C₁ C₂ Bv Bg + 4 * bPF +
    vectorProjectionCommutatorConstant S N bQ Bv C₁ ρ γ c
  have hCEq : 48 * (N : ℝ) * B = C := by
    have hL : S.L = S₀.L := hSL.trans hS₀.symm
    simp only [C, B, vectorEllipticConstant, vectorProjectionCommutatorConstant, hL]
  have hRatio : (C / (S.L : ℝ) ^ S.mM) * (S.L : ℝ) * c < 1 := by
    have h := hContract S hSL hmwC
    change (48 * (N : ℝ) * B) * cR < (S.L : ℝ) ^ S.mM at h
    rw [hCEq] at h
    calc
      _ = C * cR / (S.L : ℝ) ^ S.mM := by rw [hSL]; dsimp only [cR]; ring
      _ < _ := (div_lt_one (pow_pos hLr _)).2 h
  refine ⟨hNorm.1, hNorm.2.1, hNorm.2.2, hRatio, ?_, ?_⟩
  · exact hSumS _ (by linarith only [hSumRate] : rSum ≤ ρ / 4 / 2)
  let b := Real.sqrt N * B / (S.L : ℝ) ^ S.mM
  have hk : 0 ≤ max C₁ (3 : ℝ) := le_max_of_le_right (by norm_num)
  have hb : 0 ≤ b := by dsimp only [b, B, vectorEllipticConstant, vectorProjectionCommutatorConstant]; positivity
  have hBound := forward_remainder_single_block hG hM hR hme heM hD V hM3 (r := ρ / 4) hb
  have hFactors : ∀ q (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) (m : ℝ),
      (∀ i x, ‖J i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖(piF1 hG (S.ef ⁻¹' ΩD) * vectorDirichletFactor hM hR hme heM hD hG V q) J i x‖ ≤
        b * Real.exp (-(ρ / 4 * S.dF (bc S.toDomSeq x) p.1)) * m := by
    intro q p J m hJ hSrc i x
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · obtain ⟨hRMT, _, hρv, hkernel, hε, hsum, hQ, hP, hcurv, hQat⟩ := hLocal q hq
      exact projected_vector_dirichlet_factor_bound hM hR hme heM hD hG V hGroup hM3 hML
        hRMS hn hFine q hq J p ((norm_nonneg _).trans (hJ i x)) hJ hSrc
        hbPF hbQ hBv hBg hc (by norm_num) (by norm_num) (by norm_num)
        hρ.le hγ hγρ hγS hC₁ hLip hC₂ hDiff hAd
        hRMT hρv hkernel hε hsum hQ hP hcurv hQat i x
    · have hzero : HL (hWDir S hM hR hD q) J = 0 := by
        funext j z
        change (hWDir S hM hR hD q z : ℂ) • J j z = 0
        simp [hWDir, Domains.hpu, hq]
      have hf : vectorDirichletFactor hM hR hme heM hD hG V q J = 0 := by
        simp only [vectorDirichletFactor, mul_apply_eq_comp, hzero, map_zero]
      rw [mul_apply_eq_comp, hf, map_zero, Pi.zero_apply, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg hb (Real.exp_pos _).le) ((norm_nonneg _).trans (hJ i x))
  have hRows := hBound hFactors
  have hCoeff : 48 * b * Real.sqrt N = C / (S.L : ℝ) ^ S.mM := by
    calc
      _ = 48 * (Real.sqrt N * Real.sqrt N) * B / (S.L : ℝ) ^ S.mM := by
        dsimp only [b]; ring
      _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N), hCEq]
  rw [hCoeff] at hRows
  refine ⟨hRows, ?_, hUnits⟩
  intro q p J m hJ hSrc i x
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)) (sub_nonneg.mpr hN)]
  have hN' : Real.sqrt N ≤ 48 * (N : ℝ) := by
    calc
      _ ≤ √((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hNN
      _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
      _ ≤ _ := by linarith only [hN]
  have hB : 0 ≤ B := by dsimp only [B, vectorEllipticConstant, vectorProjectionCommutatorConstant]; positivity
  have hb' : b ≤ C / (S.L : ℝ) ^ S.mM := by
    rw [← hCEq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN' hB) (pow_nonneg hLr.le _)
  exact (hFactors q p J m hJ hSrc i x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb' (Real.exp_pos _).le) ((norm_nonneg _).trans (hJ i x)))


end WalkLocal
end CoreLean
