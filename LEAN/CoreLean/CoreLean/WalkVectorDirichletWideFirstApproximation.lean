import CoreLean.WalkVectorDirichletWideOneSidedHolder
import CoreLean.WalkVectorDirichletWideMixedRemainder
import CoreLean.WalkVectorDirichletHolderSum

/-! The mixed first approximation from the wide-field hypotheses. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  VecUnits Transports CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
private theorem clipped_one_sided_gradient_rate_mono {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {d : Bool}
    {β ρ τ C : ℝ} (hC : 0 ≤ C) (hτ : τ ≤ ρ) (hK : ClippedVectorSignedGradientHolderKernel T U P d β ρ C) :
    ClippedVectorSignedGradientHolderKernel T U P d β τ C := by
  intro y p hy i ν J m hm hJ hJm ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  have hS := mul_nonneg (SequenceAverages.a0_pos T).le (aB_pos T y).le
  have hE := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hτ (T.dF_nonneg y.1 p.1)))
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (mul_nonneg (mul_nonneg hC (add_nonneg hZ₀ hZβ)) hS)) hm
  exact (hK y p hy i ν J m hm hJ hJm ζ Z₀ Zβ F hZ₀ hZβ hζ hF).trans (add_le_add he le_rfl)

omit [NeZero N] in
private theorem clipped_one_sided_source_rate_mono {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {d : Bool}
    {β ρ τ C : ℝ} (hC : 0 ≤ C) (hτ : τ ≤ ρ) (hK : ClippedVectorSignedSourceHolderKernel T U P d β ρ C) :
    ClippedVectorSignedSourceHolderKernel T U P d β τ C := by
  intro y p hy i ν J m hm hJ hJm ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  have hS := mul_nonneg (SequenceAverages.a0_pos T).le (aB_pos T y).le
  have hE := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hτ (T.dF_nonneg y.1 p.1)))
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (mul_nonneg (mul_nonneg hC (add_nonneg hZ₀ hZβ)) hS)) hm
  exact (hK y p hy i ν J m hm hJ hJm ζ Z₀ Zβ F hZ₀ hZβ hζ hF).trans (add_le_add he le_rfl)

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 5000000 in
-- The pointwise, one-sided, and mixed local bounds come from one extension.
/-- The mixed first-approximation bound holds uniformly on the original
determining blocks from the wide-field hypotheses. -/
theorem retained_vector_walk_mixed_first_approximation
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w ρ σ : ℝ, 0 < a_w ∧ 0 < ρ ∧ 0 < σ ∧
      ∀ βlo βhi : ℝ, 0 < βlo → βhi < 1 → ∃ C₀ C₁ B₀ B₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧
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
                let a := SequenceAverages.a0 S
                let Forms := Form1 N (SequenceAverages.N0 S)
                let Op := Module.End ℂ Forms
                let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
                let F := vectorCubeGreen hM hR hme heM hD hG V
                let G₀ := WalkIdentities.G0 H F
                ∀ (b d : Bool) (β : ℝ), βlo ≤ β → β ≤ βhi → ∀ (y p : Bp S),
                  1 ≤ S.toDomSeq.sc y.1 →
                  ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) (Z₀ Zβ : ℝ),
                    0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
                  (∀ (i ν : Fin 4) (J : Forms) (m : ℝ), 0 ≤ m →
                    (∀ i x, ‖J i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
                    holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => (ζ x : ℂ) •
                        vectorSignedDiff b (a : ℂ) V ν (G₀ J) i x) ≤
                      (B₀ * Z₀ + B₁ * Zβ) * (a * aB S y) * Real.exp (-(σ * dB S y p)) * m) ∧
                  (∀ (i κ ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
                  (∀ i x, ‖J i x‖ ≤ m) →
                  (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) x => J i x) ≤ B) →
                  (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
                  holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => (ζ x : ℂ) •
                    vectorSignedDiff b (a : ℂ) V κ (G₀ (vectorSignedDiff d (a : ℂ) V ν J)) i x) ≤
                    (C₀ * Z₀ + C₁ * Zβ) * Real.exp (-(σ * dB S y p)) * (B + m)) := by
  classical
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, 0, 3, le_rfl, le_rfl, 1, 1, 1, one_pos, one_pos, one_pos,
      fun _ _ _ _ => ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, fun S hS => (hex ⟨S, hS⟩).elim⟩⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨mV, hmV, aV, Bv, Bg, haV, hBv, hBg, hValue⟩ :=
    retained_vector_walk_kernel_uniform_of_boundary G hGc hG hconn L hL
  obtain ⟨mO, _, aO, haO, hOneSide⟩ :=
    retained_vector_walk_one_sided_holder_uniform_of_boundary G hGc hG hconn L hL
  obtain ⟨mM, _, aM, haM, hMixed⟩ :=
    retained_vector_walk_mixed_holder_uniform_of_boundary G hGc hG hconn L hL
  let m₀ := max mV (max mO mM)
  let aw := min aV (min aO aM)
  let r₀ := dsf1 S₀ N
  let ρ := r₀ / 16
  let σ := r₀ / 64
  have hr₀ : 0 < r₀ := dsf1_pos S₀ N
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσρ : σ ≤ ρ / 2 := by dsimp only [σ, ρ]; linarith only [hr₀]
  obtain ⟨R₀, c, _, hc, hSum⟩ :=
    exists_vector_mixed_summation_threshold L hL hρ (show 0 < ρ / 2 by positivity)
  obtain ⟨mGeom, hmGeom, _, _, _, _⟩ :=
    exists_vector_walk_size_thresholds L hL (b := 0) (c := 0) hρ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  obtain ⟨C₂, hC₂, hDiff⟩ := prof_second
  refine ⟨m₀, mSum, mGeom, hmV.trans (le_max_left _ _), hmGeom,
    aw, ρ, σ, lt_min haV (lt_min haO haM), hρ, hσ, ?_⟩
  intro βlo βhi hlo hhi
  obtain ⟨H₁, hH₁, hOne⟩ := hOneSide βlo βhi hlo hhi
  obtain ⟨Hm, hHm, hMix⟩ := hMixed βlo βhi hlo hhi
  let C (b : Bool) (Z₀ Zβ : ℝ) :=
    mixedFirstApproximationConstant L N b ρ σ C₁ C₂ Bv Bg H₁ H₁ Hm 2 Z₀ Zβ c
  let B₀ := max (C false 1 0) (C true 1 0)
  let Bβ := max (C false 0 1) (C true 0 1)
  have hC (b : Bool) (Z₀ Zβ : ℝ) (h₀ : 0 ≤ Z₀) (hβ : 0 ≤ Zβ) : 0 ≤ C b Z₀ Zβ := by
    have hs := signedHolderGradientShift_nonneg L ρ b
    dsimp only [C, mixedFirstApproximationConstant]
    positivity
  have hB₀ : 0 ≤ B₀ := (hC false 1 0 (by norm_num) (by norm_num)).trans (le_max_left _ _)
  have hBβ : 0 ≤ Bβ := (hC false 0 1 (by norm_num) (by norm_num)).trans (le_max_left _ _)
  let K (b : Bool) (Z₀ Zβ : ℝ) :=
    vectorSignedGradientHolderFactorConstant b L N C₁ C₂ ρ Bv Bg H₁ 2 Z₀ Zβ
  let K₀ := max (K false 1 0) (K true 1 0)
  let Kβ := max (K false 0 1) (K true 0 1)
  have hK (b : Bool) (Z₀ Zβ : ℝ) (h₀ : 0 ≤ Z₀) (hβ : 0 ≤ Zβ) : 0 ≤ K b Z₀ Zβ := by
    have hs := signedHolderGradientShift_nonneg L ρ b
    dsimp only [K, vectorSignedGradientHolderFactorConstant]
    positivity
  have hK₀ : 0 ≤ K₀ := (hK false 1 0 (by norm_num) (by norm_num)).trans (le_max_left _ _)
  have hKβ : 0 ≤ Kβ := (hK false 0 1 (by norm_num) (by norm_num)).trans (le_max_left _ _)
  refine ⟨B₀, Bβ, 48 * c * K₀, 48 * c * Kβ, hB₀, hBβ, by positivity, by positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmV' : mV ≤ m' := (le_max_left _ _).trans hm'
  have hmO' : mO ≤ m' := ((le_max_left _ _).trans (le_max_right _ _)).trans hm'
  have hmM' : mM ≤ m' := ((le_max_right _ _).trans (le_max_right _ _)).trans hm'
  obtain ⟨V, hV, hAgree, _, hAd, hPath, hMixedLocal⟩ :=
    hMix S hSL hM hR hme heM hTor he hmM' hRe hRM hD hW U₀ α₀ hα₀ hU₀ hreg
      A hAc α₁ hα₁ hA U hU (hSmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨VP, hVP, _, _, _, hP⟩ :=
    hValue S hSL hM hR hme heM hTor he hmV' hRe hRM hD hW U₀ α₀ hα₀ hU₀ hreg
      A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  obtain ⟨VO, hVO, _, _, _, _, hOneLocal⟩ :=
    hOne S hSL hM hR hme heM hTor he hmO' hRe hRM hD hW U₀ α₀ hα₀ hU₀ hreg
      A hAc α₁ hα₁ hA U hU (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  rw [hVP.trans hV.symm] at hP
  rw [hVO.trans hV.symm] at hOneLocal
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro b d β hβlo hβhi y p hy ζ Z₀ Zβ hZ₀ hZβ hζ
  have hM3 := hmGeom.trans hmw
  have hLpos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hPow₁ : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLpos.le (sub_nonneg.mpr hPow₁), hLpos]
  have hLocal (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let F := vectorCubeGreen hM hR hme heM hD hG V q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
        ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T V F Bv Bg ∧
        ClippedVectorSignedGradientHolderKernel T V F b β ρ H₁ ∧
        ClippedVectorSignedSourceHolderKernel T V F d β σ H₁ ∧
        ClippedVectorMixedHolderKernel T V F b d β σ Hm ∧
        (∀ z : Bp T, ∑ w : Bp T, Real.exp (-(ρ / 2 * dB T z w)) ≤ c) := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hRMloc : R₀ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      change R₀ ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      rw [← pow_add, show e - m' + m' = e by omega, Nat.cast_pow, hSL]
      exact hmSum.le.trans (pow_le_pow_right₀ hL'.le he₀)
    have hRm : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      have hR' : 2 * S.L ≤ S.L ^ (e - m') := by rw [← hSL] at hRe; omega
      have hp : 1 ≤ S.L ^ m' := Nat.one_le_pow _ _ S.Lpos
      change 2 * (S.L : ℝ) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      exact_mod_cast hR'.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hRT : dsf1 T N = r₀ := dsf1_congr (hSL.trans hS₀.symm) N
    have hρT : ρ ≤ 7 / 8 * dsf1 T N := by rw [hRT]; dsimp only [ρ]; linarith only [hr₀]
    have hσT : σ ≤ 7 / 8 * dsf1 T N := by linarith only [hρT, hσρ, hρ]
    refine ⟨hRm, hρT, hP q hq,
      clipped_one_sided_gradient_rate_mono hH₁ hρT ((hOneLocal q hq).2 b β hβlo hβhi).1,
      clipped_one_sided_source_rate_mono hH₁ hσT ((hOneLocal q hq).2 d β hβlo hβhi).2,
      clipped_mixed_holder_rate_mono hHm hσT ((hMixedLocal q hq).2 b d β hβlo hβhi),
      (hSum T hSL hRMloc).2 (ρ / 2) le_rfl⟩
  constructor
  · intro i ν J m hm hJ hSrc
    have hS₁ : (1 : ℝ) ≤ S.R := by exact_mod_cast (show 1 ≤ S.R by omega)
    have hSsize : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      have h : mSum ≤ S.mM := by omega
      rw [Nat.cast_mul, Nat.cast_pow]
      have hPow : R₀ ≤ (S.L : ℝ) ^ S.mM := by
        rw [hSL]
        exact hmSum.le.trans (pow_le_pow_right₀ hL'.le h)
      exact hPow.trans (le_mul_of_one_le_left (by positivity) hS₁)
    have hExp (j x) : ‖J j x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
      by_cases hx : bc S.toDomSeq x = p.1
      · simpa only [hx, S.dF_self, mul_zero, neg_zero, Real.exp_zero, mul_one] using hJ j x
      · rw [hSrc j x hx, norm_zero]
        positivity
    have hKlocal : K b Z₀ Zβ = vectorSignedGradientHolderFactorConstant b S.L N
        C₁ C₂ ρ Bv Bg H₁ 2 Z₀ Zβ := by simp only [K, hSL]
    have hGradSum := vector_dirichlet_first_approx_signed_gradient_holder hG hM hR hme heM hD
      V hM3 b y p ν i hσ.le hσρ (hK b Z₀ Zβ hZ₀ hZβ)
      ((hSum S hSL hSsize).2 (ρ / 2) le_rfl y) ζ hζ J hm hExp
    have hOut := hGradSum (by
      intro q hq z f n hn hf hfs
      rw [hKlocal]
      exact vector_dirichlet_factor_signed_holder hM hR hme heM hD hG
        V b hM3 hW hRMS (hlo.trans_le hβlo) (hβhi.trans hhi.le) hρ.le
        hC₁ hC₂ hBv hBg hH₁ (by norm_num : (1 : ℝ) ≤ 2) hZ₀ hZβ hLip hDiff
        (fun μ x Z => (hAd μ x Z).2) y z hy (hPath y) ζ hζ q hq
        (fun hq' => ⟨(hLocal q hq').1, (hLocal q hq').2.1,
          (hLocal q hq').2.2.1, (hLocal q hq').2.2.2.1⟩)
        i ν f n hn hf hfs)
    have hLinear : K b Z₀ Zβ = K b 1 0 * Z₀ + K b 0 1 * Zβ := by
      dsimp only [K, vectorSignedGradientHolderFactorConstant]
      ring
    have hCap : K b Z₀ Zβ ≤ K₀ * Z₀ + Kβ * Zβ := by
      rw [hLinear]
      have he₀ : K b 1 0 ≤ K₀ := by
        cases b
        · exact le_max_left _ _
        · exact le_max_right _ _
      have heβ : K b 0 1 ≤ Kβ := by
        cases b
        · exact le_max_left _ _
        · exact le_max_right _ _
      exact add_le_add (mul_le_mul_of_nonneg_right he₀ hZ₀) (mul_le_mul_of_nonneg_right heβ hZβ)
    refine hOut.trans ?_
    have hs := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCap (by norm_num : (0 : ℝ) ≤ 48)) hs) hc)
      (Real.exp_pos (-(σ * dB S y p))).le) hm
    exact he.trans_eq (by ring)
  · intro i κ ν J m B hm hB hJ hJH hSrc
    have h := vector_dirichlet_first_approx_mixed_holder_uniform hG hM hR hme heM hD
      V b d hM3 hW hRMS (hlo.trans_le hβlo) (hβhi.trans hhi.le) hρ.le hσ.le hσρ
      hC₁ hC₂ hBv hBg hH₁ hH₁ hHm hc (by norm_num : (1 : ℝ) ≤ 2)
      hZ₀ hZβ hLip hDiff hAd y p hy (hPath y) ζ hζ
    have hLeading := h (fun q _ hq => hLocal q hq)
    have hCoeff : mixedFirstApproximationConstant S.L N b ρ σ
        C₁ C₂ Bv Bg H₁ H₁ Hm 2 Z₀ Zβ c = C b Z₀ Zβ := by simp only [C, hSL]
    have hLinear : C b Z₀ Zβ = C b 1 0 * Z₀ + C b 0 1 * Zβ := by
      dsimp only [C, mixedFirstApproximationConstant]
      ring
    have hCap : C b Z₀ Zβ ≤ B₀ * Z₀ + Bβ * Zβ := by
      rw [hLinear]
      have h₀ : C b 1 0 ≤ B₀ := by
        cases b
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hβ : C b 0 1 ≤ Bβ := by
        cases b
        · exact le_max_left _ _
        · exact le_max_right _ _
      exact add_le_add (mul_le_mul_of_nonneg_right h₀ hZ₀) (mul_le_mul_of_nonneg_right hβ hZβ)
    have hOut := hLeading.2 i κ ν J m B hm hB hJ hJH hSrc
    rw [hCoeff] at hOut
    exact hOut.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCap (Real.exp_pos _).le) (add_nonneg hB hm))

end WalkLocal
end CoreLean
