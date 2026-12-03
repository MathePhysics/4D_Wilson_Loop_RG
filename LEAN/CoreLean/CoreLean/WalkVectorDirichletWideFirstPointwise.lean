import CoreLean.WalkVectorDirichletWideMixedHolder
import CoreLean.WalkVectorDirichletWideMixedRemainder
import CoreLean.WalkVectorDirichletMixedPointwise

/-! Pointwise mixed first approximations on all output scales. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  VecUnits Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 4500000 in
-- Use the mixed and undifferentiated clipped bounds on one extension.
/-- The original-lattice mixed first approximation has a uniform
pointwise bound under wide-field regularity at every output scale.
The same coefficient works for both input and output difference signs. -/
theorem retained_vector_walk_mixed_first_pointwise
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w ρ σ Bv Bg : ℝ, 0 < a_w ∧ 0 < ρ ∧ 0 < σ ∧ 0 ≤ Bv ∧ 0 ≤ Bg ∧
      ∀ βlo βhi : ℝ, 0 < βlo → βhi < 1 → ∃ C : ℝ, 0 ≤ C ∧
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
                (∀ μ x Z, ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
                (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
                (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
                  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
                  ρ ≤ 7 / 8 * dsf1 T N ∧
                    ClippedVectorKernel T V (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg) ∧
                let a := SequenceAverages.a0 S
                let Forms := Form1 N (SequenceAverages.N0 S)
                let Op := Module.End ℂ Forms
                let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
                let F := vectorCubeGreen hM hR hme heM hD hG V
                let G₀ := WalkIdentities.G0 H F
                ∀ (b d : Bool) (β : ℝ), βlo ≤ β → β ≤ βhi → ∀ (p : Bp S)
                  (κ ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
                  (∀ i x, ‖J i x‖ ≤ m) →
                  (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) x => J i x) ≤ B) →
                  (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
                  ∀ i x, ‖vectorSignedDiff b (a : ℂ) V κ (G₀ (vectorSignedDiff d (a : ℂ) V ν J)) i x‖ ≤
                    C * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * (B + m) := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, 0, 3, le_rfl, le_rfl, 1, 1, 1, 0, 0, one_pos, one_pos, one_pos, le_rfl, le_rfl,
      fun _ _ _ _ => ⟨0, le_rfl, fun S hS => (hex ⟨S, hS⟩).elim⟩⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨mV, hmV, aV, Bv, Bg, haV, hBv, hBg, hValue⟩ :=
    retained_vector_walk_kernel_uniform_of_boundary G hGc hG hconn L hL
  obtain ⟨mH, _, aH, haH, hMixed⟩ :=
    retained_vector_walk_mixed_holder_uniform_of_boundary G hGc hG hconn L hL
  let m₀ := max mV mH
  let aw := min aV aH
  let r := dsf1 S₀ N
  let ρ := r / 16
  let τ := r / 64
  let σ := r / 128
  have hr : 0 < r := dsf1_pos S₀ N
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hτρ : τ ≤ ρ / 2 := by dsimp only [τ, ρ]; linarith only [hr]
  obtain ⟨R₀, c, _, hc, hSum⟩ :=
    exists_vector_mixed_summation_threshold L hL hr (show 0 < ρ / 2 by positivity)
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  refine ⟨m₀, mSum, 3, hmV.trans (le_max_left _ _), le_rfl, aw, ρ, σ, Bv, Bg,
    lt_min haV haH, hρ, hσ, hBv, hBg, ?_⟩
  intro βlo βhi hlo hhi
  obtain ⟨Hm, hHm, hMix⟩ := hMixed βlo βhi hlo hhi
  let M₁ := mixedFirstPointwiseConstant L N ρ τ σ Bv Bg Hm c C₁
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁, mixedFirstPointwiseConstant]; positivity
  let C := (2 * Real.exp (σ * (L + 4))) * M₁
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hM3 hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  obtain ⟨V, hV, hAgree, _, hAd, hPath, hLocal⟩ :=
    hMix S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hm') hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_right _ _))
  obtain ⟨VP, hVP, _, _, _, hP⟩ :=
    hValue S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hm') hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  rw [hVP.trans hV.symm] at hP
  have hKernel (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T V (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hEq : dsf1 T N = r := dsf1_congr (hSL.trans hS₀.symm) N
    have hρT : ρ ≤ 7 / 8 * dsf1 T N := by
      rw [hEq]
      dsimp only [ρ]
      linarith only [hr]
    exact ⟨hρT, hP q hq⟩
  refine ⟨V, hV, hAgree, hAd, hPath, hKernel, ?_⟩
  dsimp only
  intro b d β hβlo hβhi p κ ν J m B hm hB hJ hJH hSrc i x
  have h := vector_dirichlet_first_approx_mixed_forward_pointwise_uniform hG hM hR hme heM hD
    V d hM3 (hlo.trans_le hβlo) (hβhi.trans hhi.le) hρ.le hτ.le hτρ hσ.le
    hBv hBg hHm hc hC₁ hLip hAd
  have hApprox := h (by
    intro q hq
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hRMT : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      have hR' : 2 * S.L ≤ S.L ^ (e - m') := by rw [← hSL] at hRe; omega
      have hp : 1 ≤ S.L ^ m' := Nat.one_le_pow _ _ S.Lpos
      change 2 * (S.L : ℝ) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      exact_mod_cast hR'.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hRMloc : R₀ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      change R₀ ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      rw [← pow_add, show e - m' + m' = e by omega, Nat.cast_pow, hSL]
      exact hmSum.le.trans (pow_le_pow_right₀ hL'.le he₀)
    obtain ⟨⟨_, hε⟩, hBound⟩ := hSum T hSL hRMloc
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hε
    have hRate : σ + 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ τ := by
      dsimp only [σ, τ]
      linarith only [hε, hr]
    have hτT : τ ≤ 7 / 8 * dsf1 T N := by linarith only [hτρ, hρ.le, (hKernel q hq).1]
    exact ⟨hRMT, (hKernel q hq).1, (hKernel q hq).2,
      clipped_mixed_holder_rate_mono hHm hτT ((hLocal q hq).2 true d β hβlo hβhi),
      hRate, hBound (ρ / 2) le_rfl⟩)
  let a := SequenceAverages.a0 S
  let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
    fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG V
  let v := WalkIdentities.G0 H F (vectorSignedDiff d (a : ℂ) V ν J)
  have hFw (z) : ‖vectorDfw (a : ℂ) V κ v i z‖ ≤
      (M₁ * (B + m)) * vectorBlockSpacing S z ^ (0 : ℕ) *
        Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) := by
    have hCoeff : mixedFirstPointwiseConstant S.L N ρ τ σ Bv Bg Hm c C₁ = M₁ := by
      simp only [hSL, M₁]
    have he := hApprox.2 p κ ν J m B hm hB hJ hJH hSrc i z
    rw [hCoeff] at he
    exact he.trans_eq (by rw [pow_zero]; ring)
  have hs := vector_signed_pointwise_of_forward V b p v 0 i κ hσ.le
    (mul_nonneg hM₁ (add_nonneg hB hm)) (fun μ z Z => (hAd μ z Z).2) hFw x
  have hSign : (if b then 1 else 2 * (S.L : ℝ) ^ (0 : ℕ) * Real.exp (σ * (S.L + 4))) ≤
      2 * Real.exp (σ * (L + 4)) := by
    cases b
    · simp only [Bool.false_eq_true, ite_false, hSL, pow_zero, mul_one, le_refl]
    · simp only [ite_true]
      have he : 1 ≤ Real.exp (σ * (L + 4)) := Real.one_le_exp (by positivity)
      linarith only [he]
  exact hs.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hSign (mul_nonneg hM₁ (add_nonneg hB hm))) (by positivity))
    (Real.exp_pos _).le).trans_eq (by dsimp only [C]; rw [pow_zero]; ring))

end WalkLocal
end CoreLean
