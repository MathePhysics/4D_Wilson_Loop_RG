module

public import CoreLean.WalkVectorDirichletWideMixedHolder
public import CoreLean.WalkVectorDirichletWideProjection
public import CoreLean.WalkVectorDirichletWideElliptic
public import CoreLean.WalkVectorDirichletMixedSummation
public import CoreLean.WalkVectorDirichletMixedThreshold
public import CoreLean.WalkVectorDirichletScaledWeight
public import CoreLean.WalkVectorDirichletMixedRemainder

@[expose] public section

/-! The first differentiated vector remainder under wide-field regularity. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators VecUnits
  CompressedInverse BlockCalc WalkCommutators SmallPlaquettes SFBox Transports SmallFieldDecay
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
theorem clipped_mixed_holder_rate_mono {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {b d : Bool} {β ρ τ C : ℝ}
    (hC : 0 ≤ C) (hτ : τ ≤ ρ) (hK : ClippedVectorMixedHolderKernel T U P b d β ρ C) :
    ClippedVectorMixedHolderKernel T U P b d β τ C := by
  intro y p i κ ν J m H hm hH hSupp hJ hJh ζ Z₀ Zβ hZ₀ hZβ hζ
  obtain ⟨h, hSup⟩ := hK y p i κ ν J m H hm hH hSupp hJ hJh ζ Z₀ Zβ hZ₀ hZβ hζ
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hτ (dB_nonneg T y p)))
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (mul_nonneg hC (add_nonneg hZ₀ hZβ))) (add_nonneg hH hm)
  exact ⟨fun hy => (h hy).trans hb, fun x => (hSup x).trans hb⟩

set_option linter.constructorNameAsVariable false in
-- The wide-field elliptic, projection, and Hölder inputs use the same extension.
/-- The inverse-spacing bound of the first differentiated remainder
follows from wide-field regularity with uniform thresholds and coefficient
for every signed source and every exponent in the stated interval. -/
theorem retained_vector_walk_signed_source_remainder
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w r : ℝ, 0 < a_w ∧ 0 < r ∧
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
                let a := SequenceAverages.a0 S
                let D := S.ef ⁻¹' ΩD
                let Forms := Form1 N (SequenceAverages.N0 S)
                let Op := Module.End ℂ Forms
                let P : Op := piF1 hG D
                let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
                  (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
                let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
                let F := vectorCubeGreen hM hR hme heM hD hG V
                let R : Op := P * WalkIdentities.RG (Asop S hG V) (Asop S hG V - Δ)
                  (vectorCubeProjectionPart hM hR hme heM hD hG V) H F * P
                ∀ (d : Bool) (β : ℝ), βlo ≤ β → β ≤ βhi → ∀ (p : Bp S)
                  (ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
                  (∀ i x, ‖J i x‖ ≤ m) →
                  (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) x => J i x) ≤ B) →
                  (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
                  ∀ i x, ‖R (vectorSignedDiff d (a : ℂ) V ν J) i x‖ ≤
                    (C / (S.L : ℝ) ^ S.mM) * (B + m) * (vectorBlockSpacing S x)⁻¹ *
                      Real.exp (-(r * S.dF (bc S.toDomSeq x) p.1)) := by
  obtain ⟨mE, hmE, aE, Bv, Bg, haE, hBv, hBg, hElliptic⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  obtain ⟨mP, eP, mwP, _, _, aP, rateP, bP, bQ, _, haP, hRateP, hbP, hbQ, _, hProjection⟩ :=
    retained_vector_walk_projection_of_boundary G hGc hG hconn L hL
  obtain ⟨mH, _, aH, haH, hHolder⟩ :=
    retained_vector_walk_mixed_holder_uniform_of_boundary G hGc hG hconn L hL
  let m₀ := max mE (max mP mH)
  let a_w := min aE (min aP aH)
  have ha_w : 0 < a_w := lt_min haE (lt_min haP haH)
  let d₀ := rateP / 4
  let ρ := d₀ / 16
  let τ := d₀ / 64
  let σ := d₀ / 128
  let r := d₀ / 512
  let γ := d₀ / 128
  let rSum := d₀ / 2 ^ 15
  have hd₀ : 0 < d₀ := by dsimp only [d₀]; positivity
  have hrSum : 0 < rSum := by dsimp only [rSum]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  obtain ⟨R₀, c, hR₀, hc, hSum⟩ :=
    exists_vector_mixed_summation_threshold L hL hd₀ hrSum
  obtain ⟨mGeom, hmGeom, _, _, hGeometry, _⟩ :=
    exists_vector_walk_size_thresholds L hL (b := 0) (c := 0) hd₀
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  let e₀ := max eP mSum
  let mw := max mwP mGeom
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  obtain ⟨C₂, hC₂, hDiff⟩ := prof_second
  refine ⟨m₀, e₀, mw, hmE.trans (le_max_left _ _), hmGeom.trans (le_max_right _ _),
    a_w, r, ha_w, hr, ?_⟩
  intro βlo βhi hlo hhi
  obtain ⟨Hm, hHm, hMixed⟩ := hHolder βlo βhi hlo hhi
  let C := signedSourceRemainderConstant L N ρ τ σ r γ Bv Bg Hm bP bQ (1 / 48) 3 c C₁ C₂
  have hC : 0 ≤ C := by dsimp only [C, signedSourceRemainderConstant]; positivity
  refine ⟨C, hC, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmE' : mE ≤ m' := (le_max_left _ _).trans hm'
  have hmP' : mP ≤ m' := ((le_max_left _ _).trans (le_max_right _ _)).trans hm'
  have hmH' : mH ≤ m' := ((le_max_right _ _).trans (le_max_right _ _)).trans hm'
  have hmwP : mwP ≤ S.mM := (le_max_left _ _).trans hmw
  have hmwG : mGeom ≤ S.mM := (le_max_right _ _).trans hmw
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
  obtain ⟨VP, hVP, _, _, _, hRateV, _, hProj⟩ :=
    hProjection S hSL hM hR hme heM hTor he hmP' ((le_max_left _ _).trans he₀) hmwP
      hRe hn hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨VH, hVH, _, _, _, _, hLocal⟩ :=
    hMixed S hSL hM hR hme heM hTor he hmH' hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [hVP.trans hV.symm] at hProj
  rw [hVH.trans hV.symm] at hLocal
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro d β hβlo hβhi
  obtain ⟨⟨hεS₀, hεS⟩, hSumS⟩ := hSum S hSL hRM₀
  have hεS' := hεS
  norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hεS'
  have hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ γ / 2 := by
    dsimp only [γ]; linarith only [hεS', hd₀]
  have hRatePS : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ / 2 := by
    dsimp only [σ, ρ]; linarith only [hεS', hd₀]
  have hτρ : τ ≤ ρ / 2 := by dsimp only [τ, ρ]; linarith only [hd₀]
  have hSumRate : rSum ≤ ρ / 2 := by dsimp only [rSum, ρ]; norm_num; linarith only [hd₀]
  have hSumRate' : rSum ≤ (ρ - γ) / 2 := by
    dsimp only [rSum, ρ, γ]; norm_num; linarith only [hd₀]
  have hρEq : ρ = rateP / 64 := by dsimp only [ρ, d₀]; ring
  have hCurv := retained_vector_global_curvature hM hR hme heM hD V
    (by norm_num : (0 : ℝ) ≤ 1 / 48) (fun q hq => (hElli q hq).2.2.2.2.2.2.2.2.1)
  have hResult := vector_dirichlet_remainder_signed_source_profile_uniform hG hM hR hme heM hD
    V hGroup d hM3 hML hRMS hn hFine (hlo.trans_le hβlo) (hβhi.trans hhi.le)
    hρ.le hτ.le hτρ hσ.le hr.le hγ hBv hBg hHm hbP hbQ
    (by norm_num : (0 : ℝ) ≤ 1 / 48) (by norm_num : (1 / 48 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 3) hc hC₁ hC₂ hγS hRatePS hLip hDiff hAd (hSumS _ hSumRate)
  dsimp only at hResult
  have h := hResult (by
    intro q hq
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    obtain ⟨⟨hεT₀, hεT⟩, hSumT⟩ := hSum T hSL (hRMloc q hq)
    obtain ⟨_, _, _, _, _, _, _, hσT, hRateT, hε₄, hδT, _, _, _, hγT, _, _, _, _⟩ :=
      walk_mixed_decay_conditions hd₀ hεS₀ hεT₀ hεS hεT
    have hRMT : 18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      have hR' : 18 * S.L ≤ S.L ^ (e - m') := by rw [← hSL] at hRe; omega
      have hp : 1 ≤ S.L ^ m' := Nat.one_le_pow _ _ S.Lpos
      change 18 * (S.L : ℝ) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      exact_mod_cast hR'.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hRateT' : rateP ≤ dsf1 T N := by
      simpa only [dsf1_congr (show S.L = T.L from rfl) N] using hRateV
    have hPos := dsf1_pos T N
    have hρT : ρ ≤ 7 / 8 * dsf1 T N := by rw [hρEq]; linarith only [hRateT', hPos]
    have hτT : τ ≤ 7 / 8 * dsf1 T N := hτρ.trans (by linarith only [hρT, hρ])
    have hTData := hElli q hq
    have hProjData := hProj q hq
    refine ⟨hRMT, hρT, hTData.1,
      clipped_mixed_holder_rate_mono hHm hτT ((hLocal q hq).2 true d β hβlo hβhi),
      ?_, hε₄, hδT, hγT, hSumT _ hSumRate, hSumT _ hSumRate', ?_, ?_, ?_, hTData.2.2.2.2.2.2.1⟩
    · change σ + _ ≤ τ
      have hc : Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤
          2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) := by linarith only [hεT₀]
      exact (add_le_add (le_refl σ) hc).trans hRateT
    · simpa only [hρEq] using hProjData.1
    · simpa only [hρEq] using hProjData.2.2.1
    · intro μ x hx hx' μ' ν' y _ hContains
      exact (hCurv μ μ' ν' x y hx hx' hContains).2 q hq)
  simpa only [hSL, C] using h.2

end WalkLocal
end CoreLean
