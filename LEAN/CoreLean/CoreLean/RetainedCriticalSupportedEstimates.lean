module

public import CoreLean.RetainedCriticalSupportedReconstruction
public import CoreLean.RetainedLandauGaugeSecondOrder

@[expose] public section

/-! The physical current and second differences on the continued support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedGauge BlockFormDirichlet WalkLocal SFBounds Set LatticePaths BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- A physically critical move has the continued plaquette and current bounds.
The active stars use the supported current estimate and the other stars are at scale zero. -/
theorem retained_critical_supported_moved_base_bounds (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (S : SeqDom), S.L = L → 4*S.L ≤ S.R*S.L^S.mM →
      ∀ (W Z : Set Fine[S]), SupportCollar S W → W ⊆ Z →
      ∀ (U : Cfg[S]) (A : Forms[S]) (α ρ : ℝ),
        LatticeKappa.IsGField G U → (∀ i x, A i x ∈ G.lie) → 0 ≤ α → 0 ≤ ρ →
        landauFieldNorm U (fun _ => 1) A ≤ ρ →
        (∀ j ≤ S.k, PlaqBoundHS U (Z ∩ S.toDomSeq.Ω j) (α*(a0 S / sp S.L S.k j)^2)) →
        Real.sqrt N*α ≤ 1/512 → (S.L : ℝ)^2*ρ ≤ 1/512 →
        let β := Real.sqrt N*α+10*((S.L : ℝ)^2*ρ)
        let V := AverageHolo.moveC U (aC S • A)
        β ≤ c → SupportedCriticalField S hG W (restrictSupport S W V) →
        RetainedBaseFieldBounds hG Z V (C*β) := by
  obtain ⟨c,CJ,hc,_,hCJ,hCurr⟩ := retained_critical_current hG hGc L hL
  let C := 1 + CJ + 6*N
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hCJ,Nat.cast_nonneg (α := ℝ) N]
  refine ⟨c,C,hc,hC,?_⟩
  intro S hSL hRM W Z hW hWZ U A α ρ hU hA hα hρ hAn hP hαs hρs β V hβc hCrit
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hV : LatticeKappa.IsGField G V := fun i x => G.carrier.mul_mem
    (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hA i x) (a0 S))) (hU i x)
  have hReg : RegCovFieldOn S Set.univ U (retainedPairDiscRelative S A 1) ρ := by
    simpa only [retainedPairDiscRelative,one_smul] using reg_cov_field_of_landau_norm S U A hAn
  have hPla (j : ℕ) (hj : j ≤ S.k) :
      PlaqBoundHS V (Z ∩ S.toDomSeq.Ω j) (β*(a0 S / sp S.L S.k j)^2) := by
    intro i k x hx
    by_cases hik : i = k
    · subst k
      simpa only [plaq_self,Units.val_one,sub_self,SupportCont.hs_zero] using
        mul_nonneg hβ (sq_nonneg (a0 S / sp S.L S.k j))
    have hPS (l : ℕ) (hl : l ≤ S.k) :
        PlaqBoundHS U (S.toDomSeq.Ω l ∩ Z) (α*(a0 S / sp S.L S.k l)^2) := by
      rw [Set.inter_comm]
      exact hP l hl
    have hB := (retained_pair_disc_plaquettes_on U hU A 1 Z hρ hα hReg hPS hαs hρs j hj).1
    have he : retainedPairDiscField S U A 1 = V := by
      unfold retainedPairDiscField retainedPairDiscRelative
      rw [one_smul]
    rw [he] at hB
    have hx' : PlaqIn (S.toDomSeq.Ω j ∩ Z) i k x := by rwa [Set.inter_comm]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hB i k x hik hx')
  let V_W := supportedConfigValue S W (restrictSupport S W V)
  have hPW (j : ℕ) (hj : j ≤ S.k) :
      PlaqBoundHS V_W (W ∩ S.toDomSeq.Ω j) (β*(a0 S / sp S.L S.k j)^2) := by
    intro μ ν x hx
    have hxW : PlaqIn W μ ν x := ⟨hx.1.1,hx.2.1.1,hx.2.2.1.1,hx.2.2.2.1⟩
    have hEq := support_plaq_local S V_W V μ ν x fun b hb =>
      support_config_value_on S W V b.1 b.2 ((supportPlaquetteLinks_inside S W μ ν x).mpr hxW hb)
    rw [hEq]
    exact hPla j hj μ ν x ⟨⟨hWZ hx.1.1,hx.1.2⟩,⟨hWZ hx.2.1.1,hx.2.1.2⟩,
      ⟨hWZ hx.2.2.1.1,hx.2.2.1.2⟩,⟨hWZ hx.2.2.2.1,hx.2.2.2.2⟩⟩
  have hRM₂ : 2*S.L ≤ S.R*S.L^S.mM := by omega
  have hI : ∀ μ x, x ∈ bondsOf W μ → V_W μ x ∈ G.carrier := by
    intro μ x hx
    rw [show V_W μ x = V μ x from support_config_value_on S W V μ x hx]
    exact hV μ x
  have hJC := hCurr S hSL hRM W V_W (support_chart_test_support S hW hRM₂ V_W)
    hI hβ hβc hPW hCrit
  have hCj : CJ ≤ C := by dsimp only [C]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hCn : (6 : ℝ)*N ≤ C := by dsimp only [C]; linarith only [hCJ]
  intro j hj
  let a := sp S.L S.k j
  refine ⟨?_,?_⟩
  · intro i k x hx
    exact (hPla j hj i k x hx).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hβ hC) (sq_nonneg _))
  intro i x hx hx' hSix
  change ‖current (aC S) hG V i x‖ ≤ C*β/a^3
  by_cases hActive : (i,x) ∈ supportInteriorBonds S
  · have hStar := support_active_current_inside S hW i x hActive
    obtain ⟨ν,hν⟩ := exists_ne i
    have hBond : x ∈ bondsOf (W ∩ S.toDomSeq.Ω j) i :=
      ⟨⟨(hStar ν hν).1.1,hx.2⟩,⟨(hStar ν hν).1.2.2.1,hx'.2⟩⟩
    have h := hJC j hj i x hBond
    change ‖supportCurrent S hG W (supportedConfigValue S W (restrictSupport S W V)) i x‖ ≤ _ at h
    rw [supportedConfigValue_restrictSupport,currentSupportExtension_current,
      supportCurrent_eq_at_star S hG W V i x hStar] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCj hβ)
      (pow_nonneg (Lattices.sp_pos S.Lpos j).le 3))
  · have hj₀ : j = 0 := by
      by_contra h
      exact hActive (Or.inl (S.toDomSeq.Ω_anti (Nat.one_le_iff_ne_zero.mpr h) hx.2))
    subst j
    have hη : sp S.L S.k 0 = a0 S := by simp only [sp,a0,pow_zero,one_mul]
    have hU' : V.IsGaugeField := fun i x => G.unitary _ (hV i x)
    have hP₀ : SupportCont.Six (fun ν μ y => hs ((plaq V ν μ y : Mat)-1) ≤ β) i x := by
      intro ν hν
      have hOn (y : Fine[S]) (hy : PlaqIn Z ν i y) : PlaqIn (Z ∩ S.toDomSeq.Ω 0) ν i y := by
        rw [S.toDomSeq.Ω_zero,Set.inter_univ]
        exact hy
      have h := hPla 0 (Nat.zero_le _) ν i x (hOn x (hSix ν hν).1)
      have h' := hPla 0 (Nat.zero_le _) ν i (x-unit _ ν) (hOn _ (hSix ν hν).2)
      rw [hη,div_self (a0_pos S).ne',one_pow,mul_one] at h h'
      exact ⟨h,h'⟩
    have hh := SupportCont.opNorm_current_le (aC S) hG V i x
      (fun ν _ => G.unitary _ (hV ν (x-unit _ ν)))
      (fun ν _ => ⟨plaq_mem_unitary hU' ν i x,plaq_mem_unitary hU' ν i (x-unit _ ν)⟩) hP₀
    have hNorm : ‖aC S‖ = a0 S :=
      by simp only [aC,Complex.norm_real,Real.norm_of_nonneg (a0_pos S).le]
    rw [hNorm] at hh
    rw [show a = a0 S from hη]
    exact hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCn hβ)
      (pow_nonneg (a0_pos S).le 3))

private theorem supported_third_value_le {S : SeqDom} (hG : G.LieInput) (W : Set Fine[S])
    (X : Forms[S]) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ μ x, x ∈ W → vectorBlockSpacing S x^3*‖X μ x‖ ≤ B) :
    landauValueNorm (fun _ => 1) (-3) (piF1 hG W X) ≤ Real.sqrt N*B := by
  apply landauValueNorm_le
  intro μ x
  simp only [landauSiteWeight,one_mul,neg_neg,Real.rpow_ofNat]
  change vectorBlockSpacing S x^3 *
    ‖(bondsOf W μ).indicator (fun y => piProj hG (X μ y)) x‖ ≤ Real.sqrt N*B
  by_cases hx : x ∈ bondsOf W μ
  · rw [Set.indicator_of_mem hx]
    calc
      _ ≤ vectorBlockSpacing S x^3*(Real.sqrt N*‖X μ x‖) :=
        mul_le_mul_of_nonneg_left (WalkGSeries.norm_piProj_le hG _) (pow_nonneg (vectorBlockSpacing_pos S x).le _)
      _ = Real.sqrt N*(vectorBlockSpacing S x^3*‖X μ x‖) := by ring
      _ ≤ Real.sqrt N*B := mul_le_mul_of_nonneg_left (hX μ x hx.1) (Real.sqrt_nonneg _)
  · rw [Set.indicator_of_notMem hx,norm_zero,mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hB

/-- The actual supported Landau form has both projected second-difference
bounds from the stencil estimates of the two continued fields. -/
theorem retained_critical_supported_three_norms {S : SeqDom} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (ΩD : Set (Tor (ellT S.L S.mT))) (hWide : S.IsWide ΩD)
    (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hRM' : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    {m₁ R₁ : ℕ} (Z : Set Fine[S]) (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z)
    (U : Cfg[S]) (A : Forms[S]) {η ρ r B : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hSmall : η ≤ 1/(48*Real.sqrt N)) (hρs : ρ ≤ min 1 (1/(48*Real.sqrt N)))
    (hQuad : 4*(512*N : ℝ)*ρ ≤ 1)
    (hU : ∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier)
    (hBase : RetainedBaseFieldBounds hG Z U η) :
    let V := retainedBaseGaugeExtension Z U
    let V' := AverageHolo.moveC V (aC S • A)
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    (∀ μ x, A μ x ∈ G.lieC) → InLandauGauge S hG ΩD V A →
    RetainedGlobalGreenClaims hG ΩD V r B →
    RetainedBaseFieldBounds hG Z V' η →
    landauFieldNorm V (fun _ => 1) A ≤ ρ →
    landauFieldNorm V (fun _ => 1) A +
      landauValueNorm (fun _ => 1) (-3) (P (Ds2 (aC S) V (D1 (aC S) V A))) +
      landauValueNorm (fun _ => 1) (-3) (P (fun μ => Lap (aC S) V (A μ))) ≤
      ρ+2*Real.sqrt N*(aprioriRegionalCoefficient S.L N B 1*(η+ρ)) := by
  intro V V' P hA hGauge hGreen hMoved hAn
  let C := aprioriRegionalCoefficient S.L N B 1*(η+ρ)
  have hC : 0 ≤ C := by
    unfold C aprioriRegionalCoefficient
    positivity
  have hV : LatticeKappa.IsGField G V := retained_plaquette_extension_gauge S Z U hU
  have hVal (j : ℕ) (hj : j ≤ S.k) (μ : Fin 4) (x : Fine[S])
      (hx : S.ef x ∈ S.Ω j) : sp S.L S.k j*‖A μ x‖ ≤ ρ :=
    (mul_le_mul_of_nonneg_right (regional_spacing_le hj hx) (norm_nonneg _)).trans
      (gauge_field_norm_pointwise V A hAn μ x).1
  have hFirst : landauFieldNorm V (fun _ => 1) A ≤ 1*(η+ρ) := by
    rw [one_mul]
    exact hAn.trans (le_add_of_nonneg_left hη)
  have hAbs : 4*(512*N : ℝ)*(η+ρ)*ρ ≤ η+ρ := by
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (add_nonneg hη hρ) hQuad
  have hReg := gauge_apriori_regional_from_stencil hG hGc hconn hRM' hWide V A (S.ef ⁻¹' ΩD) hA
    hη hρ hρ (hρs.trans (min_le_left _ _)) hAbs hr zero_le_one hV hGauge hGreen hFirst (by
      intro μ x hx
      have H := plaquette_stencil_at_site_scale hG hGc hconn ΩD Z hZ hRM U V' A hη hρ
        (mul_nonneg zero_le_one (add_nonneg hη hρ)) hSmall (hρs.trans (min_le_right _ _))
        hU hBase hMoved hA μ x hx (fun _ _ _ => rfl) hVal hFirst
      exact ⟨H.1,H.2.2⟩)
  have hDv := supported_third_value_le hG (S.ef ⁻¹' ΩD) (Ds2 (aC S) V (D1 (aC S) V A)) hC (by
    intro μ x hx
    have h := (hReg (S.toDomSeq.sc x) (S.toDomSeq.sc_le x) μ x (S.ef_mem_sc x) hx).2.2.1
    simpa only [vectorBlockSpacing,sp,a0,mul_comm,C] using h)
  have hDv' := supported_third_value_le hG (S.ef ⁻¹' ΩD) (fun μ => Lap (aC S) V (A μ)) hC (by
    intro μ x hx
    have h := (hReg (S.toDomSeq.sc x) (S.toDomSeq.sc_le x) μ x (S.ef_mem_sc x) hx).2.2.2
    simpa only [vectorBlockSpacing,sp,a0,mul_comm,C] using h)
  dsimp only [C] at hDv hDv'
  linarith only [hAn,hDv,hDv']

end

end CoreLean.RetainedVariational
