module

public import CoreLean.WalkVectorDirichletWideProjection
public import CoreLean.WalkVectorDirichletWideElliptic
public import CoreLean.WalkVectorDirichletMixedSummation
public import CoreLean.WalkVectorDirichletTransposedBound
public import CoreLean.WalkVectorDirichletProjectionTranspose
public import CoreLean.WalkVectorDirichletProjectionCommTranspose
public import CoreLean.WalkVectorDirichletEllipticGlobal

@[expose] public section

/-! Uniform transposed vector factors on wide Dirichlet domains. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  CompressedInverse BlockCalc SmallPlaquettes SFBox SmallFieldDecay
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
/-- Each retained transposed vector factor satisfies the uniform
inverse-large-block estimate for sources in one determining block. -/
theorem retained_vector_walk_transposed_factor
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w τ B : ℝ, 0 < a_w ∧ 0 < τ ∧ 0 ≤ B ∧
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
                (∀ μ x, V μ x ∈ G.complexified) ∧
                ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q)
                  (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) (m : ℝ),
                    0 ≤ m → (∀ i x, ‖J i x‖ ≤ m) →
                    (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
                    piF1 hG (S.ef ⁻¹' ΩD) J = J →
                    ∀ i x, ‖(piF1 hG (S.ef ⁻¹' ΩD) *
                        vectorDirichletFactorT hG hM hR hme heM hD V q) J i x‖ ≤
                      B / (S.L : ℝ) ^ S.mM *
                        Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  obtain ⟨mE, hmE, aE, Bv, Bg, haE, hBv, hBg, hElliptic⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  obtain ⟨mP, eP, mwP, _, _, aP, δ, bP, bQ, bG, haP, hδ, hbP, hbQ, hbG, hProjection⟩ :=
    retained_vector_walk_projection_of_boundary G hGc hG hconn L hL
  let ρ := δ / 64
  let γ := ρ / 8
  let τ := ρ / 16
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  obtain ⟨R₀, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hρ hτ
  obtain ⟨mGeom, hmGeom, _, _, hGeometry, _⟩ :=
    exists_vector_walk_size_thresholds L hL (b := 0) (c := 0) hρ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  obtain ⟨C₂, hC₂, hDiff⟩ := prof_second
  let l := (L : ℝ)
  have hl : 0 < l := zero_lt_one.trans hL'
  let k₁ := 776 * max C₁ 3 * l + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * l ^ 2
  let V₀ := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let E₀ := 4 * k₂ * l ^ 2 +
    ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (1 / 48) + 768 * N * (3 : ℝ) ^ 2 * l) * k₁ * l
  let K₁ := k₁ * l ^ 2 * (Real.exp γ / (γ / 2))
  let bE := (12 * k₁ * l * Real.exp (2 * ρ * (8 * l + 2)) +
    l ^ 2 * E₀ * Real.exp (2 * ρ * (16 * l + 4))) * V₀ * c * Real.exp (2 * ρ)
  let bI := c * l ^ 2 * (8 * Real.sqrt N * bP * Bv)
  let bO := c * l ^ 2 * (32 * Real.sqrt N * (bG * (8 * l ^ 3 / (2 * ρ))) * Bv)
  let bC := (V₀ * l ^ 2) * (c * l ^ 4 * (bQ * K₁ * Real.exp (4 * γ) * 4)) *
    c * Real.exp (2 * τ)
  let B := Real.sqrt N * (bE + 4 * bI + 4 * bO + bC)
  have hbE : 0 ≤ bE := by dsimp only [bE, E₀, k₁, k₂, V₀]; positivity
  have hbI : 0 ≤ bI := by dsimp only [bI]; positivity
  have hbO : 0 ≤ bO := by dsimp only [bO]; positivity
  have hbC : 0 ≤ bC := by dsimp only [bC, K₁, k₁, V₀]; positivity
  let m₀ := max mE mP
  let e₀ := max eP mSum
  let mw := max mwP mGeom
  let a_w := min aE aP
  refine ⟨m₀, e₀, mw, hmE.trans (le_max_left _ _), hmGeom.trans (le_max_right _ _),
    a_w, τ, B, lt_min haE haP, hτ, by dsimp only [B]; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmwG : mGeom ≤ S.mM := (le_max_right _ _).trans hmw
  have hM3 := hmGeom.trans hmwG
  obtain ⟨hML, hMout, _⟩ := hGeometry S hSL hmwG
  have hSizeE : mSum ≤ e := (le_max_right _ _).trans he₀
  have hSizeM : mSum ≤ S.mM := by omega
  have hPow (n : ℕ) (hn : mSum ≤ n) : R₀ ≤ (S.L : ℝ) ^ n := by
    rw [hSL]
    exact hmSum.le.trans (pow_le_pow_right₀ hL'.le hn)
  have hRM₀ : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (hPow _ hSizeM).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast S.one_le_R))
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hPow₁ : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hPow₁), hLr]
  have hFine : 1 < SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]
    have hPow := Nat.one_le_pow (S.mT + S.k) S.L S.Lpos
    omega
  obtain ⟨V, hV, hAgree, hGroup, hAd, hElli⟩ :=
    hElliptic S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hm') hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  obtain ⟨VP, hVP, _, _, _, hRateV, _, hProj⟩ :=
    hProjection S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hm')
      ((le_max_left _ _).trans he₀) ((le_max_left _ _).trans hmw)
      hRe hn hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_right _ _))
  rw [hVP.trans hV.symm] at hProj
  obtain ⟨⟨_, hεS⟩, hSumS⟩ := hSum S hSL hRM₀
  norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hεS
  have hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ γ / 2 := by
    dsimp only [γ]; linarith only [hεS, hρ]
  have hγS' : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ := by linarith only [hγS, hγ]
  have hεPS : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4 := by
    linarith only [hεS, hρ]
  have hSumRate : τ ≤ ρ / 4 := by dsimp only [τ]; linarith only [hρ]
  refine ⟨V, hV, hAgree, hGroup, ?_⟩
  intro q hq p J m hm hJ hSrc hRet
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let a := SequenceAverages.a0 S
  let M := (S.L : ℝ) ^ S.mM
  have hMpos : 0 < M := pow_pos hLr _
  have ha := SequenceAverages.a0_pos S
  have hTL : T.L = L := hSL
  have hTSize : R₀ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    change R₀ ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
    rw [← pow_add, show e - m' + m' = e by omega, Nat.cast_pow]
    exact hPow _ hSizeE
  obtain ⟨⟨hεT₀, hεT⟩, hSumT⟩ := hSum T hTL hTSize
  norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hεT
  have hεPT : 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8 := by
    linarith only [hεT, hρ]
  let r := ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))
  have hr₁ : τ ≤ r := by dsimp only [τ, r]; linarith only [hεPT, hρ]
  have hr₂ : r ≤ ρ := by dsimp only [r]; linarith only [hεT₀]
  have hr₀ : 0 ≤ r := hτ.le.trans hr₁
  have hRMT : 18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hR' : 18 * S.L ≤ S.L ^ (e - m') := by rw [← hSL] at hRe; omega
    change 18 * (S.L : ℝ) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
    exact_mod_cast hR'.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRateT : δ ≤ dsf1 T N := by
    simpa only [dsf1_congr (show S.L = T.L from rfl) N] using hRateV
  have hρT : ρ ≤ 7 / 8 * dsf1 T N := by dsimp only [ρ]; linarith only [hRateT, dsf1_pos T N]
  obtain ⟨hKernel, _, _, hα, hα', hω, hQat, ⟨X, g, hWide, hX, hg, hAgreeX⟩, _⟩ := hElli q hq
  obtain ⟨_, hPI, hPQ, hGlobal, _, _, _⟩ := hProj q hq
  have hCoeffI : ((a ^ 2)⁻¹ * bP) / M = (a ^ 2)⁻¹ * (bP / M) := by ring
  rw [hCoeffI] at hPI
  have hI := vector_transposed_projection_difference_of_BB hM hR hme heM hD hG V hM3 q hq
    (inF hM hR (q := q)) hBv (div_nonneg hbP hMpos.le) hρ.le hεPS (hSumS _ hSumRate) hρT hKernel hPI
  have hEqI : c * (S.L : ℝ) ^ 2 * (8 * Real.sqrt N * (bP / M) * Bv) = bI / M := by
    rw [hSL]; dsimp only [bI, l]; ring
  rw [hEqI] at hI
  have hPext κ ν := BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
    (fun y _ => mul_nonneg hbG (zpow_pos (aB_pos S y) _).le)
    (by dsimp only [ρ]; linarith only [hδ] : 2 * ρ ≤ δ / 16) (hGlobal κ ν)
  have hO := vector_transposed_projection_exterior_bound hM hR hme heM hD hG V hM3 q hq hMout
    hBv hbG (show 0 < 2 * ρ by positivity)
    (by linarith only [hεPS]) (fun y => hSumS _ (by linarith only [hSumRate]) y)
    (by simpa only [show (2 * ρ) / 2 = ρ by ring] using hρT)
    hKernel hPext
  have hEqO : c * (S.L : ℝ) ^ 2 *
      (32 * Real.sqrt N * (bG * (8 * (S.L : ℝ) ^ 3 / (2 * ρ))) * Bv) = bO := by
    simp only [bO, l, hSL]
  rw [hEqO] at hO
  have hτ' : τ ≤ ρ / 2 := by dsimp only [τ]; linarith only [hρ]
  have hNrm (f : Form1 N (SequenceAverages.N0 S)) (y : Bp S) : 0 ≤ nrmB1 S f y :=
    Finset.sum_nonneg fun _ _ => nrmB_nonneg _ _
  have hI' := BB_rate_mono (dB_nonneg S) hNrm
    (fun y _ => mul_nonneg (div_nonneg hbI hMpos.le) (zpow_pos (aB_pos S y) _).le) hτ' hI
  have hO' := BB_rate_mono (dB_nonneg S) hNrm
    (fun y _ => mul_nonneg (div_nonneg hbO hMpos.le) (zpow_pos (aB_pos S y) _).le)
    (show τ ≤ 2 * ρ / 4 by linarith only [hτ']) hO
  have hEll := vector_dirichlet_transposed_elliptic_bound hG hM hR hD q hq hme heM
    (show 2 ≤ S.mM by omega) hML hRMS hn hFine V J hBv hBg hρ.le hc hm
    (by norm_num : (0 : ℝ) ≤ 3) hJ hAd hC₁ hLip hC₂ hDiff hα hα' (by simpa only [hTL, hSL] using hω)
    X g hg hRMT hr₀ hρT hKernel hWide hX hAgreeX hQat (hSumT r hr₁) p hSrc
  have hComm := vector_dirichlet_transposed_projection_commutator_inner hG hM hR hme heM hD q hq V J
    hBv hBg (show 0 ≤ (a ^ 2)⁻¹ * bQ by positivity) hm hJ hρ.le hγ.le
    (by dsimp only [γ]; linarith only [hρ]) hc hC₁ hLip hγS'
    hρT hKernel hεPT (hSumT τ le_rfl) hPQ p
  refine projected_vector_dirichlet_transposed_factor_bound hG hM hR hme heM hD V hGroup
    q hq hMout J p hm hJ hSrc hRet (δ := τ) hbE hbI hbO hbC ?_ ?_ hI' hO'
  · intro i x
    refine (hEll i x).trans ?_
    let ℓ := (S.L : ℝ)
    let k₁S := 776 * max C₁ 3 * ℓ + 3
    let k₂S := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * ℓ ^ 2
    let w := 10 * (18 * ℓ ^ 2 * (20 * ℓ ^ (S.mM + 3) * α₀ + ℓ ^ 2 * α₁)) * ℓ
    have hw : w ≤ 1 / 48 := hω
    let W (ω : ℝ) := 4 * k₂S * ℓ ^ 2 +
      ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * ω + 768 * N * (3 : ℝ) ^ 2 * ℓ) * k₁S * ℓ
    let F (r ω : ℝ) := 12 * k₁S * ℓ * Real.exp (2 * ρ * (8 * ℓ + 2)) +
      ℓ ^ 2 * W ω * Real.exp (2 * r * (16 * ℓ + 4))
    let E (s : ℝ) := Real.exp (-(s * S.dF (bc S.toDomSeq x) p.1))
    have hℓ : 0 < ℓ := hLr
    have hk : 0 ≤ k₁S := by dsimp only [k₁S]; positivity
    have hW : W w ≤ W (1 / 48) := by
      dsimp only [W]
      gcongr
    have hExp : Real.exp (2 * r * (16 * ℓ + 4)) ≤ Real.exp (2 * ρ * (16 * ℓ + 4)) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr₂ (by norm_num)) (by positivity))
    have hF : F r w ≤ F ρ (1 / 48) := by
      dsimp only [F]
      refine add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hW (sq_nonneg _)) hExp
        (Real.exp_pos _).le ?_)
      dsimp only [W, k₂S]
      positivity
    have hV₀ : 0 ≤ V₀ := by dsimp only [V₀]; positivity
    have hUpper : 0 ≤ F ρ (1 / 48) / M * V₀ * c := by
      dsimp only [F, W, k₂S]
      positivity
    have hAmp := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hF hMpos.le) hV₀) hc)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr₂ (by norm_num : (0 : ℝ) ≤ 2)))
      (Real.exp_pos _).le hUpper
    have he : E r ≤ E τ := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hr₁ (S.dF_nonneg _ _)))
    have hFE : F ρ (1 / 48) * V₀ * c * Real.exp (2 * ρ) = bE := by
      dsimp only [F, W, bE, E₀, k₁, k₂, k₁S, k₂S, ℓ, l]
      rw [hSL]
    calc
      _ = (F r w / M * V₀ * c * Real.exp (2 * r)) * E r * m := by
        dsimp only [F, W, V₀, k₁S, k₂S, w, ℓ, E, r, M]
        ring
      _ ≤ (F ρ (1 / 48) / M * V₀ * c * Real.exp (2 * ρ)) * E τ * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul hAmp he (Real.exp_pos _).le
          (mul_nonneg hUpper (Real.exp_pos _).le)) hm
      _ = (F ρ (1 / 48) * V₀ * c * Real.exp (2 * ρ)) / M * E τ * m := by ring
      _ = _ := by rw [hFE]
  · intro hp i x
    refine (hComm hp hSrc i x).trans ?_
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let K₀ := k₁ * l ^ 2 * (Real.exp γ / (γ - ε))
    have hKC : K₀ ≤ K₁ := by
      dsimp only [K₀, K₁]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Real.exp_pos γ).le (by positivity) (by
          dsimp only [ε]; linarith only [hγS])) (by dsimp only [k₁]; positivity)
    have hCancel : a ^ 2 * (a ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ha.ne')
    have haT : SequenceAverages.a0 T = a := a0_cubeT hM hR _ hme heM
    have hLen : (T.L : ℝ) = l := by
      dsimp only [l]
      exact_mod_cast hTL
    have hLs : (S.L : ℝ) = l := by
      dsimp only [l]
      exact_mod_cast hSL
    have hkEq : (776 * max C₁ 3 * (S.L : ℝ) + 3) * (S.L : ℝ) ^ 2 / M *
        (Real.exp γ / (γ - ε)) = K₀ / M := by
      rw [hLs]
      dsimp only [K₀, k₁]
      ring
    let e := Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1))
    calc
      _ = (V₀ * l ^ 2) * (c * l ^ 4 * (bQ * (K₀ / M) * Real.exp (4 * γ) * (4 * m))) *
          c * (Real.exp (2 * τ) * e) := by
        rw [haT, hkEq, hLen]
        calc
          _ = (a ^ 2 * (a ^ 2)⁻¹) * ((V₀ * l ^ 2) *
              (c * l ^ 4 * (bQ * (K₀ / M) * Real.exp (4 * γ) * (4 * m))) *
              c * (Real.exp (2 * τ) * e)) := by dsimp only [V₀, τ, e]; ring
          _ = _ := by rw [hCancel, one_mul]
      _ ≤ (V₀ * l ^ 2) * (c * l ^ 4 * (bQ * (K₁ / M) * Real.exp (4 * γ) * (4 * m))) *
          c * (Real.exp (2 * τ) * e) := by
        gcongr
        all_goals exact div_le_div_of_nonneg_right hKC hMpos.le
      _ = _ := by dsimp only [bC, e]; ring

end CoreLean.WalkLocal
