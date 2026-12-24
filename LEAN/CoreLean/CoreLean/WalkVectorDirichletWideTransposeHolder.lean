module

public import CoreLean.WalkVectorDirichletWideProjection
public import CoreLean.WalkVectorDirichletWideElliptic
public import CoreLean.WalkVectorDirichletWideOneSidedHolder
public import CoreLean.WalkVectorDirichletMixedSummation
public import CoreLean.WalkVectorDirichletHolderRemainderConcrete

@[expose] public section

/-! The transposed Hölder row under wide-field regularity. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SmallFieldDecay SFBox
  SequenceOperators CompressedInverse BlockCalc Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem clipped_signed_source_holder_rate_mono {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {d : Bool} {β ρ σ C : ℝ}
    (hC : 0 ≤ C) (hRate : σ ≤ ρ) (h : ClippedVectorSignedSourceHolderKernel T U P d β ρ C) :
    ClippedVectorSignedSourceHolderKernel T U P d β σ C := by
  intro y p hy i ν J m hm hJ hJm ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  have hSpacing := mul_nonneg (SequenceAverages.a0_pos T).le (aB_pos T y).le
  have hExp : Real.exp (-(ρ * T.dF y.1 p.1)) ≤ Real.exp (-(σ * T.dF y.1 p.1)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hRate (T.dF_nonneg _ _)))
  exact (h y p hy i ν J m hm hJ hJm ζ Z₀ Zβ F hZ₀ hZβ hζ hF).trans
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp
      (mul_nonneg (mul_nonneg hC (add_nonneg hZ₀ hZβ)) hSpacing)) hm) le_rfl)

set_option linter.constructorNameAsVariable false in
/-- Wide-field regularity gives the transposed remainder cutoff row
at each positive output scale, with uniform constants on a compact
interior exponent interval. -/
theorem retained_vector_walk_transposed_remainder_holder
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w η : ℝ, 0 < a_w ∧ 0 < η ∧
      ∀ βlo βhi : ℝ, 0 < βlo → βhi < 1 → ∃ B₀ Bβ : ℝ, 0 ≤ B₀ ∧ 0 ≤ Bβ ∧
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
                let Rt : Op := ∑ q, P * vectorDirichletFactorT hG hM hR hme heM hD V q * P
                ∀ (β : ℝ), βlo ≤ β → β ≤ βhi → ∀ (y p : Bp S), 1 ≤ S.toDomSeq.sc y.1 →
                  ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) (Z₀ Zβ : ℝ),
                    0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
                  ∀ (J : Forms) (m : ℝ), 0 ≤ m →
                    (∀ i x, ‖J i x‖ ≤ m) → (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
                  ∀ i : Fin 4, holderNorm S.L (S.toDomSeq.sc y.1) V β
                    (fun (_ : Unit) x => (ζ x : ℂ) • Rt J i x) ≤
                    ((B₀ * Z₀ + Bβ * Zβ) / (S.L : ℝ) ^ S.mM) * Real.exp (-(η * dB S y p)) * m := by
  classical
  obtain ⟨mP, eP, mwP, hmP, hmwP, aP, δ, bP, bQ, bG, haP, hδ, hbP, hbQ, hbG, hProjection⟩ :=
    retained_vector_walk_projection_of_boundary G hGc hG hconn L hL
  obtain ⟨mE, _, aE, Bv, Bg, haE, hBv, hBg, hElliptic⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  obtain ⟨mO, _, aO, haO, hOne⟩ :=
    retained_vector_walk_one_sided_holder_uniform_of_boundary G hGc hG hconn L hL
  let ρ := δ / 64
  let γ := ρ / 8
  let η := ρ / 16
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hηρ : η = ρ / 16 := rfl
  obtain ⟨R₀, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hη hη
  obtain ⟨mGeom, hmGeom, _, _, hGeometry, _⟩ :=
    exists_vector_walk_size_thresholds L hL (b := 0) (c := 0) hρ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  obtain ⟨C₂, hC₂, hDiff⟩ := prof_second
  let m₀ := max mP (max mE mO)
  let e₀ := max eP mSum
  let mw := max mwP (max mGeom mSum)
  let aw := min aP (min aE aO)
  refine ⟨m₀, e₀, mw, hmP.trans (le_max_left _ _), hmwP.trans (le_max_left _ _),
    aw, η, lt_min haP (lt_min haE haO), hη, ?_⟩
  intro βlo βhi hlo hhi
  obtain ⟨Bₛ, hBₛ, hOneSide⟩ := hOne βlo βhi hlo hhi
  let K (Z₀ Zβ : ℝ) := vectorTransposedRemainderHolderCoefficient L N ρ η γ C₁ C₂
    Bv Bg Bₛ 2 Z₀ Zβ c c 3 bP bG bQ
  have hK (z0 zβ : ℝ) (hz0 : 0 ≤ z0) (hzβ : 0 ≤ zβ) : 0 ≤ K z0 zβ := by
    dsimp only [K, vectorTransposedRemainderHolderCoefficient, vectorValueHolderFactorConstant]
    positivity
  have hLinear (z0 zβ : ℝ) : K z0 zβ = K 1 0 * z0 + K 0 1 * zβ := by
    dsimp only [K, vectorTransposedRemainderHolderCoefficient, vectorValueHolderFactorConstant]
    ring
  refine ⟨K 1 0, K 0 1, hK _ _ zero_le_one le_rfl, hK _ _ le_rfl zero_le_one, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmw' : max mGeom mSum ≤ S.mM := (le_max_right _ _).trans hmw
  have hM3 := hmGeom.trans ((le_max_left _ _).trans hmw')
  obtain ⟨hML, hMout, _⟩ := hGeometry S hSL ((le_max_left _ _).trans hmw')
  obtain ⟨V, hV, hAgree, hGroup, hAd, hEl⟩ :=
    hElliptic S hSL hM hR hme heM hTor he ((le_max_left _ _).trans ((le_max_right _ _).trans hm'))
      hRe hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨VP, hVP, _, _, _, hδV, _, hProj⟩ :=
    hProjection S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hm') ((le_max_left _ _).trans he₀)
      ((le_max_left _ _).trans hmw) hRe hn hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans (min_le_left _ _))
  obtain ⟨VO, hVO, _, _, _, hTrans, hLocal⟩ :=
    hOneSide S hSL hM hR hme heM hTor he ((le_max_right _ _).trans ((le_max_right _ _).trans hm'))
      hRe hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [hVP.trans hV.symm] at hProj
  rw [hVO.trans hV.symm] at hTrans hLocal
  let Fine := Site (SequenceAverages.N0 S)
  let Forms := Form1 N (SequenceAverages.N0 S)
  let Op := Module.End ℂ Forms
  let D : Set Fine := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Rt : Op := ∑ q, P * vectorDirichletFactorT hG hM hR hme heM hD V q * P
  let M := (S.L : ℝ) ^ S.mM
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hLr : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hMpos : 0 < M := pow_pos hLr _
  have hPow (n : ℕ) (hn : n ≤ S.mM) : (L : ℝ) ^ n ≤ M := by
    dsimp only [M]
    rw [hSL]
    exact pow_le_pow_right₀ hL'.le hn
  have hSize : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hmSum.le.trans ((hPow _ ((le_max_right _ _).trans hmw')).trans
      (le_mul_of_one_le_left hMpos.le (by exact_mod_cast S.one_le_R)))
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hM₁ : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hM₁), hLr]
  have hFine : 1 < SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]
    have hPow := Nat.one_le_pow (S.mT + S.k) S.L S.Lpos
    omega
  obtain ⟨⟨_, hε⟩, hSumS⟩ := hSum S hSL hSize
  norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hε
  have hγS : ε ≤ γ / 2 := by dsimp only [γ, ε]; linarith only [hε, hηρ, hρ]
  have hRate : η ≤ (ρ - 2 * ε) / 2 := by dsimp only [ε]; linarith only [hε, hηρ, hρ]
  have hGlobalRate : 2 * ρ ≤ δ / 16 := by dsimp only [ρ]; linarith only [hδ]
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro β hβlo hβhi y p hy ζ Z₀ Zβ hZ₀ hZβ hζ J m hm hJ hSrc i
  by_cases hEmpty : D = ∅
  · have hP : P = 0 := LinearMap.ext fun f => by
      funext j x
      change (bondsOf D j).indicator (fun z => piProj hG (f j z)) x = 0
      simp [hEmpty, bondsOf]
    have hRt : Rt = 0 := by simp [Rt, hP]
    have hv : Rt J = 0 := by rw [hRt]; exact LinearMap.zero_apply J
    have hZero (x : Fine) : Rt J i x = 0 := by rw [hv]; rfl
    refine (holderNorm_le_iff (show (0 : ℝ) ≤ 0 by norm_num)).2 ?_ |>.trans ?_
    · intro _ x x' path hne hd hp
      change _ * ‖Ad (V.hol path) ((ζ x' : ℂ) • Rt J i x') - (ζ x : ℂ) • Rt J i x‖ ≤ _
      rw [hZero x, hZero x']
      simp [Ad]
    · have hC : 0 ≤ K 1 0 * Z₀ + K 0 1 * Zβ := by rw [← hLinear]; exact hK _ _ hZ₀ hZβ
      exact mul_nonneg (mul_nonneg (div_nonneg hC hMpos.le) (Real.exp_pos _).le) hm
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
  have hExists : ∃ q, hWDir S hM hR hD q z ≠ 0 := by
    by_contra h
    push Not at h
    have hh := hWDir_sum S hM hR hD hz
    simp [h] at hh
  obtain ⟨q₀, hq₀⟩ := hExists
  have hq₀D : (toDomainsDirichlet S hM hR hD).InD q₀ := by
    by_contra h
    exact hq₀ (by simp [hWDir, Domains.hpu, h])
  obtain ⟨_, _, _, hα, hα', hω, _, _, _⟩ := hEl q₀ hq₀D
  have hGlobal κ ν := BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
    (fun y _ => mul_nonneg hbG (zpow_pos (aB_pos S y) _).le) hGlobalRate
    ((hProj q₀ hq₀D).2.2.2.1 κ ν)
  have hResult := vector_dirichlet_transposed_remainder_holder hG hM hR hme heM hD
    V hGroup hAd hM3 hML hMout hRMS hn hFine hW
    (hlo.trans_le hβlo) (hβhi.trans hhi.le) hρ hη.le (by linarith only [hηρ, hρ])
    hγ (by dsimp only [γ]; linarith only [hρ]) hγS hα hα' hω
    hC₁ hC₂ hBv hBg hBₛ (by norm_num : (1 : ℝ) ≤ 2) hZ₀ hZβ hc hc
    (by norm_num : (0 : ℝ) ≤ 3) hbP hbG hbQ hLip hDiff y hy (hTrans y)
    hRate (hSumS _ hRate y) ζ hζ hGlobal
  have h := hResult (by
    intro q _ hq
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hTSize : R₀ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      change R₀ ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      rw [← pow_add, show e - m' + m' = e by omega, Nat.cast_pow, hSL]
      exact hmSum.le.trans (pow_le_pow_right₀ hL'.le ((le_max_right _ _).trans he₀))
    have hRMT : 18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      have hR' : 18 * S.L ≤ S.L ^ (e - m') := by rw [← hSL] at hRe; omega
      change 18 * (S.L : ℝ) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
      exact_mod_cast hR'.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
    obtain ⟨⟨_, hLoss⟩, hSumT⟩ := hSum T hSL hTSize
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hLoss
    have hLoss' : 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8 := by
      linarith only [hLoss, hηρ, hρ]
    have hδT : δ ≤ dsf1 T N := by
      simpa only [dsf1_congr (show S.L = T.L from rfl) N] using hδV
    have hρT : ρ ≤ 7 / 8 * dsf1 T N := by
      dsimp only [ρ]
      linarith only [hδT, dsf1_pos T N]
    obtain ⟨hK, _, _, _, _, _, hQat, ⟨X, g, hWide, hReg, hg, hAgreeX⟩, _⟩ := hEl q hq
    obtain ⟨_, _, hQ, _, _, _, hRaw⟩ := hProj q hq
    exact ⟨hRMT, hρT, hK, clipped_signed_source_holder_rate_mono hBₛ
      (by linarith only [hηρ, hρ, hρT]) ((hLocal q hq).2 false β hβlo hβhi).2,
      hLoss', by linarith only [hLoss', hηρ, hρ], hSumT _ (le_of_eq hηρ), hSumT _ le_rfl,
      hQ, fun κ ν => by simpa only [ρ, show δ / 16 / 4 = δ / 64 by ring] using (hRaw κ ν).2.1,
      hWide, hQat, ⟨X, g, hReg, hg, hAgreeX⟩⟩) p J m hm hJ hSrc i
  have hEq : vectorTransposedRemainderHolderCoefficient S.L N ρ η γ C₁ C₂ Bv Bg Bₛ
      2 Z₀ Zβ c c 3 bP bG bQ = K 1 0 * Z₀ + K 0 1 * Zβ := by
    rw [hSL]
    exact hLinear Z₀ Zβ
  simpa only [hEq] using h

end CoreLean.WalkLocal
