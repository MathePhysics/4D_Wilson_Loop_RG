module

public import CoreLean.RetainedLandauDivergenceCanonicalBounds
public import CoreLean.RetainedLandauDivergenceSetup

@[expose] public section

/-! The divergence-form Landau proposition with the global weighted constants. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks
  PairConcrete CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- The positive-scale divergence conclusion at a fixed regularity cutoff. -/
def RetainedLandauDivergenceCanonicalAt {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (a : ℝ) : Prop :=
    ∀ {β r B₀ Bβ B'₀ B'β : ℝ},
      0 < β → β < 1 → 0 < r → 0 ≤ B₀ → 0 ≤ Bβ → 0 ≤ B'₀ →
    ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R → 2 ≤ S.mM →
      max (S.toContSeq.r1 (1 / 2) (r / 2)) (max (32 * r⁻¹ * Real.log L) ((L : ℝ)^2)) ≤
        ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    ∀ (X : Form1 N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X μ x ∈ G.lieC) →
    ∀ α₁ : ℝ, 0 ≤ α₁ → 32 * (L : ℝ) * α₁ ≤ 1 →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
      (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      RetainedPropagatorConclusion hG ΩD U X r β β B₀ Bβ B'₀ B'β →
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let D := S.ef ⁻¹' ΩD
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let EL := retainedHolderNeighbourConstant S r
    let Bg := retainedGlobalBoundConstant S r B₀
    let Bh := retainedGlobalMixedHolderConstant S r B₀ B'₀
    let Bph := retainedGlobalSourceHolderConstant S r B₀ Bβ
    let LR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    let Cψ := (1 + 4 * EL * Bg) * (5 + 6 * EL * Bg * 400 + 6 * Bph * 400)
    let CK := Θ * (Bg + Bh) * (30 + 80 * (L : ℝ)^2 * EL * Cψ + 2 * 400)
    (∀ j, 0 < j → j ≤ S.k → LatticePaths.PlaqBound V (S.toDomSeq.Ω j) ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2)) →
    ∀ (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
        (p : Form1 N (SequenceAverages.N0 S)) (γ : ℝ), 0 ≤ γ →
      (∀ μ ν x, K ν μ x = -K μ ν x) →
      (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
      landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ →
      landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ →
      landauValueNorm (fun _ => 1) (-3) p ≤ γ →
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    (∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
      ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG D A = A →
        landauFieldNorm V w (F (dirichletDeltaPi S hG d A)) ≤
          CK * γ * landauFieldNorm V w A) ∧
    (CK * γ ≤ 1 / 2 →
      IsUnit (ckern (piF1 hG D)
        (DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) - dirichletDeltaPi S hG d)) ∧
      (∀ f : Form1 N (SequenceAverages.N0 S),
        HasSum (fun n : ℕ => ((F * dirichletDeltaPi S hG d)^n) (F f))
          (dirichletGpi S hG d f)) ∧
      (∀ f : Form1 N (SequenceAverages.N0 S),
        AnalyticAt ℂ (fun q : Form2 N (SequenceAverages.N0 S) ×
          Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          dirichletGpi S hG {d with J := landauDivergenceCurrent V q.1 q.2.1 q.2.2} f) (K, ψ, p)) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
        ∀ f : Form1 N (SequenceAverages.N0 S),
          landauFieldNorm V w (dirichletGpi S hG d f) ≤ 2 * Bg * landauValueNorm w (-3) f) ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
      ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG D A = A →
      let lam := dirichletGaugeFunction S hG d A
      let Ks := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (lam x)
      let m := mTilde (aC S) V K ψ p J lam
      landauLocalHolderNorm V w β (-2) Ks ≤ 10 * Θ * γ * landauFieldNorm V w A ∧
      landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => landauDivergencePsi hG d K ψ p A) ≤
        Cψ * Θ * γ * landauFieldNorm V w A ∧
      landauValueNorm w (-3) m ≤ 3 * 400 * Θ * γ * landauFieldNorm V w A
-- Assemble all three clauses with the coefficients of the global weighted estimates.
/-- The retained divergence-form Landau proposition with the very same
coefficients as the global Green and Hölder estimates. -/
theorem retained_landau_divergence_with_global_constants_positive_uniform {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ RetainedLandauDivergenceCanonicalAt hG L a := by
  obtain ⟨a, ha, hSetup⟩ := retained_landau_divergence_setup_of_wide_regular G hG hGc hconn hL
  refine ⟨a, ha, ?_⟩
  intro β r B₀ Bβ B'₀ B'β hβ hβ₁ hr hB₀ hBβ hB'₀
    S hSL hR hM hRM ΩD hWide U α₀ hα₀ hU hRegU X hX α₁ hα₁ hαs hRegX
    hSmall hProp V D F EL Bg Bh Bph LR Θ Cψ CK hPlaq K ψ p γ hγ hAnti hKLie hψLie hpLie
    hK hψ hp J d
  subst L
  let Forms := Form1 N (SequenceAverages.N0 S)
  let Scalars := Form0 N (SequenceAverages.N0 S)
  let Y := truncD S D X
  let RM := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let c := S.toContSeq.c1 (1 / 2) (r / 2)
  let Z := 2 ^ 15 * (S.L : ℝ)^2
  let Bg₀ := (S.L : ℝ)^(4 : ℝ) * B₀ * c
  let Bph₀ := ((48 + 288 * (S.L : ℝ)) * ((S.L : ℝ)^2 * Real.exp ((r / 8) * (16 * S.L))) *
      ((S.L : ℝ)^(4 : ℝ) * Bβ * (1 + Z) * c)) / 4
  let LR₀ := 8 * EL * (1 + Bg₀)
  let Θ₀ := EL^3 * (1 + Bg₀) * (1 + LR₀)
  let Cψ₀ := (1 + 4 * EL * Bg₀) * (5 + 6 * EL * Bg₀ * 400 + 6 * Bph₀ * 400)
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hEL : 1 ≤ EL := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL₁)
    (Real.one_le_exp (by positivity))
  have hEL₀ : 0 ≤ EL := zero_le_one.trans hEL
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hBg₀ : 0 ≤ Bg₀ := by dsimp only [Bg₀]; positivity
  have hBph₀ : 0 ≤ Bph₀ := by dsimp only [Bph₀, Z]; positivity
  have hLR₀ : 0 ≤ LR₀ := by dsimp only [LR₀]; positivity
  have hΘ₀ : 0 ≤ Θ₀ := by dsimp only [Θ₀]; positivity
  have hCψ₀ : 0 ≤ Cψ₀ := by dsimp only [Cψ₀]; positivity
  have hCoeff : Bg₀ ≤ Bg ∧ Bph₀ ≤ Bph :=
    retained_landau_vertex_coefficients_le_global S hr.le hB₀ hBβ
  have hBg : 0 ≤ Bg := hBg₀.trans hCoeff.1
  have hBph : 0 ≤ Bph := hBph₀.trans hCoeff.2
  have hBh : 0 ≤ Bh := by
    change 0 ≤ (S.L : ℝ)^4 * (2 * Z + 2) * c * B'₀ + 2 * Real.exp r * Bg
    have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
    positivity
  have hLR : LR₀ ≤ LR := by dsimp only [LR₀, LR]; gcongr; exact hCoeff.1
  have hΘ : Θ₀ ≤ Θ := by dsimp only [Θ₀, Θ]; gcongr; exact hCoeff.1
  have hCψ : Cψ₀ ≤ Cψ := by
    have hg := hCoeff.1
    have hph := hCoeff.2
    dsimp only [Cψ₀, Cψ]
    gcongr
  have hΘ' : 0 ≤ Θ := hΘ₀.trans hΘ
  have hCψ' : 0 ≤ Cψ := hCψ₀.trans hCψ
  have hCK : 0 ≤ CK := by dsimp only [CK]; positivity
  have hSep : 32 * Real.log S.L / r ≤ RM := by
    have h := (max_le_iff.mp (max_le_iff.mp hRM).2).1
    simpa only [div_eq_mul_inv, mul_right_comm (32 : ℝ)] using h
  have hR1 := (max_le_iff.mp hRM).1
  have hSq := (max_le_iff.mp (max_le_iff.mp hRM).2).2
  have hRate : 4 * Real.log S.L ≤ (r / 8) * RM := by
    have h := (div_le_iff₀ hr).mp hSep
    linarith only [h]
  have hSum := retained_global_row_sum hr hR1 (le_refl (r / 2))
  have hSumV := retained_global_row_sum hr hR1 (by linarith only [hr] : r / 2 ≤ r)
  obtain ⟨hSize, hV, hTrans, hQ⟩ := hSetup S rfl hR hM ΩD hWide
    U α₀ hα₀ hU hRegU X hX α₁ hα₁ hαs hRegX hSmall
  have hPhysical : expMul 1 Y U = V := by
    funext μ x
    change expU ((Complex.I * 1) • Y μ x) * U μ x = expU (Complex.I • Y μ x) * U μ x
    rw [mul_one]
  have hUT (μ x) : (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (hU μ x)
  have hRegY := regCovField_truncD G hU hα₁ hWide hRegX
  have hRegA : RegA S.toDomSeq Y α₁ := by
    intro i _ μ x hx hx'
    have hScale : 0 < (S.L : ℝ)^i := pow_pos (by exact_mod_cast S.Lpos) i
    exact (le_div_iff₀ hScale).2 (by
      rw [mul_comm]
      exact hRegY.value i μ x (Set.mem_univ x) (S.mem_toDomSeq_Ω.mp hx)
        (S.mem_toDomSeq_Ω.mp hx'))
  have hOld := retained_landau_divergence_of_physical_bounds_positive hG X hU hr hα₁ hαs hβ.le hβ₁.le
    hγ hWide hRegX hRate hSize hB₀ hBβ hB'₀ hc hSum K ψ p hAnti hKLie hψLie hpLie
    hProp hV hTrans hQ hPlaq hK hψ hp
  have hFieldNonneg (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w) (A : Forms) :
      0 ≤ landauFieldNorm V w A := by
    have h := landauValue_sample_le w (-1) A 0 0
    exact ((mul_nonneg (mul_nonneg (hw.1 _).le
      (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _)) (norm_nonneg _)).trans h).trans
        (le_max_left _ _)
  have hParts (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
      (A : Forms) (hA : piF1 hG D A = A) :
      let lam := dirichletGaugeFunction S hG d A
      let Ks := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (lam x)
      let m := mTilde (aC S) V K ψ p J lam
      landauLocalHolderNorm V w β (-2) Ks ≤ 10 * Θ * γ * landauFieldNorm V w A ∧
      landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => landauDivergencePsi hG d K ψ p A) ≤
        Cψ * Θ * γ * landauFieldNorm V w A ∧
      landauValueNorm w (-3) m ≤ 3 * 400 * Θ * γ * landauFieldNorm V w A := by
    have hn := hFieldNonneg w hw A
    obtain ⟨hk, hs, hm⟩ := hOld.2.2 w hw A hA
    refine ⟨hk.trans ?_, hs.trans ?_, hm.trans ?_⟩
    · change 10 * Θ₀ * γ * landauFieldNorm V w A ≤ _
      gcongr
    · change Cψ₀ * Θ₀ * γ * landauFieldNorm V w A ≤ _
      gcongr
    · change 3 * 400 * Θ₀ * γ * landauFieldNorm V w A ≤ _
      gcongr
  have hPlain (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w) (f : Forms) :
      landauFieldNorm V w (F f) ≤ Bg * landauValueNorm w (-3) f := by
    have hn : 0 ≤ landauValueNorm w (-3) f :=
      (mul_nonneg (mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _))
        (norm_nonneg _)).trans (landauValue_sample_le w (-3) f 0 0)
    exact (retained_landau_vector_plain_weighted hG hProp.bounds.vector hRate hB₀ w hw hSumV f).trans
      (mul_le_mul_of_nonneg_right hCoeff.1 hn)
  have hContraction (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
      (A : Forms) (hA : piF1 hG D A = A) :
      landauFieldNorm V w (F (dirichletDeltaPi S hG d A)) ≤ CK * γ * landauFieldNorm V w A := by
    let n := landauFieldNorm V w A
    let lam := dirichletGaugeFunction S hG d A
    let Ks : Form2 N (SequenceAverages.N0 S) := fun ν μ x => Complex.I • brk (K ν μ x) (lam x)
    let ψs := landauDivergencePsi hG d K ψ p A
    let m := mTilde (aC S) V K ψ p J lam
    let Kn := landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => Ks i.1 i.2)
    let ψn := landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => ψs)
    let mn := landauValueNorm w (-3) m
    have hLocalNonneg {ι : Type} [Finite ι] (f : ι → Scalars) :
        0 ≤ landauLocalHolderNorm V w β (-2) f := by
      let y : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
      obtain ⟨P, H, hP, hH, hPH, -, -⟩ := local_box_envelopes V w hw.1 β (-2) f y
      have ha : 0 < a0 S * aB S y := mul_pos (a0_pos S) (aB_pos S y)
      have h := (mul_nonneg (hw.1 y).le (add_nonneg hP hH)).trans hPH
      exact nonneg_of_mul_nonneg_right h (Real.rpow_pos_of_pos ha _)
    have hKn : 0 ≤ Kn := hLocalNonneg _
    have hψn : 0 ≤ ψn := hLocalNonneg _
    have hmn : 0 ≤ mn :=
      (mul_nonneg (mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _))
        (norm_nonneg _)).trans (landauValue_sample_le w (-3) m 0 0)
    have hn : 0 ≤ n := hFieldNonneg w hw A
    obtain ⟨hk, hs, hm⟩ := hParts w hw A hA
    have hRows : VectorPhysicalPropagatorClaims hG ΩD U (expMul 1 Y U) r β β B₀ Bβ B'₀ B'β :=
      hPhysical.symm ▸ hProp.bounds.vector
    have hVk : landauLocalHolderNorm (expMul 1 Y U) w β (-2)
        (fun i : Fin 4 × Fin 4 => Ks i.1 i.2) ≤ Kn := by rw [hPhysical]
    have hVs : landauLocalHolderNorm (expMul 1 Y U) w β (-2) (fun (_ : Unit) => ψs) ≤ ψn := by
      rw [hPhysical]
    have hResponse := retained_landau_canonical_divergence_responses hG U Y hUT hαs hRegA
      hRows hr hβ hβ₁.le hB₀ hB'₀ hSep hR1 hSq w hw Ks ψs hKn hψn hVk hVs
    dsimp only at hResponse
    rw [hPhysical] at hResponse
    have hFactor : 1 ≤ 80 * (S.L : ℝ)^2 * EL :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL₁)) hEL
    have hKout : landauFieldNorm V w (F (Ds2 (aC S) V Ks)) ≤ 3 * (Bg + Bh) * Kn := by
      exact hResponse.1.trans (by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (add_nonneg hBg hBh) hKn) (by norm_num))
    have hψout : landauFieldNorm V w (F (D0L (aC S) V ψs)) ≤
        80 * (S.L : ℝ)^2 * EL * (Bg + Bh) * ψn := by
      exact hResponse.2.trans (by
        rw [mul_assoc (80 * (S.L : ℝ)^2 * EL)]
        exact le_mul_of_one_le_left (mul_nonneg (add_nonneg hBg hBh) hψn) hFactor)
    have hVertex : dirichletDeltaPi S hG d A = Ds2 (aC S) V Ks +
        D0L (aC S) V ψs + (1 / 2 : ℂ) • m :=
      dirichletDeltaPi_divergence_vertex hG d hProp.invertible.1 hProp.invertible.2.1
        hQ K hAnti ψ hψLie p rfl A
    have hHalf : landauFieldNorm V w ((1 / 2 : ℂ) • F m) ≤ landauFieldNorm V w (F m) / 2 := by
      refine (landauFieldNorm_smul_le V w (1 / 2 : ℂ) (F m)).trans_eq ?_
      rw [norm_div, norm_one, Complex.norm_ofNat]
      ring
    have hEnd := LandauConstants.landau_CK (CV := 400) (L := (S.L : ℝ)) (EL := EL) (Cψ := Cψ)
      (Θ := Θ) (γ := γ) (nA := n) (KsN := Kn) (psN := ψn) (mtN := mn)
      hBg hBh (by norm_num) (by positivity) (by positivity) hEL₀ hCψ' hk hs hm
      hKout hψout (hPlain w hw m) hKn hψn hmn
    rw [hVertex, map_add, map_add, map_smul]
    exact (landauFieldNorm_add_le V w (fun y => (hw.1 y).le) _ _).trans
      ((add_le_add (landauFieldNorm_add_le V w (fun y => (hw.1 y).le) _ _) hHalf).trans hEnd)
  refine ⟨hContraction, ?_, hParts⟩
  intro hSmall
  exact retained_landau_divergence_inverse_of_contraction hG d K ψ p rfl
    (mul_nonneg hCK hγ) hSmall (by positivity : 0 ≤ r / 8)
    hProp.invertible.2.2 hContraction hPlain

/-- The positive-scale divergence estimates for fixed source and Green constants. -/
theorem retained_landau_divergence_with_global_constants_positive {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {L : ℕ} (hL : 3 ≤ L) {β r B₀ Bβ B'₀ B'β : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) :
    ∃ a : ℝ, 0 < a ∧
    ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R → 2 ≤ S.mM →
      max (S.toContSeq.r1 (1 / 2) (r / 2)) (max (32 * r⁻¹ * Real.log L) ((L : ℝ)^2)) ≤
        ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    ∀ (X : Form1 N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X μ x ∈ G.lieC) →
    ∀ α₁ : ℝ, 0 ≤ α₁ → 32 * (L : ℝ) * α₁ ≤ 1 →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
      (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      RetainedPropagatorConclusion hG ΩD U X r β β B₀ Bβ B'₀ B'β →
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let D := S.ef ⁻¹' ΩD
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let EL := retainedHolderNeighbourConstant S r
    let Bg := retainedGlobalBoundConstant S r B₀
    let Bh := retainedGlobalMixedHolderConstant S r B₀ B'₀
    let Bph := retainedGlobalSourceHolderConstant S r B₀ Bβ
    let LR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    let Cψ := (1 + 4 * EL * Bg) * (5 + 6 * EL * Bg * 400 + 6 * Bph * 400)
    let CK := Θ * (Bg + Bh) * (30 + 80 * (L : ℝ)^2 * EL * Cψ + 2 * 400)
    (∀ j, 0 < j → j ≤ S.k → LatticePaths.PlaqBound V (S.toDomSeq.Ω j) ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2)) →
    ∀ (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
        (p : Form1 N (SequenceAverages.N0 S)) (γ : ℝ), 0 ≤ γ →
      (∀ μ ν x, K ν μ x = -K μ ν x) →
      (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
      landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ →
      landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ →
      landauValueNorm (fun _ => 1) (-3) p ≤ γ →
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    (∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
      ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG D A = A →
        landauFieldNorm V w (F (dirichletDeltaPi S hG d A)) ≤
          CK * γ * landauFieldNorm V w A) ∧
    (CK * γ ≤ 1 / 2 →
      IsUnit (ckern (piF1 hG D)
        (DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) - dirichletDeltaPi S hG d)) ∧
      (∀ f : Form1 N (SequenceAverages.N0 S),
        HasSum (fun n : ℕ => ((F * dirichletDeltaPi S hG d)^n) (F f))
          (dirichletGpi S hG d f)) ∧
      (∀ f : Form1 N (SequenceAverages.N0 S),
        AnalyticAt ℂ (fun q : Form2 N (SequenceAverages.N0 S) ×
          Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          dirichletGpi S hG {d with J := landauDivergenceCurrent V q.1 q.2.1 q.2.2} f) (K, ψ, p)) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
        ∀ f : Form1 N (SequenceAverages.N0 S),
          landauFieldNorm V w (dirichletGpi S hG d f) ≤ 2 * Bg * landauValueNorm w (-3) f) ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
      ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG D A = A →
      let lam := dirichletGaugeFunction S hG d A
      let Ks := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (lam x)
      let m := mTilde (aC S) V K ψ p J lam
      landauLocalHolderNorm V w β (-2) Ks ≤ 10 * Θ * γ * landauFieldNorm V w A ∧
      landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => landauDivergencePsi hG d K ψ p A) ≤
        Cψ * Θ * γ * landauFieldNorm V w A ∧
      landauValueNorm w (-3) m ≤ 3 * 400 * Θ * γ * landauFieldNorm V w A := by
  obtain ⟨a,ha,h⟩ := retained_landau_divergence_with_global_constants_positive_uniform hG hGc hconn hL
  exact ⟨a,ha,h hβ hβ₁ hr hB₀ hBβ hB'₀⟩

/-- The original form of the divergence theorem with a whole-sequence plaquette bound. -/
theorem retained_landau_divergence_with_global_constants {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {L : ℕ} (hL : 3 ≤ L) {β r B₀ Bβ B'₀ B'β : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) :
    ∃ a : ℝ, 0 < a ∧
    ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R → 2 ≤ S.mM →
      max (S.toContSeq.r1 (1 / 2) (r / 2)) (max (32 * r⁻¹ * Real.log L) ((L : ℝ)^2)) ≤
        ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    ∀ (X : Form1 N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X μ x ∈ G.lieC) →
    ∀ α₁ : ℝ, 0 ≤ α₁ → 32 * (L : ℝ) * α₁ ≤ 1 →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
      (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      RetainedPropagatorConclusion hG ΩD U X r β β B₀ Bβ B'₀ B'β →
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let D := S.ef ⁻¹' ΩD
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let EL := retainedHolderNeighbourConstant S r
    let Bg := retainedGlobalBoundConstant S r B₀
    let Bh := retainedGlobalMixedHolderConstant S r B₀ B'₀
    let Bph := retainedGlobalSourceHolderConstant S r B₀ Bβ
    let LR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    let Cψ := (1 + 4 * EL * Bg) * (5 + 6 * EL * Bg * 400 + 6 * Bph * 400)
    let CK := Θ * (Bg + Bh) * (30 + 80 * (L : ℝ)^2 * EL * Cψ + 2 * 400)
    (∀ j ≤ S.k, LatticePaths.PlaqBound V (S.toDomSeq.Ω j) ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2)) →
    ∀ (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
        (p : Form1 N (SequenceAverages.N0 S)) (γ : ℝ), 0 ≤ γ →
      (∀ μ ν x, K ν μ x = -K μ ν x) →
      (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
      landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ →
      landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ →
      landauValueNorm (fun _ => 1) (-3) p ≤ γ →
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    (∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
      ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG D A = A →
        landauFieldNorm V w (F (dirichletDeltaPi S hG d A)) ≤
          CK * γ * landauFieldNorm V w A) ∧
    (CK * γ ≤ 1 / 2 →
      IsUnit (ckern (piF1 hG D)
        (DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) - dirichletDeltaPi S hG d)) ∧
      (∀ f : Form1 N (SequenceAverages.N0 S),
        HasSum (fun n : ℕ => ((F * dirichletDeltaPi S hG d)^n) (F f))
          (dirichletGpi S hG d f)) ∧
      (∀ f : Form1 N (SequenceAverages.N0 S),
        AnalyticAt ℂ (fun q : Form2 N (SequenceAverages.N0 S) ×
          Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          dirichletGpi S hG {d with J := landauDivergenceCurrent V q.1 q.2.1 q.2.2} f) (K, ψ, p)) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
        ∀ f : Form1 N (SequenceAverages.N0 S),
          landauFieldNorm V w (dirichletGpi S hG d f) ≤ 2 * Bg * landauValueNorm w (-3) f) ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
      ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG D A = A →
      let lam := dirichletGaugeFunction S hG d A
      let Ks := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (lam x)
      let m := mTilde (aC S) V K ψ p J lam
      landauLocalHolderNorm V w β (-2) Ks ≤ 10 * Θ * γ * landauFieldNorm V w A ∧
      landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => landauDivergencePsi hG d K ψ p A) ≤
        Cψ * Θ * γ * landauFieldNorm V w A ∧
      landauValueNorm w (-3) m ≤ 3 * 400 * Θ * γ * landauFieldNorm V w A := by
  obtain ⟨a,ha,h⟩ := retained_landau_divergence_with_global_constants_positive hG hGc hconn
    hL hβ hβ₁ hr hB₀ hBβ hB'₀ (B'β := B'β)
  refine ⟨a,ha,?_⟩
  intro S hSL hR hM hRM ΩD hWide U α₀ hα₀ hU hReg X hX α₁ hα₁ hαs hRegX
    hSmall hProp V D F EL Bg Bh Bph LR Θ Cψ CK hPlaq
  exact h S hSL hR hM hRM ΩD hWide U α₀ hα₀ hU hReg X hX α₁ hα₁ hαs hRegX
    hSmall hProp (fun j _ hj => hPlaq j hj)

end

end CoreLean.WalkLocal
