module

public import CoreLean.RetainedLandauDivergenceContraction
public import CoreLean.RetainedLandauDivergencePsi
public import CoreLean.RetainedLandauDivergenceWeak
public import CoreLean.RetainedLandauDivergenceStatement
public import CoreLean.QLieC

@[expose] public section

/-! The three conclusions for the actual retained divergence-form current. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
  PairConcrete SequenceSymmetry CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
/-- All three retained divergence-form conclusions once the scalar average
preserves the retained space and the enlarged-cube transport bounds hold. -/
theorem retained_landau_divergence_of_physical_bounds_positive {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    (X : Forms) {α β r B₀ Bβ B'₀ B'β c γ : ℝ}
    (hU : LatticeKappa.IsGField G U) (hr : 0 < r)
    (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hγ : 0 ≤ γ) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hc : 0 ≤ c)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c)
    (K : TwoForms) (ψ : Scalars) (p : Forms)
    (hAnti : ∀ μ ν x, K ν μ x = -K μ ν x)
    (hKLie : ∀ μ ν x, K μ ν x ∈ G.lieC) (hψLie : ∀ x, ψ x ∈ G.lieC)
    (hpLie : ∀ μ x, p μ x ∈ G.lieC) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let D := S.ef ⁻¹' ΩD
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let EL := (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)
    let Bg := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let Bh := (S.L : ℝ)^(4 : ℝ) * max (768 * Bβ * (1 + Z)) (2 * B'₀) * c * (2 * (1 + 2 * Z))
    let Bph := ((48 + 288 * (S.L : ℝ)) * ((S.L : ℝ)^2 * Real.exp ((r / 8) * (16 * S.L))) *
      ((S.L : ℝ)^(4 : ℝ) * Bβ * (1 + Z) * c)) / 4
    let LR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    let Cψ := (1 + 4 * EL * Bg) * (5 + 6 * EL * Bg * 400 + 6 * Bph * 400)
    let CK := Θ * (Bg + Bh) * (30 + 80 * (S.L : ℝ)^2 * EL * Cψ + 2 * 400)
    RetainedPropagatorConclusion hG ΩD U X r β β B₀ Bβ B'₀ B'β →
    (∀ μ x, V μ x ∈ G.complexified) →
    (∀ y, VectorBlockTransports S V y 2) →
    (∀ f : Scalars, piF0 hG D f = f → piB S hG D (Qpseq S d.inN d.log V f) =
      Qpseq S d.inN d.log V f) →
    (∀ j, 0 < j → j ≤ S.k → LatticePaths.PlaqBound V (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2)) →
    landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ →
    landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ →
    landauValueNorm (fun _ => 1) (-3) p ≤ γ →
    (∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w → ∀ A : Forms, piF1 hG D A = A →
      landauFieldNorm V w (F (dirichletDeltaPi S hG d A)) ≤ CK * γ * landauFieldNorm V w A) ∧
    (CK * γ ≤ 1 / 2 →
      IsUnit (ckern (piF1 hG D)
        (DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) - dirichletDeltaPi S hG d)) ∧
      (∀ f : Forms, HasSum (fun n : ℕ => ((F * dirichletDeltaPi S hG d)^n) (F f))
        (dirichletGpi S hG d f)) ∧
      (∀ f : Forms, AnalyticAt ℂ (fun s : TwoForms × Scalars × Forms =>
        dirichletGpi S hG { d with J := landauDivergenceCurrent V s.1 s.2.1 s.2.2 } f)
          (K, ψ, p)) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w → ∀ f : Forms,
        landauFieldNorm V w (dirichletGpi S hG d f) ≤ 2 * Bg * landauValueNorm w (-3) f) ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w → ∀ A : Forms, piF1 hG D A = A →
      let lam := dirichletGaugeFunction S hG d A
      let Ks := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (lam x)
      let m := mTilde (aC S) V K ψ p J lam
      landauLocalHolderNorm V w β (-2) Ks ≤ 10 * Θ * γ * landauFieldNorm V w A ∧
      landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => landauDivergencePsi hG d K ψ p A) ≤
        Cψ * Θ * γ * landauFieldNorm V w A ∧
      landauValueNorm w (-3) m ≤ 3 * 400 * Θ * γ * landauFieldNorm V w A := by
  intro V D F J d EL Bg Z Bh Bph LR Θ Cψ CK hProp hV hTrans hQ hPlaq hK hψ hp
  have hEL : 1 ≤ EL := by
    dsimp only [EL]
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (Real.one_le_exp (by positivity))
  have hEL₀ : 0 ≤ EL := le_trans zero_le_one hEL
  have hBg : 0 ≤ Bg := by dsimp only [Bg]; positivity
  have hBh : 0 ≤ Bh := by dsimp only [Bh, Z]; positivity
  have hBph : 0 ≤ Bph := by dsimp only [Bph, Z]; positivity
  have hΘ : 0 ≤ Θ := by dsimp only [Θ, LR]; positivity
  have hCψ : 0 ≤ Cψ := by dsimp only [Cψ]; positivity
  have hCK : 0 ≤ CK := by dsimp only [CK]; positivity
  have hSumV (y : Bp S) : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c := by
    refine (Finset.sum_le_sum fun p _ => Real.exp_le_exp.mpr ?_).trans (hSum y)
    have h := mul_nonneg (show 0 ≤ r / 2 by positivity) (dB_nonneg S y p)
    linarith only [h]
  have hParts (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
      (A : Forms) (hA : piF1 hG D A = A) :
      let lam := dirichletGaugeFunction S hG d A
      let Ks := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (lam x)
      let m := mTilde (aC S) V K ψ p J lam
      landauLocalHolderNorm V w β (-2) Ks ≤ 10 * Θ * γ * landauFieldNorm V w A ∧
      landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => landauDivergencePsi hG d K ψ p A) ≤
        Cψ * Θ * γ * landauFieldNorm V w A ∧
      landauValueNorm w (-3) m ≤ 3 * 400 * Θ * γ * landauFieldNorm V w A := by
    have hALie (i : Fin 4) (x : Fine) : A i x ∈ G.lieC := by
      simpa only [hA] using QLieC.piF1_mem hG D A i x
    obtain ⟨hLie, hSize₁, hSize₀⟩ := retained_landau_weak_sources_weighted_positive hG hr hγ
      hProp.bounds hProp.invertible hScale hRM hB₀ hc hSum w hw hTrans hV hQ hPlaq
      A hALie K ψ p hKLie hψLie hpLie hK hψ hp
    refine ⟨?_, ?_, ?_⟩
    · exact retained_landau_gauge_commutator_bound hG hr hβ hβ₁ hγ
        hProp.bounds hScale hRM hB₀ hc hSum w hw hTrans hV A J hALie
        (fun i : Fin 4 × Fin 4 => K i.1 i.2) hK
    · calc
        _ ≤ Cψ * (Θ * γ) * landauFieldNorm V w A :=
          retained_landau_psi_localHolder_of_weak_sources hG hr hβ hβ₁ hγ
            hProp.bounds hScale hRM hB₀ hBβ hc hSum w hw hTrans hV A hALie K ψ p hψLie hψ
            hLie hSize₀ hSize₁
        _ = _ := by ring
    · exact retained_landau_mTilde_weighted hG hr hγ hProp.bounds hScale hRM hB₀ hc hSum
        w hw hTrans hV A hALie K ψ p hK hψ hp
  have hContraction (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
      (A : Forms) (hA : piF1 hG D A = A) :
      landauFieldNorm V w (F (dirichletDeltaPi S hG d A)) ≤ CK * γ * landauFieldNorm V w A := by
    let n := landauFieldNorm V w A
    have hn : 0 ≤ n := by
      have h := landauValue_sample_le w (-1) A 0 0
      exact ((mul_nonneg (mul_nonneg (hw.1 _).le
        (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _)) (norm_nonneg _)).trans h).trans
          (le_max_left _ _)
    obtain ⟨hKs, hψs, hm⟩ := hParts w hw A hA
    have h := retained_landau_divergence_contraction_of_parts hG X hU hα hαs hβ hβ₁
      hWide hReg hScale hRM hB₀ hBβ hB'₀ hc hSumV w hw K hAnti ψ hψLie p A
      hProp.bounds.vector hTrans hProp.invertible.1 hProp.invertible.2.1 hQ
      (by positivity : 0 ≤ 10 * Θ * γ * n) (by positivity : 0 ≤ Cψ * Θ * γ * n) hKs hψs hm
    refine h.trans ?_
    have hU₁ : Bh ≤ Bg + Bh := le_add_of_nonneg_left hBg
    have hF : 1 ≤ 80 * (S.L : ℝ)^2 * EL := by
      have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have hS : (1 : ℝ) ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hS) hEL
    calc
      _ ≤ (Bg + Bh) * (10 * Θ * γ * n + Cψ * Θ * γ * n) + Bg * (3 * 400 * Θ * γ * n) / 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hU₁
          (by positivity : 0 ≤ 10 * Θ * γ * n + Cψ * Θ * γ * n)) le_rfl
      _ ≤ (Bg + Bh) * (30 * Θ * γ * n + (80 * (S.L : ℝ)^2 * EL) * (Cψ * Θ * γ * n)) +
          (Bg + Bh) * (2 * 400 * Θ * γ * n) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)) ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) hΘ) hγ) hn
        · exact le_mul_of_one_le_left (by positivity) hF
        · calc
            _ = Bg * ((3 / 2 : ℝ) * 400 * Θ * γ * n) := by ring
            _ ≤ _ := mul_le_mul (le_add_of_nonneg_right hBh)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num) hΘ) hγ) hn) (by positivity) (by positivity)
      _ = _ := by dsimp only [CK]; ring
  refine ⟨hContraction, ?_, hParts⟩
  intro hSmall
  exact retained_landau_divergence_inverse_of_contraction hG d K ψ p rfl
    (mul_nonneg hCK hγ) hSmall (by positivity : 0 ≤ r / 8)
    hProp.invertible.2.2 hContraction (fun w hw f =>
      retained_landau_vector_plain_weighted hG hProp.bounds.vector hScale hB₀ w hw hSumV f)

/-- The original form of the divergence theorem with a whole-sequence plaquette bound. -/
theorem retained_landau_divergence_of_physical_bounds {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    (X : Forms) {α β r B₀ Bβ B'₀ B'β c γ : ℝ}
    (hU : LatticeKappa.IsGField G U) (hr : 0 < r)
    (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hγ : 0 ≤ γ) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hc : 0 ≤ c)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c)
    (K : TwoForms) (ψ : Scalars) (p : Forms)
    (hAnti : ∀ μ ν x, K ν μ x = -K μ ν x)
    (hKLie : ∀ μ ν x, K μ ν x ∈ G.lieC) (hψLie : ∀ x, ψ x ∈ G.lieC)
    (hpLie : ∀ μ x, p μ x ∈ G.lieC) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let D := S.ef ⁻¹' ΩD
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let EL := (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)
    let Bg := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let Bh := (S.L : ℝ)^(4 : ℝ) * max (768 * Bβ * (1 + Z)) (2 * B'₀) * c * (2 * (1 + 2 * Z))
    let Bph := ((48 + 288 * (S.L : ℝ)) * ((S.L : ℝ)^2 * Real.exp ((r / 8) * (16 * S.L))) *
      ((S.L : ℝ)^(4 : ℝ) * Bβ * (1 + Z) * c)) / 4
    let LR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    let Cψ := (1 + 4 * EL * Bg) * (5 + 6 * EL * Bg * 400 + 6 * Bph * 400)
    let CK := Θ * (Bg + Bh) * (30 + 80 * (S.L : ℝ)^2 * EL * Cψ + 2 * 400)
    RetainedPropagatorConclusion hG ΩD U X r β β B₀ Bβ B'₀ B'β →
    (∀ μ x, V μ x ∈ G.complexified) →
    (∀ y, VectorBlockTransports S V y 2) →
    (∀ f : Scalars, piF0 hG D f = f → piB S hG D (Qpseq S d.inN d.log V f) =
      Qpseq S d.inN d.log V f) →
    (∀ j ≤ S.k, LatticePaths.PlaqBound V (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2)) →
    landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ →
    landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ →
    landauValueNorm (fun _ => 1) (-3) p ≤ γ →
    (∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w → ∀ A : Forms, piF1 hG D A = A →
      landauFieldNorm V w (F (dirichletDeltaPi S hG d A)) ≤ CK * γ * landauFieldNorm V w A) ∧
    (CK * γ ≤ 1 / 2 →
      IsUnit (ckern (piF1 hG D)
        (DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) - dirichletDeltaPi S hG d)) ∧
      (∀ f : Forms, HasSum (fun n : ℕ => ((F * dirichletDeltaPi S hG d)^n) (F f))
        (dirichletGpi S hG d f)) ∧
      (∀ f : Forms, AnalyticAt ℂ (fun s : TwoForms × Scalars × Forms =>
        dirichletGpi S hG { d with J := landauDivergenceCurrent V s.1 s.2.1 s.2.2 } f)
          (K, ψ, p)) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w → ∀ f : Forms,
        landauFieldNorm V w (dirichletGpi S hG d f) ≤ 2 * Bg * landauValueNorm w (-3) f) ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w → ∀ A : Forms, piF1 hG D A = A →
      let lam := dirichletGaugeFunction S hG d A
      let Ks := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (lam x)
      let m := mTilde (aC S) V K ψ p J lam
      landauLocalHolderNorm V w β (-2) Ks ≤ 10 * Θ * γ * landauFieldNorm V w A ∧
      landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => landauDivergencePsi hG d K ψ p A) ≤
        Cψ * Θ * γ * landauFieldNorm V w A ∧
      landauValueNorm w (-3) m ≤ 3 * 400 * Θ * γ * landauFieldNorm V w A := by
  intro V D F J d EL Bg Z Bh Bph LR Θ Cψ CK hProp hV hTrans hQ hPlaq hK hψ hp
  exact retained_landau_divergence_of_physical_bounds_positive hG X hU hr hα hαs hβ hβ₁
    hγ hWide hReg hScale hRM hB₀ hBβ hB'₀ hc hSum K ψ p hAnti hKLie hψLie hpLie
    hProp hV hTrans hQ (fun j _ hj => hPlaq j hj) hK hψ hp

end

end CoreLean.WalkLocal
