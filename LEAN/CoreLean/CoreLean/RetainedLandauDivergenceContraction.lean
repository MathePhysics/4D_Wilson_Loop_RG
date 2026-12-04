import CoreLean.RetainedLandauDivergenceVertex
import CoreLean.RetainedLandauDivergenceBounds
import CoreLean.RetainedLandauDivergenceCutoff
import CoreLean.RetainedLandauDivergenceValue

/-! The contraction estimate assembled from the three local vertex bounds. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
  PairConcrete SequenceSymmetry Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a0 S * aB S y)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4300000 in
-- The cutoff transfer and the signed tensor response are shared by both derivative terms.
/-- The full supported first-order correction is bounded in every
manuscript weight by the three quantitative vertex estimates. -/
theorem retained_landau_divergence_contraction_of_parts {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    (X : Forms) {α β r B₀ Bβ B'₀ B'β c : ℝ} (hU : LatticeKappa.IsGField G U)
    (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hc : 0 ≤ c)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (K : TwoForms) (hK : ∀ μ ν x, K ν μ x = -K μ ν x)
    (ψ : Scalars) (hψ : ∀ x, ψ x ∈ G.lieC) (p A : Forms) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := GsD S hG d.inN d.log V 1 d.ΩD (aC_ne S)
    let lam := dirichletGaugeFunction S hG d A
    let Ks : TwoForms := fun ν μ x => Complex.I • brk (K ν μ x) (lam x)
    let ψs := landauDivergencePsi hG d K ψ p A
    let m := mTilde (aC S) V K ψ p J lam
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let C := max (768 * Bβ * (1 + Z)) (2 * B'₀)
    let Bdiv := (S.L : ℝ) ^ (4 : ℝ) * C * c * (2 * (1 + 2 * Z))
    let Bg := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    VectorPhysicalPropagatorClaims hG ΩD U V r β β B₀ Bβ B'₀ B'β →
    (∀ y : Bp S, VectorBlockTransports S V y 2) →
    UnitG' S hG d → UnitMD S hG d →
    (∀ f : Scalars, piF0 hG d.ΩD f = f →
      piB S hG d.ΩD (Qpseq S d.inN d.log V f) = Qpseq S d.inN d.log V f) →
    ∀ {M₂ M₀ M₁ : ℝ}, 0 ≤ M₂ → 0 ≤ M₀ →
      landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => Ks i.1 i.2) ≤ M₂ →
      landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => ψs) ≤ M₀ →
      landauValueNorm w (-3) m ≤ M₁ →
      landauFieldNorm V w (F (dirichletDeltaPi S hG d A)) ≤ Bdiv * (M₂ + M₀) + Bg * M₁ / 2 := by
  intro V J d F lam Ks ψs m Z C Bdiv Bg hP hTrans hK0 hKD hQ M₂ M₀ M₁ hM₂ hM₀ hKs hψs hm
  let Ccut : ℝ := 2 * (1 + 2 * Z)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hCcut : 0 ≤ Ccut := by dsimp only [Ccut]; positivity
  have hSpacing (y : Bp S) : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hRM, hL]
  have hCompare : 1 + 12 * (S.L : ℝ) * α ≤ 2 := by
    nlinarith only [hαs]
  have hCut {ι : Type} [Finite ι] (f : ι → Scalars) (M : ℝ) (hM : 0 ≤ M)
      (hf : landauLocalHolderNorm V w β (-2) f ≤ M) (i : ι) (y : Bp S) :
      w y * scalarCutoffNorm U y β (determiningCutoff y) (f i) ≤
        spacing[y]^(-2 : ℝ) * (Ccut * M) := by
    have hζ := determiningCutoff_holder hRM y hβ hβ₁
    have hAd (x x' : Fine) (path : List (Bond (SequenceAverages.N0 S)))
        (hNear : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1)
        (hlen : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) (hPath : IsShortest x x' path) :
        ‖Ad (V.hol path) (f i x')‖ ≤ 2 * ‖f i x'‖ :=
      hTrans y x path (Or.inr (by rwa [hPath.2.1])) hPath.1 (hPath.2.2.le.trans hlen) (f i x')
    have hLoc := landauScalarCutoffNorm_le_localHolder V w (fun p => (hw.1 p).le) y β (-2)
      (determiningCutoff y) f i hζ (by norm_num) hZ (by norm_num) hAd
    have hReal := scalarCutoffNorm_background_le G hWide hRM' U hU X hα hαs hReg y hβ₁
      (determiningCutoff y) hζ (f i)
    have hNonneg : 0 ≤ scalarCutoffNorm V y β (determiningCutoff y) (f i) :=
      add_nonneg holderNorm_nonneg (norm_nonneg _)
    have hWeightFactor : 0 ≤ (1 + Z * 2) * spacing[y]^(-2 : ℝ) :=
      mul_nonneg (by positivity)
        (Real.rpow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) _)
    calc
      _ ≤ w y * ((1 + 12 * (S.L : ℝ) * α) * scalarCutoffNorm V y β (determiningCutoff y) (f i)) :=
        mul_le_mul_of_nonneg_left hReal (hw.1 y).le
      _ ≤ 2 * (w y * scalarCutoffNorm V y β (determiningCutoff y) (f i)) := by
        rw [mul_left_comm (w y)]
        exact mul_le_mul_of_nonneg_right hCompare (mul_nonneg (hw.1 y).le hNonneg)
      _ ≤ 2 * ((1 + Z * 2) * spacing[y]^(-2 : ℝ) * M) :=
        mul_le_mul_of_nonneg_left
          (hLoc.trans (mul_le_mul_of_nonneg_left hf hWeightFactor)) (by norm_num)
      _ = _ := by dsimp only [Ccut]; ring
  have hZero (y : Bp S) : scalarCutoffNorm U y β (determiningCutoff y) (0 : Scalars) = 0 := by
    change holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) => hmulL (determiningCutoff y) (0 : Scalars)) +
        ‖hmulL (determiningCutoff y) (0 : Scalars)‖ = 0
    rw [map_zero, norm_zero, add_zero]
    refine le_antisymm ((holderNorm_le_iff (show (0 : ℝ) ≤ 0 from le_rfl)).2 ?_)
      holderNorm_nonneg
    intro i x x' path hne hlen hpath
    simp [Ad]
  let rawK : TwoForms := fun ν μ x => if ν ≠ μ then Ks ν μ x else 0
  have hRawK (y : Bp S) (ν μ : Fin 4) :
      w y * scalarCutoffNorm U y β (determiningCutoff y) (rawK ν μ) ≤
        spacing[y]^(-2 : ℝ) * (Ccut * M₂) := by
    by_cases h : ν ≠ μ
    · simpa only [rawK, ite_eq_left h] using
        (hCut (fun i : Fin 4 × Fin 4 => Ks i.1 i.2) M₂ hM₂ hKs (ν, μ) y)
    · simp only [rawK, ite_eq_right h]
      change w y * scalarCutoffNorm U y β (determiningCutoff y) (0 : Scalars) ≤ _
      rw [hZero, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg (hSpacing y) _) (mul_nonneg hCcut hM₂)
  let rawψ := scalarGradientSource ψs
  have hRawψ (y : Bp S) (ν μ : Fin 4) :
      w y * scalarCutoffNorm U y β (determiningCutoff y) (rawψ ν μ) ≤
        spacing[y]^(-2 : ℝ) * (Ccut * M₀) := by
    by_cases h : ν = μ
    · simpa only [rawψ, scalarGradientSource, ite_eq_left h] using
        (hCut (fun (_ : Unit) => ψs) M₀ hM₀ hψs () y)
    · simp only [rawψ, scalarGradientSource, ite_eq_right h, hZero, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg (hSpacing y) _) (mul_nonneg hCcut hM₀)
  have hKout : landauFieldNorm V w (F (Ds2 (aC S) V Ks)) ≤ Bdiv * M₂ := by
    have h := retained_landau_vector_divergence_weighted hG hP hScale hRM hβ hBβ hB'₀
      hc w hw hSum false rawK (mul_nonneg hCcut hM₂) hRawK
    rw [landauTwoFormDivergence_eq]
    exact h.trans_eq (by dsimp only [Bdiv, Ccut, C, Z]; ring)
  have hψout : landauFieldNorm V w (F (D0L (aC S) V ψs)) ≤ Bdiv * M₀ := by
    have h := retained_landau_vector_divergence_weighted hG hP hScale hRM hβ hBβ hB'₀
      hc w hw hSum true rawψ (mul_nonneg hCcut hM₀) hRawψ
    rw [scalarGradientSource_divergence] at h
    exact h.trans_eq (by dsimp only [Bdiv, Ccut, C, Z]; ring)
  have hmout : landauFieldNorm V w (F m) ≤ Bg * M₁ :=
    (retained_landau_vector_plain_weighted hG hP hScale hB₀ w hw hSum m).trans
      (mul_le_mul_of_nonneg_left hm
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg S.L) _) hB₀) hc))
  have hh : landauFieldNorm V w ((1 / 2 : ℂ) • F m) ≤ (Bg * M₁) / 2 := by
    refine (landauFieldNorm_smul_le V w (1 / 2 : ℂ) (F m)).trans ?_
    rw [norm_div, norm_one, Complex.norm_ofNat]
    nlinarith only [hmout]
  have hVertex : dirichletDeltaPi S hG d A =
      Ds2 (aC S) V Ks + D0L (aC S) V ψs + (1 / 2 : ℂ) • m :=
    dirichletDeltaPi_divergence_vertex hG d hK0 hKD hQ K hK ψ hψ p rfl A
  rw [hVertex, map_add, map_add, map_smul]
  refine (landauFieldNorm_add_le V w (fun p => (hw.1 p).le) _ _).trans ?_
  refine (add_le_add (landauFieldNorm_add_le V w (fun p => (hw.1 p).le) _ _) hh).trans ?_
  linarith only [hKout, hψout, mul_add Bdiv M₂ M₀]

end

end CoreLean.WalkLocal
