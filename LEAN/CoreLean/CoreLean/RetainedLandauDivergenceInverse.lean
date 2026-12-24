module

public import CoreLean.RetainedLandauDivergence
public import CoreLean.PairWeightedInverse

@[expose] public section

/-! The supported inverse and series in the arbitrary determining-block weight. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds SmallFieldBlocks
  SequenceOperators CompressedInverse PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)

private theorem landauValueSamples_finite {ι : Type*} [Finite ι] (w : Bp S → ℝ)
    (σ : ℝ) (f : ι → Fine → Mat) :
    {t | ∃ i x, t = landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖}.Finite := by
  refine (Set.finite_range (fun q : ι × Fine =>
    landauSiteWeight w q.2 * vectorBlockSpacing S q.2 ^ (-σ) * ‖f q.1 q.2‖)).subset ?_
  rintro t ⟨i, x, rfl⟩
  exact ⟨(i, x), rfl⟩

theorem landauValue_sample_le {ι : Type*} [Finite ι] (w : Bp S → ℝ) (σ : ℝ)
    (f : ι → Fine → Mat) (i : ι) (x : Fine) :
    landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖ ≤ landauValueNorm w σ f :=
  le_csSup (landauValueSamples_finite w σ f).bddAbove ⟨i, x, rfl⟩

theorem landauValueNorm_le {ι : Type*} [Nonempty ι] (w : Bp S → ℝ) (σ : ℝ)
    (f : ι → Fine → Mat) {M : ℝ}
    (h : ∀ i x, landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖ ≤ M) :
    landauValueNorm w σ f ≤ M := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : {t | ∃ i x, t = landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖}.Nonempty :=
    ⟨_, ⟨i, 0, rfl⟩⟩
  exact csSup_le hne (by
    rintro t ⟨k, x, rfl⟩
    exact h k x)

/-- A nonnegative determining-set weight gives a nonnegative value norm. -/
theorem landauValueNorm_nonneg {ι : Type*} (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p)
    (σ : ℝ) (f : ι → Fine → Mat) : 0 ≤ landauValueNorm w σ f := by
  apply Real.sSup_nonneg
  rintro t ⟨i, x, rfl⟩
  exact mul_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
    (norm_nonneg _)

/-- The triangle inequality for the weighted value norm. -/
theorem landauValueNorm_add_le {ι : Type*} [Finite ι] [Nonempty ι]
    (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p) (σ : ℝ) (f g : ι → Fine → Mat) :
    landauValueNorm w σ (f + g) ≤ landauValueNorm w σ f + landauValueNorm w σ g := by
  apply landauValueNorm_le
  intro i x
  let t := landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ)
  have ht : 0 ≤ t :=
    mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  change t * ‖f i x + g i x‖ ≤ _
  calc
    _ ≤ t * (‖f i x‖ + ‖g i x‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) ht
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (landauValue_sample_le w σ f i x) (landauValue_sample_le w σ g i x)

theorem landauFieldNorm_nonneg (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ)
    (hw : ∀ p, 0 ≤ w p) (A : Forms) : 0 ≤ landauFieldNorm V w A :=
  (landauValueNorm_nonneg w hw (-1) A).trans (le_max_left _ _)

/-- The triangle inequality for the arbitrary-weight field norm. -/
theorem landauFieldNorm_add_le (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ)
    (hw : ∀ p, 0 ≤ w p) (A B : Forms) :
    landauFieldNorm V w (A + B) ≤ landauFieldNorm V w A + landauFieldNorm V w B := by
  unfold landauFieldNorm
  apply max_le
  · exact (landauValueNorm_add_le w hw _ A B).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have hgrad : (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 ((A + B) i.2)) =
        (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (A i.2)) +
          (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (B i.2)) := by
      funext i x
      have h := congrFun (congrFun ((D0L (aC S) V).map_add (A i.2) (B i.2)) i.1) x
      exact h
    rw [hgrad]
    exact (landauValueNorm_add_le w hw _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

private theorem landauValueNorm_smul_le {ι : Type*} [Finite ι] [Nonempty ι]
    (w : Bp S → ℝ) (σ : ℝ) (c : ℂ) (f : ι → Fine → Mat) :
    landauValueNorm w σ (c • f) ≤ ‖c‖ * landauValueNorm w σ f := by
  apply landauValueNorm_le
  intro i x
  change landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖c • f i x‖ ≤ _
  rw [norm_smul]
  calc
    _ = ‖c‖ * (landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (landauValue_sample_le w σ f i x) (norm_nonneg _)

/-- Homogeneity in the direction used by the weighted vertex estimate. -/
theorem landauFieldNorm_smul_le (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ)
    (c : ℂ) (A : Forms) : landauFieldNorm V w (c • A) ≤ ‖c‖ * landauFieldNorm V w A := by
  unfold landauFieldNorm
  apply max_le
  · exact (landauValueNorm_smul_le w _ c A).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
  · have hgrad : (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 ((c • A) i.2)) =
        c • (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (A i.2)) := by
      funext i x
      have h := congrFun (congrFun ((D0L (aC S) V).map_smul c (A i.2)) i.1) x
      exact h
    rw [hgrad]
    exact (landauValueNorm_smul_le w _ c _).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

private theorem landauField_sample_le (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ)
    (A : Forms) (i : Fin 4) (x : Fine) :
    landauSiteWeight w x * vectorBlockSpacing S x * ‖A i x‖ ≤ landauFieldNorm V w A := by
  have h := (landauValue_sample_le w (-1) A i x).trans
    (le_max_left (landauValueNorm w (-1) A) (landauValueNorm w (-2)
      (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (A i.2))))
  simpa [landauFieldNorm] using h

theorem landauFieldNorm_controls (V : Config N (SequenceAverages.N0 S))
    (w : Bp S → ℝ) (hw : ∀ p, 0 < w p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : Forms, ‖A‖ ≤ c * landauFieldNorm V w A := by
  let t (x : Fine) := landauSiteWeight w x * vectorBlockSpacing S x
  have ht (x : Fine) : 0 < t x := mul_pos (hw _) (vectorBlockSpacing_pos S x)
  let c := ∑ x : Fine, (t x)⁻¹
  have hc : 0 ≤ c := Finset.sum_nonneg fun x _ => inv_nonneg.mpr (ht x).le
  refine ⟨c, hc, fun A => ?_⟩
  have hA := landauFieldNorm_nonneg V w (fun p => (hw p).le) A
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hA)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hc hA)).mpr fun x => ?_
  calc
    ‖A i x‖ = (t x)⁻¹ * (t x * ‖A i x‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ht x).ne', one_mul]
    _ ≤ (t x)⁻¹ * landauFieldNorm V w A :=
      mul_le_mul_of_nonneg_left (landauField_sample_le V w A i x) (inv_nonneg.mpr (ht x).le)
    _ ≤ c * landauFieldNorm V w A :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun y _ => inv_nonneg.mpr (ht y).le) (Finset.mem_univ x)) hA
/-- Clause (ii) of the divergence-form proposition from its contraction
and the uncorrected Green bound in each weight. The parameter space
of the holomorphic inverse consists of the three original sources. -/
theorem retained_landau_divergence_inverse_of_contraction {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (K : TwoForms) (ψ : Scalars) (p : Forms)
    (hJ : d.J = landauDivergenceCurrent d.U K ψ p)
    {q Bg ρ : ℝ} (hq : 0 ≤ q) (hsmall : q ≤ 1 / 2)
    (hρ : 0 ≤ ρ)
    (hBase : IsUnit (ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)))) :
    let T := DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
    let F := GsD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
    let D := dirichletDeltaPi S hG d
    (∀ w : Bp S → ℝ, landauWeightOfRate ρ w → ∀ A : Forms, piF1 hG d.ΩD A = A →
      landauFieldNorm d.U w (F (D A)) ≤ q * landauFieldNorm d.U w A) →
    (∀ w : Bp S → ℝ, landauWeightOfRate ρ w → ∀ f : Forms,
      landauFieldNorm d.U w (F f) ≤ Bg * landauValueNorm w (-3) f) →
    IsUnit (ckern (piF1 hG d.ΩD) (T - D)) ∧
    (∀ f : Forms, HasSum (fun n : ℕ => ((F * D)^n) (F f)) (dirichletGpi S hG d f)) ∧
    (∀ f : Forms, AnalyticAt ℂ (fun s : TwoForms × Scalars × Forms =>
      dirichletGpi S hG { d with J := landauDivergenceCurrent d.U s.1 s.2.1 s.2.2 } f) (K, ψ, p)) ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate ρ w → ∀ f : Forms,
      landauFieldNorm d.U w (dirichletGpi S hG d f) ≤ 2 * Bg * landauValueNorm w (-3) f := by
  intro T F D hContraction hGreen
  let P := piF1 hG d.ΩD
  have hAt (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w) :
      IsUnit (ckern P (T - D)) ∧ ∀ A : Forms,
        landauFieldNorm d.U w (dirichletGpi S hG d A) ≤ 2 * landauFieldNorm d.U w (F A) ∧
        landauFieldNorm d.U w (dirichletGpi S hG d A - F A) ≤ (2 * q) * landauFieldNorm d.U w (F A) := by
    obtain ⟨c, hc, hControl⟩ := landauFieldNorm_controls d.U w hw.1
    refine compressed_inverse_of_size_contraction P T D (piF1_idem hG d.ΩD) hBase
      (landauFieldNorm d.U w) (landauFieldNorm_nonneg d.U w (fun p => (hw.1 p).le))
      (fun A hA => norm_eq_zero.mp (le_antisymm ((hControl A).trans_eq (by rw [hA, mul_zero]))
        (norm_nonneg _))) (landauFieldNorm_add_le d.U w (fun p => (hw.1 p).le)) hq hsmall
      (hContraction w hw)
  have hOne : landauWeightOfRate (S := S) ρ (fun _ => 1) := by
    refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
    rw [mul_one]
    exact Real.one_le_exp (mul_nonneg hρ (dB_nonneg S y z))
  have hInv := (hAt _ hOne).1
  obtain ⟨c, hc, hControl⟩ := landauFieldNorm_controls d.U (fun _ => 1) hOne.1
  refine ⟨hInv, fun f => ?_, fun f => ?_, fun w hw f => ?_⟩
  · exact compressed_inverse_hasSum_of_size_contraction P T D (piF1_idem hG d.ΩD) hBase hInv
      (landauFieldNorm d.U (fun _ => 1)) hc hq (lt_of_le_of_lt hsmall (by norm_num)) hControl
      (hContraction _ hOne) f
  · exact dirichletGpi_analyticAt_divergence_current hG d K ψ p
      (by simpa only [← hJ] using hInv) f
  · exact ((hAt w hw).2 f).1.trans
      ((mul_le_mul_of_nonneg_left (hGreen w hw f) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

end

end CoreLean.WalkLocal
