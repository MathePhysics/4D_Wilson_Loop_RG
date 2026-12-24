module

public import CoreLean.RetainedPairOperatorsStatement
public import CoreLean.RetainedLandauDivergenceInverse

@[expose] public section

/-! The Neumann series and linear current bounds at an arbitrary physical weight. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  PairConcrete CompressedInverse SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
/-- A corrected Green response is controlled by the uncorrected response
to the same source. The statement uses the response norm directly. -/
theorem retained_pair_green_response_of_contraction (hG : G.LieInput) {ΩD : Set Torus} (V : Cfg)
    (hBase : RetainedPropagatorInvertible hG ΩD V) (C : Module.End ℂ Forms)
    {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hSmall : K * γ ≤ 1 / 2)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let H := cinv P (T - C)
    (∀ A : Forms, P A = A →
      landauFieldNorm V w (F (C A)) ≤ K * γ * landauFieldNorm V w A) →
    IsUnit (ckern P (T - C)) ∧ ∀ A : Forms,
      landauFieldNorm V w (H A) ≤ 2 * landauFieldNorm V w (F A) ∧
      landauFieldNorm V w (H A - F A) ≤ 2 * (K * γ) * landauFieldNorm V w (F A) := by
  intro D P T F H hContract
  obtain ⟨c, hc, hControl⟩ := landauFieldNorm_controls V w hw
  exact compressed_inverse_of_size_contraction P T C (piF1_idem hG D) hBase.2.2
    (landauFieldNorm V w) (landauFieldNorm_nonneg V w (fun p => (hw p).le))
    (fun A hA => norm_eq_zero.mp (le_antisymm ((hControl A).trans_eq (by rw [hA, mul_zero]))
      (norm_nonneg _))) (landauFieldNorm_add_le V w (fun p => (hw p).le))
    (mul_nonneg hK hγ) hSmall hContract

/-- A weighted contraction for a physical correction gives the inverse and
the estimates of part (i), including the difference from the reference Green. -/
theorem retained_pair_green_of_contraction (hG : G.LieInput) {ΩD : Set Torus} (V : Cfg)
    (hBase : RetainedPropagatorInvertible hG ΩD V) (C : Module.End ℂ Forms)
    {δ₀ Bg K γ : ℝ} (hδ₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hSmall : K * γ ≤ 1 / 2) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let H := cinv P (T - C)
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ A : Forms, P A = A →
      landauFieldNorm V w (F (C A)) ≤ K * γ * landauFieldNorm V w A) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
      landauFieldNorm V w (F f) ≤ Bg * landauValueNorm w (-3) f) →
    IsUnit (ckern P (T - C)) ∧
    (∀ f : Forms, HasSum (fun n : ℕ => ((F * C)^n) (F f)) (H f)) ∧
    (∀ f : Forms, HasSum (fun n : ℕ => (F * (C * F)^n) f) (H f)) ∧
    RetainedPairGreenBound V F H δ₀ Bg (2 * K * Bg) γ := by
  intro D P T F H hContract hGreen
  have hT : IsUnit (ckern P T) := hBase.2.2
  have hAt (w : Bp S → ℝ) (hw : landauWeightOfRate (δ₀ / 8) w) :
      IsUnit (ckern P (T - C)) ∧ ∀ A : Forms,
        landauFieldNorm V w (H A) ≤ 2 * landauFieldNorm V w (F A) ∧
        landauFieldNorm V w (H A - F A) ≤ 2 * (K * γ) * landauFieldNorm V w (F A) :=
    retained_pair_green_response_of_contraction hG V hBase C hK hγ hSmall w hw.1 (hContract w hw)
  have hOne : landauWeightOfRate (S := S) (δ₀ / 8) (fun _ => 1) := by
    refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
    rw [mul_one]
    exact Real.one_le_exp (mul_nonneg (by positivity) (dB_nonneg S y z))
  have hUnit := (hAt _ hOne).1
  obtain ⟨c, hc, hControl⟩ := landauFieldNorm_controls V (fun _ => 1) hOne.1
  have hSeries (f : Forms) : HasSum (fun n : ℕ => ((F * C)^n) (F f)) (H f) :=
    compressed_inverse_hasSum_of_size_contraction P T C (piF1_idem hG D) hT hUnit
      (landauFieldNorm V (fun _ => 1)) hc (mul_nonneg hK hγ) (lt_of_le_of_lt hSmall (by norm_num))
      hControl (hContract _ hOne) f
  have hTerms (n : ℕ) : (F * C)^n * F = F * (C * F)^n := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', mul_assoc, ih]
  refine ⟨hUnit, hSeries, ?_, ?_⟩
  · intro f
    simpa only [← hTerms, Module.End.mul_apply] using hSeries f
  · intro w hw f
    obtain ⟨hResponse, hChange⟩ := (hAt w hw).2 f
    have hG := hGreen w hw f
    refine ⟨hResponse.trans ((mul_le_mul_of_nonneg_left hG (by norm_num)).trans_eq (by ring)), ?_⟩
    exact hChange.trans ((mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq (by ring))

end

end CoreLean.WalkLocal
