module

public import CoreLean.WalkVectorDirichletHolderMixedUniform

@[expose] public section

/-! Uniform coefficients for the two one-sided Hölder estimates. -/

namespace CoreLean
namespace WalkLocal

open Lattices SFBounds SFLocal

/-- Coefficient of the signed gradient cutoff row on a clipped cube. -/
noncomputable def clippedGradientHolderCoefficient (b : Bool) (T : SeqDom) (N : ℕ)
    (ρ Cs α β : ℝ) : ℝ :=
  2 * signedSmallFieldHolderCoeff b T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β *
    (16 * (T.L : ℝ) ^ 4 * Cs)

/-- Coefficient of the cutoff row with a signed difference on the source. -/
noncomputable def clippedSourceHolderCoefficient (d : Bool) (T : SeqDom) (N : ℕ)
    (ρ Cs β : ℝ) : ℝ :=
  2 * Kv T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) β *
    (16 * (T.L : ℝ) ^ 3 * Cs) * signedSourceHolderCoefficient d T ρ

theorem clipped_gradient_holder_coefficient_congr {S T : SeqDom} (h : T.L = S.L)
    (b : Bool) (N : ℕ) (ρ Cs α β : ℝ) :
    clippedGradientHolderCoefficient b T N ρ Cs α β =
      clippedGradientHolderCoefficient b S N ρ Cs α β := by
  simp only [clippedGradientHolderCoefficient, signedSmallFieldHolderCoeff, Kh, Khb,
    Cd, CTh, SFBounds.C2, CF, c1_congr h, h]

theorem clipped_source_holder_coefficient_congr {S T : SeqDom} (h : T.L = S.L)
    (b : Bool) (N : ℕ) (ρ Cs β : ℝ) :
    clippedSourceHolderCoefficient b T N ρ Cs β =
      clippedSourceHolderCoefficient b S N ρ Cs β := by
  simp only [clippedSourceHolderCoefficient, Kv, signedSourceHolderCoefficient, Ncb,
    CTh, SFBounds.C2, CF, c1_congr h, h]
-- Compose the finitely many coefficient functions on a compact parameter box.
/-- The one-sided coefficients stay bounded on a compact interior exponent
interval when the fluctuation and the Green coefficient stay bounded. -/
theorem exists_one_sided_holder_coefficient_bound (b d : Bool) (S : SeqDom)
    (N : ℕ) (ρ A C βlo βhi : ℝ) (hβlo : 0 < βlo) (hβhi : βhi < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α s β : ℝ, 0 ≤ α → α ≤ A → |s| ≤ C → βlo ≤ β → β ≤ βhi →
      clippedGradientHolderCoefficient b S N ρ s α β ≤ B ∧
        clippedSourceHolderCoefficient d S N ρ s β ≤ B := by
  let I := Set.Icc (0 : ℝ) A ×ˢ (Set.Icc (-C) C ×ˢ Set.Icc βlo βhi)
  let CN := 864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8
  let Fg (x : ℝ × ℝ × ℝ) := clippedGradientHolderCoefficient b S N ρ x.2.1 x.1 x.2.2
  let Fs (x : ℝ × ℝ × ℝ) := clippedSourceHolderCoefficient d S N ρ x.2.1 x.2.2
  have hBeta : ContinuousOn (fun x : ℝ × ℝ × ℝ => x.2.2) I :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hBMap : Set.MapsTo (fun x : ℝ × ℝ × ℝ => x.2.2) I (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact ⟨hβlo.trans_le hx.2.2.1, hx.2.2.2.trans_lt hβhi⟩
  have hKS : ContinuousOn (fun x : ℝ × ℝ × ℝ => Ksfb CN x.2.2) I :=
    (continuousOn_ksfb CN).comp hBeta hBMap
  have hCT : ContinuousOn (fun x : ℝ × ℝ × ℝ => CTh S ρ x.2.1) I := by
    unfold CTh
    fun_prop
  have hC2 : ContinuousOn (fun x : ℝ × ℝ × ℝ => SFBounds.C2 S ρ x.2.1 CN) I := by
    unfold SFBounds.C2
    exact continuousOn_const.add (continuousOn_const.mul hCT)
  have hCd : ContinuousOn (fun x : ℝ × ℝ × ℝ => Cd S ρ x.2.1 CN) I := by
    unfold Cd
    exact continuousOn_const.add (continuousOn_const.mul hCT)
  have hFg : ContinuousOn Fg I := by
    change ContinuousOn (fun x : ℝ × ℝ × ℝ =>
      2 * signedSmallFieldHolderCoeff b S N ρ x.2.1 CN x.1 x.2.2 *
        (16 * (S.L : ℝ) ^ 4 * x.2.1)) I
    cases b <;>
      simp only [signedSmallFieldHolderCoeff, Bool.false_eq_true, ite_false, ite_true, Kh, Khb] <;>
      fun_prop
  have hFs : ContinuousOn Fs I := by
    change ContinuousOn (fun x : ℝ × ℝ × ℝ =>
      2 * Kv S N ρ x.2.1 CN x.2.2 * (16 * (S.L : ℝ) ^ 3 * x.2.1) *
        signedSourceHolderCoefficient d S ρ) I
    unfold Kv
    fun_prop
  have hI : IsCompact I := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨Bg, hBg⟩ := hI.bddAbove_image hFg
  obtain ⟨Bs, hBs⟩ := hI.bddAbove_image hFs
  refine ⟨max 0 (max Bg Bs), le_max_left _ _, ?_⟩
  intro α s β hα hαA hs hlo hhi
  have hx : (α, s, β) ∈ I := ⟨⟨hα, hαA⟩, abs_le.mp hs, ⟨hlo, hhi⟩⟩
  exact ⟨(hBg (Set.mem_image_of_mem Fg hx)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hBs (Set.mem_image_of_mem Fs hx)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end WalkLocal
end CoreLean
