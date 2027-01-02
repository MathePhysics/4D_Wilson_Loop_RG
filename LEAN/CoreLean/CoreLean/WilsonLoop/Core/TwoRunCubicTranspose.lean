module

public import CoreLean.WilsonLoop.Core.TwoRunConstraintTranspose
import CoreLean.PairQuadraticProbe
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal
import CoreLean.WilsonLoop.Core.TwoRunCubicColumn
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Projection

/-!
# Transposes of the derivatives of the cubic remainder in two runs

## Main statements

* `ParameterFamilies.fderiv_lineariseCubic_apply_eq_zero` localises the derivative of
  `𝖣₃ = 𝖣 - 𝖢⁽²⁾` to the bonds read by the averages.
* `ParameterFamilies.fderiv_lineariseCubic_apply_lieProjection` shows that this derivative
  depends only on the Lie projection of its direction.
* `TwoRunStep.exists_constraintTranspose_lineariseCubic_sub_le` compares the transposes
  at the original and shifted arguments, acting on the same row data.

## Implementation notes

We subtract the column estimates for the linearising map and the projected quadratic
average before passing to the transpose. This bounds sums of norms directly. The
projection to `𝔤ᶜ` acts bondwise, so the reduction to one bond applies to the difference.

## References

Supplement `prop:two-run-gradients`, `eq:gradient-representation`, `eq:two-run-gradient-triple`,
`lem:two-run-linearising`, `lem:two-run-parameter-operators`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal
  WalkFamilies PairConcrete ConcretePairing SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
  {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N} {A W : Form1 N (SequenceAverages.N0 T)}

local notation "Zσ" => ZSigma E.hD m n Yc σ
local notation "P" => retainedLieProjection (S := T) hG
local notation "Q" => retainedTripleSetQuadratic (S := T) Zσ Φ.U

/-- The derivative of `𝖣₃` vanishes on directions zero at the bonds of the averages
(Supplement `prop:two-run-gradients`). Twice continuous differentiability of the row
remainders at zero is assumed here (expected from Core `lem:constraint-remainder`). -/
theorem fderiv_lineariseCubic_apply_eq_zero (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (h₂ : ∀ b : retainedTripleSetRows (S := T) Zσ, ContDiffAt ℂ 2
      (remMap T (fun _ ↦ True) (fun V : Matˣ ↦ LogM (V : Mat)) Φ.U b.val) 0)
    (hW : ∀ μ x, averageBonds (S := T) Zσ μ x → W μ x = 0) :
    fderiv ℂ (E.lineariseCubic Yc σ s Φ) A W = 0 := by
  have hn := RetainedSmallField.level_size_all T (by
    have := T.mM_le
    have := hE.three_le
    omega)
  rw [fderiv_apply_congr_of_line (w := 0) fun τ ↦ ?_, map_zero]
  rw [smul_zero, add_zero, lineariseCubic_apply, lineariseCubic_apply]
  have hs (b : retainedTripleSetRows (S := T) Zσ) (e) (he : e ∈ layerAverageSupport T b.val) :
      (A + τ • W) e.2 e.1 = A e.2 e.1 := by
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hW _ _ (averageBonds_of_mem b he),
      smul_zero, add_zero]
  refine congrArg₂ (· - ·) (linearise_congr_of_support hE hL
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ hs) ?_
  funext b
  have hp (e) (he : e ∈ layerAverageSupport T b.val) :
      (P (A + τ • W)).val e.2 e.1 = (P A).val e.2 e.1 := by
    rw [retainedLieProjection_apply, retainedLieProjection_apply, hs b e he]
  exact C2_congr_support T Φ.U b.val hn (h₂ b) _ _ _ _ hp hp

/-- The derivative of `𝖣₃` reads the direction through the projection to `𝔤ᶜ`
(Supplement `eq:gradient-representation`). -/
theorem fderiv_lineariseCubic_apply_lieProjection :
    fderiv ℂ (E.lineariseCubic Yc σ s Φ) A (P W).val =
      fderiv ℂ (E.lineariseCubic Yc σ s Φ) A W :=
  fderiv_apply_of_projection (retainedLieProjection (S := T) hG).toLinearMap
    (retainedLieProjection_self hG) (E.lineariseCubic_lieProjection Yc σ s Φ) A W

/-- Split the derivative in Supplement `eq:gradient-representation` at a point of
differentiability of the linearising map. -/
private theorem fderiv_lineariseCubic_apply
    (hd : DifferentiableAt ℂ (E.linearise Yc σ s Φ) A) (W : Form1 N (SequenceAverages.N0 T)) :
    fderiv ℂ (E.lineariseCubic Yc σ s Φ) A W =
      fderiv ℂ (E.linearise Yc σ s Φ) A W - fderiv ℂ (fun X ↦ Q (P X).val (P X).val) A W := by
  let L := (lieForms hG).subtypeL.comp P
  have hQ : DifferentiableAt ℂ (fun X ↦ Q (P X).val (P X).val) A :=
    ((retainedTripleSetQuadraticL (S := T) Zσ Φ.U).hasFDerivAt_of_bilinear
      (L.hasFDerivAt (x := A)) L.hasFDerivAt).differentiableAt
  exact DFunLike.congr_fun (fderiv_fun_sub hd hQ) W

end ParameterFamilies

namespace TwoRunStep

variable (hG) in
/-- The transposes of the derivatives of `𝖣₃` in Supplement `prop:two-run-gradients`.
For small `α` and small `𝔤ᶜ`-valued `A'`, with shifted argument `A''`, we have
`‖𝓛ᵀ(D𝖣₃^B(A'))ᵀη - (D𝖣₃^A(A''))ᵀη‖_{∞,(-3)} ≤ C ε_n ‖A'‖^B_{1,β₀} ‖η‖_{∞,(-3)}`.
The matrix data `η` on the rows of run A are carried to run B by `rowsAT`.
The numbers satisfy `ν.IsLinearising hG`, as supplied by
`TwoRunStep.exists_twoRunNumbers_isLinearising`. Operator closeness at `D * T.ε` is a
hypothesis. `TwoRunStep.exists_hasCloseOperators` supplies a suitable `D ≥ 0`, and the
constants `c` and `C` depend on `D`. -/
theorem exists_constraintTranspose_lineariseCubic_sub_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        T.normB A' ≤ c →
      ∀ η : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat,
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
              (retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ)
                (fderiv ℂ (T.famB.lineariseCubic Yc σ s T.quadB) A').toLinearMap
                (T.rowsAT Yc σ η)) -
            retainedTripleSetConstraintTranspose (S := T.A) (T.zA Yc σ)
              (fderiv ℂ (T.famA.lineariseCubic Yc σ s T.quadA)
                (T.shiftedArgument Yc σ s A')).toLinearMap η) ≤
          C * T.ε * T.normB A' *
            retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) η := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_sum_norm_fderiv_linearise_sub_le hG hGc hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_sum_norm_fderiv_quadratic_sub_le hG hGc hν hD
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_sum_norm_sub_single1_le hG ν
  obtain ⟨c₄, hc₄, _, _, H₄⟩ := exists_differentiableAt_linearise hG hGc hν
  have hc₀ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min c₁ c₂) (min c₃ (min c₄ (averageThreshold G hGc ν.L))), by positivity,
    N * (C₃ * (C₁ + C₂)), by positivity, fun T hT Yc σ s hs hop A' hA' hle η ↦ ?_⟩
  obtain ⟨⟨hα₁, hα₂⟩, hα₃, -, hα₀⟩ : (_ ∧ _) ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hT
  obtain ⟨⟨hr₁, hr₂⟩, -, hr₄, -⟩ : (_ ∧ _) ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hle
  have hK : 0 ≤ (C₁ + C₂) * T.ε * T.normB A' :=
    mul_nonneg (mul_nonneg (add_nonneg hC₁ hC₂) T.ε_pos.le) (T.normB_nonneg A')
  obtain ⟨B⟩ := hν.exists_rowBounds
  have hB := (B.linearising.rowBounds B.rows T.numB T.termsB.three_le hs.isDefinedAtB).1
  have hA := (B.linearising.rowBounds B.rows T.numA T.termsA.three_le hs.isDefinedAtA).1
  refine (landauValueNorm_constraintTranspose_sub_le hs (mul_nonneg hC₃ hK)
    (H₃ T hα₃ Yc σ s hs _ _ _ hK ?_ ?_ ?_ ?_ ?_) η).trans_eq (by ring)
  · exact fun X hX ↦ ParameterFamilies.fderiv_lineariseCubic_apply_eq_zero T.termsB T.twelve_le_L
      (fun b ↦ (hB b).analytic_zero.contDiffAt) hX
  · exact fun X hX ↦ ParameterFamilies.fderiv_lineariseCubic_apply_eq_zero T.termsA T.twelve_le_L
      (fun b ↦ (hA b).analytic_zero.contDiffAt) hX
  · exact fun X ↦ ParameterFamilies.fderiv_lineariseCubic_apply_lieProjection
  · exact fun X ↦ ParameterFamilies.fderiv_lineariseCubic_apply_lieProjection
  intro W hW
  -- The cut-off leaves the linearising map unchanged, also at the shifted argument.
  obtain ⟨hdB, hdCut, -⟩ := H₄ T (T.hasSmallPlaquettes_of_α_le hα₀) Yc σ s hs A' hA' hr₄
  have hdA : DifferentiableAt ℂ (T.famA.linearise Yc σ s T.quadA)
      (T.shiftedArgument Yc σ s A') := by
    have h := hdCut.comp (T.shiftedArgument Yc σ s A')
      (Form1.cutOffL (averageBonds (S := T.A) (T.zA Yc σ))).differentiableAt
    simpa only [Function.comp_def, linearise_cutOffL] using h
  -- Subtract the two column differences and apply the triangle inequality on each row.
  have h₁ := H₁ T hα₁ Yc σ s hs A' hA' hr₁ W hW
  have h₂ := H₂ T hα₂ Yc σ s hs hop A' hA' hr₂ W hW
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_rowsA_eq hs
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ParameterFamilies.fderiv_lineariseCubic_apply hdB,
    ParameterFamilies.fderiv_lineariseCubic_apply hdA, ← hR, map_sub, hR, hR, sub_sub_sub_comm]
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ norm_sub_le _ _)
    (pow_nonneg T.spacing_pos.le 4)

end TwoRunStep

end CoreLean.WilsonLoop
