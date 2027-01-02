module

public import CoreLean.WilsonLoop.Core.TwoRunConstraintTranspose
import CoreLean.WilsonLoop.Core.QuadraticTransposeBound
import CoreLean.WilsonLoop.Core.TwoRunCurrentTranspose
import CoreLean.WilsonLoop.Core.TwoRunLiftTransposeSupport
import CoreLean.WilsonLoop.Core.TwoRunMassBounds
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunQuadraticSingle

/-!
# The difference of the quadratic operators of two runs

Supplement `eq:parameter-residual` contains `𝓛ᵀΔ^{(2)B}X - Δ^{(2)A}Q₁X`.  With `μ^X = (H^X)ᵀ𝐉^X`
and `q^X` the derivative `2𝖢^{(2)X}(X, ·)`, this is
`𝓛ᵀ(q^B)ᵀ(μ^B - μ^A) + (𝓛ᵀ(q^B)ᵀμ^A - (q^A)ᵀμ^A)`, where `μ^A` is read on the rows of run B.  The
first term is small since the two transposes of the currents are close, the second since the two
quadratic forms are.

## Main statements

* `TwoRunStep.layerOrderThreeNorm_liftTranspose_sub_rowsAT_le`: the difference of the transposes of
  two lifts from the pairings with the data at one row.
* `TwoRunStep.exists_constraintTranspose_quadratic_sub_le`: the transposes of the two quadratic
  derivatives at the same data.
* `TwoRunStep.exists_quadratic_defect_le_of_pair`: the bound of `𝓛ᵀΔ^{(2)B}X - Δ^{(2)A}Q₁X`.

## Implementation notes

The comparison of the two currents at one row is a hypothesis of the last statement.  It is the
estimate of `μ₂` in the proof of Supplement `prop:two-run-gradients`.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`, `prop:two-run-gradients`,
  `lem:form-lift`.
* Core `def:operator-triple`, `eq:remainder-transposes`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages WalkLocal
  WalkFamilies ConcretePairing PairConcrete SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

open scoped Classical in
/-- **The transposes of two lifts are close if the pairings at one row are** (Supplement
`prop:two-run-gradients`, the comparison of `μ₂`): for operators and one-forms `J^B`, `J^A` of the
two runs, if `⟨H^B η, J^B⟩ - ⟨H^A η, J^A⟩` is at most `K a_n ‖Z‖` for the data `η` with the value
`Z` at one row, then `‖(H^B)ᵀJ^B - (H^A)ᵀJ^A‖_{∞,(-3)} ≤ N K` on the rows of run B. -/
theorem layerOrderThreeNorm_liftTranspose_sub_rowsAT_le {T : TwoRunStep hG ν}
    {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
    {s : Tor (ellT T.A.L T.A.mT) → ℂ} (hs : T.IsParameter Yc σ s)
    (opB : RetainedTripleSetOperators (S := T.shift.fine) hG (T.zB Yc σ))
    (opA : RetainedTripleSetOperators (S := T.A) hG (T.zA Yc σ))
    (JB : Form1 N (SequenceAverages.N0 T.shift.fine)) (JA : Form1 N (SequenceAverages.N0 T.A))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (r : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ))
      (Z : Matrix (Fin N) (Fin N) ℂ),
      ‖pairForm1 (aC T.shift.fine) (retainedTripleSetLift (S := T.shift.fine) hG
          (T.zB Yc σ) opB (Pi.single r Z)) JB -
        pairForm1 (aC T.A) (retainedTripleSetLift (S := T.A) hG (T.zA Yc σ) opA
          (T.rowsA Yc σ (Pi.single r Z))) JA‖ ≤ K * (T.spacing * ‖Z‖)) :
    retainedTripleSetLayerOrderThreeNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
      (retainedTripleSetLiftTranspose (S := T.shift.fine) hG _ opB JB -
        T.rowsAT Yc σ (retainedTripleSetLiftTranspose (S := T.A) hG _ opA JA)) ≤ N * K := by
  have hac (b : LBond T.shift.fine) : b.ac = T.spacing :=
    (T.isFullB.ac_eq b).trans T.sp_fine_eq_spacing
  refine (retainedTripleSetLayerOrderThreeNorm_le _ _ _ (by positivity)).2 fun r ↦ ?_
  have htest := retainedDivergence_layer_test_of_spacing
    (fun b : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) ↦ b.val.ac) r r.val.ac_pos
    (retainedTripleSetLiftTranspose (S := T.shift.fine) hG _ opB JB -
      T.rowsAT Yc σ (retainedTripleSetLiftTranspose (S := T.A) hG _ opA JA)) hK fun Z ↦ ?_
  · rwa [retainedAverageLayerWeight, neg_neg, one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  -- The pairing of the difference with a datum at one row is the one of the hypothesis.
  have hA := (wpair_symm _ _ _).trans ((wpair_rowsAT hs
    (retainedTripleSetLiftTranspose (S := T.A) hG _ opA JA) (Pi.single r Z)).trans
      ((wpair_symm _ _ _).trans ((retainedTripleSetLiftTranspose_pair (S := T.A) hG _ opA JA
        (T.rowsA Yc σ (Pi.single r Z))).trans (pairForm1_apply _ _ _).symm)))
  have hB := (retainedTripleSetLiftTranspose_pair (S := T.shift.fine) hG _ opB JB
    (Pi.single r Z)).trans (pairForm1_apply _ _ _).symm
  rw [map_sub, hB, hA]
  refine (h r Z).trans_eq ?_
  rw [hac]
  ring

variable (hG)

/-- **The transposes of the two quadratic derivatives at the same data** (Supplement
`prop:two-run-parameter-fields`, `eq:parameter-residual`; Core `eq:remainder-transposes`): for
`α ≤ c`, a form `X` of run B and a function `η` on the rows of `Z^A(σ)`, the difference of the
transpose of `2𝖢^{(2)B}(X, ·)`, moved to run A by `𝓛ᵀ`, and that of `2𝖢^{(2)A}(Q₁X, ·)` is at most
`C ε_n ‖X‖_{∞,(-1)} ‖η‖_{∞,(-3)}` in the norm of order `-3`.  In run B the function is extended by
zero (`rowsAT`).  The bounds of the rows of the two constraint remainders are assumed here through
`ν.IsLinearising hG` (expected from Core `lem:constraint-remainder`). -/
theorem exists_constraintTranspose_quadratic_sub_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (X : Form1 N (SequenceAverages.N0 T.shift.fine))
        (η : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Matrix (Fin N) (Fin N) ℂ),
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
              (retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ)
                (retainedTripleSetQuadraticDerivative _ T.quadB.U X).toLinearMap
                (T.rowsAT Yc σ η)) -
            retainedTripleSetConstraintTranspose (S := T.A) (T.zA Yc σ)
              (retainedTripleSetQuadraticDerivative _ T.quadA.U
                (T.shift.fieldMap T.quadB.U X)).toLinearMap η) ≤
          C * T.ε * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X *
            retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) η := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_tsum_norm_rowsA_quadratic_sub_le hG hGc hν
  refine ⟨c, hc, N * (2 * C), by positivity, fun T hT Yc σ s hs X η ↦ ?_⟩
  have hX := landauValueNorm_nonneg (S := T.shift.fine) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-1) X
  have hε := T.ε_pos
  have ht := T.spacing_pos
  refine (landauValueNorm_constraintTranspose_sub_le hs
    (K := 2 * C * T.ε * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X) (by positivity)
    (fun i x Z ↦ ?_) η).trans_eq (by ring)
  -- The derivative is twice the quadratic form, in both runs.
  have hcol := H T hT Yc σ s hs X i x Z
  rw [tsum_fintype] at hcol
  have htwo (c : retainedTripleSetRows (S := T.A) (T.zA Yc σ)) :
      (T.rowsA Yc σ (retainedTripleSetQuadraticDerivative (S := T.shift.fine) (T.zB Yc σ)
          T.quadB.U X (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (single1 i x Z))) -
        retainedTripleSetQuadraticDerivative (S := T.A) (T.zA Yc σ) T.quadA.U
          (T.shift.fieldMap T.quadB.U X) (single1 i x Z)) c =
      (2 : ℂ) • (T.rowsA Yc σ (retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ)
          T.quadB.U X (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (single1 i x Z))) c -
        retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
          (T.shift.fieldMap T.quadB.U X) (single1 i x Z) c) := by
    rw [Pi.sub_apply, T.rowsA_apply Yc σ s hs, T.rowsA_apply Yc σ s hs, smul_sub]
    rfl
  calc _ = T.spacing ^ 4 * (2 * ∑ c, ‖T.rowsA Yc σ (retainedTripleSetQuadratic
          (S := T.shift.fine) (T.zB Yc σ) T.quadB.U X (firstFormLift (h := hS T.A)
            (m := T.A.mT) (k := T.A.k) T.quadB.U (single1 i x Z))) c -
          retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
            (T.shift.fieldMap T.quadB.U X) (single1 i x Z) c‖) := by
        refine congrArg _ ((Finset.sum_congr rfl fun c _ ↦ (congrArg norm (htwo c)).trans ?_).trans
          (Finset.mul_sum _ _ _).symm)
        rw [norm_smul, RCLike.norm_ofNat]
    _ ≤ T.spacing ^ 4 * (2 * (C * T.ε * (a0 T.A / T.spacing) ^ 4 * ‖Z‖ *
          landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X)) := by gcongr
    _ = _ := by field_simp

open scoped Classical in
/-- **The difference of the quadratic operators of the two runs** (Supplement
`prop:two-run-parameter-fields`, `eq:parameter-residual`): for `α ≤ c` and every form `X` of run B,
`‖𝓛ᵀΔ^{(2)B}X - Δ^{(2)A}Q₁X‖_{∞,(-3)} ≤ C ε_n γ ‖X‖_{∞,(-1)}`.  The form `X` is arbitrary, and the
numbers `c` and `C` do not depend on the step or the parameter.

Assumed here: the comparison of the two currents through the lifts of the data with a value `Z` at
one row, with the bound `J ε_n γ a_n ‖Z‖` (expected from the proof of Supplement
`prop:two-run-gradients`, the estimate of `μ₂`); and the bounds of the rows of the two constraint
remainders, through `ν.IsLinearising hG` (expected from Core `lem:constraint-remainder`). -/
theorem exists_quadratic_defect_le_of_pair (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG)
    {J : ℝ} (hJ : 0 ≤ J) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      (∀ (r : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ))
        (Z : Matrix (Fin N) (Fin N) ℂ),
        ‖pairForm1 (aC T.shift.fine) (retainedTripleSetLift (S := T.shift.fine) hG
          (T.zB Yc σ) (T.opsB Yc σ s) (Pi.single r Z)) T.quadB.J -
          pairForm1 (aC T.A) (retainedTripleSetLift (S := T.A) hG (T.zA Yc σ)
            (T.opsA Yc σ s) (T.rowsA Yc σ (Pi.single r Z))) T.quadA.J‖ ≤
          J * T.ε * T.γ * (T.spacing * ‖Z‖)) →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (retainedTripleSetQuadraticOperator (S := T.shift.fine) hG (T.zB Yc σ)
              T.quadB.U T.quadB.J (T.opsB Yc σ s) X) -
            retainedTripleSetQuadraticOperator (S := T.A) hG (T.zA Yc σ)
              T.quadA.U T.quadA.J (T.opsA Yc σ s) (T.shift.fieldMap T.quadB.U X)) ≤
        C * T.ε * T.γ * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_landauValueNorm_firstFormLiftT_le_of_support hG ν
  obtain ⟨C₂, hC₂, H₂⟩ := ParameterFamilies.exists_constraintTranspose_quadratic_le hν
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_constraintTranspose_quadratic_sub_le hG hGc hν
  obtain ⟨c₄, hc₄, C₄, hC₄, H₄⟩ := exists_layerOrderThreeNorm_liftTranspose_current_le hG hGc hν
  refine ⟨min c₁ (min c₃ c₄), lt_min hc₁ (lt_min hc₃ hc₄), C₁ * C₂ * (N * J) + C₃ * C₄,
    by positivity, fun T hT Yc σ s hs hpair X ↦ ?_⟩
  obtain ⟨hT₁, hT₃, hT₄⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  have hε := T.ε_pos.le
  have hγ := T.γ_nonneg
  have hX := landauValueNorm_nonneg (S := T.shift.fine) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-1) X
  have hrA := (B.linearising.rowBounds B.rows T.numA T.termsA.three_le hs.isDefinedAtA).1
  have hrB := (B.linearising.rowBounds B.rows T.numB T.termsB.three_le hs.isDefinedAtB).1
  rw [retainedTripleSetQuadraticOperator_apply (S := T.shift.fine) hG _ _ _ _
      (retainedTripleSetQuadratic_symm _ _ hrB),
    retainedTripleSetQuadraticOperator_apply (S := T.A) hG _ _ _ _
      (retainedTripleSetQuadratic_symm _ _ hrA)]
  set μB := retainedTripleSetLiftTranspose (S := T.shift.fine) hG _ (T.opsB Yc σ s) T.quadB.J
  set μA := retainedTripleSetLiftTranspose (S := T.A) hG _ (T.opsA Yc σ s) T.quadA.J
  set qB := (retainedTripleSetQuadraticDerivative (S := T.shift.fine) (T.zB Yc σ)
    T.quadB.U X).toLinearMap
  set tB := retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ) qB
  set ltB := firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
  -- Split off the difference of the transposes of the two currents.
  have hsplit : ltB (tB μB) = ltB (tB (μB - T.rowsAT Yc σ μA)) + ltB (tB (T.rowsAT Yc σ μA)) :=
    (congrArg ltB ((congrArg tB (sub_add_cancel _ _)).symm.trans (map_add tB _ _))).trans
      (map_add ltB _ _)
  have hμ := layerOrderThreeNorm_liftTranspose_sub_rowsAT_le hs _ _ _ _ (by positivity) hpair
  have hfirst : landauValueNorm (S := T.A) (fun _ ↦ 1) (-3) (ltB (tB (μB - T.rowsAT Yc σ μA))) ≤
      C₁ * (C₂ * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X *
        (N * (J * T.ε * T.γ))) := by
    refine (H₁ T hT₁ Yc σ s hs _ fun i x hx ↦
      exists_dist_le_of_quadraticTranspose_ne hν T Yc σ s hs X _ i x hx).trans ?_
    refine mul_le_mul_of_nonneg_left ((H₂ T.numB T.termsB.three_le hs.isDefinedAtB X _).trans ?_)
      hC₁
    exact mul_le_mul_of_nonneg_left hμ (by positivity)
  have hsecond := (H₃ T hT₃ Yc σ s hs X μA).trans
    (mul_le_mul_of_nonneg_left (H₄ T hT₄ Yc σ s hs).1 (by positivity))
  rw [hsplit, add_sub_assoc]
  refine (landauValueNorm_add_le _ (fun _ ↦ zero_le_one) _ _ _).trans
    ((add_le_add hfirst hsecond).trans_eq ?_)
  ring

end CoreLean.WilsonLoop.TwoRunStep
