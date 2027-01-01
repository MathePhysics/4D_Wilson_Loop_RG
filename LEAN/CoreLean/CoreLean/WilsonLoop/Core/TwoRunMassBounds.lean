module

public import CoreLean.WilsonLoop.Core.FormMass
public import CoreLean.WilsonLoop.Core.TwoRunAdmissibleCurvature
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.RetainedAverageWeightedGeometry
import CoreLean.WilsonLoop.Core.BlockBoxes
import CoreLean.WilsonLoop.Core.ParameterLineariseTranspose
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunLiftPairing
import CoreLean.WilsonLoop.Core.TwoRunTransposeBounds
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.ApplyCongr

/-!
# The factors of the derivatives of the two linearising maps, in the sums of the norms

At a step of two runs all rows have the spacing `a_n`, and the bounds of order `-3` of the
transposes in Supplement `prop:two-run-gradients` are bounds of the operators themselves in the
sums `a⁴ Σ ‖A_μ(x)‖` over the fine bonds and `a_n⁴ Σ ‖η_c‖` over the rows.  This file has these
bounds for the operators which enter the derivative of Supplement `eq:two-run-linearising`.

## Main statements

* `TwoRunStep.exists_sum_norm_fderiv_linearise_le`: the derivatives of `𝖣^B` and `𝖣^A`.
* `TwoRunStep.exists_mass_lift_le`: the lifts `H^B(s)` and `H^A(s)`.
* `TwoRunStep.exists_mass_lift_sub_le`: the defect `Q₁H^B(s) - H^A(s)`, with the factor `ε_n`.
* `TwoRunStep.exists_sum_norm_Qseq_quadA_le`: the average `Q^A` to the rows of `Z(σ)`.
* `TwoRunStep.exists_mass_cutOff_fderiv_firstRemainder_le`: the derivative of the remainder `r₁`,
  with the factor `a₀/a_n`.

## References

* Supplement `prop:two-run-gradients`, `lem:two-run-linearising`, `eq:two-run-linearising`,
  `lem:moved-average`(iii), `eq:two-run-parameter-operators`.
* Core `eq:linearising-transposes`, `prop:divergence-fixed-points`, `prop:relative-average-order`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete ConcretePairing RelativeAverage SequenceOperators
open CoreLean.LatticePaths (boxR)
open CoreLean.RegularAverages (loD hiD)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### Duality on a sequence with one layer -/

section Duality

variable {S : SeqDom} {p : ℕ} {Z : Set (Tor (ellT S.L S.mT))}

/-- The norm of order `-3` of the data from the values, on a sequence with one layer. -/
theorem layerOrderThreeNorm_le_of_isFull (h : S.IsFull p)
    {η : retainedTripleSetRows (S := S) Z → Mat} {M : ℝ} (hM : 0 ≤ M) (hη : ∀ c, ‖η c‖ ≤ M) :
    retainedTripleSetLayerOrderThreeNorm Z (fun _ ↦ 1) η ≤ sp S.L S.k p ^ 3 * M := by
  have ht := Lattices.sp_pos (k := S.k) S.Lpos p
  refine (retainedTripleSetLayerOrderThreeNorm_le Z _ _ (by positivity)).2 fun c ↦ ?_
  rw [retainedAverageLayerWeight, neg_neg, one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, h.ac_eq]
  exact mul_le_mul_of_nonneg_left (hη c) (by positivity)

/-- The values of the data from the norm of order `-3`, on a sequence with one layer. -/
theorem sp_pow_mul_norm_le_layerOrderThreeNorm (h : S.IsFull p)
    (η : retainedTripleSetRows (S := S) Z → Mat) (c : retainedTripleSetRows (S := S) Z) :
    sp S.L S.k p ^ 3 * ‖η c‖ ≤ retainedTripleSetLayerOrderThreeNorm Z (fun _ ↦ 1) η := by
  have hc := (retainedTripleSetLayerOrderThreeNorm_le Z (fun _ ↦ 1) η
    (retainedTripleSetLayerOrderThreeNorm_nonneg Z _ (fun _ ↦ zero_le_one) η)).1 le_rfl c
  rwa [retainedAverageLayerWeight, neg_neg, one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, h.ac_eq] at hc

/-- The values of a form from the norm of order `-3`, on a sequence with one layer. -/
theorem sp_pow_mul_norm_le_landauValueNorm (h : S.IsFull p)
    (W : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    sp S.L S.k p ^ 3 * ‖W μ x‖ ≤ landauValueNorm (S := S) (fun _ ↦ 1) (-3) W := by
  have hx := landauValue_sample_le (S := S) (fun _ ↦ 1) (-3) W μ x
  rwa [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, landauSiteWeight,
    one_mul, vectorBlockSpacing_eq_sp, h.sc_eq] at hx

/-- The norm of order `-3` of a form from the values, on a sequence with one layer. -/
theorem landauValueNorm_le_of_isFull (h : S.IsFull p) {W : Form1 N (SequenceAverages.N0 S)}
    {M : ℝ} (hW : ∀ μ x, sp S.L S.k p ^ 3 * ‖W μ x‖ ≤ M) :
    landauValueNorm (S := S) (fun _ ↦ 1) (-3) W ≤ M := by
  refine landauValueNorm_le _ _ _ fun μ x ↦ ?_
  rw [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, landauSiteWeight,
    one_mul, vectorBlockSpacing_eq_sp, h.sc_eq]
  exact hW μ x

/-- **A map from the forms to the data is bounded in the sums of the norms if its transpose is
bounded in the norms of order `-3`** (Core `eq:linearising-transposes`). -/
theorem sum_norm_le_of_constraintTranspose_le (h : S.IsFull p)
    {F : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] (retainedTripleSetRows (S := S) Z → Mat)} {K : ℝ}
    (hK : 0 ≤ K)
    (hF : ∀ η, landauValueNorm (S := S) (fun _ ↦ 1) (-3)
      (retainedTripleSetConstraintTranspose Z F η) ≤
        K * retainedTripleSetLayerOrderThreeNorm Z (fun _ ↦ 1) η)
    (W : Form1 N (SequenceAverages.N0 S)) :
    sp S.L S.k p ^ 4 * ∑ c, ‖F W c‖ ≤ N * K * (a0 S ^ 4 * Form1.mass W) := by
  have ht := Lattices.sp_pos (k := S.k) S.Lpos p
  obtain ⟨g, hg, hle⟩ := exists_sum_norm_le_wpair (pow_nonneg ht.le 4) (F W)
  have hT (μ x) : ‖retainedTripleSetConstraintTranspose Z F g μ x‖ ≤ K := by
    have h₁ := (sp_pow_mul_norm_le_landauValueNorm h _ μ x).trans ((hF g).trans
      (mul_le_mul_of_nonneg_left (layerOrderThreeNorm_le_of_isFull h zero_le_one hg) hK))
    rw [mul_one, mul_comm K] at h₁
    exact le_of_mul_le_mul_left h₁ (by positivity)
  have hpair : wpair (fun _ : retainedTripleSetRows (S := S) Z ↦ ((sp S.L S.k p ^ 4 : ℝ) : ℂ))
      (F W) g = pairForm1 (a0 S : ℂ) W (retainedTripleSetConstraintTranspose Z F g) := by
    rw [pairForm1_symm, wpair_symm]
    refine Eq.trans ?_ (ParameterFamilies.pairForm1_constraintTranspose F g W).symm
    simp only [h.ac_eq, Complex.ofReal_pow]
  rw [hpair] at hle
  refine hle.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  refine (Form1.norm_pairForm1_le_mass (M := a0 S ^ 4 * K) (a0_pos S).le W fun μ x ↦
    mul_le_mul_of_nonneg_left (hT μ x) (pow_nonneg (a0_pos S).le 4)).trans_eq (by ring)

/-- **The lift is bounded in the sums of the norms if its transpose is bounded in the norms of order
`-3`** (Core `prop:divergence-fixed-points`). -/
theorem mass_lift_le_of_liftTranspose_le {G : GaugeGroup N} {hG : G.LieInput} (h : S.IsFull p)
    {op : RetainedTripleSetOperators hG Z} {K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ W, retainedTripleSetLayerOrderThreeNorm Z (fun _ ↦ 1)
      (retainedTripleSetLiftTranspose hG Z op W) ≤
        K * landauValueNorm (S := S) (fun _ ↦ 1) (-3) W)
    (η : retainedTripleSetRows (S := S) Z → Mat) :
    a0 S ^ 4 * Form1.mass (retainedTripleSetLift hG Z op η) ≤
      N * K * (sp S.L S.k p ^ 4 * ∑ c, ‖η c‖) := by
  have ht := Lattices.sp_pos (k := S.k) S.Lpos p
  obtain ⟨g, hg, hle⟩ := Form1.exists_mass_le_pairForm1 (a0_pos S).le
    (retainedTripleSetLift hG Z op η)
  have hgn : landauValueNorm (S := S) (fun _ ↦ 1) (-3) g ≤ sp S.L S.k p ^ 3 :=
    landauValueNorm_le_of_isFull h fun μ x ↦
      mul_le_of_le_one_right (by positivity) (hg μ x)
  have hT (c) : ‖retainedTripleSetLiftTranspose hG Z op g c‖ ≤ K := by
    have h₁ := (sp_pow_mul_norm_le_layerOrderThreeNorm h _ c).trans ((hH g).trans
      (mul_le_mul_of_nonneg_left hgn hK))
    rw [mul_comm K] at h₁
    exact le_of_mul_le_mul_left h₁ (by positivity)
  have hpair := (retainedTripleSetLiftTranspose_pair hG Z op g η).trans (pairForm1_apply _ _ _).symm
  rw [aC] at hpair
  rw [← hpair] at hle
  refine hle.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  have h₂ := norm_wpair_le_sum (r := fun c : retainedTripleSetRows (S := S) Z ↦ c.val.ac ^ 4)
    (fun c ↦ pow_nonneg c.val.ac_pos.le 4) η (g := retainedTripleSetLiftTranspose hG Z op g)
    (M := sp S.L S.k p ^ 4 * K) fun c ↦ by
      rw [h.ac_eq]; exact mul_le_mul_of_nonneg_left (hT c) (by positivity)
  simp only [Complex.ofReal_pow] at h₂
  exact h₂.trans_eq (by ring)

end Duality

/-! ### The factors at a step of two runs -/

namespace TwoRunStep

variable {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-- The spacing of the layer of run B is `a_n`. -/
theorem sp_fine_eq_spacing (T : TwoRunStep hG ν) :
    sp T.shift.fine.L T.shift.fine.k (T.n + 1) = T.spacing := T.A.sp_shift T.n

/-- **The derivatives of the two linearising maps** (Supplement `prop:two-run-gradients`; Core
`eq:linearising-transposes`): at a form `X` with values in `𝔤ᶜ` and `‖X‖_{∞,(-1)} ≤ c`, the
derivative of `𝖣^B` is bounded in the sums of the norms with the factor `‖X‖_{∞,(-1)}`, and so is
that of `𝖣^A`. -/
theorem exists_sum_norm_fderiv_linearise_le (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s →
      (∀ X : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, X μ x ∈ G.lieC) →
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ≤ c → ∀ W,
          T.spacing ^ 4 * ∑ b, ‖fderiv ℂ (T.famB.linearise Yc σ s T.quadB) X W b‖ ≤
            C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X *
              (a0 T.shift.fine ^ 4 * Form1.mass W)) ∧
      ∀ X : Form1 N (SequenceAverages.N0 T.A), (∀ μ x, X μ x ∈ G.lieC) →
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X ≤ c → ∀ W,
          T.spacing ^ 4 * ∑ b, ‖fderiv ℂ (T.famA.linearise Yc σ s T.quadA) X W b‖ ≤
            C * landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X * (a0 T.A ^ 4 * Form1.mass W) := by
  obtain ⟨c, hc, C, hC, H⟩ := ParameterFamilies.exists_constraintTranspose_le_of_isNumbersOf hν
  refine ⟨c, hc, N * C, by positivity, fun T Yc σ s hs ↦ ⟨fun X hX hle W ↦ ?_, fun X hX hle W ↦ ?_⟩⟩
  · have h := sum_norm_le_of_constraintTranspose_le T.isFullB (mul_nonneg hC
      (retainedLinearisingValue_nonneg _ (fun _ ↦ zero_le_one) X)) (fun η ↦ ((H T.numB
        T.termsB.three_le hs.isDefinedAtB (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl))).1 X hX hle η).1)
          W
    rw [T.sp_fine_eq_spacing] at h
    exact h.trans_eq (by ring)
  · have h := sum_norm_le_of_constraintTranspose_le T.isFullA (mul_nonneg hC
      (retainedLinearisingValue_nonneg _ (fun _ ↦ zero_le_one) X)) (fun η ↦ ((H T.numA
        T.termsA.three_le hs.isDefinedAtA (T.tripleA Yc σ s hs ν.β (Or.inl rfl))).1 X hX hle η).1) W
    exact h.trans_eq (by ring)

/-- **The lifts `H^B(s)` and `H^A(s)`** in the sums of the norms (Supplement
`prop:two-run-gradients`; Core `prop:divergence-fixed-points`). -/
theorem exists_mass_lift_le (hν : ν.IsLinearising hG) :
    ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s →
      (∀ η, a0 T.shift.fine ^ 4 * Form1.mass (retainedTripleSetLift (S := T.shift.fine) hG
        (T.zB Yc σ) (T.opsB Yc σ s) η) ≤ C * (T.spacing ^ 4 * ∑ b, ‖η b‖)) ∧
      ∀ η, a0 T.A ^ 4 * Form1.mass (retainedTripleSetLift (S := T.A) hG (T.zA Yc σ)
        (T.opsA Yc σ s) η) ≤ C * (T.spacing ^ 4 * ∑ b, ‖η b‖) := by
  obtain ⟨_, _, C, hC, H⟩ := ParameterFamilies.exists_constraintTranspose_le_of_isNumbersOf hν
  refine ⟨N * C, by positivity, fun T Yc σ s hs ↦ ⟨fun η ↦ ?_, fun η ↦ ?_⟩⟩
  · have h := mass_lift_le_of_liftTranspose_le T.isFullB hC ((H T.numB T.termsB.three_le
      hs.isDefinedAtB (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl))).2) η
    rwa [T.sp_fine_eq_spacing] at h
  · exact mass_lift_le_of_liftTranspose_le T.isFullA hC ((H T.numA T.termsA.three_le
      hs.isDefinedAtA (T.tripleA Yc σ s hs ν.β (Or.inl rfl))).2) η

/-- Reading the data of run B in run A is linear (Supplement `lem:two-run-linearising`). -/
theorem rowsA_eq_funLeft {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    (hs : T.IsParameter Yc σ s) :
    T.rowsA Yc σ = LinearMap.funLeft ℂ Mat
      fun b : retainedTripleSetRows (S := T.A) (T.zA Yc σ) ↦
        (⟨T.shift.layerBond T.E_eq b.val, zA_subset_zB hs b.property⟩ :
          retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) :=
  funext₂ fun η b ↦ T.rowsA_apply Yc σ s hs η b

variable (hG ν) in
/-- **The defect of the lifts** `Q₁H^B(s) - H^A(s)` in the sums of the norms (Supplement
`prop:two-run-gradients`, `eq:two-run-parameter-operators`), with the factor `ε_n`. -/
theorem exists_mass_lift_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → ∀ η,
      a0 T.A ^ 4 * Form1.mass (T.shift.fieldMap T.quadB.U (retainedTripleSetLift
          (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s) η) -
        retainedTripleSetLift (S := T.A) hG (T.zA Yc σ) (T.opsA Yc σ s) (T.rowsA Yc σ η)) ≤
          C * T.ε * (T.spacing ^ 4 * ∑ b, ‖η b‖) := by
  classical
  obtain ⟨c, hc, C, hC, H⟩ := exists_pair_lift_sub_le hG ν hGc
  refine ⟨c, hc, N * C, by positivity, fun T hT Yc σ s hs η ↦ ?_⟩
  let R := LinearMap.funLeft ℂ Mat fun b : retainedTripleSetRows (S := T.A) (T.zA Yc σ) ↦
    (⟨T.shift.layerBond T.E_eq b.val, zA_subset_zB hs b.property⟩ :
      retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ))
  let K := T.shift.fieldMap T.quadB.U ∘ₗ
      retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s) -
    retainedTripleSetLift (S := T.A) hG (T.zA Yc σ) (T.opsA Yc σ s) ∘ₗ R
  have hK (η) : T.shift.fieldMap T.quadB.U (retainedTripleSetLift
      (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s) η) -
        retainedTripleSetLift (S := T.A) hG (T.zA Yc σ) (T.opsA Yc σ s) (T.rowsA Yc σ η) = K η := by
    rw [rowsA_eq_funLeft hs]
    rfl
  have ht := T.spacing_pos
  have hε := T.ε_pos
  rw [hK]
  obtain ⟨g, hg, hle⟩ := Form1.exists_mass_le_pairForm1 (a0_pos T.A).le (K η)
  -- One row of the data at a time.
  have hrow (b) : ‖pairForm1 (aC T.A) (K (Pi.single b (η b))) g‖ ≤
      C * T.ε * T.spacing ^ 4 * ‖η b‖ := by
    have h := H T hT Yc σ s hs 0 0 g (M := T.spacing ^ 3) (fun μ μ' x _ ↦ ⟨by
      simpa using pow_nonneg ht.le 3, by simpa using pow_nonneg ht.le 3,
      mul_le_of_le_one_right (by positivity) (hg μ x)⟩) b (η b)
    have h₀ : Ds2 (aC T.A) T.quadA.U (0 : Form2 N (SequenceAverages.N0 T.A)) +
        D0 (aC T.A) T.quadA.U (0 : Form0 N (SequenceAverages.N0 T.A)) + g = g := by
      have h₁ : Ds2 (aC T.A) T.quadA.U (0 : Form2 N (SequenceAverages.N0 T.A)) = 0 := by
        funext μ x; simp [Ds2, Dbw, Ad]
      have h₂ : D0 (aC T.A) T.quadA.U (0 : Form0 N (SequenceAverages.N0 T.A)) = 0 := by
        funext μ x; simp [D0, Dfw, Ad]
      rw [h₁, h₂, zero_add, zero_add]
    rw [h₀, hK] at h
    exact h.trans_eq (by ring)
  have hsum : pairForm1 (aC T.A) (K η) g = ∑ b, pairForm1 (aC T.A) (K (Pi.single b (η b))) g := by
    conv_lhs => rw [← Finset.univ_sum_single η]
    rw [map_sum, map_sum, LinearMap.sum_apply]
  rw [show (a0 T.A : ℂ) = aC T.A from rfl, hsum] at hle
  refine hle.trans ?_
  rw [mul_assoc (N : ℝ), mul_assoc (N : ℝ)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le_of_le _ fun b _ ↦ hrow b).trans_eq ?_)
    (Nat.cast_nonneg N)
  rw [← mul_sum]
  ring

variable (hG ν) in
/-- **The average `Q^A` to the rows of `Z(σ)`** in the sums of the norms (Supplement
`lem:two-run-linearising`; Core `prop:relative-average-order`(ii), `eq:average-kernels`): at most
sixteen rows read one fine bond. -/
theorem exists_sum_norm_Qseq_quadA_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ Y : Form1 N (SequenceAverages.N0 T.A),
        T.spacing ^ 4 * ∑ b : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
          ‖Qseq T.A (fun _ ↦ True) lg T.quadA.U Y b.val‖ ≤ 48 * (a0 T.A ^ 4 * Form1.mass Y) := by
  classical
  obtain ⟨c, hc, H⟩ := exists_norm_Qseq_quadA_row_le_sum hG ν hGc
  refine ⟨c, hc, fun T hT Yc σ s hs Y ↦ ?_⟩
  have hL : (0 : ℝ) < (T.A.L : ℝ) ^ T.n := by have := T.A.Lpos; positivity
  have hsp : T.spacing = (T.A.L : ℝ) ^ T.n * a0 T.A := by rw [spacing, sp]
  have hcount : ∑ b : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
      ∑ e ∈ layerAverageSupport T.A b.val, ‖Y e.2 e.1‖ ≤ 16 * Form1.mass Y := by
    have hRM : 2 * (T.A.L : ℝ) ≤ ((T.A.R * T.A.L ^ T.A.mM : ℕ) : ℝ) := T.famA.two_mul_L_le
    calc ∑ b : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
          ∑ e ∈ layerAverageSupport T.A b.val, ‖Y e.2 e.1‖
        = ∑ e : Site (SequenceAverages.N0 T.A) × Fin 4,
            ∑ b : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
              if e ∈ layerAverageSupport T.A b.val then ‖Y e.2 e.1‖ else 0 := by
          rw [sum_comm]
          exact sum_congr rfl fun b _ ↦ by rw [← sum_filter, filter_univ_mem]
      _ ≤ ∑ e : Site (SequenceAverages.N0 T.A) × Fin 4, 16 * ‖Y e.2 e.1‖ := by
          refine sum_le_sum fun e _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact_mod_cast (card_le_card_of_injOn Subtype.val (fun b hb ↦ by
            simpa [layerAveragesThrough] using hb) Subtype.val_injective.injOn).trans
              (retainedAverage_support_card hRM e.1 e.2)
      _ = 16 * Form1.mass Y := by
          rw [← mul_sum, Fintype.sum_prod_type, sum_comm, Form1.mass]
  calc T.spacing ^ 4 * ∑ b : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
        ‖Qseq T.A (fun _ ↦ True) lg T.quadA.U Y b.val‖
      ≤ T.spacing ^ 4 * ∑ b : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
          3 * (((T.A.L : ℝ) ^ T.n) ^ 4)⁻¹ * ∑ e ∈ layerAverageSupport T.A b.val, ‖Y e.2 e.1‖ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ ↦ ?_) (by
          have := T.spacing_pos; positivity)
        have h := (H T hT Yc σ s hs Y b.val b.property).1
        rwa [show b.val.1.1 = T.n from T.isFullA.scale_eq b.val] at h
    _ = 3 * a0 T.A ^ 4 * ∑ b : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
          ∑ e ∈ layerAverageSupport T.A b.val, ‖Y e.2 e.1‖ := by
        rw [← mul_sum, hsp]
        field_simp
    _ ≤ 3 * a0 T.A ^ 4 * (16 * Form1.mass Y) := by
        have := a0_pos T.A
        gcongr
    _ = _ := by ring

omit [NeZero N] in
/-- The derivative of the remainder at a bond reads the direction on the box of the bond (Core
`prop:relative-average`(i)). -/
theorem _root_.CoreLean.MultiscaleAverages.fderiv_firstRemainder_apply_congr {h m k : ℕ}
    {U : Config N (nn h m (k + 1) 0)} {a : ℂ} {X ζ ζ' : Form1 N (nn h m (k + 1) 0)} {μ : Fin 4}
    {y : Site (nn h m (k + 1) 1)}
    (hζ : ∀ ρ z, BoxBond (up h m (k + 1) 0 y) h μ ρ z → ζ ρ z = ζ' ρ z) :
    fderiv ℂ (fun W ↦ firstRemainder U a W μ (y.cast (nn_succ_succ h m k 0))) X ζ =
      fderiv ℂ (fun W ↦ firstRemainder U a W μ (y.cast (nn_succ_succ h m k 0))) X ζ' :=
  fderiv_apply_congr_of_line fun t ↦ firstRemainder_apply_congr U a fun ρ z hz ↦ by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, Pi.smul_apply, hζ ρ z hz]

/-- At most two bonds of a given direction have a given fine bond in their box (Core
`prop:relative-average`(i)). -/
theorem _root_.CoreLean.MultiscaleAverages.card_boxBond_le {h m k : ℕ} (μ ρ : Fin 4)
    (z : Site (nn h m (k + 1) 0))
    [DecidablePred fun y : Site (nn h m (k + 1) 1) ↦ BoxBond (up h m (k + 1) 0 y) h μ ρ z] :
    (univ.filter fun y : Site (nn h m (k + 1) 1) ↦
      BoxBond (up h m (k + 1) 0 y) h μ ρ z).card ≤ 2 := by
  classical
  let w := blockIndex (Nat.succ_pos k) z
  refine (card_le_card (t := {w, w - unit _ μ}) fun y hy ↦ ?_).trans card_le_two
  rw [mem_insert, mem_singleton]
  exact (blockIndex_of_inBoxB (Nat.succ_pos k) (mem_filter.1 hy).2.1).imp Eq.symm
    fun e ↦ eq_sub_of_add_eq e.symm

omit [NeZero N] in
/-- The sums of the norms of a form over the boxes of the bonds of a given direction add up to at
most twice the whole sum (Core `prop:relative-average`(i)). -/
theorem _root_.CoreLean.MultiscaleAverages.sum_mass_cutOff_boxBond_le {h m k : ℕ} (μ : Fin 4)
    (ζ : Form1 N (nn h m (k + 1) 0)) :
    ∑ y : Site (nn h m (k + 1) 1),
      Form1.mass (Form1.cutOff (BoxBond (up h m (k + 1) 0 y) h μ) ζ) ≤ 2 * Form1.mass ζ := by
  classical
  have e (y : Site (nn h m (k + 1) 1)) (ρ z) :
      ‖Form1.cutOff (BoxBond (up h m (k + 1) 0 y) h μ) ζ ρ z‖ =
        if BoxBond (up h m (k + 1) 0 y) h μ ρ z then ‖ζ ρ z‖ else 0 := by
    split_ifs with hz
    · rw [Form1.cutOff_apply_of_mem hz]
    · rw [Form1.cutOff_apply_of_notMem hz, norm_zero]
  simp only [Form1.mass, e]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun ρ _ ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_boxBond_le μ ρ z) (norm_nonneg _)

open scoped Classical in
variable (hG ν) in
/-- **The derivative of the remainder `r₁`** in the sums of the norms (Supplement
`lem:moved-average`(iii), as used in `prop:two-run-gradients`), cut off to bonds of run A whose two
blocks lie in `Y`.  It has the factor `a₀/a_n`.  The second part is the differentiability at these
bonds. -/
theorem exists_mass_cutOff_fderiv_firstRemainder_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.HasSmallPlaquettes hGc →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ≤ c →
      ∀ P : Fin 4 → Site (SequenceAverages.N0 T.A) → Prop,
        (∀ μ (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
          P μ (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) →
          boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
            T.shift.fine.ef ⁻¹' T.Y) →
        (∀ ζ, a0 T.A ^ 4 * Form1.mass (Form1.cutOff P fun μ x ↦ fderiv ℂ (fun W ↦ firstRemainder
            (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine) W μ x) X ζ) ≤
          C * (a0 T.A / T.spacing) * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X *
            (a0 T.shift.fine ^ 4 * Form1.mass ζ)) ∧
        ∀ μ x, P μ x → DifferentiableAt ℂ (fun W ↦ firstRemainder (h := hS T.A) (m := T.A.mT)
          (k := T.A.k) T.quadB.U (a0 T.shift.fine) W μ x) X := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_movedAverageAt_of_landauValueNorm_le hG ν hGc
  refine ⟨c, hc, 8 * (ν.L : ℝ) ^ 4 * C, by positivity, fun T hT X hX P hP ↦ ⟨fun ζ ↦ ?_, ?_⟩⟩
  swap
  · intro μ x hx
    obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
    exact (H T hT X hX μ y (hP μ y hx)).diff
  have ht := T.spacing_pos
  have ha := a0_pos T.A
  have hLa : ((2 * hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine = a0 T.A := by
    rw [← L_eq T.A]; exact T.shift.a0_eq_mul_a0_fine.symm
  set r := landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X
  have hr : 0 ≤ r := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hXr : T.spacing * ‖X‖ ≤ r := by
    refine (le_div_iff₀' ht).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ (le_div_iff₀' ht).2 ?_)
    exact T.spacing_mul_norm_le_landauValueNorm X μ x
  let K := C * (a0 T.A / T.spacing) * r
  have hK : 0 ≤ K := by positivity
  -- One bond of run A.
  have hbond (μ) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)) :
      ‖Form1.cutOff P (fun μ x ↦ fderiv ℂ (fun W ↦ firstRemainder (h := hS T.A) (m := T.A.mT)
        (k := T.A.k) T.quadB.U (a0 T.shift.fine) W μ x) X ζ) μ
          (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))‖ ≤
        K * Form1.mass
          (Form1.cutOff (BoxBond (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (hS T.A) μ) ζ) := by
    by_cases hy : P μ (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))
    swap
    · rw [Form1.cutOff_apply_of_notMem hy, norm_zero]
      exact mul_nonneg hK (Form1.mass_nonneg _)
    have hM := H T hT X hX μ y (hP μ y hy)
    let ζ' : Form1 N (nn (hS T.A) T.A.mT (T.A.k + 1) 0) :=
      Form1.cutOff (BoxBond (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (hS T.A) μ) ζ
    rw [Form1.cutOff_apply_of_mem hy]
    refine (congrArg norm (fderiv_firstRemainder_apply_congr (ζ' := ζ')
      fun ρ z hz ↦ (Form1.cutOff_apply_of_mem hz).symm)).trans_le ?_
    have h := hM.deriv_le ζ'
    rw [hLa] at h
    have h₁ : T.spacing * ‖fderiv ℂ (fun W ↦ firstRemainder (h := hS T.A) (m := T.A.mT)
        (k := T.A.k) T.quadB.U (a0 T.shift.fine) W μ
          (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) X ζ'‖ ≤ T.spacing * (K * ‖ζ'‖) := by
      refine h.trans ?_
      calc C * (a0 T.A / T.spacing) * (T.spacing * ‖X‖) * (T.spacing * ‖ζ'‖)
          ≤ C * (a0 T.A / T.spacing) * r * (T.spacing * ‖ζ'‖) := by gcongr
        _ = T.spacing * (K * ‖ζ'‖) := by simp only [K]; ring
    exact (le_of_mul_le_mul_left h₁ ht).trans
      (mul_le_mul_of_nonneg_left (Form1.norm_le_mass ζ') hK)
  -- The sum over the bonds of run A.
  have hmass : Form1.mass (Form1.cutOff P fun μ x ↦ fderiv ℂ (fun W ↦ firstRemainder
      (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine) W μ x) X ζ) ≤
        8 * K * Form1.mass ζ := by
    rw [Form1.mass]
    calc _ ≤ ∑ _μ : Fin 4, K * (2 * Form1.mass ζ) := by
          refine sum_le_sum fun μ _ ↦ ?_
          rw [← Function.Bijective.sum_comp
            ⟨Site.cast_injective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0),
              Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)⟩]
          refine (sum_le_sum fun y _ ↦ hbond μ y).trans ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_mass_cutOff_boxBond_le μ ζ) hK
      _ = 8 * K * Form1.mass ζ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq ?_
  rw [T.shift.a0_eq_mul_a0_fine, T.L_eq]
  simp only [K, T.shift.a0_eq_mul_a0_fine, T.L_eq]
  ring

end TwoRunStep

end CoreLean.WilsonLoop
