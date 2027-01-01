module

public import CoreLean.WilsonLoop.Core.ParameterLineariseTranspose
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.WilsonLoop.Core.ParameterFieldLipschitz
import CoreLean.WilsonLoop.Core.ParameterGradientLocal

/-!
# The transposes in the value entries of the gradients of the two runs

The value entry `p` of the gradient in Supplement `eq:gradient-representation` contains the
transposes of `H 𝔇(A')` and of `H 𝔇₃(A')`.  At a step of the two runs they are bounded in the value
norm of order `-3`, with constants which depend on the numbers `ν` only, the first with the norm of
the argument as a factor and the second with its square.

## Main statements

* `ParameterFamilies.exists_constraintTranspose_le_of_isNumbersOf`: the transposes of the
  derivatives of `𝖣` and of its cubic part, at any data on the rows, and the transpose of `H`, for
  the families of one run.
* `ParameterFamilies.exists_liftTranspose_le_layer`: the bounds by the norm of the data `HᵀW`, for
  the families of one run and an argument which is read in `Y(σ)`.
* `TwoRunStep.exists_value_liftTranspose_le`: run B, at an argument `A'`.
* `TwoRunStep.exists_value_liftTranspose_le_A`: run A, at an argument which stands for `A''`.

## Implementation notes

A one-form `W` in divergence form has no bound of order `-3` which is uniform in the spacing, and
`exists_liftTranspose_le_layer` is for such `W`. In the theorems of the two runs the norm of `W` is
that of the whole lattice, but `W` enters only through the bonds of `Z(σ)`
(`ParameterFamilies.liftTranspose_congr`), so that it may first be cut off to them. The argument of
run A is small on the whole lattice.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradients`, `eq:gradient-representation`.
* Core `eq:linearising-transposes`, `lem:potential-gradients`, `lem:constraint-remainder`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-- **The transposes of `𝔇(X)`, of `𝔇₃(X)` and of `H` for the families of one run**, with the
constants of the numbers `ν` (Core `eq:linearising-transposes`; Supplement
`prop:two-run-gradients`). -/
theorem ParameterFamilies.exists_constraintTranspose_le_of_isNumbersOf (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {T : SeqDom} {m n : ℕ} {E : ParameterFamilies T hG m n ν.κfam}
      {b b' : ℝ}, ν.IsNumbersOf E b → 3 ≤ T.mM → ∀ {Yc : Set (Tor (ellT T.L T.mT))}
      {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N},
      E.IsDefinedAt Yc σ s Φ → E.IsTripleAt Yc σ s Φ b' ν.Bs ν.θ →
      (∀ X : Form1 N (SequenceAverages.N0 T), (∀ μ x, X μ x ∈ G.lieC) →
        landauValueNorm (S := T) (fun _ ↦ 1) (-1) X ≤ c →
        ∀ η : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Matrix (Fin N) (Fin N) ℂ,
          landauValueNorm (S := T) (fun _ ↦ 1) (-3)
              (retainedTripleSetConstraintTranspose (ZSigma E.hD m n Yc σ)
                (fderiv ℂ (E.linearise Yc σ s Φ) X).toLinearMap η) ≤
            C * landauValueNorm (S := T) (fun _ ↦ 1) (-1) X *
              retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) η ∧
          landauValueNorm (S := T) (fun _ ↦ 1) (-3)
              (retainedTripleSetConstraintTranspose (ZSigma E.hD m n Yc σ)
                (fderiv ℂ (fun Y ↦ E.linearise Yc σ s Φ Y -
                  retainedTripleSetQuadratic (S := T) (ZSigma E.hD m n Yc σ) Φ.U
                    (retainedLieProjection (S := T) hG Y).val
                    (retainedLieProjection (S := T) hG Y).val) X).toLinearMap η) ≤
            C * landauValueNorm (S := T) (fun _ ↦ 1) (-1) X ^ 2 *
              retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) η) ∧
      ∀ W : Form1 N (SequenceAverages.N0 T),
        retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
            (retainedTripleSetLiftTranspose hG _ (E.operators Yc σ s Φ) W) ≤
          C * landauValueNorm (S := T) (fun _ ↦ 1) (-3) W := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  have := B.C₂_nonneg
  have hB : 0 ≤ ν.Bs := zero_le_one.trans B.linearising.one_le_Bs
  let K := liftTransposeConst N ν.L ν.Bs (ν.θ / 2)
  let R := remainderTransposeConst N ν.L ν.Bs B.C_K
  let R₃ := cubicTransposeConst N ν.L ν.Bs B.C_Q B.C_K B.ε K (2 * ((B.C₂ + 1) * (ν.L : ℝ) ^ 2))
  have hK : 0 ≤ K := liftTransposeConst_nonneg N ν.L _ hB
  have hR : 0 ≤ R := remainderTransposeConst_nonneg N ν.L hB B.C_K_nonneg
  have hR₃ : 0 ≤ R₃ :=
    cubicTransposeConst_nonneg N ν.L hB B.C_Q_nonneg B.C_K_nonneg B.ε_pos.le hK (by positivity)
  -- The threshold is below `a₃` when `a₃` is positive, which it is at every step.
  refine ⟨if 0 < ν.a₃ then min (2 * (K * R + 1))⁻¹ (ν.a₃ / 2) else 1, ?_,
    √N * (2 * R) + √N * R₃ + K, by positivity, ?_⟩
  · split_ifs with h
    · exact lt_min (by positivity) (half_pos h)
    · exact one_pos
  intro T m n E b b' num h₃ Yc σ s Φ hdef htriple
  have hKT : liftTransposeConst N T.L ν.Bs (E.θ / 2) = K := by rw [num.L_eq, num.θ_eq]
  refine ⟨fun X hX hc η ↦ ?_, fun W ↦ ?_⟩
  swap
  · have hW : 0 ≤ landauValueNorm (S := T) (fun _ ↦ 1) (-3) W :=
      solution_holder_norm_nonneg _ (fun _ ↦ zero_le_one) _ _
    have h := retainedTripleSetLiftTranspose_le hB (half_pos E.hθ)
      (by linarith [num.θ_eq, E.hθ]) E.hr htriple.bounds W
    rw [hKT] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hW)
  have ha₃ : 0 < ν.a₃ := num.a₃_eq ▸ hdef.a₃_pos
  rw [ite_eq_left ha₃, le_min_iff] at hc
  obtain ⟨hle, hlt⟩ := hc
  have hP : (retainedLieProjection (S := T) hG X).val = X :=
    congrArg Subtype.val (retainedLieProjection_self (S := T) hG ⟨X, hX⟩)
  obtain ⟨hb, hlie⟩ := B.linearising.rowBounds B.rows num h₃ hdef
  have hu : 0 ≤ landauValueNorm (S := T) (fun _ ↦ 1) (-1) X :=
    retainedLinearisingValue_nonneg _ (fun _ ↦ zero_le_one) X
  have hη : 0 ≤ retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) η :=
    retainedTripleSetLayerOrderThreeNorm_nonneg _ _ (fun _ ↦ zero_le_one) η
  have hinv : K * (R * landauValueNorm (S := T) (fun _ ↦ 1) (-1) X) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hle (show 0 ≤ K * R + 1 by positivity)
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one] at h
    linarith
  have hRT : remainderTransposeConst N T.L ν.Bs B.C_K = R := by rw [num.L_eq]
  have hR₃T : cubicTransposeConst N T.L ν.Bs B.C_Q B.C_K B.ε K
      (2 * ((B.C₂ + 1) * (T.L : ℝ) ^ 2)) = R₃ := by
    rw [num.L_eq]
  have h := ParameterFamilies.landauValue_constraintTranspose_fderiv_linearise_le (E := E)
    (X := X) B.ε_pos B.C₂_nonneg B.C₃_nonneg B.C_Q_nonneg B.C_K_nonneg
    B.linearising.one_le_Bs num.θ_eq.le hb htriple.bounds
    (fun A hA hsize ↦ (hlie A hA hsize).1)
    (by rw [num.a₃_eq, num.L_eq]; exact B.linearising.a₃_lt)
    (by rw [num.a₃_eq, num.L_eq]; exact B.linearising.two_mul_a₃_le)
    (by rw [hP, num.a₃_eq]; linarith) (by rw [hP, hKT, hRT]; exact hinv) η
  rw [hP, hKT, hRT, hR₃T] at h
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ √N * R₃ by positivity]) hu) hη),
    h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ √N * (2 * R) by positivity]) (sq_nonneg _)) hη)⟩

/-- **The two transposes of the value entry of the gradient, for the families of one run**
(Supplement `prop:two-run-gradients`; Core `eq:linearising-transposes`), by the norm of order `-3`
of the data `HᵀW`, with constants which depend on the numbers `ν` only.  The argument `A'` is read
in `Y(σ)`: it is asked to agree there with a form `X` with values in `𝔤ᶜ` and norm at most `c`. -/
theorem ParameterFamilies.exists_liftTranspose_le_layer (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {T : SeqDom} {m n : ℕ} {E : ParameterFamilies T hG m n ν.κfam}
      {b b' : ℝ}, ν.IsNumbersOf E b → E.HasWalkTerms → 12 ≤ T.L →
      ∀ {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
      {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N},
      E.IsDefinedAt Yc σ s Φ → E.IsTripleAt Yc σ s Φ b' ν.Bs ν.θ →
      ∀ X A' : Form1 N (SequenceAverages.N0 T), (∀ μ x, X μ x ∈ G.lieC) →
      landauValueNorm (S := T) (fun _ ↦ 1) (-1) X ≤ c →
      (∀ μ, ∀ x ∈ SequenceOperators.bondsOf (YSigma (S := T) m n Yc σ) μ, A' μ x = X μ x) →
      ∀ W : Form1 N (SequenceAverages.N0 T),
        landauValueNorm (S := T) (fun _ ↦ 1) (-3)
            (E.liftTranspose Yc σ s Φ (fderiv ℂ (E.linearise Yc σ s Φ) A') W) ≤
          C * landauValueNorm (S := T) (fun _ ↦ 1) (-1) X *
            retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
              (retainedTripleSetLiftTranspose hG _ (E.operators Yc σ s Φ) W) ∧
        landauValueNorm (S := T) (fun _ ↦ 1) (-3)
            (E.liftTranspose Yc σ s Φ (fderiv ℂ (fun Y ↦ E.linearise Yc σ s Φ Y -
              retainedTripleSetQuadratic (S := T) (ZSigma E.hD m n Yc σ) Φ.U
                (retainedLieProjection (S := T) hG Y).val
                (retainedLieProjection (S := T) hG Y).val) A') W) ≤
          C * landauValueNorm (S := T) (fun _ ↦ 1) (-1) X ^ 2 *
            retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
              (retainedTripleSetLiftTranspose hG _ (E.operators Yc σ s Φ) W) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_constraintTranspose_le_of_isNumbersOf hν
  refine ⟨c, hc, C, hC, fun {T m n E b b'} num hE hL Yc σ s Φ hdef htriple X A' hX hle hXA W ↦ ?_⟩
  obtain ⟨B⟩ := hν.exists_rowBounds
  obtain ⟨hb, -⟩ := B.linearising.rowBounds B.rows num hE.three_le hdef
  obtain ⟨hd, hd₃⟩ := ParameterFamilies.fderiv_linearise_congr (s := s) hE hL
    (fun b ↦ (hb b).analytic_zero.contDiffAt)
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ hXA
  rw [hd, hd₃]
  simp only [liftTranspose_eq]
  exact (H num hE.three_le hdef htriple).1 X hX hle _

/-- The two bounds for the families of one run, with the constants of the numbers `ν`, by
the norm of order `-3` of `W`. -/
private theorem ParameterFamilies.exists_liftTranspose_le_of_isNumbersOf
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {T : SeqDom} {m n : ℕ} {E : ParameterFamilies T hG m n ν.κfam}
      {b b' : ℝ}, ν.IsNumbersOf E b → 3 ≤ T.mM → ∀ {Yc : Set (Tor (ellT T.L T.mT))}
      {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N},
      E.IsDefinedAt Yc σ s Φ → E.IsTripleAt Yc σ s Φ b' ν.Bs ν.θ →
      ∀ X : Form1 N (SequenceAverages.N0 T), (∀ μ x, X μ x ∈ G.lieC) →
      landauValueNorm (S := T) (fun _ ↦ 1) (-1) X ≤ c →
      ∀ W : Form1 N (SequenceAverages.N0 T),
        landauValueNorm (S := T) (fun _ ↦ 1) (-3)
            (E.liftTranspose Yc σ s Φ (fderiv ℂ (E.linearise Yc σ s Φ) X) W) ≤
          C * landauValueNorm (S := T) (fun _ ↦ 1) (-1) X *
            landauValueNorm (S := T) (fun _ ↦ 1) (-3) W ∧
        landauValueNorm (S := T) (fun _ ↦ 1) (-3)
            (E.liftTranspose Yc σ s Φ (fderiv ℂ (fun Y ↦ E.linearise Yc σ s Φ Y -
              retainedTripleSetQuadratic (S := T) (ZSigma E.hD m n Yc σ) Φ.U
                (retainedLieProjection (S := T) hG Y).val
                (retainedLieProjection (S := T) hG Y).val) X) W) ≤
          C * landauValueNorm (S := T) (fun _ ↦ 1) (-1) X ^ 2 *
            landauValueNorm (S := T) (fun _ ↦ 1) (-3) W := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_constraintTranspose_le_of_isNumbersOf hν
  refine ⟨c, hc, C * C, by positivity, fun num h₃ Yc σ s Φ hdef htriple X hX hle W ↦ ?_⟩
  obtain ⟨h, hH⟩ := H num h₃ hdef htriple
  have hu := retainedLinearisingValue_nonneg _ (fun _ ↦ zero_le_one) X
  obtain ⟨h₁, h₂⟩ := h X hX hle (retainedTripleSetLiftTranspose hG _ (ParameterFamilies.operators
    _ Yc σ s Φ) W)
  simp only [liftTranspose_eq]
  exact ⟨(h₁.trans (mul_le_mul_of_nonneg_left (hH W) (by positivity))).trans_eq (by ring),
    (h₂.trans (mul_le_mul_of_nonneg_left (hH W) (by positivity))).trans_eq (by ring)⟩

namespace TwoRunStep

/-- **The two transposes of the value entry of the gradient of run B** (Supplement
`prop:two-run-gradients`, `eq:two-run-gradients`; Core `eq:linearising-transposes`): for an argument
`A'` with values in `𝔤ᶜ` and `‖A'‖_{1,β₀} ≤ c`, the transposes of `H 𝔇(A')` and of `H 𝔇₃(A')` at `W`
are bounded in the norm of order `-3` by `C ‖A'‖_{1,β₀} ‖W‖` and `C ‖A'‖_{1,β₀}² ‖W‖`.  The numbers
`c` and `C` depend on `ν`, `N` and `G` only.  Here `‖W‖` is the norm on the whole lattice, but `W`
enters only through the bonds of `Z(σ)` (`ParameterFamilies.liftTranspose_congr`), so that a cut-off
of `W` to them is free. -/
theorem exists_value_liftTranspose_le (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
      T.normB A' ≤ c →
      ∀ W : Form1 N (SequenceAverages.N0 T.shift.fine),
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3)
            (T.famB.liftTranspose Yc σ s T.quadB
              (fderiv ℂ (T.famB.linearise Yc σ s T.quadB) A') W) ≤
          C * T.normB A' * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) W ∧
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3)
            (T.famB.liftTranspose Yc σ s T.quadB (fderiv ℂ (fun X ↦
              T.famB.linearise Yc σ s T.quadB X -
                retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U
                  (retainedLieProjection (S := T.shift.fine) hG X).val
                  (retainedLieProjection (S := T.shift.fine) hG X).val) A') W) ≤
          C * T.normB A' ^ 2 * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) W := by
  obtain ⟨c, hc, C, hC, h⟩ := ParameterFamilies.exists_liftTranspose_le_of_isNumbersOf hν
  refine ⟨c, hc, C, hC, fun T Yc σ s hs A' hA' hle W ↦ ?_⟩
  have hu : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ T.normB A' :=
    (le_max_left _ _).trans (retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _)
  have hW : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) W :=
    solution_holder_norm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hu₀ : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' :=
    retainedLinearisingValue_nonneg _ (fun _ ↦ zero_le_one) A'
  have h' := h T.numB T.termsB.three_le hs.isDefinedAtB (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl))
    A' hA' (hu.trans hle) W
  exact ⟨h'.1.trans (by gcongr), h'.2.trans (by gcongr)⟩

/-- **The two transposes of the value entry of the gradient of run A** (Supplement
`prop:two-run-gradients`, `eq:two-run-gradients`; Core `eq:linearising-transposes`), at a form `X`
with values in `𝔤ᶜ` and `‖X‖ ≤ c`: the transposes of `H 𝔇(X)` and of `H 𝔇₃(X)` at `W` are bounded in
the norm of order `-3` by `C ‖X‖ ‖W‖` and `C ‖X‖² ‖W‖`.  It is for the argument `A''`; its smallness
and its values in `𝔤ᶜ` are assumed here (expected from the proof of `prop:two-run-gradients`).  Here
`‖W‖` is the norm on the whole lattice, but `W` enters only through the bonds of `Z(σ)`
(`ParameterFamilies.liftTranspose_congr`), so that a cut-off of `W` to them is free. -/
theorem exists_value_liftTranspose_le_A (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s →
      ∀ X : Form1 N (SequenceAverages.N0 T.A), (∀ μ x, X μ x ∈ G.lieC) →
      landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X ≤ c →
      ∀ W : Form1 N (SequenceAverages.N0 T.A),
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
            (T.famA.liftTranspose Yc σ s T.quadA
              (fderiv ℂ (T.famA.linearise Yc σ s T.quadA) X) W) ≤
          C * landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X *
            landauValueNorm (S := T.A) (fun _ ↦ 1) (-3) W ∧
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
            (T.famA.liftTranspose Yc σ s T.quadA (fderiv ℂ (fun Y ↦
              T.famA.linearise Yc σ s T.quadA Y -
                retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
                  (retainedLieProjection (S := T.A) hG Y).val
                  (retainedLieProjection (S := T.A) hG Y).val) X) W) ≤
          C * landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X ^ 2 *
            landauValueNorm (S := T.A) (fun _ ↦ 1) (-3) W := by
  obtain ⟨c, hc, C, hC, h⟩ := ParameterFamilies.exists_liftTranspose_le_of_isNumbersOf hν
  exact ⟨c, hc, C, hC, fun T _ _ _ hs ↦
    h T.numA T.termsA.three_le hs.isDefinedAtA (T.tripleA _ _ _ hs ν.β (Or.inl rfl))⟩

end TwoRunStep

end CoreLean.WilsonLoop
