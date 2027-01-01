module

public import CoreLean.WilsonLoop.Core.ParameterGradientCompression
public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.RetainedTripleReconstruction
import CoreLean.WilsonLoop.Core.TwoRunShiftBounds

/-!
# The residual of the averaged field as five differences of the two runs

Let `p` be a fixed point of the map `Φ^B` of run B, with the lift `𝔄^B` and the source `𝔣^B`, and
let `A'' = Q₁A' + e_T(A')` be the shifted argument at `A' = p + 𝔄^B`.  The residual of
`y = A'' - 𝔄^A` in the map `Φ^A` of run A is
```
R = (Q₁𝔄^B - 𝔄^A) + e_T(A') - (Q₁𝔣^B - 𝔣^A)
    + (Q₁G̃^B Δ^{(2)B}𝔄^B - G̃^A Δ^{(2)A}𝔄^A) - (Q₁G̃^B 𝖭^B(A') - G̃^A 𝖭^A(A'')).
```
This is the sum of five terms in the verification of Supplement `eq:parameter-residual`, before the
last two are split further.  The maps are the canonical ones on the forms supported in `Z(σ)`.

## Main statements

* `TwoRunStep.residual_eq`: the identity, for arbitrary lifts and sources of the two runs.
* `TwoRunStep.normA_residual_le`: the norm `‖R‖_{1,β}` is at most the sum of the norms of the five
  terms, for `𝔄^X = H₀^X(s)𝔟` and `𝔣^X = G̃^X(s)𝐉^X`.

## Implementation notes

The fixed-point equation of run B, the formula for `y`, and the analyticity of the two ambient
linearising maps are hypotheses.  No term is shown to be small here.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`, `eq:shifted-argument`.
* Core `def:operator-triple`, `eq:triple-map`, `prop:triple-fixed-points`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SequenceAverages SequenceIndex WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
  (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)

/-- The algebra of the residual: `a'' = q + a + e` and the averaged equation of run B,
`q = -f + d - g`, inserted in `a'' - a' - (-f' + d' - g')`. -/
private theorem sub_sub_eq_five_differences {M : Type*} [AddCommGroup M]
    {a'' q a e f d g a' f' d' g' : M} (ha : a'' = q + a + e) (hq : q = -f + d - g) :
    a'' - a' - (-f' + d' - g') = (a - a') + e - (f - f') + (d - d') - (g - g') := by
  rw [ha, hq]
  abel

/-- The triangle inequality for a difference, in the norm `‖·‖_{1,β}` of run A. -/
private theorem normA_sub_le (X Y : Form1 N (SequenceAverages.N0 T.A)) :
    T.normA (X - Y) ≤ T.normA X + T.normA Y :=
  retained_divergence_response_norm_sub_le _ _ (fun _ ↦ one_pos) _ _ _

/-- **The residual as a sum of five differences** (Supplement `eq:parameter-residual`, its
verification in the proof of `prop:two-run-parameter-fields`), for arbitrary lifts `𝔄B`, `𝔄A` and
sources `𝔣B`, `𝔣A` on `Z(σ)`: if `p` is a fixed point of the map of run B (Core `eq:triple-map`) and
`y = A'' - 𝔄A`, with `A''` the shifted argument at `p + 𝔄B`, then `y - Φ^A(y)` is the sum of
`Q₁𝔄B - 𝔄A`, `e_T(p + 𝔄B)`, `-(Q₁𝔣B - 𝔣A)`, the difference of the responses to the quadratic terms,
and minus the difference of the responses to the gradients.  The analyticity of the two ambient
linearising maps is assumed here (expected from Core `prop:linearising-pair` on a smaller
ball). -/
theorem residual_eq (𝔄B 𝔣B p : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ))
    (𝔄A 𝔣A y : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ))
    (hp : tripleFixedMapCan (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
      (T.quadB.K, T.quadB.ψ, T.quadB.p) (T.opsB Yc σ s) T.famB.a₃ 𝔄B 𝔣B p = p)
    (hy : y.val = T.shiftedArgument Yc σ s (p + 𝔄B).val - 𝔄A.val)
    (hlinB : AnalyticAt ℂ (T.famB.linearise Yc σ s T.quadB) (p + 𝔄B).val)
    (hlinA : AnalyticAt ℂ (T.famA.linearise Yc σ s T.quadA)
      (T.shiftedArgument Yc σ s (p + 𝔄B).val)) :
    (y - tripleFixedMapCan (S := T.A) hG (T.zA Yc σ) T.quadA.U
      (T.quadA.K, T.quadA.ψ, T.quadA.p) (T.opsA Yc σ s) T.famA.a₃ 𝔄A 𝔣A y).val =
      (T.shift.fieldMap T.quadB.U 𝔄B.val - 𝔄A.val) + T.shiftError Yc σ s (p + 𝔄B).val -
        (T.shift.fieldMap T.quadB.U 𝔣B.val - 𝔣A.val) +
        (T.shift.fieldMap T.quadB.U (T.famB.force Yc σ s T.quadB
            (retainedTripleSetQuadraticOperator (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
              T.quadB.J (T.opsB Yc σ s) 𝔄B.val)).val -
          (T.famA.force Yc σ s T.quadA
            (retainedTripleSetQuadraticOperator (S := T.A) hG (T.zA Yc σ) T.quadA.U
              T.quadA.J (T.opsA Yc σ s) 𝔄A.val)).val) -
        (T.shift.fieldMap T.quadB.U (T.famB.force Yc σ s T.quadB
            (T.famB.gradientForm Yc σ s T.quadB (p + 𝔄B).val)).val -
          (T.famA.force Yc σ s T.quadA (T.famA.gradientForm Yc σ s T.quadA
            (T.shiftedArgument Yc σ s (p + 𝔄B).val))).val) := by
  have hyA : (y + 𝔄A).val = T.shiftedArgument Yc σ s (p + 𝔄B).val := by
    rw [Submodule.coe_add, hy, sub_add_cancel]
  have hA := T.famA.tripleFixedMapCan_eq_force_sub Yc σ s T.quadA 𝔄A 𝔣A y (hyA ▸ hlinA)
  have hB := T.famB.tripleFixedMapCan_eq_force_sub Yc σ s T.quadB 𝔄B 𝔣B p hlinB
  rw [hyA] at hA
  -- The equation of run B, averaged by `Q₁`, and the definition of `A''`.
  have hQ := congrArg (fun W ↦ T.shift.fieldMap T.quadB.U (Subtype.val W)) (hp.symm.trans hB)
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg, map_sub, map_add,
    map_neg] at hQ
  have hs : T.shiftedArgument Yc σ s (p + 𝔄B).val =
      T.shift.fieldMap T.quadB.U p.val + T.shift.fieldMap T.quadB.U 𝔄B.val +
        T.shiftError Yc σ s (p + 𝔄B).val := by
    rw [shiftedArgument, Submodule.coe_add, map_add]
  rw [Submodule.coe_sub, hy]
  refine (congrArg (fun W ↦ _ - Subtype.val W) hA).trans ?_
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg]
  exact sub_sub_eq_five_differences hs hQ

/-- **The residual is at most the sum of five differences of the two runs** (Supplement
`eq:parameter-residual`, its verification in the proof of `prop:two-run-parameter-fields`): with
`𝔄^X = H₀^X(s)𝔟` and `𝔣^X = G̃^X(s)𝐉^X`, let `p` be a fixed point of the map `Φ^B` of Core
`eq:triple-map`, `A' = p + 𝔄^B`, and `y = A'' - 𝔄^A` for the shifted argument `A''` at `A'`.  Then
`‖y - Φ^A(y)‖_{1,β}` is at most the sum of the norms of `Q₁𝔄^B - 𝔄^A`, `e_T(A')`, `Q₁𝔣^B - 𝔣^A`,
`Q₁G̃^B Δ^{(2)B}𝔄^B - G̃^A Δ^{(2)A}𝔄^A` and `Q₁G̃^B 𝖭^B(A') - G̃^A 𝖭^A(A'')`.  None of them is
estimated here.  The analyticity of the two ambient linearising maps is assumed (expected from Core
`prop:linearising-pair` on a smaller ball). -/
theorem normA_residual_le (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ)
    (p : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ))
    (y : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ))
    (hp : tripleFixedMapCan (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
      (T.quadB.K, T.quadB.ψ, T.quadB.p) (T.opsB Yc σ s) T.famB.a₃
      ((T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟))
      (T.famB.force Yc σ s T.quadB T.quadB.J) p = p)
    (hy : y.val = T.shiftedArgument Yc σ s (p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val -
      ((T.opsA Yc σ s).H₀ (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟))).val)
    (hlinB : AnalyticAt ℂ (T.famB.linearise Yc σ s T.quadB)
      (p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val)
    (hlinA : AnalyticAt ℂ (T.famA.linearise Yc σ s T.quadA)
      (T.shiftedArgument Yc σ s (p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val)) :
    T.normA (y - tripleFixedMapCan (S := T.A) hG (T.zA Yc σ) T.quadA.U
      (T.quadA.K, T.quadA.ψ, T.quadA.p) (T.opsA Yc σ s) T.famA.a₃
      ((T.opsA Yc σ s).H₀ (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟)))
      (T.famA.force Yc σ s T.quadA T.quadA.J) y).val ≤
      T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val -
        ((T.opsA Yc σ s).H₀ (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟))).val) +
      T.normA (T.shiftError Yc σ s (p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val) +
      T.normA (T.shift.fieldMap T.quadB.U (T.famB.force Yc σ s T.quadB T.quadB.J).val -
        (T.famA.force Yc σ s T.quadA T.quadA.J).val) +
      T.normA (T.shift.fieldMap T.quadB.U (T.famB.force Yc σ s T.quadB
          (retainedTripleSetQuadraticOperator (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
            T.quadB.J (T.opsB Yc σ s) ((T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val)).val -
        (T.famA.force Yc σ s T.quadA
          (retainedTripleSetQuadraticOperator (S := T.A) hG (T.zA Yc σ) T.quadA.U T.quadA.J
            (T.opsA Yc σ s)
            ((T.opsA Yc σ s).H₀ (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟))).val)).val) +
      T.normA (T.shift.fieldMap T.quadB.U (T.famB.force Yc σ s T.quadB
          (T.famB.gradientForm Yc σ s T.quadB
            (p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val)).val -
        (T.famA.force Yc σ s T.quadA (T.famA.gradientForm Yc σ s T.quadA
          (T.shiftedArgument Yc σ s
            (p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val))).val) := by
  rw [T.residual_eq Yc σ s _ _ p _ _ y hp hy hlinB hlinA]
  refine (T.normA_sub_le _ _).trans (add_le_add_left ?_ _)
  refine (T.normA_add_le _ _).trans (add_le_add_left ?_ _)
  refine (T.normA_sub_le _ _).trans (add_le_add_left ?_ _)
  exact T.normA_add_le _ _

end CoreLean.WilsonLoop.TwoRunStep
