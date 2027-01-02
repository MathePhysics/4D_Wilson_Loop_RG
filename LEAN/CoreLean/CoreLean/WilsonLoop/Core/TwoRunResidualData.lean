module

public import CoreLean.WilsonLoop.Core.ParameterFieldLipschitz
public import CoreLean.WilsonLoop.Core.TwoRunRowRemainder

/-!
# The data and the current in the residual of two runs

The residual of the averaged field of run B in the fixed-point equation of run A has the terms
`(Q₁H₀^B - H₀^A)𝔟` and `-𝒟_{G̃}𝔰 = 𝔣^A - Q₁𝔣^B`, where `𝔣^X = G̃^X(s)𝐉^X` is the source term of
run `X`.  Both are bounded here for operators with parameters of the two runs which are `E`-close,
by `E ‖𝔟‖_{∞,(-1)}` and `E γ`.

## Main statements

* `TwoRunStep.HasCloseOperators.normA_lift₀_data_sub_le`: the term of the data.
* `TwoRunStep.HasCloseOperators.normA_fieldMap_current_sub_le`: the term of the current.

## Implementation notes

The closeness of the operators is a hypothesis (expected from Supplement
`lem:two-run-parameter-operators`, with `E = C_po ε_n`).  The parameters and the data are complex,
and no smallness is assumed beyond the conditions of the step.

The current of run A is that of the projected source `Π𝔰 = (Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)`, entry by
entry.  It is not the transpose of the lift applied to the current of run B.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`,
  `eq:two-run-parameter-operators`, `eq:divergence-source-map`, `def:two-run-step`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex WalkLocal WalkFamilies

variable {N : ℕ}

/-- The second entry `𝐉` of a quadruple is the `1`-form `f_𝔰` of its source `𝔰 = (K, ψ, p)` in
divergence form (Supplement `def:two-run-step`(ii)). -/
theorem WalkFamilies.Quad.J_eq_retainedTripleSource {S : SeqDom} (Φ : Quad S N) :
    Φ.J = retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p) := rfl

/-- The second entry of a quadruple is `𝐉 = D^*_𝐔K + D_𝐔ψ + p` (Supplement
`def:two-run-step`(ii)). -/
theorem WalkFamilies.Quad.J_eq {S : SeqDom} (Φ : Quad S N) :
    Φ.J = Ds2 (PairConcrete.aC S) Φ.U Φ.K + D0 (PairConcrete.aC S) Φ.U Φ.ψ + Φ.p := rfl

namespace WilsonLoop

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

namespace TwoRunStep

variable {ν : TwoRunNumbers} {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ} {E : ℝ}

variable (T) in
/-- **`𝐉^A = f^A_{Π𝔰}`** for the source `𝔰 = (K, ψ, p)` of run B (Supplement
`def:two-run-step`(ii), `eq:divergence-source-map`). -/
theorem quadA_J : T.quadA.J = retainedTripleSource (S := T.A) T.quadA.U
    (T.shift.sourceMap T.quadB.U (T.quadB.K, T.quadB.ψ, T.quadB.p)) := rfl

variable (T) in
/-- The two-form of run A is the first entry of the image of any source of run B with two-form
`K` (Supplement `eq:divergence-source-map`): that entry reads only the two-form. -/
theorem sourceMap_fst_eq_quadA_K (ψ : Form0 N (SequenceAverages.N0 T.shift.fine))
    (p : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    (T.shift.sourceMap T.quadB.U (T.quadB.K, ψ, p)).1 = T.quadA.K := rfl

/-- **The term of the data in the residual** (Supplement `eq:parameter-residual`, the first term):
`‖Q₁H₀^B(s)𝔟 - H₀^A(s)𝔟‖_{1,β} ≤ E ‖𝔟‖_{∞,(-1)}`, if the operators with parameters are `E`-close
(assumed here, expected from Supplement `lem:two-run-parameter-operators`). -/
theorem HasCloseOperators.normA_lift₀_data_sub_le (hop : T.HasCloseOperators Yc σ s E)
    (hs : T.IsParameter Yc σ s) (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ) :
    T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val -
      ((T.opsA Yc σ s).H₀ (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟))).val) ≤
      E * T.normData Yc σ 𝔟 := by
  rw [← T.rowsA_rowsOf Yc σ s hs 𝔟]
  exact hop.lift₀ _

/-- **The term of the current in the residual** (Supplement `eq:parameter-residual`, the term
`𝒟_{G̃}𝔰`): `‖Q₁G̃^B(s)𝐉^B - G̃^A(s)𝐉^A‖_{1,β} ≤ E γ`, if the operators with parameters are
`E`-close (assumed here, expected from Supplement `lem:two-run-parameter-operators`). -/
theorem HasCloseOperators.normA_fieldMap_current_sub_le (hop : T.HasCloseOperators Yc σ s E)
    (hs : T.IsParameter Yc σ s) (hE : 0 ≤ E) :
    T.normA (T.shift.fieldMap T.quadB.U (T.famB.force Yc σ s T.quadB T.quadB.J).val -
      (T.famA.force Yc σ s T.quadA T.quadA.J).val) ≤ E * T.γ := by
  rw [T.quadA_J, T.quadB.J_eq_retainedTripleSource]
  exact (hop.green _ hs.isDefinedAtB.lieSource).trans
    (mul_le_mul_of_nonneg_left hs.sourceNorm_enlargement_le hE)

end TwoRunStep

end WilsonLoop

end CoreLean

end
end
