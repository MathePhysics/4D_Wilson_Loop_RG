module

public import CoreLean.WilsonLoop.Core.ParameterResidualSolution
public import CoreLean.WilsonLoop.Core.TwoRunShiftedArgument
import CoreLean.ParamFieldT

/-!
# The averaged field of run B as a solution of run A with a translated source

In a step of two runs the field `𝓗^B = T^B(A'_B)` of run B comes from a fixed point of the map
`Φ^B` of Core `eq:triple-map`.  The averaged field `Y(𝓗^B)` is `T^A(A'')` at the shifted argument
`A''` of Supplement `eq:shifted-argument`, and `A'' - 𝔄^A` is a fixed point of the map of run A
with the source `𝔣^A - R`, where `R` is the residual of `A'' - 𝔄^A`.  Hence
`Y(𝓗^B) = 𝓗^A(𝔟; 𝔣^A - R)`: this is the identification in the last step of the proof of Supplement
`prop:two-run-parameter-fields`.

## Main statements

* `ParameterFamilies.IsDefinedAt.linearise_eq_remainder_unshift`: `𝖣(A) = 𝖢(T(A))` for
  `‖A‖_{∞,(-1)} ≤ a₃`.
* `ParameterFamilies.IsDefinedAt.exists_solutionAt_fixedPoint_linearise`: the fixed point of the
  map, the solution, and its linearising data, for one sequence.
* `TwoRunStep.exists_fieldB_fixedPoint_linearise`: the same for the field of run B.
* `TwoRunStep.exists_shiftedPoint_solutionAt_of_residual`: the identification of `Y(𝓗^B)`.

## Implementation notes

The statements are conditional.  The smallness of the lifts and of the source terms, the values in
`𝔤ᶜ`, and the linearising equation of run A are hypotheses; no bound of the residual is proved
here.  The point `A'' - 𝔄^A` is given before the residual, so that `R` can be defined from it.

## References

* Supplement `lem:moved-average`, `eq:moved-average-field`, `lem:two-run-linearising`,
  `eq:shifted-argument`, `eq:two-run-linearising`, `prop:two-run-parameter-fields`,
  `eq:parameter-residual`.
* Core `def:operator-triple`, `eq:triple-map`, `prop:triple-fixed-points`, `prop:parameter-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
  {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}

/-- **The linearising equation in terms of `T`** (Core `def:operator-triple`,
`eq:linearising-equation`): `𝖣(A) = 𝖢(A - H(s)𝖣(A)) = 𝖢(T(A))` at an admissible point, for a form
`A` supported in `Z(σ)` with `‖A‖_{∞,(-1)} ≤ a₃`. -/
theorem IsDefinedAt.linearise_eq_remainder_unshift (h : E.IsDefinedAt Yc σ s Φ)
    (A : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ))
    (hA : landauValueNorm (S := T) (fun _ ↦ 1) (-1) A.val ≤ E.a₃) :
    E.linearise Yc σ s Φ A.val =
      retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ.U (E.unshift Yc σ s Φ A.val) := by
  obtain ⟨_, _, _, _, _, _, h₃, -, -, -, -, -, -, -, D, -, hD⟩ := h.exists_fixedPointsAt
  rw [h₃] at hA
  have hlin : E.linearise Yc σ s Φ A.val = D (0, A) := by
    rw [linearise_eq_tripleDcan, h₃]
    exact tripleDcan_eq_base hD hA
  rw [unshift, hlin]
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hD
  exact (hD.1 A hA).2.1.self_of_nhds

/-- **The solution with a source term, its fixed point, and its linearising data** (Core
`prop:triple-fixed-points`(ii), `def:operator-triple`): at an admissible point, for
`‖H₀(s)𝔟‖_{∞,*} ≤ a₅` and `‖𝔣‖_{∞,*} ≤ a₅/4`, the map `Φ` of Core `eq:triple-map` has a fixed
point `p` with `‖p‖_{∞,*} ≤ a₅`, `T(p + H₀(s)𝔟) = 𝓗(s; 𝔟; 𝔣)`, and
`𝖣(p + H₀(s)𝔟) = 𝖢(𝓗(s; 𝔟; 𝔣))`. -/
theorem IsDefinedAt.exists_solutionAt_fixedPoint_linearise (h : E.IsDefinedAt Yc σ s Φ)
    {𝔟 : LBond T → Mat}
    (hlift : landauFieldNorm Φ.U (fun _ ↦ 1)
      ((E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val ≤ E.a₅)
    (f : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ))
    (hf : landauFieldNorm Φ.U (fun _ ↦ 1) f.val ≤ E.a₅ / 4) :
    ∃ p : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ),
      landauFieldNorm Φ.U (fun _ ↦ 1) p.val ≤ E.a₅ ∧
      tripleFixedMapCan hG _ Φ.U (Φ.K, Φ.ψ, Φ.p) (E.operators Yc σ s Φ) E.a₃
        ((E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)) f p = p ∧
      E.unshift Yc σ s Φ (p + (E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val =
        (E.solutionAt Yc σ s Φ 𝔟 f).val ∧
      E.linearise Yc σ s Φ (p + (E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val =
        retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ.U
          (E.solutionAt Yc σ s Φ 𝔟 f).val := by
  obtain ⟨p, hp, hfix, hsol⟩ := h.exists_solutionAt_fixedPoint hlift f hf
  refine ⟨p, hp, hfix, hsol.symm, ?_⟩
  rw [hsol]
  refine h.linearise_eq_remainder_unshift _ ?_
  obtain ⟨_, _, _, _, _, _, -, h₅, h₄, -⟩ := h.exists_fixedPointsAt
  calc landauValueNorm (S := T) (fun _ ↦ 1) (-1)
        (p + (E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val
      ≤ landauFieldNorm Φ.U (fun _ ↦ 1) (p + (E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val :=
        le_max_left _ _
    _ ≤ E.a₅ + E.a₅ :=
        (landauFieldNorm_add_le _ _ (fun _ ↦ zero_le_one) _ _).trans (add_le_add hp hlift)
    _ ≤ E.a₃ := by linarith

end ParameterFamilies

namespace TwoRunStep

variable {ν : TwoRunNumbers} (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
  (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)

/-- **The field of run B from its fixed point** (Supplement `prop:two-run-parameter-fields`, proof;
Core `prop:triple-fixed-points`(ii), `def:operator-triple`): for `‖𝔄^B‖_{∞,*} ≤ a₅` and
`‖𝔣^B‖_{∞,*} ≤ a₅/4`, with `𝔄^B = H₀^B(s)𝔟` and `𝔣^B = G̃^B(s)𝐉^B`, the map `Φ^B` of Core
`eq:triple-map` has a fixed point `p` with `‖p‖_{∞,*} ≤ a₅`, and `A'_B = p + 𝔄^B` satisfies
`T^B(A'_B) = 𝓗^B` and `𝖣^B(A'_B) = 𝖢^B(𝓗^B)`.  The two bounds are assumed here; the source derives
them from (T1), (T3) and the smallness of the data. -/
theorem exists_fieldB_fixedPoint_linearise (𝔟 : LBond T.shift.fine → Mat)
    (hs : T.IsParameter Yc σ s)
    (hlift : landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1)
      ((T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val ≤ T.famB.a₅)
    (hf : landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1)
      (T.famB.force Yc σ s T.quadB T.quadB.J).val ≤ T.famB.a₅ / 4) :
    ∃ p : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
      landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1) p.val ≤ T.famB.a₅ ∧
      tripleFixedMapCan (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
        (T.quadB.K, T.quadB.ψ, T.quadB.p) (T.opsB Yc σ s) T.famB.a₃
        ((T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟))
        (T.famB.force Yc σ s T.quadB T.quadB.J) p = p ∧
      T.famB.unshift Yc σ s T.quadB
          (p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val = T.fieldB Yc σ s 𝔟 ∧
      T.famB.linearise Yc σ s T.quadB
          (p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val =
        retainedTripleSetRemainder (S := T.shift.fine) (T.zB Yc σ) T.quadB.U
          (T.fieldB Yc σ s 𝔟) := by
  rw [fieldB, ParameterFamilies.solution_eq_solutionAt]
  exact hs.isDefinedAtB.exists_solutionAt_fixedPoint_linearise hlift _ hf

/-- **The averaged field is the solution of run A with the source `𝔣^A - R`** (Supplement
`prop:two-run-parameter-fields`, the fixed point of run A): let `X` be a form of run B with
`T^B(X) = 𝓗^B`, and `A''` its shifted argument (Supplement `eq:shifted-argument`).  Then
`y = A'' - 𝔄^A`, with `𝔄^A = H₀^A(s)𝔟`, is a form on `Z(σ)`, and for its residual
`R = y - Φ^A(y)` (Supplement `eq:parameter-residual`), if `‖𝔄^A‖_{∞,*} ≤ a₅`,
`‖𝔣^A - R‖_{∞,*} ≤ a₅/4` and `‖y‖_{∞,*} ≤ a₅`, then `Y(𝓗^B) = 𝓗^A(𝔟; 𝔣^A - R)`.

Assumed here: the values of `Y(𝓗^B)` and of `ν = ν^B - Q^A r₁` in `𝔤ᶜ`, the bounds
`‖A''‖_{∞,(-1)} ≤ a₃` and `‖ν‖_{∞,(-1)} ≤ a₃` (expected from `lem:two-run-linearising`), and the
linearising equation `ν = 𝖢^A(Y(𝓗^B))` (expected from `lem:moved-average`(ii) and the equation of
run B); the three bounds on `𝔄^A`, `𝔣^A - R` and `y` are also hypotheses. -/
theorem exists_shiftedPoint_solutionAt_of_residual (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (𝔟 : LBond T.shift.fine → Mat) (hs : T.IsParameter Yc σ s)
    (hX : T.famB.unshift Yc σ s T.quadB X = T.fieldB Yc σ s 𝔟)
    (hY : ∀ μ x, T.averagedField Yc σ s 𝔟 μ x ∈ G.lieC)
    (hA : landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) (T.shiftedArgument Yc σ s X) ≤ T.famA.a₃)
    (hν : ∀ c, T.shiftedLinearise Yc σ s X c ∈ G.lieC)
    (hνb : retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
      (T.shiftedLinearise Yc σ s X) ≤ T.famA.a₃)
    (hνe : T.shiftedLinearise Yc σ s X = retainedTripleSetRemainder (S := T.A) (T.zA Yc σ)
      T.quadA.U (T.averagedField Yc σ s 𝔟)) :
    ∃ y : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
      y.val = T.shiftedArgument Yc σ s X -
        ((T.opsA Yc σ s).H₀ (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟))).val ∧
      ∀ R : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
        y - tripleFixedMapCan (S := T.A) hG (T.zA Yc σ) T.quadA.U
          (T.quadA.K, T.quadA.ψ, T.quadA.p) (T.opsA Yc σ s) T.famA.a₃
          ((T.opsA Yc σ s).H₀ (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟)))
          (T.famA.force Yc σ s T.quadA T.quadA.J) y = R →
        landauFieldNorm (S := T.A) T.quadA.U (fun _ ↦ 1)
          ((T.opsA Yc σ s).H₀ (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟))).val ≤ T.famA.a₅ →
        landauFieldNorm (S := T.A) T.quadA.U (fun _ ↦ 1)
          (T.famA.force Yc σ s T.quadA T.quadA.J - R).val ≤ T.famA.a₅ / 4 →
        landauFieldNorm (S := T.A) T.quadA.U (fun _ ↦ 1) y.val ≤ T.famA.a₅ →
        T.averagedField Yc σ s 𝔟 = (T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)
          (T.famA.force Yc σ s T.quadA T.quadA.J - R)).val := by
  obtain ⟨Y, hYv⟩ := T.exists_val_eq_averagedField Yc σ s 𝔟 hY
  have hshift : T.shiftedArgument Yc σ s X =
      (Y + (T.opsA Yc σ s).H (T.shiftedLinearise Yc σ s X)).val := by
    rw [shiftedArgument_eq_add_H, hX, Submodule.coe_add, hYv, averagedField]
  have hun : T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s X) =
      T.averagedField Yc σ s 𝔟 := by
    have key := T.linearise_unshift_shiftedArgument_of_remainder Yc σ s X hs
    rw [hX] at key
    exact (key ⟨Y, hYv⟩ hA hν hνb hνe).2
  refine ⟨Y + (T.opsA Yc σ s).H (T.shiftedLinearise Yc σ s X) -
    (T.opsA Yc σ s).H₀ (rowsOf (T.zA Yc σ) (T.shift.rowMap T.E_eq 𝔟)), ?_, ?_⟩
  · rw [hshift, Submodule.coe_sub]
  · intro R hR hlift hf hy
    have key := hs.isDefinedAtA.unshift_eq_solutionAt_sub_of_residual hlift hf hy hR
    rw [← key, ← hun, hshift]
    exact congrArg (fun A ↦ T.famA.unshift Yc σ s T.quadA (Subtype.val A))
      (sub_add_cancel _ _).symm

end TwoRunStep

end CoreLean.WilsonLoop
