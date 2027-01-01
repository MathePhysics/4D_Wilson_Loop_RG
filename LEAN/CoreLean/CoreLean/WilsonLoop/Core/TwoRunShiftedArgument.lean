module

public import CoreLean.WilsonLoop.Core.ParameterFieldLipschitz

/-!
# The moved field from the shifted argument

In a step of two runs the shifted argument `A'' = Q₁A' + e_T(A')` of Supplement
`eq:shifted-argument` differs from the moved field `Y(T^B(A'))` of `eq:moved-average-field` by
`H^A(s)ν`, with `ν = ν^B - Q^A r₁(T^B(A'))`.  When `ν` solves the linearising equation of run A,
the uniqueness of its solution (Core `prop:triple-fixed-points`) identifies `ν` with `𝖣^A(A'')`,
and then `T^A(A'') = Y(T^B(A'))`: this is `eq:two-run-linearising`.

## Main definitions

* `TwoRunStep.shiftedLinearise`: `ν = ν^B - Q^A r₁(T^B(A'))` on the rows of `Z(σ)` of run A.

## Main statements

* `WalkLocal.mem_retainedTripleFineSpace_iff`: the forms on `Ω_D` are the forms with values in
  `𝔤ᶜ` which vanish off the bonds of `Ω_D`.
* `ParameterFamilies.IsDefinedAt.linearise_add_H_eq`,
  `ParameterFamilies.IsDefinedAt.unshift_add_H_eq`: at a form `X + H(s)ν` with `X` supported in
  `Z(σ)` and `ν` a small solution of `ν = 𝖢(X)` with values in `𝔤ᶜ`, the linearising map is `ν`
  and `T` gives back `X`.
* `TwoRunStep.shiftedArgument_sub_H_eq`: `A'' - H^A(s)(ν^B - Q^A r₁) = Y(T^B(A'))`, for every
  argument, with no smallness.
* `TwoRunStep.linearise_unshift_shiftedArgument_of_remainder`: Supplement `eq:two-run-linearising`,
  given the membership of `Y(T^B(A'))` in the forms on `Z(σ)`, the two radii, and the linearising
  equation of run A at `ν`.
* `TwoRunStep.exists_val_eq_averagedField`: the averaged field `Y(𝓗^B)` is a form on `Z(σ)`.

## Implementation notes

The data `ν^B` of run B live on the rows of `Z(σ)` of run B; they are read in run A by `rowsA`,
the extension by zero followed by the identification of the common layers.  The linearising
equation of run A at `ν` is a hypothesis of the last statement: in the source it follows from
`lem:moved-average`(ii) and the equation of run B.

## References

* Supplement `lem:moved-average`, `eq:moved-average-field`, `lem:two-run-linearising`,
  `eq:shifted-argument`, `eq:two-run-linearising`, `prop:two-run-parameter-fields`.
* Core `def:operator-triple`, `prop:triple-fixed-points`, `prop:parameter-field`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WalkLocal

open Lattices

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

/-- **The forms on `Ω_D`** (`retainedTripleFineSpace`, the range of the compression `π_D`) are the
forms with values in `𝔤ᶜ` which vanish off the bonds of `Ω_D`. -/
theorem mem_retainedTripleFineSpace_iff (Z : Set (Tor (ellT S.L S.mT)))
    {A : Form1 N (SequenceAverages.N0 S)} :
    A ∈ retainedTripleFineSpace hG Z ↔ (∀ μ x, A μ x ∈ G.lieC) ∧
      ∀ μ x, x ∉ SequenceOperators.bondsOf (S.ef ⁻¹' Z) μ → A μ x = 0 := by
  refine ⟨?_, fun ⟨hA, h0⟩ ↦ ⟨A, funext fun μ ↦ funext fun x ↦ ?_⟩⟩
  · rintro ⟨B, rfl⟩
    exact ⟨QLieC.piF1_mem hG _ B, fun μ x hx ↦ by
      simp only [SequenceOperators.piF1, LinearMap.coe_mk, AddHom.coe_mk]
      exact Set.indicator_of_notMem hx _⟩
  simp only [SequenceOperators.piF1, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : x ∈ SequenceOperators.bondsOf (S.ef ⁻¹' Z) μ
  · rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (hA μ x)]
  · rw [Set.indicator_of_notMem hx, h0 μ x hx]

end CoreLean.WalkLocal

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
  {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}

/-- **The linearising map at a solution of its equation** (Core `def:operator-triple`,
uniqueness in `prop:triple-fixed-points`): if `ν` has values in `𝔤ᶜ`, `‖ν‖ ≤ a₃`, and
`ν = 𝖢(X)` for a form `X` supported in `Z(σ)`, then `𝖣(X + H(s)ν) = ν`, provided
`‖X + H(s)ν‖_{∞,(-1)} ≤ a₃`. -/
theorem IsDefinedAt.linearise_add_H_eq (h : E.IsDefinedAt Yc σ s Φ)
    (X : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ))
    {ν : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat}
    (hν : ∀ c, ν c ∈ G.lieC)
    (hνb : retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν ≤ E.a₃)
    (hνe : ν = retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ.U X.val)
    (hA : landauValueNorm (S := T) (fun _ ↦ 1) (-1)
      (X.val + ((E.operators Yc σ s Φ).H ν).val) ≤ E.a₃) :
    E.linearise Yc σ s Φ (X.val + ((E.operators Yc σ s Φ).H ν).val) = ν := by
  obtain ⟨_, _, _, _, _, _, h₃, -, -, -, -, -, -, -, D, -, hD⟩ := h.exists_fixedPointsAt
  have hval : X.val + ((E.operators Yc σ s Φ).H ν).val = (X + (E.operators Yc σ s Φ).H ν).val :=
    rfl
  rw [hval, linearise_eq_tripleDcan, h₃]
  refine tripleDcan_eq_of hD (by rwa [← h₃, ← hval]) hν (h₃ ▸ hνb) ?_
  rwa [add_sub_cancel_right]

/-- **`T(X + H(s)ν) = X`** at a solution `ν` of the linearising equation at `X` (Core
`def:operator-triple`), under the hypotheses of `IsDefinedAt.linearise_add_H_eq`. -/
theorem IsDefinedAt.unshift_add_H_eq (h : E.IsDefinedAt Yc σ s Φ)
    (X : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ))
    {ν : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat}
    (hν : ∀ c, ν c ∈ G.lieC)
    (hνb : retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν ≤ E.a₃)
    (hνe : ν = retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ.U X.val)
    (hA : landauValueNorm (S := T) (fun _ ↦ 1) (-1)
      (X.val + ((E.operators Yc σ s Φ).H ν).val) ≤ E.a₃) :
    E.unshift Yc σ s Φ (X.val + ((E.operators Yc σ s Φ).H ν).val) = X.val := by
  rw [unshift, h.linearise_add_H_eq X hν hνb hνe hA, add_sub_cancel_right]

end ParameterFamilies

namespace TwoRunStep

variable {ν : TwoRunNumbers} (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
  (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
  (A' : Form1 N (SequenceAverages.N0 T.shift.fine))

/-- **`Y(T^B(A')) = Q₁T^B(A') + r₁(T^B(A'))`** (Supplement `eq:moved-average-field`), with the
maps of the step. -/
theorem firstMovedField_unshift_eq :
    firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
        (T.famB.unshift Yc σ s T.quadB A') =
      T.shift.fieldMap T.quadB.U (T.famB.unshift Yc σ s T.quadB A') +
        T.firstRemainderB Yc σ s A' :=
  firstMovedField_eq _ _ _ (Complex.ofReal_ne_zero.2 (a0_pos _).ne')

/-- **The linearising data at the shifted argument**, `ν = ν^B - Q^A r₁(T^B(A'))` with
`ν^B = 𝖣^B(A')`, on the rows of `Z(σ)` of run A (Supplement `lem:two-run-linearising`, proof):
by `eq:two-run-linearising` it is `𝖣^A(A'')`.  The data `ν^B` of run B are read in run A by
`rowsA`. -/
def shiftedLinearise : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat :=
  T.rowsA Yc σ (T.famB.linearise Yc σ s T.quadB A') -
    rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)) T.quadA.U
      (T.firstRemainderB Yc σ s A'))

/-- **The shifted argument minus `H^A(s)ν` is the moved field** (Supplement
`lem:two-run-linearising`, the first display of the proof): with `ν = ν^B - Q^A r₁`
(`shiftedLinearise`), `A'' - H^A(s)ν = Q₁T^B(A') + r₁(T^B(A')) = Y(T^B(A'))` (Supplement
`eq:shifted-argument`, `eq:moved-average-field`).  The identity is algebraic and needs no
smallness. -/
theorem shiftedArgument_sub_H_eq :
    T.shiftedArgument Yc σ s A' - ((T.opsA Yc σ s).H (T.shiftedLinearise Yc σ s A')).val =
      firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
        (T.famB.unshift Yc σ s T.quadB A') := by
  rw [firstMovedField_unshift_eq, ParameterFamilies.unshift, map_sub, shiftedArgument, shiftError,
    shiftedLinearise, map_sub, Submodule.coe_sub]
  abel

/-- **`A'' = Y(T^B(A')) + H^A(s)ν`** (Supplement `lem:two-run-linearising`), the form in which the
uniqueness of the linearising map of run A applies. -/
theorem shiftedArgument_eq_add_H :
    T.shiftedArgument Yc σ s A' =
      firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
          (T.famB.unshift Yc σ s T.quadB A') +
        ((T.opsA Yc σ s).H (T.shiftedLinearise Yc σ s A')).val := by
  rw [← shiftedArgument_sub_H_eq, sub_add_cancel]

/-- **The linearising transformations of two runs** (Supplement `lem:two-run-linearising`,
`eq:two-run-linearising`): at centres and parameters of the step, if the moved field
`Y(T^B(A'))` is a form on `Z(σ)`, `‖A''‖_{∞,(-1)} ≤ a₃`, and `ν = ν^B - Q^A r₁(T^B(A'))` has
values in `𝔤ᶜ`, `‖ν‖_{∞,(-1)} ≤ a₃` and solves the linearising equation of run A at `A''`,
`ν = 𝖢^A(A'' - H^A(s)ν)`, which by `shiftedArgument_sub_H_eq` reads `ν = 𝖢^A(Y(T^B(A')))`, then
`𝖣^A(A'') = ν` and `T^A(A'') = Y(T^B(A'))`.

The source derives the linearising equation at `ν` from `lem:moved-average`(ii) and the equation of
run B, and the radii from the bounds of `lem:moved-average`(iii) and
`lem:two-run-parameter-operators`; here they are hypotheses. -/
theorem linearise_unshift_shiftedArgument_of_remainder (hs : T.IsParameter Yc σ s)
    (hY : ∃ X : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
      X.val = firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (a0 T.shift.fine) (T.famB.unshift Yc σ s T.quadB A'))
    (hA : landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) (T.shiftedArgument Yc σ s A') ≤ T.famA.a₃)
    (hν : ∀ c, T.shiftedLinearise Yc σ s A' c ∈ G.lieC)
    (hνb : retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
      (T.shiftedLinearise Yc σ s A') ≤ T.famA.a₃)
    (hνe : T.shiftedLinearise Yc σ s A' = retainedTripleSetRemainder (S := T.A) (T.zA Yc σ)
      T.quadA.U (firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (a0 T.shift.fine) (T.famB.unshift Yc σ s T.quadB A'))) :
    T.famA.linearise Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
        T.shiftedLinearise Yc σ s A' ∧
      T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
        firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
          (T.famB.unshift Yc σ s T.quadB A') := by
  obtain ⟨X, hX⟩ := hY
  rw [shiftedArgument_eq_add_H, ← hX] at hA ⊢
  rw [← hX] at hνe
  exact ⟨hs.isDefinedAtA.linearise_add_H_eq X hν hνb hνe hA,
    hs.isDefinedAtA.unshift_add_H_eq X hν hνb hνe hA⟩

/-- **The averaged field is a form on `Z(σ)`** when it has values in `𝔤ᶜ` (Supplement
`prop:two-run-parameter-fields`): it vanishes off the bonds of `Z(σ)` by
`averagedField_apply_eq_zero`.  This is the first hypothesis of
`linearise_unshift_shiftedArgument_of_remainder` at `T^B(A') = 𝓗^B`. -/
theorem exists_val_eq_averagedField (𝔟 : LBond T.shift.fine → Mat)
    (h : ∀ μ x, T.averagedField Yc σ s 𝔟 μ x ∈ G.lieC) :
    ∃ X : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
      X.val = T.averagedField Yc σ s 𝔟 :=
  ⟨⟨_, (WalkLocal.mem_retainedTripleFineSpace_iff _).2 ⟨h, fun _ _ hx ↦
    T.averagedField_apply_eq_zero 𝔟 hx⟩⟩, rfl⟩

end TwoRunStep

end CoreLean.WilsonLoop
