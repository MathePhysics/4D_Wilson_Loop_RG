module

public import CoreLean.WilsonLoop.Core.ParameterRemainderRows
public import CoreLean.WilsonLoop.Core.TwoRunAdmissibleCurvature
public import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
public import CoreLean.WilsonLoop.Core.TwoRunLineariseAnalytic
public import CoreLean.WilsonLoop.Core.TwoRunResidualIdentification
import CoreLean.ParamLocR
import CoreLean.RetainedLandauDivergenceInverse
import CoreLean.WilsonLoop.Core.ParameterLineariseAnalytic
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples

/-!
# The conditions of the shifted argument of run A

In a step of two runs an argument `A'` of run B gives the shifted argument
`A'' = Y(T^B(A')) + H^A(s)ν` of run A, with `ν = ν^B - Q^A r₁(T^B(A'))` (Supplement
`eq:shifted-argument`).  This file proves that `ν` solves the linearising equation of run A, and
that `A''` and `ν` have values in `𝔤ᶜ` and lie in the ball of radius `a₃` where the linearising map
of run A is defined.  For a general small `A'` the conditions on `A''` hold on the bonds of `Y(σ)`.
At the fixed point of run B they hold at every bond, and they are the hypotheses under which
`Y(𝓗^B)` is identified with a solution of run A.

## Main definitions

* `TwoRunStep.HasShiftedBounds`: the conditions in `Y(σ)` at an argument `A'`.
* `TwoRunStep.IsShiftedPoint`: the conditions at an argument `X` with `T^B(X) = 𝓗^B`.

## Main statements

* `TwoRunStep.IsParameter.lineariseB_eq_remainder_unshift`: the linearising equation of run B.
* `TwoRunStep.exists_remainderA_firstMovedField_le`: `𝖢^A(Y(X))` is in `𝔤ᶜ` and quadratically small.
* `TwoRunStep.exists_hasShiftedBounds`: `HasShiftedBounds` at every small `A'` with values in `𝔤ᶜ`.
* `TwoRunStep.exists_hasGradientSources_of_isClosed` gives the divergence form of both gradients
  at such an `A'` for a closed gauge group and small `α`.
* `TwoRunStep.exists_shiftedPoint_conditions`: the fixed point of run B gives an `IsShiftedPoint`.

## Implementation notes

* The source bounds `ν` by `‖ν^B‖ + ‖Q^A r₁‖`.  Here the bound is that of `𝖢^A(Y(T^B(A')))`,
  which is equal to `ν` by `lem:moved-average`(ii) and the linearising equation of run B.
* The smallness of the curvature is the hypothesis `TwoRunStep.HasSmallPlaquettes`.  As in the
  source, it follows from the domains of the families, for `α ≤ 1`, when the cube constant is small
  (`exists_hasShiftedBounds_of_hasSmallCubes`).  The statements about the gradients and the fixed
  point assume that `α` is small, as the source does there.
* Off `Y(σ)` the curvature of `U^B` is not bounded, and `A''` is not bounded there for a general
  `A'`.

## References

* Supplement `def:two-run-step`, `lem:moved-average`, `lem:two-run-linearising`,
  `eq:shifted-argument`, `eq:two-run-linearising`, `prop:two-run-gradients`,
  `prop:two-run-parameter-fields`, `eq:parameter-residual`.
* Core `def:parameter-operators`, `eq:linearising-equation`, `prop:linearising-pair`,
  `prop:triple-fixed-points`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies
open SequenceOperators (bondsOf)

namespace WilsonLoop.TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The linearising equations of the two runs -/

section Linearising

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- **The linearising equation of run B** (Supplement `lem:two-run-linearising`; Core
`eq:linearising-equation`): `𝖣^B(A') = 𝖢^B(T^B(A'))` for a form with values in `𝔤ᶜ` and
`‖A'‖_{∞,(-1)} ≤ a₃`, with no condition on its support. -/
theorem IsParameter.lineariseB_eq_remainder_unshift (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) {A' : Form1 N (SequenceAverages.N0 T.shift.fine)}
    (hA' : ∀ μ x, A' μ x ∈ G.lieC)
    (hle : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ ν.a₃) :
    T.famB.linearise Yc σ s T.quadB A' = retainedTripleSetRemainder (S := T.shift.fine)
      (T.zB Yc σ) T.quadB.U (T.famB.unshift Yc σ s T.quadB A') := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  obtain ⟨hb, hlie⟩ := B.linearising.rowBounds B.rows T.numB T.termsB.three_le hs.isDefinedAtB
  have hrad := B.linearising.a₃_lt
  have hsmall := B.linearising.two_mul_a₃_le
  rw [← T.numB.a₃_eq] at hle hrad hsmall
  rw [← T.numB.L_eq] at hrad hsmall
  exact ParameterFamilies.linearise_eq_remainder_unshift_of_row_bounds
    B.ε_pos B.C₂_nonneg B.C₃_nonneg
    B.linearising.one_le_Bs ν.θ_pos.le hb (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)).bounds
    (fun A hA hsize ↦ (hlie A hA hsize).1) hrad hsmall hA' hle

end Linearising

variable (hG) in
/-- **The size of an argument of run B from its image under `T^B`** (Supplement
`prop:two-run-parameter-fields`, the first step of the proof): if `𝖣^B(X) = 𝖢^B(T^B(X))` and
`T^B(X)` has values in `𝔤ᶜ` and norm at most `c`, then `‖X‖^B_{1,β₀} ≤ 2 ‖T^B(X)‖^B_{1,β₀}`, since
`X = T^B(X) + H^B(s)𝖣^B(X)` and `𝖢^B` is quadratic. -/
theorem exists_normB_le_two_mul_normB_unshift (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
      T.famB.linearise Yc σ s T.quadB X = retainedTripleSetRemainder (S := T.shift.fine)
        (T.zB Yc σ) T.quadB.U (T.famB.unshift Yc σ s T.quadB X) →
      (∀ μ x, T.famB.unshift Yc σ s T.quadB X μ x ∈ G.lieC) →
      T.normB (T.famB.unshift Yc σ s T.quadB X) ≤ c →
        T.normB X ≤ 2 * T.normB (T.famB.unshift Yc σ s T.quadB X) := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  have hε := B.ε_pos
  have hC₂ := B.C₂_nonneg
  refine ⟨min (B.ε / (ν.L + 1)) (1 / (|ν.Bs| * (B.C₂ * (ν.L : ℝ) ^ 2) + 1)), by positivity,
    fun T Yc σ s hs X hlin hY hle ↦ ?_⟩
  set Y := T.famB.unshift Yc σ s T.quadB X with hYdef
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  rw [le_div_iff₀ (by positivity)] at hle₁ hle₂
  have hr : 0 ≤ T.normB Y := T.normB_nonneg Y
  have hu := T.landauValueNorm_le_normB Y
  have hu₀ : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) Y :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hL : (T.shift.fine.L : ℝ) = ν.L := by exact_mod_cast T.numB.L_eq
  have hsize : (T.shift.fine.L : ℝ) * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) Y ≤
      B.ε := by
    rw [hL]
    nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) ν.L)]
  obtain ⟨-, hrem⟩ :=
    (B.linearising.rowBounds B.rows T.numB T.termsB.three_le hs.isDefinedAtB).2 Y hY hsize
  rw [← hlin, hL] at hrem
  have hX : X = Y + ((T.opsB Yc σ s).H (T.famB.linearise Yc σ s T.quadB X)).val :=
    (sub_add_cancel _ _).symm
  calc T.normB X = T.normB (Y + ((T.opsB Yc σ s).H (T.famB.linearise Yc σ s T.quadB X)).val) :=
        congrArg T.normB hX
    _ ≤ T.normB Y + |ν.Bs| * (B.C₂ * (ν.L : ℝ) ^ 2 * T.normB Y ^ 2) := by
        refine (retainedTripleResponseNorm_add_le _ _ (fun _ ↦ one_pos) _ _ _).trans
          (add_le_add le_rfl ((hs.normB_lift_linearise_le X).trans ?_))
        refine mul_le_mul_of_nonneg_left (hrem.trans ?_) (abs_nonneg _)
        gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hle₂ hr]

variable (hG) in
/-- **The averaging remainder of run A at a moved field** (Supplement `lem:two-run-linearising`, the
equation for `ν`): if the plaquettes of `U^B` in `Y` are below the threshold of the averages, then
for a form `X` of run B with values in `𝔤ᶜ` and `‖X‖_{∞,(-1)} ≤ c`,
`𝖢^A(Y(X))` has values in `𝔤ᶜ` and `‖𝖢^A(Y(X))‖_{∞,(-1)} ≤ C ‖X‖²_{∞,(-1)}`.  The field `Y(X)` is
bounded on the bonds of `Y(σ)` only, and `𝖢^A` at the rows of `Z(σ)` reads no other bond. -/
theorem exists_remainderA_firstMovedField_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.HasSmallPlaquettes hGc →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, X μ x ∈ G.lieC) →
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ≤ c →
        (∀ b, retainedTripleSetRemainder (S := T.A) (T.zA Yc σ) T.quadA.U
          (firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine) X)
            b ∈ G.lieC) ∧
        retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
          (retainedTripleSetRemainder (S := T.A) (T.zA Yc σ) T.quadA.U
            (firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
              X)) ≤ C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ^ 2 := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ :=
    exists_firstMovedField_mem_lieC_and_norm_le_of_bondsOf hG ν hGc
  obtain ⟨B⟩ := hν.exists_rowBounds
  have hε := B.ε_pos
  have hC₂ := B.C₂_nonneg
  refine ⟨min c₁ (B.ε / (ν.L * C₁ + 1)), by positivity,
    B.C₂ * (ν.L : ℝ) ^ 2 * C₁ ^ 2, by positivity,
    fun T hT Yc σ s hs X hX hle ↦ ?_⟩
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  rw [le_div_iff₀ (by positivity)] at hle₂
  have hr : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hY := H₁ T hT Yc σ s hs X hle₁
  obtain ⟨X₀, h₀, heq, hle₀⟩ := T.exists_mem_lieC_eqOn_bondsOf Yc σ
    (fun μ x hx ↦ (hY μ x hx).1 hX) (mul_nonneg hC₁ hr) fun μ x hx ↦ (hY μ x hx).2
  rw [ParameterFamilies.remainder_congr (E := T.famA) T.termsA.three_le T.twelve_le_L
    (fun _ _ _ ↦ rfl) heq]
  have hL : (T.A.L : ℝ) = ν.L := by exact_mod_cast T.numA.L_eq
  have hu₀ : 0 ≤ landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X₀ :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  obtain ⟨hmem, hquad⟩ :=
    (B.linearising.rowBounds B.rows T.numA T.termsA.three_le hs.isDefinedAtA).2 X₀ h₀ (by
      rw [hL]
      have := mul_le_mul_of_nonneg_left hle₀ (Nat.cast_nonneg (α := ℝ) ν.L)
      nlinarith)
  refine ⟨hmem, hquad.trans ?_⟩
  rw [hL, mul_assoc _ (C₁ ^ 2), ← mul_pow]
  gcongr

/-! ### The conditions at a small argument -/

/-- **The conditions on the shifted argument in `Y(σ)`** (Supplement `lem:two-run-linearising`,
`eq:shifted-argument`, `eq:two-run-linearising`), with the constant `C`: the equation and the bound
of `ν = ν^B - Q^A r₁(T^B(A'))`, and the values and the bounds of `Y(T^B(A'))` and of
`A'' = Y(T^B(A')) + H^A(s)ν` on the bonds of `Y(σ)`. -/
structure HasShiftedBounds (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (A' : Form1 N (SequenceAverages.N0 T.shift.fine)) (C : ℝ) : Prop where
  /-- `ν = 𝖢^A(Y(T^B(A')))`. -/
  linearise_eq : T.shiftedLinearise Yc σ s A' = retainedTripleSetRemainder (S := T.A) (T.zA Yc σ)
    T.quadA.U (firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (a0 T.shift.fine) (T.famB.unshift Yc σ s T.quadB A'))
  /-- `ν` has values in `𝔤ᶜ`. -/
  linearise_mem : ∀ b, T.shiftedLinearise Yc σ s A' b ∈ G.lieC
  /-- `‖ν‖_{∞,(-1)} ≤ C ‖A'‖²_{∞,(-1)}`. -/
  norm_linearise_le : retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
    (T.shiftedLinearise Yc σ s A') ≤
      C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ^ 2
  /-- `Y(T^B(A'))` has values in `𝔤ᶜ` on the bonds of `Y(σ)`. -/
  movedField_mem : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, firstMovedField (h := hS T.A)
    (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine) (T.famB.unshift Yc σ s T.quadB A') μ x ∈
      G.lieC
  /-- `A''` has values in `𝔤ᶜ` on the bonds of `Y(σ)`. -/
  argument_mem : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.shiftedArgument Yc σ s A' μ x ∈ G.lieC
  /-- `a_n ‖A''‖ ≤ C ‖A'‖_{∞,(-1)}` on the bonds of `Y(σ)`. -/
  norm_argument_le : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ,
    T.spacing * ‖T.shiftedArgument Yc σ s A' μ x‖ ≤
      C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A'

variable (hG) in
/-- **The shifted argument of a small form** (Supplement `lem:two-run-linearising`): if the
plaquettes of `U^B` in `Y` are below the threshold of the averages, then for a form `A'` of run B
with values in `𝔤ᶜ` and `‖A'‖_{∞,(-1)} ≤ c`, with no condition on its support, the conditions
`HasShiftedBounds` hold with a constant which depends on the numbers of the step only. -/
theorem exists_hasShiftedBounds (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.HasSmallPlaquettes hGc →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ c →
          T.HasShiftedBounds Yc σ s A' C := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, 0, le_rfl, fun T ↦ (h.false T).elim⟩
  have ha₃ := T₀.a₃_pos
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ :=
    exists_firstMovedField_mem_lieC_and_norm_le_of_bondsOf hG ν hGc
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_remainderA_firstMovedField_le hG hGc hν
  obtain ⟨K, hK, HK⟩ := IsLinearising.exists_analyticAt_lineariseB hν
  have hB := abs_nonneg ν.Bs
  refine ⟨min (min (c₁ / 2) (c₂ / 2)) (min (min (ν.a₃ / 2) 1) (1 / (|ν.Bs| * K + 1))),
    by positivity, max (4 * C₂) (2 * C₁ + |ν.Bs| * (4 * C₂)), by positivity, ?_⟩
  intro T hT Yc σ s hs A' hA' hle
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅⟩ : (_ ∧ _) ∧ (_ ∧ _) ∧ _ := by
    simpa only [le_min_iff] using hle
  set r := landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A'
  have hr : 0 ≤ r := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hlt : r < ν.a₃ := by linarith
  -- `T^B(A')` has values in `𝔤ᶜ` and is small
  have hlin : retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
      (T.famB.linearise Yc σ s T.quadB A') ≤ K * r ^ 2 := by
    have h := (HK T Yc σ s hs A' (by
      rwa [retainedLieProjection_self (S := T.shift.fine) hG ⟨A', hA'⟩])).2
    rw [retainedLieProjection_self (S := T.shift.fine) hG ⟨A', hA'⟩] at h
    exact h
  set r₁ := landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1)
    (T.famB.unshift Yc σ s T.quadB A')
  have hmem : ∀ μ x, T.famB.unshift Yc σ s T.quadB A' μ x ∈ G.lieC := fun μ x ↦
    (G.lieCSubmodule hG).sub_mem (hA' μ x)
      (((mem_retainedTripleFineSpace_iff _).1 (Subtype.prop _)).1 μ x)
  have hB₂ : r₁ ≤ 2 * r :=
    hs.landauValueNorm_unshift_le hlin (by
      have := (le_div_iff₀ (by positivity : 0 < |ν.Bs| * K + 1)).1 hle₅
      linarith)
  have hB₀ : 0 ≤ r₁ := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  -- the equation, the values and the bound of `ν`
  have heq := T.shiftedLinearise_eq_remainder Yc σ s A' hs
    (hs.lineariseB_eq_remainder_unshift hν hA' hlt.le)
  obtain ⟨hνm, hνb⟩ := H₂ T hT Yc σ s hs _ hmem (by linarith)
  rw [← heq] at hνm hνb
  have hνb' : retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
      (T.shiftedLinearise Yc σ s A') ≤ 4 * C₂ * r ^ 2 :=
    hνb.trans (by
      calc _ ≤ C₂ * (2 * r) ^ 2 := by gcongr
        _ = _ := by ring)
  have hY := H₁ T hT Yc σ s hs (T.famB.unshift Yc σ s T.quadB A') (by linarith)
  refine ⟨heq, hνm, hνb'.trans (by gcongr; exact le_max_left _ _), fun μ x hx ↦ (hY μ x hx).1 hmem,
    fun μ x hx ↦ ?_, fun μ x hx ↦ ?_⟩
  · rw [shiftedArgument_eq_add_H]
    exact (G.lieCSubmodule hG).add_mem ((hY μ x hx).1 hmem)
      (((mem_retainedTripleFineSpace_iff _).1 (Subtype.prop _)).1 μ x)
  · have hT1 := ((T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds.lift _
      (retainedLinearisingWeight_one _ ν.θ_pos.le) _ hνm).1
    have hν₀ := retainedTripleSetLayerNorm_nonneg (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (T.shiftedLinearise Yc σ s A')
    have hH : T.spacing * ‖((T.opsA Yc σ s).H (T.shiftedLinearise Yc σ s A')).val μ x‖ ≤
        |ν.Bs| * (4 * C₂) * r := by
      refine (le_add_of_nonneg_right (by positivity)).trans ((T.sample_le_normA _ μ 0 x x).trans
        (hT1.trans ((mul_le_mul (le_abs_self _) hνb' hν₀ hB).trans ?_)))
      have : r ^ 2 ≤ r := by nlinarith
      rw [mul_assoc |ν.Bs|]
      gcongr
    rw [shiftedArgument_eq_add_H]
    calc _ ≤ C₁ * r₁ + |ν.Bs| * (4 * C₂) * r := by
          refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) T.spacing_pos.le).trans ?_
          rw [mul_add]
          exact add_le_add (hY μ x hx).2 hH
      _ ≤ (2 * C₁ + |ν.Bs| * (4 * C₂)) * r := by
          nlinarith [mul_le_mul_of_nonneg_left hB₂ hC₁]
      _ ≤ _ := by gcongr; exact le_max_right _ _

variable (hG) in
/-- **The shifted argument of a small form, for `α ≤ 1`** (Supplement `lem:two-run-linearising`):
when the cube constant of the numbers is small for the averages, `exists_hasShiftedBounds` holds for
every step, since the admissibility of `def:two-run-step`(ii) makes the curvature of `U^B` small. -/
theorem exists_hasShiftedBounds_of_hasSmallCubes {hGc : IsClosed G.mats}
    (hν : ν.IsLinearising hG) (hν' : ν.HasSmallCubes G hGc) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν)
      (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ c →
          T.HasShiftedBounds Yc σ s A' C := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_hasShiftedBounds hG hGc hν
  exact ⟨c, hc, C, hC, fun T ↦ H T (T.hasSmallPlaquettes_of_hasSmallCubes hν')⟩

variable (hG) in
/-- **Divergence form of both gradients for a closed gauge group** (Supplement
`prop:two-run-gradients`, `eq:gradient-representation`). A single positive radius bounds both
`α` and `‖A'‖^B_{1,β₀}`. Complex parameters and `𝔤ᶜ`-valued arguments are allowed. The shifted
bounds and the plaquette threshold supply the local hypotheses on `A''` and `Ũ` in
`IsParameter.hasGradientSources_of_isLinearising`. -/
theorem exists_hasGradientSources_of_isClosed (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        T.normB A' ≤ c → T.HasGradientSources Yc σ s A' := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, fun T ↦ (h.false T).elim⟩
  have ha₃ := T₀.a₃_pos
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_hasShiftedBounds hG hGc hν
  have hc₂ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min c₁ (averageThreshold G hGc ν.L)) (ν.a₃ / 2 / (C₁ + 1)), by positivity,
    fun T hT Yc σ s hs A' hA' hle ↦ ?_⟩
  obtain ⟨⟨-, hT⟩, -⟩ : (_ ∧ _) ∧ _ := by simpa only [le_min_iff] using hT
  have hT := T.hasSmallPlaquettes_of_α_le hT
  obtain ⟨⟨hle₁, -⟩, hle₂⟩ : (_ ∧ _) ∧ _ := by simpa only [le_min_iff] using hle
  rw [le_div_iff₀ (by positivity)] at hle₂
  have hr : 0 ≤ T.normB A' := T.normB_nonneg A'
  have hu := T.landauValueNorm_le_normB A'
  have h := H₁ T hT Yc σ s hs A' hA' (hu.trans hle₁)
  have hsmall : C₁ * T.normB A' ≤ ν.a₃ / 2 ∧ T.normB A' ≤ ν.a₃ / 2 := by
    constructor <;> nlinarith [mul_nonneg hC₁ hr]
  refine hs.hasGradientSources_of_isLinearising hν hA' ?_ (fun μ x hx ↦ ?_) h.argument_mem
    (half_pos ha₃).le (half_lt_self ha₃) fun μ x hx ↦ (h.norm_argument_le μ x hx).trans
      ((mul_le_mul_of_nonneg_left hu hC₁).trans hsmall.1)
  · exact (hu.trans hsmall.2).trans_lt (half_lt_self ha₃)
  · obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
    exact hT.quadA_mem_carrier_of_boxR μ y (hs.boxR_subset_of_mem_bondsOf hx)

variable (hG) in
/-- Supplement `prop:two-run-gradients`, `eq:gradient-representation` for closed connected
groups, with the same radius as in `exists_hasGradientSources_of_isClosed`. -/
@[deprecated exists_hasGradientSources_of_isClosed +typeChanged (since := "2027-01-01"),
  deprecated_arg hconn _hconn (since := "2027-01-01")]
theorem exists_hasGradientSources_of_isLinearising (hGc : IsClosed G.mats)
    (_hconn : IsConnected (G.carrier : Set Matˣ)) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        T.normB A' ≤ c → T.HasGradientSources Yc σ s A' :=
  exists_hasGradientSources_of_isClosed hG hGc hν

/-! ### The conditions at the fixed point of run B -/

/-- **The conditions of the shifted point** (Supplement `prop:two-run-parameter-fields`, proof): the
form `X` of run B has `T^B(X) = 𝓗^B`, and its shifted argument `A''` and its `ν = ν^B - Q^A r₁` lie
in the ball of radius `a₃` in which the linearising map of run A is defined.  The fields from
`unshift_eq` on are the hypotheses of `exists_shiftedPoint_solutionAt_of_residual`. -/
structure IsShiftedPoint (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (𝔟 : LBond T.shift.fine → Mat) (X : Form1 N (SequenceAverages.N0 T.shift.fine)) (C : ℝ) :
    Prop where
  /-- `‖X‖^B_{1,β₀} ≤ C (γ + ‖𝔟‖_{∞,(-1)})`. -/
  normB_le : T.normB X ≤ C * (T.γ + T.normData Yc σ 𝔟)
  /-- `‖A''‖_{∞,(-1)} ≤ C (γ + ‖𝔟‖_{∞,(-1)})`. -/
  norm_argument_le : landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) (T.shiftedArgument Yc σ s X) ≤
    C * (T.γ + T.normData Yc σ 𝔟)
  /-- `T^B(X) = 𝓗^B`. -/
  unshift_eq : T.famB.unshift Yc σ s T.quadB X = T.fieldB Yc σ s 𝔟
  /-- `Y(𝓗^B)` has values in `𝔤ᶜ`. -/
  averagedField_mem : ∀ μ x, T.averagedField Yc σ s 𝔟 μ x ∈ G.lieC
  /-- `‖A''‖_{∞,(-1)} ≤ a₃`. -/
  argument_le_a₃ : landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) (T.shiftedArgument Yc σ s X) ≤
    T.famA.a₃
  /-- `ν` has values in `𝔤ᶜ`. -/
  linearise_mem : ∀ c, T.shiftedLinearise Yc σ s X c ∈ G.lieC
  /-- `‖ν‖_{∞,(-1)} ≤ a₃`. -/
  linearise_le_a₃ : retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
    (T.shiftedLinearise Yc σ s X) ≤ T.famA.a₃
  /-- `ν = 𝖢^A(Y(𝓗^B))`. -/
  linearise_eq : T.shiftedLinearise Yc σ s X = retainedTripleSetRemainder (S := T.A) (T.zA Yc σ)
    T.quadA.U (T.averagedField Yc σ s 𝔟)

/-- The bonds of `Z(σ)` are bonds of `Y(σ)` (Core `def:parameter-operators`(i)). -/
theorem bondsOf_zA_subset (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (μ : Fin 4) :
    bondsOf (T.A.ef ⁻¹' T.zA Yc σ) μ ⊆ bondsOf (T.sitesA Yc σ) μ := by
  have hsub {z : Site (SequenceAverages.N0 T.A)} (hz : T.A.ef z ∈ T.zA Yc σ) :
      z ∈ T.sitesA Yc σ := by
    obtain ⟨q, -, hq, hz⟩ := ZSigma_site hz
    exact hq (enl_mono q (by norm_num) hz)
  exact fun x hx ↦ ⟨hsub hx.1, hsub hx.2⟩

/-- A form on the bonds of `Z(σ)` which is bounded in `Y(σ)` is bounded everywhere. -/
private theorem landauValueNorm_le_of_mem_fineSpace (T : TwoRunStep hG ν)
    (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
    {X : Form1 N (SequenceAverages.N0 T.A)}
    (hX : X ∈ retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ)) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.spacing * ‖X μ x‖ ≤ r) :
    landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X ≤ r := by
  refine landauValueNorm_le _ _ _ fun μ x ↦ ?_
  simp only [landauSiteWeight, T.vectorBlockSpacing_A, neg_neg, Real.rpow_one, one_mul]
  by_cases hx : x ∈ bondsOf (T.A.ef ⁻¹' T.zA Yc σ) μ
  · exact hle μ x (T.bondsOf_zA_subset Yc σ μ hx)
  · rwa [((mem_retainedTripleFineSpace_iff _).1 hX).2 μ x hx, norm_zero, mul_zero]

variable (hG) in
/-- **The fixed point of run B and the conditions of its shifted point** (Supplement
`prop:two-run-parameter-fields`, proof; `lem:two-run-linearising`; Core `prop:triple-fixed-points`):
for `α + γ ≤ c` and data with values in `𝔤ᶜ` at the rows of `Z(σ)` and `‖𝔟‖_{∞,(-1)} ≤ c`, the map
`Φ^B` of Core `eq:triple-map` has a fixed point `p` such that `X = p + H₀^B(s)𝔟` satisfies
`IsShiftedPoint`.  Parameters and data may be complex. -/
theorem exists_shiftedPoint_conditions (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsParameter Yc σ s → (∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC) → T.normData Yc σ 𝔟 ≤ c →
      ∃ p : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
        tripleFixedMapCan (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
          (T.quadB.K, T.quadB.ψ, T.quadB.p) (T.opsB Yc σ s) T.famB.a₃
          ((T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟))
          (T.famB.force Yc σ s T.quadB T.quadB.J) p = p ∧
        T.IsShiftedPoint Yc σ s 𝔟 (p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val C := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, 0, le_rfl, fun T ↦ (h.false T).elim⟩
  have ha₃ := T₀.a₃_pos
  have ha₅ := T₀.a₅_pos
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normB_fieldB_le_of_mem_lieC hG ν
  obtain ⟨c₂, hc₂, H₂⟩ := exists_normB_le_two_mul_normB_unshift hG hν
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_hasShiftedBounds hG hGc hν
  have hB := abs_nonneg ν.Bs
  -- a number below every threshold, for the size `2 C₁ (γ + ‖𝔟‖)` of `X`
  set ρ := min (min c₂ c₃) (min 1 (ν.a₃ / (C₃ + 1))) with hρ
  have hρ₀ : 0 < ρ := by positivity
  have hc₄ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min c₁ (averageThreshold G hGc ν.L))
    (min (ν.a₅ / (4 * (|ν.Bs| + 1))) (ρ / (4 * (C₁ + 1)))), by positivity,
    max (2 * C₁) (C₃ * (2 * C₁)), by positivity, ?_⟩
  intro T hT Yc σ s 𝔟 hs h𝔟 hle
  obtain ⟨⟨hT₁, hT₃⟩, hT₄, hT₅⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨⟨hle₁, -⟩, hle₄, hle₅⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  rw [le_div_iff₀ (by positivity)] at hT₄ hT₅ hle₄ hle₅
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hd := T.normData_nonneg Yc σ 𝔟
  -- the lift of the data and the source term are small
  have hlift : landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1)
      ((T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟)).val ≤ T.famB.a₅ := by
    rw [T.numB.a₅_eq]
    have h := ((T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)).bounds.lift _
      (retainedLinearisingWeight_one _ ν.θ_pos.le) (rowsOf (T.zB Yc σ) 𝔟)
      fun b ↦ h𝔟 b.val b.property).2
    refine (retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _).trans (h.trans ?_)
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) hd).trans ?_
    nlinarith
  have hforce : landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1)
      (T.famB.force Yc σ s T.quadB T.quadB.J).val ≤ T.famB.a₅ / 4 := by
    rw [T.numB.a₅_eq]
    refine (retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _).trans
      (hs.normB_force_le.trans ?_)
    nlinarith
  obtain ⟨p, -, hfix, hun, hlin⟩ := T.exists_fieldB_fixedPoint_linearise Yc σ s 𝔟 hs hlift hforce
  refine ⟨p, hfix, ?_⟩
  set X := p + (T.opsB Yc σ s).H₀ (rowsOf (T.zB Yc σ) 𝔟) with hX
  -- the sizes of `𝓗^B` and of `X`
  have hfield := H₁ T hT₁ Yc σ s 𝔟 hs h𝔟 hle₁
  have hsum : 2 * (C₁ * (T.normData Yc σ 𝔟 + T.γ)) ≤ ρ := by nlinarith
  have hfield₀ : 0 ≤ T.normB (T.fieldB Yc σ s 𝔟) := T.normB_nonneg _
  have hρ₂ : ρ ≤ c₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₃ : ρ ≤ c₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₁ : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρa : ρ * (C₃ + 1) ≤ ν.a₃ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hXn : T.normB X.val ≤ 2 * (C₁ * (T.normData Yc σ 𝔟 + T.γ)) := by
    have h := H₂ T Yc σ s hs X.val (by rw [hlin, hun]) (by
      rw [hun]
      exact ((mem_retainedTripleFineSpace_iff _).1 (Subtype.prop _)).1) (by rw [hun]; linarith)
    rw [hun] at h
    linarith
  have hXr : T.normB X.val ≤ ρ := hXn.trans hsum
  have hX₀ : 0 ≤ T.normB X.val := T.normB_nonneg _
  have hu := T.landauValueNorm_le_normB X.val
  have hu₀ : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X.val :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hb := H₃ T (T.hasSmallPlaquettes_of_α_le (by linarith)) Yc σ s hs X.val
    ((mem_retainedTripleFineSpace_iff _).1 X.2).1
    (hu.trans (hXr.trans hρ₃))
  have hYmem : ∀ μ x, T.averagedField Yc σ s 𝔟 μ x ∈ G.lieC := fun μ x ↦ by
    by_cases hx : x ∈ bondsOf (T.sitesA Yc σ) μ
    · have := hb.movedField_mem μ x hx
      rwa [hun] at this
    · rw [T.averagedField_apply_eq_zero 𝔟 fun h ↦ hx (T.bondsOf_zA_subset Yc σ μ h)]
      exact (G.lieCSubmodule hG).zero_mem
  have hAmem : T.shiftedArgument Yc σ s X.val ∈
      retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ) := by
    obtain ⟨Y, hY⟩ := T.exists_val_eq_averagedField Yc σ s 𝔟 hYmem
    rw [shiftedArgument_eq_add_H, hun, ← averagedField, ← hY]
    exact add_mem Y.2 (Subtype.prop _)
  have hA := T.landauValueNorm_le_of_mem_fineSpace Yc σ hAmem (mul_nonneg hC₃ hX₀)
    fun μ x hx ↦ (hb.norm_argument_le μ x hx).trans (mul_le_mul_of_nonneg_left hu hC₃)
  have hCr : C₃ * T.normB X.val ≤ ν.a₃ := by
    nlinarith [mul_le_mul_of_nonneg_left hXr hC₃]
  exact
    { normB_le := hXn.trans (by
        calc _ = 2 * C₁ * (T.γ + T.normData Yc σ 𝔟) := by ring
          _ ≤ _ := by gcongr; exact le_max_left _ _)
      norm_argument_le := hA.trans (by
        calc _ ≤ C₃ * (2 * (C₁ * (T.normData Yc σ 𝔟 + T.γ))) := by gcongr
          _ = C₃ * (2 * C₁) * (T.γ + T.normData Yc σ 𝔟) := by ring
          _ ≤ _ := by gcongr; exact le_max_right _ _)
      unshift_eq := hun
      averagedField_mem := hYmem
      argument_le_a₃ := T.numA.a₃_eq ▸ hA.trans hCr
      linearise_mem := hb.linearise_mem
      linearise_le_a₃ := by
        rw [T.numA.a₃_eq]
        refine hb.norm_linearise_le.trans ((mul_le_mul_of_nonneg_left ?_ hC₃).trans hCr)
        nlinarith
      linearise_eq := by
        have := hb.linearise_eq
        rwa [hun] at this }

end WilsonLoop.TwoRunStep

end CoreLean
