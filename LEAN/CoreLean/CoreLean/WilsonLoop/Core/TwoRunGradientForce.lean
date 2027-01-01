module

public import CoreLean.LAFieldCongrLocal
public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
public import CoreLean.WilsonLoop.Core.ParameterFieldLipschitz

/-!
# The two gradient contributions to the residual of the parameter fields

The residual `R` of Supplement `eq:parameter-residual` contains the difference
`Q₁G̃^B(s)𝖭^B(A') - G̃^A(s)𝖭^A(A'')` of the responses to the gradients of the two runs.  With the
representations `𝖭^B(A') = f^B_{𝔰_N}` and `𝖭^A(A'') = f^A_{𝔰'_N}` of `eq:gradient-representation` it
is the sum of

* `Q₁G̃^B(s)f^B_{𝔰_N} - G̃^A(s)f^A_{Π𝔰_N}`, the defect of the operators `G̃`, and
* `G̃^A(s)(f^A_{Π𝔰_N} - 𝖭^A(A''))`, the response of run A to the defect of the gradients.

## Main statements

* `TwoRunStep.IsParameter.normA_force_source_le`: the bound (T3) of run A, with the norm of the
  source on `Y(σ)`.
* `TwoRunStep.HasGradientSources.lieSourceB`: the source `(K^B, 0, p^B)` has values in `𝔤ᶜ`, and
  `K^B` is antisymmetric.
* `TwoRunStep.HasGradientDefect.normA_force_sub_le`: the second summand is at most `|B_s| δ`.
* `TwoRunStep.HasGradientDefect.normA_fieldMap_force_sub_le`: the sum is at most
  `3EC + |B_s| δ`.

## Implementation notes

The operator `G̃^A(s)` reads its argument at the bonds of `Z(σ)` only.  The representation of the
gradient of run A is used at these bonds and at no others.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`; `prop:two-run-gradients`,
  `eq:gradient-representation`, `eq:two-run-gradient-triple`; `lem:two-run-parameter-operators`.
* Core `def:current`, `def:operator-triple` (T3), `prop:parameter-field`(ii).
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {δ C E : ℝ}

/-- **The bound (T3) of run A, with the norm of the source on `Y(σ)`** (Core `def:operator-triple`):
`‖G̃^A(s)f^A_𝔱‖_{1,β} ≤ |B_s| ‖𝔱‖_{β,1}`, for a source `𝔱` on the whole lattice. -/
theorem IsParameter.normA_force_source_le (hs : T.IsParameter Yc σ s)
    {𝔱 : Form2 N (SequenceAverages.N0 T.A) × Form0 N (SequenceAverages.N0 T.A) ×
      Form1 N (SequenceAverages.N0 T.A)}
    (h𝔱 : RetainedTripleLieSource (S := T.A) G 𝔱) :
    T.normA (T.famA.force Yc σ s T.quadA (retainedTripleSource (S := T.A) T.quadA.U 𝔱)).val ≤
      |ν.Bs| * retainedTripleSetSourceNorm (S := T.A)
        (ParameterFamilies.region T.A T.m T.n Yc σ) T.quadA.U (fun _ ↦ 1) ν.β 𝔱 := by
  exact (T.tripleA Yc σ s hs ν.β (Or.inl rfl)).responseNorm_force_le ν.θ_pos.le h𝔱 fun _ hx ↦
    (ParameterFamilies.plaqIn_of_mem_enlargement T.termsA.three_le T.twelve_le_L hx 0 0).1

/-- **The responses of run A to `f^A_{Π(K^B, 0, p^B)}` and to `𝖭^A(A'')` differ by the response to
`f^A_𝔱`**, for a triple `𝔱` as in Supplement `eq:two-run-gradient-triple`: the operator `G̃^A(s)`
reads the bonds of `Z(σ)` only, where `𝖭^A(A'')` is in divergence form. -/
private theorem HasGradientSources.force_sub_eq (h : T.HasGradientSources Yc σ s A')
    {𝔱 : Form2 N (SequenceAverages.N0 T.A) × Form0 N (SequenceAverages.N0 T.A) ×
      Form1 N (SequenceAverages.N0 T.A)}
    (h𝔱 : ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
      retainedTripleSource (S := T.A) T.quadA.U 𝔱 μ x =
        retainedTripleSource (S := T.A) T.quadA.U
            (T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')) μ x -
          retainedTripleSource (S := T.A) T.quadA.U (T.gradientSourceA Yc σ s A') μ x) :
    T.famA.force Yc σ s T.quadA (retainedTripleSource (S := T.A) T.quadA.U
        (T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A'))) -
      T.famA.force Yc σ s T.quadA
        (T.famA.gradientForm Yc σ s T.quadA (T.shiftedArgument Yc σ s A')) =
      T.famA.force Yc σ s T.quadA (retainedTripleSource (S := T.A) T.quadA.U 𝔱) := by
  simp only [ParameterFamilies.force, ← map_sub]
  refine congrArg _ (compress_congr hG fun μ x hx ↦ ?_)
  have hd : ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A :=
    ⟨_, hx.1, by rw [dist_self]; exact mul_nonneg (by norm_num) (a0_pos T.A).le⟩
  rw [h𝔱 μ x hd, Pi.sub_apply, Pi.sub_apply, h.runA_of_dist hd]

/-- **The last term of the residual** (Supplement `eq:parameter-residual`, in the proof of
`prop:two-run-parameter-fields`), before its minus sign:
`‖G̃^A(s)f^A_{Π(K^B, 0, p^B)} - G̃^A(s)𝖭^A(A'')‖_{1,β} ≤ |B_s| δ`.  The representation of the
gradients and their comparison with the number `δ` are assumed here (expected from
`prop:two-run-gradients`). -/
theorem HasGradientDefect.normA_force_sub_le (hδ : T.HasGradientDefect Yc σ s A' δ)
    (hs : T.IsParameter Yc σ s) (h : T.HasGradientSources Yc σ s A') :
    T.normA ((T.famA.force Yc σ s T.quadA (retainedTripleSource (S := T.A) T.quadA.U
        (T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')))).val -
      (T.famA.force Yc σ s T.quadA
        (T.famA.gradientForm Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))).val) ≤
      |ν.Bs| * δ := by
  obtain ⟨𝔱, hlie, heq, hle⟩ := hδ
  rw [← Submodule.coe_sub, h.force_sub_eq heq]
  exact (hs.normA_force_source_le hlie.1).trans (mul_le_mul_of_nonneg_left hle (abs_nonneg _))

/-- **The source `(K^B, 0, p^B)` of the gradient of run B has values in `𝔤ᶜ`, and `K^B` is
antisymmetric** (Supplement `eq:gradient-representation`), for `A'` with values in `𝔤ᶜ`.  For
`K^B = F(W) - F(U^B) - D A'` this is that of the curvature (Core `def:current`) and of `D A'`, and
`p^B = 𝖭^B(A') - D^* K^B` by the representation of the gradient, which is assumed here (expected
from `prop:two-run-gradients`). -/
theorem HasGradientSources.lieSourceB (h : T.HasGradientSources Yc σ s A')
    (hA : ∀ μ x, A' μ x ∈ G.lieC) :
    RetainedTripleLieSource (S := T.shift.fine) G (T.gradientSourceB Yc σ s A') := by
  have hK (μ ν' : Fin 4) (x : Site (SequenceAverages.N0 T.shift.fine)) :
      (T.gradientSourceB Yc σ s A').1 μ ν' x ∈ G.lieC := by
    have hF (W : Config N (SequenceAverages.N0 T.shift.fine)) :
        curv (aC T.shift.fine) hG W μ ν' x ∈ G.lieC :=
      (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)
    exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (hF _) (hF _))
      (D1_mem_lieC hG (fun κ ↦ T.gauge κ x) (fun κ ↦ hA κ x) fun κ _ ↦ hA κ _)
  refine ⟨hK, fun μ ν' x ↦ ?_, fun _ ↦ (G.lieCSubmodule hG).zero_mem, fun μ x ↦ ?_⟩
  · change curv _ hG _ μ ν' x - curv _ hG _ μ ν' x - D1 _ _ _ μ ν' x =
      -(curv _ hG _ ν' μ x - curv _ hG _ ν' μ x - D1 _ _ _ ν' μ x)
    rw [curv_antisymm _ hG _ ν' μ, curv_antisymm _ hG _ ν' μ]
    simp only [D1]
    abel
  · have hD₀ : D0 (aC T.shift.fine) T.quadB.U
        (0 : Form0 N (SequenceAverages.N0 T.shift.fine)) μ x = 0 := by simp [D0, Dfw, Ad]
    have hN : T.famB.gradientForm Yc σ s T.quadB A' μ x =
        Ds2 (aC T.shift.fine) T.quadB.U (T.gradientSourceB Yc σ s A').1 μ x +
          D0 (aC T.shift.fine) T.quadB.U 0 μ x + (T.gradientSourceB Yc σ s A').2.2 μ x :=
      h.runB μ x
    rw [hD₀, add_zero] at hN
    rw [eq_sub_of_add_eq' hN.symm]
    exact (G.lieCSubmodule hG).sub_mem (gradRep_mem hG _ μ x _)
      (Ds2_mem_lieC hG (fun κ ↦ T.gauge κ _) fun κ _ ↦ ⟨hK κ μ x, hK κ μ _⟩)

/-- **The two gradient terms of the residual** (Supplement `eq:parameter-residual`, in the proof of
`prop:two-run-parameter-fields`), before their minus signs, for `A'` with values in `𝔤ᶜ`:
`‖Q₁G̃^B(s)𝖭^B(A') - G̃^A(s)𝖭^A(A'')‖_{1,β} ≤ 3EC + |B_s| δ`.  Assumed here are the representation,
the bounds and the comparison of the gradients, with the numbers `C` and `δ` (expected from
`prop:two-run-gradients`), and the comparison of the operators with the number `E` (expected from
`lem:two-run-parameter-operators`). -/
theorem HasGradientDefect.normA_fieldMap_force_sub_le (hδ : T.HasGradientDefect Yc σ s A' δ)
    (hs : T.IsParameter Yc σ s) (h : T.HasGradientSources Yc σ s A') (hC : 0 ≤ C)
    (hbound : T.HasGradientBounds Yc σ s A' C) (hE : 0 ≤ E) (hop : T.HasCloseOperators Yc σ s E)
    (hA : ∀ μ x, A' μ x ∈ G.lieC) :
    T.normA (T.shift.fieldMap T.quadB.U (T.famB.force Yc σ s T.quadB
        (T.famB.gradientForm Yc σ s T.quadB A')).val -
      (T.famA.force Yc σ s T.quadA
        (T.famA.gradientForm Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))).val) ≤
      E * (3 * C) + |ν.Bs| * δ := by
  have hB : T.famB.gradientForm Yc σ s T.quadB A' =
      retainedTripleSource (S := T.shift.fine) T.quadB.U (T.gradientSourceB Yc σ s A') :=
    funext₂ h.runB
  have hgreen := (hop.green _ (h.lieSourceB hA)).trans
    (mul_le_mul_of_nonneg_left (hbound.sourceB hC) hE)
  rw [hB, ← sub_add_sub_cancel _ (T.famA.force Yc σ s T.quadA (retainedTripleSource (S := T.A)
    T.quadA.U (T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')))).val]
  exact (retainedTripleResponseNorm_add_le _ _ (fun _ ↦ one_pos) _ _ _).trans
    (add_le_add hgreen (hδ.normA_force_sub_le hs h))

end CoreLean.WilsonLoop.TwoRunStep
