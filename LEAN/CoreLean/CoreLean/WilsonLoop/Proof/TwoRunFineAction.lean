module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TwoConstants

/-!
# The fine action of two runs

For a step of two runs (`TwoRunStep`) the operators with parameters, the gradients of the
potentials, the parameter fields and the functions `f_□` of the cubes of the two runs differ by
`ε_n = (a₀/a_n)^{γ_u}`.

## Main statements

* `TwoRunStep.exists_hasCloseOperators`: Supplement `lem:two-run-parameter-operators`.
* `TwoRunStep.exists_hasCloseGradients`: Supplement `prop:two-run-gradients`.
* `TwoRunStep.exists_hasCloseFields`: Supplement `prop:two-run-parameter-fields`.
* `TwoRunStep.exists_norm_cubeAction_sub_le`, `TwoRunStep.exists_norm_cubeAction_sub_le_complex`:
  the estimates of Supplement `prop:two-run-remainder`(ii), (iii), for the functions of the data
  `𝔟`.

## Implementation notes

* The constants are chosen after the numbers `ν` and before the step, so they do not depend on the
  spacings, the torus, the block size `M`, or the quadruple.  The source lets the constant of
  `lem:two-run-parameter-operators` depend on `L`, `G`, `M_w`, `γ`, `β` and `κ₁`, and the others on
  `L`, `G`, `β` and `κ₁` only.  `exists_twoRunNumbers` (`Proof/TwoRunSelection.lean`) chooses `ν`
  from `L`, `G`, `β`, `M_w` and `κ₁`, with `M_w` at a lower bound which depends on `L`, `G` and `β`;
  with this choice the constants depend on `L`, `G`, `β` and `κ₁` only.  The number `ν.γ` is the
  threshold of the local domains, and the size of the second entry is the field `TwoRunData.γ`.
* **The domains of `prop:two-run-gradients`.**  The representation and the bounds of the sources are
  stated in `Y(σ)` (`HasGradientSources`, `HasGradientBounds`), and their versions near `Z(σ)`,
  which the comparison of the two runs reads, are derived (`HasGradientSources.runA_of_dist`,
  `HasGradientBounds.sourceB`).
* In `prop:two-run-remainder` the field `A` of the unit lattice enters the functions `f_□` through
  the data `𝔟` only.  The statements here are in `𝔟`; `Proof/TwoRunRemainder.lean` has part (i) of
  the proposition and the parts (ii), (iii) in the field `A`.

## References

* Supplement `def:two-run-step`, `lem:two-run-parameter-operators`, `lem:two-run-linearising`,
  `prop:two-run-gradients`, `prop:two-run-parameter-fields`, `lem:artefact-increment`,
  `prop:two-run-remainder`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SequenceAverages SequenceIndex MultiscaleAverages WalkLocal WalkFamilies PairConcrete
  LatticePaths RegularAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The operators with parameters -/

variable (hG ν) in
/-- **Supplement `lem:two-run-parameter-operators`, the operators with parameters of two runs**:
`Q₁H^B(s) - H^A(s)`, `Q₁H₀^B(s) - H₀^A(s)` and the defect of `G̃` are at most `C_po ε_n`.  The
statement on `Π(0, 0, p')` is `SeqDom.IsLocalShift.sourceMap_one_form`, and (T1)-(T3) are fields of
the step (`TwoRunFamilies.IsStepAt.tripleA`, `TwoRunFamilies.IsStepAt.tripleB`).

The differences are the sums of the defects of the terms (`exists_hasSum_lift`,
`exists_hasSum_lift₀`, `exists_hasSum_green`).  What is left is the bound of these sums, as
`WalkTermFamily.IsFamily.hasBlockBound_opParam` bounds the sum of the terms of one run. -/
theorem exists_hasCloseOperators :
    ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → T.HasCloseOperators Yc σ s (C * T.ε) := by
  -- The differences as sums of the defects, which the closeness bounds.
  have _ := @exists_hasSum_lift
  have _ := @exists_hasSum_lift₀
  have _ := @exists_hasSum_green
  sorry

/-! ### The gradients -/

variable (hG ν) in
/-- **The gradients of the two runs in divergence form**, Supplement `prop:two-run-gradients`, the
representation `eq:gradient-representation`. -/
theorem exists_hasGradientSources (hGc : IsClosed G.mats) :
    ∃ r > 0, ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r → T.HasGradientSources Yc σ s A' := by
  -- In run B the function `𝖣` is that of the triple, so upstream's gradient formula applies.
  have _ := @ParameterFamilies.linearise_eq_tripleDcan
  sorry

variable (hG ν) in
/-- **The bounds of the gradients of the two runs**, Supplement `prop:two-run-gradients`,
`eq:two-run-gradients`. -/
theorem exists_hasGradientBounds (hGc : IsClosed G.mats) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r →
          T.HasGradientBounds Yc σ s A' (C * (T.α + T.γ + T.normB A')) := by
  sorry

variable (hG ν) in
/-- **The difference of the gradients of the two runs is a small source**, Supplement
`prop:two-run-gradients`, `eq:two-run-gradient-triple`. -/
theorem exists_hasGradientDefect (hGc : IsClosed G.mats) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r →
          T.HasGradientDefect Yc σ s A' (C * T.ε * (T.α + T.γ + T.normB A')) := by
  -- The defects of the operators bound `e_T(A')` and the difference of the functions `μ₁`, `μ₂`.
  have _ := @exists_hasCloseOperators
  -- The representations and the bounds of the sources, near `Z(σ)`.
  have _ := @HasGradientSources.runA_of_dist
  have _ := @HasGradientBounds.sourceB
  have _ := @HasGradientBounds.runA_of_mem_enlargement
  sorry

theorem HasGradientBounds.mono {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {C C' : ℝ}
    (h : T.HasGradientBounds Yc σ s A' C) (hC : C ≤ C') : T.HasGradientBounds Yc σ s A' C' where
  curlB μ μ' := (h.curlB μ μ').trans hC
  valueB μ := (h.valueB μ).trans hC
  curlA μ μ' x hx := (h.curlA μ μ' x hx).trans hC
  valueA μ x hx := (h.valueA μ x hx).trans hC

theorem HasGradientDefect.mono {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {δ δ' : ℝ}
    (h : T.HasGradientDefect Yc σ s A' δ) (hδ : δ ≤ δ') : T.HasGradientDefect Yc σ s A' δ' := by
  obtain ⟨𝔱, h𝔱, h_eq, h_le⟩ := h
  exact ⟨𝔱, h𝔱, h_eq, h_le.trans hδ⟩

variable (hG ν) in
/-- **Supplement `prop:two-run-gradients`, the gradients of two runs.**  For `α + γ ≤ r_g` and a
`1`-form `A'` of run B with values in `𝔤` and `r = ‖A'‖^B_{1,β₀} ≤ r_g`, the gradients
`𝖭^B(A')` and `𝖭^A(A'')` are in divergence form with sources of the size `α + γ + r`, and the
sources differ by a source of the size `ε_n (α + γ + r)`. -/
theorem exists_hasCloseGradients (hGc : IsClosed G.mats) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r → T.HasCloseGradients Yc σ s A' C := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_hasGradientSources hG ν hGc
  obtain ⟨r₂, hr₂, C₂, hC₂, H₂⟩ := exists_hasGradientBounds hG ν hGc
  obtain ⟨r₃, hr₃, C₃, hC₃, H₃⟩ := exists_hasGradientDefect hG ν hGc
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), max C₂ C₃, le_max_of_le_left hC₂, ?_⟩
  intro T hT Yc σ s hs hre A' hA' hr
  obtain ⟨hT₁, hT₂, hT₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨h₁, h₂, h₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hr
  have h₀ : 0 ≤ T.α + T.γ + T.normB A' :=
    add_nonneg (add_nonneg T.α_nonneg T.γ_nonneg) ((norm_nonneg _).trans (T.norm_smul_le_normB _))
  have hε := T.ε_pos.le
  refine ⟨H₁ T hT₁ Yc σ s hs hre A' hA' h₁, (H₂ T hT₂ Yc σ s hs hre A' hA' h₂).mono ?_,
    (H₃ T hT₃ Yc σ s hs hre A' hA' h₃).mono ?_⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

/-! ### The parameter fields -/

variable (hG ν) in
/-- **The bound of the field of run B**, Supplement `prop:two-run-parameter-fields`, the first
step of the proof (Core `eq:triple-fixed-bounds` at the exponent `β₀`). -/
theorem exists_normB_fieldB_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
        T.normB (T.fieldB Yc σ s 𝔟) ≤ C * (T.normData Yc σ 𝔟 + T.γ) := by
  sorry

variable (hG ν) in
/-- **The field of run B is real** (Supplement `prop:two-run-parameter-fields`): at real parameters
and data in `𝔤` the function `𝓗^B` has values in `𝔤`, because the operators of the triple are real
and the solution of the equation in the ball is unique. -/
theorem exists_fieldB_mem_lie :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ μ x, T.fieldB Yc σ s 𝔟 μ x ∈ G.lie := by
  have _ := @TwoRunFamilies.IsStepAt.opsRealB
  sorry

variable (hG ν) in
/-- **The residual**, Supplement `eq:parameter-residual`: the averaged field of run B is the
function of run A with the source term `𝔣^A - R`, and `‖R‖_{1,β} ≤ C ε_n (α + γ + ‖𝔟‖)`. -/
theorem exists_averagedField_eq_solutionAt (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∃ R : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
        T.normA R.val ≤ C * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟) ∧
        T.averagedField Yc σ s 𝔟 = (T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)
          (T.famA.force Yc σ s T.quadA T.quadA.J - R)).val := by
  -- The averaged field lies in the space of the forms on `Z(σ)`, as the solution of run A does.
  have _ := @averagedField_apply_eq_zero
  -- The defects of `H₀` and `G̃` at the data, at `𝔰` and at the source of the gradient of run B.
  have _ := @exists_hasCloseOperators
  have _ := @SeqDom.IsLocalShift.sourceMap_one_form
  -- The source `Π(K^B, 0, p^B) - (K^A, 0, p^A)` at `A' = A'_B`.
  have _ := @exists_hasCloseGradients
  sorry

variable (hG ν) in
/-- **The function of run A depends on its source term with a bounded rate**, Core
`prop:triple-fixed-points`(iv), `eq:triple-solution-decay`, with the weight `1`, integrated along a
segment of source terms. -/
theorem exists_normA_solutionAt_sub_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∀ R : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ), T.normA R.val ≤ c →
        T.normA ((T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)
          (T.famA.force Yc σ s T.quadA T.quadA.J - R)).val - T.fieldA Yc σ s 𝔟) ≤
            C * T.normA R.val := by
  have _ := @ParameterFamilies.solution_eq_solutionAt
  sorry

variable (hG ν) in
/-- **The average of the moved configuration of run B**, Supplement
`prop:two-run-parameter-fields`: `lem:moved-average` at the field `𝓗^B`. -/
theorem exists_movedAverageAt_fieldB (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
        boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
            T.shift.fine.ef ⁻¹' T.Y →
          MovedAverageAt (h := hS T.A) (m := T.A.mT) (k := T.A.k) G T.quadB.U (a0 T.shift.fine)
            T.spacing (T.fieldB Yc σ s 𝔟) μ y C C := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normB_fieldB_le hG ν
  by_cases hν : 1 ≤ (ν.L - 1) / 2
  swap
  · refine ⟨1, one_pos, 0, le_rfl, fun T ↦ absurd ?_ hν⟩
    have := T.famA.hL
    have := T.numA.L_eq
    omega
  obtain ⟨c₂, C₂, C₃, hc₂, hC₂, hC₃, H₂⟩ := exists_movedAverageAt G hGc ((ν.L - 1) / 2) hν
  refine ⟨min c₁ (min c₂ (c₂ / (2 * (C₁ + 1)))), lt_min hc₁ (lt_min hc₂ (by positivity)),
    max C₂ C₃, le_max_of_le_left hC₂, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle μ y hy
  obtain ⟨hT₁, hT₂, hT₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨hle₁, -, hle₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  -- The plaquettes of `U^B` and the field `a₋₁𝓗^B` are small.
  have hω : T.α * (a0 T.shift.fine / T.spacing) ^ 2 ≤ c₂ := by
    have h₁ : (a0 T.shift.fine / T.spacing) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one ht).2 T.a0_fine_le_spacing)
    have := mul_le_of_le_one_right T.α_nonneg h₁
    linarith [T.γ_nonneg]
  have hX : ‖((a0 T.shift.fine : ℝ) : ℂ) • T.fieldB Yc σ s 𝔟‖ < c₂ := by
    refine ((T.norm_smul_le_normB _).trans (H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁)).trans_lt ?_
    have h₁ : T.normData Yc σ 𝔟 + T.γ ≤ c₂ / (C₁ + 1) := by
      have : c₂ / (C₁ + 1) = c₂ / (2 * (C₁ + 1)) + c₂ / (2 * (C₁ + 1)) := by field_simp; ring
      linarith [T.α_nonneg]
    refine (mul_le_mul_of_nonneg_left h₁ hC₁).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hS : hS T.A = (ν.L - 1) / 2 := by rw [hS, T.numA.L_eq]
  rw [← hS] at H₂
  exact (H₂ (m := T.A.mT) (k := T.A.k) (by have := T.one_le_n; have := T.n_le; omega) T.quadB.U
    T.gauge _ _ T.curvature hω _ _ ha ht _ hX μ y hy).mono ha ht (le_max_left _ _)
      (le_max_right _ _)

variable (hG ν) in
/-- **Supplement `prop:two-run-parameter-fields`, the parameter fields of two runs.**  For
`α + γ ≤ c_pf` and `𝔟` with values in `𝔤` and `‖𝔟‖_{∞,(-1)} ≤ c_pf`, the averaged field
`Y(𝓗^B)` of run B and the field `𝓗^A` of run A differ by at most `C_pf ε_n (α + γ + ‖𝔟‖)` in the
norm `‖·‖_{1,β}`. -/
theorem exists_hasCloseFields (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → T.HasCloseFields Yc σ s 𝔟 C := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normB_fieldB_le hG ν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_movedAverageAt_fieldB hG ν hGc
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_averagedField_eq_solutionAt hG ν hGc
  obtain ⟨c₄, hc₄, C₄, hC₄, H₄⟩ := exists_normA_solutionAt_sub_le hG ν
  obtain ⟨c₅, hc₅, H₅⟩ := exists_fieldB_mem_lie hG ν
  refine ⟨min c₅ (min c₁ (min c₂ (min c₃ (min c₄ (c₄ / (2 * (C₃ + 1))))))), by positivity,
    max C₁ (max C₂ (C₄ * C₃)), le_max_of_le_left hC₁, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle
  obtain ⟨hT, hle⟩ := And.intro (le_min_iff.1 hT) (le_min_iff.1 hle)
  have hmem := H₅ T hT.1 Yc σ s 𝔟 h𝔟 hle.1
  obtain ⟨hT₁, hT₂, hT₃, hT₄, hT₅⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hT.2
  obtain ⟨hle₁, hle₂, hle₃, hle₄, hle₅⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hle.2
  have hd := T.normData_nonneg Yc σ 𝔟
  have hγ := T.γ_nonneg
  have hα := T.α_nonneg
  have hε := T.ε_pos.le
  obtain ⟨R, hR, hY⟩ := H₃ T hT₃ Yc σ s 𝔟 h𝔟 hle₃
  -- The residual is in the ball of the source terms.
  have hRc : T.normA R.val ≤ c₄ := by
    have h₁ : T.α + T.γ + T.normData Yc σ 𝔟 ≤ c₄ / (C₃ + 1) := by
      have : c₄ / (C₃ + 1) = c₄ / (2 * (C₃ + 1)) + c₄ / (2 * (C₃ + 1)) := by field_simp; ring
      linarith
    calc T.normA R.val ≤ C₃ * 1 * (c₄ / (C₃ + 1)) :=
          hR.trans (by gcongr; exact T.ε_le_one)
      _ ≤ c₄ := by
          rw [mul_one, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  refine ⟨hmem, (H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁).trans ?_, fun μ y hy ↦ ?_, ?_⟩
  · gcongr
    exact le_max_left _ _
  · exact (H₂ T hT₂ Yc σ s 𝔟 h𝔟 hle₂ μ y hy).mono (a0_pos _) T.spacing_pos
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _))
  · rw [hY]
    calc _ ≤ C₄ * T.normA R.val := H₄ T hT₄ Yc σ s 𝔟 h𝔟 hle₄ R hRc
      _ ≤ C₄ * (C₃ * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟)) := by gcongr
      _ = C₄ * C₃ * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_of_le_right (le_max_right _ _)

/-! ### The functions of the cubes -/

variable (hG ν) in
/-- **The increment of the blocking artefact at the parameter fields**, Supplement
`prop:two-run-remainder`(ii), from `lem:artefact-increment`: the function `f^B_□` is
`Φ^A_□(Y(𝓗^B))` up to `C M⁴ ε_n`, because
`f^B_□ - Φ^A_□(Y(𝓗^B)) = 𝔞_□(U^B) - 𝔞_□(e^{ia₋₁𝓗^B}U^B)`. -/
theorem exists_norm_cubeAction_sub_phiBox_averagedField_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 - DirectAction.phiBox
          (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k (T.A.ef x))
          T.quadA.U (a0 T.A) (T.averagedField Yc σ s 𝔟)‖ ≤ C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε := by
  -- The bound of `𝓗^B`, which is real, and the average of the moved configuration, whose site
  -- factors then lie in `G`.
  have _ := @exists_hasCloseFields
  sorry

variable (hG ν) in
/-- **The cube function `Φ^A_□` is Lipschitz at the parameter fields**, Supplement
`prop:two-run-remainder`(ii) (the proof of Core `lem:remainder-local`), for the difference of
`Y(𝓗^B)` and `𝓗^A`. -/
theorem exists_norm_phiBox_averagedField_sub_cubeAction_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖DirectAction.phiBox
          (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k (T.A.ef x))
          T.quadA.U (a0 T.A) (T.averagedField Yc σ s 𝔟) -
            T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
          C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε := by
  have _ := @exists_hasCloseFields
  have _ := @DirectAction.phiBox_lipschitz
  sorry

variable (hG ν) in
/-- **Supplement `prop:two-run-remainder`(ii), the functions of the cubes of two runs at real
arguments**: `|f^B_□(s; 𝔟) - f^A_□(s; 𝔟)| ≤ C_rr M⁴ ε_n`. -/
theorem exists_norm_cubeAction_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 -
          T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
            C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ :=
    exists_norm_cubeAction_sub_phiBox_averagedField_le hG ν hGc
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ :=
    exists_norm_phiBox_averagedField_sub_cubeAction_le hG ν hGc
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle q k
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.1 hT
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁ k) (H₂ T hT₂ Yc σ s 𝔟 h𝔟 hle₂ k)).trans_eq ?_)
  ring

variable (hG ν) in
/-- **Supplement `prop:two-run-remainder`(iii), the functions of the cubes of two runs at complex
arguments**: for `|s(Δ)| ≤ ¼ e^{κ₁}` and `𝔟` with values in `𝔤ᶜ`, `‖𝔟‖ ≤ ¼ c_rr`, the difference is
at most `C_rr M⁴ ε_n^{θ_c}`, by (ii) and `lem:two-constants-real`. -/
theorem exists_norm_cubeAction_sub_le_complex (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsParameter Yc σ s → (∀ i ∈ σ, ‖s i‖ ≤ Real.exp ν.κ / 4) →
      (∀ i, i.1.2.1 ∈ T.zB Yc σ → 𝔟 i ∈ G.lieC) → T.normData Yc σ 𝔟 ≤ c / 4 →
      ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 -
          T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
            C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε ^ Complex.twoConstantsExponent := by
  have _ := @exists_norm_cubeAction_sub_le
  sorry

end CoreLean.WilsonLoop.TwoRunStep
