module

public import CoreLean.WilsonLoop.Proof.StepDensity
public import CoreLean.WilsonLoop.Proof.StepNumbers

/-!
# Thresholds on the constants of the construction — [WL] `app:constants`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `app:constants`) fixes the
constants of the construction in stages, "so that a constant of a stage depends only on the
constants of the earlier stages.  Every condition of the paper is then of one of two kinds, a lower
bound on a quantity of its own stage in terms of earlier ones, or an upper bound on a quantity of a
later stage in terms of earlier ones, and conditions of both kinds are met by taking each quantity
large or small enough when its stage comes."

This file states that order for the constants which [WL] chooses large: a *threshold*
(`WLThresholds`) is a lower bound for each of them, in terms of the constants of the earlier
stages.  An estimate of [WL] holds for the constants beyond a threshold which it chooses, and the
construction exists with constants beyond every threshold; two estimates are combined at the
supremum of their thresholds (`WLThresholds.admits_sup`).  The conditions of [WL] which are
explicit in the constants are the predicate `WLConstantConditions`
(`Proof/ConstantConditions.lean`).

## Main definitions

* `StageFiveConstants`: the constants of the stages 0 to 5 as Lean has them, on which a threshold
  of stage 6 may depend; `StageFiveConstants.of` reads them off the constants of a construction.
* `WLThresholds`: a threshold `κ ≥ κ⁰` of the rate, a threshold `M ≥ L^{m⁰(κ)}` of the block size
  which grows at most polynomially in `κ`, and thresholds of stage 6: `A₁ ≤ ρ⁰ A₀`, `A₀ ≥ A₀⁰`,
  `A₁ ≥ A₁⁰`, `C^α_0 ≥ C^{α,0}_0`.
* `WLThresholds.Admits`: the constants are beyond the threshold.

## Main statements

* `WLThresholds.admits_sup`: the constants are beyond the supremum of two thresholds iff they are
  beyond both.

## Implementation notes

* **Which constants have a threshold.**  Those which [WL] chooses large and for which a lower
  bound is in numbers not yet defined in Lean: the rate `κ` (stage 3: `κ ≥ κ_Δ`; the explicit
  bounds are in `WLConstantConditions`), the block size `M` (stage 3: `M ≥ M_*(κ₁)`,
  `M ≥ M''(κ, B_r)` and the other lower bounds of the Core and of the Supplement, the rate `κ₁` of
  the localisation parameters being chosen in terms of `κ`), and the constants `A₀`, `A₁`,
  `C^α_0` of stage 6, "each bounded below in terms of the stages 0–5, and with `A₁ / A₀` small"
  (`K_B A₁ ≤ 3 c₈ A₀`).  The constants which [WL] computes (stage 4: `E₀`, `ᾱ₀`, `ᾱ₁`) have no
  threshold: a condition on their values is a field of `WLConstantConditions` or a debt listed
  there.  The bounds `ε₁`, `ε^f` of stage 5 and the coupling of stage 6 are not constants of the
  Lean structures; their conditions are conditions on `γ`.
* **The growth of the threshold of the block size.**  The condition `e^{-2κ} S' ≤ 1/2` of the
  recursion of two runs (`WLConstantConditions.exp_mul_twoRunSum_le`) bounds the radius `ᾱ₀` of
  the regular terms from below in terms of `κ`, and the value of `ᾱ₀` decreases as a power of `M`
  (Core `thm:small-field-step`).  [WL] meets it "on increasing `κ` with the polynomial block
  choice" (`app:conditions`, stage 3), "since `M` grows at most polynomially" (Supplement
  `sec:age-weights`).  A threshold of the block size carries this bound
  (`WLThresholds.exists_m_le`); without it the construction would not exist beyond every
  threshold.
* **Thresholds and the settings.**  In Lean the block size `M = L^e` is a number of the setting
  `P` (`ZeroCouplingSetting`), large in `ZeroCouplingSetting.wlRegime` in terms of the log radius
  and the numbers of `thm:minimiser` of `P`, and the rate `κ` is chosen after `P`.  So the
  statements quantify a threshold before the setting, as a function of the log radius and the
  numbers of `thm:minimiser` (which [WL] fixes at stage 2): a threshold `κ⁰` which could depend on
  `M` would not be met at a given `M`.

## References

* [WL] `app:constants`, `app:conditions`.
* Core `sec:constants`, `def:block-size`, `thm:small-field-step`, `def:admissible`.
* Supplement `sec:age-weights`, `lem:two-run-recursion`, `prop:two-run-step`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- **The constants of the stages 0 to 5 of [WL] `app:constants`, as Lean has them**: the
exponents and the softness `κ_s` (stage 0), the numbers of Core `lem:old-tests` (stage 2), the rate
`κ`, the numbers `θ`, `ρ̄` of the collection and the exponents of the block sizes `M = L^m`,
`M₂ = L^{eM₂}`, `M_c = L^{eMc}` (stage 3), the constants of the terms and the number `C_* M⁶ C₉`
of the coefficients with a reference length (stage 4).  A threshold of stage 6 is a function of
them (`WLThresholds`). -/
structure StageFiveConstants where
  /-- Stage 0: the exponents. -/
  exponents : ConstructionExponents
  /-- Stage 0: the softness `κ_s`. -/
  κs : ℝ
  /-- Stage 2: the numbers of Core `lem:old-tests`. -/
  O : OldTestsConstants
  /-- Stage 3: the rate `κ` of the terms. -/
  κ : ℝ
  /-- Stage 3: the number `θ` of the collection. -/
  θ : ℝ
  /-- Stage 3: the numbers `(ρ̄₀, ρ̄₁, ρ̄₂)` of the collection. -/
  ρbar : ℝ × ℝ × ℝ
  /-- Stage 3: the exponent of the block size `M = L^m`. -/
  m : ℕ
  /-- Stage 3: the exponent of the block size `M₂ = L^{eM₂}`. -/
  eM₂ : ℕ
  /-- Stage 3: the exponent of the block size `M_c = L^{eMc}`. -/
  eMc : ℕ
  /-- Stage 4: the constants of the terms. -/
  terms : TermConstants
  /-- Stage 4: the number `C_* M⁶ C₉` of Core `def:reference-coefficient`. -/
  refCoeff : ℝ

/-- **The constants of the stages 0 to 5 of a construction**, read off the constants `C` chosen
before `γ`, the block size `M_c`, the numbers `O` of Core `lem:old-tests` and the constants `K` of
the densities.  It does not read the constants `C_W`, `A₀`, `A₁`, `C^α_0`, `C^α_1`, `b̄` of
stage 6. -/
@[simps]
def StageFiveConstants.of {L : ℕ} (C : PreCouplingConstants L) (eMc : ℕ) (O : OldTestsConstants)
    (K : DensityConstructionConstants) : StageFiveConstants where
  exponents := C.toConstructionExponents
  κs := C.κs
  O := O
  κ := K.κ
  θ := K.θ
  ρbar := K.ρbar
  m := C.m
  eM₂ := C.eM₂
  eMc := eMc
  terms := K.terms
  refCoeff := K.refCoeff

/-- **Thresholds on the constants of the construction** ([WL] `app:constants`: each constant
which is chosen large is bounded below in terms of the constants of the earlier stages): a lower
bound of the rate `κ` and, as a function of `κ`, of the exponent of the block size `M = L^m`
(stage 3), and, as functions of the constants of the stages 0 to 5, an upper bound of the ratio
`A₁ / A₀` and lower bounds of `A₀`, `A₁`, `C^α_0` (stage 6).  The constants beyond a threshold are
`WLThresholds.Admits`. -/
structure WLThresholds where
  /-- Stage 3: the lower bound of the rate `κ` ([WL] `app:constants`: "the decay rate `κ` of the
  terms, which satisfies the lower bounds of the core and those of the paper"; for instance
  `κ ≥ κ_Δ` of Supplement `prop:two-run-step`). -/
  κ : ℝ
  /-- Stage 3: the lower bound of the exponent `m` of the block size `M = L^m`, as a function of
  the rate `κ` (Core `def:block-size`: `M ≥ M_*(κ₁)`; `thm:small-field-step`:
  `M ≥ M''(κ, B_r)`). -/
  m : ℝ → ℕ
  /-- **The lower bound of the block size grows at most polynomially in `κ`**: `m⁰(κ)` is at most
  a multiple of `1 + log κ`, so that `L^{m⁰(κ)}` is at most a power of `κ` ([WL] `app:conditions`,
  stage 3: "it holds on increasing `κ` with the polynomial block choice"; Supplement
  `sec:age-weights`: "`M` grows at most polynomially").  With it the condition
  `e^{-2κ} S' ≤ 1/2` of the recursion of two runs can be met beyond the threshold. -/
  exists_m_le : ∃ c : ℝ, ∀ κ : ℝ, 1 ≤ κ → (m κ : ℝ) ≤ c * (1 + Real.log κ)
  /-- Stage 6: the upper bound of the ratio `A₁ / A₀` ([WL] `app:constants`: "with `A₁ / A₀`
  small"; `app:conditions`, stage 6: `K_B A₁ ≤ 3 c₈ A₀`). -/
  ratio : StageFiveConstants → ℝ
  /-- The bound of the ratio is positive. -/
  ratio_pos : ∀ s, 0 < ratio s
  /-- Stage 6: the lower bound of `A₀`. -/
  A₀ : StageFiveConstants → ℝ
  /-- Stage 6: the lower bound of `A₁`. -/
  A₁ : StageFiveConstants → ℝ
  /-- Stage 6: the lower bound of `C^α_0`. -/
  Cα₀ : StageFiveConstants → ℝ

namespace WLThresholds

/-- **The constants are beyond the threshold `Θ`**: `κ ≥ κ⁰`, `m ≥ m⁰(κ)`, and, at the constants
of the stages 0 to 5, `A₁ ≤ ρ⁰ A₀`, `A₀ ≥ A₀⁰`, `A₁ ≥ A₁⁰`, `C^α_0 ≥ C^{α,0}_0`. -/
structure Admits (Θ : WLThresholds) {L : ℕ} (C : PreCouplingConstants L) (eMc : ℕ)
    (O : OldTestsConstants) (K : DensityConstructionConstants) : Prop where
  /-- Stage 3: the rate is beyond its bound. -/
  κ_le : Θ.κ ≤ K.κ
  /-- Stage 3: the block size is beyond its bound at the rate. -/
  m_le : Θ.m K.κ ≤ C.m
  /-- Stage 6: the ratio `A₁ / A₀` is below its bound. -/
  A₁_le_ratio_mul : C.A₁ ≤ Θ.ratio (.of C eMc O K) * C.A₀
  /-- Stage 6: `A₀` is beyond its bound. -/
  A₀_le : Θ.A₀ (.of C eMc O K) ≤ C.A₀
  /-- Stage 6: `A₁` is beyond its bound. -/
  A₁_le : Θ.A₁ (.of C eMc O K) ≤ C.A₁
  /-- Stage 6: `C^α_0` is beyond its bound. -/
  Cα₀_le : Θ.Cα₀ (.of C eMc O K) ≤ C.Cα₀

/-- The threshold without conditions other than `κ ≥ 0` and `A₁ ≤ A₀`. -/
instance : Inhabited WLThresholds :=
  ⟨{ κ := 0
     m := fun _ ↦ 0
     exists_m_le := ⟨0, fun _ _ ↦ by simp⟩
     ratio := fun _ ↦ 1
     ratio_pos := fun _ ↦ one_pos
     A₀ := fun _ ↦ 0
     A₁ := fun _ ↦ 0
     Cα₀ := fun _ ↦ 0 }⟩

/-- **The supremum of two thresholds**: the larger of the lower bounds and the smaller of the
bounds of the ratio.  The constants beyond it are those beyond both (`admits_sup`). -/
instance : Max WLThresholds where
  max Θ Θ' :=
    { κ := max Θ.κ Θ'.κ
      m := fun κ ↦ max (Θ.m κ) (Θ'.m κ)
      exists_m_le := by
        obtain ⟨c, hc⟩ := Θ.exists_m_le
        obtain ⟨c', hc'⟩ := Θ'.exists_m_le
        refine ⟨max c c', fun κ hκ ↦ ?_⟩
        have h : 0 ≤ 1 + Real.log κ := by linarith [Real.log_nonneg hκ]
        rw [Nat.cast_max]
        exact max_le ((hc κ hκ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h))
          ((hc' κ hκ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h))
      ratio := fun s ↦ min (Θ.ratio s) (Θ'.ratio s)
      ratio_pos := fun s ↦ lt_min (Θ.ratio_pos s) (Θ'.ratio_pos s)
      A₀ := fun s ↦ max (Θ.A₀ s) (Θ'.A₀ s)
      A₁ := fun s ↦ max (Θ.A₁ s) (Θ'.A₁ s)
      Cα₀ := fun s ↦ max (Θ.Cα₀ s) (Θ'.Cα₀ s) }

variable {Θ Θ' : WLThresholds}

@[simp] theorem sup_κ : (Θ ⊔ Θ').κ = max Θ.κ Θ'.κ := rfl

@[simp] theorem sup_m (κ : ℝ) : (Θ ⊔ Θ').m κ = max (Θ.m κ) (Θ'.m κ) := rfl

@[simp] theorem sup_ratio (s : StageFiveConstants) :
    (Θ ⊔ Θ').ratio s = min (Θ.ratio s) (Θ'.ratio s) := rfl

@[simp] theorem sup_A₀ (s : StageFiveConstants) : (Θ ⊔ Θ').A₀ s = max (Θ.A₀ s) (Θ'.A₀ s) := rfl

@[simp] theorem sup_A₁ (s : StageFiveConstants) : (Θ ⊔ Θ').A₁ s = max (Θ.A₁ s) (Θ'.A₁ s) := rfl

@[simp] theorem sup_Cα₀ (s : StageFiveConstants) :
    (Θ ⊔ Θ').Cα₀ s = max (Θ.Cα₀ s) (Θ'.Cα₀ s) := rfl

/-- **The constants are beyond the supremum of two thresholds iff they are beyond both**: the
conditions of two estimates of [WL] on the constants are met together. -/
theorem admits_sup {L : ℕ} {C : PreCouplingConstants L} {eMc : ℕ} {O : OldTestsConstants}
    {K : DensityConstructionConstants} :
    (Θ ⊔ Θ').Admits C eMc O K ↔ Θ.Admits C eMc O K ∧ Θ'.Admits C eMc O K := by
  have hratio : C.A₁ ≤ min (Θ.ratio (.of C eMc O K)) (Θ'.ratio (.of C eMc O K)) * C.A₀ ↔
      C.A₁ ≤ Θ.ratio (.of C eMc O K) * C.A₀ ∧ C.A₁ ≤ Θ'.ratio (.of C eMc O K) * C.A₀ := by
    rw [min_mul_of_nonneg _ _ C.A₀_pos.le, le_min_iff]
  constructor
  · intro h
    have h₁ := h.κ_le
    have h₂ := h.m_le
    have h₃ := hratio.1 h.A₁_le_ratio_mul
    have h₄ := h.A₀_le
    have h₅ := h.A₁_le
    have h₆ := h.Cα₀_le
    simp only [sup_κ, sup_m, sup_A₀, sup_A₁, sup_Cα₀, max_le_iff] at h₁ h₂ h₄ h₅ h₆
    exact ⟨⟨h₁.1, h₂.1, h₃.1, h₄.1, h₅.1, h₆.1⟩, ⟨h₁.2, h₂.2, h₃.2, h₄.2, h₅.2, h₆.2⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨max_le h.κ_le h'.κ_le, max_le h.m_le h'.m_le,
      hratio.2 ⟨h.A₁_le_ratio_mul, h'.A₁_le_ratio_mul⟩, max_le h.A₀_le h'.A₀_le,
      max_le h.A₁_le h'.A₁_le, max_le h.Cα₀_le h'.Cα₀_le⟩

/-- The constants beyond the supremum of two thresholds are beyond the first. -/
theorem Admits.of_sup_left {L : ℕ} {C : PreCouplingConstants L} {eMc : ℕ}
    {O : OldTestsConstants} {K : DensityConstructionConstants}
    (h : (Θ ⊔ Θ').Admits C eMc O K) : Θ.Admits C eMc O K :=
  (admits_sup.1 h).1

/-- The constants beyond the supremum of two thresholds are beyond the second. -/
theorem Admits.of_sup_right {L : ℕ} {C : PreCouplingConstants L} {eMc : ℕ}
    {O : OldTestsConstants} {K : DensityConstructionConstants}
    (h : (Θ ⊔ Θ').Admits C eMc O K) : Θ'.Admits C eMc O K :=
  (admits_sup.1 h).2

end WLThresholds

end WilsonLoop

end CoreLean
