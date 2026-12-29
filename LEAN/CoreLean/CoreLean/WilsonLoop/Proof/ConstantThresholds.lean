module

public import CoreLean.WilsonLoop.Proof.ConstantConditions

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
stages, and a lower bound for the radii of the regular terms in terms of the block size.  An
estimate of [WL] holds for the constants beyond a threshold which it chooses, and the
construction exists with constants beyond every threshold; two estimates are combined at the
supremum of their thresholds (`WLThresholds.admits_sup`).  The conditions of [WL] which are
explicit in the constants are the predicate `WLConstantConditions`
(`Proof/ConstantConditions.lean`).

## Main definitions

* `StageFiveConstants`: the constants of the stages 0 to 5 as Lean has them, on which a threshold
  of stage 6 may depend; `StageFiveConstants.of` reads them off the constants of a construction.
* `WLThresholds`: a threshold `κ ≥ κ⁰` of the rate, a threshold `M ≥ L^{m⁰(κ)}` of the block size
  which grows at most polynomially in `κ`, a threshold `min {ᾱ₀, ᾱ₁} ≥ ᾱ⁰(M)` of the radii of the
  regular terms which decays exponentially in `M`, and thresholds of stage 6: `A₁ ≤ ρ⁰ A₀`,
  `A₀ ≥ A₀⁰`, `A₁ ≥ A₁⁰`, `C^α_0 ≥ C^{α,0}_0`.
* `WLThresholds.Admits`: the constants are beyond the threshold.
* `WLThresholds.ofBlockExponent m₀`: the threshold `m ≥ m₀` of the block size alone.

## Main statements

* `WLThresholds.admits_sup`: the constants are beyond the supremum of two thresholds iff they are
  beyond both.
* `WLThresholds.exists_forall_ᾱ_le`: the radii of Core `thm:small-field-step` are beyond the
  threshold of the radii for all large block sizes.
* `WLConstantConditions.exists_wlThresholds_mul_ᾱ₀_le`: a bound `c M ᾱ₀ ≤ θ` of the radius `ᾱ₀`
  by the block size, as `C_ct M ᾱ₀ ≤ θ_Δ / 4` of Supplement `lem:scale-constituents`, holds
  beyond a threshold of the block size.

## Implementation notes

* **Which constants have a threshold.**  Those which [WL] chooses large and for which a lower
  bound is in numbers not yet defined in Lean: the rate `κ` (stage 3: `κ ≥ κ_Δ`; the explicit
  bounds are in `WLConstantConditions`), the block size `M` (stage 3: `M ≥ M_*(κ₁)`,
  `M ≥ M''(κ, B_r)` and the other lower bounds of the Core and of the Supplement, the rate `κ₁` of
  the localisation parameters being chosen in terms of `κ`), and the constants `A₀`, `A₁`,
  `C^α_0` of stage 6, "each bounded below in terms of the stages 0–5, and with `A₁ / A₀` small"
  (`K_B A₁ ≤ 3 c₈ A₀`).  The constants which [WL] computes (stage 4: `E₀`, `ᾱ₀`, `ᾱ₁`) have no
  threshold besides the one of the radii below: a condition on their values is a field of
  `WLConstantConditions` or a debt listed there.  The bounds `ε₁`, `ε^f` of stage 5 and the
  coupling of stage 6 are not constants of the Lean structures; their conditions are conditions on
  `γ`.
* **The threshold of the radii.**  The Core and the Supplement ask
  `C₂₀ e^{-δ₆ M / 2} ≤ 𝗆` and `C₂₀ e^{-δ₆ M / 2} ≤ θ_Δ 𝗆` for `𝗆 = min {ᾱ₀, ᾱ₁}` (Core
  `prop:near-derivatives`(iv), `prop:localised-action`, `thm:small-field-step`; Supplement
  `lem:difference-near-function`, `lem:scale-constituents`), with numbers `C₂₀`, `δ₆`, `θ_Δ` which
  depend on `L`, `G` and the Hölder exponent only.  In the sources this is a lower bound of the
  block size in terms of the computed radii, `M ≥ M(κ, 𝗆)` ([WL] `app:conditions`, stage 3:
  "Impose … on `M`"), and it can be met because the values of the radii decrease as a power of `M`
  only (Core, the proof of `thm:small-field-step`: `γ^f(M) ≥ c_γ M⁻⁵`;
  `SmallFieldStepNumbers.div_pow_le_ᾱ₀`).  The radii are constants of the terms, and their
  values are formed with numbers of the Core which are not tied to a construction
  (`WLConstantConditions.exists_isSmallFieldStepValues`), so the condition is stated on them: a
  threshold holds a lower bound `ᾱ⁰(M)` of `𝗆`, at most `c e^{-δ M}`
  (`WLThresholds.exists_ᾱ_le`).  Without this bound on the threshold the construction would not
  exist beyond every threshold; with it the Core's radii for fixed numbers are beyond the threshold
  for `M` large (`WLThresholds.exists_forall_ᾱ_le`).  The numbers depend on the rate `κ`, through
  `γ_κ ≤ c_rl e^{-2¹⁷ κ}` (Core `thm:small-field-step`), and the recursion of two runs makes `κ`
  grow with the block size (see below), so this lemma alone does not place the radii of a
  construction beyond the threshold: that needs the lower bound `ᾱ₀ ≥ c M⁻⁶` with a number `c`
  at least `c' e^{-C κ}`, uniformly in `κ`.
* **Upper bounds of the radii.**  A bound `c M ᾱ₀ ≤ θ` of the radius `ᾱ₀` of the regular terms
  by the block size, with numbers which do not depend on the rate, holds beyond a threshold of
  the block size, since `M ᾱ₀ ≤ 1 / (80 M)` for the values of Core `thm:small-field-step`
  (`WLConstantConditions.exists_wlThresholds_mul_ᾱ₀_le`); for `ᾱ₁` the values give
  `M ᾱ₁ ≤ 1/16` only.  There is no upper threshold of the radii: the bounds to which [WL]
  reduces the radii at stage 4 are a debt listed in `Proof/ConstantConditions.lean`.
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
  and the numbers of `thm:minimiser` of `P`, and the exponent `m` of the constants of a
  construction is `e` (`RGConstruction.IsWLConstruction.e_eq`).  So the statements quantify a
  threshold before the setting, as a function of the log radius and the numbers of `thm:minimiser`
  (which [WL] fixes at stage 2): a threshold of the block size chosen after the setting could
  exceed `e` at every rate, `m⁰(κ) > e`, and no constants would be beyond it.  A threshold of the
  rate alone could always be met, by a larger `κ`.

## References

* [WL] `app:constants`, `app:conditions`.
* Core `sec:constants`, `def:block-size`, `prop:near-derivatives`, `prop:localised-action`,
  `eq:localised-radii`, `thm:small-field-step`, `def:admissible`.
* Supplement `sec:age-weights`, `lem:difference-near-function`, `lem:scale-constituents`,
  `lem:two-run-recursion`, `prop:two-run-step`.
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
(stage 3), a lower bound of the radii `ᾱ₀`, `ᾱ₁` of the regular terms as a function of `M`
(stages 3 and 4), and, as functions of the constants of the stages 0 to 5, an upper bound of the
ratio `A₁ / A₀` and lower bounds of `A₀`, `A₁`, `C^α_0` (stage 6).  The constants beyond a
threshold are `WLThresholds.Admits`. -/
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
  /-- Stages 3 and 4: the lower bound of the radii `ᾱ₀`, `ᾱ₁` of the regular terms, as a function
  of the block size `M` (Core `prop:near-derivatives`(iv), `prop:localised-action`,
  `thm:small-field-step`: `C₂₀ e^{-δ₆ M / 2} ≤ 𝗆` for `𝗆 = min {ᾱ₀, ᾱ₁}`; Supplement
  `lem:difference-near-function`, `lem:scale-constituents`: `C₂₀ e^{-δ₆ M / 2} ≤ θ_Δ 𝗆`). -/
  ᾱ : ℕ → ℝ
  /-- **The lower bound of the radii decays exponentially in the block size**: it is at most
  `c e^{-δ M}` with `δ > 0`, as in the conditions of the Core and of the Supplement, whose numbers
  `C₂₀`, `δ₆`, `θ_Δ` depend on `L`, `G` and the Hölder exponent only.  The sources read the
  condition as a lower bound of `M` in terms of `𝗆` ([WL] `app:conditions`, stage 3; Core
  `prop:localised-action`: `M ≥ M(κ, 𝗆)`), which holds for `M` large because the radii of Core
  `thm:small-field-step` decrease as a power of `M` only.  With this bound the radii can be beyond
  the threshold. -/
  exists_ᾱ_le : ∃ c δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ᾱ M ≤ c * Real.exp (-δ * M)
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

/-- **The constants are beyond the threshold `Θ`**: `κ ≥ κ⁰`, `m ≥ m⁰(κ)`,
`min {ᾱ₀, ᾱ₁} ≥ ᾱ⁰(L^m)`, and, at the constants of the stages 0 to 5, `A₁ ≤ ρ⁰ A₀`, `A₀ ≥ A₀⁰`,
`A₁ ≥ A₁⁰`, `C^α_0 ≥ C^{α,0}_0`. -/
structure Admits (Θ : WLThresholds) {L : ℕ} (C : PreCouplingConstants L) (eMc : ℕ)
    (O : OldTestsConstants) (K : DensityConstructionConstants) : Prop where
  /-- Stage 3: the rate is beyond its bound. -/
  κ_le : Θ.κ ≤ K.κ
  /-- Stage 3: the block size is beyond its bound at the rate. -/
  m_le : Θ.m K.κ ≤ C.m
  /-- Stages 3 and 4: the radii of the regular terms are beyond their bound at the block size
  `M = L^m`. -/
  ᾱ_le : Θ.ᾱ (L ^ C.m) ≤ min K.terms.ᾱ₀ K.terms.ᾱ₁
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
     ᾱ := fun _ ↦ 0
     exists_ᾱ_le := ⟨0, 1, one_pos, fun _ ↦ by simp⟩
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
      ᾱ := fun M ↦ max (Θ.ᾱ M) (Θ'.ᾱ M)
      exists_ᾱ_le := by
        obtain ⟨c, δ, hδ, hc⟩ := Θ.exists_ᾱ_le
        obtain ⟨c', δ', hδ', hc'⟩ := Θ'.exists_ᾱ_le
        refine ⟨max (max c c') 0, min δ δ', lt_min hδ hδ', fun M ↦ ?_⟩
        have hM : (0 : ℝ) ≤ M := M.cast_nonneg
        have h (a b d : ℝ) (ha : a ≤ max (max c c') 0) (hd : min δ δ' ≤ d)
            (hb : b ≤ a * Real.exp (-d * M)) :
            b ≤ max (max c c') 0 * Real.exp (-min δ δ' * M) :=
          hb.trans <| (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans <|
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (le_max_right _ _)
        exact max_le
          (h c _ δ ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _) (hc M))
          (h c' _ δ' ((le_max_right _ _).trans (le_max_left _ _)) (min_le_right _ _) (hc' M))
      ratio := fun s ↦ min (Θ.ratio s) (Θ'.ratio s)
      ratio_pos := fun s ↦ lt_min (Θ.ratio_pos s) (Θ'.ratio_pos s)
      A₀ := fun s ↦ max (Θ.A₀ s) (Θ'.A₀ s)
      A₁ := fun s ↦ max (Θ.A₁ s) (Θ'.A₁ s)
      Cα₀ := fun s ↦ max (Θ.Cα₀ s) (Θ'.Cα₀ s) }

variable {Θ Θ' : WLThresholds}

@[simp] theorem sup_κ : (Θ ⊔ Θ').κ = max Θ.κ Θ'.κ := rfl

@[simp] theorem sup_m (κ : ℝ) : (Θ ⊔ Θ').m κ = max (Θ.m κ) (Θ'.m κ) := rfl

@[simp] theorem sup_ᾱ (M : ℕ) : (Θ ⊔ Θ').ᾱ M = max (Θ.ᾱ M) (Θ'.ᾱ M) := rfl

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
    have h₇ := h.ᾱ_le
    simp only [sup_κ, sup_m, sup_ᾱ, sup_A₀, sup_A₁, sup_Cα₀, max_le_iff] at h₁ h₂ h₄ h₅ h₆ h₇
    exact ⟨⟨h₁.1, h₂.1, h₇.1, h₃.1, h₄.1, h₅.1, h₆.1⟩, ⟨h₁.2, h₂.2, h₇.2, h₃.2, h₄.2, h₅.2, h₆.2⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨max_le h.κ_le h'.κ_le, max_le h.m_le h'.m_le, max_le h.ᾱ_le h'.ᾱ_le,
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

/-! ### Thresholds of the block size, and the radii of Core `thm:small-field-step` -/

/-- **The threshold `m ≥ m₀` of the block size alone** (with `κ ≥ 0` and `A₁ ≤ A₀`, as the
threshold without conditions): the lower bounds of the block size by numbers which do not depend
on the rate are thresholds of this form. -/
def ofBlockExponent (m₀ : ℕ) : WLThresholds :=
  { (default : WLThresholds) with
    m := fun _ ↦ m₀
    exists_m_le := ⟨m₀, fun κ hκ ↦
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Real.log_nonneg hκ])⟩ }

@[simp] theorem ofBlockExponent_m (m₀ : ℕ) (κ : ℝ) : (ofBlockExponent m₀).m κ = m₀ := rfl

/-- The constants beyond the threshold `m ≥ m₀` have `m ≥ m₀`. -/
theorem Admits.le_m_of_ofBlockExponent {m₀ L : ℕ} {C : PreCouplingConstants L} {eMc : ℕ}
    {O : OldTestsConstants} {K : DensityConstructionConstants}
    (h : (ofBlockExponent m₀).Admits C eMc O K) : m₀ ≤ C.m :=
  h.m_le

/-- **The radii of Core `thm:small-field-step` for fixed numbers are beyond the threshold of the
radii for all large block sizes** (Core `thm:small-field-step`: the power `M''(κ, B_r)` of `L`;
`prop:localised-action`: `M ≥ M(κ, 𝗆)`): the threshold decays exponentially in the block size
(`exists_ᾱ_le`), and the radii decrease as a power of it only.  The numbers `N` depend on the rate
`κ` (through `γ_κ`), so the block size `m₀` does too. -/
theorem exists_forall_ᾱ_le (Θ : WLThresholds) (N : SmallFieldStepNumbers) {L : ℕ} (hL : 2 ≤ L) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      Θ.ᾱ (L ^ m) ≤ min (N.ᾱ₀ L ((L : ℝ) ^ m)) (N.ᾱ₁ L ((L : ℝ) ^ m)) := by
  obtain ⟨c, δ, hδ, hc⟩ := Θ.exists_ᾱ_le
  obtain ⟨m₀, h⟩ := N.exists_forall_mul_exp_le_ᾱ₀ hL c hδ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  rw [N.min_ᾱ₀_ᾱ₁ (one_pos.trans hL') (one_le_pow₀ hL'.le)]
  have h' := hc (L ^ m)
  rw [Nat.cast_pow] at h'
  exact h'.trans (h m hm)

end WLThresholds

/-- **A bound of the radius `ᾱ₀` of the regular terms by the block size holds beyond a threshold
of the block size**: for every number `c` and every `θ > 0` there is a threshold such that
`c M ᾱ₀ ≤ θ` for the constants beyond it which satisfy the conditions of [WL], with `M = L^m`.
For `c = 2 C_ct` and `θ = θ_Δ / 4` it is the condition `C_ct M ᾱ₀ ≤ θ_Δ / 4` of Supplement
`lem:scale-constituents` ([WL] `app:conditions`, stage 3), on the radius `2 ᾱ₀` of the
representatives on the cubes at the pairs of the new terms, which strengthens the last condition
of Core `eq:localised-radii`.  It follows from `M ᾱ₀ ≤ 1 / (80 M)`
(`WLConstantConditions.pow_mul_ᾱ₀_le`). -/
theorem WLConstantConditions.exists_wlThresholds_mul_ᾱ₀_le (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ Θ : WLThresholds, ∀ {L : ℕ} {T : TermConstants} {C : PreCouplingConstants L} {eMc : ℕ}
      {O : OldTestsConstants} {K : DensityConstructionConstants},
      WLConstantConditions T C eMc O K → Θ.Admits C eMc O K →
        c * ((L : ℝ) ^ C.m * T.ᾱ₀) ≤ θ := by
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (c / (80 * θ)) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨.ofBlockExponent m₀, fun {L T C eMc O K} h hΘ ↦ ?_⟩
  have hL := C.one_lt_cast_L
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by have := C.three_le_L; omega)
  have hM0 : 0 < (L : ℝ) ^ C.m := pow_pos (one_pos.trans hL) _
  have hM : (2 : ℝ) ^ m₀ ≤ (L : ℝ) ^ C.m :=
    (pow_le_pow_left₀ (by norm_num) hL2 m₀).trans
      (pow_le_pow_right₀ hL.le hΘ.le_m_of_ofBlockExponent)
  rcases le_or_gt c 0 with hc0 | hc0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (mul_nonneg hM0.le T.ᾱ₀_pos.le)).trans hθ.le
  · have hc : c ≤ 80 * θ * (L : ℝ) ^ C.m := by
      have h' := (div_lt_iff₀ (by positivity)).1 hm₀
      nlinarith
    calc c * ((L : ℝ) ^ C.m * T.ᾱ₀) ≤ c * (1 / (80 * (L : ℝ) ^ C.m)) :=
          mul_le_mul_of_nonneg_left h.pow_mul_ᾱ₀_le hc0.le
      _ ≤ θ := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith

end WilsonLoop

end CoreLean
