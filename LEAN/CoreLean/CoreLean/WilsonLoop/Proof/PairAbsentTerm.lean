module

public import CoreLean.WilsonLoop.Proof.PairSigmaPresentation

/-!
# Presenting a term which may be absent from one run

The comparison of two runs in [WL] `sec:cauchy-proof` sums over choices at the shared scales. A
choice may have a term in one run only. The other run then contributes the numbers `0`, `0`, which
are presented by the test `0` on the same space.

## Main definitions and results

* `IntegralPresentation.zero` presents the numbers `0`, `0`.
* `IntegralPresentation.ofOption` presents the numbers of a member if there is one.
* `IntegralPresentation.hasLocalBounds_ofOption_iff`: the local bounds at a choice are those of its
  two terms, or the bound of the word for a term without a partner.
* `IntegralPresentation.integral_excess_zero`, `IntegralPresentation.integral_excess_ofOption_le`:
  a term without a partner contributes its whole mass to the excess.

## References

[WL] `eq:term-integral`, `eq:three-piece`, `lem:term-bound`, `sec:cauchy-proof`; Supplement
`def:matched-terms`.
-/

@[expose] public section

open MeasureTheory

namespace CoreLean.WilsonLoop

namespace IntegralPresentation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable (μ) in
/-- The presentation of a term of mass zero, with test `0` ([WL] `eq:term-integral`). It stands for
a choice without a term in one of the two runs of `sec:cauchy-proof`. -/
@[simps]
def zero : IntegralPresentation μ 0 0 where
  test _ := 0
  rest _ := 0
  word _ := 0
  test_nonneg := .rfl
  rest_nonneg := .rfl
  integrable_density := by simp
  integrable_density_smul_word := by simp
  mass_eq := by simp
  numerator_eq := by simp

section

variable {mA mB : ℝ} {zA zB : ℂ} (a : IntegralPresentation μ mA zA)
  (b : IntegralPresentation μ mB zB)

/-- The excess of [WL] `eq:three-piece` is symmetric in the two terms. -/
theorem excess_comm : a.excess b = b.excess a :=
  funext fun _ ↦ add_comm _ _

/-- Against an absent term the excess of [WL] `eq:three-piece` is the whole density. -/
theorem excess_zero_ae_eq : a.excess (zero μ) =ᵐ[μ] fun x ↦ a.test x * a.rest x := by
  filter_upwards [a.test_nonneg] with x hx
  simp [excess, posPart_eq_self.2 (show 0 ≤ a.test x from hx)]

/-- The excess of [WL] `eq:three-piece` against an absent term is measurable. -/
theorem aestronglyMeasurable_excess_zero : AEStronglyMeasurable (a.excess (zero μ)) μ :=
  a.integrable_density.aestronglyMeasurable.congr a.excess_zero_ae_eq.symm

/-- The same as `aestronglyMeasurable_excess_zero`, for a term of the second run
([WL] `eq:three-piece`). -/
theorem aestronglyMeasurable_zero_excess : AEStronglyMeasurable ((zero μ).excess b) μ :=
  b.excess_comm (zero μ) ▸ b.aestronglyMeasurable_excess_zero

/-- A term without a partner contributes its whole mass to the excess of [WL] `eq:three-piece`. -/
@[simp]
theorem integral_excess_zero : ∫ x, a.excess (zero μ) x ∂μ = mA :=
  (integral_congr_ae a.excess_zero_ae_eq).trans a.mass_eq.symm

/-- The same as `integral_excess_zero`, for a term of the second run ([WL] `eq:three-piece`). -/
@[simp]
theorem integral_zero_excess : ∫ x, (zero μ).excess b x ∂μ = mB := by
  rw [excess_comm, integral_excess_zero]

variable {a b} {f g : Ω → ℝ} {cost : ℝ → Prop} {w : ℂ} {β d : ℝ}

/-- Against an absent term the local bounds of [WL] `sec:cauchy-proof` reduce to the bound of the
word (`lem:term-bound`). -/
@[simp]
theorem hasLocalBounds_zero_iff : a.HasLocalBounds (zero μ) f g cost w β d ↔
    ∀ᵐ x ∂μ, a.test x * a.rest x ≠ 0 → ‖a.word x‖ ≤ β :=
  ⟨fun h ↦ h.wordA_le, fun h ↦ {
    exponents := by simp
    wordA_le := h
    wordB_le := by simp
    diff_le := by simp
    measurable := a.aestronglyMeasurable_excess_zero }⟩

/-- The same as `hasLocalBounds_zero_iff`, for a term of the second run ([WL] `lem:term-bound`). -/
@[simp]
theorem zero_hasLocalBounds_iff : (zero μ).HasLocalBounds b f g cost w β d ↔
    ∀ᵐ x ∂μ, b.test x * b.rest x ≠ 0 → ‖b.word x‖ ≤ β :=
  ⟨fun h ↦ h.wordB_le, fun h ↦ {
    exponents := by simp
    wordA_le := by simp
    wordB_le := h
    diff_le := by simp
    measurable := b.aestronglyMeasurable_zero_excess }⟩

end

variable {J J' : Type*} {m : J → ℝ} {z : J → ℂ} {m' : J' → ℝ} {z' : J' → ℂ}

/-- Present the numbers of the member `o`, and the numbers `0`, `0` if there is none
(the choices of Supplement `def:matched-terms`(i) without a term in one run). -/
def ofOption : ∀ (o : Option J), (∀ j, o = some j → IntegralPresentation μ (m j) (z j)) →
    IntegralPresentation μ (o.elim 0 m) (o.elim 0 z)
  | none, _ => zero μ
  | some j, p => p j rfl

variable {o : Option J} {o' : Option J'}
  (p : ∀ j, o = some j → IntegralPresentation μ (m j) (z j))
  (p' : ∀ j, o' = some j → IntegralPresentation μ (m' j) (z' j))

/-- The local bounds of [WL] `sec:cauchy-proof` at one choice: those of the two terms if both runs
have one, and the bound of its word (`lem:term-bound`) for a term without a partner. -/
theorem hasLocalBounds_ofOption_iff {f g : Ω → ℝ} {cost : ℝ → Prop} {w : ℂ} {β d : ℝ} :
    (ofOption o p).HasLocalBounds (ofOption o' p') f g cost w β d ↔
      (∀ j j' (h : o = some j) (h' : o' = some j'),
        (p j h).HasLocalBounds (p' j' h') f g cost w β d) ∧
      (∀ j (h : o = some j), o' = none →
        ∀ᵐ x ∂μ, (p j h).test x * (p j h).rest x ≠ 0 → ‖(p j h).word x‖ ≤ β) ∧
      ∀ j' (h' : o' = some j'), o = none →
        ∀ᵐ x ∂μ, (p' j' h').test x * (p' j' h').rest x ≠ 0 → ‖(p' j' h').word x‖ ≤ β := by
  cases o with
  | none => cases o' with
    | none =>
      exact ⟨fun _ ↦ ⟨nofun, nofun, nofun⟩, fun _ ↦ hasLocalBounds_zero_iff.2
        (.of_forall fun _ hx ↦ (hx (zero_mul _)).elim)⟩
    | some j' =>
      refine ⟨fun h ↦ ⟨nofun, nofun, ?_⟩, fun h ↦ zero_hasLocalBounds_iff.2 (h.2.2 j' rfl rfl)⟩
      rintro _ ⟨⟩ -
      exact zero_hasLocalBounds_iff.1 h
  | some j => cases o' with
    | none =>
      refine ⟨fun h ↦ ⟨nofun, ?_, nofun⟩, fun h ↦ hasLocalBounds_zero_iff.2 (h.2.1 j rfl rfl)⟩
      rintro _ ⟨⟩ -
      exact hasLocalBounds_zero_iff.1 h
    | some j' =>
      refine ⟨fun h ↦ ⟨?_, nofun, nofun⟩, fun h ↦ h.1 j j' rfl rfl⟩
      rintro _ _ ⟨⟩ ⟨⟩
      exact h

/-- The excess of [WL] `eq:three-piece` at one choice is measurable if it is so for two terms. -/
theorem aestronglyMeasurable_excess_ofOption
    (h : ∀ j j' (h : o = some j) (h' : o' = some j'),
      AEStronglyMeasurable ((p j h).excess (p' j' h')) μ) :
    AEStronglyMeasurable ((ofOption o p).excess (ofOption o' p')) μ := by
  cases o with
  | none => exact aestronglyMeasurable_zero_excess _
  | some j => cases o' with
    | none => exact aestronglyMeasurable_excess_zero _
    | some j' => exact h j j' rfl rfl

/-- A bound `σ` of the excess of [WL] `eq:three-piece` at one choice. A term without a partner
contributes its whole mass. -/
theorem integral_excess_ofOption_le {σ : ℝ} (hσ : 0 ≤ σ)
    (h : ∀ j j' (h : o = some j) (h' : o' = some j'), ∫ x, (p j h).excess (p' j' h') x ∂μ ≤ σ)
    (hl : ∀ j, o = some j → o' = none → m j ≤ σ)
    (hr : ∀ j', o' = some j' → o = none → m' j' ≤ σ) :
    ∫ x, (ofOption o p).excess (ofOption o' p') x ∂μ ≤ σ := by
  cases o with
  | none => cases o' with
    | none => exact (integral_excess_zero _).trans_le hσ
    | some j' => exact (integral_zero_excess _).trans_le (hr j' rfl rfl)
  | some j => cases o' with
    | none => exact (integral_excess_zero _).trans_le (hl j rfl rfl)
    | some j' => exact h j j' rfl rfl

end IntegralPresentation

end CoreLean.WilsonLoop
