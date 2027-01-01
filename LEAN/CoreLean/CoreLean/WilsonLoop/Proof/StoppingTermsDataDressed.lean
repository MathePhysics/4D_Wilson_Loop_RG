module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ExpMulAddSub
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.FamilySum
public import CoreLean.WilsonLoop.Proof.StoppingTermsOfRun

/-!
# The form of the loop on `ℓ₀` from the dressed loops of its terms

The labelled term `ℓ₀` of `ϱ_{K'}` ([WL] `sec:identity`) is the sum of the terms of the density with
the label `Label.top`, of which there may be several (`Proof/TrivialTermValue.lean`), each with a
dressed loop of its own.  `StoppingTerms` asks for one constant `E_const` and one form
`Ŵ_{ℓ₀} = e^{E_const} [∏ᵢ f^{(i)} + ∑_{𝔅 ≠ ∅} Q(𝔅) w(𝔅)]` on `ℓ₀`.  This file gives it.

[WL] `eq:stopping-identity` reads the form off "the" dressed loop on `ℓ₀`.  Here `E_const` is the
constant of one of the terms, the leading word is that of each term, and the sum over the families
is *defined* by the form, as `Ŵ_{ℓ₀} / e^{E_const} - ∏ᵢ f^{(i)}`.  On a term `i` whose loop has
the constant `E_i` it is the sum over the nonempty families of the term, corrected by the
difference of the constants, `e^{E_i - E_const} (∏ᵢ f^{(i)} + ∑ Q w) - ∏ᵢ f^{(i)}`.  As
`|E_i|, |E_const| ≤ B_E` and `|∏ᵢ f^{(i)}| ≤ 1`, it is at most `e^{I_* + 2 B_E} - 1` where [WL]
`lem:term-bound` has `e^{I_*} - 1`; if all the terms have the same constant it is the sum over the
families.

## Main statements

* `Density.exists_constant_familySum_of_isDressed`: the constant and the sum over the families, for
  any loops on the terms of a density.
* `ParameterConstants.TubeSetting.exists_stoppingTermsData_of_isDressed`: the data
  `StoppingTermsData` with these bounds.

## Implementation notes

* The hypothesis is on the terms with the label of `ℓ₀` only (`Label.NoLargeFields`), and asks of
  each a dressed loop of the class and the bound of its sum over the families.  On these terms there
  are no attached groups (`DressedLoopForm.IsDressed.attached_eq_empty`) and no local terms
  (`DressedLoopForm.IsDressed.localTerm_eq_zero`), so that the exponent is the constant; of the
  class the proof reads this and `|E_const| ≤ B_E` (`eq:scalar-bounds`).

## References

* [WL] `sec:identity`, `eq:stopping-identity`, `def:dressed-loop`(iv), `lem:term-bound`,
  `eq:attached-weight`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- **One constant for the forms of the terms of `ℓ₀`** ([WL] `eq:stopping-identity`,
`lem:term-bound` on `ℓ₀`), for any loops `ℒ i` on the terms of a density.  Suppose that on every
term with the label of `ℓ₀` the loop is, on the support of the term, the value of a form of the
class with the normalisation `κ₀ ≠ 0`, whose sum over the nonempty families is at most `e^I - 1`.
Then there are one constant `|E| ≤ B` (`B = b.constBound`, `eq:scalar-bounds`) and a function `s` on
`ℓ₀` with `ℒ / κ₀ = e^E (f + s)`, for the leading words `f` of the terms, and
`|s| ≤ e^{I + 2B} - 1` on the support.

On a term whose form has the constant `E_i`, the number `s` is the sum over the nonempty families
plus the difference of the constants, `e^{E_i - E} (f + ∑ Q w) - f`. -/
theorem Density.exists_constant_familySum_of_isDressed {N : ℕ} {G : GaugeGroup N}
    [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ} (ϱ : Density C G n) (hn : n ≤ C.k)
    (ℒ : ∀ i, (ϱ.term i).Field → ℂ) {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
    {π : ∀ c, UnitaryRep G (d c)} {γ : κ → List (Bond C.size)} {Λ : ℝ} {c : DressedLoopConstants Λ}
    {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {κ₀ : ℂ} (hκ : κ₀ ≠ 0)
    (hb : 0 ≤ b.constBound) {I : ℝ}
    (h : ∀ i, (ϱ.term i).label.NoLargeFields → ∃ F : DressedLoopForm (ϱ.term i) γ (d := d),
      F.IsDressed π c b a hG ∧ ∀ y, (ϱ.term i).integrand y ≠ 0 →
        ℒ i y = F.value π a hG κ₀ y ∧ ‖F.familySum π a hG y‖ ≤ Real.exp I - 1) :
    ∃ (E : ℂ) (s : (ϱ.labelledTerms.term (ϱ.trivialTerm hn)).Field → ℂ), ‖E‖ ≤ b.constBound ∧
      (∀ p, ℒ p.1.1 p.2 / κ₀ = Complex.exp E * ((ϱ.term p.1.1).leadingWord π γ p.2 + s p)) ∧
      ∀ p, (ϱ.labelledTerms.term (ϱ.trivialTerm hn)).integrand p ≠ 0 →
        ‖s p‖ ≤ Real.exp (I + 2 * b.constBound) - 1 := by
  have hlab (p : (ϱ.labelledTerms.term (ϱ.trivialTerm hn)).Field) :
      (ϱ.term p.1.1).label.NoLargeFields :=
    Label.noLargeFields_iff_eq_top.2 (congrArg Subtype.val p.1.2)
  have key : ∀ p, (ϱ.labelledTerms.term (ϱ.trivialTerm hn)).integrand p ≠ 0 →
      ∃ Ei s : ℂ, ‖Ei‖ ≤ b.constBound ∧ ‖s‖ ≤ Real.exp I - 1 ∧
        ℒ p.1.1 p.2 / κ₀ = Complex.exp Ei * ((ϱ.term p.1.1).leadingWord π γ p.2 + s) := by
    intro p hp
    obtain ⟨F, hF, hFW⟩ := h p.1.1 (hlab p)
    obtain ⟨hval, hsum⟩ := hFW p.2 hp
    refine ⟨F.constant, F.familySum π a hG p.2, hF.norm_constant_le, hsum, ?_⟩
    have he : F.exponent = F.constant := by
      simp [DressedLoopForm.exponent, hF.localTerm_eq_zero (hlab p)]
    rw [hval]
    change κ₀ * Complex.exp F.exponent * _ / κ₀ = _
    rw [he, mul_assoc, mul_div_cancel_left₀ _ hκ]
  -- the constant of a term, if the support of `ℓ₀` is not empty
  obtain ⟨E, hE, hEi⟩ : ∃ E : ℂ, ‖E‖ ≤ b.constBound ∧
      ∀ p, (ϱ.labelledTerms.term (ϱ.trivialTerm hn)).integrand p ≠ 0 →
        ∃ z s : ℂ, ‖z‖ ≤ 2 * b.constBound ∧ ‖s‖ ≤ Real.exp I - 1 ∧
          ℒ p.1.1 p.2 / κ₀ =
            Complex.exp E * (Complex.exp z * ((ϱ.term p.1.1).leadingWord π γ p.2 + s)) := by
    by_cases hne : ∃ p, (ϱ.labelledTerms.term (ϱ.trivialTerm hn)).integrand p ≠ 0
    · obtain ⟨p₀, hp₀⟩ := hne
      obtain ⟨E, -, hE, -⟩ := key p₀ hp₀
      refine ⟨E, hE, fun p hp ↦ ?_⟩
      obtain ⟨Ei, s, hEi, hs, hloop⟩ := key p hp
      refine ⟨Ei - E, s, (norm_sub_le _ _).trans (by linarith), hs, ?_⟩
      rw [hloop, ← mul_assoc, ← Complex.exp_add, add_sub_cancel]
    · exact ⟨0, by simpa using hb, fun p hp ↦ absurd ⟨p, hp⟩ hne⟩
  refine ⟨E, fun p ↦ ℒ p.1.1 p.2 / κ₀ / Complex.exp E - (ϱ.term p.1.1).leadingWord π γ p.2, hE,
    fun p ↦ by rw [add_sub_cancel, mul_div_cancel₀ _ (Complex.exp_ne_zero E)], fun p hp ↦ ?_⟩
  obtain ⟨z, s, hz, hs, hloop⟩ := hEi p hp
  change ‖ℒ p.1.1 p.2 / κ₀ / Complex.exp E - _‖ ≤ _
  rw [hloop, mul_div_cancel_left₀ _ (Complex.exp_ne_zero E)]
  exact Complex.norm_exp_mul_add_sub_le_of_norm_le_one hz
    (CoreTerm.norm_leadingWord_le_one (ϱ.term p.1.1) π γ p.2) hs

namespace ParameterConstants.TubeSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
  {π : ∀ c, UnitaryRep G (d c)} {γ : κ → List (Bond S.cubeSystem.size)}
  {Λ : ℝ} {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {n : ℕ} {hn : n ≤ S.k}

/-- **The form of the normalised loop on `ℓ₀` from the dressed loops of its terms** ([WL]
`eq:stopping-identity`, `lem:term-bound` on `ℓ₀`).  Suppose that on every term of `ϱ^h_n` with the
label of `ℓ₀` the carried loop is, on the support of the term, the value of a form of the class with
the normalisation `κ₀ ≠ 0`, whose sum over the nonempty families is at most `e^I - 1`.  Then there
are data of the form of the normalised loop on `ℓ₀` with a constant `|E_const| ≤ B`
(`B = b.constBound`, `eq:scalar-bounds`), the leading words of the terms, and a sum over the
families at most `e^{I + 2B} - 1`.

On a term whose dressed loop has the constant `E_i`, the number `familySum` of the data is the sum
over the nonempty families plus the difference of the constants: `e^{E_i - E_const} (f + ∑ Q w) - f`
with the leading words `f`, which is the number of `lem:term-bound` up to `2B`. -/
theorem exists_stoppingTermsData_of_isDressed {κ₀ : ℂ} (hκ : κ₀ ≠ 0) (hb : 0 ≤ b.constBound)
    {I : ℝ}
    (h : ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).label.NoLargeFields →
      ∃ F : DressedLoopForm ((S.historyDensity 𝔇 β x n hn).term i) γ (d := d),
        F.IsDressed π c b a hG ∧ ∀ y, ((S.historyDensity 𝔇 β x n hn).term i).integrand y ≠ 0 →
          S.carriedLoop 𝔇 β x W hW n hn i y = F.value π a hG κ₀ y ∧
            ‖F.familySum π a hG y‖ ≤ Real.exp I - 1) :
    ∃ D : S.StoppingTermsData 𝔇 β x W hW n hn κ₀,
      ‖D.loopConstant‖ ≤ b.constBound ∧
      (∀ p, ((S.historyDensity 𝔇 β x n hn).labelledTerms.term
          ((S.historyDensity 𝔇 β x n hn).trivialTerm hn)).integrand p ≠ 0 →
        ‖D.familySum p‖ ≤ Real.exp (I + 2 * b.constBound) - 1) ∧
      ∀ p, D.leadingWord p =
        ((S.historyDensity 𝔇 β x n hn).term p.1.1).leadingWord π γ p.2 := by
  obtain ⟨E, s, hE, hs, hsI⟩ := (S.historyDensity 𝔇 β x n hn).exists_constant_familySum_of_isDressed
    hn (S.carriedLoop 𝔇 β x W hW n hn) hκ hb h
  exact ⟨⟨E, fun p ↦ ((S.historyDensity 𝔇 β x n hn).term p.1.1).leadingWord π γ p.2, s,
    fun p _ ↦ hs p⟩, hE, hsI, fun _ ↦ rfl⟩

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
