module

public import CoreLean.WilsonLoop.Proof.HistoryDensity

/-!
# The run reads the coefficients of the earlier steps only

The density `ϱ_n` of a run (`RunData.run`, Core `thm:inductive`: `ϱ_{j+1} = 𝐑 F_{j+1} T ϱ_j`) is
formed with the coefficients `c_1, …, c_n` of the factors of the steps `1, …, n` only, and so,
with the forms and the marks of its terms, it does not change when the coefficients of the later
steps do.  For the densities `ϱ^h_n` of a history ([WL] `def:construction`) this says that they read
the coefficients `β_{j+1}(h)` of the steps `j < n` only.  The induction of Core `thm:inductive`
uses it: the shared data of the order `n` fix the coefficients of the steps before `n`, and those
of the later steps are chosen afterwards (`Proof/HistoryDensityIsDensity.lean`).

## Main definitions

* `ParameterConstants.TubeSetting.historyWithForms`: `ϱ^h_n` with the component forms and the
  marks of its terms.

## Main statements

* `RunData.runWithForms_congr`, `RunData.run_congr`: the run of the order `n`, with the component
  forms and the marks of its terms, reads the coefficients `a_0, …, a_{n−1}` only.
* `ParameterConstants.TubeSetting.historyWithForms_congr`,
  `ParameterConstants.TubeSetting.historyDensity_congr`: `ϱ^h_n`, with the forms and the marks of
  its terms, reads the coefficients `β_j(h)`, `j < n`, only.

## References

* Core `thm:inductive`; [WL] `def:construction`, `eq:history-factor`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace RunData

variable (𝔇 : RunData C G) {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm)
  {a a' : ℕ → ℝ}

/-- **The run of the order `n`, with the forms and marks of its terms, reads the coefficients
`a_0, …, a_{n−1}` of the factors of its steps only.** -/
theorem runWithForms_congr :
    ∀ {n : ℕ} (hn : n ≤ C.k), (∀ i < n, a i = a' i) →
      𝔇.runWithForms f₀ a n hn = 𝔇.runWithForms f₀ a' n hn
  | 0, _, _ => rfl
  | n + 1, hn, ha => by
    have ih := runWithForms_congr (Nat.le_of_succ_le hn) fun i hi ↦ ha i (hi.trans n.lt_succ_self)
    simp only [runWithForms, recordedRun] at ih ⊢
    rw [ih, ha n n.lt_succ_self]

/-- **The density of the run of the order `n` reads the coefficients `a_0, …, a_{n−1}` only.** -/
theorem run_congr {n : ℕ} (hn : n ≤ C.k) (ha : ∀ i < n, a i = a' i) :
    𝔇.run f₀ a n hn = 𝔇.run f₀ a' n hn :=
  congrArg Sigma.fst (𝔇.runWithForms_congr f₀ hn ha)

end RunData

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  {β β' : ℕ → (ℕ → ℝ) → ℝ} (x : ℕ → ℝ)

/-- The coefficient of the factor of the step `j + 1` reads `β_{j+1}(h)` only. -/
theorem historyCoeff_congr {j : ℕ} (h : β j x = β' j x) :
    historyCoeff β x j = historyCoeff β' x j := by
  rw [historyCoeff, historyCoeff, h]

variable (β) in
/-- **`ϱ^h_n` with the component forms and the marks of its terms** ([WL] `def:construction`): the
run of the construction with forms and marks (`RunData.runWithForms`), whose projections are
`historyDensity`, `historyForm` and `historyMarks`. -/
def historyWithForms (n : ℕ) (hn : n ≤ S.k) :
    Σ ϱ : Density S.cubeSystem G n, (∀ i, (ϱ.term i).ComponentForm) × ϱ.TermMarks hn :=
  𝔇.runWithForms (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n hn

variable (β) in
/-- `ϱ^h_n` with its forms and marks is made of `historyDensity`, `historyForm` and
`historyMarks`. -/
theorem historyWithForms_eq_mk (n : ℕ) (hn : n ≤ S.k) :
    S.historyWithForms 𝔇 β x n hn =
      ⟨S.historyDensity 𝔇 β x n hn, S.historyForm 𝔇 β x n hn, S.historyMarks 𝔇 β x n hn⟩ :=
  rfl

variable (β) in
@[simp]
theorem fst_historyWithForms (n : ℕ) (hn : n ≤ S.k) :
    (S.historyWithForms 𝔇 β x n hn).1 = S.historyDensity 𝔇 β x n hn :=
  rfl

/-- **`ϱ^h_n`, with the forms and marks of its terms, reads the coefficients `β_{j+1}(h)` of the
steps `j < n` only** (`RunData.runWithForms_congr`). -/
theorem historyWithForms_congr {n : ℕ} (hn : n ≤ S.k) (h : ∀ j < n, β j x = β' j x) :
    S.historyWithForms 𝔇 β x n hn = S.historyWithForms 𝔇 β' x n hn :=
  𝔇.runWithForms_congr _ hn fun j hj ↦ historyCoeff_congr x (h j hj)

/-- **`ϱ^h_n` reads the coefficients `β_{j+1}(h)` of the steps `j < n` only.** -/
theorem historyDensity_congr {n : ℕ} (hn : n ≤ S.k) (h : ∀ j < n, β j x = β' j x) :
    S.historyDensity 𝔇 β x n hn = S.historyDensity 𝔇 β' x n hn :=
  congrArg Sigma.fst (S.historyWithForms_congr 𝔇 x hn h)

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
