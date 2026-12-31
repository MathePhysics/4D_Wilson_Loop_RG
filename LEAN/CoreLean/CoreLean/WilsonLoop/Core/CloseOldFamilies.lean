module

public import CoreLean.WilsonLoop.Core.RegularFamilies

/-!
# Close old families of two runs

Supplement `def:close-old-families` and the paragraph after `lem:free-field-pairs`: the old
regular terms of the two runs are close if, at the point `q` of every regular family, the term of
run B at `q` and the term of run A at the pull-back `P(q, 𝔰)` differ by at most
`E^Δ_j e^{-κd_j(X)}`, and the coefficients by at most a multiple of `E^Δ_j`.

## Main definitions

* `IsLocalShift.FamiliesClose`: the two bounds of `def:close-old-families` at the families of a
  class.
* `IsLocalShift.OldFamiliesClose`: `def:close-old-families`, the class of the regular families.
* `IsLocalShift.IsTrivialFamily`: a family over the trivial gauge field with the fixed radii.
* `IsLocalShift.OldFamiliesCloseAtTrivial`: the old families are close at the trivial gauge field.
* `IsLocalShift.OldFamiliesCloseOnTori`, `IsLocalShift.OldFamiliesCloseAtTrivialOnTori`: the two
  closeness conditions on every torus which admits the step, with constants independent of the
  torus.

## Main statements

* `IsLocalShift.isTrivialFamily_zero`: the constant family of the zero forms is a family over the
  trivial gauge field with the fixed radii.

## Implementation notes

* The terms enter as the functions `TermFamily` of the regular terms on the torus (upstream's
  `RegularTerms.E`), indexed by the shared scale `j`: the family of run B of the scale `a_j` is
  `EB j`, its index in run B being `j + 1`. Their properties as regular terms are not part of the
  definition, which states the two bounds only.
* The coefficients `β^X_j` are data, as in `HasDensities` (`DensityCouplings.β`, `familyCoeff`),
  and the number `CM^{10}K₀²` of the bound of their difference is a parameter `Cβ`.
* The source asks the bounds on every torus of `𝔗_∞` which admits the step. `OldFamiliesClose` is
  stated on one torus, that of the runs `A` and `s.fine`; `OldFamiliesCloseOnTori` quantifies over
  a family of tori, with the constants and the coefficients fixed. The tori of `𝔗_∞` and the
  families of the steps on them (the families `regularTermFamily` of the densities,
  `StepWorld.exists_regularTerms_torus`) are not yet tied to these data.
* The transpose of the lift is a function `Lt` of the gauge field of run B.

## References

* Supplement `def:close-old-families`, `def:regular-families`, `eq:pull-back`, the paragraph
  "a family over the trivial gauge field with the fixed radii" after `lem:free-field-pairs`.
* Core `def:regular-terms`, `def:derived-terms`.
-/

@[expose] public section

open Set Metric

noncomputable section

namespace CoreLean

open SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField PairConcrete
  WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (s : A.IsLocalShift)

/-- **The old families are close at the families of a class `Fam`** (Supplement
`def:close-old-families`): for every scale `1 ≤ j ≤ n`, every term `(X, z)` of the scale `j`, and
the point `q` with its forms of every family `(U, F)` of the class `Fam j X` of the scale `j` on
`X`, `|𝐄^{B,(j)}(X, q, z) - 𝐄^{A,(j)}(X, P(q, 𝔰), z)| ≤ E^Δ_j e^{-κd_j(X)}`, and
`|β^B_j - β^A_j| ≤ Cβ E^Δ_j`. The families of terms and the coefficients are indexed by the shared
scale. -/
structure FamiliesClose
    (Fam : ℕ → Set (Tor (ellT A.L A.mT)) → Config N (SequenceAverages.N0 s.fine) →
      (ℂ → BaseForms N s.fine) → Prop)
    (Lt : Config N (SequenceAverages.N0 s.fine) →
      Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A))
    (n : ℕ) (EA : ℕ → TermFamily (N := N) A) (EB : ℕ → TermFamily (N := N) s.fine)
    (βA βB : ℕ → ℝ) (κ Cβ : ℝ) (EΔ : ℕ → ℝ) : Prop where
  /-- The bound of the difference of the terms at the point of a family and at its pull-back. -/
  term : ∀ j, 1 ≤ j → j ≤ n → ∀ X, IsLocDomain A j X → ∀ z ∈ A.TL j ∩ X, ∀ U F, Fam j X U F →
    ‖EB j X ((s.familyPoint F).pairOn X U) z -
        EA j X ((s.pullForms U (Lt U) (s.familyPoint F)).pairOn X (s.twoRunAverage U)) z‖ ≤
      EΔ j * Real.exp (-κ * linearSize A j X)
  /-- The bound of the difference of the coefficients. -/
  coeff : ∀ j, 1 ≤ j → j ≤ n → |βB j - βA j| ≤ Cβ * EΔ j

/-- **The old families are close with the constants `E^Δ_j`** (Supplement
`def:close-old-families`): the two bounds hold at the point of every regular family of scale `j`
on `X` with the constants `(α₀, α₁, α_r)` (`IsRegularFamily`). The bounds of the terms, with the
constants `(α₀, α₁, E₀, κ)`, are hypotheses of the users, not of the definition. -/
def OldFamiliesClose (QA : PairSetting hG A) (QB : PairSetting hG s.fine)
    (Lt : Config N (SequenceAverages.N0 s.fine) →
      Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A))
    (n : ℕ) (EA : ℕ → TermFamily (N := N) A) (EB : ℕ → TermFamily (N := N) s.fine)
    (βA βB : ℕ → ℝ) (α₀ α₁ αr κ Cβ : ℝ) (EΔ : ℕ → ℝ) : Prop :=
  s.FamiliesClose (fun j X U F ↦ s.IsRegularFamily QA QB (Lt U) j X α₀ α₁ αr U F) Lt n EA EB βA βB
    κ Cβ EΔ

/-- **A family over the trivial gauge field with the fixed radii** (Supplement, the paragraph after
`lem:free-field-pairs`): a regular family of scale `j` on `X` with the gauge field `1` and the
constants `(α₀, α₁, α_r)`, such that for every `ϑ`, with the trivial transports, the two numbers of
`A'_ϑ` on `X⁺` are at most `ρ̄₂`, the two numbers of the form `Y(A'_ϑ)` of the image on `X` are at
most `α₂/2`, and the five numbers of the forms `Π𝔰_ϑ` on `X` are at most `3α₀/4`. In the source
`α₂ = c₁₅ min{α₀, α₁}`; here it is a parameter. -/
structure IsTrivialFamily (QA : PairSetting hG A) (QB : PairSetting hG s.fine)
    (Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)) (j : ℕ)
    (X : Set (Tor (ellT A.L A.mT))) (α₀ α₁ αr ρ₂ α₂ : ℝ) (F : ℂ → BaseForms N s.fine) : Prop
    extends IsRegularFamily s QA QB Lt j X α₀ α₁ αr 1 F where
  /-- `a_j‖A'_ϑ‖_∞ ≤ ρ̄₂` on `X⁺`. -/
  trivial_sup : ∀ ϑ ∈ ball (0 : ℂ) 4,
    sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) (F ϑ).A ≤ ρ₂
  /-- `a_j²‖∇A'_ϑ‖_∞ ≤ ρ̄₂` on `X⁺`. -/
  trivial_grad : ∀ ϑ ∈ ball (0 : ℂ) 4,
    sp s.fine.L s.fine.k (j + 1) ^ 2 * supGradOn s.fine (plusDomain A X) 1 (F ϑ).A ≤ ρ₂
  /-- `a_j‖Y(A'_ϑ)‖_∞ ≤ α₂/2` on `X`. -/
  image_sup : ∀ ϑ ∈ ball (0 : ℂ) 4, sp A.L A.k j * sup1On A X (s.pullForms 1 Lt (F ϑ)).A ≤ α₂ / 2
  /-- `a_j²‖∇Y(A'_ϑ)‖_∞ ≤ α₂/2` on `X`. -/
  image_grad : ∀ ϑ ∈ ball (0 : ℂ) 4,
    sp A.L A.k j ^ 2 * supGradOn A X 1 (s.pullForms 1 Lt (F ϑ)).A ≤ α₂ / 2
  /-- The five numbers of `Π𝔰_ϑ` on `X`, with the trivial transports, are at most `3α₀/4`. -/
  image_forms : ∀ ϑ ∈ ball (0 : ℂ) 4, DivergenceFormsOn A hG QA.βd X 1 j (3 * α₀ / 4)
    ((s.pullForms 1 Lt (F ϑ)).second 1) (s.pullForms 1 Lt (F ϑ)).K (s.pullForms 1 Lt (F ϑ)).ψ
    (s.pullForms 1 Lt (F ϑ)).p

/-- **The old families are close at the trivial gauge field with the constants `F_j`** (Supplement,
the paragraph after `lem:free-field-pairs`): the two bounds of `def:close-old-families` with `F_j`
in the place of `E^Δ_j`, the first at the point of every family over the trivial gauge field with
the fixed radii (`IsTrivialFamily`, for some `α_r`, which the gauge field `1` makes irrelevant). The
families of terms are those of the second kind, with their coefficients `β^c_j`. -/
def OldFamiliesCloseAtTrivial (QA : PairSetting hG A) (QB : PairSetting hG s.fine)
    (Lt : Config N (SequenceAverages.N0 s.fine) →
      Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A))
    (n : ℕ) (EA : ℕ → TermFamily (N := N) A) (EB : ℕ → TermFamily (N := N) s.fine)
    (βA βB : ℕ → ℝ) (α₀ α₁ ρ₂ α₂ κ Cβ : ℝ) (Fj : ℕ → ℝ) : Prop :=
  s.FamiliesClose
    (fun j X U F ↦ U = 1 ∧ ∃ αr, s.IsTrivialFamily QA QB (Lt U) j X α₀ α₁ αr ρ₂ α₂ F) Lt
    n EA EB βA βB κ Cβ Fj

/-! ### Uniformly on the tori which admit the step -/

/-- **The old families are close with the constants `E^Δ_j` on every torus which admits the step**
(Supplement `def:close-old-families`, with its quantifier over the tori of `𝔗_∞`): the tori are
indexed by `ι`, `Adm i` says that the torus `i` admits the step, and the runs, their pair settings,
the transposes of the lift and the families of terms are given on each torus, while the
coefficients `β^A_j`, `β^B_j`, the constants `(α₀, α₁, α_r)`, the rate `κ`, the constants `E^Δ_j`
and the constant `CM^{10}K₀²` of the bound of the coefficients do not depend on the torus. -/
def OldFamiliesCloseOnTori {ι : Type*} (Adm : ι → Prop) (A : ι → SeqDom)
    (s : ∀ i, (A i).IsLocalShift) (QA : ∀ i, PairSetting hG (A i))
    (QB : ∀ i, PairSetting hG (s i).fine)
    (Lt : ∀ i, Config N (SequenceAverages.N0 (s i).fine) →
      Form1 N (SequenceAverages.N0 (s i).fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 (A i)))
    (n : ℕ) (EA : ∀ i, ℕ → TermFamily (N := N) (A i)) (EB : ∀ i, ℕ → TermFamily (N := N) (s i).fine)
    (βA βB : ℕ → ℝ) (α₀ α₁ αr κ C M K₀ : ℝ) (EΔ : ℕ → ℝ) : Prop :=
  ∀ i, Adm i → (s i).OldFamiliesClose (QA i) (QB i) (Lt i) n (EA i) (EB i) βA βB α₀ α₁ αr κ
    (C * M ^ 10 * K₀ ^ 2) EΔ

/-- **The old families are close at the trivial gauge field with the constants `F_j` on every torus
which admits the step** (Supplement, the paragraph after `lem:free-field-pairs`, with the quantifier
of `def:close-old-families` over the tori of `𝔗_∞`), with the data as in
`OldFamiliesCloseOnTori`. -/
def OldFamiliesCloseAtTrivialOnTori {ι : Type*} (Adm : ι → Prop) (A : ι → SeqDom)
    (s : ∀ i, (A i).IsLocalShift) (QA : ∀ i, PairSetting hG (A i))
    (QB : ∀ i, PairSetting hG (s i).fine)
    (Lt : ∀ i, Config N (SequenceAverages.N0 (s i).fine) →
      Form1 N (SequenceAverages.N0 (s i).fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 (A i)))
    (n : ℕ) (EA : ∀ i, ℕ → TermFamily (N := N) (A i)) (EB : ∀ i, ℕ → TermFamily (N := N) (s i).fine)
    (βA βB : ℕ → ℝ) (α₀ α₁ ρ₂ α₂ κ C M K₀ : ℝ) (Fj : ℕ → ℝ) : Prop :=
  ∀ i, Adm i → (s i).OldFamiliesCloseAtTrivial (QA i) (QB i) (Lt i) n (EA i) (EB i) βA βB α₀ α₁ ρ₂
    α₂ κ (C * M ^ 10 * K₀ ^ 2) Fj

/-- **The constant family of the zero forms is a family over the trivial gauge field with the fixed
radii**, for all nonnegative constants. -/
theorem isTrivialFamily_zero (QA : PairSetting hG A) (QB : PairSetting hG s.fine)
    (hA : 0 ≤ QA.P.aV0) (hB : 0 ≤ QB.P.aV0)
    (Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)) (j : ℕ)
    (X : Set (Tor (ellT A.L A.mT))) {α₀ α₁ αr ρ₂ α₂ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) (hr : 0 ≤ αr)
    (hρ : 0 ≤ ρ₂) (hα : 0 ≤ α₂) :
    s.IsTrivialFamily QA QB Lt j X α₀ α₁ αr ρ₂ α₂ fun _ ↦ 0 := by
  have hB' := Lattices.sp_pos (k := s.fine.k) s.fine.Lpos (j + 1)
  have hA' := Lattices.sp_pos (k := A.k) A.Lpos j
  exact
    { toIsRegularFamily := s.isRegularFamily_zero QA QB hA hB Lt j X h₀ h₁ hr
      trivial_sup := fun _ _ ↦
        (mul_nonpos_of_nonneg_of_nonpos hB'.le (sup1On_zero_nonpos _)).trans hρ
      trivial_grad := fun _ _ ↦
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hB'.le 2) (supGradOn_zero_nonpos _ _)).trans hρ
      image_sup := fun _ _ ↦ by
        rw [pullForms_zero]
        exact (mul_nonpos_of_nonneg_of_nonpos hA'.le (sup1On_zero_nonpos _)).trans (by positivity)
      image_grad := fun _ _ ↦ by
        rw [pullForms_zero]
        exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hA'.le 2)
          (supGradOn_zero_nonpos _ _)).trans (by positivity)
      image_forms := fun _ _ ↦ by
        rw [pullForms_zero]
        exact BaseForms.divergenceFormsOn_zero _ _ _ _ (by positivity) }

end Lattices.SeqDom.IsLocalShift

end CoreLean
