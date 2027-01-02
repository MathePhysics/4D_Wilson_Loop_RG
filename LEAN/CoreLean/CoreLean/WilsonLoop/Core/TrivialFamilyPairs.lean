module

public import CoreLean.WilsonLoop.Core.CloseOldFamilies
public import CoreLean.WilsonLoop.Core.FreeFieldPairs
public import CoreLean.WilsonLoop.Core.TrivialPairMembership

/-!
# The pairs of a family over the trivial gauge field

Supplement, the paragraph after `lem:free-field-pairs`: by `lem:free-field-pairs` with the trivial
pair as `(𝐔₀, 𝐉₀)`, the pairs `q_ϑ` and the pull-backs `P(q_ϑ, 𝔰_ϑ)` of a family over the trivial
gauge field with the fixed radii are pairs of the sets `𝔓_j(X)` of their runs. Here the
membership is in the pointwise class `deepRepOver`, which contains `𝔓_j(X)` (`derivedOver`, the
set of Core `def:derived-terms` in the maintainers' reading, MathePhysics/4D_Wilson_Loop_RG#114)
and is weaker than the Supplement's statement.

## Main statements

* `IsLocalShift.IsTrivialFamily.pairOn_mem_deepRepOver`: at every `ϑ` with `|ϑ| < 4` the pair `q_ϑ`
  of the family is a pair of run B with a deep witness over the trivial root and a representative
  of the space (`deepRepOver`), at the index `j + 1` of run B.
* `IsLocalShift.IsTrivialFamily.pullBack_mem_deepRepOver`: at every such `ϑ` the pull-back
  `P(q_ϑ, 𝔰_ϑ)` is a pair of run A in `deepRepOver`, over the trivial root of run A, at the index
  `j` of run A.

The membership of the point `q_i` in `𝔓_j(X)` (`derivedOver`) is
`IsTrivialFamily.point_mem_derivedOver`, in `Core/TrivialFamilyJoin.lean`.

## Implementation notes

* The scale `a_j` is the index `j + 1` of run B (`Core/RegularFamilies.lean`). The trivial root is
  `trivialRoot` at a scale `k' ≥ j + 1`, with the label of the whole torus, so that every domain is
  interior and separated. Its base is `1` with the form `0`; the regularity of the gauge field `1`
  in the layers asks the constant `Kreg` of the radii to be at least `1` (`hK`) and the numbers
  `reg` to be nonnegative (`hreg`), as the validity of the radii does
  (`StepRadii.IsValid.one_le_Kreg`, `StepRadii.IsValid.reg_nonneg`); the step supplies both
  (`ClassNums.valid_const`).
* The pull-back has the gauge field `M(id) = id` (`twoRunAverage_one`); its field `Y(A'_ϑ)` has
  the two numbers at most `α₂/2 ≤ ρ̄₂` on `X`, and it is a representative by the condition (ii) of
  the regular family (`IsRegularFamily.pullBack_rep`). The roots of run A are a separate pool.

## References

* Supplement `lem:free-field-pairs`, `def:regular-families`, the paragraph "a family over
  the trivial gauge field with the fixed radii".
* Core `def:derived-terms`, `def:evaluation-pairs`.
-/

@[expose] public section

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField RetainedVariational
  PairConcrete LatticePaths WilsonLoop Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The pair of forms over the trivial gauge field is the restriction of the pair moved from the
trivial root. -/
theorem WilsonLoop.BaseForms.pairOn_one_eq_restrictPair {S : SeqDom} (k' : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) (F : BaseForms N S) :
    F.pairOn X 1 = restrictPair S X
      (MovedPlaquette.move (trivialRoot S N k').P.Ub F.A (a0 S)) (F.second 1) := by
  rw [BaseForms.pairOn, BaseForms.cfg, DirectAction.move_eq_expMul]
  rfl

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} {s : A.IsLocalShift} {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)} {j : ℕ}
  {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr ρ₂ α₂ : ℝ} {F : ℂ → BaseForms N s.fine}
  {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root s.fine N)} {k' : ℕ}

/-- The two numbers of `A'_ϑ` on `X` are at most `ρ̄₂`: they are at most those on `X⁺`. -/
theorem IsTrivialFamily.sup1On_le (h : s.IsTrivialFamily QA QB Lt j X α₀ α₁ αr ρ₂ α₂ F) {ϑ : ℂ}
    (hϑ : ϑ ∈ ball (0 : ℂ) 4) : sp s.fine.L s.fine.k (j + 1) * sup1On s.fine X (F ϑ).A ≤ ρ₂ := by
  have hX : fineSet s.fine X ⊆ fineSet s.fine (plusDomain A X) :=
    preimage_mono (subset_plusDomain A X)
  refine (mul_le_mul_of_nonneg_left (supOn_mono (fun _ ↦ norm_nonneg _) fun q hq ↦
    ⟨hX hq.1, hX hq.2⟩) (Lattices.sp_pos (k := s.fine.k) s.fine.Lpos (j + 1)).le).trans
    (h.trivial_sup ϑ hϑ)

/-- The gradient of `A'_ϑ` on `X`, with the trivial transports, is at most `ρ̄₂`. -/
theorem IsTrivialFamily.supGradOn_le (h : s.IsTrivialFamily QA QB Lt j X α₀ α₁ αr ρ₂ α₂ F)
    {ϑ : ℂ} (hϑ : ϑ ∈ ball (0 : ℂ) 4) :
    sp s.fine.L s.fine.k (j + 1) ^ 2 * supGradOn s.fine X 1 (F ϑ).A ≤ ρ₂ := by
  have hX : fineSet s.fine X ⊆ fineSet s.fine (plusDomain A X) :=
    preimage_mono (subset_plusDomain A X)
  refine (mul_le_mul_of_nonneg_left (supOn_mono (fun _ ↦ norm_nonneg _) fun q hq ↦ hq.mono hX)
    (pow_nonneg (Lattices.sp_pos (k := s.fine.k) s.fine.Lpos (j + 1)).le 2)).trans
    (h.trivial_grad ϑ hϑ)

/-- **The pairs of a family over the trivial gauge field are pairs of `𝔓_j(X)`** (Supplement, the
paragraph after `lem:free-field-pairs`): for `ρ̄`, `α₀ ≤ r̄₀/(2C_J)`, `α₁ ≤ r̄₁/2` as in Core
`eq:pairs-machinery` and `ρ₂ ≤ ρ̄₂ = c r̄₀`, at every `ϑ` with `|ϑ| < 4` the pair `q_ϑ` on the bonds
of `X`, with the gauge field `id`, is a pair of `𝔓_j(X)` of run B (`deepRepOver`, at the index
`j + 1` of run B), over the trivial pair as a root of `𝓡₀`, by `lem:free-field-pairs`. -/
theorem IsTrivialFamily.pairOn_mem_deepRepOver
    (h : s.IsTrivialFamily QA QB Lt j X α₀ α₁ αr ρ₂ α₂ F) (hρ : ρ.IsFreeFieldRadii r₀ r₁)
    (hK : 1 ≤ ρ.Kreg) (hreg : ∀ i, 0 ≤ ρ.reg i) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hρ₂ : ρ₂ ≤ c * r₀) (hk : j + 1 ≤ s.fine.k) (hk' : j + 1 ≤ k')
    (hr : trivialRoot s.fine N k' ∈ 𝓡₀) {ϑ : ℂ} (hϑ : ϑ ∈ ball (0 : ℂ) 4) :
    ((F ϑ).pairOn X 1, restrictSupport s.fine (fineSet s.fine X) 1) ∈
      deepRepOver QB ρ r₀ r₁ c 𝓡 𝓡₀ (j + 1) α₀ α₁ X := by
  have hX : fineSet s.fine X ⊆ fineSet s.fine (plusDomain A X) :=
    preimage_mono (subset_plusDomain A X)
  rw [BaseForms.pairOn_one_eq_restrictPair k']
  refine freeField_mem_deepRepOver (Ω := fun _ ↦ univ) (F₀ := 0) hρ hα₀ hα₁ hk hr
    ⟨hk', rfl, fun _ _ ↦ subset_rfl, fun _ _ ↦ subset_rfl, subset_univ _⟩
    (hρ.isExplicit_trivial QB (j + 1) X) (fun _ _ _ _ ↦ trivial) ⟨rfl, fun _ _ _ _ _ _ ↦ trivial⟩
    (hρ.hasBaseForm_one hK hreg rfl rfl rfl) (fun μ x hx ↦ h.form_mem ϑ hϑ μ x ⟨hX hx.1, hX hx.2⟩)
    ((h.sup1On_le hϑ).trans hρ₂) ((h.supGradOn_le hϑ).trans hρ₂)
    (A' := restrictForm s.fine X (F ϑ).A) ?_
  rw [← BaseForms.pairOn_one_eq_restrictPair]
  exact h.rep ϑ hϑ

/-- **The pull-backs of a family over the trivial gauge field are pairs of `𝔓_j(X)` of run A**
(Supplement, the paragraph after `lem:free-field-pairs`): in the setting of
`IsTrivialFamily.pairOn_mem_deepRepOver`, with `α₂ ≤ ρ̄₂ = c r̄₀`, at every `ϑ` with `|ϑ| < 4` the
pull-back `P(q_ϑ, 𝔰_ϑ) = (e^{ia₀Y(A'_ϑ)}, f^A_{Π𝔰_ϑ})` on the bonds of `X`, with the gauge field
`M(id) = id`, is a pair of `𝔓_j(X)` of run A (`deepRepOver`, at the index `j` of run A), over the
trivial pair as a root of run A, by `lem:free-field-pairs`: the two numbers of `Y(A'_ϑ)` on `X` are
at most `α₂/2 ≤ ρ̄₂` (`image_sup`, `image_grad`), and the pull-back is a representative of
`𝔘^{c,A}_j(X; α₀, α₁)` (`pullBack_rep`). -/
theorem IsTrivialFamily.pullBack_mem_deepRepOver
    (h : s.IsTrivialFamily QA QB Lt j X α₀ α₁ αr ρ₂ α₂ F) (hρ : ρ.IsFreeFieldRadii r₀ r₁)
    (hK : 1 ≤ ρ.Kreg) (hreg : ∀ i, 0 ≤ ρ.reg i) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hα₂ : α₂ ≤ c * r₀) (hk : j ≤ A.k) (hk' : j ≤ k') {𝓡A 𝓡A₀ : Set (Root A N)}
    (hr : trivialRoot A N k' ∈ 𝓡A₀) {ϑ : ℂ} (hϑ : ϑ ∈ ball (0 : ℂ) 4) :
    ((s.pullForms 1 Lt (F ϑ)).pairOn X (s.twoRunAverage 1),
      restrictSupport A (fineSet A X) (s.twoRunAverage 1)) ∈
      deepRepOver QA ρ r₀ r₁ c 𝓡A 𝓡A₀ j α₀ α₁ X := by
  have hsup := h.image_sup ϑ hϑ
  have hgrad := h.image_grad ϑ hϑ
  -- `α₂/2 ≤ ρ̄₂`, since `α₂ ≥ 0` by the first bound
  have hα₂' : α₂ / 2 ≤ c * r₀ := by
    have : 0 ≤ sp A.L A.k j * sup1On A X (s.pullForms 1 Lt (F ϑ)).A :=
      mul_nonneg (Lattices.sp_pos (k := A.k) A.Lpos j).le
        (supOn_nonneg fun _ ↦ norm_nonneg _)
    linarith
  have hrep := h.pullBack_rep ϑ hϑ
  rw [twoRunAverage_one] at hrep ⊢
  rw [BaseForms.pairOn_one_eq_restrictPair k'] at hrep ⊢
  exact freeField_mem_deepRepOver (Ω := fun _ ↦ univ) (F₀ := 0) hρ hα₀ hα₁ hk hr
    ⟨hk', rfl, fun _ _ ↦ subset_rfl, fun _ _ ↦ subset_rfl, subset_univ _⟩
    (hρ.isExplicit_trivial QA j X) (fun _ _ _ _ ↦ trivial) ⟨rfl, fun _ _ _ _ _ _ ↦ trivial⟩
    (hρ.hasBaseForm_one hK hreg rfl rfl rfl) (fun μ x hx ↦ hrep.form_mem ⟨(μ, x), hx⟩)
    (hsup.trans hα₂') (hgrad.trans hα₂') hrep

end Lattices.SeqDom.IsLocalShift

end CoreLean
