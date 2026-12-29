module

public import CoreLean.WilsonLoop.Core.UnitGaussianNormalisation
public import CoreLean.WilsonLoop.Core.UnitLattice

/-!
# The Gaussian normalisation `Z^{(k)}(U)` of a step

The step from the scale `k` to the scale `k + 1` (the step `k + 1` of [WL]) of the construction
integrates the fluctuation field `B` of the unit lattice `T^{(k)}` against a Gaussian measure
whose normalisation is the δ-constrained Gaussian integral (`eq:gaussian-normalisation`)

`Z^{(k)}(U) = ∫ δ(L Q̃ B) exp[-½ ⟨B, Δ^{(k)}(U) B⟩] dB`,

over the functions `B` on the bonds `𝖻(𝕋)` of `T^{(k)}` with values in `𝔤`, with the map `Q̃` of
Core `def:unit-average` and the form `Δ^{(k)}(U)` of Core `eq:unit-form`, in the torus setting of
Core `thm:small-field-step` (all domains equal to the torus).  The proof of [WL]
`lem:zero-coupling-family` computes it in the chart `B = C B̃ + h μ` of Core `def:unit-average`:

`Z^{(k)}(U) = ∏_c |det(L q_c)|⁻¹ ∫ exp[-½ ⟨A, Γ A⟩] dA`, `Γ = C^* Δ^{(k)} C`.

`Core/UnitGaussianNormalisation.lean` proves this identity for arbitrary `UnitFormData`.
This file specialises it to the torus and proves positivity at step backgrounds.

## Main definitions

* `CoreLean.WilsonLoop.torusUnitData hG S e he R r n hn U`: the data of the form of the unit
  lattice of the step `n` on the torus at the pair `(U, J(U))`, for the torus sequence
  `𝕋 = Ω_1 = ⋯ = Ω_{n+1}` (`DomainSeq.torus`).
* `CoreLean.WilsonLoop.gaussianNormalisation hG S e he R r n hn U`: `Z^{(n)}(U)` of [WL]
  `eq:gaussian-normalisation`.

## Main statements

* `CoreLean.WilsonLoop.gaussianNormalisation_eq`, `gaussianNormalisation_pos_of_posDef` give
  the integral formula and positivity on the torus.
* `CoreLean.WilsonLoop.StepPoint.exists_isRealUnitAverage_posDef_background`: at the background
  of a step the average is real and `Γ` is positive definite, with numbers uniform in the
  construction: the hypotheses of the closed form.
* `CoreLean.WilsonLoop.exists_pos_gaussianNormalisation_stepBackground`,
  `CoreLean.WilsonLoop.gaussianNormalisation_stepBackground_pos`: `Z^{(n)} > 0` at the background
  of the torus setting: the background is a real setting (Core `prop:unit-linearising`(iv),
  `StepPoint.exists_isRealUnitAverage_background`) and `Γ = C^* Δ^{(n)} C` is positive definite
  there (Core `thm:unit-lattice`(i), `DomainSeq.exists_unitLattice_posDef`); the block size `M_c`
  depends on `L` and `G` only.

## Implementation notes

* **The torus.**  [WL] takes `Z^{(k)}` on the tori of the chain `𝔗_∞`; here it is defined on the
  torus of any `Scales` with `n + 1 ≤ k` steps.  The block size `M = L^e` and the separation `R`
  of the sequence are parameters of the Core's torus setting and are kept as parameters, since the
  old sequence of upstream (`RetainedUnit.oldSeq D.toSeqDom n`) records them.  `Z^{(n)}` does not
  depend on them (`gaussianNormalisation_congr_params`, `Core/GaussianNormalisationReparam.lean`).
* **Not here.**  The identification of `log Z^{(k)}(U)` with the sum of the family of order zero
  (the rest of `lem:zero-coupling-family`) needs `lem:jacobian-factor`(iv) and
  `lem:determinant-polymers`(iii).

## References

* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family` and its proof.
* Core, `def:unit-average`, `def:coordinate-setting`, `lem:unit-average-bond`(i), (iv),
  `prop:unit-linearising`(iv), `def:unit-form`, `thm:unit-lattice`(i),
  `thm:small-field-step`(iii).
-/

@[expose] public section

open MeasureTheory Function

open scoped NNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The torus -/

section Torus

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT)
  (R : ℕ) [NeZero R] (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The data of the form of the unit lattice of the step `n` on the torus** at a configuration
`U` of the fine lattice: the data of the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}`
(`DomainSeq.torus`, the torus setting of Core `thm:small-field-step`) at the pair `(U, J(U))`,
`J(U)` the current of `U` with the fine spacing (Core, `eq:current`).  Its sets are `𝖻' = 𝖻(𝕋)`
and `𝖼' = 𝖼(𝕋)`, and its form is `Δ^{(n)}(U)` of Core `eq:unit-form`. -/
def torusUnitData (U : Config N S.size) : UnitFormData N S.L (S.cellNum (n + 1)) :=
  (DomainSeq.torus S e he R (n + 1) hn).stepData r n hn U (current (S.spacing 0 : ℂ) hG U)

omit [NeZero N] in
variable {S e he R r n hn} in
/-- The coordinate sets of the torus data are those of the step of the torus sequence, whatever
the configuration. -/
theorem sets_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).sets =
      (DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn :=
  rfl

/-- **The Gaussian normalisation `Z^{(n)}(U)`** ([WL] `eq:gaussian-normalisation`), the
normalisation of the step from the scale `n` to the scale `n + 1` ([WL]'s step `n + 1`), at a
configuration `U` of the fine lattice of the torus:
`∫ δ(L Q̃ B) exp[-½ ⟨B, Δ^{(n)}(U) B⟩] dB` over the functions `B` on `𝖻(𝕋)` with values in `𝔤`
(`unitGaussianNormalisation` at `torusUnitData`).  It does not depend on the block size
`M = L^e` and the separation `R` of the torus sequence (`gaussianNormalisation_congr_params`). -/
def gaussianNormalisation (U : Config N S.size) : ℝ :=
  unitGaussianNormalisation hG (torusUnitData hG S e he R r n hn U)

/-- **`Z^{(n)}` at the background of the torus setting** is the normalisation of the data of the
step at the background (`DomainSeq.stepBackgroundData`). -/
theorem gaussianNormalisation_stepBackground [CompactSpace G.carrier] (hr : G.IsLogRadius r)
    (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) (V : Data G S) :
    gaussianNormalisation hG S e he R r n hn
        ((DomainSeq.torus S e he R (n + 1) hn).stepBackground hr hG 𝔱 a₀v a₁v V) =
      unitGaussianNormalisation hG
        ((DomainSeq.torus S e he R (n + 1) hn).stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V) :=
  rfl

variable {hG S e he R r n hn} {U : Config N S.size}

/-- **The closed form of `Z^{(n)}(U)`** ([WL], the proof of `lem:zero-coupling-family`): in a real
setting, `Z^{(n)}(U) = ∏_{c ∈ 𝖼(𝕋)} |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA`, with
`Γ = C^* Δ^{(n)}(U) C` on the functions on `𝖻^*(𝕋)` (`unitGaussianNormalisation_eq`). -/
theorem gaussianNormalisation_eq
    (hV : IsRealUnitAverage G r S.L (torusUnitData hG S e he R r n hn U).config
      (torusUnitData hG S e he R r n hn U).sets.coarse) :
    gaussianNormalisation hG S e he R r n hn U =
      centralFactor hG r S.L (torusUnitData hG S e he R r n hn U).config
          (torusUnitData hG S e he R r n hn U).sets.coarse *
        ∫ x, Real.exp (-unitRealForm hG (torusUnitData hG S e he R r n hn U)
          (torusUnitData hG S e he R r n hn U).sets.starBonds x / 2) :=
  unitGaussianNormalisation_eq S.odd_L (S.three_le_cellNum_succ hn) hV

/-- **`Z^{(n)}(U) > 0`** in a real setting when `Γ = C^* Δ^{(n)}(U) C` is positive definite on
the functions on `𝖻^*(𝕋)`. -/
theorem gaussianNormalisation_pos_of_posDef
    (hV : IsRealUnitAverage G r S.L (torusUnitData hG S e he R r n hn U).config
      (torusUnitData hG S e he R r n hn U).sets.coarse)
    (hΓ : (unitRealForm hG (torusUnitData hG S e he R r n hn U)
      (torusUnitData hG S e he R r n hn U).sets.starBonds).PosDef) :
    0 < gaussianNormalisation hG S e he R r n hn U :=
  unitGaussianNormalisation_pos_of_posDef S.odd_L (S.three_le_cellNum_succ hn) hV hΓ

end Torus

section TorusBackground

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **At the background of a step, the average is real and `Γ = C^* Δ^{(n)} C` is positive
definite, with numbers uniform in the construction** (Core, `prop:unit-linearising`(iv) and
`thm:unit-lattice`(i) at the background of a step): for a connected `G` there is a block size
`M_c ≥ L`, depending on `L` and `G` only, and for every logarithm radius `r` a number `a₉ > 0`,
depending on `L`, `G` and `r` only, such that at every point of a step with the scale factor `L`,
in the setting of a step for `M_c`, with `M max(B₃, 0) ε₁ ≤ a₉`, the average `V^{(n)}` of the data
of the form at the background is a real invertible average at the bonds of `𝖼(𝒪)`
(`StepPoint.exists_isRealUnitAverage_background`) and the form `Γ` on the functions on `𝖻^*(𝒪)`
is positive definite (`DomainSeq.exists_unitLattice_posDef`), for all numbers `a^v_0, a^v_1, B₃`
and every transport rule.  These are the hypotheses of the closed form of the Gaussian
normalisation (`unitGaussianNormalisation_eq`, `unitGaussianNormalisation_pos_of_posDef`). -/
theorem StepPoint.exists_isRealUnitAverage_posDef_background
    [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ a₉ > (0 : ℝ),
      ∀ p : StepPoint G, p.S.L = L → p.IsStepSetting hr hG Mc →
        (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ a₉ →
          IsRealUnitAverage G r p.S.L (p.backgroundData hr hG).config
              (p.backgroundData hr hG).sets.coarse ∧
            (unitRealForm hG (p.backgroundData hr hG)
              (p.backgroundData hr hG).sets.starBonds).PosDef := by
  obtain ⟨Mc, hLMc, hpd⟩ := DomainSeq.exists_unitLattice_posDef hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, hpd⟩ := hpd hr
  obtain ⟨β, hβ, hreal⟩ := StepPoint.exists_isRealUnitAverage_background hr hG L
  exact ⟨min a₉ β, lt_min ha₉ hβ, fun p hS hset hαM ↦
    ⟨hreal p hS hLMc hset (hαM.trans (min_le_right _ _)),
      hpd p hS hset (hαM.trans (min_le_left _ _)) _
        (p.D.starBonds_stepCoordinateSets p.n p.succ_le_k).subset⟩⟩

/-- **`Z^{(n)} > 0` at the background of the torus setting, with numbers uniform in the
construction** (Core, `thm:small-field-step`(iii): up to the constants `c_N` and `σ_0`,
`Z^{(n)}(U_{n+1}) = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` is the factor in front of the second
integral of `eq:step-torus-identity`).  For a connected `G` there is a block size `M_c ≥ L`,
depending on `L` and `G` only, and for every logarithm radius `r` a number `a₉ > 0`, depending on
`L`, `G` and `r` only, such that at every point of a step on the torus with the scale factor `L`,
in the setting of a step for `M_c`, with `M max(B₃, 0) ε₁ ≤ a₉`, `Z^{(n)} > 0` at the background,
for all numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` and every transport rule: the average
`V^{(n)}` of the background is real and the form `Γ` is positive definite there
(`StepPoint.exists_isRealUnitAverage_posDef_background`).  The uniformity in `r` and in the
numbers of `thm:minimiser` is what a statement over the settings of the construction needs
(`eventually_pos_gaussianNormalisation_torusMovedMinimiser`). -/
theorem exists_pos_gaussianNormalisation_stepBackground
    [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ a₉ > (0 : ℝ),
      ∀ p : StepPoint G, p.S.L = L → p.IsStepSetting hr hG Mc →
        (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ a₉ →
        p.D = DomainSeq.torus p.S p.e p.e_le_mT p.R (p.n + 1) p.succ_le_k →
          0 < gaussianNormalisation hG p.S p.e p.e_le_mT p.R r p.n p.succ_le_k
            (p.background hr hG) := by
  obtain ⟨Mc, hLMc, h⟩ := StepPoint.exists_isRealUnitAverage_posDef_background hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, h⟩ := h hr
  refine ⟨a₉, ha₉, fun p hS hset hαM hD ↦ ?_⟩
  obtain ⟨hV, hp⟩ := h p hS hset hαM
  obtain ⟨S, e, he, R, D, 𝔱, n, hn, V, a₀v, a₁v, B₃, ε₁⟩ := p
  dsimp only at hD hp hV ⊢
  generalize_proofs at hD
  subst hD
  exact gaussianNormalisation_pos_of_posDef hV hp

/-- **`Z^{(n)} > 0` at the background of the torus setting** (Core, `thm:small-field-step`(iii):
up to the constants `c_N` and `σ_0`, `Z^{(n)}(U_{n+1}) = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` is
the factor in front of the second integral of `eq:step-torus-identity`): for a connected `G`, at
the steps with data small on the scale of the blocks (`StepPoint.blockSmallSteps`) with a given
`B₃` whose sequence is the torus, `Z^{(n)} > 0` at the background: the background is a real
setting of the coordinates (Core `prop:unit-linearising`(iv)) and the form `Γ` is positive definite
(`thm:unit-lattice`(i)).  The form with the numbers explicit and uniform in `r`, `a^v_0`, `a^v_1`,
`B_3` is `exists_pos_gaussianNormalisation_stepBackground`. -/
theorem gaussianNormalisation_stepBackground_pos
    [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (B₃ : ℝ) :
    ∀ᶠ p : StepPoint G in StepPoint.blockSmallSteps hr hG L, p.B₃ = B₃ →
      p.D = DomainSeq.torus p.S p.e p.e_le_mT p.R (p.n + 1) p.succ_le_k →
        0 < gaussianNormalisation hG p.S p.e p.e_le_mT p.R r p.n p.succ_le_k
          (p.background hr hG) := by
  obtain ⟨Mc, hLMc, h⟩ := exists_pos_gaussianNormalisation_stepBackground hG L
  obtain ⟨a₉, ha₉, h⟩ := h hr
  exact StepPoint.eventually_blockSmallSteps_of_forall hLMc ha₉ h B₃

end TorusBackground

end WilsonLoop

end CoreLean
