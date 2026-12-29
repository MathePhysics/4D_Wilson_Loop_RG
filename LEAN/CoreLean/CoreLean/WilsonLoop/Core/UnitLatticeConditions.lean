module

public import CoreLean.RetainedPlaquetteFields
public import CoreLean.RetainedRegionalRegularAverages
public import CoreLean.RetainedStraddlingRegularity
public import CoreLean.RetainedUnitLatticeFinal
public import CoreLean.WilsonLoop.Core.CoordSettingStepAt

/-!
# Upstream's conditions on a step for `thm:unit-lattice`

Upstream's statements of the unit lattice of a step (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:unit-lattice`; `RetainedUnit.unit_lattice_i_bg`,
`RetainedUnit.unit_lattice_ii_final`) are taken at a sequence of domains with a block size and a
separation large against upstream's constants of the setting, at a regular field with a positive
constant, and (for (ii)) at a real coordinate setting.  This file derives these conditions from
those of a step of the Core: the block size `M ≥ M_c` with `M_c` depending on `L` and `G` only,
a field `U ∈ 𝔘(α)` with `0 ≤ α`, `M α ≤ a₉`, and the setting of the step at `U`
(`CoordSetting.IsStepAt`, `Core/CoordSettingStepAt.lean`).  It is shared by the two parts of the
theorem in upstream's terms, `Core/UnitLatticeKernel.lean` ((i)) and `Core/UnitLatticeDecay.lean`
((ii)).

## Main definitions

* `CoreLean.RetainedUnit.unitLatticeBlockSize`: the block size `M_c = max(L², M₁, 6LR₁M₁, ⌈ϱ⌉)`.

## Main statements

* `CoreLean.RetainedUnit.le_unitLatticeBlockSize`, `IsStepSequence.unitLatticeBlockSize_le`:
  `L ≤ M_c`, and a sequence of a step with the block size `M ≥ M_c` satisfies upstream's
  conditions on the block size and the separation.
* `CoreLean.RetainedUnit.exists_pos_regularField_of_mul_le`: a regular field with `M α ≤ a` is
  regular with a positive constant `α₀`, `M α₀ ≤ a`.
* `CoreLean.RetainedUnit.exists_isReal_of_isStepAt`: the setting of the step at a regular field
  with a small constant is real (`CoordSetting.IsReal`: its reference configuration lies in `G` on
  `σ.bset ∪ σ.fset`), the hypothesis of upstream's decay `unit_lattice_ii_final`.

## References

* Core, `def:step-setting`, `def:coordinate-setting`, `def:regular-fields`, `thm:unit-lattice`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices MultiscaleAverages SequenceAverages RetainedGauge

variable {N : ℕ}

/-- **The block size of a step under which upstream's `thm:unit-lattice` applies**:
`M_c = max(L², M₁, 6 L R₁ M₁, ⌈ϱ⌉)` for upstream's constants `M₁, R₁, ϱ` of the setting
(`unit_lattice_i_bg`, `unit_lattice_ii_final`); at least `L`
(`le_unitLatticeBlockSize`), and a sequence of a step with the block size `M ≥ M_c` satisfies
upstream's conditions `M₁ ≤ M`, `6 L R₁ M₁ ≤ R M`, `ϱ ≤ R M`
(`IsStepSequence.unitLatticeBlockSize_le`). -/
def unitLatticeBlockSize (L M₁ R₁ : ℕ) (ϱ : ℝ) : ℕ :=
  max (L ^ 2) (max M₁ (max (6 * L * R₁ * M₁) ⌈ϱ⌉₊))

/-- The block size `max(L², M₁, 6 L R₁ M₁, ⌈ϱ⌉)` is at least `L`. -/
theorem le_unitLatticeBlockSize (L M₁ R₁ : ℕ) (ϱ : ℝ) : L ≤ unitLatticeBlockSize L M₁ R₁ ϱ :=
  (Nat.le_self_pow two_ne_zero L).trans (le_max_left _ _)

/-- **A sequence of a step with the block size `M ≥ max(L², M₁, 6 L R₁ M₁, ⌈ϱ⌉)` satisfies
upstream's conditions** of `thm:unit-lattice` (`unit_lattice_i_bg`, `unit_lattice_ii_final`):
`L² ≤ M`, `M₁ ≤ M`, `6 L R₁ M₁ ≤ R M` and `ϱ ≤ R M`. -/
theorem IsStepSequence.unitLatticeBlockSize_le {S : SeqDom} {n M₁ R₁ : ℕ} {ϱ : ℝ}
    (hstep : IsStepSequence S n (unitLatticeBlockSize S.L M₁ R₁ ϱ)) :
    S.L ^ 2 ≤ S.L ^ S.mM ∧ M₁ ≤ S.L ^ S.mM ∧ 6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM ∧
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
  have hM := hstep.block
  have hMRM : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ S.one_le_R
  simp only [unitLatticeBlockSize, max_le_iff] at hM
  exact ⟨hM.1, hM.2.1, hM.2.2.1.trans hMRM,
    (Nat.le_ceil ϱ).trans (Nat.cast_le.2 (hM.2.2.2.trans hMRM))⟩

variable [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **A regular field with a small constant is regular with a small positive constant**: if
`U ∈ 𝔘(α)`, `0 ≤ α`, `M α ≤ a` and `a > 0`, then `U ∈ 𝔘(α₀)` with `α₀ = max(α, a/M) > 0` and
`M α₀ ≤ a`, `M = L^{m_M}` (`retained_regularField_mono`); upstream's statements of
`thm:unit-lattice` ask for a positive constant. -/
theorem exists_pos_regularField_of_mul_le (hG : G.LieInput) {S : SeqDom}
    {U : Config N (SequenceAverages.N0 S)} {α a : ℝ} (hU : RegularField S hG U α)
    (hMα : ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ a) (ha : 0 < a) :
    ∃ α₀ > 0, ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a ∧ RegularField S hG U α₀ := by
  have hM : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by
    have := S.Lpos
    positivity
  refine ⟨max α (a / ((S.L ^ S.mM : ℕ) : ℝ)), lt_max_of_lt_right (div_pos ha hM), ?_,
    RetainedVariational.retained_regularField_mono hG S U (le_max_left _ _) hU⟩
  rw [mul_max_of_nonneg _ _ hM.le, mul_div_cancel₀ _ hM.ne']
  exact max_le hMα le_rfl

/-- **The setting of the step at a regular field is real** (Core, `def:coordinate-setting`,
`def:step-setting`; upstream's `CoordSetting.IsReal`): for a compact `G` there is a number `a > 0`,
depending on `L` and `G` only, such that for every sequence of a step with the scale factor `L`
and the block size `M ≥ M_c ≥ L`, every field `U ∈ 𝔘(α)` with `0 ≤ α` and `M α ≤ a`, and every
setting `σ` of the step at `U`, of any radius, the reference configuration `V^{(n)} = M^n(U)` takes
its values in `G` on the bonds of `𝖻(𝒪)` and of `𝖿(𝒪)`.

On `𝖻(𝒪)` the average `M^n(U)` lies in `G` at the bonds with an end in `Ω_{n+1} ⊆ Ω_n` (upstream's
`retained_average_mem_G_on_domain_bond`, from the regional averages
`retained_regional_regular_averages`); on `𝖿(𝒪)` it is the fixed field, a gauge field. -/
theorem exists_isReal_of_isStepAt [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ S : SeqDom, S.L = L → ∀ {n Mc : ℕ}, IsStepSequence S n Mc → S.L ≤ Mc →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α →
      ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ a → RegularField S hG U α →
      ∀ {r₀ : ℝ} (σ : CoordSetting G r₀ (hS S) S.mT S.k n), σ.IsStepAt S U → σ.IsReal := by
  -- without a sequence of domains of the scale factor `L` the statement is empty
  by_cases hL : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · exact ⟨1, one_pos, fun S hSL ↦ absurd ⟨S, hSL⟩ hL⟩
  obtain ⟨R₀, rfl⟩ := hL
  obtain ⟨ε, hε, hreg⟩ :=
    RetainedRegionalRegularAverages.retained_regional_regular_averages G G.isClosed_mats (hS R₀)
      (SFBounds.one_le_hS R₀ R₀.three_le_L)
  have hL0 : (0 : ℝ) < (R₀.L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 R₀.Lpos) 2
  refine ⟨ε / (R₀.L : ℝ) ^ 2, div_pos hε hL0,
    fun S hSL n Mc hstep hLMc U α hα hMα hU r₀ σ hσ b hb ↦ ?_⟩
  rcases hb with hb | hb
  · have hαa : α ≤ ε / (R₀.L : ℝ) ^ 2 :=
      (le_mul_of_one_le_left hα (Nat.one_le_cast.2 (Nat.one_le_pow _ _ S.Lpos))).trans hMα
    have hLα : (S.L : ℝ) ^ 2 * α ≤ ε := by
      rw [hSL, ← le_div_iff₀' hL0]
      exact hαa
    have hreg' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε := by
      rw [hS_eq_of_L hSL]
      exact hreg
    rw [hσ.Vref_eq]
    refine RetainedStraddlingRegularity.retained_average_mem_G_on_domain_bond S hG U hreg' hU hα
      hLα (hstep.four_mul_L_le hLMc) hstep.lt_k.le b.2 b.1 ?_
    rcases (hσ.mem_bset_iff b).1 hb with h | h
    exacts [Or.inl (S.Ω_succ n h), Or.inr (S.Ω_succ n h)]
  · rw [σ.Vref_fixed b hb]
    exact σ.fixed_G b hb

end RetainedUnit

end CoreLean
