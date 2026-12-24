module

public import CoreLean.RetainedUnitLatticeIIFinal
public import CoreLean.WilsonLoop.Core.UnitLatticeConditions
public import CoreLean.WilsonLoop.GaugeGroup.Connected

@[expose] public section

/-!
# The decay of the matrix of the unit lattice of a step, in upstream's terms

The decay of the unit lattice of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:unit-lattice`(ii)) bounds the kernels of `C^* Δ^{(n)} C` on the functions on `𝖻^*(𝒪)` and of
the covariance `C^{(n)}(Λ)`, `Λ ⊆ 𝒪`, by `B₇ e^{-δ₃ |b_- - b'_-| / a_n}`.  Upstream proves the
bounds of the entries of the matrix `Γ_R` of the form on the functions on `𝖻^*(Λ)`, in the
coordinates of an orthonormal basis of `𝔤`, and of its inverse, for every `Λ`
(`RetainedUnit.unit_lattice_ii_final`, `RetainedUnitLatticeIIFinal.lean`), at a regular background
with a positive constant, a Dirichlet domain of cells, and a real coordinate setting of the step of
a fixed radius `r_M ≤ r_G/(16 L)`.

This file states upstream's theorem at the settings of the step at a regular field
(`CoordSetting.IsStepAt`), the Dirichlet domain the torus, in the form of
`exists_le_re_unitForm_of_isStepAt` (`Core/UnitLatticeKernel.lean`): the constants depend on `L`,
`G` and the radius `r_M` only, the block size `M_c ≥ L` is `unitLatticeBlockSize` of
upstream's numbers, and one rate and one constant serve the matrix and its inverse.  Our
kernels are read from these matrices in `Core/UnitLattice.lean`
(`DomainSeq.unitLattice_decay`), through `Core/UnitCovarianceBridge.lean`.

## Main statements

* `CoreLean.RetainedUnit.exists_GamR_decay_of_isStepAt`: there are `κ ≥ 0`, `θ > 0`, `a₉ > 0` and
  `M_c ≥ L`, depending on `L`, `G` and `r_M` only, such that at every setting of the step of the
  radius `r₀(r_M)` at a field `U ∈ 𝔘(α)`, `M α ≤ a₉`, the entries of `Γ_R` and of `Γ_R⁻¹` on the
  functions on `𝖻^*(Λ)`, for every `Λ`, are at most `κ e^{-θ |b_i - b_j|_∞}`.

## Implementation notes

* **The hypotheses of upstream's theorem.**  The setting of the step is real
  (`exists_isReal_of_isStepAt`); the regularity constant is made positive
  (`exists_pos_regularField_of_mul_le`); the conditions on the block size and the separation
  follow from `M ≥ M_c` (`IsStepSequence.unitLatticeBlockSize_le`); the torus is a wide Dirichlet
  domain containing every neighbourhood.
* **One rate.**  Upstream's rate of `Γ_R⁻¹` is `θ_C = min(θ/2, γ₀θ/(6κK))`,
  `K = 4 dim𝔤 (2/(1 - e^{-θ/16}))⁴ + 1`, at most the rate `θ` of `Γ_R`; the statement takes `θ_C`
  for both, and the larger of `κ` and `2/γ₀` as the constant.

## References

* Core, `thm:unit-lattice`(ii) and its proof, `lem:kernel-inverse`, `def:unit-form`(iii),
  `def:step-setting`, `def:coordinate-setting`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices MultiscaleAverages SequenceAverages RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`thm:unit-lattice`(ii) in upstream's terms, at the settings of the step at a regular field**
(Core, `thm:unit-lattice`(ii) and its proof, with `lem:kernel-inverse`): for a compact
connected `G` and a radius `r_M > 0` there are numbers `κ ≥ 0`, `θ > 0`, `a₉ > 0` and `M_c ≥ L`,
depending on
`L`, `G` and `r_M` only, such that for every sequence of domains `S` of a step of the order `n`
with the scale factor `L` and the block size `M ≥ M_c` (`IsStepSequence S n M_c`), every regular
field `U ∈ 𝔘(α)` of the torus with `0 ≤ α`, `M α ≤ a₉`, every radius `r` of the logarithm of `G`
with `r_M ≤ r/(16L)`, every setting `σ` of the step at `U` of the radius `r₀(r_M)`
(`CoordSetting.IsStepAt`) and every set `Λ` of points of the torus, the entries of upstream's real
matrix `Γ_R` of the form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` on the functions on `𝖻^*(Λ)` at the pair
`(U, J(U))` (the Dirichlet domain the torus), and those of its inverse, satisfy
`|Γ_R(i, j)|, |Γ_R⁻¹(i, j)| ≤ κ e^{-θ |b_i - b_j|_∞}`.

This is upstream's `unit_lattice_ii_final` with the rate of `Γ_R⁻¹` for both matrices; the
setting of the step is real (`exists_isReal_of_isStepAt`). -/
theorem exists_GamR_decay_of_isStepAt [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) {rM : ℝ} (hrM : 0 < rM) :
    ∃ κ ≥ (0 : ℝ), ∃ θ > (0 : ℝ), ∃ a₉ > (0 : ℝ), ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L → ∀ {n : ℕ},
      IsStepSequence S n Mc → ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α →
      ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ a₉ → RegularField S hG U α →
      ∀ {r : ℝ}, 0 < r → (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier →
        ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
          (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
      ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.IsStepAt S U →
      ∀ (Λ : Set (Tor (ellT S.L S.mT))) (i j : Idx hG S n σ Λ),
        |GamR hG S n Set.univ U (current (PairConcrete.aC S) hG U) σ Λ i j| ≤
            κ * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2)) ∧
          |(GamR hG S n Set.univ U (current (PairConcrete.aC S) hG U) σ Λ)⁻¹ i j| ≤
            κ * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2)) := by
  classical
  -- without a sequence of domains of the scale factor `L` the statement is empty
  by_cases hL : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · exact ⟨0, le_rfl, 1, one_pos, 1, one_pos, L, le_rfl, fun S hSL ↦ absurd ⟨S, hSL⟩ hL⟩
  obtain ⟨R₀, rfl⟩ := hL
  obtain ⟨M₁, R₁, ϱ, γ₀, a, κ, θ, κC, hγ₀, ha, hκ, hθ, -, H⟩ :=
    unit_lattice_ii_final hG G.isClosed_mats G.isConnected_carrier NeZero.one_le R₀ hrM
  obtain ⟨aR, haR, HR⟩ := exists_isReal_of_isStepAt hG R₀.L
  -- the rate of `Γ_R⁻¹`, at most that of `Γ_R`
  set θC := min (θ / 2) (γ₀ * θ / (6 * κ *
    (4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 16)))) ^ 4 + 1)))
  have hθC : 0 < θC := lt_min (half_pos hθ) (by positivity)
  have hθCθ : θC ≤ θ := (min_le_left _ _).trans (half_le_self hθ.le)
  refine ⟨max κ (2 / γ₀), hκ.le.trans (le_max_left _ _), θC, hθC, min a aR, lt_min ha haR,
    unitLatticeBlockSize R₀.L M₁ R₁ ϱ, le_unitLatticeBlockSize _ _ _ _, ?_⟩
  intro S hSL n hstep U α hα hMα hU r hr hlog hrMr σ hσ Λ i j
  rw [← hSL] at hstep
  obtain ⟨-, hM₁, hRM6, hϱ⟩ := hstep.unitLatticeBlockSize_le
  obtain ⟨α₀, hα₀, hMα₀, hU₀⟩ :=
    exists_pos_regularField_of_mul_le hG hU (hMα.trans (min_le_left _ _)) ha
  have hreal := HR S hSL hstep (le_unitLatticeBlockSize _ _ _ _) U hα
    (hMα.trans (min_le_right _ _)) hU σ hσ
  obtain ⟨hent, -, hinv, -⟩ := H S n hSL hstep.lt_k hM₁ hRM6 hϱ (hstep.empty (n + 2) (by omega))
    Set.univ (Or.inl rfl) (Or.inl rfl) (fun _ _ ↦ Set.mem_univ _) U α₀ hα₀ hU₀ hMα₀ hr hlog
    hrMr σ hσ.Vref_eq hσ.mem_cset_iff hσ.mem_bset_iff hreal Λ
  -- the rate `θ_C ≤ θ` and the constant `max(κ, 2/γ₀)` serve both bounds
  have hd : Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2)) ≤
      Real.exp (-(θC * Blocks.dinf i.1.1.2 j.1.1.2)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hθCθ (Nat.cast_nonneg _)))
  exact ⟨(hent i j).trans (mul_le_mul (le_max_left _ _) hd (Real.exp_nonneg _)
      (hκ.le.trans (le_max_left _ _))),
    (hinv i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))⟩

end RetainedUnit

end CoreLean
