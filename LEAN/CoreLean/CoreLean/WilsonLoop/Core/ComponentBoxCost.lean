module

public import CoreLean.WilsonLoop.Core.BoxDenominatorRegime
public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.StepNumbersAdmissible

/-!
# The constants of the box of a treated component — `lem:component-cost`

The paragraph "The stages and the box" of the proof of `lem:component-cost` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) for the terms of `eq:box-denominator` other than
`g_n⁻² A(ζ_X, U^r_0)`: the constant `#(Λ_X ∖ G_r) (½ 𝖽 log g_n⁻² - log σ₀)` and the function
`I^r_X`.

## Main statements

* `MinimiserConstants.IsBoxDenominatorConstants.exists_abs_box_le`: the two terms are together at
  most `C ℓ_n` at small couplings, with `ℓ_n = log ĝ_n⁻²`.

## Implementation notes

* **The bound.**  The Core has `C (100 M R_n)⁴ ℓ_n`.  The box has at most `8 (100 M)⁴` free bonds,
  so that no power of `R_n` enters: the constant here depends on the group, `M` and the number of
  `prop:box-denominator`.
* **The regime** is that of `prop:box-denominator` (`MinimiserConstants.HoldsInDenominatorRegime`),
  which gives `|I^r_X| ≤ C_d M⁵`, with its condition on `p₀` and `M₀ A₀`.
* With the first class of the components the constant `c_X` of `def:left-behind`(K7), which is
  `Label.boxGaussianLog`, belongs to the lumped term; with the second it is subtracted from the
  number of the term.  So both terms are bounded separately.

## References

* Core, `lem:component-cost` ("The stages and the box"), `def:left-behind`(K7),
  `prop:box-denominator`, `eq:box-denominator`, `eq:box-density`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The terms of `eq:box-denominator` other than the action** (Core, `lem:component-cost`, "The
stages and the box"), at numbers `C_d`, `Mmin`, `ρmin` of `prop:box-denominator`: for every block
size `M`, `M₀` and constants `a` of its regime there is `γ₀ > 0` such that, at the fields of the
proposition and reference couplings of at most `γ₀`,
`|#(Λ_X ∖ G_r) (½ 𝖽 log g_n⁻² - log σ₀)| + |I^r_X| ≤ C ℓ_n`, with `ℓ_n = log ĝ_n⁻²` and
`C = 16 (𝖽 + |log σ₀|) (100 M)⁴ + |C_d| M⁵`. -/
theorem MinimiserConstants.IsBoxDenominatorConstants.exists_abs_box_le {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {c₉ Cd : ℝ} {Mmin : ℕ} {ρmin : ℕ → ℝ}
    (hK : K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin) :
    ∀ M ≥ Mmin, ∀ M₀ > (0 : ℝ), ∀ a : AdmissibleConstants,
      0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ → ∃ γ₀ > (0 : ℝ),
        ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄ ⦃𝔫 : StageNumbers S.toCubeSystem G⦄ ⦃n : ℕ⦄
          ⦃ℓ : Label S.toCubeSystem n⦄ ⦃P : ROperationParams⦄ ⦃X : Finset (S.pi n ℓ.ord_le).Idx⦄
          ⦃V : GField G (S.cellNum n)⦄, S.M = M → P.M₀ = M₀ →
          ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V → ∀ R : SignedPerm (Fin 4),
            |ℓ.boxGaussianLog P X 𝔫 R hG| +
                |ℓ.boxRemainder P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hG V| ≤
              (16 * (Module.finrank ℝ (LieSpace hG) + |Real.log (haarDensityZero hG)|) *
                (100 * M) ^ 4 + |Cd| * M ^ 5) * Real.log (ĝ n ^ (-2 : ℤ)) := by
  intro M hM M₀ hM₀ a ha
  obtain ⟨γ₁, hγ₁, h₁⟩ := hK.property M hM M₀ hM₀ a ha
  obtain ⟨γ₂, hγ₂, h₂⟩ :=
    (eventually_mem_nhdsWithin.and (a.eventually_log_inv_coupling_le one_pos)).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun S ĝ 𝔫 n ℓ P X V hSM hP hV R ↦ ?_⟩
  have hI := (h₁ S ĝ 𝔫 n ℓ P X V hSM hP (hV.mono (min_le_left _ _)) R).abs_boxRemainder_le
  obtain ⟨hx, hg₁, hε₀, -, hlog⟩ :=
    h₂ hV.isAdmissible (hV.ref_le.trans (min_le_right _ _)) n ℓ.ord_le
  have hg := hV.isAdmissible.coupling_pos ℓ.ord_le
  rw [← hV.g_eq] at hg hg₁ hlog
  have hJ := hV.isSmallOld.abs_boxGaussianLog_le hG hg hg₁ R
  set x := Real.log (ĝ n ^ (-2 : ℤ))
  have hlog' : 1 + Real.log (𝔫.g n)⁻¹ ≤ 2 * x := by
    linarith [(Real.log_le_log (inv_pos.2 hg) (inv_anti₀ (lt_min hg hε₀)
      (min_le_left _ _))).trans hlog]
  have hCd : Cd * (S.M : ℝ) ^ 5 ≤ |Cd| * S.M ^ 5 * x :=
    (mul_le_mul_of_nonneg_right (le_abs_self Cd) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hx)
  rw [hSM] at hI hJ hCd
  rw [hSM]
  refine (add_le_add hJ (hI.trans hCd)).trans ?_
  calc _ ≤ (Module.finrank ℝ (LieSpace hG) + |Real.log (haarDensityZero hG)|) * (2 * x) *
        (8 * (100 * M) ^ 4) + |Cd| * M ^ 5 * x := by gcongr
    _ = _ := by ring

end CoreLean.WilsonLoop
