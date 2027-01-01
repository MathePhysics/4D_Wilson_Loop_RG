module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.InductiveStepConditions
public import CoreLean.WilsonLoop.Proof.LocalisationNumbersShift
import CoreLean.WilsonLoop.Proof.LocalisationNumbersUniform
import CoreLean.WilsonLoop.Proof.WordRateChoice

/-!
# The numerical choices for the inductive step — [WL] `thm:inductive-step`

## Main statements

* `LocalisationNumbers.exists_blockSizeThreshold` gives a construction threshold for
  any affine word rate with nonnegative coefficients.
* `ParameterConstants.TubeSetting.exists_inductiveStepNumbers` chooses the word rate
  and the threshold together at the reserve fixed by the chord–arc bound.

## Implementation notes

The word rate enters both the counts and the least block exponent. The threshold uses
the exponent at the base cube test, so it depends only on the log radius and minimiser
constants before the construction is chosen. For a run, `e + 2 ≤ m` supplies the remaining
bound on the cube size. The counts here concern the word rate itself, before the two-run
losses of stage 3.

## References

* [WL] `app:constants`(b), `app:conditions` (stage 3), `eq:blocking-factor-condition`,
  `eq:count-conditions`, `thm:inductive-step`.
* Core `def:block-size`, `eq:block-size`.
-/

public section

namespace CoreLean.WilsonLoop

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier]

/-- [WL] `app:conditions`, stage 3. For each log radius one choice of localisation numbers
works for every choice of minimiser constants and cube test exponent, with the shift bounds of
`eq:localised-h-size`. The threshold on the block exponent enforces Core `def:block-size` for the
affine word rate whenever the cube tests fit, i.e. `e + 2 ≤ m`. -/
theorem LocalisationNumbers.exists_blockSizeThreshold (hL : 28 ≤ L)
    {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ∃ Θ : (Σ r, MinimiserConstants G r L) → WLThresholds,
      ∀ (r : ℝ) (hr : G.IsLogRadius r), ∃ LP : LocalisationNumbers G r L,
        LP.HoldsWithShift hr G.lieInput_of_compactSpace ∧
          ∀ (K : MinimiserConstants G r L) (κ : ℝ) (e m : ℕ),
            (Θ ⟨r, K⟩).m κ ≤ m → e + 2 ≤ m →
              (LP.data K e).IsBlockSize (a + s * κ) (L ^ m) := by
  classical
  have h (r : ℝ) (hr : G.IsLogRadius r) :=
    exists_holdsWithShift_hasUniformData hr G.lieInput_of_compactSpace hL
  choose LP hLP hu using h
  let Θ (σ : Σ r, MinimiserConstants G r L) : WLThresholds :=
    if hr : G.IsLogRadius σ.1 then
      { (default : WLThresholds) with
        m := fun κ ↦ ((LP σ.1 hr).data σ.2 0).mStar (a + s * κ)
        exists_m_le := ((LP σ.1 hr).data σ.2 0).exists_mStar_affine_le a s ha hs }
    else default
  refine ⟨Θ, fun r hr ↦ ⟨LP r hr, hLP r hr, ?_⟩⟩
  intro K κ e m hm he
  apply (hu r hr).isBlockSize_of_base K _ he
  simp only [Θ, dite_eq_left hr] at hm
  have hb := ((LP r hr).data K 0).isBlockSize_pow_of_mStar_le hm
  rwa [(LP r hr).data_L] at hb

namespace ParameterConstants.TubeSetting

/-- The numerical choices of [WL] `thm:inductive-step`. At the maximal reserve of
`eq:count-conditions`, choose the word rate as a function of the term rate before imposing
the block threshold of Core `def:block-size` for that same word rate. The counts here hold
before the two-run losses. Stage 3 of [WL] `app:conditions` also requires the last count
after those losses. -/
theorem exists_inductiveStepNumbers (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L) :
    ∃ f : ℝ → ℝ, ForallWLConstantsBeyond G L fun P _ C e _ _ K ↦
      C.toConstructionExponents.IsStageZero ∧ 1 ≤ f K.κ ∧ 2 ^ 10 * K.κ ≤ f K.κ ∧
      CountConditions (1 / (1.2 * 10 ^ 6 * Λ)) Λ L K.κ (f K.κ) ∧
      ∃ LP : LocalisationNumbers G P.r L,
        LP.HoldsWithShift P.isLogRadius G.lieInput_of_compactSpace ∧
        (e + 2 ≤ C.m → (LP.data P.K e).IsBlockSize (f K.κ) (L ^ C.m)) := by
  have hν : 0 < 1 / (1.2 * 10 ^ 6 * Λ) := by positivity
  obtain ⟨a, s, ha, hs, hcount⟩ :=
    exists_affine_wordRate (by positivity : 0 < Λ) hν le_rfl hL
  have h28 : 28 ≤ L := by
    have : (28 : ℝ) ≤ L := le_trans (by norm_num) ((two_pow_le_blockingThreshold Λ).trans hL)
    exact_mod_cast this
  obtain ⟨Θ, hΘ⟩ := LocalisationNumbers.exists_blockSizeThreshold (G := G) h28 ha hs
  refine ⟨fun κ ↦ a + s * κ, Θ, Filter.Eventually.of_forall ?_⟩
  intro P _ C hC e _ _ K hc hadm
  obtain ⟨h₁, h₂, hcounts⟩ := hcount K.κ hc.two_pow_nine_mul_le_κ
  obtain ⟨LP, hLP, hb⟩ := hΘ P.r P.isLogRadius
  exact ⟨hC, h₁, h₂, hcounts, LP, hLP, hb P.K K.κ e C.m hadm.m_le⟩

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
