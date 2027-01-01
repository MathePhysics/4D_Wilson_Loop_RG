module

public import CoreLean.WilsonLoop.Core.FormDefectCubes
public import CoreLean.WilsonLoop.Core.FormSourceMap

/-!
# The one-form Galerkin estimate on local cubes

## Main statements

* `exists_formGalerkin_inputs` combines the defect and propagator estimates at
  common thresholds for `exists_formGalerkin_bound` on enlargements `b ≤ 4`.
* `exists_formGalerkin_inputs_of_estimates` and `exists_formGalerkin_bound_of_inputs`
  give the same reductions for any range of enlargements. For `b ≥ 5` the estimates
  are missing even with smallness through `b + 9`.

## Implementation notes and references

Supplement `prop:form-galerkin`, `lem:form-lift` and [WL] `lem:shell-reduction`.
The propagator estimates are assumed in `exists_formGalerkin_estimates`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceOperators WalkLocal Real

variable {N : ℕ}

namespace WilsonLoop

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The propagator part of Supplement `prop:form-galerkin`, with the local form
norm and the map of the three sources fixed. Assumed here: the face bound, the
preservation of the constraints and the tails of the lift (expected from Supplement
`lem:form-lift`(i)–(iii)), and the invertibility and decay bounds of the
one-form propagators `GsD` of both local sequences (expected from Core
`thm:propagators`(i), (iv), (v), (viii)). -/
theorem exists_formGalerkin_estimates (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁,
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b ≤ 4 →
        t.HasFormGalerkinEstimates hG U D δ K (localFormNorm t.fine U β)
          (t.formSourceMapₗ U) := by
  sorry

omit [CompactSpace G.carrier] in
/-- Assemble the inputs of Supplement `prop:form-galerkin` on any common range of
enlargements. The propagator and defect estimates may have different thresholds
and rates. Neither the choice of their common constants nor the compression of
the defect uses a bound on the enlargement. -/
theorem exists_formGalerkin_inputs_of_estimates (hG : G.LieInput) (L : ℕ)
    (allowed : ℕ → Prop)
    (estimates : ∃ (m e d : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁,
        OnLocalCubes G L m e d α δ fun b t U D ↦ allowed b →
          t.HasFormGalerkinEstimates hG U D δ K (localFormNorm t.fine U β)
            (t.formSourceMapₗ U))
    (sources : ∃ (m e d : ℕ) (α δ₂ : ℝ), 0 < α ∧ δ₂ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₂,
        OnLocalCubes G L m e d α δ fun b t U D ↦ allowed b →
          t.HasFormDefectSources U D hG 1 β δ C) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
      OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b t U D ↦ allowed b → ∃ u R,
        t.HasFormGalerkinEstimates hG U D δ₀ K u R ∧
        t.HasCompressedFormSources hG U D β δ₀ K u R := by
  obtain ⟨m₁, e₁, d₁, α₁, δ₁, ha₁, hδ₁, estimates⟩ := estimates
  obtain ⟨m₂, e₂, d₂, α₂, δ₂, ha₂, hδ₂, sources⟩ := sources
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁.1 hδ₂.1
  refine ⟨max m₁ m₂, max e₁ e₂, max d₁ d₂, min α₁ α₂, δ, lt_min ha₁ ha₂,
    ⟨hδ, (min_le_left _ _).trans hδ₁.2⟩, ?_⟩
  intro β hβ
  obtain ⟨K, hK, he⟩ := estimates β hβ
  obtain ⟨C, hC, hs⟩ := sources β hβ
  refine ⟨max K (2 * C), hK.trans_le (le_max_left _ _), ?_⟩
  have he' := (he δ ⟨hδ, min_le_left _ _⟩).mono (le_max_left _ m₂)
    (le_max_left _ e₂) (le_max_left _ d₂) (min_le_left _ α₂)
  have hs' := (hs δ ⟨hδ, min_le_right _ _⟩).mono (le_max_right m₁ _)
    (le_max_right e₁ _) (le_max_right d₁ _) (min_le_right α₁ _)
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv hb
  have localEst := he' S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv hb
  have defect := hs' S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv hb
  refine ⟨_, _, localEst.mono (le_max_left _ _), ?_⟩
  exact (defect.hasCompressedFormSources hC.le).mono (le_max_right _ _)
    (localFormNorm_nonneg (s.cubeShift b hme heM hj c hj₀).fine U β)

/-- Combine the two uniform estimates for Supplement `prop:form-galerkin`
at unit penalty on the enlargements `b ≤ 4` of Core `def:walk-cubes`(ii).
The thresholds and rate are chosen before the exponent.
The propagator part is assumed in `exists_formGalerkin_estimates`. The defect
sources come from `exists_formDefect_sources_for_galerkin`. -/
theorem exists_formGalerkin_inputs (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
      OnGalerkinCubes G L m₀ e₀ d₀ α δ₀ fun t U D ↦ ∃ u R,
        t.HasFormGalerkinEstimates hG U D δ₀ K u R ∧
        t.HasCompressedFormSources hG U D β δ₀ K u R := by
  obtain ⟨m, e, d, α, δ, hα, hδ, sources⟩ :=
    exists_formDefect_sources_for_galerkin hG L hodd hL
  exact exists_formGalerkin_inputs_of_estimates hG L (fun b ↦ b ≤ 4)
    (exists_formGalerkin_estimates hG L hodd hL) ⟨m + 1, e, d, α, δ, hα, hδ, sources⟩

omit [CompactSpace G.carrier] in
/-- Uniform reduction in Supplement `prop:form-galerkin` for any range of enlargements,
including all natural numbers if the inputs are available on that range. The two
additional width conditions of [WL] `lem:shell-reduction` follow at the minimum rate
from `eq:data-operator-conditions`. -/
theorem exists_formGalerkin_bound_of_inputs (hG : G.LieInput) (L : ℕ) (hL : 1 ≤ L)
    (allowed : ℕ → Prop)
    (inputs : ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b t U D ↦ allowed b → ∃ u R,
          t.HasFormGalerkinEstimates hG U D δ₀ K u R ∧
          t.HasCompressedFormSources hG U D β δ₀ K u R) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b t U D ↦ allowed b →
        HasFormGalerkinBound t hG U D β (formGalerkinRate δ₀) C := by
  obtain ⟨m₀, e₀, d₀, α, δ₀, hα, hδ, inputs⟩ := inputs
  refine ⟨m₀, e₀, d₀, α, δ₀, hα, hδ, ?_⟩
  intro β hβ
  obtain ⟨K, hK, hc⟩ := inputs β hβ
  have hr : formGalerkinRate δ₀ = δ₀ / 81 := min_eq_left (by linarith [hδ.1])
  have hp : 0 < formGalerkinRate δ₀ := by rw [hr]; exact div_pos hδ.1 (by norm_num)
  have hc1 := summationC1_pos hL (α := 1 / 3)
    (δ := formGalerkinRate δ₀) (by positivity)
  refine ⟨formGalerkinConst L β (formGalerkinRate δ₀) K, ?_, ?_⟩
  · unfold formGalerkinConst
    positivity
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hlog hu hv hb
  obtain ⟨u, R, ha, hs⟩ := hc S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hlog hu hv hb
  let T := (cubeSpec S e m b hme heM j hj c).toSeqDom
  have hTL : T.L = L := hSL
  have hRM : T.toContSeq.RM = (L : ℝ) ^ e := by
    change ((S.L ^ (e - m) * S.L ^ m : ℕ) : ℝ) = _
    rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ e), hSL, Nat.cast_pow]
  have hw' : summationR1 T.L (1 / 3) (formGalerkinRate δ₀) ≤ T.toContSeq.RM := by
    rw [hRM, hTL, hr]
    exact (le_max_right _ _).trans hw
  have hlog' : (2 + β) * log T.L ≤ 2 / 3 * formGalerkinRate δ₀ * T.toContSeq.RM := by
    rw [hRM, hTL, hr]
    have hl := log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast hL)
    linarith [mul_le_mul_of_nonneg_right hβ.2.le hl]
  rw [← hTL]
  exact formGalerkin_of_formDefect hβ hδ hK hw' hlog' ha hs

/-- **The propagators of the one-forms of two runs** (Supplement
`prop:form-galerkin`). The two additional width conditions at the minimum rate
follow from `eq:data-operator-conditions` since `δ𝓛 = δ₀`. The constant is
chosen before the local sequences, cube and configurations. We use the
enlargements `b ≤ 4` of Core `def:walk-cubes`(ii). -/
theorem exists_formGalerkin_bound (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      OnGalerkinCubes G L m₀ e₀ d₀ α δ₀ fun t U D ↦
        HasFormGalerkinBound t hG U D β (formGalerkinRate δ₀) C := by
  exact exists_formGalerkin_bound_of_inputs hG L (by omega) (fun b ↦ b ≤ 4)
    (exists_formGalerkin_inputs hG L hodd hL)

end WilsonLoop

end CoreLean
