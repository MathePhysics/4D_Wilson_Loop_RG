module

public import CoreLean.WilsonLoop.Core.FormDefectCubes
public import CoreLean.WilsonLoop.Core.FormSourceMap
import CoreLean.WilsonLoop.Core.DivergenceDefect
import CoreLean.WilsonLoop.Core.FormLiftMaps
import CoreLean.WilsonLoop.Core.FormLiftRow
import CoreLean.WilsonLoop.Core.FormShellNorm
import CoreLean.WilsonLoop.Core.LocalCubeWide

/-!
# The one-form Galerkin estimate on local cubes

## Main statements

* `exists_formGalerkin_estimates` proves the propagator part of the estimate on
  enlargements `b ≤ 4`.
* `exists_formGalerkin_inputs` combines the defect and propagator estimates at
  common thresholds for `exists_formGalerkin_bound` on enlargements `b ≤ 4`.
* `exists_formGalerkin_inputs_of_estimates` and `exists_formGalerkin_bound_of_inputs`
  give the same reductions for any range of enlargements. For `b ≥ 5` the estimates
  are missing even with smallness through `b + 9`.

## Implementation notes and references

Supplement `prop:form-galerkin`, `lem:form-lift` and [WL] `lem:shell-reduction`.
The estimates of each run alone are `exists_hasFormRunBounds` and `exists_localFormNorm_GsD_le`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceOperators WalkLocal Real

variable {N : ℕ}

namespace WilsonLoop

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The propagator part of Supplement `prop:form-galerkin`, with the local form
norm and the map of the three sources fixed: the face bound and the preservation of the
constraints (Supplement `lem:form-lift`(i), (ii)), the invertibility of both gauge-fixed
operators and the local shell norm of run B's propagator `GsD` (Core `thm:propagators`(i),
(iv), (v), (viii)), and the lifted row of run A's. The last follows from the bounds of run A
for sources in divergence form and the dual form of `lem:form-lift`(iii). The thresholds and the
largest rate precede the Hölder exponent. -/
theorem exists_formGalerkin_estimates (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁,
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b ≤ 4 →
        t.HasFormGalerkinEstimates hG U D δ K (localFormNorm t.fine U β)
          (t.formSourceMapₗ U) := by
  obtain ⟨m₁, a₁, r₁, ha₁, hr₁, hshell⟩ := exists_localFormNorm_GsD_le hG L hodd hL
  obtain ⟨m₂, a₂, r₂, C₂, ha₂, hr₂, hC₂, hrun⟩ := exists_hasFormRunBounds hG L hodd hL
  obtain ⟨a₃, C₃, ha₃, hC₃, hlift⟩ :=
    SeqDom.IsLocalShift.exists_formLift_bound (N := N) ((L - 1) / 2)
  obtain ⟨a₄, ha₄, hface⟩ :=
    SeqDom.IsLocalShift.exists_norm_faceN_sub_le_of_isSmallNearCut (N := N) ((L - 1) / 2)
  obtain ⟨a₅, ha₅, hmaps⟩ := exists_formLift_mapsTo hG L
  let α := min (min a₁ a₂) (min (min a₃ a₄) a₅)
  have hα₁ : α ≤ a₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hα₂ : α ≤ a₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hα₃ : α ≤ a₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₄ : α ≤ a₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₅ : α ≤ a₅ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max m₁ m₂ + 1, 2, 0, α, min 1 (min r₁ r₂), by positivity,
    ⟨by positivity, min_le_left _ _⟩, fun β hβ ↦ ?_⟩
  obtain ⟨C₁, hC₁, hshell⟩ := hshell β hβ
  refine ⟨C₁ + C₃ * C₂, by positivity, fun δ hδ ↦ ?_⟩
  have hδ₁ : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
  have hδr₁ : δ ≤ r₁ := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδr₂ : δ ≤ r₂ := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hlog hU hV hb
  have hm₁ : m₁ ≤ m := by omega
  have hm₂ : m₂ ≤ m := by omega
  have cubes {P} {m' e' : ℕ} (hm' : m' ≤ m) (he' : e' ≤ e) (H : OnLocalCubes G L m' e' 0 α δ P) :=
    H S hSL s e m b hme heM j hj hj₀ c U hm' he' hd hT hw hlog hU hV
  obtain ⟨⟨Ω, hD, hB⟩, hE, hA⟩ :=
    cubes (Nat.zero_le _) he (onLocalCubes_isSmallNear G L (by omega) α δ)
  obtain ⟨-, j', hcut, hsc⟩ :=
    cubes (by omega) (Nat.zero_le _) (onLocalCubes_isSmallNearCut G L α δ) hb
  obtain ⟨havg, hmap⟩ :=
    cubes (Nat.zero_le _) (Nat.zero_le _) ((hmaps 0 0 0 δ).mono le_rfl le_rfl le_rfl hα₅)
  have hh : SequenceAverages.hS (cubeSpec S e m b hme heM j hj c).toSeqDom = (L - 1) / 2 := by
    subst hSL
    rfl
  have hrunA := hrun _ (by exact hSL) (by exact hm₂) _ _ (hA.mono hα₂)
  rw [hE] at hrunA
  have hrunB := hrun _ (by exact hSL) (by exact hm₂) _ _ (hB.mono hα₂)
  rw [← hD] at hrunB
  have hC : 0 ≤ C₃ * C₂ := by positivity
  have hℓ (v) : 0 < (s.cubeShift b hme heM hj c hj₀).formSpacing v := SeqDom.sp_pos S.Lpos _
  exact
    { unitA := hrunA.unit
      unitB := hrunB.unit
      average := havg
      lift := hmap
      face := fun ν z hz ↦ hface _ hh _ G j' U (hcut.mono hα₄) ν z hz.1
      local_bound := fun w g hg v ↦ by
        have h₁ := hshell _ (by exact hSL) (by exact hm₁) Ω U (hB.mono hα₁) w g hg v
        rw [← hD] at h₁
        refine h₁.trans ?_
        have hd := (s.cubeShift b hme heM hj c hj₀).fine.dF_nonneg v w
        have := (hℓ v).le
        change C₁ * ‖g‖ * (s.cubeShift b hme heM hj c hj₀).formSpacing v * _ ≤ _
        gcongr
        linarith
      lift_bound := (hlift _ hh (s.cubeShift b hme heM hj c hj₀) G hG j' U (hcut.mono hα₃) hsc
        r₂ C₂ δ hC₂.le ⟨hδ.1.le, hδ₁⟩ hδr₂ hrunA).mono fun y w ↦
          mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun v _ ↦ by
            have := hℓ y
            have := hℓ w
            positivity) }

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
The propagator part is `exists_formGalerkin_estimates`. The defect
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
