module

public import CoreLean.WilsonLoop.Core.FormDefect
import CoreLean.WilsonLoop.Core.PenaltyIndependence
import CoreLean.WilsonLoop.Core.ResidualBoundsCubes

/-!
# Sources of the one-form defect on local cubes

## Main statements

* `exists_formDefect_gaugeFixing_sources` is the gauge-fixing estimate at every positive penalty.
* `exists_formDefect_sources` collects the four estimates at a common rate.
* `exists_formDefect_sources_for_galerkin` permits a smaller common rate at unit penalty.

## Implementation notes and references

Supplement `prop:form-defect` and `prop:form-galerkin`. The gauge-fixing estimate holds at
one rate for all penalties and Hölder exponents. The other three estimates hold at every
positive rate. The gauge group is compact, as in the source.
-/

public section

namespace CoreLean

open Lattices Lattices.SeqDom.IsLocalShift WalkLocal WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  (hG : G.LieInput) (L : ℕ)

/-- **The gauge-fixing estimate** of Supplement `prop:form-defect` on the local cubes, for every
positive penalty `aa`, where the source has `aa = 1`. The thresholds and the rate `δ₀` are the same
for all `aa` and `β`. The estimate at `aa = 1` is `exists_gaugeFixing_sources_one`, and the
gauge-fixing part does not depend on the penalty (`exists_gaugeFixingPart_eq`). -/
theorem exists_formDefect_gaugeFixing_sources
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc 0 1 ∧
      ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
        t.HasGaugeFixingSources U D hG aa β δ₀ C := by
  obtain ⟨m₁, e₁, d₁, α₁, δ₀, hα₁, hδ₀, H₁⟩ := exists_gaugeFixing_sources_one hG L hodd hL
  obtain ⟨m₂, e₂, d₂, α₂, hα₂, H₂⟩ := exists_gaugeFixingPart_eq hG L hodd hL
  refine ⟨max m₁ m₂, max e₁ e₂, max d₁ d₂, min α₁ α₂, δ₀, lt_min hα₁ hα₂, hδ₀,
    fun aa β ha hβ ↦ ?_⟩
  obtain ⟨C, hC, H₁⟩ := H₁ β hβ
  exact ⟨C, hC, ((H₁.and (H₂ aa δ₀ ha hδ₀.1)).mono (by omega) le_rfl le_rfl le_rfl).imp
    fun _ _ _ _ h hb ↦ (h.1 hb).congr_part (h.2 hb)⟩

/-- Supplement `prop:form-defect` from the estimates of its four parts. The thresholds,
smallness and rate are uniform in the positive penalty and the Hölder exponent.
The source uses `aa = 1`. -/
theorem exists_formDefect_sources
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc 0 1 ∧
      ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
        t.HasFormDefectSources U D hG aa β δ₀ C := by
  obtain ⟨m₁, e₁, d₁, α₁, h₁, av⟩ := exists_norm_averagingSource_le G L hodd hL
  obtain ⟨m₂, e₂, d₂, α₂, h₂, cu⟩ := exists_formDefect_curl_sources G L hodd hL
  obtain ⟨m₃, e₃, d₃, α₃, h₃, ct⟩ := exists_formDefect_curvature_sources hG L hodd hL
  obtain ⟨m₄, e₄, d₄, α₄, δ, h₄, hδ, gf⟩ := exists_formDefect_gaugeFixing_sources hG L hodd hL
  let α := min (min α₁ α₂) (min α₃ α₄)
  refine ⟨max (max m₁ m₂) (max m₃ m₄), max (max e₁ e₂) (max e₃ e₄),
    max (max d₁ d₂) (max d₃ d₄), α, δ, by unfold α; positivity, hδ, ?_⟩
  intro aa β ha hβ
  obtain ⟨K, hK, hcu⟩ := cu β hβ
  obtain ⟨J, hJ, hct⟩ := ct β hβ
  obtain ⟨H, hH, hgf⟩ := gf aa β ha hβ
  refine ⟨32 * N * (L : ℝ) ^ 4 * aa + K + J + H, by positivity, ?_⟩
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv hb
  rw [Nat.add_one_le_iff, max_lt_iff, max_lt_iff, max_lt_iff] at hm
  simp only [max_le_iff] at he hd
  have apply_bound {m' e' d' : ℕ} {u : ℝ} {P}
      (h : OnLocalCubes G L (m' + 1) e' d' u δ P)
      (hm' : m' < m) (he' : e' ≤ e) (hd' : d' ≤ S.mM) (hu' : α ≤ u) :=
    h S hSL s e m b hme heM j hj hj₀ c U hm' he' hd' ht hw hl
      (hu.le_params hu' le_rfl) (hv.le_params hu' le_rfl)
  have hav := apply_bound (av aa δ ha hδ.1) hm.1.1 he.1.1 hd.1.1
    ((min_le_left _ _).trans (min_le_left _ _)) hb
  have hc := apply_bound (hcu δ hδ.1) hm.1.2 he.1.2 hd.1.2
    ((min_le_left _ _).trans (min_le_right _ _)) hb
  have ht' := apply_bound (hct δ hδ.1) hm.2.1 he.2.1 hd.2.1
    ((min_le_right _ _).trans (min_le_left _ _)) hb
  have hg := apply_bound hgf hm.2.2 he.2.2 hd.2.2
    ((min_le_right _ _).trans (min_le_right _ _)) hb
  let T := (cubeSpec S e m b hme heM j hj c).toSeqDom
  let t := s.cubeShift b hme heM hj c hj₀
  have hsep : 2 * T.L ≤ T.R * T.L ^ T.mM := by
    change 2 * S.L ≤ S.L ^ (e - m) * S.L ^ m
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h₂ := S.three_le_L
    calc
      _ ≤ S.L ^ 2 := by rw [sq]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right S.Lpos (by omega)
  have ha' := hasActionSources_averaging t U _ aa β _ (by positivity)
    ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2)).trans hsep) (t.averagingPart_eq U hsep aa) hav
  exact hasFormDefectSources_of_parts t U _ hG aa β δ ha' hc ht' hg (by positivity) hH.le

/-- The defect input at `aa = 1` for Supplement `prop:form-galerkin`, valid
at any smaller positive common rate, on the enlargements `b ≤ 4` of Core
`def:walk-cubes`(ii). -/
theorem exists_formDefect_sources_for_galerkin
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc 0 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Set.Ioc 0 δ₀,
      OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ fun b t U D ↦ b ≤ 4 →
        t.HasFormDefectSources U D hG 1 β δ C := by
  obtain ⟨m₀, e₀, d₀, α, δ₀, hα, hδ₀, H⟩ := exists_formDefect_sources hG L hodd hL
  refine ⟨m₀, e₀, d₀, α, δ₀, hα, hδ₀, ?_⟩
  intro β hβ
  obtain ⟨C, hC, hc⟩ := H 1 β one_pos hβ
  refine ⟨C, hC, ?_⟩
  intro δ hδ S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv hb
  have hr := summationR1_anti_of_mul_le (L := L) (by omega)
    (α := 1 / 3) (δ := δ / 81) (α' := 1 / 3) (δ' := δ₀ / 81)
    (by have := hδ.1; positivity) (by gcongr; exact hδ.2)
  exact HasFormDefectSources.mono_rate _ _ _ hG hC.le hδ.2
    (hc S hSL s e m b hme heM j hj hj₀ c U hm he hd ht ((max_le_max le_rfl hr).trans hw)
      (hl.trans (mul_le_mul_of_nonneg_right hδ.2 (by positivity))) hu hv hb)

end CoreLean
