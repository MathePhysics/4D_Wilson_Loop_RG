module

public import CoreLean.WilsonLoop.Core.GaugeFixingSources
public import CoreLean.WilsonLoop.Core.ResidualDefect
public import CoreLean.WilsonLoop.Core.ResidualDifference
import CoreLean.WilsonLoop.Core.LocalCubeScalar
import CoreLean.WilsonLoop.Core.ResidualLift

/-!
# The gauge-fixing residuals of two runs on the local cubes

Let `r_B`, `r_A` be the gauge-fixing residuals of the two runs for a one-form `A` of the finer run
B. On the local cubes the five bounds `HasResidualBounds` of `r_B`, `r_A`, `r_A - Q'₁r_B`,
`𝓛'r_A - r_B` and `a₀D_Ũ r_A` hold with one constant, and with one rate for all Hölder exponents.
The sources of the gauge-fixing part of the form defect at penalty one follow.

## Main definitions

* `Lattices.SeqDom.IsLocalShift.HasResidualLift`: the bound of `𝓛'r_A - r_B` for all one-forms.

## Main statements

* `WilsonLoop.exists_hasResidualLift`: this bound on the local cubes.
* `WilsonLoop.exists_hasResidualBounds`: the five bounds on the local cubes.
* `exists_gaugeFixing_sources_one`: the gauge-fixing sources at penalty one.

## Implementation notes

The thresholds and the rate precede the Hölder exponent `β`, and the constant depends on `β`. The
source takes the rate `δ₀/81` with the `δ₀` of Core `thm:propagators`; here `δ₀` is existential. All
bounds hold for every form `A`, also outside the range of the compression to the Dirichlet domain.

## References

Supplement `prop:form-defect`, `eq:gauge-fixing-split-core`, `eq:projection-defect-core-bound`,
`def:two-local-sequences`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds SmallFieldBlocks
  PairConcrete WalkLocal WilsonLoop

variable {S : SeqDom} {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace Lattices.SeqDom.IsLocalShift

variable (s : S.IsLocalShift)

/-- The bound of the source `s₂ = 𝓛'r_A - r_B` of Supplement `prop:form-defect`
(`eq:gauge-fixing-split-core`) on every block of run B, the extra shell included, with the shell
weight and the weighted norm, for every form `A` of run B. -/
def HasResidualLift (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    (D : Set (Site (SequenceAverages.N0 s.fine))) (β δ₀ C : ℝ) : Prop :=
  ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
    ∀ x ∈ s.fineSites w,
      ‖firstLift U (s.coarseResidual hG U A) x - s.fineResidual hG U D A x‖ ≤
        C * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w

variable {s} {hG : G.LieInput} {U : Config N (SequenceAverages.N0 s.fine)}
  {D : Set (Site (SequenceAverages.N0 s.fine))} {β δ₀ C₁ C₂ C₃ C₄ : ℝ}

/-- The five bounds of Supplement `prop:form-defect` from those of each run alone, of the defect, of
the lift and of the covariant difference, with the sum of the constants. -/
theorem HasOneRunResidualBounds.hasResidualBounds
    (h₁ : s.HasOneRunResidualBounds hG U D β δ₀ C₁) (h₂ : s.HasResidualDefect hG U D β δ₀ C₂)
    (h₃ : s.HasResidualLift hG U D β δ₀ C₃) (h₄ : s.HasResidualDifference hG U β δ₀ C₄)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) :
    s.HasResidualBounds hG U D β δ₀ (C₁ + C₂ + C₃ + C₄) := by
  have hg {C} (hC : C ≤ C₁ + C₂ + C₃ + C₄) (A) (w) :
      C * gaugeFormNorm s U β A δ₀ w ≤ (C₁ + C₂ + C₃ + C₄) * gaugeFormNorm s U β A δ₀ w :=
    mul_le_mul_of_nonneg_right hC (s.gaugeFormNorm_nonneg U β δ₀ A w)
  have hϖ {C} (hC : C ≤ C₁ + C₂ + C₃ + C₄) (A) (w) :
      C * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w ≤
        (C₁ + C₂ + C₃ + C₄) * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (shellWeight_nonneg (Nat.cast_nonneg _)))
      (s.gaugeFormNorm_nonneg U β δ₀ A w)
  exact
    { fine := fun A _ w x hx ↦ (h₁.fine A w x hx).trans (hg (by linarith) A w)
      coarse := fun A _ w x hx ↦ (h₁.coarse A w x hx).trans (hg (by linarith) A w)
      defect := fun A _ w x hx ↦ (h₂ A w x hx).trans (hϖ (by linarith) A w)
      lift := fun A _ w x hx ↦ (h₃ A w x hx).trans (hϖ (by linarith) A w)
      difference := fun A _ w x hx μ ↦ (h₄ A w x hx μ).trans (hϖ (by linarith) A w) }

end Lattices.SeqDom.IsLocalShift

variable [CompactSpace G.carrier]

namespace WilsonLoop

/-- **The source `s₂ = 𝓛'r_A - r_B` on the local cubes** of Supplement `prop:form-defect`
(`eq:gauge-fixing-split-core`). The thresholds and the largest rate precede the Hölder exponent, and
the constant depends on it and on the rate. -/
theorem exists_hasResidualLift (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₀ ∈ Set.Ioc (0 : ℝ) δ₁, ∃ C : ℝ, 0 ≤ C ∧
        OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
          t.HasResidualLift hG U D β δ₀ C := by
  obtain ⟨m₁, e₁, d₁, a₁, r, ha₁, hr, H₁⟩ := exists_hasOneRunResidualBounds hG L hodd hL
  obtain ⟨m₂, e₂, d₂, a₂, δ₂, ha₂, hδ₂, H₂⟩ := exists_hasResidualDefect hG L hodd hL
  obtain ⟨a₃, K, ha₃, hK, H₃⟩ := exists_hasDivergenceBounds G L hodd hL
  obtain ⟨a₄, c, ha₄, hc, H₄⟩ :=
    SeqDom.IsLocalShift.exists_norm_firstLift_coarseResidual_sub_le N ((L - 1) / 2) (by omega)
  refine ⟨max (m₁ + 1) m₂, max e₁ e₂, max d₁ d₂, min (min a₁ a₂) (min a₃ a₄),
    min (min 1 r) δ₂,
    lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄),
    ⟨lt_min (lt_min one_pos hr) hδ₂.1, (min_le_right _ _).trans hδ₂.2⟩, fun β hβ δ₀ hδ ↦ ?_⟩
  obtain ⟨C₁, hC₁, H₁⟩ := H₁ δ₀ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  obtain ⟨C₂, hC₂, H₂⟩ := H₂ β hβ δ₀ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  refine ⟨C₂ + c * (K + C₁), by positivity, ?_⟩
  have H := (((H₁ β hβ).and H₂).and ((H₃ β hβ δ₀).and (onLocalCubes_isSmallNearCut G L a₄ δ₀))).mono
    (m' := max (m₁ + 1) m₂) (e' := max e₁ e₂) (d' := max d₁ d₂) (by omega) (by omega) (by omega)
    le_rfl
  intro S hSL s e m b hme heM j hj hj₀ c' U hm he hd hT hw hl hsU hsV hb
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := H S hSL s e m b hme heM j hj hj₀ c' U hm he hd hT hw hl hsU hsV
  obtain ⟨hR, j', hU, hsc⟩ := h₄ hb
  intro A
  exact H₄ β hβ (cubeSpec S e m b hme heM j hj c').toSeqDom (by subst hSL; rfl)
    (s.cubeShift b hme heM hj c' hj₀) hR G hG j' U _ hU hsc
    (fun y hy ↦ s.cubeShift_regB_subset b hme heM hj c' hj₀ hy) (h₁ hb) (h₃ hb) hC₁.le hK.le
    hC₂ A (h₂ hb A)

/-- **The bounds of the gauge-fixing residuals of two runs on the local cubes** of Supplement
`prop:form-defect` (`eq:projection-defect-core-bound`). The thresholds and the rate precede the
Hölder exponent, and the constant depends on it. -/
theorem exists_hasResidualBounds (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
        OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
          t.HasResidualBounds hG U D β δ₀ C := by
  obtain ⟨m₁, e₁, d₁, a₁, r₁, ha₁, hr₁, H₁⟩ := exists_hasOneRunResidualBounds hG L hodd hL
  obtain ⟨m₂, e₂, d₂, a₂, δ₂, ha₂, hδ₂, H₂⟩ := exists_hasResidualDefect hG L hodd hL
  obtain ⟨m₃, e₃, d₃, a₃, δ₃, ha₃, hδ₃, H₃⟩ := exists_hasResidualLift hG L hodd hL
  obtain ⟨m₄, e₄, d₄, a₄, r₄, ha₄, hr₄, H₄⟩ := exists_hasResidualDifference hG L hodd hL
  let δ₀ := min (min δ₂ δ₃) (min r₁ r₄)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₂.1 hδ₃.1) (lt_min hr₁ hr₄)
  have h₂ : δ₀ ≤ δ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have h₃ : δ₀ ≤ δ₃ := (min_le_left _ _).trans (min_le_right _ _)
  have h₁ : δ₀ ≤ 1 := h₂.trans hδ₂.2
  obtain ⟨C₁, hC₁, H₁⟩ := H₁ δ₀ ⟨hδ₀, le_min h₁ ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨C₄, hC₄, H₄⟩ := H₄ δ₀ ⟨hδ₀, le_min h₁ ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨max (max m₁ m₂) (max m₃ m₄), max (max e₁ e₂) (max e₃ e₄), max (max d₁ d₂) (max d₃ d₄),
    min (min a₁ a₂) (min a₃ a₄), δ₀, by positivity, ⟨hδ₀, h₁⟩, fun β hβ ↦ ?_⟩
  obtain ⟨C₂, hC₂, H₂⟩ := H₂ β hβ δ₀ ⟨hδ₀, h₂⟩
  obtain ⟨C₃, hC₃, H₃⟩ := H₃ β hβ δ₀ ⟨hδ₀, h₃⟩
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, ?_⟩
  exact ((((H₁ β hβ).and H₂).and (H₃.and (H₄ β hβ))).mono (by omega) (by omega) (by omega)
    le_rfl).imp fun _ _ _ _ h hb ↦
      (h.1.1 hb).hasResidualBounds (h.1.2 hb) (h.2.1 hb) (h.2.2 hb) hC₁.le hC₂ hC₃ hC₄.le

end WilsonLoop

/-- **The gauge-fixing sources at penalty one on the local cubes** (Supplement `prop:form-defect`,
“The gauge-fixing part: the sources”). The thresholds and the rate precede the Hölder exponent. -/
theorem exists_gaugeFixing_sources_one (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
        OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
          t.HasGaugeFixingSources U D hG 1 β δ₀ C :=
  exists_gaugeFixing_sources_one_of_residualBounds hG L hodd (by omega)
    (exists_hasResidualBounds hG L hodd hL)

end CoreLean
