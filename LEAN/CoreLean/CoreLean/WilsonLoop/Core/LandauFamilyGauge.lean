module

public import CoreLean.RetainedBackgroundGauge
public import CoreLean.WilsonLoop.Core.SupportBackgroundField

/-!
# The gauge transformation of the moved minimiser is real at the real rows

The Core's `thm:background-field`(iii) gives a gauge transformation `w_B` "with values in `G` for
`B` with values in `𝔤`", such that `(e^{ia₀𝓗(𝔟_B)}U₀)^{w_B}` is the minimiser in the axial gauge
of `U₀`.  In the Lean, `w_B` is upstream's principal admissible transformation of the move
(`CoreLean.RetainedVariational.constraintChartMove`).  This file derives its values in `G` for a
Landau family (`IsLandauFamilyOn`) at the real rows from upstream's
`retained_background_gauge_chart_on_blocks`: under upstream's chart condition on the blocks of the
determining set at `U₀`, a `𝔤`-valued move of small norm has a principal admissible transformation
with values in `G`, and the bound `‖𝓗(𝔟_B)‖ ≤ B₆‖B‖` of `eq:background-bounds` makes the move small
when `B₆r` is.

## Main statements

* `CoreLean.RetainedVariational.exists_principalAdmissibleTransformation_moveC_mem_carrier`: there
  is a constant `c > 0`, depending on `G` and `L` only, such that for a `G`-valued `U₀` with
  upstream's chart condition at `α ≤ L⁻²c`, every Landau family on the polydisc `‖B‖_∞ ≤ r` with
  `B₆r ≤ c/4` has a principal admissible transformation with values in `G` at the real rows.  This
  discharges `DomainSeq.IsSupportBackgroundBase.principalAdmissibleTransformation_mem` at the bases
  which have upstream's chart condition at `α` with `L²α ≤ c`, on the polydisc `‖B‖_∞ ≤ r` with
  `B₆r ≤ c/4`; not at every base of `HasSupportBackgroundField`.  There the field is proved
  from upstream's moved minimiser (`IsSupportLandauChart.principalAdmissibleTransformation_mem`),
  in the proof of `MinimiserConstants.eventually_hasSupportBackgroundField`.

## References

* Core, `thm:background-field`(iii), `eq:moved-minimiser`, `eq:background-bounds`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  PairConcrete LatticeKappa

variable {N : ℕ} [NeZero N]

/-- **The transformation of the moved minimiser is real at the real rows** (Core,
`thm:background-field`(iii): `w_B` has its values in `G` for `B` with values in `𝔤`), from
upstream's `retained_background_gauge_chart_on_blocks`: there is a constant `c > 0`, depending on
`G` and `L` only, such that, at a `G`-valued configuration `U₀` with upstream's chart condition on
the blocks of the determining set at a constant `α` with `L²α ≤ c`, for every Landau family `φ` on
the polydisc `‖B‖_∞ ≤ r` with `B₆r ≤ c/4` and every real row `B` of the polydisc, the principal
admissible transformation of `e^{ia₀φ(B)}U₀` takes its values in `G`. -/
theorem exists_principalAdmissibleTransformation_moveC_mem_carrier (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), S.L = L →
      ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ c →
      IsGField G U₀ → (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U₀ α) →
      ∀ {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))}
        {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {r B₆ : ℝ}
        {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)},
        IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ → 0 ≤ B₆ → B₆ * r ≤ c / 4 →
        ∀ B ∈ rowPolydisc G (LBond S) r, ∀ x,
          principalAdmissibleTransformation S .mean U₀ (AverageHolo.moveC U₀ (aC S • φ B)) x ∈
            G.carrier := by
  obtain ⟨c, hc, hChart⟩ := retained_background_gauge_chart_on_blocks G hGc L hL
  refine ⟨c, hc, fun S hS U₀ α hα hαc hU hP hG ΩD V₀ r B₆ φ hφ hB₆ hr B hB ↦ ?_⟩
  have hn : landauFieldNorm U₀ (fun _ ↦ 1) (φ B) ≤ c / 4 :=
    (landauFieldNorm_le_backgroundFieldNorm U₀ _).trans <|
      (hφ.complex B (rowPolydisc_subset_rowPolydiscC hB)).backgroundFieldNorm_le.trans <|
        (mul_le_mul_of_nonneg_left hB.2 hB₆).trans hr
  exact (hChart S hS U₀ α hα hαc hU hP (φ B) hn).2.2.2.2 (hφ.real B hB).mem_lie

end CoreLean.RetainedVariational
