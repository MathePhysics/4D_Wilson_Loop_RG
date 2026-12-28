module

public import CoreLean.WalkSupportSet
public import CoreLean.RetainedLandauDivergenceStatement
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedGaugeTruncation
public import CoreLean.LocalUnitsUnits
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The weighted suprema of functions carried between two sequences

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The norms `‖·‖_{∞,*}` of the inner charts are
suprema over the sites of values weighted by the spacing `a₀L^{sc(x)}` of the block of the site, the scale being that
of the sequence of the chart. For two sequences `T₁`, `T₂` (the settings of corresponding charts) and a function `f'`
on the sites of `T₂` whose nonzero values are values of `f` at sites with the same spacing, the weighted supremum of
`f'` is at most that of `f` (`valueNorm_transport_gen`); with the spacings of the sites of `X` and of their images equal
(`minimal_sc_map` for the minimal sequences), this is the norm of the transported comparison solution.
* `site_add_right_cancel`, `ofs_zero_apply`, `valueNorm_transport_gen`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex

variable {N : ℕ}

/-- Cancellation of a summand on the right in the sites. -/
lemma site_add_right_cancel {n : ℕ} {a b c : Site n} (h : a + c = b + c) : a = b := add_right_cancel h

/-- The offset by `0` at a coordinate. -/
lemma ofs_zero_apply {n : ℕ} (y : Site n) (σ : Fin 4) : LatticePaths.ofs y 0 σ = y σ := by
  simp [LatticePaths.ofs]

/-- **The weighted supremum of a function carried between two sequences** (see the module documentation). -/
lemma valueNorm_transport_gen {T₁ T₂ : SeqDom} {ι : Type*} [Finite ι] (σ : ℝ)
    (f : ι → Site (SequenceAverages.N0 T₁) → Matrix (Fin N) (Fin N) ℂ)
    (f' : ι → Site (SequenceAverages.N0 T₂) → Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ i y, f' i y ≠ 0 → ∃ i' x, vectorBlockSpacing T₂ y = vectorBlockSpacing T₁ x ∧ f' i y = f i' x) :
    landauValueNorm (S := T₂) (fun _ => 1) σ f' ≤ landauValueNorm (S := T₁) (fun _ => 1) σ f := by
  classical
  have hι : Nonempty ι ∨ IsEmpty ι := (isEmpty_or_nonempty ι).symm
  set P := {t | ∃ i x, t = landauSiteWeight (S := T₁) (fun _ => 1) x * vectorBlockSpacing T₁ x ^ (-σ) * ‖f i x‖}
  have hfin : P.Finite := by
    have : P = Set.range (fun p : ι × Site (SequenceAverages.N0 T₁) =>
        landauSiteWeight (S := T₁) (fun _ => 1) p.2 * vectorBlockSpacing T₁ p.2 ^ (-σ) * ‖f p.1 p.2‖) := by
      ext t; constructor
      · rintro ⟨i, x, rfl⟩; exact ⟨(i, x), rfl⟩
      · rintro ⟨⟨i, x⟩, rfl⟩; exact ⟨i, x, rfl⟩
    rw [this]; exact Set.finite_range _
  have hbdd : BddAbove P := hfin.bddAbove
  have hnn : ∀ t ∈ P, 0 ≤ t := by
    rintro t ⟨i, x, rfl⟩
    have := vectorBlockSpacing_pos T₁ x
    show 0 ≤ (1 : ℝ) * _ * _
    positivity
  unfold landauValueNorm
  rcases hι with hne | hem
  · obtain ⟨i₀⟩ := hne
    have hP : (landauSiteWeight (S := T₁) (fun _ => 1) 0 * vectorBlockSpacing T₁ 0 ^ (-σ) * ‖f i₀ 0‖) ∈ P :=
      ⟨i₀, 0, rfl⟩
    refine csSup_le ⟨_, i₀, 0, rfl⟩ ?_
    rintro t ⟨i, y, rfl⟩
    by_cases hy : f' i y = 0
    · rw [hy, norm_zero, mul_zero]
      exact (hnn _ hP).trans (le_csSup hbdd hP)
    · obtain ⟨i', x, hsp, hval⟩ := h i y hy
      refine le_csSup hbdd ⟨i', x, ?_⟩
      rw [hval, hsp]
      rfl
  · have h1 : {t | ∃ i y, t = landauSiteWeight (S := T₂) (fun _ => 1) y * vectorBlockSpacing T₂ y ^ (-σ) *
        ‖f' i y‖} = ∅ := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩; exact hem.false i
    rw [h1, Real.sSup_empty]
    exact Real.sSup_nonneg fun t ht => hnn t ht

end GridMaps
end CoreLean

end
