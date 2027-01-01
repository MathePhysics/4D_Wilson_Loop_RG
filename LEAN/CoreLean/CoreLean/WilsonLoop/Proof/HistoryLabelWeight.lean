module

public import CoreLean.WilsonLoop.Proof.TwoRunHistoryEstimates

/-!
# Large-field weights after forgetting component histories

## Main statements

* `largeFieldWeight_stoppingTerms_of_historyTerms` transfers the inequality
  `eq:large-field-weight` from terms grouped by history to terms grouped by label.
* `HasHistoryLargeFieldWeight.hasLargeFieldWeight` makes this transfer for a construction,
  preserving the function `δ` and its limit at zero.

## Implementation notes

The projection `historyCoarsening` preserves each component and its sites. A label can lose
part of the history at a treatment of the second class. Since the volume by descent counts
that part, every admissible label weight pulls back to an admissible history weight.
We sum the weighted masses along the fibres. Only the trivial key lies over the trivial
label, even when many terms of the density have that label.

## References

[WL] `eq:term-integral`, `eq:history-quantities`, `prop:large-field-weight`,
`eq:large-field-weight`, Supplement `S-def:matched-terms`(iii).
-/

public section

noncomputable section

open Set

namespace CoreLean.WilsonLoop

namespace StoppingTerms.Coarsening

variable {W W' : ℂ} {L L' K K' : ℕ} {T : StoppingTerms W L K} {T' : StoppingTerms W' L' K'}
  (π : T'.Coarsening T)

/-- Summing the masses of `eq:term-integral` with a weight constant on each fibre gives
the weighted mass sum of the coarse terms, provided the fine sum converges. -/
theorem hasSum_mass_mul (f : T.expansion.Index → ℝ)
    (hs : Summable fun κ ↦ T'.mass κ * f (π.toFun κ)) :
    HasSum (fun ℓ ↦ T.mass ℓ * f ℓ) (∑' κ, T'.mass κ * f (π.toFun κ)) := by
  refine (hs.hasSum.tsum_fiberwise π.toFun).congr_fun fun ℓ ↦ ?_
  refine ((π.hasSum_mass ℓ).mul_right (f ℓ)).tsum_eq.symm.trans (tsum_congr fun κ ↦ ?_)
  rw [show π.toFun κ.1 = ℓ from κ.2]

/-- The weighted mass sum on a set of coarse terms equals that on its preimage.
In `eq:large-field-weight` the set excludes the trivial term. -/
theorem tsum_indicator_mass_mul (f : T.expansion.Index → ℝ)
    (hs : Summable fun κ ↦ T'.mass κ * f (π.toFun κ)) (S : Set T.expansion.Index) :
    ∑' ℓ, S.indicator (fun ℓ ↦ T.mass ℓ * f ℓ) ℓ =
      ∑' κ, (π.toFun ⁻¹' S).indicator (fun κ ↦ T'.mass κ * f (π.toFun κ)) κ := by
  have he : (π.toFun ⁻¹' S).indicator (fun κ ↦ T'.mass κ * f (π.toFun κ)) =
      fun κ ↦ T'.mass κ * S.indicator f (π.toFun κ) := by
    funext κ
    rw [indicator_mul_right, ← indicator_comp_right π.toFun]
    rfl
  have hs' := hs.indicator (π.toFun ⁻¹' S)
  rw [he] at hs' ⊢
  exact ((π.hasSum_mass_mul (S.indicator f) hs').congr_fun
    (fun _ ↦ indicator_mul_right S T.mass f)).tsum_eq

/-- The trivial terms have the same mass in `eq:term-integral` if the fibre of the
trivial term is a singleton. A coarsening alone only maps the trivial term to it. -/
theorem mass_trivialTerm_eq (hπ : π.toFun ⁻¹' {T.trivialTerm} = {T'.trivialTerm}) :
    T.mass T.trivialTerm = T'.mass T'.trivialTerm := by
  rw [← π.tsum_mass, hπ]
  exact tsum_singleton _ T'.mass

end StoppingTerms.Coarsening

namespace ZeroCouplingSetting.WLConstruction

variable {N : ℕ}
variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}

/-- The projection from history keys to labels has just one key over the trivial label
of `eq:term-integral`. There are no surviving components on which to record a history. -/
theorem historyCoarsening_preimage_trivialTerm {g : ℝ}
    (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex g q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G)
    (D : w.StoppingTermsData hg hle hK E) :
    (w.historyCoarsening hg hle hmq hK E D).toFun ⁻¹'
      {(w.stoppingTerms hg hle hmq hK E D).trivialTerm} =
        {(w.historyTerms hg hle hmq hK E D).trivialTerm} := by
  exact Set.ext fun κ ↦ Density.label_eq_trivialTerm_iff _ _ _ κ

/-- The history estimate of `prop:large-field-weight`, assumed here at a single stopping
step, gives `eq:large-field-weight` for the labelled terms with the same `B_h ≥ 0` and `δ`.
The pulled-back weights obey the bound with the volumes of `eq:history-quantities`, including
the predecessors of second-class relics (Supplement `S-def:matched-terms`(iii)). -/
theorem largeFieldWeight_stoppingTerms_of_historyTerms {g Bh δ : ℝ}
    (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex g q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G)
    (D : w.StoppingTermsData hg hle hK E) (hb : 0 ≤ Bh)
    (h : (w.historyTerms hg hle hmq hK E D).LargeFieldWeightWith
      (w.descentHistory hg hle hmq hK E D).volume Bh δ) :
    (w.stoppingTerms hg hle hmq hK E D).LargeFieldWeight Bh δ := by
  let π := w.historyCoarsening hg hle hmq hK E D
  have hπ := historyCoarsening_preimage_trivialTerm hg hle hmq hK E D
  have hm := π.mass_trivialTerm_eq hπ
  refine ⟨(ENNReal.toReal_ne_zero.1 (hm.trans_ne h.mass_trivialTerm_pos.ne')).1, ?_⟩
  intro ω hω₁ hω
  -- The key and its label have the same components, with the same sites.
  obtain ⟨hs, hδ⟩ := h.summable_and_tsum_le (fun κ X ↦ ω (π.toFun κ) X)
    (fun κ X ↦ hω₁ (π.toFun κ) X) fun κ X ↦
      (hω (π.toFun κ) X).trans <| Real.exp_le_exp.2 <| mul_le_mul_of_nonneg_left
        (Nat.cast_le.2 ((w.descentHistory hg hle hmq hK E D).historyVolume_le_volume κ X)) hb
  -- The product depends only on the label, so it factors out of the sum over its keys.
  let f := fun ℓ ↦ ∏ X, ω ℓ X
  refine ⟨(π.hasSum_mass_mul f hs).summable, ?_⟩
  rw [π.tsum_indicator_mass_mul f hs, preimage_compl, hπ, hm]
  exact hδ

/-- Assuming `prop:large-field-weight` for the terms of a construction grouped by history,
the labelled terms satisfy the bound with the same nonnegative coefficient and the same
function `δ` tending to zero. -/
theorem HasHistoryLargeFieldWeight.hasLargeFieldWeight {Bh : ℝ} (hb : 0 ≤ Bh)
    (h : w.HasHistoryLargeFieldWeight Bh) : w.HasLargeFieldWeight Bh := by
  intro mT q hmq
  obtain ⟨δ, hδ, hlim, hweight⟩ := h mT q hmq
  refine ⟨δ, hδ, hlim, fun g hg hle E hq K hK D ↦ ?_⟩
  exact largeFieldWeight_stoppingTerms_of_historyTerms hg hle hmq hK.le E D hb
    (hweight g hg hle E hq K hK D)

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
