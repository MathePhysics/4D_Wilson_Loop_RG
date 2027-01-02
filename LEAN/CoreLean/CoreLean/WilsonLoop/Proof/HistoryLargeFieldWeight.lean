module

public import CoreLean.WilsonLoop.Proof.LargeFieldLimit
public import CoreLean.WilsonLoop.Proof.TwoRunHistoryEstimates

/-!
# The weight of the large-field terms with the history volumes — [WL] `prop:large-field-weight`

[WL] `prop:large-field-weight` weights a term by `∏_X e^{B_h P(X)}` with the history volumes of
`eq:history-quantities`, which continue through the components of the second class.  They are
functions of the key of a term (`Density.HistoryKey`: its label with the births and the volumes of
its components), not of its label.  This file passes from the bounds of the masses with these
volumes (`ZeroCouplingSetting.WLConstruction.HasHistoryMassBound`) to the weight of the stopping
terms grouped by key (`ZeroCouplingSetting.WLConstruction.HasHistoryLargeFieldWeight`).  The sum
over the regions and the limit `ḡ → 0` are those of `Proof/LargeFieldSum.lean` and
`Proof/LargeFieldLimit.lean`.

## Main statements

* `Density.mass_trivialHistoryKey`: the key of `ℓ₀` has the mass of `ℓ₀`.
* `Density.tsum_indicator_historyTerms_le`: the weight of the terms with large fields as a sum over
  the keys other than that of `ℓ₀`.
* `ZeroCouplingSetting.WLConstruction.HasHistoryMassBound.hasHistoryLargeFieldWeight`: the bounds of
  the masses give the weight of the large-field terms, with the volumes by descent.

## References

[WL] `prop:large-field-weight`, `eq:history-quantities`, `eq:large-field-weight`.
-/

public section

noncomputable section

open scoped ENNReal

namespace CoreLean.WilsonLoop

namespace Density

variable {N n : ℕ} {G : GaugeGroup N} {C : CubeSystem} (ϱ : Density C G n) (hn : n ≤ C.k)
  (R : ϱ.Index → RegionHistory C n)

/-- The key of `ℓ₀` is the only key of its label, so it has the mass of `ℓ₀` ([WL]
`thm:stopping-identity`). -/
theorem mass_trivialHistoryKey :
    (ϱ.historyTerms hn R).mass (ϱ.trivialHistoryKey hn R) =
      ϱ.labelledTerms.mass (ϱ.trivialTerm hn) := by
  refine ((ϱ.mass_eq_tsum_historyTerms hn R (ϱ.trivialTerm hn)).trans
    (tsum_eq_single (⟨ϱ.trivialHistoryKey hn R, rfl⟩ :
      {k : ϱ.historyKeys hn R // k.1.label = ϱ.trivialTerm hn}) fun k hk ↦ ?_)).symm
  exact (hk (Subtype.ext ((ϱ.label_eq_trivialTerm_iff hn R k.1).1 k.2))).elim

/-- **The weight of the terms with large fields as a sum over the keys** `k ≠ k₀` of label, births
and history volumes ([WL] `eq:large-field-weight`), with the volumes recorded by the key. -/
theorem tsum_indicator_historyTerms_le {Bh δ : ℝ}
    (h : ϱ.toDensityExpansion.HasHistoryWeightBound hn R Bh δ) :
    ∑' k, ({ϱ.trivialHistoryKey hn R}ᶜ : Set (ϱ.historyKeys hn R)).indicator (fun k ↦
        (ϱ.historyTerms hn R).mass k * ENNReal.ofReal (∏ X : k.1.label.1.largeComponents,
          Real.exp (Bh * (k.1.counts X.1).volume))) k ≤
      ENNReal.ofReal δ * (ϱ.historyTerms hn R).mass (ϱ.trivialHistoryKey hn R) := by
  refine le_of_eq_of_le ?_ (h.tsum_le.trans_eq
    (congrArg (ENNReal.ofReal δ * ·) (ϱ.mass_trivialHistoryKey hn R).symm))
  refine (_root_.tsum_subtype ({ϱ.trivialHistoryKey hn R}ᶜ : Set (ϱ.historyKeys hn R))
    _).symm.trans ?_
  refine (ϱ.toDensityExpansion.toTermExpansion.tsum_mass_regroup_mul (ϱ.historyKeyOf hn R)
    (· ≠ ϱ.trivialHistoryKey hn R) fun k ↦ ENNReal.ofReal (∏ X : k.1.label.1.largeComponents,
      Real.exp (Bh * (k.1.counts X.1).volume))).trans ?_
  -- a term has the key of `ℓ₀` if and only if it has its label
  have hk (i : ϱ.Index) : ϱ.historyKeyOf hn R i ≠ ϱ.trivialHistoryKey hn R ↔
      (ϱ.term i).label ≠ Label.top C n hn :=
    not_congr ((ϱ.label_eq_trivialTerm_iff hn R _).symm.trans Subtype.ext_iff)
  refine Eq.trans (tsum_congr fun i ↦ ?_) ((Equiv.subtypeEquivRight hk).tsum_eq fun i ↦
    (ϱ.toDensityExpansion.term i.1).mass * ENNReal.ofReal
      (∏ X : (ϱ.term i.1).label.largeComponents,
        Real.exp (Bh * (R i.1).historyVolume ((C.pi n hn).unionSites X.1))))
  exact congrArg (fun a ↦ _ * ENNReal.ofReal a) (ϱ.prod_exp_counts_historyKeyOf hn R i.1 Bh)

end Density

namespace ZeroCouplingSetting.WLConstruction

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}

/-- **[WL] `prop:large-field-weight` with the history volumes by descent, from the bounds of the
masses**: for `p_⋆ > 4r + 1` the bounds `HasHistoryMassBound` at the stopping step give the weight
of the large-field terms grouped by label and history, with the rate of
`exists_rate_hasHistoryWeightBound`. -/
theorem HasHistoryMassBound.hasHistoryLargeFieldWeight {Bh : ℝ} {c : LargeFieldMassConstants}
    (h : w.HasHistoryMassBound Bh c)
    (hp : 4 * (w.PC.r : ℝ) + 1 < 2 * w.PC.p₁ - 14 * w.PC.r) : w.HasHistoryLargeFieldWeight Bh := by
  intro mT q hmq
  obtain ⟨δ, hδ, hlim, hrate⟩ := w.exists_rate_hasHistoryWeightBound c hp mT q
  refine ⟨δ, hδ, hlim, fun g hg hle E hE K hK D ↦ ?_⟩
  have hm := hrate g hg hle K hK _ Bh (h mT q hmq g hg hle E hE K hK)
  refine StoppingTerms.largeFieldWeightWith_of_tsum_indicator_le (hδ g) ?_
    (Density.tsum_indicator_historyTerms_le _ _ _ hm)
  exact (Density.mass_trivialHistoryKey _ _ _).trans_ne hm.mass_trivialTerm_ne_zero

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
