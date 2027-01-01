module

public import CoreLean.WilsonLoop.Core.LabelValue

/-!
# The flat terms of a density summed on the block fields — [WL] `eq:flat-value-ratio`

The term `ℓ₀` of [WL] `sec:identity` "collects all the histories whose large-field components have
been treated by the operations". In a `Density` it is therefore carried by several indices, all
with the label `Label.top`; they are called *flat* here. A flat term holds no integrations: its
block field is a measure-preserving coordinate of its fields (`DensityTerm.blockEquiv`). So all
flat terms can be read on the same space, the block fields with the Haar measure, and summed there.
The sum is the density `ϱ_ℓ₀(V)` of [WL] `eq:term-integral`, and the sum with a further factor on
each term is the numerator of [WL] `eq:flat-value-ratio`.

## Main definitions

* `Density.FlatIndex`: the indices of the terms with the label of `ℓ₀`.
* `Density.flatField`: the field of a flat term over a block field.
* `Density.flatSum`: the sum of the integrands of the flat terms at a block field.
* `Density.flatNumerator`: the same sum with a factor on each term.

## Main statements

* `Density.flatSum_mulIntegrand`: the flat numerator is the flat sum of the density with the
  factor on its terms (`Density.mulIntegrand`).
* `Density.labelPart_top_eq_setIntegral_flatSum`: the flat sum is the density of the part with the
  label of `ℓ₀` with respect to the Haar measure.
* `Density.hasLabelValue_flatSum`: a function almost everywhere equal to the flat sum and
  continuous at `V` gives the value of that part at `V`.
* `Density.flatSum_representative_pos`: such a function is positive at `V` if one flat term is
  continuous and positive there. The positivity of the flat sum itself on a set of block fields is
  `Density.flatSum_pos` (`Proof/FlatSumPositivity.lean`).

## Implementation notes

* The sum runs over every index with the label of `ℓ₀`, whatever fresh term, choice of components
  or orientation the index records, and each integrand keeps its own weight. None is left out:
  the terms with components treated in the first class contribute to the integral.
* The quotient `flatNumerator / flatSum` is an average of the factors with the integrands as
  weights, so in general it is the factor of no single term: two terms with equal integrands and
  the factors `0` and `1` give `1/2`.
* `flatSum` is a `finsum`, hence `0` where infinitely many terms are nonzero. The statements which
  compare it with the density assume finitely many indices.
* Only the sum is asked to have a representative continuous at `V`. `Density.hasLabelValue_top` and
  `Density.exists_hasLabelValue_top_pos` ask it of each term.

## References

* [WL] `sec:identity`, `eq:term-integral`, `eq:flat-value-ratio`, `lem:background-averages`.
* Supplement `prop:ensemble-operation`, `eq:ensemble-gas`, `prop:flat-values`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop

namespace Density

variable {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  (ϱ : Density C G n) (hn : n ≤ C.k) (f : ∀ i, (ϱ.term i).ComponentForm)

/-! ### The flat terms on the block fields -/

omit [CompactSpace G.carrier] in
/-- The indices of the flat terms of a density: those with the label of `ℓ₀` ([WL]
`sec:identity`), whatever history they record. -/
abbrev FlatIndex := {i : ϱ.Index // (ϱ.term i).label = Label.top C n hn}

/-- The field of a flat term over the block field `V` ([WL], the proof of `lem:flat-values`: "on
the trivial term the operation `𝐓_j` holds no integrations"). -/
def flatField (i : ϱ.FlatIndex hn) (V : GField G (C.cellNum n)) : (ϱ.term i).Field :=
  ((ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top i.2) ⟨f i⟩).symm V

/-- The flat terms of a density with a factor `W i` on the term `i`, summed at the block field `V`
(the numerator of [WL] `eq:flat-value-ratio`; in Supplement `prop:ensemble-operation`(ii) it is
expected to be the integrand of the new term times `Ξ^𝒞`). -/
def flatNumerator (W : ∀ i, (ϱ.term i).Field → ℂ) (V : GField G (C.cellNum n)) : ℂ :=
  ∑ᶠ i : ϱ.FlatIndex hn,
    (ϱ.term i).integrand (ϱ.flatField hn f i V) * W i (ϱ.flatField hn f i V)

/-- The flat terms of a density summed at the block field `V` ([WL] `eq:term-integral`,
`ϱ_ℓ₀(V)`; the denominator of [WL] `eq:flat-value-ratio`). -/
def flatSum (V : GField G (C.cellNum n)) : ℂ :=
  ∑ᶠ i : ϱ.FlatIndex hn, (ϱ.term i).integrand (ϱ.flatField hn f i V)

/-- The block field of the field over `V` is `V`. -/
@[simp]
theorem toBlock_flatField (i : ϱ.FlatIndex hn) (V : GField G (C.cellNum n)) :
    (ϱ.term i).toBlock (ϱ.flatField hn f i V) = V :=
  DensityTerm.toBlock_blockEquiv_symm _ _ V

/-- With the factor `1` the flat numerator is the flat sum. -/
@[simp]
theorem flatNumerator_one : ϱ.flatNumerator hn f (fun _ _ ↦ 1) = ϱ.flatSum hn f := by
  funext V
  simp [flatNumerator, flatSum]

/-- **The flat numerator is the flat sum of the numerator density** ([WL] `eq:flat-value-ratio`:
the operations of the numerator "are those which produce the terms of the density, applied to a
function which carries one more factor"). -/
theorem flatSum_mulIntegrand (W : ∀ i, (ϱ.term i).Field → ℂ) (hW : ∀ i, Measurable (W i)) :
    (ϱ.mulIntegrand W hW).flatSum hn (fun i ↦ (f i).mulIntegrand (W i) (hW i)) =
      ϱ.flatNumerator hn f W := by
  funext V
  refine finsum_congr fun i : ϱ.FlatIndex hn ↦ ?_
  exact congrArg (fun y ↦ (ϱ.term i).integrand y * W i y)
    ((ϱ.term i).blockEquiv_mulIntegrand_symm_apply (W i) (hW i)
      (Label.Z_eq_empty_of_eq_top i.2) ⟨(f i).mulIntegrand (W i) (hW i)⟩ ⟨f i⟩ V)

/-! ### The flat sum is the density of the part with the label of `ℓ₀` -/

/-- An integrable flat term is integrable on the block fields. -/
theorem integrable_integrand_flatField (i : ϱ.FlatIndex hn)
    (hF : Integrable (ϱ.term i).integrand (ϱ.term i).measure) :
    Integrable (fun V ↦ (ϱ.term i).integrand (ϱ.flatField hn f i V)) (haarField G _) :=
  ((DensityTerm.measurePreserving_blockEquiv _ _).symm.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 hF

/-- The complex measure of a flat term is the integral of its integrand over the block fields
([WL] `eq:term-integral`). -/
theorem complexMeasure_eq_setIntegral_flatField (i : ϱ.FlatIndex hn)
    (hF : Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    {s : Set (GField G (C.cellNum n))} (hs : MeasurableSet s) :
    (ϱ.term i).complexMeasure s =
      ∫ V in s, (ϱ.term i).integrand (ϱ.flatField hn f i V) ∂haarField G _ := by
  have h := Label.Z_eq_empty_of_eq_top i.2
  simpa only [flatField] using
    (ϱ.term i).toExpansionTerm.complexMeasure_eq_setIntegral_of_measurePreserving
      ((ϱ.term i).blockEquiv h ⟨f i⟩)
      (fun y ↦ congrFun (DensityTerm.coe_blockEquiv h ⟨f i⟩).symm y)
      (DensityTerm.measurePreserving_blockEquiv h ⟨f i⟩) hF hs

variable [Finite ϱ.Index]

/-- The flat sum is integrable if the flat terms are. -/
theorem integrable_flatSum
    (hF : ∀ i : ϱ.FlatIndex hn, Integrable (ϱ.term i).integrand (ϱ.term i).measure) :
    Integrable (ϱ.flatSum hn f) (haarField G _) := by
  have := Fintype.ofFinite (ϱ.FlatIndex hn)
  unfold flatSum
  simp only [finsum_eq_sum_of_fintype]
  exact integrable_finsetSum _ fun i _ ↦ ϱ.integrable_integrand_flatField hn f i (hF i)

/-- **The flat sum is the density of the part with the label of `ℓ₀`** with respect to the Haar
measure of the block fields ([WL] `eq:term-integral`). -/
theorem labelPart_top_eq_setIntegral_flatSum
    (hF : ∀ i : ϱ.FlatIndex hn, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    {s : Set (GField G (C.cellNum n))} (hs : MeasurableSet s) :
    ϱ.labelPart (Label.top C n hn) s = ∫ V in s, ϱ.flatSum hn f V ∂haarField G _ := by
  have := Fintype.ofFinite (ϱ.FlatIndex hn)
  simp only [labelPart, tsum_fintype, flatSum, finsum_eq_sum_of_fintype]
  rw [integral_finsetSum _ fun i _ ↦
    (ϱ.integrable_integrand_flatField hn f i (hF i)).integrableOn]
  exact Finset.sum_congr rfl fun i _ ↦
    ϱ.complexMeasure_eq_setIntegral_flatField hn f i (hF i) hs

/-- **The value of the part with the label of `ℓ₀` from one representative of the flat sum** ([WL]
`eq:flat-value-ratio`): if the flat terms are integrable and `g` is almost everywhere equal to
their sum and continuous at `V`, the part has the value `g V` at `V`. The single terms need no
representative continuous at `V`, which `hasLabelValue_top` asks of them. -/
theorem hasLabelValue_flatSum
    (hF : ∀ i : ϱ.FlatIndex hn, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    {g : GField G (C.cellNum n) → ℂ} (hg : ϱ.flatSum hn f =ᵐ[haarField G _] g)
    {V : GField G (C.cellNum n)} (hc : ContinuousAt g V) :
    ϱ.HasLabelValue (Label.top C n hn) V (g V) := by
  have hm := (ϱ.integrable_flatSum hn f hF).aestronglyMeasurable.congr hg
  refine (hasDensityAt_congr fun s hs ↦ ?_).2
    (hc.hasDensityAt_setIntegral hm.stronglyMeasurableAtFilter)
  rw [ϱ.labelPart_top_eq_setIntegral_flatSum hn f hF hs]
  exact setIntegral_congr_ae hs (hg.mono fun _ h _ ↦ h)

/-! ### Positivity -/

/-- In a positive density each flat term is at most the flat sum. -/
theorem integrand_flatField_le_flatSum (hp : ϱ.toDensityExpansion.IsPositive)
    (i : ϱ.FlatIndex hn) (V : GField G (C.cellNum n)) :
    (ϱ.term i).integrand (ϱ.flatField hn f i V) ≤ ϱ.flatSum hn f V :=
  single_le_finsum i (Set.toFinite _) fun j ↦ hp j.1 (ϱ.flatField hn f j V)

/-- **A representative of the flat sum continuous at `V` is positive there** ([WL]
`eq:flat-value-ratio`, `N_j[1](1; ℓ₀) > 0`), if the density is positive and one flat term is
continuous and positive at `V`: the representative is at least that term almost everywhere, hence
at `V`, since the Haar measure charges the open sets. -/
theorem flatSum_representative_pos (hp : ϱ.toDensityExpansion.IsPositive)
    {V : GField G (C.cellNum n)} (h₀ : ϱ.HasContinuousPositiveTopTerm hn {V} V)
    {g : GField G (C.cellNum n) → ℂ} (hg : ϱ.flatSum hn f =ᵐ[haarField G _] g)
    (hc : ContinuousAt g V) : 0 < g V := by
  obtain ⟨i, hi, _, hcont, hpos⟩ := h₀
  have hle : 0 ≤ g V - (ϱ.term i).integrand (ϱ.flatField hn f ⟨i, hi⟩ V) := by
    refine (hc.sub (hcont V rfl)).mem_of_ae_mem (μ := haarField G _) isClosed_Ici ?_
    filter_upwards [hg] with v hv
    exact sub_nonneg.2 (hv ▸ ϱ.integrand_flatField_le_flatSum hn f hp ⟨i, hi⟩ v)
  exact hpos.trans_le (sub_nonneg.1 hle)

end Density

end CoreLean.WilsonLoop
