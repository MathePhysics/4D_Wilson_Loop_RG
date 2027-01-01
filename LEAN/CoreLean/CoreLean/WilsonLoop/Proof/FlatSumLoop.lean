module

public import CoreLean.WilsonLoop.Proof.FlatSum
public import CoreLean.WilsonLoop.Proof.SummedLoop
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.AEInvariantOfIntegral

/-!
# The flat numerator is the flat sum times the summed loop — [WL] `eq:flat-value-ratio`

The flat numerator `N` of a density is the sum of its flat terms, each with its own loop `W i`
(`Density.flatNumerator`), and the flat sum `D` is the sum without the loops (`Density.flatSum`).
Let `W'` be a loop with the sums of `W` over the fibres of a key which tells the flat terms from the
others (`TermExpansion.IsSummedLoop`), tested at least on the block field. Then `W` and `W'` have
the same flat numerator at almost every block field. If the loops `W' i` of the flat terms have
moreover one common value `v V` over each block field `V`, this is `N = D v`, so that `v` is the
quotient of [WL] `eq:flat-value-ratio`.

For two flat terms with the integrands `D₀`, `D₁` and the loops `W₀`, `W₁` this is
`v = (D₀ W₀ + D₁ W₁) / (D₀ + D₁)`, in general the loop of neither term.

## Main statements

* `Density.integral_flatNumerator_mul`: the integral of the flat numerator against a bounded
  measurable function of the block field is the sum of the integrals over the flat terms.
* `Density.flatNumerator_ae_eq_of_isSummedLoop`: a loop and a summed loop have the same flat
  numerator almost everywhere.
* `Density.flatNumerator_eq_flatSum_mul`: the flat numerator of loops with a common value.
* `Density.ae_flatNumerator_eq_flatSum_mul`: `N = D v` almost everywhere.

## Implementation notes

* The key `k` may be finer than the label: it is asked only that the flat terms be those with a key
  in some set `s`. The sum runs over all of them, whatever history they record.
* The common value `v` is asked only where the integrand of the term is not `0`, and it is not
  assumed measurable: `D v` is the flat numerator of `W'`, which is integrable.

## References

* [WL] `eq:flat-value-ratio`, `eq:term-integral`; Supplement `prop:ensemble-operation`.
-/

public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

namespace Density

variable {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  (ϱ : Density C G n) (hn : n ≤ C.k) (f : ∀ i, (ϱ.term i).ComponentForm)

/-! ### Integrals of the flat numerator -/

/-- The integral over the fields of a flat term, read on the block fields ([WL]
`eq:term-integral`). -/
theorem integral_comp_flatField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ϱ.FlatIndex hn) (F : (ϱ.term i).Field → E) :
    ∫ V, F (ϱ.flatField hn f i V) ∂haarField G (C.cellNum n) = ∫ y, F y ∂(ϱ.term i).measure :=
  (DensityTerm.measurePreserving_blockEquiv _ _).symm.integral_comp' F

/-- An integrable function of the fields of a flat term is integrable on the block fields. -/
theorem integrable_comp_flatField {E : Type*} [NormedAddCommGroup E] (i : ϱ.FlatIndex hn)
    {F : (ϱ.term i).Field → E} (hF : Integrable F (ϱ.term i).measure) :
    Integrable (fun V ↦ F (ϱ.flatField hn f i V)) (haarField G (C.cellNum n)) :=
  ((DensityTerm.measurePreserving_blockEquiv _ _).symm.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 hF

/-- The integral of `h(V) F` against a positive flat term, `h` a function of the block field, read
on the block fields. -/
theorem integral_weighted_eq_integral_flatField (hp : ϱ.toDensityExpansion.IsPositive)
    (i : ϱ.FlatIndex hn) (F : (ϱ.term i).Field → ℂ) (h : GField G (C.cellNum n) → ℂ) :
    ∫ y, h ((ϱ.term i).toBlock y) * F y ∂(ϱ.term i).weighted =
      ∫ V, (ϱ.term i).integrand (ϱ.flatField hn f i V) * F (ϱ.flatField hn f i V) * h V
        ∂haarField G (C.cellNum n) := by
  rw [ExpansionTerm.integral_weighted, ← ϱ.integral_comp_flatField hn f i]
  refine integral_congr_ae (.of_forall fun V ↦ ?_)
  have hV : ((ϱ.term i).posPart (ϱ.flatField hn f i V) : ℂ) =
      (ϱ.term i).integrand (ϱ.flatField hn f i V) := (hp i.1).coe_posPart _
  simp only [toBlock_flatField, Complex.real_smul, ← hV]
  ring

/-- **The flat numerator of loops with a common value** `v V` over the block field `V`, on the flat
terms whose integrand is not `0` there, is the flat sum times `v V`. -/
theorem flatNumerator_eq_flatSum_mul {W : ∀ i, (ϱ.term i).Field → ℂ}
    {V : GField G (C.cellNum n)} {v : ℂ}
    (hv : ∀ i : ϱ.FlatIndex hn, (ϱ.term i).integrand (ϱ.flatField hn f i V) ≠ 0 →
      W i (ϱ.flatField hn f i V) = v) :
    ϱ.flatNumerator hn f W V = ϱ.flatSum hn f V * v := by
  rw [flatNumerator, flatSum, finsum_mul]
  refine finsum_congr fun i ↦ ?_
  by_cases h0 : (ϱ.term i).integrand (ϱ.flatField hn f i V) = 0
  · simp only [h0, zero_mul]
  · rw [hv i h0]

variable [Finite ϱ.Index]

section Numerator

variable {W : ∀ i, (ϱ.term i).Field → ℂ}

/-- The flat numerator of bounded measurable factors is integrable. -/
theorem integrable_flatNumerator
    (hF : ∀ i : ϱ.FlatIndex hn, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hW : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B) :
    Integrable (ϱ.flatNumerator hn f W) (haarField G (C.cellNum n)) := by
  obtain ⟨B, hB⟩ := hb
  have : Finite (ϱ.mulIntegrand W hW).Index := ‹Finite ϱ.Index›
  rw [← ϱ.flatSum_mulIntegrand hn f W hW]
  exact (ϱ.mulIntegrand W hW).integrable_flatSum hn _ fun i ↦
    (hF i).mul_bdd (c := B) (hW i.1).aestronglyMeasurable (.of_forall (hB i.1))

/-- **The integral of the flat numerator against a function of the block field** ([WL]
`eq:flat-value-ratio`, `eq:term-integral`): for a positive density with integrable flat terms,
bounded measurable factors `W i` and a bounded measurable `h`, it is the sum over the flat terms of
the integrals of `h W i`. -/
theorem integral_flatNumerator_mul (hp : ϱ.toDensityExpansion.IsPositive)
    (hF : ∀ i : ϱ.FlatIndex hn, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hW : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B)
    {h : GField G (C.cellNum n) → ℂ} (hm : Measurable h) (hh : ∃ B, ∀ V, ‖h V‖ ≤ B) :
    ∫ V, ϱ.flatNumerator hn f W V * h V ∂haarField G (C.cellNum n) =
      ∑ᶠ i : ϱ.FlatIndex hn,
        ∫ y, h ((ϱ.term i).toBlock y) * W i y ∂(ϱ.term i).weighted := by
  have := Fintype.ofFinite (ϱ.FlatIndex hn)
  obtain ⟨B, hB⟩ := hb
  obtain ⟨B', hB'⟩ := hh
  simp only [flatNumerator, finsum_eq_sum_of_fintype, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦
    (ϱ.integrable_comp_flatField hn f i ((hF i).mul_bdd (c := B) (hW i).aestronglyMeasurable
      (.of_forall (hB i)))).mul_bdd (c := B') hm.aestronglyMeasurable (.of_forall hB')]
  exact Finset.sum_congr rfl fun i _ ↦
    (ϱ.integral_weighted_eq_integral_flatField hn f hp i (W i) h).symm

end Numerator

/-! ### The flat numerator of a summed loop -/

section SummedLoop

variable {κ Ω : Type*} [MeasurableSpace Ω] {k : ϱ.Index → κ} {obs : ∀ i, (ϱ.term i).Field → Ω}
  {W W' : ∀ i, (ϱ.term i).Field → ℂ}

/-- **A loop and a summed loop have the same flat numerator** at almost every block field
([WL] `eq:flat-value-ratio`, Supplement `prop:ensemble-operation`): `W'` has the sums of `W` over
the fibres of the key `k`, the key tells the flat terms from the others (`hk`), and the block field
is a measurable function `o` of the observables. -/
theorem flatNumerator_ae_eq_of_isSummedLoop (hp : ϱ.toDensityExpansion.IsPositive)
    (hF : ∀ i : ϱ.FlatIndex hn, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hW : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B)
    (h : ϱ.toDensityExpansion.toTermExpansion.IsSummedLoop k obs W W')
    {o : Ω → GField G (C.cellNum n)} (ho : Measurable o)
    (hobs : ∀ i y, o (obs i y) = (ϱ.term i).toBlock y) {s : Set κ}
    (hk : ∀ i, k i ∈ s ↔ (ϱ.term i).label = Label.top C n hn) :
    ϱ.flatNumerator hn f W =ᵐ[haarField G (C.cellNum n)] ϱ.flatNumerator hn f W' := by
  have hfac : (fun i ↦ (ϱ.term i).label = Label.top C n hn).FactorsThrough k := fun i i' hi ↦
    propext ((hk i).symm.trans ((iff_of_eq (congrArg (· ∈ s) hi)).trans (hk i')))
  refine (ϱ.integrable_flatNumerator hn f hF hW hb).ae_eq_of_forall_integral_mul_eq
    (ϱ.integrable_flatNumerator hn f hF h.measurable h.exists_norm_le) fun g hg hg₁ ↦ ?_
  have : Finite ϱ.toDensityExpansion.toTermExpansion.Index := ‹Finite ϱ.Index›
  have hsum := (h.coarsen hfac ho).integral_eq True g hg.measurable ⟨1, hg₁⟩
  -- The fibre of the coarser key over `True` is the set of the flat terms.
  have hfib (U : ∀ i, (ϱ.term i).Field → ℂ) :
      ∑ᶠ i : ϱ.FlatIndex hn, ∫ y, g ((ϱ.term i).toBlock y) * U i y ∂(ϱ.term i).weighted =
        ∑ᶠ i : {i // ((ϱ.term i).label = Label.top C n hn) = True},
          ∫ y, g (o (obs i y)) * U i y ∂(ϱ.term i).weighted := by
    simp only [hobs]
    exact (finsum_comp_equiv (Equiv.subtypeEquivRight fun i ↦ by rw [eq_iff_iff, iff_true])
      (f := fun i : {i // ((ϱ.term i).label = Label.top C n hn) = True} ↦
        ∫ y, g ((ϱ.term i).toBlock y) * U i y ∂(ϱ.term i).weighted))
  rw [ϱ.integral_flatNumerator_mul hn f hp hF hW hb hg.measurable ⟨1, hg₁⟩,
    ϱ.integral_flatNumerator_mul hn f hp hF h.measurable h.exists_norm_le hg.measurable ⟨1, hg₁⟩,
    hfib, hfib]
  exact hsum.symm

/-- **The flat numerator is the flat sum times the summed loop** ([WL] `eq:flat-value-ratio`,
Supplement `prop:ensemble-operation`), at almost every block field: the loop `W'` has the sums of
`W` over the fibres of a key which tells the flat terms from the others, tested on observables which
contain the block field, and its values on the flat terms over a block field `V` are one number
`v V`, where the integrand is not `0`. That the quotient of the source is such a `W'` is assumed
here (expected from Supplement `prop:ensemble-operation`). -/
theorem ae_flatNumerator_eq_flatSum_mul (hp : ϱ.toDensityExpansion.IsPositive)
    (hF : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hW : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B)
    (h : ϱ.toDensityExpansion.toTermExpansion.IsSummedLoop k obs W W')
    {o : Ω → GField G (C.cellNum n)} (ho : Measurable o)
    (hobs : ∀ i y, o (obs i y) = (ϱ.term i).toBlock y) {s : Set κ}
    (hk : ∀ i, k i ∈ s ↔ (ϱ.term i).label = Label.top C n hn)
    {v : GField G (C.cellNum n) → ℂ}
    (hv : ∀ i : ϱ.FlatIndex hn, ∀ V, (ϱ.term i).integrand (ϱ.flatField hn f i V) ≠ 0 →
      W' i (ϱ.flatField hn f i V) = v V) :
    ∀ᵐ V ∂haarField G (C.cellNum n),
      ϱ.flatNumerator hn f W V = ϱ.flatSum hn f V * v V := by
  filter_upwards [ϱ.flatNumerator_ae_eq_of_isSummedLoop hn f hp (fun i ↦ hF i) hW hb h ho hobs hk]
    with V hV
  exact hV.trans (ϱ.flatNumerator_eq_flatSum_mul hn f fun i ↦ hv i V)

end SummedLoop

end Density

end CoreLean.WilsonLoop
