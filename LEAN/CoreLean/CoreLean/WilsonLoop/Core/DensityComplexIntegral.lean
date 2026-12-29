module

public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.ROperationMean

/-!
# The complex integral of a density under the operations — [WL] `sec:two-integrals`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:two-integrals`): "Each
operation of the construction preserves the integral of a density: the block averaging `T` does,
being the image under a map, and the `𝐑`-operation does, for complex measures as well, by Core
`lem:r-integrals`".  This file states these two facts for the complex integral of a density with
finitely many terms (`Density.complexIntegral`, the sum over the terms of `∫ f d𝐓[F]`), and shows
that the operations keep the index types finite, so that the densities of a run, from a density
with finitely many terms, have finitely many terms.

## Main definitions

* `Density.IsRIntegralsSetting`: the terms of a density satisfy the hypotheses of
  `lem:r-integrals` at every choice of the orientations.

## Main statements

* `Density.complexIntegral_eq_sum`: with finitely many terms the complex integral is a finite sum.
* `Density.instFiniteIndexStep`, `instFiniteIndexStepOpt`, `instFiniteIndexMulIntegrand`,
  `instFiniteIndexMulFactor`, `instFiniteIndexROperationMean`: the operations keep finitely many
  terms.
* `Density.StepData.Hyp.complexIntegral_step`: **Core `eq:step-term` for a density**,
  `∫ F d(T ϱ) = ∫ F ∘ M dϱ`, as complex integrals.
* `Density.complexIntegral_rOperationMean`: **Core `lem:r-integrals` for a density, for complex
  measures**, `∫ f d(𝐑ϱ) = ∫ f dϱ`.
* `ExpansionTerm.complexIntegral_mulIntegrand_comp_toBlock`: the integral of `f` against a term with
  a factor of the block field is that of the factor times `f`.

## References

* [WL] `sec:two-integrals`, `eq:numerator-integral`; Core `lem:step-term`, `eq:step-term`,
  `lem:r-integrals`, `def:r-operation`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace ExpansionTerm

variable {V : Type*} [MeasurableSpace V] (u : ExpansionTerm V) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **The integral against a term with a factor of the block field** is the integral of the factor
times the function against the term. -/
theorem complexIntegral_mulIntegrand_comp_toBlock {g : V → ℂ} (hg : Measurable g) (f : V → E) :
    (u.mulIntegrand (fun x ↦ g (u.toBlock x)) (hg.comp u.measurable_toBlock)).complexIntegral f =
      u.complexIntegral fun V ↦ g V • f V := by
  change ∫ x, (u.integrand x * g (u.toBlock x)) • f (u.toBlock x) ∂u.measure = _
  simp only [complexIntegral, mul_smul]

end ExpansionTerm

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [CompactSpace G.carrier] in
/-- **With finitely many terms the complex integral of a density is the finite sum** of the
integrals of the terms. -/
theorem complexIntegral_eq_sum (ϱ : Density C G n) [Fintype ϱ.Index]
    (f : GField G (C.cellNum n) → E) :
    ϱ.complexIntegral f = ∑ i, (ϱ.term i).complexIntegral f :=
  tsum_fintype _

/-! ### The operations keep finitely many terms -/

instance instFiniteIndexEmpty (n : ℕ) (D : DensityCouplings N C) :
    Finite (empty (G := G) n D).Index :=
  inferInstanceAs (Finite Empty)

instance instFiniteIndexMulIntegrand (ϱ : Density C G n) [Finite ϱ.Index]
    (W : ∀ i, (ϱ.term i).Field → ℂ) (hW : ∀ i, Measurable (W i)) :
    Finite (ϱ.mulIntegrand W hW).Index :=
  inferInstanceAs (Finite ϱ.Index)

instance instFintypeIndexMulIntegrand (ϱ : Density C G n) [Fintype ϱ.Index]
    (W : ∀ i, (ϱ.term i).Field → ℂ) (hW : ∀ i, Measurable (W i)) :
    Fintype (ϱ.mulIntegrand W hW).Index :=
  inferInstanceAs (Fintype ϱ.Index)

instance instUniqueIndexMulIntegrand (ϱ : Density C G n) [Unique ϱ.Index]
    (W : ∀ i, (ϱ.term i).Field → ℂ) (hW : ∀ i, Measurable (W i)) :
    Unique (ϱ.mulIntegrand W hW).Index :=
  inferInstanceAs (Unique ϱ.Index)

instance instFiniteIndexMulFactor (ϱ : Density C G n) [Finite ϱ.Index] (a : ℝ) :
    Finite (ϱ.mulFactor a).Index :=
  inferInstanceAs (Finite ϱ.Index)

variable [NeZero N]

instance instFiniteIndexStep (ϱ : Density C G n) [Finite ϱ.Index] {c : DensityConstants C G}
    {hk : n < C.k} (σ : ϱ.StepData c hk) : Finite (ϱ.step σ).Index :=
  inferInstanceAs (Finite (Σ i : ϱ.Index, (ϱ.term i).label.StepTermIndex hk))

instance instFiniteIndexStepOpt (ϱ : Density C G n) [Finite ϱ.Index] {c : DensityConstants C G}
    {hk : n < C.k} (o : Option (ϱ.StepData c hk)) : Finite (ϱ.stepOpt o).Index := by
  cases o with
  | none => exact instFiniteIndexEmpty _ _
  | some σ => exact instFiniteIndexStep ϱ σ

instance instFiniteIndexROperationMean (ϱ : Density C G n) [Finite ϱ.Index] (P : ROperationParams)
    (S : ϱ.ComponentSets) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales) : Finite (ϱ.rOperationMean P S hL 𝔫 s c 𝔱).Index :=
  inferInstanceAs (Finite (Σ i : ϱ.Index, (ϱ.term i).label.Orientations (S i) ×
    (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)))

/-! ### The hypotheses of `lem:r-integrals` on a density -/

/-- **The terms of a density satisfy the hypotheses of `lem:r-integrals`** (Core, `lem:r-integrals`
and `lem:r-decomposition`; `CoreTerm.IsRIntegralsSetting`): for every term there is a constant
`B₃` of `thm:minimiser` with which the term satisfies the hypotheses at every choice of the
orientations of the operation on the components `S` with the data `P`, the stages `𝔫` and the
smallness `s`. -/
def IsRIntegralsSetting (ϱ : Density C G n) (P : ROperationParams) (S : ϱ.ComponentSets)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) : Prop :=
  ∀ i, ∃ B₃ : ℝ, ∀ r : (ϱ.term i).label.Orientations (S i),
    (ϱ.term i).IsRIntegralsSetting P (S i) hL 𝔫 r.extend s B₃

/-! ### The operations preserve the complex integral -/

variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **Core `eq:step-term` for a density, as complex integrals: `∫ F d(T ϱ) = ∫ F ∘ M dϱ`**, for a
density with finitely many terms under the hypotheses of `lem:step-term` and a bounded Borel `F`
(`CoreTerm.StepTermHyp.complexIntegral_eq_sum` at every term, the terms of `T ϱ` being the new
terms of the terms of `ϱ`). -/
theorem StepData.Hyp.complexIntegral_step [Finite ϱ.Index] {σ : ϱ.StepData c hk} (h : σ.Hyp)
    {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    (ϱ.step σ).complexIntegral (fun V ↦ (F V : ℂ)) =
      ϱ.complexIntegral (fun V ↦ (F (stepAverage C.toScales c.hr n hk V) : ℂ)) := by
  have := Fintype.ofFinite ϱ.Index
  change ∑' p : (Σ i : ϱ.Index, (ϱ.term i).label.StepTermIndex hk), _ = _
  rw [tsum_fintype, Fintype.sum_sigma, complexIntegral_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    ((h i).complexIntegral_eq_sum (σ.hasReferenceFamilies i) hF hFb).symm

/-- **Core `lem:r-integrals` for a density, for complex measures: `∫ f d(𝐑ϱ) = ∫ f dϱ`**, for the
mean over the orientations, a density with finitely many terms whose terms satisfy the hypotheses of
`lem:r-integrals` (`Density.IsRIntegralsSetting`), and a test function `f` of `eq:r-integrals` for
the components of every term which the operation may treat
(`sum_complexIntegral_rOperationMean_term` at every term). With `f = 1` and a positive density it is
the total mass (`toMeasure_rOperationMean_apply_univ`). -/
theorem complexIntegral_rOperationMean [ConnectedSpace G.carrier] [Finite ϱ.Index]
    {P : ROperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}
    {𝔱 : TransportRule G C.toScales} {S : ϱ.ComponentSets} (h : ϱ.IsRIntegralsSetting P S hL 𝔫 s)
    (hS : ∀ i, S i ⊆ (ϱ.term i).smallOldComponents P)
    {f : GField G (C.cellNum n) → E}
    (hf : ∀ i, (ϱ.term i).label.IsRIntegralsTest P (S i) f) :
    (ϱ.rOperationMean P S hL 𝔫 s c 𝔱).complexIntegral f = ϱ.complexIntegral f := by
  have := Fintype.ofFinite ϱ.Index
  change ∑' p : (Σ i : ϱ.Index, (ϱ.term i).label.Orientations (S i) ×
    (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)), _ = _
  rw [tsum_fintype, Fintype.sum_sigma, complexIntegral_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    sum_complexIntegral_rOperationMean_term ϱ P S hL 𝔫 s c 𝔱 i (hS i) (h i).choose_spec (hf i)

end Density

end WilsonLoop

end CoreLean
