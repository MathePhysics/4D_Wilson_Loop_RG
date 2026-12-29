module

public import CoreLean.WilsonLoop.Core.AveragedData
public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.DensityComplexIntegral
public import CoreLean.WilsonLoop.Core.LabelValue
public import CoreLean.WilsonLoop.Core.RIntegratedFactor
public import CoreLean.WilsonLoop.Core.RIntegratedHistory
public import CoreLean.WilsonLoop.Core.ROperationTestBound

/-!
# The operation `𝐑ϱ` with the first class integrated out, averaged over the orientations

The operation of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) is
`𝐑ϱ = ∑_t 𝔼_r ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`.  Its terms, after the old fields of the first class
have been integrated out (`lem:r-term`, `thm:r-operation`(i), (v)), are the terms
`DensityTerm.ComponentForm.ROperationData.rCoreTerm`.  This file forms the density of these terms,
`Density.rCoreMeanOn`, and proves for it what `Core/ROperationMean.lean` proves for the terms which
keep the old fields, and that the operation carries a factor, the history sets and the domination by
the test functions.

The integrals over the old fields are data of the operation (`ROperationData`).  They are given for
the terms in a set `J`; a term outside `J` gives no new terms.  So the statements on integrals ask
that every term is in `J`; `thm:r-operation`(i) is the existence of data of the construction for the
terms of a density of the Core.

## Main definitions

* `Density.rCoreMeanOn`: `𝐑ϱ`, the first class integrated out, with the mean over the orientations,
  for the sets `S i` of the components of the terms which the operation may treat.
* `Density.rCoreMeanFactorOn`: the factor which the operation carries to the new terms.

## Main statements

* `Density.sameComplexIntegrals_term_rCoreMeanOn`: the new terms have the integrals of the terms of
  `Density.rOperationMean`, which keep the old fields.
* `Density.complexIntegral_rCoreMeanOn`: the operation keeps the integrals (`lem:r-integrals`);
  `Density.complexIntegral_rCoreMeanOn_mulIntegrand`: on a density with a factor it is the operation
  with the carried factor (Supplement `S-prop:ensemble-operation`(ii), [WL] `eq:carried-step`).
* `Density.toMeasure_rCoreMeanOn_apply_univ`: the total mass (`lem:r-integrals`).
  The hypotheses on the terms are `Density.IsIntegratedOutSetting`.
* `Density.isPositive_rCoreMeanOn`: the positivity.
* `Density.integrable_integrand_term_rCoreMeanOn`: the new terms are finite measures.
* `Density.hasHistories_term_rCoreMeanOn`: their data have histories (`def:history`(iii)).
* `Density.hasHistorySupport_term_rCoreMeanOn`, `Density.isBigO_integrand_term_rCoreMeanOn`: they
  are carried by their history sets, and dominated by their test functions (`def:density`(iv)).

## References

* Core, `def:history`(iii), `def:r-operation`, `eq:joint-operation`, `lem:r-integrals`,
  `lem:r-term`, `thm:r-operation`(i), (v), `def:density`(iv), `lem:box-tests`; Supplement,
  `S-prop:ensemble-operation`; [WL] `eq:carried-step`.
-/

@[expose] public section

open Asymptotics Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

namespace Density

variable {ϱ : Density C G n} {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm}
  {J : Set ϱ.Index}

section Definition

variable (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The operation `𝐑ϱ` with the first class integrated out, averaged over the orientations**
(Core, `def:r-operation`, `eq:joint-operation`, `lem:r-term`, `thm:r-operation`(i), (v)): its terms
are indexed by the terms `τ_t` of `ϱ` in the set `J` of the terms with data, the
choices `r` of the orientations of the components of `τ_t` which the operation may treat, the set
`S i`, and the choices `ρ` of `𝒳` and `𝒳₁`; the term `(t, r, ρ)` is
`ROperationData.rCoreTerm` with the weight `384^{-#components}` (`Label.orientationWeight`) in the
integrand.  The terms outside `J` are dropped: with `J = Set.univ` this is `𝐑ϱ`, and the statements
on integrals ask that `J` contains every term.

The operation of the Core has as `S i` the set of the small and old components of `τ_t`, with the
condition (iv) of `def:treated-components`, which reads the history of the term: along a run they
are the sets `Density.markedOldComponents` (`RunData.next`). -/
def rCoreMeanOn : Density C G n where
  Index := Σ i : J,
    (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)
  term p := ((D p.1).rCoreTerm hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice).mulIntegrand
    (fun _ ↦ ((ϱ.term p.1).label.orientationWeight (S p.1) : ℂ))
    measurable_const
  couplings := ϱ.couplings

@[simp]
theorem term_rCoreMeanOn (i : J)
    (r : (ϱ.term i).label.Orientations (S i))
    (ρ : (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    (rCoreMeanOn D S hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩ =
      ((D i).rCoreTerm hL 𝔫 r.extend s c 𝔱 ρ.choice).mulIntegrand
        (fun _ ↦ ((ϱ.term i).label.orientationWeight (S i) : ℂ))
        measurable_const :=
  rfl

@[simp]
theorem couplings_rCoreMeanOn : (rCoreMeanOn D S hL 𝔫 s c 𝔱).couplings = ϱ.couplings :=
  rfl

instance instFiniteIndexRCoreMeanOn [Finite ϱ.Index] : Finite (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index :=
  inferInstanceAs (Finite (Σ i : J,
    (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)))

/-- The operation on a density without terms has no terms. -/
instance instIsEmptyIndexRCoreMeanOn [IsEmpty ϱ.Index] :
    IsEmpty (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index :=
  ⟨fun p ↦ isEmptyElim (p.1 : ϱ.Index)⟩

/-- If every term of `ϱ` has data, the new terms have the indices of the terms of
`Density.rOperationMean`: the terms of `ϱ`, the orientations and the choices of `𝒳` and `𝒳₁`. -/
def indexEquivRCoreMeanOn (hJ : ∀ i, i ∈ J) :
    (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index ≃
      (ϱ.rOperationMean P S hL 𝔫 s c 𝔱).Index :=
  (Equiv.subtypeUnivEquiv hJ).sigmaCongrLeft
    (β := fun i ↦ (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i))

/-- **The operation keeps positivity** (Core, `lem:r-integrals`), with no further hypothesis. -/
theorem isPositive_rCoreMeanOn (hϱ : ϱ.toDensityExpansion.IsPositive) :
    (rCoreMeanOn D S hL 𝔫 s c 𝔱).toDensityExpansion.IsPositive := fun p ↦
  ExpansionTerm.isPositive_mulIntegrand
    ((D p.1).isPositive_rIntegratedTerm hL 𝔫 _ s _ (hϱ p.1.1)) measurable_const
    fun _ ↦ Complex.zero_le_real.2 (Label.orientationWeight_nonneg _ _)

/-- **The new terms of a term with the label of `ℓ₀` have that label** (`Label.rLabel_eq_top`), at
every choice of the orientations. -/
theorem label_term_rCoreMeanOn_of_eq_top {hn : n ≤ C.k} {i : J}
    (h : (ϱ.term i).label = Label.top C n hn)
    (r : (ϱ.term i).label.Orientations (S i))
    (ρ : (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩).label = Label.top C n hn :=
  Label.rLabel_eq_top h _ (C.lt_L_mul_R_of_le_L hL n)

/-- **The new terms have averaged data** if those of `ϱ` have (Core, `thm:r-operation`(i)). -/
theorem hasAveragedData_term_rCoreMeanOn {κ : ℝ} {hr : G.IsLogRadius κ}
    (h : ∀ i, (ϱ.term i).HasAveragedData hr) (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).HasAveragedData hr :=
  ((h p.1).rCoreTerm _ hL 𝔫 _ s c 𝔱 p.2.2.treatsSmallOld).mulIntegrand _ measurable_const

/-- **The factor which the operation carries to the new terms** (Supplement
`S-prop:ensemble-operation`(ii); [WL] `eq:carried-step`): the quotient of the new integrand of the
term with the factor `W` by the new integrand of the term (`ROperationData.rCarried`), a mean of the
values of `W` at the old fields over the new one. -/
def rCoreMeanFactorOn (W : ∀ i, (ϱ.term i).Field → ℂ) (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).Field → ℂ :=
  (D p.1).rCarried hL 𝔫 p.2.1.extend s (ρ := p.2.2.choice) (W p.1)

variable {W : ∀ i, (ϱ.term i).Field → ℂ}

theorem measurable_rCoreMeanFactorOn (hW : ∀ i, Measurable (W i))
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) : Measurable (rCoreMeanFactorOn D S hL 𝔫 s c 𝔱 W p) :=
  (D p.1).measurable_rCarried (hW p.1)

/-- **The carried factor keeps its bound** ([WL], `eq:carried-step`), for a positive density. -/
theorem norm_rCoreMeanFactorOn_le (hϱ : ϱ.toDensityExpansion.IsPositive)
    {p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index} {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ x, ‖W p.1 x‖ ≤ M)
    (y : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).Field) :
    ‖rCoreMeanFactorOn D S hL 𝔫 s c 𝔱 W p y‖ ≤ M :=
  (D p.1).norm_rCarried_le (hϱ p.1.1) hM hWM y

end Definition

variable {D : ∀ i : J, (F i).ROperationData P} {S : ϱ.ComponentSets} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}

/-! ### The histories, the supports and the domination -/

/-- **The new terms are carried by their history sets and the supports of their test functions**
(Core, `def:density`(iv), `thm:r-operation`(i), `lem:box-tests`), for the integrals of the
construction, if the terms of `ϱ` are and carry the tests of `lem:box-tests`, the stages reading the
tests of the constants. -/
theorem hasHistorySupport_term_rCoreMeanOn (hD : ∀ i : J, (D i).IsConstruction (S i) hL 𝔫 s)
    (h : ∀ i, (ϱ.term i).HasHistorySupport c)
    (hb : ∀ i, (ϱ.term i).HasBoxTests c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).HasHistorySupport c :=
  ((hD p.1).hasHistorySupport_rCoreTerm p.2.2.treated_subset (h p.1) (hb p.1) h𝔫
    p.2.2.treatsSmallOld).mulIntegrand _ measurable_const

/-- **The data of the new terms have a history at the points of their history sets** (Core,
`def:history`(iii), `def:density`(iv) for `thm:r-operation`), for the integrals of the construction
and an operation with the numbers which the histories record, if the data of the terms of `ϱ` have,
their datum `V_n` on the bonds with an end in `Ω_n` is the block field, and their state is local
component by component (`ROperationData.hasHistories_rCoreTerm`). -/
theorem hasHistories_term_rCoreMeanOn (hD : ∀ i : J, (D i).IsConstruction (S i) hL 𝔫 s)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hP : c.op n = P) (hs : c.boxSmallness = s)
    (hF : ∀ i, (F i).ComponentLocal) (hhist : ∀ i, (ϱ.term i).HasHistories c)
    (hdata : ∀ i x, ∀ b ∈ (ϱ.term i).innerBonds,
      (ϱ.term i).data x n b.1 b.2 = (ϱ.term i).toBlock x b.1 b.2)
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).HasHistories c :=
  have hρ := p.2.2.treatsSmallOld
  (DensityTerm.ComponentForm.ROperationData.hasHistories_rCoreTerm h𝔫 hP hs hρ
    ((hD p.1).isOverSlab_first p.2.2.treated_subset hρ) (hF p.1) (hhist p.1)
      (hdata p.1)).mulIntegrand _ measurable_const

/-- **The new terms are dominated by their test functions** (Core, `lem:box-tests`,
`thm:r-operation`(v), `def:density`(iv)), for the integrals of the construction, terms dominated by
the tests of a fresh density, stages reading the tests of the constants, bounded densities of
the boxes (`prop:box-denominator`) and bounded densities of the components
(`ComponentForm.HasBoundedWeight`). -/
theorem isBigO_integrand_term_rCoreMeanOn (hD : ∀ i : J, (D i).IsConstruction (S i) hL 𝔫 s)
    (h : ∀ i, (ϱ.term i).HasFreshTests c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (ht : ∀ i, (ϱ.term i).HasStageField P 𝔫)
    (hw : ∀ i, (F i).HasBoundedWeight) (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    (hk : ∃ k, (ϱ.term p.1).label.HasBoxDensityBound P 𝔫 p.2.1.extend s p.2.2.choice.first k) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).integrand =O[⊤]
      ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).testFunction c := by
  obtain ⟨k, hk⟩ := hk
  have h := (hD p.1).isBigO_integrand_rCoreTerm (𝔱 := 𝔱) p.2.2.treated_subset (h p.1) h𝔫
    p.2.2.treatsSmallOld (ht p.1) hk (hw p.1)
  exact h.mul_of_norm_le (h := fun _ ↦
    ((ϱ.term p.1).label.orientationWeight (S p.1) : ℂ)) fun _ ↦ le_rfl

/-! ### The integrals -/

section Integrals

/-- **The terms of a density satisfy the hypotheses under which the new terms with the first class
integrated out have the integrals of the operation** (`CoreTerm.IsIntegratedOutSetting`), at every
choice of the orientations of the components `S` on which the operation acts. -/
def IsIntegratedOutSetting (ϱ : Density C G n) (P : ROperationParams) (S : ϱ.ComponentSets)
    (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) : Prop :=
  ∀ i, ∀ r : (ϱ.term i).label.Orientations (S i),
    (ϱ.term i).IsIntegratedOutSetting P (S i) 𝔫 r.extend s c

/-- The hypotheses of `lem:r-integrals` on a density give those on the integrability and on the
boxes. -/
theorem IsRIntegralsSetting.isIntegratedOutSetting (h : ϱ.IsRIntegralsSetting P S hL 𝔫 s)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (ht : ∀ i, (ϱ.term i).HasStageField P 𝔫)
    (hO : ∀ i x, (ϱ.term i).integrand x ≠ 0 →
      (ϱ.term i).freshTest c P.toOperationParams x ≠ 0) :
    ϱ.IsIntegratedOutSetting P S 𝔫 s c := fun i r ↦
  ((h i).choose_spec r).isIntegratedOutSetting h𝔫 (ht i) (hO i)

/-- **A factor of the terms keeps the hypotheses on the terms of a fresh density**, if the terms
with the factor are integrable. -/
theorem IsIntegratedOutSetting.mulIntegrand (h : ϱ.IsIntegratedOutSetting P S 𝔫 s c)
    {W : ∀ i, (ϱ.term i).Field → ℂ} (hW : ∀ i, Measurable (W i))
    (hF : ∀ i, Integrable (fun x ↦ (ϱ.term i).integrand x * W i x) (ϱ.term i).measure) :
    (ϱ.mulIntegrand W hW).IsIntegratedOutSetting P S 𝔫 s c := fun i r ↦
  (h i r).mulIntegrand (hW i) (hF i)

variable (hD : ∀ i : J, (D i).IsConstruction (S i) hL 𝔫 s)
  (hset : ϱ.IsIntegratedOutSetting P S 𝔫 s c)

include hD hset

/-- **The new terms are finite measures** (Core, `def:density`(iv), `thm:r-operation`(v)), for the
integrals of the construction and the terms of a fresh density. -/
theorem integrable_integrand_term_rCoreMeanOn (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    Integrable ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).integrand
      ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).measure :=
  ((hD p.1).integrable_rIntegrand p.2.2.treated_subset p.2.2.treatsSmallOld
    (hset p.1 p.2.1)).mul_const _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`𝐑(W ϱ)` is `𝐑ϱ` with the carried factor, as complex measures** (Supplement
`S-prop:ensemble-operation`(ii); [WL] `eq:carried-step`; Core `def:r-operation`), the operation on
the density with the factor `W` made with the data of `ϱ` (`ROperationData.mulIntegrand`): for a
positive fresh density and the integrals of the construction, at almost every new
field the integral over the old fields with the factor `W` is the new integrand times the carried
factor.  The factor need not be bounded. -/
theorem complexIntegral_rCoreMeanOn_mulIntegrand (hpos : ϱ.toDensityExpansion.IsPositive)
    {W : ∀ i, (ϱ.term i).Field → ℂ} (hW : ∀ i, Measurable (W i))
    (f : GField G (C.cellNum n) → E) :
    (rCoreMeanOn (ϱ := ϱ.mulIntegrand W hW) (J := J)
      (F := fun i ↦ (F i).mulIntegrand (W i) (hW i))
      (fun i ↦ (D i).mulIntegrand (W i.1) (hW i.1)) S hL 𝔫 s c 𝔱).complexIntegral f =
      ((rCoreMeanOn D S hL 𝔫 s c 𝔱).mulIntegrand (rCoreMeanFactorOn D S hL 𝔫 s c 𝔱 W)
        (measurable_rCoreMeanFactorOn D S hL 𝔫 s c 𝔱 hW)).complexIntegral f := by
  refine tsum_congr fun p ↦ ?_
  have h := (hD p.1).complexIntegral_rCoreTerm_mulIntegrand p.2.2.treated_subset
    p.2.2.treatsSmallOld (hset p.1.1 p.2.1) 𝔱 (hpos p.1.1) (hW p.1.1) f
  exact ((ExpansionTerm.complexIntegral_mulIntegrand_const _ _ f).trans (congrArg _ h)).trans
    (ExpansionTerm.complexIntegral_mulIntegrand_const_mulIntegrand _ _
      ((D p.1).measurable_rCarried (hW p.1.1)) f).symm

/-- **The new terms have the integrals of the terms which keep the old fields** (Core,
`def:r-operation`(iv), `lem:r-term`, `thm:r-operation`(i), (v)): each new term integrates bounded
functions of the field `V_n` as the term of `Density.rOperationMean` of the same choices, for which
`lem:r-integrals` is proved. -/
theorem sameComplexIntegrals_term_rCoreMeanOn (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).SameComplexIntegrals E
      ((ϱ.rOperationMean P S hL 𝔫 s c 𝔱).term ⟨p.1, p.2⟩).toExpansionTerm :=
  ((hD p.1).sameComplexIntegrals_rCoreTerm p.2.2.treated_subset p.2.2.treatsSmallOld
    (hset p.1 p.2.1) 𝔱).mulIntegrand_const _

variable [ConnectedSpace G.carrier] {f : GField G (C.cellNum n) → E}

/-- **At each term, the new terms integrate a test function to its integral against the term**
(Core, `lem:r-integrals`, for complex measures, averaged over the orientations), for the integrals
of the construction and the hypotheses of `lem:r-integrals`. -/
theorem sum_complexIntegral_term_rCoreMeanOn (i : J)
    (hS : S i ⊆ (ϱ.term i).smallOldComponents P) {B₃ : ℝ}
    (h : ∀ r : (ϱ.term i).label.Orientations (S i),
      (ϱ.term i).IsRIntegralsSetting P (S i) hL 𝔫 r.extend s B₃)
    (hf : (ϱ.term i).label.IsRIntegralsTest P (S i) f) :
    ∑ p : (ϱ.term i).label.Orientations (S i) ×
        (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i),
      ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term ⟨i, p⟩).complexIntegral f = (ϱ.term i).complexIntegral f :=
  (Finset.sum_congr rfl fun p _ ↦ sameComplexIntegrals_term_rCoreMeanOn hD hset ⟨i, p⟩ f
    hf.stronglyMeasurable hf.bounded).trans
      (ϱ.sum_complexIntegral_rOperationMean_term P S hL 𝔫 s c 𝔱 i
        hS h hf)

/-- **Core `lem:r-integrals` for a density, for complex measures: `∫ f d(𝐑ϱ) = ∫ f dϱ`**, for the
integrals of the construction at every term, a density with finitely many terms which satisfy the
hypotheses of `lem:r-integrals`, and a test function `f` for the components of every term which the
operation may treat. -/
theorem complexIntegral_rCoreMeanOn [Finite ϱ.Index] (hJ : ∀ i, i ∈ J)
    (hS : ∀ i, S i ⊆ (ϱ.term i).smallOldComponents P) (h : ϱ.IsRIntegralsSetting P S hL 𝔫 s)
    (hf : ∀ i, (ϱ.term i).label.IsRIntegralsTest P (S i) f) :
    (rCoreMeanOn D S hL 𝔫 s c 𝔱).complexIntegral f = ϱ.complexIntegral f := by
  refine Eq.trans ?_ (complexIntegral_rOperationMean (𝔱 := 𝔱) (c := c) h
    hS hf)
  refine (tsum_congr fun p ↦ ?_).trans ((indexEquivRCoreMeanOn D S hL 𝔫 s c 𝔱 hJ).tsum_eq _)
  exact sameComplexIntegrals_term_rCoreMeanOn hD hset p f (hf p.1).stronglyMeasurable
    (hf p.1).bounded

/-- **The operation keeps the total mass** (Core, `lem:r-integrals`: "with `f = 1`, summation over
`t` and `𝒳`, averaging over orientations, and `lem:r-decomposition` it gives the total mass"), for a
positive density, the integrals of the construction at every term and the hypotheses of
`lem:r-integrals`. -/
theorem toMeasure_rCoreMeanOn_apply_univ (hJ : ∀ i, i ∈ J)
    (hS : ∀ i, S i ⊆ (ϱ.term i).smallOldComponents P)
    (hpos : ϱ.toDensityExpansion.IsPositive) (h : ϱ.IsRIntegralsSetting P S hL 𝔫 s) :
    (rCoreMeanOn D S hL 𝔫 s c 𝔱).toMeasure Set.univ = ϱ.toMeasure Set.univ := by
  rw [← ϱ.toMeasure_rOperationMean_apply_univ P S hL 𝔫 s c 𝔱
      hS hpos fun i ↦ (h i).choose_spec,
    DensityExpansion.toMeasure_apply_univ, DensityExpansion.toMeasure_apply_univ]
  refine (tsum_congr fun p ↦ ?_).trans ((indexEquivRCoreMeanOn D S hL 𝔫 s c 𝔱 hJ).tsum_eq _)
  exact (sameComplexIntegrals_term_rCoreMeanOn hD hset p).mass_eq
    (isPositive_rCoreMeanOn D S hL 𝔫 s c 𝔱 hpos p)
    (ϱ.isPositive_rOperationMean P S hL 𝔫 s c 𝔱 hpos ⟨p.1, p.2⟩)
    (integrable_integrand_term_rCoreMeanOn hD hset p)
    ((Label.integrable_integrand_rComponentsTerm _
      ((ϱ.term p.1).integrable_integrand_rDecompositionTerm P hL 𝔫 _ s _ _
        (hset p.1 p.2.1).integrable)).mul_const _)

end Integrals

end Density

end WilsonLoop

end CoreLean
