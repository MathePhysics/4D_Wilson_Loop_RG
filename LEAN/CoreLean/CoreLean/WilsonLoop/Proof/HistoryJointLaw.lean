module

public import CoreLean.WilsonLoop.Core.DataBondsLocality
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.LinkExtension
public import CoreLean.WilsonLoop.Core.StepSupport
public import CoreLean.WilsonLoop.Core.StepTermClauses
public import CoreLean.WilsonLoop.Proof.CoreRun
public import CoreLean.WilsonLoop.Proof.HistoryMajorants
public import CoreLean.WilsonLoop.Proof.RetainedMarks
public import CoreLean.WilsonLoop.Proof.RunBackgroundConditions
public import CoreLean.WilsonLoop.Proof.SummedLoop
public import CoreLean.WilsonLoop.Proof.TestedOperationNumbers

/-!
# The joint law of the key, the block field and the background of a density

The step and the `𝐑`-operation of the Core (`thm:step-density`, `thm:r-operation`) act on the terms
of a density one by one, while the loop of Supplement `prop:ensemble-operation` is that of a sum of
terms. To compare loops on sums of terms, possibly of different densities, one tests a loop jointly
on the discrete data of a term (its *key*: the label and the marks) and on two fields, the block
field `V_n` and the background `U_n`. This file defines the comparison and shows that the two
fields determine the data `V_j` of the label wherever a term has them.

## Main definitions

* `TermExpansion.keyIntegral`: the integral of a loop over the terms whose key satisfies `p`,
  against a test of the key and of some observables.
* `TermExpansion.SameKeyLaw`: two loops, on two expansions, have the same such integrals.
* `MarkedDensity`: a density with marks on its terms; `MarkedDensity.key`,
  `MarkedDensity.SameJointLaw`.
* `CoreTerm.blockBackground`: the pair of the block field and the background.
* `Label.liveData`: data kept on the bonds `Label.termDataBonds` and `1` elsewhere.
* `CoreTerm.BackgroundHasData`: where the integrand does not vanish, the background has the data of
  the term as its averages on the layers.

## Main statements

* `TermExpansion.sameKeyLaw_iff`: for finitely many terms, equality of laws is equality key by key.
* `TermExpansion.SameKeyLaw.comp_key_obs`, `TermExpansion.SameKeyLaw.comp_obs`: a measurable map of
  the observables, which may depend on the key, preserves equal laws.
* `TermExpansion.SameKeyLaw.of_kernel`: so does a common pullback of the tests.
* `TermExpansion.SameKeyLaw.of_equiv`: a bijection of the terms keeping the keys, with
  measure-preserving maps of the fields that carry the observables and loops, preserves the law.
* `TermExpansion.isSummedLoop_iff_sameKeyLaw`: the relation with `TermExpansion.IsSummedLoop`.
* `TermExpansion.SameKeyLaw.tsum_mass_eq`: the law of the loop `1` gives the masses selected by any
  key predicate.
* `MarkedDensity.SameJointLaw.sameLabelMasses`, `MarkedDensity.not_sameJointLaw_one_zero`: the law
  of the loop `1` gives the label masses, and differs from that of `0`.
* `CoreTerm.BackgroundHasData.liveData_averages`, `CoreTerm.BackgroundHasData.fieldAverage_eq`:
  the averages of the background are the data on `Label.termDataBonds`, and the block field.
* `CoreTerm.backgroundField_eq_liveData`: conversely the background is a function of these data.
* `RunData.backgroundHasData_fresh`, `TubeSetting.backgroundHasData_historyDensity`: the terms of a
  run have this property before and after the operation.
* `TubeSetting.HistoryRun.IsWL.markedHistory_zero`: the densities of order `0` agree.

## Implementation notes

* The keys carry no `σ`-algebra: a test is a family of bounded Borel functions indexed by the keys.
* `TermExpansion.SameKeyLaw` asks no integrability: a tested loop which is not integrable counts as
  `0`, by the convention of the Bochner integral. The comparison has its meaning for measurable
  bounded loops and finite masses, as in `TermExpansion.isSummedLoop_iff_sameKeyLaw`.
* The sums are `∑ᶠ`. They are finite sums for the densities here, whose index types are finite, and
  the statements which need it assume it.

## References

* Core `def:density`(i), `def:regular-fields`(ii), `thm:minimiser`, `thm:step-density`,
  `lem:step-gluing`, `thm:r-operation`; Supplement `prop:ensemble-operation`; [WL]
  `def:dressed-loop`, `thm:inductive-step`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The law of a loop, tested on a key and on observables -/

namespace TermExpansion

universe u v w u' v' w'

section KeyLaw

variable {V : Type v} [MeasurableSpace V] {V' : Type v'} [MeasurableSpace V'] {κ Ω : Type*}
  [MeasurableSpace Ω]

/-- **The integral of a loop `W` over the terms whose key satisfies `p`**, against a test `h` of the
key and the observables: `∑_{i : p(kᵢ)} ∫ h(kᵢ, obsᵢ(y)) Wᵢ(y) d(termᵢ.weighted)`. -/
def keyIntegral (𝔈 : TermExpansion.{u, v, w} V) (k : 𝔈.Index → κ)
    (obs : ∀ i, (𝔈.term i).Field → Ω) (W : ∀ i, (𝔈.term i).Field → ℂ) (p : κ → Prop)
    (h : κ → Ω → ℂ) : ℂ :=
  ∑ᶠ i : {i // p (k i)}, ∫ y, h (k i) (obs i.1 y) * W i.1 y ∂(𝔈.term i.1).weighted

/-- A test of a key and of observables: for every key a bounded measurable function of the
observables. The bound may depend on the key. -/
def IsKeyTest (h : κ → Ω → ℂ) : Prop :=
  ∀ j, Measurable (h j) ∧ ∃ B, ∀ ω, ‖h j ω‖ ≤ B

/-- **Two loops, on two expansions, have the same law** jointly with the key and the observables:
the integrals over the terms whose key satisfies `p` agree, for every predicate `p` and every
test. -/
def SameKeyLaw (𝔈 : TermExpansion.{u, v, w} V) (k : 𝔈.Index → κ)
    (obs : ∀ i, (𝔈.term i).Field → Ω) (W : ∀ i, (𝔈.term i).Field → ℂ)
    (𝔈' : TermExpansion.{u', v', w'} V') (k' : 𝔈'.Index → κ) (obs' : ∀ i, (𝔈'.term i).Field → Ω)
    (W' : ∀ i, (𝔈'.term i).Field → ℂ) : Prop :=
  ∀ (p : κ → Prop) (h : κ → Ω → ℂ), IsKeyTest h →
    𝔈.keyIntegral k obs W p h = 𝔈'.keyIntegral k' obs' W' p h

variable {𝔈 : TermExpansion.{u, v, w} V} {k : 𝔈.Index → κ} {obs : ∀ i, (𝔈.term i).Field → Ω}
  {W : ∀ i, (𝔈.term i).Field → ℂ} {𝔈' : TermExpansion.{u', v', w'} V'} {k' : 𝔈'.Index → κ}
  {obs' : ∀ i, (𝔈'.term i).Field → Ω} {W' : ∀ i, (𝔈'.term i).Field → ℂ}

omit [MeasurableSpace Ω] in
/-- The integral over the terms with one key reads the test at this key only. -/
theorem keyIntegral_eq_key (j : κ) (h : κ → Ω → ℂ) :
    𝔈.keyIntegral k obs W (· = j) h =
      ∑ᶠ i : {i // k i = j}, ∫ y, h j (obs i.1 y) * W i.1 y ∂(𝔈.term i.1).weighted :=
  finsum_congr fun i ↦ by rw [i.2]

/-- **Equality of laws is equality key by key**, for expansions with finitely many terms: one key
gives one predicate, and a predicate is a finite disjoint union of the keys which occur. -/
theorem sameKeyLaw_iff [Finite 𝔈.Index] [Finite 𝔈'.Index] :
    𝔈.SameKeyLaw k obs W 𝔈' k' obs' W' ↔
      ∀ (j : κ) (h : Ω → ℂ), Measurable h → (∃ B, ∀ ω, ‖h ω‖ ≤ B) →
        ∑ᶠ i : {i // k i = j}, ∫ y, h (obs i.1 y) * W i.1 y ∂(𝔈.term i.1).weighted =
          ∑ᶠ i : {i // k' i = j}, ∫ y, h (obs' i.1 y) * W' i.1 y ∂(𝔈'.term i.1).weighted := by
  refine ⟨fun e j h hm hb ↦ ?_, fun e p h hh ↦ ?_⟩
  · simpa only [keyIntegral_eq_key] using e (· = j) (fun _ ↦ h) fun _ ↦ ⟨hm, hb⟩
  · refine finsum_subtype_comp_congr
      (f := fun i ↦ ∫ y, h (k i) (obs i y) * W i y ∂(𝔈.term i).weighted)
      (g := fun i ↦ ∫ y, h (k' i) (obs' i y) * W' i y ∂(𝔈'.term i).weighted) (fun j ↦ ?_) p
    exact (keyIntegral_eq_key j h).trans
      ((e j (h j) (hh j).1 (hh j).2).trans (keyIntegral_eq_key j h).symm)

/-- **`W'` stands for `W` on the fibres of the key** (`IsSummedLoop`) if and only if it is
measurable and bounded and has the law of `W`, for an expansion with finitely many terms. -/
theorem isSummedLoop_iff_sameKeyLaw {W' : ∀ i, (𝔈.term i).Field → ℂ} [Finite 𝔈.Index] :
    𝔈.IsSummedLoop k obs W W' ↔ (∀ i, Measurable (W' i)) ∧ (∃ B, ∀ i y, ‖W' i y‖ ≤ B) ∧
      𝔈.SameKeyLaw k obs W' 𝔈 k obs W :=
  ⟨fun h ↦ ⟨h.measurable, h.exists_norm_le, sameKeyLaw_iff.2 h.integral_eq⟩,
    fun h ↦ ⟨h.1, h.2.1, sameKeyLaw_iff.1 h.2.2⟩⟩

namespace SameKeyLaw

/-- A loop has its own law. -/
theorem refl : 𝔈.SameKeyLaw k obs W 𝔈 k obs W :=
  fun _ _ _ ↦ rfl

/-- Equality of laws is symmetric. -/
theorem symm (e : 𝔈.SameKeyLaw k obs W 𝔈' k' obs' W') : 𝔈'.SameKeyLaw k' obs' W' 𝔈 k obs W :=
  fun p h hh ↦ (e p h hh).symm

/-- Equality of laws is transitive. -/
theorem trans {V'' : Type*} [MeasurableSpace V''] {𝔈'' : TermExpansion V''} {k'' : 𝔈''.Index → κ}
    {obs'' : ∀ i, (𝔈''.term i).Field → Ω} {W'' : ∀ i, (𝔈''.term i).Field → ℂ}
    (e : 𝔈.SameKeyLaw k obs W 𝔈' k' obs' W') (e' : 𝔈'.SameKeyLaw k' obs' W' 𝔈'' k'' obs'' W'') :
    𝔈.SameKeyLaw k obs W 𝔈'' k'' obs'' W'' :=
  fun p h hh ↦ (e p h hh).trans (e' p h hh)

/-- The observables enter the law through their values only. -/
theorem congr_obs {obs₁ : ∀ i, (𝔈.term i).Field → Ω} {obs₁' : ∀ i, (𝔈'.term i).Field → Ω}
    (e : 𝔈.SameKeyLaw k obs W 𝔈' k' obs' W') (h : ∀ i y, obs i y = obs₁ i y)
    (h' : ∀ i y, obs' i y = obs₁' i y) : 𝔈.SameKeyLaw k obs₁ W 𝔈' k' obs₁' W' := by
  obtain rfl : obs = obs₁ := funext₂ h
  obtain rfl : obs' = obs₁' := funext₂ h'
  exact e

/-- Equality of laws is preserved by maps of the observables which depend on the key and are
measurable at each key. Pulling a test back preserves its bound at each key. -/
theorem comp_key_obs {Ω' : Type*} [MeasurableSpace Ω'] (f : κ → Ω → Ω')
    (hf : ∀ j, Measurable (f j)) (e : 𝔈.SameKeyLaw k obs W 𝔈' k' obs' W') :
    𝔈.SameKeyLaw k (fun i y ↦ f (k i) (obs i y)) W 𝔈' k' (fun i y ↦ f (k' i) (obs' i y)) W' :=
  fun p h hh ↦ e p (fun j ω ↦ h j (f j ω)) fun j ↦
    ⟨(hh j).1.comp (hf j), (hh j).2.imp fun _ hB ω ↦ hB (f j ω)⟩

/-- Applying the same measurable map to the observables preserves equality of laws.
Pulling a test back preserves its bound at each key. This is used for Supplement
`prop:ensemble-operation`(ii). -/
theorem comp_obs {Ω' : Type*} [MeasurableSpace Ω'] (f : Ω → Ω') (hf : Measurable f)
    (e : 𝔈.SameKeyLaw k obs W 𝔈' k' obs' W') :
    𝔈.SameKeyLaw k (fun i ↦ f ∘ obs i) W 𝔈' k' (fun i ↦ f ∘ obs' i) W' :=
  e.comp_key_obs (fun _ ↦ f) fun _ ↦ hf

/-- **A common kernel preserves equality of laws** (Core, the proof of `thm:r-operation`(iii),
(iv), `eq:r-exponentiation`): if the tested integrals of two loops on new expansions are those of
two loops with the same law on old expansions, against the same pullback `K p h` of the test, then
the new loops have the same law. -/
theorem of_kernel {U U' κ₁ Ω₁ : Type*} [MeasurableSpace U] [MeasurableSpace U']
    [MeasurableSpace Ω₁] {𝔉 : TermExpansion U} {l : 𝔉.Index → κ₁}
    {o : ∀ i, (𝔉.term i).Field → Ω₁} {X : ∀ i, (𝔉.term i).Field → ℂ}
    {𝔉' : TermExpansion U'} {l' : 𝔉'.Index → κ₁} {o' : ∀ i, (𝔉'.term i).Field → Ω₁}
    {X' : ∀ i, (𝔉'.term i).Field → ℂ} (e : 𝔈.SameKeyLaw k obs W 𝔈' k' obs' W')
    (K : (κ₁ → Prop) → (κ₁ → Ω₁ → ℂ) → κ → Ω → ℂ)
    (hK : ∀ p h, IsKeyTest h → IsKeyTest (K p h))
    (hF : ∀ p h, IsKeyTest h →
      𝔉.keyIntegral l o X p h = 𝔈.keyIntegral k obs W (fun _ ↦ True) (K p h))
    (hF' : ∀ p h, IsKeyTest h →
      𝔉'.keyIntegral l' o' X' p h = 𝔈'.keyIntegral k' obs' W' (fun _ ↦ True) (K p h)) :
    𝔉.SameKeyLaw l o X 𝔉' l' o' X' :=
  fun p h hh ↦ by rw [hF p h hh, hF' p h hh, e _ _ (hK p h hh)]

/-- **Reindexing preserves the law**: a bijection of the terms which keeps the keys, with maps of
the fields which carry each weighted measure to that of the matching term and along which the
observables and the loop pull back, gives equal laws. This is used for Core `thm:r-operation`
when no component is treated. -/
theorem of_equiv (e : 𝔈.Index ≃ 𝔈'.Index) (hk : ∀ i, k i = k' (e i))
    (hobs : ∀ i, Measurable (obs' i)) (hW : ∀ i, Measurable (W' i))
    (h : ∀ i, ∃ π : (𝔈.term i).Field → (𝔈'.term (e i)).Field,
      MeasurePreserving π (𝔈.term i).weighted (𝔈'.term (e i)).weighted ∧
      ∀ y, obs i y = obs' (e i) (π y) ∧ W i y = W' (e i) (π y)) :
    𝔈.SameKeyLaw k obs W 𝔈' k' obs' W' := by
  intro p g hg
  refine Eq.trans ?_ (finsum_comp_equiv (e.subtypeEquiv (p := fun i ↦ p (k i))
    (q := fun i ↦ p (k' i)) fun i ↦ by rw [hk]))
  refine finsum_congr fun i ↦ ?_
  obtain ⟨π, hπ, hπ'⟩ := h i.1
  have hm : Measurable fun x ↦ g (k' (e i.1)) (obs' (e i.1) x) * W' (e i.1) x :=
    ((hg _).1.comp (hobs _)).mul (hW _)
  change _ = ∫ x, g (k' (e i.1)) (obs' (e i.1) x) * W' (e i.1) x ∂(𝔈'.term (e i.1)).weighted
  rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [hk]
  exact congrArg₂ (g (k' (e i.1)) · * ·) (hπ' y).1 (hπ' y).2

end SameKeyLaw

omit [MeasurableSpace Ω] in
/-- **The law of the loop `1` gives the masses**: the integral of `1` over the terms whose key
satisfies `p` is the sum of their masses, for finitely many terms and a finite total mass. -/
theorem keyIntegral_one [Finite 𝔈.Index] (hfin : 𝔈.totalMass ≠ ∞) (p : κ → Prop) :
    𝔈.keyIntegral k obs (fun _ _ ↦ 1) p (fun _ _ ↦ 1) =
      ((∑' i : {i // p (k i)}, 𝔈.mass i.1).toReal : ℂ) := by
  have := Fintype.ofFinite {i // p (k i)}
  rw [keyIntegral, finsum_eq_sum_of_fintype,
    ENNReal.tsum_toReal_eq (f := fun i : {i // p (k i)} ↦ 𝔈.mass i.1)
      fun i ↦ 𝔈.mass_ne_top hfin i.1, tsum_fintype, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Measure.real, ExpansionTerm.weighted_apply_univ, mass]

end KeyLaw

end TermExpansion

/-- For finite expansions of finite total mass, equality of the laws of the constant
loop one gives equality of the sums of masses over any set of keys ([WL] `eq:term-integral`).
The two expansions may have different index and field spaces. -/
theorem TermExpansion.SameKeyLaw.tsum_mass_eq
    {V V' κ Ω : Type*} [MeasurableSpace V] [MeasurableSpace V'] [MeasurableSpace Ω]
    {𝔈 : TermExpansion V} {𝔈' : TermExpansion V'} [Finite 𝔈.Index] [Finite 𝔈'.Index]
    {k : 𝔈.Index → κ} {k' : 𝔈'.Index → κ}
    {obs : ∀ i, (𝔈.term i).Field → Ω} {obs' : ∀ i, (𝔈'.term i).Field → Ω}
    (h : 𝔈.SameKeyLaw k obs (fun _ _ ↦ 1) 𝔈' k' obs' (fun _ _ ↦ 1))
    (hfin : 𝔈.totalMass ≠ ∞) (hfin' : 𝔈'.totalMass ≠ ∞) (p : κ → Prop) :
    ∑' i : {i // p (k i)}, 𝔈.mass i.1 = ∑' i : {i // p (k' i)}, 𝔈'.mass i.1 := by
  have he := h p (fun _ _ ↦ 1) fun _ ↦ ⟨measurable_const, 1, by simp⟩
  rw [keyIntegral_one hfin, keyIntegral_one hfin', Complex.ofReal_inj] at he
  refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp he
  · exact ne_top_of_le_ne_top hfin (tsum_comp_le_tsum_of_injective Subtype.val_injective 𝔈.mass)
  · exact ne_top_of_le_ne_top hfin' (tsum_comp_le_tsum_of_injective Subtype.val_injective 𝔈'.mass)

/-! ### Densities with marks -/

variable {N n : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-- Every label mass is finite if the total mass is. -/
theorem DensityExpansion.labelMass_ne_top {ϱ : DensityExpansion C G n} (h : ϱ.totalMass ≠ ∞)
    (ℓ : Label C n) : ϱ.labelMass ℓ ≠ ∞ :=
  ne_top_of_le_ne_top h <|
    tsum_comp_le_tsum_of_injective Subtype.val_injective fun i ↦ (ϱ.term i).mass

/-- **The block field and the background of a term** at a field: `(V_n, U_n)`, the background being
continued off `W⁺` by the datum `V₀` (Core `def:density`(i)). -/
def CoreTerm.blockBackground (t : CoreTerm C G n) (y : t.Field) :
    GField G (C.cellNum n) × GField G C.size :=
  (t.toBlock y, t.backgroundField y)

/-- The block field and the background are measurable functions of the fields. -/
@[fun_prop]
theorem CoreTerm.measurable_blockBackground (t : CoreTerm C G n) : Measurable t.blockBackground :=
  t.measurable_toBlock.prodMk t.measurable_backgroundField

/-- **A density with marks on its terms** (Core `def:local-density`). No relation between the terms
and the marks is asked, and different terms may have the same label and marks. -/
structure MarkedDensity (C : CubeSystem) (G : GaugeGroup N) (n : ℕ) (hn : n ≤ C.k) where
  /-- The density. -/
  density : Density C G n
  /-- The marks of its terms. -/
  marks : density.TermMarks hn

/-- An indexed density of the Core as a density with marks: the marks are the indices of the terms,
which are distinct for distinct terms. -/
def IndexedDensity.toMarkedDensity [CompactSpace G.carrier] {hn : n ≤ C.k}
    (d : IndexedDensity C G n hn) : MarkedDensity C G n hn :=
  ⟨d.density, d.index⟩

instance IndexedDensity.instFiniteIndexToMarkedDensity [CompactSpace G.carrier] [NeZero N]
    {hn : n ≤ C.k} (d : IndexedDensity C G n hn) :
    Finite d.toMarkedDensity.density.Index :=
  inferInstanceAs (Finite d.density.Index)

namespace MarkedDensity

variable {hn : n ≤ C.k}

/-- **The key of a term**: its label and its marks. -/
def key (s : MarkedDensity C G n hn) (i : s.density.Index) :
    Label C n × (C.HistorySlot n hn → Density.HistoryMark) :=
  ((s.density.term i).label, s.marks i)

/-- At the order `0` there are no marks: two densities with marks are equal if the densities are. -/
theorem ext_of_ord_zero {h0 : 0 ≤ C.k} {s s' : MarkedDensity C G 0 h0}
    (h : s.density = s'.density) : s = s' := by
  obtain ⟨d, m⟩ := s
  obtain ⟨d', m'⟩ := s'
  obtain rfl : d = d' := h
  exact congrArg (mk d) (funext fun _ ↦ funext fun q ↦ q.1.elim0)

/-- **Two loops on two densities have the same joint law**: the same integrals against every test of
the label and the marks of a term, its block field and its background
(`TermExpansion.SameKeyLaw`). -/
def SameJointLaw (s : MarkedDensity C G n hn) (W : ∀ i, (s.density.term i).Field → ℂ)
    (s' : MarkedDensity C G n hn) (W' : ∀ i, (s'.density.term i).Field → ℂ) : Prop :=
  s.density.toDensityExpansion.toTermExpansion.SameKeyLaw s.key
    (fun i ↦ (s.density.term i).blockBackground) W
    s'.density.toDensityExpansion.toTermExpansion s'.key
    (fun i ↦ (s'.density.term i).blockBackground) W'

variable {s s' : MarkedDensity C G n hn}

/-- The integral of the loop `1` over the terms with the label `ℓ` is the mass of the label ([WL]
`eq:term-integral`). -/
theorem keyIntegral_one_label [Finite s.density.Index] (hs : s.density.totalMass ≠ ∞)
    (ℓ : Label C n) :
    s.density.toDensityExpansion.toTermExpansion.keyIntegral s.key
        (fun i ↦ (s.density.term i).blockBackground) (fun _ _ ↦ 1) (·.1 = ℓ) (fun _ _ ↦ 1) =
      ((s.density.toDensityExpansion.labelMass ℓ).toReal : ℂ) :=
  TermExpansion.keyIntegral_one (k := s.key) hs _

/-- **The joint law of the loop `1` gives the mass of every label** ([WL] `eq:term-integral`), for
densities with finitely many terms and finite total mass. -/
theorem SameJointLaw.sameLabelMasses [Finite s.density.Index] [Finite s'.density.Index]
    (hs : s.density.totalMass ≠ ∞) (hs' : s'.density.totalMass ≠ ∞)
    (e : s.SameJointLaw (fun _ _ ↦ 1) s' fun _ _ ↦ 1) :
    s.density.toDensityExpansion.SameLabelMasses s'.density.toDensityExpansion :=
  fun ℓ ↦ e.tsum_mass_eq hs hs' (·.1 = ℓ)

/-- **The joint law distinguishes the loops `1` and `0`** on a density with finitely many terms and
finite total mass, if some label has a positive mass. -/
theorem not_sameJointLaw_one_zero [Finite s.density.Index] (hs : s.density.totalMass ≠ ∞)
    {ℓ : Label C n} (hℓ : s.density.toDensityExpansion.labelMass ℓ ≠ 0) :
    ¬s.SameJointLaw (fun _ _ ↦ 1) s fun _ _ ↦ 0 := by
  intro e
  have h := (keyIntegral_one_label hs ℓ).symm.trans
    (e (·.1 = ℓ) (fun _ _ ↦ 1) fun _ ↦ ⟨measurable_const, 1, by simp⟩)
  simp only [TermExpansion.keyIntegral, mul_zero, integral_zero, finsum_zero,
    Complex.ofReal_eq_zero] at h
  exact ENNReal.toReal_ne_zero.2 ⟨hℓ, DensityExpansion.labelMass_ne_top hs ℓ⟩ h

end MarkedDensity

/-! ### The data of a label on the bonds where a term has them -/

namespace Label

variable {ℓ : Label C n}

/-- **The live data of a label**: the data on the bonds `𝖣` where a term has them
(`Label.termDataBonds`: the bonds of `T^{(j)}`, `j ≤ n`, with no end in `Ω_{j+1}`), and `1` at the
other bonds. -/
def liveData (ℓ : Label C n) (V : Data G C.toScales) : Data G C.toScales :=
  .ofBond (ℓ.termDataBonds.mulIndicator V.toBond)

theorem liveData_apply_of_mem (V : Data G C.toScales) {b : C.toScales.Bond}
    (hb : b ∈ ℓ.termDataBonds) : (ℓ.liveData V).toBond b = V.toBond b :=
  Set.mulIndicator_of_mem hb _

theorem liveData_apply_of_notMem (V : Data G C.toScales) {b : C.toScales.Bond}
    (hb : b ∉ ℓ.termDataBonds) : (ℓ.liveData V).toBond b = 1 :=
  Set.mulIndicator_of_notMem hb _

/-- Two data have the same live data if and only if they agree on `𝖣`. -/
theorem liveData_eq_iff {V V' : Data G C.toScales} :
    ℓ.liveData V = ℓ.liveData V' ↔ Set.EqOn V.toBond V'.toBond ℓ.termDataBonds := by
  refine ⟨fun h b hb ↦ ?_, fun h ↦ congrArg Data.ofBond (Set.mulIndicator_congr h)⟩
  rw [← liveData_apply_of_mem V hb, h, liveData_apply_of_mem V' hb]

/-- The live data are a measurable function of the data. -/
@[fun_prop]
theorem measurable_liveData (ℓ : Label C n) :
    Measurable (ℓ.liveData : Data G C.toScales → Data G C.toScales) := by
  refine measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun μ ↦ measurable_pi_iff.2 fun y ↦ ?_
  by_cases hb : (⟨j, μ, y⟩ : C.toScales.Bond) ∈ ℓ.termDataBonds
  · simp_rw [show ∀ V : Data G C.toScales, ℓ.liveData V j μ y = V j μ y from
      fun V ↦ liveData_apply_of_mem V hb]
    exact (measurable_pi_apply y).comp ((measurable_pi_apply μ).comp (measurable_pi_apply j))
  · simp_rw [show ∀ V : Data G C.toScales, ℓ.liveData V j μ y = 1 from
      fun V ↦ liveData_apply_of_notMem V hb]
    exact measurable_const

variable [CompactSpace G.carrier]

/-- **The background of a label on the torus reads the live data only** (Core `def:density`(i),
`thm:minimiser`), at every order. -/
theorem backgroundField_liveData (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales)
    (V : Data G C.toScales) : ℓ.backgroundField P 𝔱 (ℓ.liveData V) = ℓ.backgroundField P 𝔱 V :=
  backgroundField_congr P 𝔱 <| DomainSeq.eqOnProblem_of_eqOn_dataBonds
    (D := ℓ.toDomainSeq) (n := n) (ℓ.Ω_of_lt _ n.lt_succ_self)
    (fun _ hb ↦ liveData_apply_of_mem V hb) ℓ.containsΩOneBonds_supportPlus

variable {r : ℝ} {hr : G.IsLogRadius r} {V : Data G C.toScales}

/-- **The averages of the background are the live data** (Core `def:regular-fields`(ii),
`def:step-regions`): let the data `V` be averages off the domains, and let a field on `W⁺` have the
data `V` on the layers. Then the averages `M^j` of this field, continued by `V₀`, are `V_j` on every
bond of `T^{(j)}`, `j ≤ n`, with no end in `Ω_{j+1}`. A bond with an end in `Ω_j` is one of the
layer `j`; at the others both sides are the averages of the fields of the scale `j - 1`, which read
bonds of the same kind. -/
theorem HasAveragedData.fieldAverage_extend_eq (hV : ℓ.HasAveragedData hr V)
    {U : SupportField G ℓ.supportPlus}
    (hU : U ∈ fieldsWithData hr ℓ.toDomainSeq ℓ.supportPlus V) {j : ℕ} (hj : j ≤ n)
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∉ C.bondsMeeting j (hj.trans ℓ.ord_le) (ℓ.Ω (j + 1))) :
    fieldAverage C.toScales hr j (hj.trans ℓ.ord_le) (U.extend V.background) b.1 b.2 =
      V j b.1 b.2 := by
  have layer {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
      (hb : b ∈ ℓ.toDomainSeq.layerBonds j (hj.trans ℓ.ord_le)) :
      fieldAverage C.toScales hr j (hj.trans ℓ.ord_le) (U.extend V.background) b.1 b.2 =
        V j b.1 b.2 := by
    rw [← Data.averages_apply_of_le]
    exact DomainSeq.averages_extend_background_of_mem_layerBonds hU ℓ.hasCollar_supportPlus
      C.two_mul_L_le_mul_pow_eM hb
  induction j with
  | zero =>
    refine layer hj ?_
    rw [DomainSeq.layerBonds_eq_sdiff, Finset.mem_sdiff]
    exact ⟨Scales.mem_bondsMeeting.2 (.inl (ℓ.toDomainSeq.Ω_zero ▸ Finset.mem_univ _)), hb⟩
  | succ j ih =>
    have hi := hj.trans ℓ.ord_le
    by_cases h : b ∈ C.bondsMeeting (j + 1) hi (ℓ.Ω (j + 1))
    · exact layer hj (by
        rw [DomainSeq.layerBonds_eq_sdiff]; exact Finset.mem_sdiff.2 ⟨h, hb⟩)
    · rw [fieldAverage_succ_eq_stepAverage, hV j hj b h]
      exact stepAverage_apply_congr_of_notMem_bondsMeeting hr hi (ℓ.toDomainSeq.isUnion_cells hi)
        (fun _ hc ↦ ih (Nat.le_of_succ_le hj) hc) h

end Label

/-! ### The background of a term determines its data -/

namespace CoreTerm

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {t : CoreTerm C G n}

variable (hr t) in
/-- **The background of a term has its data** (Core `def:density`(i), `def:regular-fields`(ii)): at
every field where the integrand does not vanish, the averages `M^j(U_n)` are the data `V_j` on the
bonds of the layers, `U_n ∈ 𝔙_{W⁺}(V)`. -/
def BackgroundHasData : Prop :=
  ∀ y, t.integrand y ≠ 0 →
    t.background y ∈ fieldsWithData hr t.label.toDomainSeq t.label.supportPlus (t.data y)

/-- A factor of the integrand keeps the property: it makes the support smaller. -/
theorem BackgroundHasData.mulIntegrand (h : t.BackgroundHasData hr) (F : t.Field → ℂ)
    (hF : Measurable F) : (t.mulIntegrand F hF).BackgroundHasData hr :=
  fun y hy ↦ h y (left_ne_zero_of_mul hy)

/-- **The live data of a term are those of the averages of its background** (Core
`def:regular-fields`(ii)), where the integrand does not vanish. So they are a measurable function of
the background (`Label.measurable_liveData`, `Data.measurable_averages`). -/
theorem BackgroundHasData.liveData_averages (h : t.BackgroundHasData hr)
    (ha : t.HasAveragedData hr) {y : t.Field} (hy : t.integrand y ≠ 0) :
    t.label.liveData (Data.averages hr (t.backgroundField y)) = t.label.liveData (t.data y) := by
  rw [Label.liveData_eq_iff]
  rintro ⟨j, b⟩ hb
  have hj : j ≤ n := hb.1
  rw [Data.toBond_apply, Data.averages_apply_of_le hr _ (hj.trans t.label.ord_le)]
  exact (ha.hasAveragedData y).fieldAverage_extend_eq (h y hy) hj
    ((Label.mk_mem_termDataBonds_iff hj).1 hb)

/-- Two terms with one label and one background have the same live data, where neither integrand
vanishes (Core `def:regular-fields`(ii)). The data on the other bonds may differ. -/
theorem BackgroundHasData.liveData_congr {t' : CoreTerm C G n} (h : t.BackgroundHasData hr)
    (ha : t.HasAveragedData hr) (h' : t'.BackgroundHasData hr) (ha' : t'.HasAveragedData hr)
    {y : t.Field} {y' : t'.Field} (hy : t.integrand y ≠ 0) (hy' : t'.integrand y' ≠ 0)
    (hl : t.label = t'.label) (e : t.backgroundField y = t'.backgroundField y') :
    t.label.liveData (t.data y) = t'.label.liveData (t'.data y') := by
  rw [← h.liveData_averages ha hy, ← h'.liveData_averages ha' hy', e, hl]

/-- **The average of order `n` of the background is the block field** (Core `def:density`(i)),
where the integrand does not vanish: `Ω_{n+1} = ∅`, so every bond of `T^{(n)}` is in `𝖣`. -/
theorem BackgroundHasData.fieldAverage_eq (h : t.BackgroundHasData hr) (ha : t.HasAveragedData hr)
    {y : t.Field} (hy : t.integrand y ≠ 0) :
    fieldAverage C.toScales hr n t.label.ord_le (t.backgroundField y) = t.toBlock y := by
  rw [← ha.data_self y]
  funext μ x
  exact (ha.hasAveragedData y).fieldAverage_extend_eq (b := (μ, x)) (h y hy) le_rfl
    (by simp [t.label.Ω_of_lt _ n.lt_succ_self])

/-- **The background is a function of the live data** (Core `def:density`(i), `thm:minimiser`), for
a term whose background is that of its label at its data: the other data may be replaced by `1`. -/
theorem backgroundField_eq_liveData {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales}
    {y : t.Field} (h : t.background y = t.label.background P 𝔱 (t.data y)) :
    t.backgroundField y = t.label.backgroundField P 𝔱 (t.label.liveData (t.data y)) := by
  rw [Label.backgroundField_liveData, backgroundField_eq, h, Label.backgroundField_eq]

end CoreTerm

/-! ### The terms of a run -/

section Run

variable [CompactSpace G.carrier] [NeZero N]

omit [NeZero N] in
/-- The term of `ϱ₀` has the property: its background is its datum `V₀`. -/
theorem Density.backgroundHasData_initial {r : ℝ} (hr : G.IsLogRadius r) (g : ℕ → ℝ)
    (i : (initial (C := C) (G := G) g).Index) : ((initial g).term i).BackgroundHasData hr := by
  intro y _ j hj b hb _ _
  have hj0 : j = 0 := by
    by_contra h
    simp [Label.layerBonds_of_lt _ hj (Nat.pos_of_ne_zero h)] at hb
  subst hj0
  change fieldAverage C.toScales hr 0 hj
    ((SupportField.restrict _ (Data.ofZero y).background).extend (Data.ofZero y).background)
      b.1 b.2 = Data.ofZero y 0 b.1 b.2
  rw [SupportField.extend_restrict, Scales.fieldAverage_zero_apply _ _ _ C.toScales.cellNum_zero,
    Data.background_apply]
  simp

/-- **The background of a new term of a step has its data** (Core `lem:step-term`, `thm:minimiser`,
`thm:step-density`), for the step data of the construction, with no further hypothesis: where the
integrand does not vanish, the new data are regular on the support `W(Ω_{n+1})` of the step, which
contains `W⁺` of the new label. -/
theorem Density.StepData.IsConstruction.backgroundHasData_term_step {ϱ : Density C G n}
    {c : DensityConstants C G} {hk : n < C.k} {σ : ϱ.StepData c hk} {δ : ℕ → ℝ}
    {form : ∀ i, (ϱ.term i).ComponentForm} (hσ : σ.IsConstruction δ form) (p : (ϱ.step σ).Index) :
    ((ϱ.step σ).term p).BackgroundHasData c.hr := by
  obtain ⟨i, q⟩ := p
  intro y hy
  set T := σ.setting i
  have hW : (CoreTerm.stepLabel T q.region q.R q.newΛ).supportPlus ⊆ (T.W q.region).sites :=
    hσ.support_eq i q.region ▸ (ϱ.term i).label.supportPlus_step_subset_stepSupport
      (hLR := T.hLR) (T.hyp.numbers.fifty_le_R.trans' (by norm_num))
      (.ofCascade q.region q.R q.newΛ)
  have hε : c.historyTests.newDataConstant T.ε ≤ c.cubeTest.a₁v :=
    (T.isOldTestsConstants.isC₈Choice.newDataConstant_le_a₁v T.minimiserSetting.L_eq T.hyp.numbers
      (T.oldTestsParams (.ofCascade q.region q.R q.newΛ))).trans_eq T.minimiserSetting.a₁v_eq.symm
  refine (CoreTerm.isMinimal_background_stepTermData (hT := σ.hasReferenceFamilies i) hW hε ?_).1.2
  by_contra hreg
  refine hy ((CoreTerm.integrand_newStepTerm _ _ _ _ _ _ _ _ _ y).trans ?_)
  split_ifs
  exacts [ite_eq_right fun h ↦ hreg h.1, rfl]

/-- **The background of a term of `F T ϱ` has its data** (Core `thm:step-density`), for every
density `ϱ` and with no hypothesis on the numbers: without step data there are no terms. -/
theorem RunData.backgroundHasData_fresh (𝔇 : RunData C G) {ϱ : Density C G n}
    (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ) (i : (𝔇.fresh f hk a).Index) :
    ((𝔇.fresh f hk a).term i).BackgroundHasData 𝔇.c.hr :=
  (Density.forall_term_stepOpt (p := (·.BackgroundHasData 𝔇.c.hr)) (fun _ hσ p ↦
    (𝔇.isConstruction_of_mem_stepData hσ).2.2.backgroundHasData_term_step p) i).mulIntegrand _
      (CoreTerm.measurable_historyFactor _ a)

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The background of a term of `ϱ^h_n` has its data** (Core `def:density`(i), `thm:minimiser`,
`prop:history-regular`(i)), at every order `n ≤ k`, if the numbers of the steps before `n` satisfy
the Core's hypotheses, and `δ̄_n ≤ a^v_1` at the orders `n ≥ 1`. The last inequality is a hypothesis
here. At an order `n < k` it follows from the numbers of the step `n`
(`backgroundHasData_historyDensity_of_lt`). At every `n ≤ k` it is a clause of the numbers of the
tests of the operation (`IsTestedOperationNumbers.δ_lt`, used in
`backgroundHasData_historyDensity_of_isTestedOperationNumbers`), and it holds for all small `γ`
(`PreCouplingConstants.eventually_δ_lt_a₁v`). -/
theorem backgroundHasData_historyDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hδ : 1 ≤ n → 𝔇.δ n ≤ 𝔇.c.a₁v) (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).BackgroundHasData 𝔇.c.hr := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · exact Density.backgroundHasData_initial _ _ i
  intro y hy
  obtain ⟨hmem, hχ⟩ := S.hasHistorySupport_historyDensity 𝔇 β x hR hop hx hn hnum i y hy
  exact ((𝔇.hasAxialBackground_term_run _ _ n hn i).isCritical_background
    (hnum (n - 1) (Nat.sub_lt h1 one_pos)).minimiserSetting.isMinimalOrbit h1 (hδ h1)
    (CoreTerm.dataRegular_of_hasHistory (S.stateLocal_historyForm 𝔇 β x n hn i)
      (S.hasHistories_historyDensity 𝔇 β x hn i) (hreg.historyRegular hR) h1
      fun _ hj ↦ hreg.δ_le hR hj) hmem hχ).1.2

/-- **The background of a term of `ϱ^h_n`, `n < k`, has its data** (Core `def:density`(i),
`prop:history-regular`(i)), if the numbers of the steps up to `n` satisfy the Core's hypotheses. -/
theorem backgroundHasData_historyDensity_of_lt (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn.le).Index) :
    ((S.historyDensity 𝔇 β x n hn.le).term i).BackgroundHasData 𝔇.c.hr :=
  S.backgroundHasData_historyDensity 𝔇 β x hR hop hx hreg hn.le (fun j hj ↦ hnum j hj.le)
    (fun _ ↦ (hnum n le_rfl).δ_le_a₁v hR.isOldTestsConstants) i

/-- **The background of a term of `ϱ^h_n` has its data at every order `n ≤ k`** (Core
`def:density`(i), `prop:history-regular`(i)), if the numbers of the steps before `n` satisfy the
Core's hypotheses, with the numbers of the tests of the operation
(`TubeSetting.IsTestedOperationNumbers`). -/
theorem backgroundHasData_historyDensity_of_isTestedOperationNumbers (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (ht : S.IsTestedOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).BackgroundHasData 𝔇.c.hr :=
  S.backgroundHasData_historyDensity 𝔇 β x hR hop hx hreg hn hnum (fun _ ↦ (ht.δ_lt n hn).le) i

/-- **The density `ϱ^h_n` with its retained marks** (`RunData.retainedMarks`; Core, the proof of
`thm:r-operation`(iii), (iv)). Its key is `RunData.retainedKey` (`key_markedHistory`). -/
def markedHistory (n : ℕ) (hn : n ≤ S.k) : MarkedDensity S.cubeSystem G n hn :=
  ⟨S.historyDensity 𝔇 β x n hn,
    𝔇.retainedMarks (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n hn⟩

@[simp]
theorem density_markedHistory (n : ℕ) (hn : n ≤ S.k) :
    (S.markedHistory 𝔇 β x n hn).density = S.historyDensity 𝔇 β x n hn :=
  rfl

instance (n : ℕ) (hn : n ≤ S.k) : Finite (S.markedHistory 𝔇 β x n hn).density.Index :=
  inferInstanceAs (Finite (S.historyDensity 𝔇 β x n hn).Index)

instance (R : S.HistoryRun G) (n : ℕ) (hn : n ≤ S.k) :
    Finite (R.density n hn).toMarkedDensity.density.Index :=
  IndexedDensity.instFiniteIndexToMarkedDensity (C := S.cubeSystem) (R.density n hn)

/-- The key of a term of `ϱ^h_n` is its label with its retained marks. -/
theorem key_markedHistory (n : ℕ) (hn : n ≤ S.k) :
    (S.markedHistory 𝔇 β x n hn).key =
      𝔇.retainedKey (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n hn :=
  rfl

/-- **The two densities of order `0` agree, with their marks** ([WL] `def:construction`,
`thm:densities`): a run `R` of the construction on the history `x` starts from the density
`e^{−x₀ A}` of the history, and there are no marks at the order `0`. -/
theorem HistoryRun.IsWL.markedHistory_zero {S : PC.TubeSetting} {R : S.HistoryRun G} {x : ℕ → ℝ}
    {K : DensityConstructionConstants} {O : ROperationConstants} (h : R.IsWL x K O)
    (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) :
    S.markedHistory 𝔇 β x 0 (Nat.zero_le _) =
      (R.density 0 (Nat.zero_le _)).toMarkedDensity := by
  have hd : S.historyDensity 𝔇 β x 0 (Nat.zero_le _) = (R.density 0 (Nat.zero_le _)).density := by
    rw [historyDensity_zero, R.density_zero, h.isFor.s_eq]
    rfl
  exact MarkedDensity.ext_of_ord_zero hd

end ParameterConstants.TubeSetting

end Run

end CoreLean.WilsonLoop
