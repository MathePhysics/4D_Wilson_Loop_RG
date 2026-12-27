module

public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.CriticalExpansion
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# A minimal configuration is a move of a regular base by the expansion field

`lem:critical-expansion` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) for a minimal
configuration, on a support larger than that of the operators: a minimal configuration `U₁` for the
data `V` on `W₁`, which agrees with a base `U₀` off `Ω₁`, is a gauge transform of
`e^{ia₀𝓗(𝔟)}U₀`, `𝔟 = 𝖻(V, V₀)`, with the averages `V₀` of `U₀`.  This is the argument of the proof
of `lem:third-link-identity`, where the base is the configuration `U_{1,2}` of the chain and `U₁`
the background of the term; it uses nothing of the chain.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.expansionForm`: the form `𝓗(𝔟)` at data `V`, about a base which is
  regular and not critical.
* `CoreLean.WilsonLoop.DomainSeq.expansionFormOn`: the same at data given on a support, continued by
  the averages of the base.
* `CoreLean.WilsonLoop.DomainSeq.axialExtend`: a field on a support, continued by a base and carried
  to the axial gauge of the base.
* `CoreLean.WilsonLoop.IsExpansionBase`: the hypotheses on the base.
* `CoreLean.WilsonLoop.IsExpansionSetting`: those on the base, the data and the minimal
  configuration.  What it says of `axialExtend` are the lemmas of this namespace.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.toLayer_averages_eq_of_mem_fieldsWithData`: the averages of a field
  with the data `V` on `W₁` which is `U₀` off the bonds of `W₁` are `V` on `W₁` and the averages of
  `U₀` elsewhere.
* `CoreLean.WilsonLoop.HasCriticalExpansion.hasExpansionAt_axialExtend`: a minimal configuration,
  carried to the axial gauge of the base, has the expansion of the lemma.
* `CoreLean.WilsonLoop.HasCriticalExpansion.exists_axialExtend_eq_gauge`: the same as an identity of
  configurations on the lattice of the fields.

## Implementation notes

* The operators have the support `W`, the fields are given on `W₁`, which contains the neighbourhood
  of `W` in which the base is read (`RetainedBaseNeighbourhood`): in the chain these are the support
  of the label and `W⁺`.
* The rows of `𝓗` are read at all bonds of the layers, and the data `V` are given on `W₁` only.
  They are continued by the averages of `U₀`, so that the rows vanish off `W₁`.
* A gauge transformation with values in `G` is a `GaugeTransform G.carrier`, here as in the later
  files, and it acts on a configuration with values in `GL(N, ℂ)` through its values.
* The lemma asks that `c'₄ ≤ c₂` (`regAvgSmallConst`), as in `prop:relative-average-order`; the
  numbers of `exists_hasCriticalExpansion` have this property.

## References

* Core, `lem:critical-expansion`, `lem:third-link-identity`, `lem:axial-representative`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedVariational RetainedGauge SequenceIndex PairConcrete WalkLocal

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

namespace DomainSeq

/-! ### The form -/

section Form

variable [NeZero N] [NeZero R]

/-- **The expansion field at the data `V`** (Core, `lem:critical-expansion`): `𝓗(𝔟)`,
`𝔟 = 𝖻(V, V₀)`, about a base `U₀` which is regular and not critical (`expansionFieldOn`), with the
reference data `V₀`, which are the averages of `U₀`; as `complexAxialForm` at a critical base. -/
def expansionForm (D : DomainSeq S e he R) (hG : G.LieInput) (W : Finset (Site S.size))
    (V₀ : Data G S) (U₀ : GField G S.size) (ρ a : ℝ) (V : LBond D.toSeqDom → GLN) :
    Form1 N S.size :=
  Form1.cast D.size_eq_N0.symm (expansionFieldOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
    (U₀.toConfig.cast D.size_eq_N0) ρ a (WilsonLoop.layerRows V (V₀.toLayer D)))

theorem cast_expansionForm {D : DomainSeq S e he R} {hG : G.LieInput}
    {W : Finset (Site S.size)} {V₀ : Data G S} {U₀ : GField G S.size} {ρ a : ℝ}
    {V : LBond D.toSeqDom → GLN} :
    Form1.cast D.size_eq_N0 (D.expansionForm hG W V₀ U₀ ρ a V) =
      expansionFieldOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
        (U₀.toConfig.cast D.size_eq_N0) ρ a (WilsonLoop.layerRows V (V₀.toLayer D)) := by
  rw [expansionForm, Form1.cast_cast, Form1.cast_rfl]

/-- **The expansion field at data given on `W₁`** (Core, `lem:critical-expansion`): `expansionForm`
about `U₀`, with the averages of `U₀` as the reference data, at the data `V` on the bonds of the
layers in `W₁`, continued by these averages.  The rows vanish off `W₁`. -/
def expansionFormOn [CompactSpace G.carrier] {r : ℝ} (D : DomainSeq S e he R) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (W W₁ : Finset (Site S.size)) (U₀ : GField G S.size) (ρ a : ℝ)
    (V : Data G S) : Form1 N S.size :=
  D.expansionForm hG W (Data.averages hr U₀) U₀ ρ a
    ((Data.piecewise (fun i hi ↦ S.bondsWithin i hi W₁) V (Data.averages hr U₀)).toLayer D)

end Form

/-! ### Fields which agree with a base off a support -/

variable {D : DomainSeq S e he R} {W₁ : Finset (Site S.size)} {U U₀ : GField G S.size}

/-- The transformation of a field on `W₁`, continued by `U₀`, by an element of the group of the
determining set, trivial off `Ω₁`: if the field is `U₀` at the bonds which do not meet `Ω₁`, so is
the transformed one, at all bonds of the lattice. -/
theorem gauge_extend_apply_eq {U₁ : SupportField G W₁} {v : GaugeTransform G.carrier S.size}
    (hv : v ∈ D.detGauges G)
    (hoff : ∀ b (hb : b ∈ bondsIn W₁), b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 →
      U₁ ⟨b, hb⟩ = U₀ b.1 b.2)
    {b : Fin 4 × Site S.size} (h₀ : b.2 ∉ D.Ω 1) (h₁ : b.2 + unit _ b.1 ∉ D.Ω 1) :
    (U₁.extend U₀).gauge ⇑v b.1 b.2 = U₀ b.1 b.2 := by
  have : (U₁.extend U₀).gauge ⇑v b.1 b.2 = U₁.extend U₀ b.1 b.2 := by
    change ⇑v b.2 * _ * (⇑v (b.2 + unit _ b.1))⁻¹ = _
    rw [apply_eq_one_of_mem_detGauges hv h₀, apply_eq_one_of_mem_detGauges hv h₁, one_mul, inv_one,
      mul_one]
  rw [this]
  by_cases hb₁ : b ∈ bondsIn W₁
  · exact (SupportField.extend_of_mem _ U₁ hb₁).trans (hoff b hb₁ h₀ h₁)
  · exact SupportField.extend_of_notMem _ U₁ hb₁

section Averages

variable [NeZero R] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {V : Data G S}

/-- **The averages of a field with the data `V` on `W₁` which is `U₀` off the bonds of `W₁`** are
`V` at the bonds of the layers in `W₁` and the averages of `U₀` at the others: these have the order
`0`, where the average is the field. -/
theorem toLayer_averages_eq_of_mem_fieldsWithData (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W₁) (hU : SupportField.restrict W₁ U ∈ fieldsWithData hr D W₁ V)
    (hoff : ∀ b ∉ bondsIn W₁, U b.1 b.2 = U₀ b.1 b.2) :
    (Data.averages hr U).toLayer D =
      (Data.piecewise (fun i hi ↦ S.bondsWithin i hi W₁) V (Data.averages hr U₀)).toLayer D := by
  funext c
  obtain ⟨⟨⟨i, hi⟩, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
  rw [layerBondEquiv_apply, Data.toLayer_toLBond, Data.toLayer_toLBond]
  replace hi : i ≤ S.k := Nat.le_of_lt_succ hi
  by_cases hbW : b ∈ S.bondsWithin i hi W₁
  · rw [Data.piecewise_apply_of_mem hi hbW, Data.averages_apply_of_le hr _ hi]
    obtain ⟨h₀, h₁⟩ := Scales.mem_bondsWithin.1 hbW
    refine congrArg Subtype.val (Eq.trans ?_ (hU i hi b hb h₀ h₁))
    conv_lhs => rw [← SupportField.extend_restrict (D := W₁) U]
    exact (hW.containsLayerBlocks hRM).fieldAverage_extend_eq hr Subset.rfl _ _ _ hb h₀ h₁
  rw [Data.piecewise_apply_of_notMem hi hbW]
  obtain rfl | hi₀ := Nat.eq_zero_or_pos i
  · rw [Data.averages_apply_of_le hr _ hi, Data.averages_apply_of_le hr _ hi,
      S.fieldAverage_zero_apply hr hi S.cellNum_zero,
      S.fieldAverage_zero_apply hr hi S.cellNum_zero]
    refine congrArg Subtype.val (hoff (b.1, b.2.cast S.cellNum_zero) fun h ↦ hbW ?_)
    have hc (y : Site (S.cellNum 0)) :
        (S.cells 0 (Nat.zero_le _)).centre y = y.cast S.cellNum_zero := by
      have h : y = (y.cast S.cellNum_zero).cast S.cellNum_zero.symm := by
        rw [Site.cast_cast, Site.cast_rfl]
      exact (congrArg (S.cells 0 (Nat.zero_le _)).centre h).trans (S.centre_cells_zero_cast _)
    obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 h
    rw [← Site.cast_add_unit] at h₁
    exact Scales.mem_bondsWithin.2 ⟨(congrArg (· ∈ W₁) (hc _)).mpr h₀,
      (congrArg (· ∈ W₁) (hc _)).mpr h₁⟩
  · have := hW.bondCells_subset hRM hi hi₀ le_rfl
      (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)
    exact absurd (Scales.mem_bondsWithin.2 ⟨this (S.centre_mem_bondCells_left hi b),
      this (S.centre_mem_bondCells_right hi b)⟩) hbW

omit [CompactSpace G.carrier] in
/-- **The deviation of data continued from a set** `W₁` by data `V₀`: if `V` is at the distance `α`
from `V₀` at the bonds of the layers in `W₁`, the continued data are at every bond of the layers. -/
theorem norm_toLayer_piecewise_mul_inv_sub_one_le {V₀ : Data G S} {α : ℝ} (hα : 0 ≤ α)
    (hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W₁ →
      ‖(((V i b.1 b.2 * (V₀ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ α)
    (c : LBond D.toSeqDom) :
    ‖(((Data.piecewise (fun i hi ↦ S.bondsWithin i hi W₁) V V₀).toLayer D c *
      (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ α := by
  obtain ⟨⟨⟨i, hi⟩, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
  rw [layerBondEquiv_apply, Data.toLayer_toLBond, Data.toLayer_toLBond]
  replace hi : i ≤ S.k := Nat.le_of_lt_succ hi
  by_cases hbW : b ∈ S.bondsWithin i hi W₁
  · rw [Data.piecewise_apply_of_mem hi hbW]
    exact hdev i hi b hb hbW
  · rw [Data.piecewise_apply_of_notMem hi hbW]
    simpa using hα

/-- The averages of such a field are at the distance `α` from those of `U₀` if the data `V` are. -/
theorem norm_averages_mul_inv_sub_one_le_of_mem_fieldsWithData {α : ℝ} (hα : 0 ≤ α)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW : D.HasCollar W₁)
    (hU : SupportField.restrict W₁ U ∈ fieldsWithData hr D W₁ V)
    (hoff : ∀ b ∉ bondsIn W₁, U b.1 b.2 = U₀ b.1 b.2)
    (hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W₁ →
      ‖(((V i b.1 b.2 * (Data.averages hr U₀ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ α)
    (c : LBond D.toSeqDom) : ‖(((Data.averages hr U).toLayer D c *
      ((Data.averages hr U₀).toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ α := by
  rw [toLayer_averages_eq_of_mem_fieldsWithData hRM hW hU hoff]
  exact norm_toLayer_piecewise_mul_inv_sub_one_le hα hdev c

end Averages

/-! ### The continuation in the axial gauge of the base -/

section AxialExtend

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {U₁ : SupportField G W₁}

/-- **A field on `W₁`, continued by a base and carried to the axial gauge of the base** (Core,
`lem:axial-representative`), for the mean transports: the transform of the continuation of `U₁` by
`U₀` by the transformation of the determining set which gives it the transports of `U₀`. -/
def axialExtend (D : DomainSeq S e he R) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (U₀ : GField G S.size) (U₁ : SupportField G W₁) : GField G S.size :=
  (U₁.extend U₀).gauge ⇑(D.axialRepOf (TransportRule.mean S hr hG) hr U₀ (U₁.extend U₀))

/-- On `W₁` it is the transform of the field. -/
theorem restrict_axialExtend : SupportField.restrict W₁ (D.axialExtend hr hG U₀ U₁) =
    U₁.gauge ⇑(D.axialRepOf (TransportRule.mean S hr hG) hr U₀ (U₁.extend U₀)) := by
  rw [axialExtend, SupportField.restrict_gauge, SupportField.restrict_extend]

/-- It is in the axial gauge of the base. -/
theorem isAxialGaugeOf_axialExtend :
    D.IsAxialGaugeOf (TransportRule.mean S hr hG) hr U₀ (D.axialExtend hr hG U₀ U₁) :=
  isAxialGaugeOf_gauge_axialRepOf _ _

end AxialExtend

end DomainSeq

/-! ### The expansion -/

variable [NeZero N] [NeZero R] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {P : PropagatorNumbers L K.R₂}
  {Kc : CriticalExpansionNumbers} {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k}
  {W : D.Support K.eM₁ heM₁ K.R₂} {W₁ : Finset (Site S.size)} {a₀v a₁v B₃ α₀ α₁ : ℝ} {Mc : ℕ}
  {U₀ : GField G S.size} {V : Data G S} {U₁ : SupportField G W₁}

variable (hG P Kc W W₁ α₀ α₁ Mc U₀) in
/-- **The setting of the expansion about a regular base** (Core, `lem:critical-expansion` in the
proof of `lem:third-link-identity`): the operators have the support `W`, whose neighbourhood lies in
`W₁`, the numbers are small as in `eq:critical-expansion-smallness`, and the base `U₀` lies in
`𝔘(α₀)` on `W₁`. -/
structure IsExpansionBase : Prop where
  /-- The blocks of the operators fit those of the sequence. -/
  fitsBlock : D.FitsBlock L K.eM₁ K.R₂
  /-- `W₁` contains the neighbourhood of `W` in which the base is read. -/
  neighbourhood : RetainedBaseNeighbourhood D.toSeqDom K.eM₁ P.R₁ (S.toTorus W.sites)
    (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size)))
  /-- `α₀ > 0`. -/
  α₀_pos : 0 < α₀
  /-- `α₁ ≥ 0`. -/
  α₁_nonneg : 0 ≤ α₁
  /-- The smallness `eq:critical-expansion-smallness`. -/
  isSmall : Kc.IsSmall L Mc K.M₁ α₀ α₁
  /-- The base lies in `𝔘(α₀)`. -/
  base_mem : SupportField.restrict W₁ U₀ ∈ regularFields D W₁ hG α₀

variable (hr hG P Kc W W₁ a₀v a₁v B₃ α₀ α₁ Mc U₀ V U₁) in
/-- **The setting of the expansion of a minimal configuration about a regular base** (Core,
`lem:critical-expansion` in the proof of `lem:third-link-identity`): the base `U₀` is in the setting
`IsExpansionBase`; it and the minimal configuration `U₁` for the data `V` on `W₁` lie in `𝔘(α₀)`;
they agree at the bonds of `W₁` which do not meet `Ω₁`; and `V` is at
the distance `α₁` from the averages of `U₀` on the layers in `W₁`. -/
structure IsExpansionSetting : Prop extends IsExpansionBase hG P Kc W W₁ α₀ α₁ Mc U₀ where
  /-- `c'₄ ≤ c₂`, as in `prop:relative-average-order`. -/
  c₄'_le : Kc.c₄' ≤ regAvgSmallConst G r L
  /-- The support of the operators lies in that of the fields. -/
  sites_subset : W.sites ⊆ W₁
  /-- `thm:minimiser` on `W₁`. -/
  minimiserHyp : D.MinimiserHyp hr W₁ hG a₀v a₁v B₃
  /-- The data are regular. -/
  isRegularData : IsRegularData hr D W₁ V a₁v
  /-- `U₁` is a minimal configuration for the data. -/
  isMinimal : IsMinimal hr D W₁ hG a₀v V U₁
  /-- `U₁` lies in `𝔘(α₀)`. -/
  mem_regularFields : U₁ ∈ regularFields D W₁ hG α₀
  /-- `U₁` is the base off `Ω₁`. -/
  apply_eq_of_notMem_Ω_one : ∀ b (hb : b ∈ bondsIn W₁), b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 →
    U₁ ⟨b, hb⟩ = U₀ b.1 b.2
  /-- The data are at the distance `α₁` from the averages of the base. -/
  norm_sub_one_le : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W₁ →
    ‖(((V i b.1 b.2 * (Data.averages hr U₀ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ α₁

/-- The base has upstream's bounds of a field in `𝔘(α₀)` on `W₁`. -/
theorem IsExpansionBase.retainedBaseFieldBounds
    (h : IsExpansionBase hG P Kc W W₁ α₀ α₁ Mc U₀) : RetainedBaseFieldBounds hG
      (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size))) (U₀.toConfig.cast D.size_eq_N0) α₀ :=
  (retainedBaseFieldBounds_iff_restrict_mem_regularFields h.α₀_pos.le U₀).2 h.base_mem

namespace IsExpansionSetting

variable (h : IsExpansionSetting hr hG P Kc W W₁ a₀v a₁v B₃ α₀ α₁ Mc U₀ V U₁)
include h

/-- In the axial gauge of the base the configuration is minimal for the same data. -/
theorem isMinimal_axialExtend :
    IsMinimal hr D W₁ hG a₀v V (SupportField.restrict W₁ (D.axialExtend hr hG U₀ U₁)) := by
  rw [DomainSeq.restrict_axialExtend]
  exact h.isMinimal.gauge_of_mem_detGauges h.minimiserHyp.two_mul_L_le
    h.minimiserHyp.containsLayerBlocks (D.axialRepOf_mem_detGauges _ _)

/-- In the axial gauge of the base the configuration lies in `𝔘(α₀)`. -/
theorem axialExtend_mem_regularFields :
    SupportField.restrict W₁ (D.axialExtend hr hG U₀ U₁) ∈ regularFields D W₁ hG α₀ := by
  rw [DomainSeq.restrict_axialExtend]
  exact gauge_mem_regularFields h.mem_regularFields _

/-- It is the base off the bonds of the support of the operators. -/
theorem axialExtend_apply_eq {b : Fin 4 × Site S.size} (hb : b ∉ bondsIn W.sites) :
    D.axialExtend hr hG U₀ U₁ b.1 b.2 = U₀ b.1 b.2 := by
  have hWΩ : D.ContainsΩOneBonds W.sites :=
    W.containsΩOneBonds (by have := P.collar_add_six_le_R₂; omega)
  obtain ⟨h₀, h₁⟩ := not_or.1 (mt (hWΩ b) hb)
  exact DomainSeq.gauge_extend_apply_eq (D.axialRepOf_mem_detGauges _ _)
    h.apply_eq_of_notMem_Ω_one h₀ h₁

/-- It is the base off the bonds of `W₁`. -/
theorem axialExtend_apply_eq_of_notMem {b : Fin 4 × Site S.size} (hb : b ∉ bondsIn W₁) :
    D.axialExtend hr hG U₀ U₁ b.1 b.2 = U₀ b.1 b.2 :=
  h.axialExtend_apply_eq fun h' ↦ hb (bondsIn_mono h.sites_subset h')

/-- Its averages are the data on `W₁` and the averages of the base elsewhere. -/
theorem toLayer_averages_axialExtend : (Data.averages hr (D.axialExtend hr hG U₀ U₁)).toLayer D =
    (Data.piecewise (fun i hi ↦ S.bondsWithin i hi W₁) V (Data.averages hr U₀)).toLayer D :=
  DomainSeq.toLayer_averages_eq_of_mem_fieldsWithData h.minimiserHyp.two_mul_L_le
    h.minimiserHyp.hasCollar h.isMinimal_axialExtend.1.2 fun _ ↦ h.axialExtend_apply_eq_of_notMem

/-- Its averages are at the distance `α₁` from those of the base. -/
theorem norm_averages_axialExtend_le (c : LBond D.toSeqDom) :
    ‖(((Data.averages hr (D.axialExtend hr hG U₀ U₁)).toLayer D c *
      ((Data.averages hr U₀).toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ :=
  DomainSeq.norm_averages_mul_inv_sub_one_le_of_mem_fieldsWithData h.α₁_nonneg
    h.minimiserHyp.two_mul_L_le h.minimiserHyp.hasCollar h.isMinimal_axialExtend.1.2
    (fun _ ↦ h.axialExtend_apply_eq_of_notMem) h.norm_sub_one_le c

/-- It is in upstream's axial gauge of the base. -/
theorem inAxialGauge_axialExtend : InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
    ((D.axialExtend hr hG U₀ U₁).toConfig.cast D.size_eq_N0) := by
  have hα₀c : α₀ ≤ regAvgSmallConst G r S.L := by
    rw [show S.L = L from h.fitsBlock.L_eq]
    exact h.isSmall.α₀_le_regAvgSmallConst hr.pos (h.fitsBlock.L_eq ▸ S.L_pos) h.c₄'_le
  have hmean {F : GField G S.size} (hF : SupportField.restrict W₁ F ∈ regularFields D W₁ hG α₀) :=
    DomainSeq.meanChains_of_restrict_mem_regularFields (hr := hr)
      h.minimiserHyp.containsΩOneBonds.Ω_one_subset h.α₀_pos.le hα₀c hF
  exact (DomainSeq.MeanChains.isAxialGaugeOf_iff_inAxialGauge (hG := hG) (hmean h.base_mem)
    (hmean h.axialExtend_mem_regularFields)).1 DomainSeq.isAxialGaugeOf_axialExtend

end IsExpansionSetting

/-- **The expansion fields about the base exist** (Core, `lem:critical-expansion`). -/
theorem HasCriticalExpansion.isExpansionFamilyOn (h : HasCriticalExpansion K hr hG P Kc)
    (hX : IsExpansionBase hG P Kc W W₁ α₀ α₁ Mc U₀) :
    IsExpansionFamilyOn D.toSeqDom hG (S.toTorus W.sites) ((Data.averages hr U₀).toLayer D)
      (U₀.toConfig.cast D.size_eq_N0) (2 * α₁) Kc.a₅
      (expansionFieldOn D.toSeqDom hG (S.toTorus W.sites) ((Data.averages hr U₀).toLayer D)
        (U₀.toConfig.cast D.size_eq_N0) (2 * α₁) Kc.a₅) :=
  (h D hX.fitsBlock heM₁ W Mc α₀ α₁ hX.α₀_pos hX.α₁_nonneg hX.isSmall U₀ _ hX.neighbourhood
    hX.retainedBaseFieldBounds).1

/-- **The expansion of a minimal configuration about a regular base** (Core,
`lem:critical-expansion` in the proof of `lem:third-link-identity`): the minimal configuration,
continued by the base and carried to its axial gauge, has the expansion of the lemma. -/
theorem HasCriticalExpansion.hasExpansionAt_axialExtend (h : HasCriticalExpansion K hr hG P Kc)
    (hX : IsExpansionSetting hr hG P Kc W W₁ a₀v a₁v B₃ α₀ α₁ Mc U₀ V U₁) :
    HasExpansionAt D.toSeqDom hG (S.toTorus W.sites) ((Data.averages hr U₀).toLayer D)
      (U₀.toConfig.cast D.size_eq_N0) ((D.axialExtend hr hG U₀ U₁).toConfig.cast D.size_eq_N0)
      (2 * α₁) Kc.a₅ (Kc.B₂ * (Kc.Cpf * α₀ + α₁))
      (D.dataRows (Data.averages hr (D.axialExtend hr hG U₀ U₁)) (Data.averages hr U₀)) := by
  have HU := hX.minimiserHyp
  have hmin := hX.isMinimal_axialExtend
  have hcrit : IsCritical hr D W₁ hG α₀ V
      (SupportField.restrict W₁ (D.axialExtend hr hG U₀ U₁)) :=
    ⟨⟨hX.axialExtend_mem_regularFields, hmin.1.2⟩,
      (HU.minimalOrbit.isCritical_of_isMinimal HU.a₁v_nonneg le_rfl hX.isRegularData hmin).2⟩
  refine (h D hX.fitsBlock heM₁ W Mc α₀ α₁ hX.α₀_pos hX.α₁_nonneg hX.isSmall U₀ _ hX.neighbourhood
    hX.retainedBaseFieldBounds).2.2 _
    ((retainedBaseFieldBounds_iff_restrict_mem_regularFields hX.α₀_pos.le _).2
      hX.axialExtend_mem_regularFields) (fun _ ↦ hX.axialExtend_apply_eq) ?_
    hX.inAxialGauge_axialExtend fun c _ ↦ hX.norm_averages_axialExtend_le c
  exact hcrit.restrict_of_Ω_subset (D' := D) (W := W.sites) (fun _ ↦ Subset.rfl) HU.two_mul_L_le
    HU.two_mul_L_le HU.hasCollar
    (W.hasCollar (by have := P.collar_add_six_le_R₂; have := pow_pos S.L_pos K.eM₁; nlinarith))
    hX.sites_subset (restrict_mem_fieldsWithData_averages hr D W.sites _)

/-- The expansion field at the data `V` is the field `𝓗(𝔟)` of the lemma at the rows of the averages
of the configuration in the axial gauge. -/
theorem IsExpansionSetting.cast_expansionFormOn
    (hX : IsExpansionSetting hr hG P Kc W W₁ a₀v a₁v B₃ α₀ α₁ Mc U₀ V U₁) {ρ a : ℝ} :
    Form1.cast D.size_eq_N0 (D.expansionFormOn hr hG W.sites W₁ U₀ ρ a V) =
      expansionFieldOn D.toSeqDom hG (S.toTorus W.sites) ((Data.averages hr U₀).toLayer D)
        (U₀.toConfig.cast D.size_eq_N0) ρ a
        (D.dataRows (Data.averages hr (D.axialExtend hr hG U₀ U₁)) (Data.averages hr U₀)) := by
  rw [DomainSeq.expansionFormOn, ← hX.toLayer_averages_axialExtend, DomainSeq.cast_expansionForm]
  rfl

/-- **A minimal configuration is a move of a regular base by the expansion field** (Core,
`lem:critical-expansion`, and the proof of `lem:third-link-identity`): in the setting
`IsExpansionSetting` the minimal configuration, continued by the base and carried to its axial gauge
(`DomainSeq.axialExtend`), is `(e^{ia₀𝓗(𝔟)}U₀)^u` on every bond of the lattice, `𝔟 = 𝖻(V, V₀)` with
the averages `V₀` of `U₀`, for an admissible `u` with values in `G`. -/
theorem HasCriticalExpansion.exists_axialExtend_eq_gauge (h : HasCriticalExpansion K hr hG P Kc)
    (hX : IsExpansionSetting hr hG P Kc W W₁ a₀v a₁v B₃ α₀ α₁ Mc U₀ V U₁) :
    ∃ u : GaugeTransform G.carrier S.size,
      RetainedGauge.Admissible D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
        (fun x ↦ (u (x.cast D.size_eq_N0.symm) : GLN)) ∧
      (D.axialExtend hr hG U₀ U₁).toConfig = (AverageHolo.moveC U₀.toConfig
        (aC D.toSeqDom • D.expansionFormOn hr hG W.sites W₁ U₀ (2 * α₁) Kc.a₅ V)).gauge
          fun x ↦ (u x : GLN) := by
  obtain ⟨u, A, huG, -, hadm, -, -, -, hA, hUu⟩ := h.hasExpansionAt_axialExtend hX
  refine ⟨GaugeTransform.ofFun fun x ↦ ⟨u (x.cast D.size_eq_N0), huG _⟩, ?_, ?_⟩
  · simpa only [GaugeTransform.ofFun_apply, Site.cast_cast_symm] using hadm
  funext μ x
  have hx := congrFun (congrFun hUu μ) (x.cast D.size_eq_N0)
  rw [Config.cast_apply_cast, hA, ← hX.cast_expansionFormOn, Config.gauge, AverageHolo.moveC,
    Config.cast_apply_cast, Pi.smul_apply, Pi.smul_apply, Form1.cast_apply_cast,
    ← Site.cast_add_unit] at hx
  exact hx

end WilsonLoop

end CoreLean
