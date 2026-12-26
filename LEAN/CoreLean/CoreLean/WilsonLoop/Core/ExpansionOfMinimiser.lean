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

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.toLayer_averages_eq_of_mem_fieldsWithData`: the averages of a field
  with the data `V` on `W₁` which is `U₀` off the bonds of `W₁` are `V` on `W₁` and the averages of
  `U₀` elsewhere.
* `CoreLean.WilsonLoop.HasCriticalExpansion.hasExpansionAt_of_isMinimal`: a minimal configuration,
  carried to the axial gauge of the base, has the expansion of the lemma.
* `CoreLean.WilsonLoop.HasCriticalExpansion.exists_gauge_eq_of_isMinimal`: the expansion of the
  minimal configuration.

## Implementation notes

* The operators have the support `W`, the fields are given on `W₁`, which contains the neighbourhood
  of `W` in which the base is read (`RetainedBaseNeighbourhood`): in the chain these are the support
  of the label and `W⁺`.
* The rows of `𝓗` are read at all bonds of the layers, and the data `V` are given on `W₁` only.
  They are continued by the averages of `U₀`, so that the rows vanish off `W₁`.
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
  obtain ⟨⟨⟨i, hi⟩, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
  rw [layerBondEquiv_apply, Data.toLayer_toLBond, Data.toLayer_toLBond]
  replace hi : i ≤ S.k := Nat.le_of_lt_succ hi
  by_cases hbW : b ∈ S.bondsWithin i hi W₁
  · rw [Data.piecewise_apply_of_mem hi hbW]
    exact hdev i hi b hb hbW
  · rw [Data.piecewise_apply_of_notMem hi hbW]
    simpa using hα

end Averages

end DomainSeq

/-! ### The expansion -/

variable [NeZero N] [NeZero R] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {P : PropagatorNumbers L K.R₂}
  {Kc : CriticalExpansionNumbers} {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k}
  {W₁ : Finset (Site S.size)} {a₀v a₁v B₃ α₀ α₁ : ℝ} {Mc : ℕ} {U₀ : GField G S.size} {V : Data G S}
  {U₁ : SupportField G W₁}

/-- **The expansion of a minimal configuration about a regular base** (Core,
`lem:critical-expansion` in the proof of `lem:third-link-identity`), under the hypotheses of
`HasCriticalExpansion.exists_gauge_eq_of_isMinimal`.  Let `F` be the minimal configuration `U₁`,
continued by the base `U₀` and carried to the axial gauge of `U₀`.  It is `U₀` off the bonds of
`W₁`, it is in upstream's axial gauge of `U₀`, its averages are at the distance `α₁` from those of
`U₀`, the expansion fields about `U₀` exist, and `F` has the expansion of the lemma. -/
theorem HasCriticalExpansion.hasExpansionAt_of_isMinimal (h : HasCriticalExpansion K hr hG P Kc)
    (hKc : Kc.c₄' ≤ regAvgSmallConst G r L) (hD : D.FitsBlock L K.eM₁ K.R₂)
    (W : D.Support K.eM₁ heM₁ K.R₂) (hWW : W.sites ⊆ W₁)
    (h𝒩 : RetainedBaseNeighbourhood D.toSeqDom K.eM₁ P.R₁ (S.toTorus W.sites)
      (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size))))
    (HU : D.MinimiserHyp hr W₁ hG a₀v a₁v B₃) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hs : Kc.IsSmall L Mc K.M₁ α₀ α₁)
    (hU₀ : SupportField.restrict W₁ U₀ ∈ regularFields D W₁ hG α₀)
    (hV : IsRegularData hr D W₁ V a₁v) (hU₁ : IsMinimal hr D W₁ hG a₀v V U₁)
    (hU₁α : U₁ ∈ regularFields D W₁ hG α₀)
    (hoff : ∀ b (hb : b ∈ bondsIn W₁), b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 →
      U₁ ⟨b, hb⟩ = U₀ b.1 b.2)
    (hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W₁ →
      ‖(((V i b.1 b.2 * (Data.averages hr U₀ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ α₁)
    {F : GField G S.size}
    (hF : F = (U₁.extend U₀).gauge ⇑(D.axialRepOf (TransportRule.mean S hr hG) hr U₀
      (U₁.extend U₀))) :
    (∀ b ∉ bondsIn W₁, F b.1 b.2 = U₀ b.1 b.2) ∧
      InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
        (F.toConfig.cast D.size_eq_N0) ∧
      (∀ c : LBond D.toSeqDom, ‖(((Data.averages hr F).toLayer D c *
        ((Data.averages hr U₀).toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) ∧
      IsExpansionFamilyOn D.toSeqDom hG (S.toTorus W.sites) ((Data.averages hr U₀).toLayer D)
        (U₀.toConfig.cast D.size_eq_N0) (2 * α₁) Kc.a₅
        (expansionFieldOn D.toSeqDom hG (S.toTorus W.sites) ((Data.averages hr U₀).toLayer D)
          (U₀.toConfig.cast D.size_eq_N0) (2 * α₁) Kc.a₅) ∧
      HasExpansionAt D.toSeqDom hG (S.toTorus W.sites) ((Data.averages hr U₀).toLayer D)
        (U₀.toConfig.cast D.size_eq_N0) (F.toConfig.cast D.size_eq_N0) (2 * α₁) Kc.a₅
        (Kc.B₂ * (Kc.Cpf * α₀ + α₁)) (D.dataRows (Data.averages hr F) (Data.averages hr U₀)) := by
  have hα₀c : α₀ ≤ regAvgSmallConst G r S.L := by
    rw [show S.L = L from hD.L_eq]
    exact hs.α₀_le_regAvgSmallConst hr.pos (hD.L_eq ▸ S.L_pos) hKc
  have hRM := HU.two_mul_L_le
  have hWΩ : D.ContainsΩOneBonds W.sites :=
    W.containsΩOneBonds (by have := P.collar_add_six_le_R₂; omega)
  have hv := D.axialRepOf_mem_detGauges (𝔱 := TransportRule.mean S hr hG) (hr := hr) U₀
    (U₁.extend U₀)
  have hUr : SupportField.restrict W₁ F = U₁.gauge ⇑(D.axialRepOf (TransportRule.mean S hr hG) hr
      U₀ (U₁.extend U₀)) := by
    rw [hF, SupportField.restrict_gauge, SupportField.restrict_extend]
  have hUoff (b) (hb : b ∉ bondsIn W.sites) : F b.1 b.2 = U₀ b.1 b.2 := by
    obtain ⟨h₀, h₁⟩ := not_or.1 (mt (hWΩ b) hb)
    exact hF ▸ DomainSeq.gauge_extend_apply_eq hv hoff h₀ h₁
  have hUoff₁ (b) (hb : b ∉ bondsIn W₁) : F b.1 b.2 = U₀ b.1 b.2 :=
    hUoff b fun h ↦ hb (bondsIn_mono hWW h)
  -- it is minimal, so critical, with the data `V`
  have hmin : IsMinimal hr D W₁ hG a₀v V (SupportField.restrict W₁ F) :=
    hUr ▸ hU₁.gauge_of_mem_detGauges hRM HU.containsLayerBlocks hv
  have hUα : SupportField.restrict W₁ F ∈ regularFields D W₁ hG α₀ :=
    hUr ▸ gauge_mem_regularFields hU₁α _
  have hcrit : IsCritical hr D W₁ hG α₀ V (SupportField.restrict W₁ F) :=
    ⟨⟨hUα, hmin.1.2⟩, (HU.minimalOrbit.isCritical_of_isMinimal HU.a₁v_nonneg le_rfl hV hmin).2⟩
  have hcritW := hcrit.restrict_of_Ω_subset (D' := D) (W := W.sites)
    (V' := Data.averages hr F) (fun _ ↦ Subset.rfl) hRM hRM HU.hasCollar
    (W.hasCollar (by have := P.collar_add_six_le_R₂; have := pow_pos S.L_pos K.eM₁; nlinarith)) hWW
    (restrict_mem_fieldsWithData_averages hr D W.sites F)
  have hbase {F : GField G S.size} (hF : SupportField.restrict W₁ F ∈ regularFields D W₁ hG α₀) :
      RetainedBaseFieldBounds hG (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size)))
        (F.toConfig.cast D.size_eq_N0) α₀ :=
    (retainedBaseFieldBounds_iff_restrict_mem_regularFields hα₀.le F).2 hF
  have hmean {F : GField G S.size} (hF : SupportField.restrict W₁ F ∈ regularFields D W₁ hG α₀) :=
    DomainSeq.meanChains_of_restrict_mem_regularFields (hr := hr)
      HU.containsΩOneBonds.Ω_one_subset hα₀.le hα₀c hF
  have hax := (DomainSeq.MeanChains.isAxialGaugeOf_iff_inAxialGauge (hG := hG) (hmean hU₀)
    (hmean hUα)).1 (hF ▸ DomainSeq.isAxialGaugeOf_gauge_axialRepOf _ _)
  have hdevF := DomainSeq.norm_averages_mul_inv_sub_one_le_of_mem_fieldsWithData hα₁ hRM
    HU.hasCollar hmin.1.2 hUoff₁ hdev
  obtain ⟨hfam, -, hexp⟩ := h D hD heM₁ W Mc α₀ α₁ hα₀ hα₁ hs U₀ _ h𝒩 (hbase hU₀)
  exact ⟨hUoff₁, hax, hdevF, hfam, hexp F (hbase hUα) hUoff hcritW hax fun c _ ↦ hdevF c⟩

/-- **A minimal configuration is a move of a regular base by the expansion field** (Core,
`lem:critical-expansion`, and the proof of `lem:third-link-identity`).  Let the base `U₀` and the
minimal configuration `U₁` for the data `V` on `W₁` lie in `𝔘(α₀)`, let them agree at the bonds of
`W₁` which do not meet `Ω₁`, and let `V` be at the distance `α₁` from the averages `V₀` of `U₀` on
the layers in `W₁`.  Then
`U₁^v = (e^{ia₀𝓗(𝔟)}U₀)^u`, `𝔟 = 𝖻(V, V₀)`,
on the bonds of `W₁`, where `v` is the transformation of `lem:axial-representative`, trivial on the
determining set, which carries `U₁` to the axial gauge of `U₀`, and `u` is admissible. -/
theorem HasCriticalExpansion.exists_gauge_eq_of_isMinimal (h : HasCriticalExpansion K hr hG P Kc)
    (hKc : Kc.c₄' ≤ regAvgSmallConst G r L) (hD : D.FitsBlock L K.eM₁ K.R₂)
    (W : D.Support K.eM₁ heM₁ K.R₂) (hWW : W.sites ⊆ W₁)
    (h𝒩 : RetainedBaseNeighbourhood D.toSeqDom K.eM₁ P.R₁ (S.toTorus W.sites)
      (Site.cast D.size_eq_N0 '' (W₁ : Set (Site S.size))))
    (HU : D.MinimiserHyp hr W₁ hG a₀v a₁v B₃) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hs : Kc.IsSmall L Mc K.M₁ α₀ α₁)
    (hU₀ : SupportField.restrict W₁ U₀ ∈ regularFields D W₁ hG α₀)
    (hV : IsRegularData hr D W₁ V a₁v) (hU₁ : IsMinimal hr D W₁ hG a₀v V U₁)
    (hU₁α : U₁ ∈ regularFields D W₁ hG α₀)
    (hoff : ∀ b (hb : b ∈ bondsIn W₁), b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 →
      U₁ ⟨b, hb⟩ = U₀ b.1 b.2)
    (hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W₁ →
      ‖(((V i b.1 b.2 * (Data.averages hr U₀ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ α₁) :
    ∃ (v : GaugeTransform G.carrier S.size) (u : Site S.size → GLN), v ∈ D.detGauges G ∧
      D.IsAxialGaugeOf (TransportRule.mean S hr hG) hr U₀ ((U₁.extend U₀).gauge ⇑v) ∧
      (∀ x, u x ∈ G.carrier) ∧
      RetainedGauge.Admissible D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
        (fun x ↦ u (x.cast D.size_eq_N0.symm)) ∧
      ∀ b (hb : b ∈ bondsIn W₁), (U₁.gauge ⇑v ⟨b, hb⟩ : GLN) =
        ((AverageHolo.moveC U₀.toConfig (aC D.toSeqDom • D.expansionForm hG W.sites
          (Data.averages hr U₀) U₀ (2 * α₁) Kc.a₅
          ((Data.piecewise (fun i hi ↦ S.bondsWithin i hi W₁) V (Data.averages hr U₀)).toLayer
            D))).gauge u) b.1 b.2 := by
  have hv := D.axialRepOf_mem_detGauges (𝔱 := TransportRule.mean S hr hG) (hr := hr) U₀
    (U₁.extend U₀)
  obtain ⟨hUoff, -, -, -, u, A, huG, -, hadm, -, -, -, hA, hUu⟩ :=
    h.hasExpansionAt_of_isMinimal hKc hD W hWW h𝒩 HU hα₀ hα₁ hs hU₀ hV hU₁ hU₁α hoff hdev rfl
  set v := D.axialRepOf (TransportRule.mean S hr hG) hr U₀ (U₁.extend U₀)
  have hUr : SupportField.restrict W₁ ((U₁.extend U₀).gauge ⇑v) = U₁.gauge ⇑v := by
    rw [SupportField.restrict_gauge, SupportField.restrict_extend]
  have hdat : SupportField.restrict W₁ ((U₁.extend U₀).gauge ⇑v) ∈ fieldsWithData hr D W₁ V :=
    hUr ▸ (hU₁.gauge_of_mem_detGauges HU.two_mul_L_le HU.containsLayerBlocks hv).1.2
  refine ⟨v, fun x ↦ u (x.cast D.size_eq_N0), hv, DomainSeq.isAxialGaugeOf_gauge_axialRepOf _ _,
    fun x ↦ huG _, by simpa using hadm, fun b hb ↦ ?_⟩
  have hform : Form1.cast D.size_eq_N0 (D.expansionForm hG W.sites (Data.averages hr U₀) U₀
      (2 * α₁) Kc.a₅ ((Data.averages hr ((U₁.extend U₀).gauge ⇑v)).toLayer D)) = A := by
    rw [DomainSeq.cast_expansionForm, hA]
    rfl
  have hUb : (U₁.gauge ⇑v ⟨b, hb⟩ : GLN) =
      ((U₁.extend U₀).gauge ⇑v).toConfig.cast D.size_eq_N0 b.1 (b.2.cast D.size_eq_N0) := by
    rw [Config.cast_apply_cast, ← hUr]
    rfl
  rw [← DomainSeq.toLayer_averages_eq_of_mem_fieldsWithData HU.two_mul_L_le HU.hasCollar hdat hUoff,
    hUb, hUu, ← hform, Config.gauge, Config.gauge, AverageHolo.moveC, AverageHolo.moveC,
    Config.cast_apply_cast, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    Form1.cast_apply_cast, Site.cast_add_unit]

end WilsonLoop

end CoreLean
