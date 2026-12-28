module

public import CoreLean.WilsonLoop.Core.BoxPairTrivial
public import CoreLean.WilsonLoop.Core.ChainLabelField
public import CoreLean.WilsonLoop.Core.PrincipalConstraintClose

/-!
# The constraint field of the third field, for label data near the averages

The constraint field `𝖻(𝖵^{(0)}[𝐔], 𝖵^{(0)}_{c₂})` of the third field `𝐇₁` of the chain (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:chain-fields`) compares, on the bonds with both ends
in a set `X^{∼-1}`, the data of the label with the averages of the configuration of the pair of
`def:chain-fields`.  At a real pair both have values in `G`.  This file bounds the constraint field
by the distance `α` of the two: `a_j‖𝖻‖ ≤ 480 L α`, by `lem:landau-constraint`(ii).

The Core proves `eq:third-constraint` in the proof of `lem:boundary-field-third` through
`lem:stage-frame`, which gives the frame in which the two sets of data are near each other with the
size `ϑ'`.  Here `α` is a hypothesis.

## Main definitions

* `Label.IsNearAverages`: in the component `X` the data of the label have values in `G`, are
  regular, and are within `α` of the averages of a configuration.

## Main statements

* `Label.exists_thirdFieldRows_le`: the constraint field of `𝐇₁` lies in `𝔤ᶜ` and is at most
  `480 L α` in the units of its layer.

## References

* Core `eq:chain-fields`, `eq:third-constraint`, `lem:boundary-field-third`,
  `lem:landau-constraint`(ii), `def:regular-data`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedGauge SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- **The data of the label in a component are near the averages of a configuration** (Core, the
proof of `lem:boundary-field-third`, "The constraint field", at a real pair): on the bonds of the
layers of the label with both ends in `X^{∼-1}` the data `V₀` are data `V` with values in `G`, the
averages of `U₂` are data `W` with values in `G`, and `V` is within `α` of `W`; and `V` is regular
inside the layers on `X^{∼-1}` with the constant `ε`. -/
structure IsNearAverages (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (V₀ : ComplexData N C.toScales) (U₂ : Config N C.size) (V W : Data G C.toScales)
    (ε α : ℝ) : Prop where
  /-- The data of the label have values in `G`. -/
  data_eq : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
    b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → V₀ i b.1 b.2 = V.toComplex i b.1 b.2
  /-- The averages of `U₂` have values in `G`. -/
  averages_eq : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
    b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
      C.complexAverages U₂ i b.1 b.2 = W.toComplex i b.1 b.2
  /-- The data of the label are regular. -/
  isInteriorRegular : V.IsInteriorRegular ℓ.toDomainSeq (ℓ.componentInterior X) ε
  /-- The data of the label are within `α` of the averages. -/
  bondDeviation_le : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
    b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
      bondDeviation (V i) (W i) b ≤ ENNReal.ofReal α

omit [CompactSpace G.carrier] in
/-- The trivial data are the averages of the trivial configuration. -/
theorem isNearAverages_one [NeZero N] (G : GaugeGroup N) (ℓ : Label C n)
    (X : Finset (C.pi n ℓ.ord_le).Idx) {ε α : ℝ} (hε : 0 ≤ ε) :
    ℓ.IsNearAverages X 1 1 (1 : Data G C.toScales) 1 ε α where
  data_eq _ _ _ _ _ := rfl
  averages_eq _ _ _ _ _ := by
    rw [Scales.complexAverages_one]
    rfl
  isInteriorRegular j _ p _ _ := by
    change (plaqDev (1 : GField G _) p : ℝ) ≤ ε
    rw [plaqDev_one]
    simpa using hε
  bondDeviation_le _ _ _ _ _ := by
    rw [bondDeviation_self]
    exact zero_le

/-- **The constraint field of `𝐇₁` is at most the distance of the label data from the averages**
(Core, `eq:third-constraint`, `lem:landau-constraint`(ii)): there is `c > 0`, depending on `G` and
`L` only, with the following property.  If in every component `X ∈ 𝒳` whose set `X^{∼-1}` contains
the ends of a bond `c'` of the layers the data of the label are regular with the constant `c` and
within `α ≤ c` of the averages of `U₂` (`Label.IsNearAverages`), then the constraint field at `c'`
lies in `𝔤ᶜ`, and `a_j‖𝔟₁(c')‖ ≤ 480 L α`. -/
theorem exists_thirdFieldRows_le [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {eW : ℕ}
      {hw : eW ≤ C.eM} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {V₀ : ComplexData N C.toScales} {U₂ : Config N C.size} {α : ℝ}, 0 ≤ α → α ≤ c →
      ∀ c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom,
      (∀ X ∈ 𝒳, (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈
        C.bondsWithin c'.scale c'.2.1 (ℓ.componentInterior X) →
          ∃ V W : Data G C.toScales, ℓ.IsNearAverages X V₀ U₂ V W c α) →
      ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c' ∈ G.lieC ∧
        c'.ac * ‖ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c'‖ ≤ 480 * L * α := by
  classical
  obtain ⟨c, hc, H⟩ := DomainSeq.exists_principalConstraintField_toLayer_le G L
  refine ⟨c, hc, ?_⟩
  intro C hCL n ℓ eW hw 𝒳 V₀ U₂ α hα hαc c' hnear
  unfold thirdFieldRows DomainSeq.cutRows
  split_ifs with hmem
  swap
  · exact ⟨(G.lieCSubmodule G.lieInput_of_compactSpace).zero_mem, by
      rw [norm_zero, mul_zero]; positivity⟩
  obtain ⟨X, hX, hcX⟩ := mem_biUnion.1 hmem
  obtain ⟨V, W, h⟩ := hnear X hX hcX
  have hin : c'.scale ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self)
    ((ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite c')
  have hXu : (C.cells c'.scale c'.2.1).IsUnion (ℓ.componentInterior X) :=
    (isUnion_cells_componentInterior X 1).of_dvd
      (Scales.cells_side_dvd_cells c'.2.1 ℓ.ord_le hin)
  rw [ComplexData.principalConstraintField_toLayer_congr hXu hcX
    (fun i hi _ b hb hbX ↦ h.data_eq i hi b hb hbX)
    (fun i hi _ b hb hbX ↦ h.averages_eq i hi b hb hbX)]
  have key := H (D := ℓ.toDomainSeq.reblock eW hw) hCL (by
      rw [DomainSeq.reblock_mul_pow C.toScales hw]
      have h₁ := C.eM₂_add_two_le
      have h₂ := Nat.pow_le_pow_right C.L_pos (show 1 ≤ C.eM by omega)
      rw [pow_one] at h₂
      omega) hα hαc h.isInteriorRegular c' hXu
    hcX fun i hi _ b hb hbX ↦ h.bondDeviation_le i hi b hb hbX
  exact ⟨G.lie_subset_lieC key.1, key.2⟩

end Label

end CoreLean.WilsonLoop
