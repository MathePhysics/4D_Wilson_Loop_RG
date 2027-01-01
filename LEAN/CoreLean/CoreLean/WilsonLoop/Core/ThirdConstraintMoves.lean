module

public import CoreLean.WilsonLoop.Core.ChainLabelField
public import CoreLean.WilsonLoop.Core.PrincipalConstraintClose
public import CoreLean.WilsonLoop.Core.PrincipalConstraintMoveFamily

/-!
# The constraint field of the third field at complex pairs

The constraint field `𝖻(𝖵^{(0)}[𝐔], 𝖵^{(0)}_{c₂})` of the third field `𝐇₁` compares, on the bonds with both ends in a set `X^{∼-1}`, the data of the label with the averages of the configuration of the pair of `def:chain-fields`. At a complex pair both are moves of data with values in `G` which
are regular inside the layers, the data of the component at the centre. So the constraint field lies in `𝔤ᶜ`, is at most a multiple of the distance `α` of the two, and is holomorphic along a family (Core, `eq:third-constraint`).

## Main definitions

* `Label.IsNearMoves`: in a region the data of the label and the averages of a configuration are moves of regular data, and within `α` of each other.

## Main statements

* `Label.exists_thirdFieldRows_le_of_moves`: **the constraint field of `𝐇₁` lies in `𝔤ᶜ` and is at most `Kα`** in the units of its layer.
* `Label.exists_analyticAt_thirdFieldRows_of_moves`: **it is holomorphic along a family**.

## References

* Core, `eq:chain-fields`, `eq:third-constraint`, `lem:boundary-field-third`, `lem:landau-constraint`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open RetainedGauge RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **The data of the label and the averages of a configuration are moves of the same regular data** (Core, the proof of `eq:third-constraint`): on the bonds of the layers of the label with both ends in `Z` the data `V₀` and the averages of `U₂` are moves by at most `c` of data `V` with values in `G`, which are
regular inside the layers on `Z` with the constant `c`, and `V₀` is within `α` of the averages. -/
structure IsNearMoves (ℓ : Label C n) (Z : Finset (Site C.size)) (V₀ : ComplexData N C.toScales) (U₂ : Config N C.size) (V : Data G C.toScales) (c α : ℝ) : Prop where
  isInteriorRegular : V.IsInteriorRegular ℓ.toDomainSeq Z c
  data_move : ∀ i hi, G.IsMoveOn (ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi Z) (V.toComplex i) c (V₀ i)
  averages_move : ∀ i hi, G.IsMoveOn (ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi Z) (V.toComplex i) c (C.complexAverages U₂ i)
  norm_sub_one_le : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi Z, ‖((V₀ i b.1 b.2 * (C.complexAverages U₂ i b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ α

omit [CompactSpace G.carrier] in
/-- The constraint field at a bond of the layers reads the data on bonds of the layers in the blocks of its ends, and the blocks of its ends outside the domain lie in the layer below. -/
private theorem uses_mem_bondCells {ℓ : Label C n} {eW : ℕ} {hw : eW ≤ C.eM} (c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom) :
    (∀ b : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom, criticalRegularConstraintUses (ℓ.toDomainSeq.reblock eW hw).toSeqDom c' b →
      (b.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite b) ∈ ℓ.toDomainSeq.layerBonds b.scale b.2.1 ∩ C.bondsWithin b.scale b.2.1 (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c'))) ∧
    (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ C.bondsWithin c'.scale c'.2.1 (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')) ∧ 2 * C.L ≤ 27 * C.L ^ (C.eM - eW) * C.L ^ eW := by
  have hc : (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ C.bondsWithin c'.scale c'.2.1 (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')) :=
    Scales.mem_bondsWithin.2 ⟨C.centre_mem_bondCells_left c'.2.1 _, C.centre_mem_bondCells_right c'.2.1 _⟩
  refine ⟨fun b hb ↦ mem_inter.2 ⟨(ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite b, (DomainSeq.mem_bondsWithin_of_uses (C.isUnion_bondCells c'.2.1 _) hc hb).2⟩, hc, ?_⟩
  have h₁ := C.eM₂_add_two_le
  have h₂ := Nat.pow_le_pow_right C.L_pos (show 1 ≤ C.eM by omega)
  rw [pow_one] at h₂
  have h₃ : 27 * C.L ^ (C.eM - eW) * C.L ^ eW = 27 * C.L ^ C.eM := DomainSeq.reblock_mul_pow C.toScales hw 27
  rw [h₃]
  omega

/-- **The constraint field of `𝐇₁` at a complex pair** (Core, `eq:third-constraint`, `lem:landau-constraint`(ii)): there are `c > 0` and `K ≥ 1`, depending on `G` and `L` only, with the following property. If, for a bond `c'` of the layers with both ends in a set `X^{∼-1}`, `X ∈ 𝒳`, the
data of the label and the averages of `U₂` are in the blocks of the ends moves of regular data by at most `c` and within `α ≤ c` of each other, then the constraint field at `c'` lies in `𝔤ᶜ`, and `a_j‖𝔟₁(c')‖ ≤ Kα`. -/
theorem exists_thirdFieldRows_le_of_moves [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {eW : ℕ} {hw : eW ≤ C.eM} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {V₀ : ComplexData N C.toScales} {U₂ : Config N C.size} {α : ℝ}, 0 ≤ α → α ≤ c →
      ∀ c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom,
      (∀ X ∈ 𝒳, (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ C.bondsWithin c'.scale c'.2.1 (ℓ.componentInterior X) → ∃ V : Data G C.toScales, ℓ.IsNearMoves (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')) V₀ U₂ V c α) →
      ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c' ∈ G.lieC ∧ c'.ac * ‖ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c'‖ ≤ K * α := by
  classical
  obtain ⟨c, hc, K, hK, H⟩ := exists_principalConstraintField_le_of_near_moves G L
  refine ⟨c, hc, K, hK, ?_⟩
  intro C hCL n ℓ eW hw 𝒳 V₀ U₂ α hα hαc c' hnear
  unfold thirdFieldRows DomainSeq.cutRows
  split_ifs with hmem
  swap
  · exact ⟨(G.lieCSubmodule G.lieInput_of_compactSpace).zero_mem, by rw [norm_zero, mul_zero]; positivity⟩
  obtain ⟨X, hX, hcX⟩ := mem_biUnion.1 hmem
  obtain ⟨V, h⟩ := hnear X hX hcX
  obtain ⟨huse, hcZ, hRM⟩ := uses_mem_bondCells c'
  refine H (ℓ.toDomainSeq.reblock eW hw).toSeqDom hCL (V.toLayer (ℓ.toDomainSeq.reblock eW hw)) (V₀.toLayer (ℓ.toDomainSeq.reblock eW hw)) (ComplexData.toLayer (ℓ.toDomainSeq.reblock eW hw) (C.complexAverages U₂)) c' hα hαc
    (fun b hb ↦ ?_) fun m hm p hp hpΩ ↦ (ℓ.toDomainSeq.reblock eW hw).plaqBoundHS_layerConfig_of_isInteriorRegular hRM h.isInteriorRegular (C.isUnion_bondCells c'.2.1 _) hcZ hm hp hpΩ
  obtain ⟨Y, hY₁, hY₂, hY₃⟩ := h.data_move b.scale b.2.1 _ (huse b hb)
  obtain ⟨Y', hY₁', hY₂', hY₃'⟩ := h.averages_move b.scale b.2.1 _ (huse b hb)
  have h₁ := h.norm_sub_one_le b.scale b.2.1 _ (huse b hb)
  exact ⟨V.toLayer_mem (ℓ.toDomainSeq.reblock eW hw) b, ⟨Y, hY₁, hY₂, hY₃⟩, ⟨Y', hY₁', hY₂', hY₃'⟩, h₁⟩

/-- **The constraint field of `𝐇₁` is holomorphic along a family** (Core, `eq:third-constraint`, `prop:chain-membership`(iii)): there is `c > 0`, depending on `G` and `L` only, such that the constraint field at `c'` is holomorphic at a point `e₀`, if for ends in a set `X^{∼-1}`, `X ∈ 𝒳`, the data of the label and the
averages of `U₂` are in the blocks of the ends holomorphic there and moves of regular data by at most `c`. -/
theorem exists_analyticAt_thirdFieldRows_of_moves [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {eW : ℕ} {hw : eW ≤ C.eM} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V₀ : E → ComplexData N C.toScales} {U₂ : E → Config N C.size} {e₀ : E} {α : ℝ},
      ∀ c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom,
      (∀ X ∈ 𝒳, (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ C.bondsWithin c'.scale c'.2.1 (ℓ.componentInterior X) → (∃ V : Data G C.toScales, ℓ.IsNearMoves (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')) (V₀ e₀) (U₂ e₀) V c α) ∧
        ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')), AnalyticAt ℂ (fun e ↦ (V₀ e i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ ∧ AnalyticAt ℂ (fun e ↦ (C.complexAverages (U₂ e) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀) →
      AnalyticAt ℂ (fun e ↦ ℓ.thirdFieldRows hw 𝒳 (V₀ e) (U₂ e) c') e₀ := by
  classical
  obtain ⟨c, hc, H⟩ := exists_analyticAt_principalConstraintField_of_moves G L
  refine ⟨c, hc, ?_⟩
  intro C hCL n ℓ eW hw 𝒳 E _ _ V₀ U₂ e₀ α c' hnear
  unfold thirdFieldRows DomainSeq.cutRows
  split_ifs with hmem
  swap
  · exact analyticAt_const
  obtain ⟨X, hX, hcX⟩ := mem_biUnion.1 hmem
  obtain ⟨⟨V, h⟩, han⟩ := hnear X hX hcX
  obtain ⟨huse, hcZ, hRM⟩ := uses_mem_bondCells c'
  refine H (ℓ.toDomainSeq.reblock eW hw).toSeqDom hCL (V.toLayer (ℓ.toDomainSeq.reblock eW hw)) (fun e ↦ (V₀ e).toLayer (ℓ.toDomainSeq.reblock eW hw)) (fun e ↦ ComplexData.toLayer (ℓ.toDomainSeq.reblock eW hw) (C.complexAverages (U₂ e))) e₀ c' (ε := c) (δ := c) hc.le le_rfl hc.le le_rfl
    (fun b hb ↦ ?_) fun m hm p hp hpΩ ↦ (ℓ.toDomainSeq.reblock eW hw).plaqBoundHS_layerConfig_of_isInteriorRegular hRM h.isInteriorRegular (C.isUnion_bondCells c'.2.1 _) hcZ hm hp hpΩ
  obtain ⟨Y, -, hY⟩ := h.data_move b.scale b.2.1 _ (huse b hb)
  obtain ⟨Y', -, hY'⟩ := h.averages_move b.scale b.2.1 _ (huse b hb)
  obtain ⟨h₁, h₂⟩ := han b.scale b.2.1 _ (huse b hb)
  exact ⟨V.toLayer_mem (ℓ.toDomainSeq.reblock eW hw) b, ⟨h₁, Y, hY⟩, h₂, Y', hY'⟩

end CoreLean.WilsonLoop.Label

end
