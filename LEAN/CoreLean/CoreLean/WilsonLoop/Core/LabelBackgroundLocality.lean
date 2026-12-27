module

public import CoreLean.WilsonLoop.Core.LabelBackground
public import CoreLean.WilsonLoop.Core.RegularDataLayers
public import CoreLean.WilsonLoop.Core.SupportPlusNeighbourhood

/-!
# The background of a label reads the data on the bonds of its layers

The background of a label at data (`Label.background`, Core `def:density`(i)) is the minimal
configuration on `W⁺` of the sequence of the label for the data; the constraints `𝔙_{W⁺}` and the
regularity on `W⁺` read the data on the bonds of the layers with both ends in `W⁺` only
(`Data.EqOnLayers.axialMinimiser_eq`).  The background on the torus (`Label.backgroundField`)
continues it off `W⁺` by the datum `V₀`, which off `W⁺` is the datum of the layer `0`: a bond with
an end in `Ω₁` lies in `W⁺` (`Label.containsΩOneBonds_supportPlus`).  So data which agree on the
bonds of all the layers of a label have the same background.

## Main statements

* `Label.hasCollar_supportPlus`, `Label.containsLayerBlocks_supportPlus`: `W⁺` has the collar of
  `def:support` for the sequence of its label, and contains the blocks of the bonds of the layers.
* `DomainSeq.HasCollar.mem_bondsWithin`: the bonds of the layers of positive order lie in a set with
  the collar.
* `DomainSeq.mem_layerBonds_zero_cast_iff`: the bonds of the layer `0` as bonds of the fine
  lattice are those with no end in `Ω₁`.
* `Data.EqOnLayers.background_apply_eq`: data which agree on the bonds of the layers in `W` have
  the same datum `V₀` at the bonds of `W` with no end in `Ω₁`.
* `Data.EqOnLayers.eqOnProblem_of_univ`: data which agree on the bonds of all the layers agree
  where the variational problem on a set `W` containing the bonds with an end in `Ω₁` reads them.
* `Label.background_congr`, `Label.backgroundField_congr`,
  `Label.backgroundField_congr_of_univ`: the background of a label reads the data there only.

## References

* Core, `def:density`(i), `thm:minimiser`, `def:regular-fields`(ii), `def:support`(ii), the remark
  after `def:support`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The layer `0` -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- The bonds of the layer `0` as bonds of the fine lattice: those with no end in `Ω₁`. -/
theorem mem_layerBonds_zero_cast_iff {μ : Fin 4} {x : Site S.size} :
    (μ, x.cast S.cellNum_zero.symm) ∈ D.layerBonds 0 (Nat.zero_le _) ↔
      x ∉ D.Ω 1 ∧ x + unit _ μ ∉ D.Ω 1 :=
  (mem_layerBonds_zero D).trans
    (and_congr (iff_of_eq (congrArg (· ∉ D.Ω 1) (S.centre_cells_zero_cast x)))
      (iff_of_eq (congrArg (· ∉ D.Ω 1) (S.centre_cells_zero_cast_add_unit x μ))))

/-- **The bonds of the layers of positive order lie in a set with the collar** (Core, the remark
after `def:support`), for a sequence with `2L ≤ RM`: both ends of a bond of `Γ_i`, `i ≥ 1`, lie in
its blocks (`HasCollar.bondCells_subset`).  So a bond of a layer with an end outside the set is a
bond of `T^{(0)}`. -/
theorem HasCollar.mem_bondsWithin {W : Finset (Site S.size)} (hW : D.HasCollar W)
    (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ} {hi : i ≤ S.k} (hi0 : 1 ≤ i)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi) : b ∈ S.bondsWithin i hi W :=
  have h := hW.bondCells_subset hRM hi hi0 le_rfl
    (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)
  Scales.mem_bondsWithin.2
    ⟨h (S.centre_mem_bondCells_left hi b), h (S.centre_mem_bondCells_right hi b)⟩

end DomainSeq

/-! ### The collar of `W⁺` -/

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- **`W⁺` has the collar of `def:support`** for the sequence of its label (Core, `def:density`(i),
`def:support`(ii)): the sites within the distance `2 a₁` of `Ω₁` lie in `W⁺ = Ω₁^{∼2}`
(`mem_supportPlus_of_dinf_le`, `2 L ≤ 2 M`); at the order `0`, `W⁺` is the torus. -/
theorem hasCollar_supportPlus (ℓ : Label C n) : ℓ.toDomainSeq.HasCollar ℓ.supportPlus := by
  intro x y hy hxy
  rcases Nat.eq_zero_or_pos n with h0 | h1
  · rw [ℓ.supportPlus_of_ord_eq_zero h0]
    exact mem_univ x
  refine ℓ.mem_supportPlus_of_dinf_le (ℓ.Ω_one_subset_support h1 hy) (hxy.trans ?_)
  have h2 : C.L ^ 1 ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
  have h3 : 2 ≤ C.L := C.one_lt_L
  nlinarith

/-- **`W⁺` contains the blocks of the bonds of the layers** of the sequence of its label
(`DomainSeq.HasCollar.containsLayerBlocks`): the hypothesis `ContainsLayerBlocks` of
`Label.background_eq_axialMinimiser` holds for every label. -/
theorem containsLayerBlocks_supportPlus (ℓ : Label C n) :
    ℓ.toDomainSeq.ContainsLayerBlocks ℓ.supportPlus :=
  ℓ.hasCollar_supportPlus.containsLayerBlocks C.two_mul_L_le_mul_pow_eM

end Label

/-! ### The datum `V₀` -/

namespace Data.EqOnLayers

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V V' : Data G S}

/-- **Data which agree on the bonds of the layers in `W` have the same datum `V₀` at the bonds of
`W` with no end in `Ω₁`**: these are bonds of the layer `0` with both ends in `W`. -/
theorem background_apply_eq (h : V.EqOnLayers D W V') {b : Fin 4 × Site S.size}
    (hb : b ∈ bondsIn W) (hΩ : b.2 ∉ D.Ω 1 ∧ b.2 + unit _ b.1 ∉ D.Ω 1) :
    V.background b.1 b.2 = V'.background b.1 b.2 := by
  rw [mem_bondsIn] at hb
  rw [Data.background_apply, Data.background_apply]
  exact h.layer 0 (Nat.zero_le _) (b.1, b.2.cast S.cellNum_zero.symm)
    (DomainSeq.mem_layerBonds_zero_cast_iff.2 hΩ)
    ((congrArg (· ∈ W) (S.centre_cells_zero_cast b.2)).mpr hb.1)
    ((congrArg (· ∈ W) (S.centre_cells_zero_cast_add_unit b.2 b.1)).mpr hb.2)

/-- **Data which agree on the bonds of all the layers agree where the variational problem on `W`
reads them** (`Data.EqOnProblem`), if `W` contains the bonds with an end in `Ω₁`: off the bonds of
`W` the datum `V₀` is that of the layer `0`. -/
theorem eqOnProblem_of_univ (h : V.EqOnLayers D univ V') (hW : D.ContainsΩOneBonds W) :
    V.EqOnProblem D W V' :=
  ⟨h.of_univ W, fun b hb ↦ h.background_apply_eq (mem_bondsIn.2 ⟨mem_univ _, mem_univ _⟩)
    (not_or.1 (mt (hW b) hb))⟩

end Data.EqOnLayers

/-! ### The background of a label -/

namespace Label

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) {V V' : Data G C.toScales}

/-- **The background of a label on `W⁺` reads the data on the bonds of the layers in `W⁺` only**
(Core, `def:density`(i), `thm:minimiser`, `def:regular-fields`(ii)): at the orders `n ≥ 1`, the
constraints and the regularity of the problem on `W⁺` read them only, `W⁺` having the collar of
`def:support` (`Data.EqOnLayers.axialMinimiser_eq`); at the order `0`, `Ω₁ = ∅` and the background
is the datum `V₀`, that of the layer `0`. -/
theorem background_congr (h : V.EqOnLayers ℓ.toDomainSeq ℓ.supportPlus V') :
    ℓ.background P 𝔱 V = ℓ.background P 𝔱 V' := by
  rcases eq_or_ne n 0 with hn | hn
  · rw [background_of_ord_eq_zero P 𝔱 hn, background_of_ord_eq_zero P 𝔱 hn]
    funext b
    have hΩ : ℓ.toDomainSeq.Ω 1 = ∅ := ℓ.Ω_of_lt 1 (by omega)
    exact h.background_apply_eq b.2 (by simp [hΩ])
  · rw [background_of_ord_ne_zero P 𝔱 hn, background_of_ord_ne_zero P 𝔱 hn]
    exact measurableOrConst_apply_congr
      (h.axialMinimiser_eq C.two_mul_L_le_mul_pow_eM ℓ.hasCollar_supportPlus P.hG 𝔱 _ _)

/-- **The background of a label on the torus reads the data where the problem on `W⁺` reads them
only** (Core, `def:density`(i)): on the bonds of the layers in `W⁺`, and the datum `V₀` off the
bonds of `W⁺`, by which the background is continued. -/
theorem backgroundField_congr (h : V.EqOnProblem ℓ.toDomainSeq ℓ.supportPlus V') :
    ℓ.backgroundField P 𝔱 V = ℓ.backgroundField P 𝔱 V' := by
  rw [backgroundField, backgroundField, background_congr P 𝔱 h.toEqOnLayers]
  exact SupportField.extend_congr_background h.background _

/-- **Data which agree on the bonds of all the layers of a label have the same background on the
torus** (Core, `def:density`(i)): off `W⁺` the datum `V₀` is that of the layer `0`, a bond with an
end in `Ω₁` lying in `W⁺` (`Label.containsΩOneBonds_supportPlus`). -/
theorem backgroundField_congr_of_univ (h : V.EqOnLayers ℓ.toDomainSeq univ V') :
    ℓ.backgroundField P 𝔱 V = ℓ.backgroundField P 𝔱 V' :=
  backgroundField_congr P 𝔱 (h.eqOnProblem_of_univ ℓ.containsΩOneBonds_supportPlus)

end Label

end WilsonLoop

end CoreLean
