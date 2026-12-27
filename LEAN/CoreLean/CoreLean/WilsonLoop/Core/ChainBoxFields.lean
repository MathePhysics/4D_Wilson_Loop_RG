module

public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground

/-!
# The fields of the boxes of the chain are near each other

In the last layer the data `𝖵^c` and `𝖵^Λ` of two members of the chain (`def:chain-members` of the
Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) are given anew on the bonds of `T^{(n)}` with an
end in a box `Λ_X`: `𝖵^c` is the reference field `V₀` of `def:box-fluctuation`(i) there, and `𝖵^Λ`
the background `V^r_Λ` of the box.  The proof of `prop:chain-regular` uses that the first is the
second up to a factor near `1`, and that the second is near `1` inside the boxes.  This file states
both bounds for arbitrary fields, and derives them from `prop:box-pair`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsNearBoxFields`: the two bounds, with one number `δ`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.isNearBoxFields_of_boxPairProperty`: if every treated
  component has the property of `prop:box-pair` with the bound `ϑ`, they hold with `δ = 2ϑ`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxPairConstants.boxPairProperty_of_mem_extensions`:
  that property, for a gauge field with an extension into the box whose plaquettes are small.

## Implementation notes

`V₀` is the transform `u₀(x) V^r_Λ(b) u₀(y)⁻¹` of `V^r_Λ` (`def:box-pair`(iv)), with `u₀` within `ϑ`
of `1` at all sites.  As `V^r_Λ` and `V₀` are unitary,
`V₀ - V^r_Λ = (u₀(x) - 1)V^r_Λ - V₀(u₀(y) - 1)` has a norm of at most `2ϑ`, on the bonds which cross
the boundary of a box as well.  In the application `ϑ` is the bound `C₂₄ M⁷ ε` of
`prop:box-pair`.

## References

* Core, `prop:chain-regular` (its proof, "The four sets of data" and "The fields"),
  `def:chain-members`, `def:box-fluctuation`(i), `def:box-pair`, `prop:box-pair`,
  `prop:box-background`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The fields of the boxes are near each other** (Core, the proof of `prop:chain-regular`), for
data `W₀` whose layer `n` is the reference field `V₀` of the boxes, a field `VΛ` of `T^{(n)}`, which
is the background `V^r_Λ`, and a number `δ`. -/
structure IsNearBoxFields (ℓ : Label C n) (P : OperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (W₀ : Data G C.toScales)
    (VΛ : GField G (C.cellNum n)) (δ : ℝ) : Prop where
  /-- `‖V^r_Λ(b) - 1‖ ≤ δ` on the bonds of `T^{(n)}` with both ends in `Λ_𝒳`. -/
  norm_background_sub_one_le : ∀ b ∈ C.bondsWithin n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳),
    ‖((VΛ b.1 b.2 : GLN) : Mat) - 1‖ ≤ δ
  /-- `‖V₀(b) V^r_Λ(b)⁻¹ - 1‖ ≤ δ` on the bonds of `T^{(n)}` with an end in `Λ_𝒳`. -/
  bondDeviation_reference_le : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳),
    bondDeviation (W₀ n) VΛ b ≤ ENNReal.ofReal δ

/-- The bounds of the fields of the boxes hold with every larger number. -/
theorem IsNearBoxFields.mono {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)} {δ δ' : ℝ}
    (h : ℓ.IsNearBoxFields P 𝒳 W₀ VΛ δ) (hδ : δ ≤ δ') : ℓ.IsNearBoxFields P 𝒳 W₀ VΛ δ' where
  norm_background_sub_one_le b hb := (h.norm_background_sub_one_le b hb).trans hδ
  bondDeviation_reference_le b hb :=
    (h.bondDeviation_reference_le b hb).trans (ENNReal.ofReal_le_ofReal hδ)

/-- **A bond of `T^{(i)}`, `i ≤ n`, with both ends in `Λ_𝒳` has both ends in one box**: a bond with
an end in `Λ_X` lies in `X`, and distinct components are disjoint. -/
theorem AreSmallOld.exists_mem_bondsWithin_treatedBox {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {i : ℕ} {hi : i ≤ C.k}
    (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi (ℓ.treatedBoxRegion P 𝒳)) :
    ∃ X ∈ 𝒳, b ∈ C.bondsWithin i hi (ℓ.treatedBox P X) := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  obtain ⟨X, hX, hx⟩ := mem_treatedBoxRegion.1 h₁
  obtain ⟨Y, hY, hy⟩ := mem_treatedBoxRegion.1 h₂
  have hyX := (Scales.mem_bondsWithin.1 ((h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin hi hin
    (Scales.mem_bondsMeeting.2 (Or.inl hx)))).2
  obtain rfl : X = Y := by
    by_contra hXY
    exact disjoint_left.1 ((h𝒳 X hX).disjoint_unionSites (h𝒳 Y hY) hXY) hyX
      ((h𝒳 Y hY).treatedBox_subset_unionSites hy)
  exact ⟨X, hX, Scales.mem_bondsWithin.2 ⟨hx, hy⟩⟩

variable [CompactSpace G.carrier] [NeZero N]

/-- **The fields of the boxes at a pair are near each other** (Core, `prop:box-pair` in the proof of
`prop:chain-regular`): let every component `X` of `𝒳` have the property of `prop:box-pair` with the
bound `ϑ`, for its isometry `R X`, at its centre `z X` and one configuration `Vn` of `T^{(n)}`, and
let `VΛ` and the layer `n` of `W₀` be the background and the reference field of the box at the pair,
on the bonds of `T^{(n)}` with an end in `Λ_X`.  Then the bounds of `Label.IsNearBoxFields` hold
with `2ϑ`. -/
theorem AreSmallOld.isNearBoxFields_of_boxPairProperty {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G} {s ϑ : ℝ}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vn : Config N (C.cellNum n)}
    {W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)}
    (h : ∀ X (hX : X ∈ 𝒳), (h𝒳 X hX).BoxPairProperty hL 𝔫 (R X) s (z X) Vn ϑ)
    (hVΛ : ∀ X ∈ 𝒳, ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X),
      (VΛ b.1 b.2 : GLN) = ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) Vn b.1 b.2)
    (hW₀ : ∀ X ∈ 𝒳, ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X),
      (W₀ n b.1 b.2 : GLN) = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vn n b.1 b.2) :
    ℓ.IsNearBoxFields P.toOperationParams 𝒳 W₀ VΛ (2 * ϑ) where
  norm_background_sub_one_le b hb := by
    obtain ⟨X, hX, hbX⟩ := h𝒳.exists_mem_bondsWithin_treatedBox le_rfl hb
    have hbd := (h X hX).norm_background_sub_one_le b hbX
    rw [hVΛ X hX b (Scales.bondsWithin_subset_bondsMeeting _ hbX)]
    linarith [(norm_nonneg _).trans hbd]
  bondDeviation_reference_le b hb := by
    rw [treatedBoxRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb
    obtain ⟨X, hX, hbX⟩ := hb
    set g := 𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm (R X)) (z X) Vn with hg
    have h₁ : ‖(g b.2 : Mat) - 1‖ ≤ ϑ := (h X hX).norm_gauge_sub_one_le _
    have h₂ : ‖(g (b.2 + unit _ b.1) : Mat) - 1‖ ≤ ϑ := (h X hX).norm_gauge_sub_one_le _
    have hW : (W₀ n b.1 b.2 : GLN) = g b.2 * (VΛ b.1 b.2 : GLN) * (g (b.2 + unit _ b.1))⁻¹ := by
      rw [hW₀ X hX b hbX, hVΛ X hX b hbX]
      simp only [boxPairReferenceAt, CubeTestParams.boxPairReference, Function.update_self]
      rfl
    have hW' : ((W₀ n b.1 b.2 : GLN) : Mat) * (g (b.2 + unit _ b.1) : Mat) =
        (g b.2 : Mat) * ((VΛ b.1 b.2 : GLN) : Mat) := by
      rw [← Units.val_mul, ← Units.val_mul, hW, inv_mul_cancel_right]
    rw [bondDeviation_le_ofReal_iff_norm_sub_le (by linarith [(norm_nonneg _).trans h₁])]
    have key : ((W₀ n b.1 b.2 : GLN) : Mat) - ((VΛ b.1 b.2 : GLN) : Mat) =
        ((g b.2 : Mat) - 1) * ((VΛ b.1 b.2 : GLN) : Mat) -
          ((W₀ n b.1 b.2 : GLN) : Mat) * ((g (b.2 + unit _ b.1) : Mat) - 1) := by
      rw [sub_mul, mul_sub, hW']
      noncomm_ring
    rw [key]
    refine (norm_sub_le _ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ (G.unitary _ (VΛ b.1 b.2).2),
      CStarRing.norm_mem_unitary_mul _ (G.unitary _ (W₀ n b.1 b.2).2)]
    linarith

end Label

/-- **`prop:box-pair` at a gauge field which is given off the boxes only** (Core, the proof of
`prop:chain-regular`; `prop:box-background`(i)): let `Ve` be a field with the values of `V` on the
bonds with no end in `Λ_X`, whose plaquettes in `X` are at most `ε`.  Then the property of
`prop:box-pair` holds at the pair of `V` itself, for the centre of `Ve`.  At the fields of a term
such a `Ve` exists with plaquettes at most `5ε_n`
(`Label.DenominatorHyp.box_background_of_isBoxSmall`). -/
theorem MinimiserConstants.IsBoxPairConstants.boxPairProperty_of_mem_extensions [NeZero N]
    [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}
    (h : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) {C : CubeSystem} (hL : 28 ≤ C.L)
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hM₂ : eMc ≤ C.eM₂)
    {t : RetainedGauge.TransportRule} (ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t)
    {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {ε : ℝ} (hε : 0 < ε)
    (h16 : (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀) (h5 : (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀)
    (h7 : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄) {V Ve : GField G (C.cellNum n)}
    (hVe : Ve ∈ GField.extensions (ℓ.treatedBoxBonds P X) V)
    (hp : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε Ve) (R : SignedPerm (Fin 4)) :
    hX.BoxPairProperty hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
      (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε Ve) V.toConfig
      (C₂₄ * (C.M : ℝ) ^ 7 * ε) := by
  refine h C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε h16 h5 h7 Ve hp R _ fun b hb ↦ ?_
  obtain ⟨B, hB, hBε, hW⟩ := GaugeGroup.IsMoveOn.self hG hε.le (V := Ve.toConfig) b hb
  refine ⟨B, hB, hBε, .trans ?_ hW⟩
  exact congrArg ((↑) : G.carrier → GLN) (hVe b (Scales.mem_outerBonds.1 hb).2).symm

end CoreLean.WilsonLoop
