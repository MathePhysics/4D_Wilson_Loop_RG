module

public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.BoxPoincareCrossing
public import CoreLean.WilsonLoop.Core.FreeDataRegion

/-!
# The variations of the box on its free bonds

The integral of Core `prop:box-denominator` runs over the variations `δ` on the free bonds
`Λ_X ∖ G_r`.  Continued by zero, such a variation vanishes on the gauge tree `G_r`, which
contains the bond joining the box to its complement, and off the bonds with an end in the box.
The second assertion of `lem:axial-poincare` then bounds it by its circulations.

## Main statements

* `CoreLean.WilsonLoop.card_bonds_meeting_le`,
  `CoreLean.WilsonLoop.Scales.card_bondsMeeting_le`: at most `8 D` bonds have an end in a set of
  `D` points.
* `CoreLean.WilsonLoop.CubeSystem.IsFreeDataRegion.card_bondsMeeting_le`: the box of a region of
  `prop:free-data` meets at most `8 (100 M)⁴` bonds.
* `CoreLean.WilsonLoop.CubeSystem.IsFreeDataRegion.axial_poincare_box_of_crossing`: the
  second assertion of `lem:axial-poincare` for this box, with `ℓ = 1600 M`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.card_boxFreeBonds_le`: there are at most `5 ℓ⁴` free
  bonds.
* `CoreLean.WilsonLoop.Label.abs_boxGaussianLog_le`: the bound of the constant `c_X` of a component
  of the second class (`Label.boxGaussianLog`): "the modulus of `c_Y` … is at most
  `C_ε (1 + log g_n⁻¹)` times the number of the bonds with an end in its box" (Core, the remark
  after `eq:step-numbers-bound`); `CoreLean.WilsonLoop.Label.IsSmallOld.abs_boxGaussianLog_le`: with
  at most `8 (100 M)⁴` bonds.

## Implementation notes

The gauge of this box is the tree `G_r`, not the gauge of `lem:box-gauges`(iii), in which the
bonds entering the box vanish (`Scales.entry_poincare_of_pointsIn_eq_box`): the crossing bonds
other than the joining bond are free here.

The bound of `c_X` holds with the explicit number `dim 𝔤 + |log σ₀|`, which depends on the group
only; unlike `eq:step-numbers-bound` it does not contain `z(g, ε)`.  It has the hypothesis
`g_n ≤ 1`.  The Core has it from "`γ` small"; nothing else in the statement gives it, since neither
the parameter `ε` nor the radii of the chart enter.

## References

* Core, `prop:box-denominator` ("The exponent"), `lem:axial-poincare`, `prop:free-data`,
  `def:box-background`(ii), `eq:step-numbers-bound`, `eq:box-density`, `lem:reduced-regions`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-- At most eight positive bonds have an end in `Q` for each site of `Q`. -/
theorem card_bonds_meeting_le {m : ℕ} [NeZero m] (Q : Finset (Site m)) :
    #{b : Fin 4 × Site m | b.2 ∈ Q ∨ b.2 + unit m b.1 ∈ Q} ≤ 8 * #Q := by
  classical
  have hsub : ({b : Fin 4 × Site m | b.2 ∈ Q ∨ b.2 + unit m b.1 ∈ Q} : Finset _) ⊆
      (univ ×ˢ Q) ∪ (univ ×ˢ Q).image fun b ↦ (b.1, b.2 - unit m b.1) := fun b hb ↦
    mem_union.2 <| (mem_filter.1 hb).2.imp (fun h ↦ mem_product.2 ⟨mem_univ _, h⟩) fun h ↦
      mem_image.2 ⟨(b.1, b.2 + unit m b.1), mem_product.2 ⟨mem_univ _, h⟩,
        Prod.ext rfl (add_sub_cancel_right _ _)⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ #((univ : Finset (Fin 4)) ×ˢ Q) + #((univ : Finset (Fin 4)) ×ˢ Q) :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    _ = 8 * #Q := by rw [card_product, card_univ, Fintype.card_fin]; ring

/-- A set meets at most eight positive bonds of `T^{(n)}` for each of its points of `T^{(n)}`. -/
theorem Scales.card_bondsMeeting_le {S : Scales} {n : ℕ} (hn : n ≤ S.k)
    (Λ : Finset (Site S.size)) :
    #(S.bondsMeeting n hn Λ) ≤ 8 * #((S.cells n hn).pointsIn Λ) := by
  set Q : Finset (Site (S.cellNum n)) := (S.cells n hn).pointsIn Λ
  refine (card_le_card fun b hb ↦ ?_).trans (card_bonds_meeting_le Q)
  exact mem_filter.2 ⟨mem_univ _, (Scales.mem_bondsMeeting.1 hb).imp
    CubeGrid.mem_pointsIn.2 CubeGrid.mem_pointsIn.2⟩

namespace CubeSystem.IsFreeDataRegion

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}

/-- The box of a region of `prop:free-data` (Core) has at most `(100 M)⁴` points of `T^{(n)}`. -/
theorem card_pointsIn_le (h : C.IsFreeDataRegion n hn Z Λ) :
    #((C.cells n hn).pointsIn Λ) ≤ (100 * C.M) ^ 4 := by
  obtain ⟨x₀, ℓv, -, hℓ, hbox⟩ := h.exists_pointsIn_eq_box_le
  rw [hbox]
  exact (Cubes.card_box_le _ _).trans <|
    (prod_le_pow_card _ _ _ fun μ _ ↦ hℓ μ).trans_eq (by simp)

/-- The box of a region of `prop:free-data` (Core) meets at most `8 (100 M)⁴` bonds of
`T^{(n)}`. -/
theorem card_bondsMeeting_le (h : C.IsFreeDataRegion n hn Z Λ) :
    #(C.bondsMeeting n hn Λ) ≤ 8 * (100 * C.M) ^ 4 :=
  (Scales.card_bondsMeeting_le hn Λ).trans (Nat.mul_le_mul_left _ h.card_pointsIn_le)

/-- **The second assertion of `lem:axial-poincare` for the box of a region of `prop:free-data`**
(Core, `prop:box-denominator`, with `ℓ = 1600 M`): a form which vanishes off the bonds of
`T^{(n)}` with an end in the box and on the gauge tree of the box is bounded by its circulations
at the plaquettes with a corner in the box. -/
theorem axial_poincare_box_of_crossing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h : C.IsFreeDataRegion n hn Z Λ) (r : LatticeSymm (C.cellNum n))
    {B : Fin 4 × Site (C.cellNum n) → E} (hsupp : ∀ b, B b ≠ 0 → b ∈ C.bondsMeeting n hn Λ)
    (htree : ∀ b ∈ gaugeTree r ((C.cells n hn).pointsIn Λ), B b = 0) :
    ∑ b, ‖B b‖ ^ 2 ≤ 4 * (1600 * C.M : ℝ) ^ 5 *
      curvatureEnergyOn B {p ∈ plaquettesIn univ |
        ¬Disjoint (plaqCorners (n := (C.cells n hn).num) p.1 p.2.1 p.2.2)
          ((C.cells n hn).pointsIn Λ)} := by
  obtain ⟨x₀, ℓv, hm, hℓ, hbox⟩ := h.exists_pointsIn_eq_box_le
  have hB (b) (hb : B b ≠ 0) :
      b.2 ∈ Cubes.box x₀ ℓv ∨ b.2 + unit _ b.1 ∈ Cubes.box x₀ ℓv := by
    rw [← hbox]
    exact (Scales.mem_bondsMeeting.1 (hsupp b hb)).imp CubeGrid.mem_pointsIn.2
      CubeGrid.mem_pointsIn.2
  rw [hbox] at htree ⊢
  exact_mod_cast WilsonLoop.axial_poincare_box_of_crossing (ℓ := 1600 * C.M) r hm
    (fun i ↦ (hℓ i).trans (by omega)) hB htree

end CubeSystem.IsFreeDataRegion

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **`N_𝖡 ≤ 5 ℓ⁴`** (Core, `prop:box-denominator`, "The exponent", with `ℓ = 1600 M`): the number
of the free bonds of the box. -/
theorem card_boxFreeBonds_le (hX : ℓ.IsSmallOld P.toOperationParams X)
    (R : SignedPerm (Fin 4)) : #(ℓ.boxFreeBonds P X R) ≤ 5 * (1600 * C.M) ^ 4 := by
  refine (card_le_card sdiff_subset).trans (hX.isFreeDataRegion.card_bondsMeeting_le.trans ?_)
  rw [mul_pow, mul_pow]
  omega

end Label.IsSmallOld

namespace Label

/-! ### The constant of a component of the second class -/

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The bound of the constant `c_Y`** (Core, the remark after `eq:step-numbers-bound`): for
`0 < g_n ≤ 1` the modulus of `c_Y = #(Λ_Y ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀)` is at most
`C (1 + log g_n⁻¹)` times the number of the bonds with an end in the box `Λ_Y`, with
`C = dim 𝔤 + |log σ₀|`.  The hypothesis `g_n ≤ 1` is a real one: the Core has it from "`γ` small",
and nothing else in the statement gives it. -/
theorem abs_boxGaussianLog_le (hG : G.LieInput) {𝔫 : StageNumbers C G} (hg : 0 < 𝔫.g n)
    (hg₁ : 𝔫.g n ≤ 1) (R : SignedPerm (Fin 4)) :
    |ℓ.boxGaussianLog P Y 𝔫 R hG| ≤
      (Module.finrank ℝ (LieSpace hG) + |Real.log (haarDensityZero hG)|) *
        (1 + Real.log (𝔫.g n)⁻¹) * #(ℓ.treatedBoxBonds P Y) := by
  have h := abs_haarBondConstant_le hG hg hg₁
  rw [boxGaussianLog, abs_neg, abs_mul, Nat.abs_cast, mul_comm]
  exact mul_le_mul h (Nat.cast_le.2 (card_le_card sdiff_subset)) (Nat.cast_nonneg _)
    ((abs_nonneg _).trans h)

/-- **The bound of the constant `c_Y` of a small and old component** (Core, `lem:reduced-regions`
(ii) and the remark after `eq:step-numbers-bound`): at most `8 (100 M)⁴` bonds have an end in the
box. -/
theorem IsSmallOld.abs_boxGaussianLog_le (hY : ℓ.IsSmallOld P.toOperationParams Y)
    (hG : G.LieInput) {𝔫 : StageNumbers C G} (hg : 0 < 𝔫.g n) (hg₁ : 𝔫.g n ≤ 1)
    (R : SignedPerm (Fin 4)) :
    |ℓ.boxGaussianLog P Y 𝔫 R hG| ≤
      (Module.finrank ℝ (LieSpace hG) + |Real.log (haarDensityZero hG)|) *
        (1 + Real.log (𝔫.g n)⁻¹) * (8 * (100 * C.M) ^ 4) := by
  have hlog : 0 ≤ Real.log (𝔫.g n)⁻¹ := Real.log_nonneg ((one_le_inv₀ hg).2 hg₁)
  refine (Label.abs_boxGaussianLog_le hG hg hg₁ R).trans ?_
  gcongr
  exact_mod_cast hY.isFreeDataRegion.card_bondsMeeting_le

end Label

end CoreLean.WilsonLoop
