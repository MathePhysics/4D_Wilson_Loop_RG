module

public import CoreLean.WilsonLoop.Core.BlockCentre
public import CoreLean.WilsonLoop.Core.BlockRotation
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMapTranslation
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Translation
public import CoreLean.WilsonLoop.Core.StarGammaFactor
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Splitting

/-!
# The plain setting of a step on the `ℓ²` forms of the unit lattice

Supplement `S-prop:current-terms`(b) solves the constraint of a step in the plain setting
`(D, Δ, L Q^{pl}, restriction, D̄)`: the constraint is the plain linear part
`L Q̃ = L Q^{pl}` of the average (Core `def:unit-average`(i)), the residual gauge directions are
the axial ones, the `0`-forms which vanish at the centres of the blocks, and the constraint is
solved by the
parametrisation `C` of Core `def:unit-average`(iii) over the star bonds `𝖻'^*`, a graph over them
with the central bonds `b_0(𝖼')` solved by `L q`.  This file reads these maps on the `𝔤`-valued
`ℓ²` functions of the unit lattice of the data of a step, where the gauge-fixing map
(`unitGaugeFixingMap`) and the map `C` (`lieFormProj`) already live:

* the constraint `B ↦ L Q̃ B` on the `ℓ²` `1`-forms (`UnitFormData.unitConstraintL2`), the
  constraint `unitConstraint` of the functions on `𝖻'`, read on all the bonds;
* the star bonds and the central bonds as extensions by zero (`LieSpace.extendL2` along
  `Subtype.val` and along `b_0`), which split the `1`-forms orthogonally when `𝖻'` is all the
  bonds (`CoordinateSets.isCompl_range_starBonds_unitCentralBond`);
* the axial parametrisation of the gauge parameters, `(y, x) ↦ ω(L y + x)` on the points `x ≠ 0`
  of the blocks, as an extension by zero (`axialExtendL2`).

## Main definitions

* `UnitFormData.unitConstraintL2`: the constraint `L Q̃` on the `ℓ²` `1`-forms of the unit
  lattice, with values in the functions on `𝖼'`.
* `axialPoint`, `axialExtendL2`: the point `L y + x` of a pair `(y, x)`, and the extension by zero
  along it of the functions on the points of the blocks but the centres.

## Main statements

* `UnitFormData.funLeftL2_starBonds_comp_lieFormProj`: **`C` is a graph over the star bonds**,
  `ιᵀ C = 1` (Core `def:unit-average`(iii)).
* `UnitFormData.unitConstraintL2_lieFormProj`: **`L Q̃ C = 0`** in a real setting.
* `UnitFormData.unitConstraintL2_extendL2_unitCentralBond`: **on the central bonds the constraint
  is `L q`**, `L Q̃ k = (L q_c)_c` (`unitConstraint_piInr`).
* `CoordinateSets.isCompl_range_starBonds_unitCentralBond`: the star bonds and the central bonds
  are complementary when `𝖻'` is all the bonds.
* `isCompl_range_axialPoint_range_scaleSite`: for odd `L` the points `L y + x`, `x ≠ 0`, and the
  centres `L y` partition the unit lattice; `funLeftL2_scaleSite_comp_axialExtendL2`: the values of
  the axial parametrisation vanish at the centres.
* `isIntertwiningMap_axialExtendL2`: the axial parametrisation commutes with the translations of
  the block lattice.
* `norm_axialExtendL2`, `axialExtendL2_funLeftL2_axialPoint`: the axial parametrisation is an
  isometry onto the `0`-forms which vanish at the centres.
* `norm_axialExtendL2_unitGaugeFixingMap_covariantDerivative`: **the gauge fixing is `|a|⁻¹` times
  an isometry on the axial slice**, `|A D_a ω| = |a|⁻¹ |ω|` for `ω` vanishing at the centres
  (Supplement `S-prop:current-terms`(b): "the axial slice has the Faddeev–Popov determinant one").

## References

* Core `def:unit-average`, `def:coordinate-setting`, `lem:unit-average-bond`,
  `eq:unit-gauge-fixing`.
* Supplement `S-prop:current-terms` (step (b)).
-/

@[expose] public section

open Finset Function

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup LieSpace BlockPaths LatticePaths RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ}

/-! ### The star bonds and the central bonds -/

namespace CoordinateSets

variable [NeZero (L * m)] {S : CoordinateSets L m}

/-- **The star bonds and the central bonds are complementary** (Core `def:coordinate-setting` and
the remark after it) when `𝖻'` is the set of all the bonds of the unit lattice: a bond is a star
bond iff it is the central bond of no bond of `𝖼'`. -/
theorem isCompl_range_starBonds_unitCentralBond (hf : S.fine = univ) :
    IsCompl (Set.range ((↑) : S.starBonds → Fin 4 × Site (L * m)))
      (Set.range fun c : S.coarse ↦ unitCentralBond L c.1) := by
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall fun b ↦ ?_)⟩
  · rintro _ ⟨b, rfl⟩ ⟨c, hc⟩
    exact (mem_starBonds.1 b.2).2 c.1 c.2 hc
  · by_cases hb : b ∈ S.starBonds
    · exact Or.inl ⟨⟨b, hb⟩, rfl⟩
    · simp only [mem_starBonds, hf, mem_univ, true_and, not_forall, not_not] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      exact Or.inr ⟨⟨c, hc⟩, rfl⟩

end CoordinateSets

/-! ### The constraint on the `ℓ²` forms -/

namespace UnitFormData

variable [NeZero (L * m)] (d : UnitFormData N L m)

/-- **The constraint `B ↦ L Q̃ B` on the `ℓ²` `1`-forms of the unit lattice** (Core
`def:unit-average`(i), [WL] `eq:gaussian-normalisation`): the constraint `unitConstraint` of the
functions on `𝖻'`, applied to the restriction of a `1`-form to `𝖻'` (`LieSpace.funLeftL2`), with
values in the `ℓ²` functions on `𝖼'`.  On the torus, where `𝖻'` and `𝖼'` are all the bonds, it is
`L Q^{pl}` (`unitQ_apply_eq_Qpl`) on all the `1`-forms. -/
def unitConstraintL2 : LieSpace.L2 hG (Fin 4 × Site (L * m)) →ₗ[ℝ] LieSpace.L2 hG d.sets.coarse :=
  (WithLp.linearEquiv 2 ℝ (d.sets.coarse → LieSpace hG)).symm.toLinearMap ∘ₗ
    unitConstraint hG d ∘ₗ (WithLp.linearEquiv 2 ℝ (d.sets.fine → LieSpace hG)).toLinearMap ∘ₗ
      funLeftL2 hG ((↑) : d.sets.fine → Fin 4 × Site (L * m))

variable {hG d}

@[simp]
theorem ofLp_unitConstraintL2_apply (B : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    (d.unitConstraintL2 hG B).ofLp = unitConstraint hG d fun b ↦ B.ofLp b.1 :=
  rfl

/-- **The map `C` read on the bonds of `𝖻'` is `unitProjLie`**: the restriction to `𝖻'` of `C B̃`
(`lieFormProj`) is the function `C B̃` on `𝖻'` (`unitProjLie`). -/
theorem funLeftL2_fine_lieFormProj (x : LieSpace.L2 hG d.sets.starBonds) :
    funLeftL2 hG ((↑) : d.sets.fine → Fin 4 × Site (L * m))
        (lieFormProj hG d.proj d.sets.starBonds x) =
      WithLp.toLp 2 (unitProjLie hG d x.ofLp) :=
  PiLp.ext fun b ↦ by
    rw [ofLp_funLeftL2_apply, lieFormProj_apply, compressForm1L2, LinearMap.comp_apply,
      LinearMap.comp_apply, valForm1L2_extendL2]
    rfl

/-- **`C` is a graph over the star bonds** (Core `def:unit-average`(iii)): the restriction to
`𝖻'^*` of `C B̃` is `B̃`, `ιᵀ C = 1` with `ι` the extension by zero from `𝖻'^*`
(`unitProj_apply_of_forall_ne`). -/
theorem funLeftL2_starBonds_comp_lieFormProj :
    funLeftL2 hG ((↑) : d.sets.starBonds → Fin 4 × Site (L * m)) ∘ₗ
        lieFormProj hG d.proj d.sets.starBonds = LinearMap.id :=
  LinearMap.ext fun x ↦ PiLp.ext fun b ↦ by
    rw [LinearMap.comp_apply, ofLp_funLeftL2_apply, lieFormProj_apply, compressForm1L2,
      LinearMap.comp_apply, LinearMap.comp_apply, valForm1L2_extendL2, ofLp_projForm1L2_apply,
      LinearMap.restrictScalars_apply, UnitFormData.proj, ContinuousLinearMap.coe_coe,
      unitProj_apply_of_forall_ne fun c hc e ↦ (CoordinateSets.mem_starBonds.1 b.2).2 c hc e,
      lieForm_apply_of_mem _ b.2, LieSpace.proj_val, LinearMap.id_apply]

/-- **`L Q̃ C = 0`** in a real setting (Core `def:unit-average`(iii);
`unitConstraint_unitProjLie`): `C` parametrises the kernel of the constraint. -/
theorem unitConstraintL2_lieFormProj [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) (x : LieSpace.L2 hG d.sets.starBonds) :
    d.unitConstraintL2 hG (lieFormProj hG d.proj d.sets.starBonds x) = 0 := by
  rw [unitConstraintL2, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    funLeftL2_fine_lieFormProj]
  change (WithLp.linearEquiv 2 ℝ _).symm (unitConstraint hG d (unitProjLie hG d x.ofLp)) = 0
  rw [unitConstraint_unitProjLie hL hm hV, map_zero]

omit [NeZero (L * m)] in
/-- **The extension by zero from the central bonds, read on `𝖻'`**, is the function with the
values `ν(c)` at the central bonds and `0` on `𝖻'^*` (`ContinuousLinearMap.piInr`). -/
theorem funLeftL2_fine_extendL2_unitCentralBond [NeZero m] (hL : Odd L)
    (ν : LieSpace.L2 hG d.sets.coarse) :
    funLeftL2 hG ((↑) : d.sets.fine → Fin 4 × Site (L * m))
        (extendL2 hG (fun c : d.sets.coarse ↦ unitCentralBond L c.1) ν) =
      WithLp.toLp 2 (ContinuousLinearMap.piInr (d.sets.bondEquiv hL) ℝ (LieSpace hG) ν.ofLp) := by
  have hi : Injective (fun c : d.sets.coarse ↦ unitCentralBond L c.1) :=
    fun c c' h ↦ Subtype.ext (unitCentralBond_injective hL h)
  refine PiLp.ext fun b ↦ ?_
  rw [ofLp_funLeftL2_apply, ofLp_extendL2_apply]
  obtain ⟨s, rfl⟩ := (d.sets.bondEquiv hL).surjective b
  rcases s with b' | c
  · rw [show ((d.sets.bondEquiv hL (.inl b') : d.sets.fine) : Fin 4 × Site (L * m)) = b'.1 from
        rfl, extend_apply' _ _ _ fun ⟨c, hc⟩ ↦ (CoordinateSets.mem_starBonds.1 b'.2).2 c.1 c.2 hc]
    exact (ContinuousLinearMap.piInr_apply_inl _ b').symm
  · rw [show ((d.sets.bondEquiv hL (.inr c) : d.sets.fine) : Fin 4 × Site (L * m)) =
        unitCentralBond L c.1 from rfl, hi.extend_apply]
    exact (ContinuousLinearMap.piInr_apply_inr _ c).symm

/-- **On the central bonds the constraint is `L q`** (Core `def:unit-average`(ii),
`unitConstraint_piInr`): `L Q̃ k ν = (L q_c ν(c))_c`, `k` the extension by zero from the central
bonds; the solved block of the constraint is the map of the central bonds (`centralMap`). -/
theorem unitConstraintL2_extendL2_unitCentralBond [NeZero N] [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (ν : LieSpace.L2 hG d.sets.coarse) :
    d.unitConstraintL2 hG (extendL2 hG (fun c : d.sets.coarse ↦ unitCentralBond L c.1) ν) =
      d.centralMap hG ν := by
  rw [unitConstraintL2, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    funLeftL2_fine_extendL2_unitCentralBond hL]
  change (WithLp.linearEquiv 2 ℝ _).symm (unitConstraint hG d
    (ContinuousLinearMap.piInr (d.sets.bondEquiv hL) ℝ (LieSpace hG) ν.ofLp)) = _
  rw [unitConstraint_piInr hL hm]
  exact PiLp.ext fun c ↦ (centralMap_apply ν c).symm

end UnitFormData

/-! ### The axial parametrisation of the gauge parameters -/

section Axial

variable [NeZero m] [NeZero (L * m)]

variable (L) in
/-- **The point `L y + x` of the block of `y`** for a pair `(y, x)` of a centre `y ∈ ys` and a
point `x` of its block other than the centre (`blockPtsNonCentre`): the pairs of the gauge-fixing
map (`unitGaugeFixingMap`) and of the axial parametrisation (`axialExtendL2`). -/
def axialPoint (ys : Finset (Site m)) (p : ys × blockPtsNonCentre L) : Site (L * m) :=
  ofs (scaleSite L p.1.1) (offP (L / 2) p.2.1)

/-- The centre `L y` of the block of `y` is its point of offset `0`. -/
theorem blockEquiv_ctr (hL : Odd L) (y : Site m) :
    blockEquiv hL (y, ctr (L / 2)) = scaleSite L y := by
  rw [blockEquiv_apply, offP_eq_zero_iff_eq_ctr.2 rfl, ofs_zero]

/-- **The points `L y + x`, `x ≠ 0`, of the blocks are distinct** (`blockEquiv`). -/
theorem injective_axialPoint (hL : Odd L) (ys : Finset (Site m)) :
    Injective (axialPoint L ys) :=
  (blockEquiv hL).injective.comp (Subtype.val_injective.prodMap Subtype.val_injective)

/-- **A point `L y + x`, `x ≠ 0`, of a block is not a centre.** -/
theorem axialPoint_ne_scaleSite (hL : Odd L) {ys : Finset (Site m)}
    (p : ys × blockPtsNonCentre L) (y : Site m) : axialPoint L ys p ≠ scaleSite L y := fun h ↦ by
  have e : (p.1.1, p.2.1) = (y, ctr (L / 2)) :=
    (blockEquiv hL).injective (h.trans (blockEquiv_ctr hL y).symm)
  exact mem_blockPtsNonCentre.1 p.2.2 (offP_eq_zero_iff_eq_ctr.2 (congrArg Prod.snd e))

/-- **The points `L y + x`, `x ≠ 0`, of the blocks and the centres `L y` partition the unit
lattice** (`blockEquiv`). -/
theorem isCompl_range_axialPoint_range_scaleSite (hL : Odd L) :
    IsCompl (Set.range (axialPoint L (univ : Finset (Site m))))
      (Set.range (scaleSite L : Site m → Site (L * m))) := by
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall fun z ↦ ?_)⟩
  · rintro _ ⟨p, rfl⟩ ⟨y, hy⟩
    exact axialPoint_ne_scaleSite hL p y hy.symm
  · obtain ⟨⟨y, x⟩, rfl⟩ := (blockEquiv hL).surjective z
    by_cases hx : offP (L / 2) x = 0
    · exact Or.inr ⟨y, by rw [blockEquiv_apply, hx, ofs_zero]⟩
    · exact Or.inl ⟨(⟨y, mem_univ y⟩, ⟨x, mem_blockPtsNonCentre.2 hx⟩), rfl⟩

variable (L) in
/-- **The axial parametrisation of the gauge parameters** (Supplement `S-prop:current-terms`(b):
"the `ω` which vanish at the sites of `T^{(k+1)}`"): the extension by zero of the `𝔤`-valued
`ℓ²` functions on the pairs `(y, x)`, `y ∈ ys` a site of the block lattice and `x` a point of its
block but the centre (`blockPtsNonCentre`), to the gauge parameters of the unit lattice, along
`(y, x) ↦ L y + x` (`axialPoint`).  The pairs are those of the gauge-fixing map
(`unitGaugeFixingMap`); for odd `L` and `ys` all the sites its image is the set of the `0`-forms
which vanish at the centres (`funLeftL2_scaleSite_comp_axialExtendL2`,
`isCompl_range_axialPoint_range_scaleSite`). -/
def axialExtendL2 (ys : Finset (Site m)) :
    LieSpace.L2 hG (ys × blockPtsNonCentre L) →ₗ[ℝ] LieSpace.L2 hG (Site (L * m)) :=
  extendL2 hG (axialPoint L ys)

/-- **The values of the axial parametrisation vanish at the centres** `L y`. -/
theorem funLeftL2_scaleSite_comp_axialExtendL2 (hL : Odd L) (ys : Finset (Site m)) :
    funLeftL2 hG (scaleSite L) ∘ₗ axialExtendL2 hG L ys = 0 :=
  LinearMap.ext fun g ↦ PiLp.ext fun y ↦ by
    rw [LinearMap.comp_apply, ofLp_funLeftL2_apply, axialExtendL2, ofLp_extendL2_apply,
      extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ axialPoint_ne_scaleSite hL p y hp]
    rfl

/-- **The axial parametrisation commutes with the translations of the block lattice**: the
translation by `g` moves the pair `(y, x)` to `(φ g + y, x)` (`pairTranslationRep`) and the point
`L y + x` to `L φ g + L y + x` (`siteTranslationRep` through `scaleSiteHom`). -/
theorem isIntertwiningMap_axialExtendL2 (hL : Odd L) {H : Type*} [AddCommGroup H]
    (φ : H →+ Site m) {ys : Finset (Site m)} (hys : ∀ g, ∀ y ∈ ys, φ g + y ∈ ys) :
    (pairTranslationRep φ hys hG).IsIntertwiningMap
      (siteTranslationRep ((scaleSiteHom L).comp φ) hG) (axialExtendL2 hG L ys) := by
  let := pairAddAction (L := L) φ hys
  let := siteAddAction ((scaleSiteHom L).comp φ)
  refine Representation.isIntertwiningMap_iff_comp.2 fun g ↦
    extendL2_comp_translationL2 hG (injective_axialPoint hL ys) (fun g p ↦ ?_) g
  change ofs (scaleSite L (φ g + p.1.1)) (offP (L / 2) p.2.1) =
    scaleSite L (φ g) + ofs (scaleSite L p.1.1) (offP (L / 2) p.2.1)
  rw [scaleSite_add, ofs, ofs, add_assoc]

/-- **The axial parametrisation preserves the norms** (`LieSpace.norm_extendL2`). -/
theorem norm_axialExtendL2 (hL : Odd L) {ys : Finset (Site m)}
    (g : LieSpace.L2 hG (ys × blockPtsNonCentre L)) : ‖axialExtendL2 hG L ys g‖ = ‖g‖ :=
  norm_extendL2 hG (injective_axialPoint hL ys) g

/-- **The axial parametrisation is onto the `0`-forms which vanish at the centres**: such a
`0`-form is the extension by zero of its values at the points `L y + x`, `x ≠ 0`
(`isCompl_range_axialPoint_range_scaleSite`). -/
theorem axialExtendL2_funLeftL2_axialPoint (hL : Odd L) {ω : LieSpace.L2 hG (Site (L * m))}
    (hω : funLeftL2 hG (scaleSite L) ω = 0) :
    axialExtendL2 hG L univ (funLeftL2 hG (axialPoint L univ) ω) = ω := by
  have h := LinearMap.congr_fun (extendL2_comp_funLeftL2_add_extendL2_comp_funLeftL2 hG
    (isCompl_range_axialPoint_range_scaleSite hL)) ω
  rwa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hω, map_zero, add_zero]
    at h

/-- **The values at the points `L y + x`, `x ≠ 0`, of a `0`-form which vanishes at the centres
have its norm.** -/
theorem norm_funLeftL2_axialPoint (hL : Odd L) {ω : LieSpace.L2 hG (Site (L * m))}
    (hω : funLeftL2 hG (scaleSite L) ω = 0) : ‖funLeftL2 hG (axialPoint L univ) ω‖ = ‖ω‖ := by
  conv_rhs => rw [← axialExtendL2_funLeftL2_axialPoint hG hL hω]
  exact (norm_axialExtendL2 hG hL _).symm

/-- **The gauge fixing is `|a|⁻¹` times an isometry on the axial slice** (Supplement
`S-prop:current-terms`(b): "the axial slice has the Faddeev–Popov determinant one"): at a field
`V` whose transports from all the centres are holomorphic and covariant and lie in `G`, for the
covariant derivative `D_a` at the real spacing `a` and a `0`-form `ω` which vanishes at the
centres `L y`, `|A D_a ω| = |a|⁻¹ |ω|`, the gauge fixing read as a `0`-form by the axial
parametrisation (`norm_unitGaugeFixingMap_covariantDerivative_sq_of_centre_eq_zero`,
`norm_funLeftL2_axialPoint`). -/
theorem norm_axialExtendL2_unitGaugeFixingMap_covariantDerivative (hL : Odd L)
    {V : Config N (L * m)} (hV : V.IsBlockRegular G L univ) (a : ℝ)
    {ω : LieSpace.L2 hG (Site (L * m))} (hω : funLeftL2 hG (scaleSite L) ω = 0) :
    ‖axialExtendL2 hG L univ
        (unitGaugeFixingMap hG L V univ (covariantDerivative hG (a : ℂ) V ω))‖ =
      |a|⁻¹ * ‖ω‖ := by
  rw [norm_axialExtendL2 hG hL, ← norm_funLeftL2_axialPoint hG hL hω,
    ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
    norm_unitGaugeFixingMap_covariantDerivative_sq_of_centre_eq_zero hG hV a ω
      fun y _ ↦ congrArg (fun f : LieSpace.L2 hG (Site m) ↦ f.ofLp y) hω,
    mul_pow, inv_pow, sq_abs, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort univ]
  exact congrArg _ (sum_congr rfl fun y _ ↦ (Finset.sum_coe_sort _ _).symm)

end Axial

end CoreLean.WilsonLoop
