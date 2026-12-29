module

public import CoreLean.AxialPoincare
public import CoreLean.AxialRegular
public import CoreLean.WilsonLoop.Core.AxialTree
public import CoreLean.WilsonLoop.Core.BoxEntry
public import CoreLean.WilsonLoop.Core.Circulation
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.StepSum

/-!
# Poincaré inequalities on a box of the torus

## Main statements

* `sum_bondsIn_box_eq_sum_axial_bonds` and `sum_plaquettesIn_box_eq_sum_axial_plaq`
  lift the two sums to integer offsets.
* `axial_poincare_box` bounds a form vanishing on the axial tree by its circulations.
* `entry_poincare_box` gives the stronger constant for the gauge fixing the bonds entering
  the box in direction `0`. The form may be nonzero on crossing bonds.

## Implementation notes

Project the integer box by `LatticePaths.ofs` from its lower corner. Sides shorter than the
period ensure that the internal bonds agree in both descriptions, even across a coordinate
seam. Apply `Axial.axial_poincare` to each real coordinate and use Parseval's identity.
The circulation is upstream's `RetainedUnit.circG` on the curried form.

For the entry gauge we sum along lines, first backwards in direction `0`, then forwards
in direction `1` for the bonds leaving the upper face. Translation invariance of the sum
over the torus controls the multiplicity in both estimates.

## References

Core, `lem:axial-poincare`, `eq:axial-poincare`. The second assertion includes crossing bonds
when the form vanishes on the joining bond. See `axial_poincare_box_of_crossing` in
`Core/BoxPoincareCrossing.lean`.
Core, `lem:box-gauges`(iii), `prop:free-data`.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace CoreLean.WilsonLoop

open LatticePaths (ofs ofs_add_single)
open RetainedUnit (circG)

variable {m : ℕ} [NeZero m] {x₀ : Site m} {ℓv : Fin 4 → ℕ}

local notation "upper(" v ")" => (fun i : Fin 4 ↦ ((v : Fin 4 → ℕ) i : ℤ) - 1)

section Projection

variable {x y : Fin 4 → ℤ}

private theorem axial_bounds (hx : x ∈ Axial.box 0 upper(ℓv)) (i : Fin 4) :
    0 ≤ x i ∧ x i < (ℓv i : ℤ) := by
  have h : 0 ≤ x i ∧ x i ≤ (ℓv i : ℤ) - 1 := Axial.mem_box.mp hx i
  omega

private theorem inBox_toNat (hx : x ∈ Axial.box 0 upper(ℓv)) :
    InBox ℓv (Int.toNat ∘ x) := by
  intro i
  have := axial_bounds hx i
  simp only [Function.comp_apply]
  omega

omit [NeZero m] in
private theorem ofs_eq_pt (x₀ : Site m) (hx : x ∈ Axial.box 0 upper(ℓv)) :
    ofs x₀ x = pt x₀ (Int.toNat ∘ x) := by
  funext i
  change x₀ i + (x i : ZMod m) = x₀ i + ((x i).toNat : ZMod m)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (axial_bounds hx i).1]

private theorem ofs_mem_box (hℓm : ∀ i, ℓv i < m) (hx : x ∈ Axial.box 0 upper(ℓv)) :
    ofs x₀ x ∈ Cubes.box x₀ ℓv := by
  have h := inBox_toNat hx
  rw [ofs_eq_pt x₀ hx]
  exact (pt_mem_box_iff fun i ↦ (h i).trans (hℓm i)).2 h

/-- Lift from the corner using the offsets of `lem:axial-poincare`. -/
private theorem exists_ofs_of_mem_box {z : Site m} (hz : z ∈ Cubes.box x₀ ℓv) :
    ∃ x ∈ Axial.box 0 upper(ℓv), ofs x₀ x = z := by
  obtain ⟨t, ht, -, rfl⟩ := exists_pt_eq_of_mem_box hz
  refine ⟨fun i ↦ t i, Axial.mem_box.2 fun i ↦ ?_, ?_⟩
  · change (0 : ℤ) ≤ t i ∧ (t i : ℤ) ≤ (ℓv i : ℤ) - 1
    have := ht i
    omega
  · funext i
    simp [ofs, pt]

/-- Integer offsets in the box of `lem:axial-poincare` differ by less than a period. -/
private theorem ofs_inj_on_axial_box (hℓm : ∀ i, ℓv i < m)
    (hx : x ∈ Axial.box 0 upper(ℓv)) (hy : y ∈ Axial.box 0 upper(ℓv))
    (h : ofs x₀ x = ofs x₀ y) : x = y := by
  apply AxialRegular.ofs_inj_lt x₀ h
  intro i
  have := axial_bounds hx i
  have := axial_bounds hy i
  have := hℓm i
  rw [abs_lt]
  omega

/-- A forward step stays in the lifted box iff its projection stays in the torus box
(Core, `lem:axial-poincare`). -/
private theorem add_e_mem_iff (hℓm : ∀ i, ℓv i < m) (hx : x ∈ Axial.box 0 upper(ℓv))
    (μ : Fin 4) :
    x + Axial.e μ ∈ Axial.box 0 upper(ℓv) ↔ ofs x₀ x + unit m μ ∈ Cubes.box x₀ ℓv := by
  constructor
  · intro h
    simpa only [Axial.e, ofs_add_single, one_smul] using ofs_mem_box (x₀ := x₀) hℓm h
  rw [ofs_eq_pt x₀ hx, pt_add_unit_mem_box_iff hℓm (inBox_toNat hx)]
  intro h
  refine Axial.mem_box.2 fun i ↦ ?_
  rw [Axial.add_e_apply]
  split
  · subst i
    simp only [Function.comp_apply] at h
    have := axial_bounds hx μ
    simp only [Pi.zero_apply]
    omega
  · rw [add_zero]
    exact Axial.mem_box.mp hx i

/-- For distinct directions the two forward steps in `Axial.plaq` also put the opposite
corner in the box (Core, `lem:axial-poincare`). -/
private theorem plaqCorners_of_mem_axial_plaq (hℓm : ∀ i, ℓv i < m)
    {μ ν : Fin 4} (hμν : μ < ν) (hx : x ∈ Axial.plaq 0 upper(ℓv) μ ν) :
    plaqCorners (ofs x₀ x) μ ν ⊆ Cubes.box x₀ ℓv := by
  obtain ⟨h, hμ, hν⟩ := mem_filter.mp hx
  refine plaqCorners_subset_iff.2 ⟨ofs_mem_box hℓm h, (add_e_mem_iff hℓm h μ).1 hμ,
    (add_e_mem_iff hℓm h ν).1 hν, ?_⟩
  have hdiag : x + Axial.e μ + Axial.e ν ∈ Axial.box 0 upper(ℓv) :=
    Axial.mem_box.mpr (LatticePaths.inBox_rect hμν.ne' (Axial.mem_box.mp h)
      (Axial.mem_box.mp hν) (Axial.mem_box.mp hμ)
      (by simp [LatticePaths.Btw]) (by simp [LatticePaths.Btw]))
  simpa only [Axial.e, ofs_add_single, one_smul] using ofs_mem_box (x₀ := x₀) hℓm hdiag

end Projection

/-- Sum over the positive bonds in a box by direction and integer offset
(Core, `lem:axial-poincare`). -/
theorem sum_bondsIn_box_eq_sum_axial_bonds {A : Type*} [AddCommMonoid A]
    (hℓm : ∀ i, ℓv i < m) (f : Fin 4 × Site m → A) :
    ∑ b ∈ bondsIn (Cubes.box x₀ ℓv), f b =
      ∑ μ, ∑ x ∈ Axial.bonds 0 (fun i ↦ (ℓv i : ℤ) - 1) μ, f (μ, ofs x₀ x) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun b _ ↦ (b.1, ofs x₀ b.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨μ, x⟩ hx
    obtain ⟨h, hμ⟩ := mem_filter.mp (mem_sigma.mp hx).2
    exact mem_bondsIn.mpr ⟨ofs_mem_box hℓm h, (add_e_mem_iff hℓm h μ).mp hμ⟩
  · rintro ⟨μ, x⟩ hx ⟨ν, y⟩ hy he
    obtain ⟨rfl, h⟩ := Prod.mk.inj he
    have hxy : x = y := ofs_inj_on_axial_box hℓm (mem_filter.mp (mem_sigma.mp hx).2).1
      (mem_filter.mp (mem_sigma.mp hy).2).1 h
    rw [hxy]
  · rintro ⟨μ, z⟩ hz
    obtain ⟨h, hμ⟩ := mem_bondsIn.mp hz
    change z ∈ Cubes.box x₀ ℓv at h
    obtain ⟨x, hx, rfl⟩ := exists_ofs_of_mem_box h
    exact ⟨⟨μ, x⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨hx, (add_e_mem_iff hℓm hx μ).mpr hμ⟩⟩, rfl⟩

/-- Sum over the internal plaquettes by plane and integer offset, with each positive
orientation counted once (Core, `lem:axial-poincare`). -/
theorem sum_plaquettesIn_box_eq_sum_axial_plaq {A : Type*} [AddCommMonoid A]
    (hℓm : ∀ i, ℓv i < m) (f : Site m × Fin 4 × Fin 4 → A) :
    ∑ p ∈ plaquettesIn (Cubes.box x₀ ℓv), f p =
      ∑ ν, ∑ μ ∈ univ.filter (· < ν), ∑ x ∈ Axial.plaq 0 (fun i ↦ (ℓv i : ℤ) - 1) μ ν,
        f (ofs x₀ x, μ, ν) := by
  symm
  simp_rw [sum_sigma']
  refine sum_bij (fun p _ ↦ (ofs x₀ p.2.2, p.2.1, p.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨ν, μ, x⟩ hx
    obtain ⟨hμ, h⟩ := mem_sigma.mp (mem_sigma.mp hx).2
    have hμν : μ < ν := (mem_filter.mp hμ).2
    exact mem_plaquettesIn.mpr ⟨hμν, plaqCorners_of_mem_axial_plaq hℓm hμν h⟩
  · rintro ⟨ν, μ, x⟩ hx ⟨ν', μ', y⟩ hy he
    obtain ⟨h, hdir⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdir
    have hxy : x = y := ofs_inj_on_axial_box hℓm
      (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hx).2).2).1
      (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hy).2).2).1 h
    rw [hxy]
  · rintro ⟨z, μ, ν⟩ hz
    obtain ⟨hμν, hc⟩ := mem_plaquettesIn.mp hz
    obtain ⟨h, hμ, hν, -⟩ := plaqCorners_subset_iff.mp hc
    change z ∈ Cubes.box x₀ ℓv at h
    obtain ⟨x, hx, rfl⟩ := exists_ofs_of_mem_box h
    have hp : x ∈ Axial.plaq 0 upper(ℓv) μ ν := mem_filter.mpr
      ⟨hx, (add_e_mem_iff hℓm hx μ).mpr hμ, (add_e_mem_iff hℓm hx ν).mpr hν⟩
    exact ⟨⟨ν, μ, x⟩, mem_sigma.mpr ⟨mem_univ _, mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hμν⟩, hp⟩⟩, rfl⟩

/-- Projection of an axial bond and the tree condition at its initial point
(Core, `lem:axial-poincare`). -/
private theorem mem_axialTree_of_mem_axial_box (hℓm : ∀ i, ℓv i < m) {μ : Fin 4}
    {x : Fin 4 → ℤ} (hx : x ∈ Axial.box 0 upper(ℓv))
    (hμ : x + Axial.e μ ∈ Axial.box 0 upper(ℓv)) (ht : ∀ i < μ, x i = 0) :
    (μ, ofs x₀ x) ∈ axialTree (Cubes.box x₀ ℓv) := by
  have h := inBox_toNat hx
  have he := (add_e_mem_iff (x₀ := x₀) hℓm hx μ).mp hμ
  rw [ofs_eq_pt x₀ hx] at he ⊢
  refine (mem_axialTree_box_iff hℓm fun i ↦ (h i).trans (hℓm i)).mpr
    ⟨h, (pt_add_unit_mem_box_iff hℓm h μ).mp he, isTree_iff.mpr ?_⟩
  intro i hi
  simp [ht i hi]

/-- Apply upstream's real inequality to one coordinate of the form
(Core, `eq:axial-poincare`). -/
private theorem axial_poincare_coordinate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : Fin 4 × Site m → E} {ℓ : ℕ}
    (hℓm : ∀ i, ℓv i < m) (hℓ : ∀ i, ℓv i ≤ ℓ)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv), B b = 0) (v : E) :
    ∑ b ∈ bondsIn (Cubes.box x₀ ℓv), ⟪v, B b⟫ ^ 2 ≤
      4 * (ℓ : ℝ) ^ 5 * ∑ p ∈ plaquettesIn (Cubes.box x₀ ℓv),
        ⟪v, circG (Function.curry B) p.2.1 p.2.2 p.1⟫ ^ 2 := by
  let F := fun (x : Fin 4 → ℤ) (μ : Fin 4) ↦ ⟪v, B (μ, ofs x₀ x)⟫
  have hsize : ∀ i, upper(ℓv) i - (0 : Fin 4 → ℤ) i < ℓ := by
    intro i
    simp only [Pi.zero_apply]
    have := hℓ i
    omega
  have ht : ∀ μ x, x ∈ Axial.box 0 upper(ℓv) → x + Axial.e μ ∈ Axial.box 0 upper(ℓv) →
      (∀ i < μ, x i = 0) → F x μ = 0 := by
    intro μ x hx hμ h
    exact (congrArg (inner ℝ v) (htree _ (mem_axialTree_of_mem_axial_box hℓm hx hμ h))).trans
      (inner_zero_right _)
  rw [sum_bondsIn_box_eq_sum_axial_bonds hℓm, sum_plaquettesIn_box_eq_sum_axial_plaq hℓm]
  simpa only [Axial.dB, F, Axial.e, ofs_add_single, one_smul, circG, Function.curry_apply,
    inner_sub_right, inner_add_right] using Axial.axial_poincare ℓ hsize F ht

/-- **Axial Poincaré inequality** (Core, `lem:axial-poincare`, `eq:axial-poincare`).
On a box with sides shorter than the period and at most `ℓ` sites on each side, a form
vanishing on the axial tree is bounded by its circulations on the plaquettes of the box.
The scalar inequality extends to any finite-dimensional real inner product space. -/
theorem axial_poincare_box {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B : Fin 4 × Site m → E} {ℓ : ℕ}
    (hℓm : ∀ i, ℓv i < m) (hℓ : ∀ i, ℓv i ≤ ℓ)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv), B b = 0) :
    ∑ b ∈ bondsIn (Cubes.box x₀ ℓv), ‖B b‖ ^ 2 ≤
      4 * (ℓ : ℝ) ^ 5 * curvatureEnergyOn B (plaquettesIn (Cubes.box x₀ ℓv)) := by
  let e := stdOrthonormalBasis ℝ E
  have h := sum_le_sum (s := univ) fun i _ ↦ axial_poincare_coordinate hℓm hℓ htree (e i)
  rw [sum_comm, ← mul_sum, sum_comm (s := univ)] at h
  simpa only [curvatureEnergyOn_eq_sum_circG, e.sum_sq_inner_right] using h

/-! ### Summation along a line -/

variable {E : Type*} [NormedAddCommGroup E]

/-- The line estimate in `lem:box-gauges`(iii). On the support of `f`, each step by `d`
subtracts `g` and decreases a natural number below `ℓ` until the line leaves the support.
Each translate in the resulting sum contributes at most once per starting point. -/
private theorem sum_norm_sq_le_of_step {G : Type*} [AddCommGroup G] [Fintype G]
    (d : G) (r : G → ℕ) (f g : G → E) {ℓ : ℕ}
    (hr : ∀ x, f x ≠ 0 → r x < ℓ) (hd : ∀ x, f x ≠ 0 → f (x + d) ≠ 0 → r (x + d) < r x)
    (hf : ∀ x, f x ≠ 0 → f x - f (x + d) = g x) :
    ∑ x, ‖f x‖ ^ 2 ≤ (ℓ : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 2 := by
  have line (x : G) : ‖f x‖ ≤ ∑ i ∈ range ℓ, ‖g (x + i • d)‖ := by
    refine le_sum_range_of_step_le (r := r) (f := fun z ↦ ‖f z‖) (g := fun z ↦ ‖g z‖)
      (fun _ ↦ norm_nonneg _) ?_ ?_ ?_ x <;> simp only [norm_ne_zero_iff]
    · exact hr
    · exact hd
    · intro z hz
      rw [← hf z hz]
      exact norm_le_norm_add_norm_sub' _ _
  calc
    ∑ x, ‖f x‖ ^ 2 ≤ ∑ x, (ℓ : ℝ) * ∑ i ∈ range ℓ, ‖g (x + i • d)‖ ^ 2 := by
      refine sum_le_sum fun x _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (line x) 2).trans ?_
      simpa only [card_range] using
        sq_sum_le_card_mul_sum_sq (s := range ℓ) (f := fun i ↦ ‖g (x + i • d)‖)
    _ = (ℓ : ℝ) ^ 2 * ∑ x, ‖g x‖ ^ 2 := by
      have shift (i : ℕ) : ∑ x, ‖g (x + i • d)‖ ^ 2 = ∑ x, ‖g x‖ ^ 2 :=
        Equiv.sum_comp (Equiv.addRight (i • d)) (fun x ↦ ‖g x‖ ^ 2)
      rw [← mul_sum, sum_comm]
      simp only [shift, sum_const, card_range, nsmul_eq_mul, sq (ℓ : ℝ), mul_assoc]

/-! ### The gauge on bonds entering the box -/

section Entry

variable {B : Fin 4 × Site m → E} {ℓ : ℕ}
  (hs : IsEntrySupport x₀ ℓv 0 (fun ν x ↦ B (ν, x) ≠ 0))

include hs

/-- Step towards the lower face in direction `0`. Both longitudinal sides of the
plaquette vanish, so each step costs one circulation (Core, `lem:box-gauges`(iii)). -/
private theorem transverse_sum_le (hℓm : ℓv 0 < m) (hℓ : ℓv 0 ≤ ℓ)
    {ν : Fin 4} (hν : ν ≠ 0) :
    ∑ x, ‖B (ν, x)‖ ^ 2 ≤ (ℓ : ℝ) ^ 2 * ∑ x, ‖circG (Function.curry B) 0 ν x‖ ^ 2 := by
  let c := circG (Function.curry B) 0 ν
  have shift : ∑ x, ‖c (x - unit m 0)‖ ^ 2 = ∑ x, ‖c x‖ ^ 2 :=
    Equiv.sum_comp (Equiv.subRight (unit m 0)) (fun x ↦ ‖c x‖ ^ 2)
  rw [← shift]
  refine sum_norm_sq_le_of_step (-unit m 0) (fun x ↦ (x 0 - x₀ 0).val)
    (fun x ↦ B (ν, x)) (fun x ↦ c (x - unit m 0))
    (fun _ hx ↦ (hs.val_lt hν hx).trans_le hℓ) ?_ ?_ <;> simp only [← sub_eq_add_neg]
  · exact fun _ _ ↦ hs.val_sub_unit_lt hℓm hν
  · intro x hx
    simp only [c, circG, Function.curry_apply, sub_add_cancel, sub_add_eq_add_sub,
      not_ne_iff.mp (hs.not_sub_unit hν hx), not_ne_iff.mp (hs.not_add_unit_sub_unit hν hx),
      zero_add, sub_zero]

/-- Step towards the upper face in direction `1`. Above the box the transverse side
vanishes, leaving a circulation and the lower transverse side (Core, `lem:box-gauges`(iii)). -/
private theorem exit_sum_le (hℓm : ℓv 1 < m) (hℓ : ℓv 1 ≤ ℓ) :
    ∑ x, ‖B (0, x)‖ ^ 2 ≤ (ℓ : ℝ) ^ 2 *
      ∑ x, ‖circG (Function.curry B) 0 1 x + B (1, x)‖ ^ 2 := by
  refine sum_norm_sq_le_of_step (unit m 1) (fun x ↦ ℓv 1 - 1 - (x 1 - x₀ 1).val)
    (fun x ↦ B (0, x)) (fun x ↦ circG (Function.curry B) 0 1 x + B (1, x))
    (fun _ hx ↦ (hs.upper_dist_lt_side hx 1).trans_le hℓ)
    (fun _ ↦ hs.upper_dist_add_unit_lt hℓm) fun x hx ↦ ?_
  simp [circG, not_ne_iff.mp (hs.not_transverse_add_unit one_ne_zero hx)]

end Entry

/-- The planes `(0, ν)` contribute a subsum of the full plaquette energy
(Core, `lem:box-gauges`(iii)). -/
private theorem sum_circG_zero_le (B : Fin 4 × Site m → E) :
    ∑ ν ∈ univ.erase 0, ∑ x, ‖circG (Function.curry B) 0 ν x‖ ^ 2 ≤
      curvatureEnergy B := by
  rw [← curvatureEnergyOn_univ, curvatureEnergyOn_eq_sum_circG, ← sum_product']
  refine sum_le_sum_of_injOn (fun b ↦ (b.2, 0, b.1)) ?_ ?_ (fun _ _ ↦ le_rfl)
    (fun _ _ _ ↦ sq_nonneg _)
  · rintro ⟨μ, x⟩ _ ⟨ν, y⟩ _ he
    obtain ⟨h, hk⟩ := Prod.mk.inj he
    exact Prod.ext (Prod.mk.inj hk).2 h
  · intro p hp
    obtain ⟨⟨ν, x⟩, h, rfl⟩ := mem_image.mp hp
    have hν : ν ≠ 0 := (mem_erase.mp (mem_product.mp h).1).1
    exact mem_plaquettesIn.mpr ⟨Fin.pos_of_ne_zero hν, subset_univ _⟩

/-- **Poincaré inequality in the entry gauge** (Core, `lem:box-gauges`(iii)).
In directions `0` and `1` the box has sides shorter than the period and at most `ℓ` sites
on each side. A form supported on bonds meeting the box and zero on the bonds entering in
direction `0` is bounded by its circulations on all positive plaquettes of the torus.
The other two side lengths are unrestricted. -/
theorem entry_poincare_box {B : Fin 4 × Site m → E} {ℓ : ℕ}
    (hm₀ : ℓv 0 < m) (hm₁ : ℓv 1 < m)
    (h₀ : ℓv 0 ≤ ℓ) (h₁ : ℓv 1 ≤ ℓ) (h₂ : 2 ≤ ℓ)
    (hsupp : ∀ b, B b ≠ 0 → b.2 ∈ Cubes.box x₀ ℓv ∨ b.2 + unit m b.1 ∈ Cubes.box x₀ ℓv)
    (hentry : ∀ x ∈ Cubes.box x₀ ℓv, B (0, x - unit m 0) = 0) :
    ∑ b, ‖B b‖ ^ 2 ≤ 4 * (ℓ : ℝ) ^ 4 * curvatureEnergy B := by
  have hs : IsEntrySupport x₀ ℓv 0 (fun ν x ↦ B (ν, x) ≠ 0) :=
    isEntrySupport_ne_zero hsupp hentry
  let C := circG (Function.curry B) 0
  let F (ν : Fin 4) := ∑ x, ‖B (ν, x)‖ ^ 2
  let D (ν : Fin 4) := ∑ x, ‖C ν x‖ ^ 2
  let T := ∑ ν ∈ univ.erase 0, D ν
  have hD : ∀ ν, 0 ≤ D ν := fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT : 0 ≤ T := sum_nonneg fun ν _ ↦ hD ν
  have hD₁ : D 1 ≤ T :=
    single_le_sum (f := D) (fun ν _ ↦ hD ν) (mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩)
  have hν (ν : Fin 4) (h : ν ≠ 0) : F ν ≤ (ℓ : ℝ) ^ 2 * D ν :=
    transverse_sum_le hs hm₀ h₀ h
  have htrans : ∑ ν ∈ univ.erase 0, F ν ≤ (ℓ : ℝ) ^ 2 * T := by
    unfold T
    rw [mul_sum]
    exact sum_le_sum fun ν h ↦ hν ν (mem_erase.mp h).1
  have hexit : F 0 ≤ (ℓ : ℝ) ^ 2 * (2 * (T + (ℓ : ℝ) ^ 2 * T)) := by
    refine (exit_sum_le hs hm₁ h₁).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    calc
      _ ≤ ∑ x, 2 * (‖C 1 x‖ ^ 2 + ‖B (1, x)‖ ^ 2) := by
        refine sum_le_sum fun x _ ↦ ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
      _ = 2 * (D 1 + F 1) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ 2 * (T + (ℓ : ℝ) ^ 2 * T) := by
        have hf := (hν 1 one_ne_zero).trans (mul_le_mul_of_nonneg_left hD₁ (sq_nonneg _))
        exact mul_le_mul_of_nonneg_left (add_le_add hD₁ hf) (by norm_num)
  have hc : 3 * (ℓ : ℝ) ^ 2 + 2 * (ℓ : ℝ) ^ 4 ≤ 4 * (ℓ : ℝ) ^ 4 := by
    have h : (2 : ℝ) ≤ ℓ := by exact_mod_cast h₂
    have hh : (4 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (ℓ : ℝ))]
  rw [Fintype.sum_prod_type]
  change ∑ ν, F ν ≤ _
  rw [← sum_erase_add _ _ (mem_univ 0)]
  calc
    _ ≤ (ℓ : ℝ) ^ 2 * T + (ℓ : ℝ) ^ 2 * (2 * (T + (ℓ : ℝ) ^ 2 * T)) :=
      add_le_add htrans hexit
    _ = (3 * (ℓ : ℝ) ^ 2 + 2 * (ℓ : ℝ) ^ 4) * T := by ring
    _ ≤ _ := mul_le_mul hc (sum_circG_zero_le B) hT (by positivity)

end CoreLean.WilsonLoop
