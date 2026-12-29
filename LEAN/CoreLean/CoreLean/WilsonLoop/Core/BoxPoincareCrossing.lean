module

public import CoreLean.CochainPair
public import CoreLean.WilsonLoop.Core.BoxPoincare
public import CoreLean.WilsonLoop.Core.CirculationPullback
public import CoreLean.WilsonLoop.Core.CubeBoxCard

/-!
# The axial Poincaré inequality including crossing bonds

## Main statements

* `sum_norm_sq_le_of_gaugeTree` bounds a form vanishing on the tree and joining bond
  in the coordinates of a lattice symmetry by `292 k⁵` times the sum of squared circulations.
* `axial_poincare_box_of_crossing` gives the Core's constant `4ℓ⁵` for `k ≤ ℓ / 16`.
* `sum_norm_sq_le_of_axialTree_union_axialRoot` gives the latter in standard coordinates.

## Implementation notes

Use `LatticeSymm.fieldEquiv` to work in standard coordinates. Extend the values on bonds
entering the lower face constantly along direction `0` inside the box and by zero outside.
The joining bond fixes this potential at the corner.
Along a tree path its increments are zero or single circulations. Subtracting its gradient
puts the field in the entry gauge without changing the circulations. Use the entry estimate
for the crossing bonds and the ordinary axial estimate in the interior.

## References

Core, `lem:axial-poincare` (second assertion), `lem:box-gauges`(iii),
`def:box-background`(ii), `prop:box-denominator`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open RetainedUnit (circG circG_grad circG_sub grad)

variable {m : ℕ} [NeZero m] {x₀ : Site m} {ℓv : Fin 4 → ℕ} {k ℓ : ℕ}
  {E : Type*} [NormedAddCommGroup E] {B : Fin 4 × Site m → E}

private noncomputable def faceValue (x₀ : Site m) (ℓv : Fin 4 → ℕ) (B : Fin 4 × Site m → E)
    (x : Site m) : E :=
  if x ∈ Cubes.box x₀ ℓv then B (0, Function.update x 0 (x₀ 0) - unit m 0) else 0

private theorem faceValue_eq (hℓm : ∀ i, ℓv i < m) {x : Site m} (hx : x ∈ Cubes.box x₀ ℓv)
    (hp : x - unit m 0 ∉ Cubes.box x₀ ℓv) :
    faceValue x₀ ℓv B x = B (0, x - unit m 0) := by
  have he : x 0 = x₀ 0 := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp
    (Nat.eq_zero_of_not_pos (mt (sub_unit_mem_box_iff_val hℓm hx 0).mpr hp)))
  rw [faceValue, ite_eq_left hx, ← he, Function.update_eq_self]

private theorem faceValue_add {x : Site m} (hx : x ∈ Cubes.box x₀ ℓv)
    (hy : x + unit m 0 ∈ Cubes.box x₀ ℓv) :
    faceValue x₀ ℓv B (x + unit m 0) = faceValue x₀ ℓv B x := by
  have he : Function.update (x + unit m 0) 0 (x₀ 0) = Function.update x 0 (x₀ 0) := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, unit, Function.update_of_ne]
  rw [faceValue, ite_eq_left hy, he, faceValue, ite_eq_left hx]

variable (hℓm : ∀ i, ℓv i < m)
  (hsupp : ∀ b, B b ≠ 0 → b.2 ∈ Cubes.box x₀ ℓv ∨ b.2 + unit m b.1 ∈ Cubes.box x₀ ℓv)
  (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv) ∪ axialRoot (Cubes.box x₀ ℓv), B b = 0)

include hℓm hsupp htree in
/-- On a transverse tree bond only the two incoming edges of the plaquette below it
can be nonzero (Core, `lem:axial-poincare`). -/
private theorem faceValue_step {ν : Fin 4} {x : Site m} (hν : ν ≠ 0)
    (hb : (ν, x) ∈ axialTree (Cubes.box x₀ ℓv)) :
    faceValue x₀ ℓv B x - faceValue x₀ ℓv B (x + unit m ν) =
      circG (Function.curry B) 0 ν (x - unit m 0) := by
  obtain ⟨hx, hy, he⟩ := mem_axialTree.mp hb
  have hp := he 0 (Fin.pos_of_ne_zero hν)
  have hq : x + unit m ν - unit m 0 ∉ Cubes.box x₀ ℓv := by
    rw [sub_unit_mem_box_iff_val hℓm hy]
    simpa [unit, hν.symm] using (mt (sub_unit_mem_box_iff_val hℓm hx 0).mpr hp)
  have hz : B (ν, x - unit m 0) = 0 := by
    by_contra hn
    exact hq (sub_add_eq_add_sub x (unit m 0) (unit m ν) ▸ (hsupp _ hn).resolve_left hp)
  rw [faceValue_eq hℓm hx hp, faceValue_eq hℓm hy hq]
  simp only [circG, Function.curry_apply, sub_add_cancel, htree _ (mem_union_left _ hb),
    sub_add_eq_add_sub x (unit m 0) (unit m ν), hz, add_zero, sub_zero]

include hℓm hsupp htree in
/-- Each transverse tree step contributes one plaquette. Its height distinguishes it from
the plaquettes already used on the path to its parent (Core, `lem:axial-poincare`). -/
private theorem faceValue_path (y : Site m) (hy : y ∈ Cubes.box x₀ ℓv) :
    let F := axialRootedForest (x₀ := x₀) hℓm
    ∃ s : Finset (Site m × Fin 4 × Fin 4), s ⊆ plaquettesIn univ ∧ #s ≤ F.height y ∧
      (∀ p ∈ s, F.height (p.1 + unit m 0) < F.height y) ∧
      -faceValue x₀ ℓv B y = ∑ p ∈ s, circG (Function.curry B) p.2.1 p.2.2 p.1 := by
  let F := axialRootedForest (x₀ := x₀) hℓm
  induction y using WellFounded.induction (measure F.height).wf with
  | h y ih =>
    obtain ⟨hb, he⟩ := axialParentBond_spec
      (exists_mem_axialTree_union_axialRoot_add_unit_eq hℓm hy)
    let ν := (F.parentEdge y).1
    let x := F.parent y
    change (ν, x) ∈ axialTree _ ∪ axialRoot _ at hb
    change x + unit m ν = y at he
    rcases mem_union.mp hb with ht | hr
    · have hx : x ∈ Cubes.box x₀ ℓv := (mem_axialTree.mp ht).1
      have hlt : F.height x < F.height y := F.height_lt y hy hx
      obtain ⟨s, hs, hc, hh, hv⟩ := ih x hlt hx
      by_cases hν : ν = 0
      · rw [hν] at he
        refine ⟨s, hs, hc.trans hlt.le, fun p hp ↦ (hh p hp).trans hlt, ?_⟩
        rwa [← he, faceValue_add hx (he.symm ▸ hy)]
      let p := (x - unit m 0, (0 : Fin 4), ν)
      have hp : p ∉ s := fun h ↦ (lt_irrefl (F.height x)) (by simpa [p] using hh p h)
      refine ⟨insert p s, insert_subset (mem_plaquettesIn.mpr
        ⟨Fin.pos_of_ne_zero hν, subset_univ _⟩) hs, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hp]
        exact Nat.succ_le_of_lt (hc.trans_lt hlt)
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · simpa [p] using hlt
        exact (hh q hq).trans hlt
      · rw [sum_insert hp, ← hv, ← he]
        dsimp [p]
        rw [← faceValue_step hℓm hsupp htree hν ht]
        abel
    · have hν : ν = 0 := (mem_axialRoot.mp hr).1
      have hp := (mem_axialRoot.mp hr).2.2 0
      have hz := htree _ (mem_union_right _ hr)
      rw [hν] at he hz
      change x + unit m 0 - unit m 0 ∉ _ at hp
      rw [he] at hp
      refine ⟨∅, empty_subset _, Nat.zero_le _, by simp, ?_⟩
      rw [faceValue_eq hℓm hy hp, ← he, add_sub_cancel_right, hz, neg_zero, sum_empty]

include hℓm hsupp htree in
/-- There are at most `k ^ 4` paths of length at most `4 * k` (Core, `lem:axial-poincare`). -/
private theorem sum_faceValue_sq_le [NormedSpace ℝ E] (hk : ∀ i, ℓv i ≤ k) :
    ∑ y, ‖faceValue x₀ ℓv B y‖ ^ 2 ≤ 4 * (k : ℝ) ^ 5 * curvatureEnergy B := by
  let Q := Cubes.box x₀ ℓv
  have hcard : #Q ≤ k ^ 4 :=
    (Cubes.card_box_le _ _).trans ((prod_le_prod fun i _ ↦ hk i).trans_eq (by simp))
  have hD := curvatureEnergy_nonneg B
  rw [← sum_subset (subset_univ Q) (f := fun y ↦ ‖faceValue x₀ ℓv B y‖ ^ 2)
    (fun y _ hy ↦ by simp [faceValue, show y ∉ Cubes.box x₀ ℓv from hy])]
  calc
    _ ≤ ∑ _y ∈ Q, 4 * (k : ℝ) * curvatureEnergy B := by
      refine sum_le_sum fun y hy ↦ ?_
      obtain ⟨s, hs, hc, _, hv⟩ := faceValue_path hℓm hsupp htree y hy
      have hlen : #s ≤ 4 * k := by
        refine hc.trans ?_
        change ∑ i, (y i - x₀ i).val ≤ _
        simpa using sum_le_sum (s := univ) fun i _ ↦
          (mem_box_iff_val.mp hy i).le.trans (hk i)
      rw [← norm_neg, hv]
      refine (Cochain.norm_sum_sq_le_card _ _).trans
        (mul_le_mul (by exact_mod_cast hlen) ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      rw [← curvatureEnergyOn_univ, curvatureEnergyOn_eq_sum_circG]
      exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ sq_nonneg _
    _ = (#Q : ℝ) * (4 * k * curvatureEnergy B) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ 4 * (4 * k * curvatureEnergy B) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

include hℓm hsupp htree in
/-- The gradient removes the entering values and has zero circulation. Apply
`lem:box-gauges`(iii) at scale `2 * k` to include the one-site case. -/
private theorem entry_sub_grad_le (hk : ∀ i, ℓv i ≤ k) (hk₁ : 1 ≤ k) :
    ∑ b, ‖B b - grad (faceValue x₀ ℓv B) b.1 b.2‖ ^ 2 ≤
      4 * (2 * (k : ℝ)) ^ 4 * curvatureEnergy B := by
  let φ := faceValue x₀ ℓv B
  let C (b : Fin 4 × Site m) := B b - grad φ b.1 b.2
  have hs (b) (hb : C b ≠ 0) : b.2 ∈ Cubes.box x₀ ℓv ∨ b.2 + unit m b.1 ∈ Cubes.box x₀ ℓv := by
    by_contra h
    have hz := not_ne_iff.mp (mt (hsupp b) h)
    exact hb (by simp only [C, hz, grad, φ, faceValue, ite_eq_right (not_or.mp h).1,
      ite_eq_right (not_or.mp h).2, sub_self])
  have he (x) (hx : x ∈ Cubes.box x₀ ℓv) : C (0, x - unit m 0) = 0 := by
    simp only [C, grad, sub_add_cancel]
    by_cases hp : x - unit m 0 ∈ Cubes.box x₀ ℓv
    · have ht : (0, x - unit m 0) ∈ axialTree (Cubes.box x₀ ℓv) :=
        mem_axialTree.mpr ⟨hp, by simpa only [sub_add_cancel] using hx, fun i hi ↦ by simp at hi⟩
      have hf : φ x = φ (x - unit m 0) := by
        simpa using faceValue_add (B := B) hp (by simpa only [sub_add_cancel] using hx)
      rw [htree _ (mem_union_left _ ht), hf, sub_self, sub_self]
    · rw [show φ x = _ from faceValue_eq hℓm hx hp]
      simp only [φ, faceValue, ite_eq_right hp, sub_zero, sub_self]
  have hc (μ ν : Fin 4) (x : Site m) :
      circG (Function.curry C) μ ν x = circG (Function.curry B) μ ν x := by
    change circG (Function.curry B - grad φ) μ ν x = _
    rw [circG_sub, circG_grad, sub_zero]
  have hk' (i) := (hk i).trans (show k ≤ 2 * k by omega)
  have h := entry_poincare_box (hℓm 0) (hℓm 1) (hk' 0) (hk' 1) (by omega) hs he
  simpa only [hc, Nat.cast_mul, Nat.cast_ofNat, curvatureEnergy_eq_sum_lt,
    bondCurvature_eq_circG] using h

include hℓm hsupp htree in
/-- On crossing bonds undo the entry gauge, counting four bonds entering and four leaving each site
(Core, `lem:axial-poincare`). -/
private theorem crossing_le [NormedSpace ℝ E] (hk : ∀ i, ℓv i ≤ k) (hk₁ : 1 ≤ k) :
    ∑ b ∈ (bondsIn (Cubes.box x₀ ℓv))ᶜ, ‖B b‖ ^ 2 ≤ 288 * (k : ℝ) ^ 5 * curvatureEnergy B := by
  let φ := faceValue x₀ ℓv B
  let C (b : Fin 4 × Site m) := B b - grad φ b.1 b.2
  let V (x : Site m) := ‖φ x‖ ^ 2
  have he (b : Fin 4 × Site m) : C b + φ (b.2 + unit m b.1) + -φ b.2 = B b := by
    unfold C grad
    abel
  have hh : ∑ b : Fin 4 × Site m, V (b.2 + unit m b.1) = 4 * ∑ y, V y := by
    rw [Fintype.sum_prod_type]
    simp [show ∀ i, ∑ x, V (x + unit m i) = ∑ y, V y from
      fun i ↦ Equiv.sum_comp (Equiv.addRight (unit m i)) V]
  have ht : ∑ b : Fin 4 × Site m, V b.2 = 4 * ∑ y, V y := by simp [Fintype.sum_prod_type]
  have hφ := sum_faceValue_sq_le hℓm hsupp htree hk
  have hc := entry_sub_grad_le hℓm hsupp htree hk hk₁
  have hpow := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show 1 ≤ (k : ℝ) by exact_mod_cast hk₁) (show 4 ≤ 5 by decide))
    (curvatureEnergy_nonneg B)
  calc
    _ ≤ ∑ b, 3 * (‖C b‖ ^ 2 + V (b.2 + unit m b.1) + V b.2) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (subset_univ (bondsIn (Cubes.box x₀ ℓv))ᶜ) (fun _ _ _ ↦ by unfold V; positivity))
      refine sum_le_sum fun b _ ↦ ?_
      simpa only [he, norm_neg] using Cochain.norm_add3_sq (C b) (φ (b.2 + unit m b.1)) (-φ b.2)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, hh, ht]
      change ∑ b, ‖C b‖ ^ 2 ≤ _ at hc
      change ∑ y, V y ≤ _ at hφ
      linarith only [hφ, hc, hpow]

include hℓm hsupp htree in
/-- Combine the interior and crossing estimates at scale `k` in standard coordinates
(Core, `lem:axial-poincare`). -/
private theorem sum_norm_sq_le_of_axial_gauge [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hk : ∀ i, ℓv i ≤ k) :
    ∑ b, ‖B b‖ ^ 2 ≤ 292 * (k : ℝ) ^ 5 * curvatureEnergy B := by
  have hD := curvatureEnergy_nonneg B
  obtain hQ | hQ := (Cubes.box x₀ ℓv).eq_empty_or_nonempty
  · have hz (b) : B b = 0 := by
      by_contra hn
      simpa only [hQ, notMem_empty, or_self] using hsupp b hn
    simpa only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero] using
      mul_nonneg (show 0 ≤ 292 * (k : ℝ) ^ 5 by positivity) hD
  obtain ⟨y, hy⟩ := hQ
  have hk₁ := (mem_box_iff_val.mp hy 0).trans_le (hk 0)
  have hint := axial_poincare_box hℓm hk (B := B) (x₀ := x₀)
    (fun b hb ↦ htree b (mem_union_left _ hb))
  rw [← sum_add_sum_compl (bondsIn (Cubes.box x₀ ℓv))]
  calc
    _ ≤ 4 * (k : ℝ) ^ 5 * curvatureEnergy B + 288 * k ^ 5 * curvatureEnergy B := by
      refine add_le_add (hint.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        (crossing_le hℓm hsupp htree hk ((Nat.zero_le _).trans_lt hk₁))
      rw [← curvatureEnergyOn_univ]
      exact curvatureEnergyOn_mono B (plaquettesIn_mono (subset_univ _))
    _ = _ := by ring

/-- **Poincaré inequality for the gauge tree of a box** (Core, `lem:axial-poincare`).
All sides are shorter than the period and have at most `k` sites. This bound uses the
actual side bound `k`, with no auxiliary scale. The sum includes precisely the plaquettes
incident to the box. -/
theorem sum_norm_sq_le_of_gaugeTree [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (r : LatticeSymm m) (hℓm : ∀ i, ℓv i < m) (hk : ∀ i, ℓv i ≤ k)
    (hsupp : ∀ b, B b ≠ 0 → b.2 ∈ Cubes.box x₀ ℓv ∨ b.2 + unit m b.1 ∈ Cubes.box x₀ ℓv)
    (htree : ∀ b ∈ gaugeTree r (Cubes.box x₀ ℓv), B b = 0) :
    ∑ b, ‖B b‖ ^ 2 ≤ 292 * (k : ℝ) ^ 5 *
      curvatureEnergyOn B ((plaquettesIn univ).filter fun p ↦
        ¬Disjoint (plaqCorners p.1 p.2.1 p.2.2) (Cubes.box x₀ ℓv)) := by
  let Q := Cubes.box x₀ ℓv
  let C := r.fieldEquiv E B
  have ht (b) (hb : b ∈ axialTree (Q.image r.site) ∪ axialRoot (Q.image r.site)) : C b = 0 := by
    have hz := htree (r.preBond b) (mem_gaugeTree.mpr (by rwa [r.imageBond_preBond]))
    simp [C, r.fieldEquiv_apply_signed, hz]
  have hs (b) (hb : C b ≠ 0) : b.2 ∈ Q.image r.site ∨ b.2 + unit m b.1 ∈ Q.image r.site := by
    have hn : B (r.preBond b) ≠ 0 := fun hz ↦ hb (by simp [C, r.fieldEquiv_apply_signed, hz])
    obtain ⟨x, hx, hxQ⟩ : ∃ x ∈ bondEnds (r.preBond b), x ∈ Q := by
      rcases hsupp _ hn with h | h
      · exact ⟨_, mem_bondEnds.mpr (Or.inl rfl), h⟩
      · exact ⟨_, mem_bondEnds.mpr (Or.inr rfl), h⟩
    have hmem : r.site x ∈ bondEnds b := by
      simpa only [r.imageBond_preBond] using
        (show r.site x ∈ bondEnds (r.imageBond (r.preBond b)) by
          rw [r.bondEnds_imageBond]; exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩)
    rcases mem_bondEnds.mp hmem with h | h
    · exact Or.inl (mem_image.mpr ⟨x, hxQ, h⟩)
    · exact Or.inr (mem_image.mpr ⟨x, hxQ, h⟩)
  unfold Q at ht hs
  rw [r.image_site_box] at ht hs
  have h := sum_norm_sq_le_of_axial_gauge (fun i ↦ hℓm (r.perm.symm i)) hs ht
    (fun i ↦ hk (r.perm.symm i))
  unfold C at h
  rw [r.sum_norm_sq_fieldEquiv, r.curvatureEnergy_fieldEquiv] at h
  rw [curvatureEnergyOn_filter_of_support hsupp, curvatureEnergyOn_univ]
  exact h

/-- **Axial Poincaré inequality with crossing bonds** (Core, second assertion of
`lem:axial-poincare`, used in `prop:box-denominator`). Each side has at most `ℓ / 16`
sites and is shorter than the period. The form is zero off the bonds meeting the box
and on `G_r`, including the joining bond from the predecessor of the lower corner in
direction `0` in the coordinates of `r`. Only plaquettes incident to the box are counted. -/
theorem axial_poincare_box_of_crossing [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (r : LatticeSymm m) (hℓm : ∀ i, ℓv i < m) (hℓ : ∀ i, ℓv i ≤ ℓ / 16)
    (hsupp : ∀ b, B b ≠ 0 → b.2 ∈ Cubes.box x₀ ℓv ∨ b.2 + unit m b.1 ∈ Cubes.box x₀ ℓv)
    (htree : ∀ b ∈ gaugeTree r (Cubes.box x₀ ℓv), B b = 0) :
    ∑ b, ‖B b‖ ^ 2 ≤ 4 * (ℓ : ℝ) ^ 5 *
      curvatureEnergyOn B ((plaquettesIn univ).filter fun p ↦
        ¬Disjoint (plaqCorners p.1 p.2.1 p.2.2) (Cubes.box x₀ ℓv)) := by
  refine (sum_norm_sq_le_of_gaugeTree r hℓm hℓ hsupp htree).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (curvatureEnergyOn_nonneg B _)
  let k := ℓ / 16
  calc
    292 * (k : ℝ) ^ 5 ≤ 4 * (16 * (k : ℝ)) ^ 5 := by ring_nf; gcongr; norm_num
    _ ≤ _ := by
      have hsize : 16 * (k : ℝ) ≤ ℓ := by exact_mod_cast Nat.mul_div_le ℓ 16
      gcongr

/-- **Axial bound in standard coordinates** (Core, `lem:axial-poincare`, second assertion).
The form vanishes on the axial tree and the bond entering its root. Exterior plaquettes
contribute zero by the support hypothesis. -/
theorem sum_norm_sq_le_of_axialTree_union_axialRoot [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hℓm : ∀ i, ℓv i < m) (hℓ : ∀ i, ℓv i ≤ ℓ / 16)
    (hsupp : ∀ b, B b ≠ 0 → b.2 ∈ Cubes.box x₀ ℓv ∨ b.2 + unit m b.1 ∈ Cubes.box x₀ ℓv)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv) ∪ axialRoot (Cubes.box x₀ ℓv), B b = 0) :
    ∑ b, ‖B b‖ ^ 2 ≤ 4 * (ℓ : ℝ) ^ 5 * curvatureEnergy B := by
  rw [← curvatureEnergyOn_univ, ← curvatureEnergyOn_filter_of_support hsupp]
  refine axial_poincare_box_of_crossing 1 hℓm hℓ hsupp fun b hb ↦ htree b ?_
  have he : (1 : LatticeSymm m).site = id := funext LatticeSymm.one_site
  simpa only [mem_gaugeTree, he, image_id, LatticeSymm.imageBond_one] using hb

end CoreLean.WilsonLoop
