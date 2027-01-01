module

public import CoreLean.WilsonLoop.Proof.MarkedWord

/-!
# Parity of a marked word with one component

The marked factor `𝒳_M` is the tensor product of the group tensors `Y_G` for
`G ∈ 𝔊(M)`. In the case of one component without members, [WL] uses its small even
part and charges the odd part against the odd part of the potentials.

## Main statements

* `MarkedWord.componentCount_eq_one_iff` identifies the sole group in the first case of
  [WL] `prop:marked-size`.
* `MarkedWord.norm_parts_tprod_le_of_componentCount_eq_one` transfers the two bounds of
  `eq:tensor-parity` from that group to the tensor product of the marks.
* `MarkedWord.norm_parts_marked_tprod_le` gives the parity field of
  `MarkedWord.TensorEstimates` on the cutoff domain, including the transport allowance.

## Implementation notes

A component can contain several cubes. The set of **groups** in the product is a
singleton. Inserting the sole factor is then a linear map, so the same map
carries both parts. Its norm bound comes from the projective seminorm on pure tensors.

In `IsArcFamily.groupTensorWeight` the transport exponent is
`c * A * (‖η‖ * Fintype.card (GroupPlace P))`. The length bound of `lem:tensor-size`
and the background bound in `prop:marked-size` allow one unit per cube for this
exponent, leaving decay at rate `κ₁ - 3` for both parts.

## References

[WL] `eq:projective-norm`, `lem:tensor-size`, `lem:tensor-parity`, `eq:tensor-parity`,
`prop:marked-size`.
-/

@[expose] public section

open Finset PiTensorProduct

/-- Insertion of the only factor is contractive for the projective seminorm
([WL] `eq:projective-norm`). -/
theorem PiTensorProduct.norm_subsingletonEquiv_symm_le {𝕜 I : Type*} [NormedField 𝕜]
    [Fintype I] [Subsingleton I] {E : I → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] (i : I) (v : E i) :
    ‖(subsingletonEquiv (R := 𝕜) (s := E) i).symm v‖ ≤ ‖v‖ := by
  rw [subsingletonEquiv_symm_apply]
  refine (projectiveSeminorm_tprod_le _).trans ?_
  rw [Fintype.prod_subsingleton _ i, Function.update_self]

namespace CoreLean.WilsonLoop

/-- Under the linear identification of a one-factor product, each part has norm at most
that of the corresponding part of the factor ([WL] `lem:tensor-parity`). -/
theorem norm_parts_tprod_le_of_subsingleton {I : Type*} [Fintype I] [Subsingleton I]
    {E : I → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    {X : Type*} [Neg X] (i : I) (Y : ∀ j, X → E j) (x : X) :
    ‖evenPart (fun y ↦ tprodL ℂ fun j ↦ Y j y) x‖ ≤ ‖evenPart (Y i) x‖ ∧
    ‖oddPart (fun y ↦ tprodL ℂ fun j ↦ Y j y) x‖ ≤ ‖oddPart (Y i) x‖ := by
  let L := subsingletonEquiv (R := ℂ) (s := E) i
  have h : (fun y ↦ tprodL ℂ fun j ↦ Y j y) = L.symm ∘ Y i := by
    funext y
    exact L.eq_symm_apply.mpr (subsingletonEquiv_apply_tprod i (fun j ↦ Y j y))
  rw [h]
  have bound := norm_subsingletonEquiv_symm_le (𝕜 := ℂ) (E := E) i
  simpa only [evenPart_apply, oddPart_apply, Function.comp_apply, map_smul, map_add, map_sub]
    using And.intro (bound (evenPart (Y i) x)) (bound (oddPart (Y i) x))

namespace MarkedWord

variable {n : ℕ} {g : CubeGrid n} {J U : Type*}

section Counts

variable (w : MarkedWord g J U) (s : Finset J)

/-- Each group contributes at least one component to `n(M)` in [WL] `prop:marked-size`. -/
theorem card_le_componentCount : #s ≤ w.componentCount s := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun i _ ↦ card_pos.mpr (w.nonempty i)

/-- In the exceptional count of [WL] `prop:marked-size` there is one group, itself
consisting of one component. -/
theorem componentCount_eq_one_iff :
    w.componentCount s = 1 ↔ ∃ i, s = {i} ∧ #(w.parts i) = 1 := by
  constructor
  · intro hc
    have hs : s.Nonempty := by
      by_contra! he
      simp [componentCount, he] at hc
    have hcard := (w.card_le_componentCount s).trans_eq hc
    obtain ⟨i, rfl⟩ := card_eq_one.mp (hcard.antisymm (card_pos.mpr hs))
    exact ⟨i, rfl, by simpa only [componentCount, sum_singleton] using hc⟩
  · rintro ⟨i, rfl, hi⟩
    simpa only [componentCount, sum_singleton] using hi

end Counts

variable [DecidableEq U] (w : MarkedWord g J U) (s : Finset J)
  {E : J → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

/-- **The first case of [WL] `prop:marked-size`.** The bounds of `eq:tensor-parity`
with the transport exponential already absorbed pass from a group without members
to the tensor of the whole marked set when its component count is one. -/
theorem norm_parts_tprod_le_of_componentCount_eq_one {X : Type*} [Neg X]
    (Y : ∀ i, X → E i) (x : X) (r e κ₁ : ℝ)
    (ht : w.touched s = ∅) (hc : w.componentCount s = 1)
    (hY : ∀ i ∈ s, w.members i = ∅ → #(w.parts i) = 1 →
      ‖evenPart (Y i) x‖ ≤ e * Real.exp (-(κ₁ - 3) * #(w.cubes i)) ∧
      ‖oddPart (Y i) x‖ ≤ (r + e) * Real.exp (-(κ₁ - 3) * #(w.cubes i))) :
    ‖evenPart (fun y ↦ tprodL ℂ fun i : s ↦ Y i y) x‖ ≤
      e * Real.exp (-(κ₁ - 3) * w.cubeCount s) ∧
    ‖oddPart (fun y ↦ tprodL ℂ fun i : s ↦ Y i y) x‖ ≤
      (r + e) * Real.exp (-(κ₁ - 3) * w.cubeCount s) := by
  obtain ⟨i, rfl, hi⟩ := (w.componentCount_eq_one_iff s).mp hc
  rw [touched, singleton_biUnion] at ht
  obtain ⟨he, ho⟩ := hY i (mem_singleton_self i) ht hi
  obtain ⟨hev, hod⟩ := norm_parts_tprod_le_of_subsingleton
    (I := ↥({i} : Finset J)) ⟨i, mem_singleton_self i⟩ (fun j ↦ Y j) x
  rw [cubeCount, sum_singleton]
  exact ⟨hev.trans he, hod.trans ho⟩

/-- Absorb the transport exponential of [WL] `lem:tensor-size` into the decay in
`prop:marked-size`. The bound itself forces the amplitude to be nonnegative. -/
theorem norm_le_mul_exp_of_transport_le {V : Type*} [SeminormedAddCommGroup V]
    {v : V} {a b κ₁ m : ℝ} (ha : a ≤ m)
    (hv : ‖v‖ ≤ b * (Real.exp a * Real.exp (-(κ₁ - 2) * m))) :
    ‖v‖ ≤ b * Real.exp (-(κ₁ - 3) * m) := by
  rw [← Real.exp_add] at hv
  have hb := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hv) (Real.exp_pos _)
  refine hv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb)
  linarith only [ha]

/-- The parity field of `TensorEstimates` in [WL] `prop:marked-size` from the individual
bounds of `eq:tensor-parity` with transport exponent `a i l`. For
`IsArcFamily.norm_groupTensor_parity` take `r = 2 * c₀ * ry / ε_H * ϑ` and
`e = tensorEvenConst L Cul c₀ ry ε_H * ϑ ^ 2`.

The individual test uses the bonds in the marked cubes, which for the sole group are
exactly the bonds in the marked union. The group size test on `D.markedBonds i` is separate. -/
theorem norm_parts_marked_tprod_le {T ι P F : Type*} [Fintype T] [AddCommGroup F] [Module ℝ F]
    (K : FluctuationGeometry T ι J g.Idx) (D : FluctuationData T F P ι J E)
    (ν : Seminorm ℝ F) (𝓛 : Set P) (t κ₁ r e : ℝ) (a : J → P → ℝ)
    (hY : ∀ i ∈ s, w.members i = ∅ → #(w.parts i) = 1 → ∀ l ∈ 𝓛,
      ∀ A : T → F, (∀ b ∈ K.bondsIn (K.markedCubes i), ν (A b) < t) →
      a i l ≤ #(w.cubes i) ∧
      ‖evenPart (D.marked i l) A‖ ≤
        e * (Real.exp (a i l) * Real.exp (-(κ₁ - 2) * #(w.cubes i))) ∧
      ‖oddPart (D.marked i l) A‖ ≤
        (r + e) * (Real.exp (a i l) * Real.exp (-(κ₁ - 2) * #(w.cubes i)))) :
    w.touched s = ∅ ∧ w.componentCount s = 1 →
    ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ K.bondsIn (K.markedUnion s), ν (A b) < t) →
      ‖evenPart (fun A ↦ tprodL ℂ fun i : s ↦ D.marked i l A) A‖ ≤
        e * Real.exp (-(κ₁ - 3) * w.cubeCount s) ∧
      ‖oddPart (fun A ↦ tprodL ℂ fun i : s ↦ D.marked i l A) A‖ ≤
        (r + e) * Real.exp (-(κ₁ - 3) * w.cubeCount s) := by
  rintro ⟨ht, hc⟩ l hl A hA
  refine w.norm_parts_tprod_le_of_componentCount_eq_one s (fun i ↦ D.marked i l)
    A r e κ₁ ht hc ?_
  intro i hi hm hp
  have hsub := FluctuationGeometry.markedCubes_subset_markedUnion (K := K) hi
  obtain ⟨ha, he, ho⟩ := hY i hi hm hp l hl A fun b hb ↦
    hA b (FluctuationGeometry.bondsIn_mono hsub hb)
  exact ⟨norm_le_mul_exp_of_transport_le ha he, norm_le_mul_exp_of_transport_le ha ho⟩

end MarkedWord

end CoreLean.WilsonLoop
