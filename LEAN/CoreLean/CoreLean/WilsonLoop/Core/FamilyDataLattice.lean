module

public import CoreLean.WilsonLoop.Core.NewTermDefined

/-!
# The boundary terms on the lattice of the label and on the lattice of the sequence

Core, `def:label`, `def:other-terms`(ii): the conditions on the domain of a boundary term are stated for the family cut to the support of the label, on the lattice of a sequence, whose size is written
differently. These are the passages back to the family of the label for the arguments of one configuration.

* `BoundaryFamily.ReadsOn.mem_castGrid_cut_ofCurrent`: the domain.
* `BoundaryFamily.isRotation_castGrid_cut`, `BoundaryFamily.isBoundaryField_castGrid_cut`: the rotations and the boundary fields.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {n n' j : ℕ} [NeZero n] [NeZero n'] {P : Type*} {π : CubeGrid n} {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {W : Finset (Site n)}
  {X : Finset π.Idx}

/-- **The domain of the cut term at the pair of a configuration with its current**, for a rotation which is `1` off the support of the label. -/
theorem BoundaryFamily.ReadsOn.mem_castGrid_cut_ofCurrent (hR : B.ReadsOn 𝒟 W) (hX : X ∈ 𝒟) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx}
    (hXX : SameCubes e π' X X') (a : ℂ) (hG : G.LieInput) (R : Config N n) (F : ScaleForms N n) (p : P) {r : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hr : ∀ x ∉ W, r x = 1) (h : Fin j → Form1 N n) :
    (pairRestrict (((B.cut W).castGrid e π' hs).support X') (R.cast e, current a hG (R.cast e)), (fun x : Site n' => r (x.cast e.symm)), fun i : Fin j => Form1.cast e (h i)) ∈
        ((B.cut W).castGrid e π' hs).domain X' (fun l => Form1.cast e (F l)) p ↔
      (PairOn.ofCurrent a hG (B.support X) R, r, h) ∈ B.domain X F p := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hXX.eq
  have hc : cutRot W r = r := funext fun x => by
    by_cases hx : x ∈ W
    · exact cutRot_of_mem hx
    · exact (ite_eq_right hx).trans (hr x hx).symm
  have h1 := (hR.cut_iff hX (PairOn.ofCurrent a hG (B.support X') R) F p r h).1
  rw [hc] at h1
  exact h1

/-- **The rotations for the cut term** are those on the support in the label. -/
theorem BoundaryFamily.isRotation_castGrid_cut (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx} (hXX : SameCubes e π' X X') {Λ : ℕ → Finset (Site n)} {ρ : BoundaryRadii}
    {r : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : IsRotation G Λ ρ j (B.support X ∩ W) r) :
    IsRotation G (fun l => (Λ l).image (Site.cast e)) ρ j (((B.cut W).castGrid e π' hs).support X') fun x : Site n' => r (x.cast e.symm) := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hXX.eq
  have hΛ : (fun l => (Λ l).image (Site.cast (rfl : n = n))) = Λ := funext fun l => Finset.image_id
  rw [hΛ]
  exact h

/-- **The boundary fields for the cut term** are those on the bonds in the label. -/
theorem BoundaryFamily.isBoundaryField_castGrid_cut {geo : BoundaryGeometry π} (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx} (hXX : SameCubes e π' X X')
    {S : ℕ → Set (Fin 4 × Site n)} {ρ : BoundaryRadii} {h : Fin j → Form1 N n} (hh : IsBoundaryField G ρ j ((geo.cut W).boundaryBondsIn S (B.support X ∩ W)) h) :
    IsBoundaryField G ρ j (((geo.cut W).castGrid e π' hs).boundaryBondsIn (fun l => {b : Fin 4 × Site n' | (b.1, b.2.cast e.symm) ∈ S l}) (((B.cut W).castGrid e π' hs).support X'))
      fun i : Fin j => Form1.cast e (h i) := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hXX.eq
  exact hh

omit [NeZero N] [NeZero n] in
/-- A rotation with a margin is one with a larger margin. -/
theorem IsRotation.mono_margin {Λ : ℕ → Finset (Site n)} {rot fld : ℕ → ℝ} (h0 : ∀ i, 1 ≤ i → i ≤ j → 0 ≤ rot i) {lam lam' : ℝ} (hl : lam ≤ lam') {Y : Finset (Site n)}
    {r : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : IsRotation G Λ ⟨rot, lam, fld⟩ j Y r) : IsRotation G Λ ⟨rot, lam', fld⟩ j Y r := fun x hx =>
  ⟨(h x hx).1, fun i h1 h2 h3 h4 => ((h x hx).2 i h1 h2 h3 h4).mono
    (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (h0 i h1 h2)) (pow_nonneg (by norm_num) _)) 1)⟩

omit [NeZero N] [NeZero n] in
/-- A boundary field with a margin is one with a larger margin. -/
theorem IsBoundaryField.mono_margin {rot fld : ℕ → ℝ} (h0 : ∀ i, 1 ≤ i → i ≤ j → 0 ≤ fld i) {lam lam' : ℝ} (hl : lam ≤ lam') {S : ℕ → Set (Fin 4 × Site n)} {h : Fin j → Form1 N n}
    (hh : IsBoundaryField G ⟨rot, lam, fld⟩ j S h) : IsBoundaryField G ⟨rot, lam', fld⟩ j S h := fun i μ x hx =>
  ⟨(hh i μ x hx).1, (hh i μ x hx).2.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hl (pow_nonneg (by norm_num) _)) 1) (h0 (i + 1) (Nat.succ_pos _) i.2)) two_pos.le)⟩

end CoreLean.WilsonLoop

end
