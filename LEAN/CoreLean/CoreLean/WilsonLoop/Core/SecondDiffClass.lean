module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValue
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

/-!
# The calculus of second differences `DC(m)`

In the proof of `lem:infrared` (the logarithm of a lattice bubble), the Balaban supplement controls
functions `F(ℓ, ξ)` of a loop momentum `ℓ` and a step `ξ` through the class `DC(m)`
("A calculus of second differences"): on a region of pairs `(ℓ, ξ)`, `F ∈ DC(m)` if
* `|F(ℓ, ξ)| ≤ C |ℓ|^m`,
* `|F(ℓ, ξ) - F(ℓ, 0)| ≤ C |ξ| |ℓ|^(m-1)`, and
* `|Δ²F| ≤ C |ξ|² |ℓ|^(m-2)`, where `Δ²F = F(ℓ, ξ) + F(ℓ, -ξ) - 2 F(ℓ, 0)`,

for an integer `m`, possibly negative.  The classes are stable under sums, products (by
`eq:product-difference`) and reciprocals of functions bounded below by `c |ℓ|^m`, which go into
`DC(-m)`; on bounded regions `DC(m) ⊂ DC(m')` for `m' ≤ m`.  This file sets up the classes on an
arbitrary region `S` of pairs, with explicit constants, and their calculus.

## Main definitions

* `CoreLean.WilsonLoop.IsSecondDiffRegion S`: the region `S` of pairs `(ℓ, ξ)` is symmetric in
  the step, contains the zero step, and lies where `‖ℓ‖ > 0`.  The regions of the source,
  `{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` and `{|ℓ| ≥ r, |ξ| ≤ ρ}`, are such regions
  (`isSecondDiffRegion_inner`, `isSecondDiffRegion_outer`).
* `CoreLean.WilsonLoop.SecondDiffClassWith C m S F`: `F ∈ DC(m)` on `S` with the constant `C`.
* `CoreLean.WilsonLoop.SecondDiffClass m S F`: `F ∈ DC(m)` on `S` for some constant; the closure
  lemmas hold for it too (`SecondDiffClass.add`, `SecondDiffClass.mul`, `SecondDiffClass.inv`, ...).

## Main statements

* `SecondDiffClassWith.add`, `SecondDiffClassWith.neg`, `SecondDiffClassWith.sub`,
  `SecondDiffClassWith.const_smul`, `SecondDiffClassWith.sum`: the classes are vector spaces.
* `SecondDiffClassWith.smul`, `SecondDiffClassWith.mul`: `DC(m₁) · DC(m₂) ⊂ DC(m₁ + m₂)`, by the
  product rule `secondCentralDiff_smul` (`eq:product-difference`).
* `SecondDiffClassWith.inv`, `SecondDiffClassWith.div`: if `F ∈ DC(m)` and `|F| ≥ c |ℓ|^m`, then
  `1/F ∈ DC(-m)`, by `secondCentralDiff_inv_apply`.
* `SecondDiffClassWith.of_le_of_norm_le`: `DC(m) ⊂ DC(m')` for `m' ≤ m` where `|ℓ| ≤ R`;
  `SecondDiffClassWith.of_le_of_le_norm`: `DC(m) ⊂ DC(m')` for `m ≤ m'` where `|ℓ| ≥ r > 0`.
* `secondDiffClassWith_const_step`, `secondDiffClassWith_const`: functions of `ℓ` alone.
* `secondDiffClassWith_bilin_add`, `secondDiffClassWith_norm_add_sq`: `B(ℓ + ξ, ℓ + ξ)` and
  `|ℓ + ξ|²` are in `DC(2)` on `|ξ| ≤ |ℓ|/2`.
* `SecondDiffClassWith.of_fderiv`, `SecondDiffClassWith.of_contDiffAt`: the bounds on the
  differences from bounds on the first two derivatives in the step, on the balls `|v| ≤ |ξ|`
  (the mean value theorem, "Bounds on N").

## Implementation notes

The functions are curried, `F : E → X → V`, with `F ℓ` the function of the step, so that
`Δ²F = secondCentralDiff ξ (F ℓ) 0`; the momentum `ℓ` and the step `ξ` may live in different
seminormed groups, and the values in any seminormed group (a normed ring or field for products
and reciprocals).  The three bounds are required at every point of `S`; on a region
(`IsSecondDiffRegion`) the bound on `|F|` then holds at `(ℓ, 0)` and the bound on the first
difference at `(ℓ, -ξ)`, as the product and reciprocal rules use.  The bounds mean the source's
only where `‖ℓ‖ > 0`, since `zpow` is totalised at `0`.  The constants of the closure lemmas are
explicit and not optimised: `4 C₁ C₂` for products and `3 C² / c³` for reciprocals.  The bridge
from derivatives gives the second difference with the constant `1` where the source has `2`
(`Convex.norm_secondCentralDiff_le_of_lipschitzOnWith`).

## References

* Balaban supplement (`BALABAN_SUPPLEMENT.tex`), proof of `lem:infrared`: "Bounds on N",
  "A calculus of second differences", `eq:product-difference`.
-/

open Metric fwdDiff
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {E X V : Type*} [SeminormedAddCommGroup E]

section Seminormed

variable [SeminormedAddCommGroup X] [SeminormedAddCommGroup V]

/-! ### Regions -/

section Region

/-- **A region for the calculus of second differences** (Balaban supplement, proof of
`lem:infrared`): a set `S` of pairs `(ℓ, ξ)` of a momentum and a step which is symmetric in the
step, contains the zero step with every pair, and avoids `ℓ = 0`. -/
structure IsSecondDiffRegion (S : Set (E × X)) : Prop where
  /-- The region is symmetric in the step. -/
  neg_mem : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → (ℓ, -ξ) ∈ S
  /-- The region contains the zero step with every pair. -/
  zero_mem : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → (ℓ, 0) ∈ S
  /-- The region lies where `‖ℓ‖ > 0`. -/
  norm_pos : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → 0 < ‖ℓ‖

/-- The region `{(ℓ, ξ) : ℓ ∈ A, |ξ| ≤ ρ(ℓ)}`, for a set `A` of nonzero momenta. -/
theorem isSecondDiffRegion_setOf_norm_le {A : Set E} (hA : ∀ ℓ ∈ A, 0 < ‖ℓ‖) (ρ : E → ℝ) :
    IsSecondDiffRegion {p : E × X | p.1 ∈ A ∧ ‖p.2‖ ≤ ρ p.1} where
  neg_mem _ _ h := by simpa using h
  zero_mem _ _ h := ⟨h.1, by simpa using (norm_nonneg _).trans h.2⟩
  norm_pos _ _ h := hA _ h.1

/-- **The inner region** `{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` of the proof of `lem:infrared`. -/
theorem isSecondDiffRegion_inner (R : ℝ) :
    IsSecondDiffRegion {p : E × X | 0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2} where
  neg_mem _ _ h := by simpa using h
  zero_mem _ _ h := ⟨h.1, h.2.1, by simpa using (norm_nonneg _).trans h.2.2⟩
  norm_pos _ _ h := h.1

/-- **The outer region** `{|ℓ| ≥ r, |ξ| ≤ ρ}`, `r > 0`, of the proof of `lem:infrared` (there
`r = π/2`, `ρ = π/16`). -/
theorem isSecondDiffRegion_outer {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    IsSecondDiffRegion {p : E × X | r ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ ρ} where
  neg_mem _ _ h := by simpa using h
  zero_mem _ _ h := ⟨h.1, by simpa using (norm_nonneg _).trans h.2⟩
  norm_pos _ _ h := hr.trans_le h.1

namespace IsSecondDiffRegion

variable {S T : Set (E × X)}

/-- The intersection of two regions is a region. -/
theorem inter (hS : IsSecondDiffRegion S) (hT : IsSecondDiffRegion T) : IsSecondDiffRegion
    (S ∩ T) where
  neg_mem _ _ h := ⟨hS.neg_mem h.1, hT.neg_mem h.2⟩
  zero_mem _ _ h := ⟨hS.zero_mem h.1, hT.zero_mem h.2⟩
  norm_pos _ _ h := hS.norm_pos h.1

/-- A region restricted to the momenta in a set `A`, such as the torus `[-π, π]⁴`. -/
theorem inter_preimage_fst (hS : IsSecondDiffRegion S) (A : Set E) :
    IsSecondDiffRegion (S ∩ Prod.fst ⁻¹' A) where
  neg_mem _ _ h := ⟨hS.neg_mem h.1, h.2⟩
  zero_mem _ _ h := ⟨hS.zero_mem h.1, h.2⟩
  norm_pos _ _ h := hS.norm_pos h.1

end IsSecondDiffRegion

end Region

/-! ### The classes `DC(m)` -/

section Defs

/-- **The class `DC(m)` with the constant `C`** (Balaban supplement, proof of `lem:infrared`,
"A calculus of second differences"): on the region `S`,
`|F(ℓ, ξ)| ≤ C |ℓ|^m`, `|F(ℓ, ξ) - F(ℓ, 0)| ≤ C |ξ| |ℓ|^(m-1)` and
`|Δ²F| ≤ C |ξ|² |ℓ|^(m-2)`, with `Δ²F = F(ℓ, ξ) + F(ℓ, -ξ) - 2 F(ℓ, 0)`.  It is the source's
class where `0 < ‖ℓ‖` (on a region, `IsSecondDiffRegion`): elsewhere Lean's `zpow` is
totalised at `0` (`0 ^ m = 0` for `m ≠ 0`), and the bounds do not mean the source's. -/
structure SecondDiffClassWith (C : ℝ) (m : ℤ) (S : Set (E × X)) (F : E → X → V) : Prop where
  /-- `|F(ℓ, ξ)| ≤ C |ℓ|^m`. -/
  norm_le : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖F ℓ ξ‖ ≤ C * ‖ℓ‖ ^ m
  /-- `|F(ℓ, ξ) - F(ℓ, 0)| ≤ C |ξ| |ℓ|^(m-1)`. -/
  norm_sub_le : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖F ℓ ξ - F ℓ 0‖ ≤ C * ‖ξ‖ * ‖ℓ‖ ^ (m - 1)
  /-- `|F(ℓ, ξ) + F(ℓ, -ξ) - 2 F(ℓ, 0)| ≤ C |ξ|² |ℓ|^(m-2)`. -/
  norm_secondCentralDiff_le : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S →
    ‖secondCentralDiff ξ (F ℓ) 0‖ ≤ C * ‖ξ‖ ^ 2 * ‖ℓ‖ ^ (m - 2)

/-- **The class `DC(m)`** (Balaban supplement, proof of `lem:infrared`, "A calculus of second
differences"): `F ∈ DC(m)` on the region `S` with some constant (`SecondDiffClassWith`). -/
def SecondDiffClass (m : ℤ) (S : Set (E × X)) (F : E → X → V) : Prop :=
  ∃ C, SecondDiffClassWith C m S F

/-- A class with a constant is a class. -/
theorem SecondDiffClassWith.secondDiffClass {C : ℝ} {m : ℤ} {S : Set (E × X)} {F : E → X → V}
    (h : SecondDiffClassWith C m S F) : SecondDiffClass m S F :=
  ⟨C, h⟩

end Defs

namespace SecondDiffClassWith

/-! ### Basic properties -/

section Basic

variable {C C₁ C₂ : ℝ} {m : ℤ} {S T : Set (E × X)} {F G : E → X → V} {ℓ : E} {ξ : X}

/-- The constant of `DC(m)` on a region is nonnegative if the region is nonempty. -/
theorem nonneg (hS : IsSecondDiffRegion S) (hF : SecondDiffClassWith C m S F) (h :
    (ℓ, ξ) ∈ S) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF.norm_le h))
    (zpow_pos (hS.norm_pos h) m)

/-- The bound on `|F|` at the zero step, `|F(ℓ, 0)| ≤ C |ℓ|^m`. -/
theorem norm_zero_step_le (hS : IsSecondDiffRegion S) (hF : SecondDiffClassWith C m S F) (h :
    (ℓ, ξ) ∈ S) :
    ‖F ℓ 0‖ ≤ C * ‖ℓ‖ ^ m :=
  hF.norm_le (hS.zero_mem h)

/-- The bound on the first difference in the step `-ξ`,
`|F(ℓ, -ξ) - F(ℓ, 0)| ≤ C |ξ| |ℓ|^(m-1)`. -/
theorem norm_sub_le_of_neg_step (hS : IsSecondDiffRegion S) (hF : SecondDiffClassWith C m S F) (h :
    (ℓ, ξ) ∈ S) :
    ‖F ℓ (-ξ) - F ℓ 0‖ ≤ C * ‖ξ‖ * ‖ℓ‖ ^ (m - 1) := by
  simpa using hF.norm_sub_le (hS.neg_mem h)

/-- The bound on the forward difference, `|Δ⁺F| ≤ C |ξ| |ℓ|^(m-1)`. -/
theorem norm_fwdDiff_le (hF : SecondDiffClassWith C m S F) (h : (ℓ, ξ) ∈ S) :
    ‖Δ_[ξ] (F ℓ) 0‖ ≤ C * ‖ξ‖ * ‖ℓ‖ ^ (m - 1) := by
  simpa [fwdDiff] using hF.norm_sub_le h

/-- The bound on the backward difference, `|Δ⁻F| ≤ C |ξ| |ℓ|^(m-1)`. -/
theorem norm_fwdDiff_neg_le (hS : IsSecondDiffRegion S) (hF : SecondDiffClassWith C m S F)
    (h : (ℓ, ξ) ∈ S) : ‖Δ_[-ξ] (F ℓ) 0‖ ≤ C * ‖ξ‖ * ‖ℓ‖ ^ (m - 1) := by
  simpa [fwdDiff] using hF.norm_sub_le_of_neg_step hS h

/-- The class on a region restricts to a smaller set. -/
theorem mono (hF : SecondDiffClassWith C m S F) (hTS : T ⊆ S) : SecondDiffClassWith C m T F where
  norm_le _ _ h := hF.norm_le (hTS h)
  norm_sub_le _ _ h := hF.norm_sub_le (hTS h)
  norm_secondCentralDiff_le _ _ h := hF.norm_secondCentralDiff_le (hTS h)

/-- A larger constant. -/
theorem weaken (hF : SecondDiffClassWith C₁ m S F)
    (hC : C₁ ≤ C₂) : SecondDiffClassWith C₂ m S F where
  norm_le _ _ h := (hF.norm_le h).trans (by gcongr)
  norm_sub_le _ _ h := (hF.norm_sub_le h).trans (by gcongr)
  norm_secondCentralDiff_le _ _ h := (hF.norm_secondCentralDiff_le h).trans (by gcongr)

/-- `DC(m)` on a region depends only on the values on the region. -/
theorem congr (hS : IsSecondDiffRegion S) (hF : SecondDiffClassWith C m S F)
    (hFG : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → F ℓ ξ = G ℓ ξ) : SecondDiffClassWith C m S G where
  norm_le _ _ h := hFG h ▸ hF.norm_le h
  norm_sub_le _ _ h := hFG h ▸ hFG (hS.zero_mem h) ▸ hF.norm_sub_le h
  norm_secondCentralDiff_le ℓ ξ h := by
    have := hF.norm_secondCentralDiff_le h
    simp only [secondCentralDiff_apply, zero_add, zero_sub] at this ⊢
    rwa [hFG h, hFG (hS.neg_mem h), hFG (hS.zero_mem h)] at this

/-! ### Sums -/

/-- The zero function is in `DC(m)` with the constant `0`. -/
theorem zero : SecondDiffClassWith 0 m S fun (_ : E) (_ : X) ↦ (0 : V) where
  norm_le _ _ _ := by simp
  norm_sub_le _ _ _ := by simp
  norm_secondCentralDiff_le _ _ _ := by simp

/-- **Sums of the classes `DC(m)`** (Balaban supplement, proof of `lem:infrared`, "A calculus
of second differences"), with the constant `C₁ + C₂`. -/
theorem add (hF : SecondDiffClassWith C₁ m S F) (hG : SecondDiffClassWith C₂ m S G) :
    SecondDiffClassWith (C₁ + C₂) m S fun ℓ ξ ↦ F ℓ ξ + G ℓ ξ where
  norm_le _ _ h := (norm_add_le _ _).trans <| (add_le_add (hF.norm_le h) (hG.norm_le h)).trans_eq
    (add_mul ..).symm
  norm_sub_le _ _ h := by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans <| (add_le_add (hF.norm_sub_le h) (hG.norm_sub_le h)).trans_eq
      (by ring)
  norm_secondCentralDiff_le ℓ ξ h := by
    change ‖secondCentralDiff ξ (F ℓ + G ℓ) 0‖ ≤ _
    rw [secondCentralDiff_add, Pi.add_apply]
    exact (norm_add_le _ _).trans <| (add_le_add (hF.norm_secondCentralDiff_le h)
      (hG.norm_secondCentralDiff_le h)).trans_eq (by ring)

/-- Negatives, with the same constant. -/
theorem neg (hF : SecondDiffClassWith C m S F) : SecondDiffClassWith C m S fun ℓ ξ ↦ -F ℓ ξ where
  norm_le _ _ h := by simpa using hF.norm_le h
  norm_sub_le _ _ h := by
    rw [neg_sub_neg, norm_sub_rev]
    exact hF.norm_sub_le h
  norm_secondCentralDiff_le ℓ ξ h := by
    change ‖secondCentralDiff ξ (-F ℓ) 0‖ ≤ _
    simpa using hF.norm_secondCentralDiff_le h

/-- Differences, with the constant `C₁ + C₂`. -/
theorem sub (hF : SecondDiffClassWith C₁ m S F) (hG : SecondDiffClassWith C₂ m S G) :
    SecondDiffClassWith (C₁ + C₂) m S fun ℓ ξ ↦ F ℓ ξ - G ℓ ξ := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- **Finite sums of the classes `DC(m)`** (Balaban supplement, proof of `lem:infrared`, "A
calculus of second differences"), with the constant `∑ i ∈ s, C i`. -/
theorem sum {ι : Type*} (s : Finset ι) {C : ι → ℝ} {F : ι → E → X → V}
    (hF : ∀ i ∈ s, SecondDiffClassWith (C i) m S (F i)) :
    SecondDiffClassWith (∑ i ∈ s, C i) m S fun ℓ ξ ↦ ∑ i ∈ s, F i ℓ ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : SecondDiffClassWith 0 m S fun (_ : E) (_ : X) ↦ (0 : V))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Scalar multiples by `a`, with the constant `‖a‖ C`. -/
theorem const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 V] [IsBoundedSMul 𝕜 V]
    (hF : SecondDiffClassWith C m S F) (a : 𝕜) :
    SecondDiffClassWith (‖a‖ * C) m S fun ℓ ξ ↦ a • F ℓ ξ where
  norm_le _ _ h := (norm_smul_le _ _).trans <| by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hF.norm_le h) (norm_nonneg _)
  norm_sub_le _ _ h := by
    rw [← smul_sub]
    refine (norm_smul_le _ _).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hF.norm_sub_le h).trans_eq (by ring)) (norm_nonneg _)
  norm_secondCentralDiff_le ℓ ξ h := by
    change ‖secondCentralDiff ξ (a • F ℓ) 0‖ ≤ _
    rw [secondCentralDiff_const_smul, Pi.smul_apply]
    refine (norm_smul_le _ _).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hF.norm_secondCentralDiff_le h).trans_eq (by ring))
      (norm_nonneg _)

end Basic

/-! ### Products -/

section Product

variable {𝕜 : Type*} [SeminormedRing 𝕜] {C₁ C₂ : ℝ} {m₁ m₂ : ℤ} {S : Set (E × X)}

/-- **Products of the classes `DC(m)`** (Balaban supplement, proof of `lem:infrared`, by
`eq:product-difference`): if `f ∈ DC(m₁)` with the constant `C₁` and `F ∈ DC(m₂)` with the
constant `C₂`, then `f • F ∈ DC(m₁ + m₂)` with the constant `4 C₁ C₂`. -/
theorem smul [Module 𝕜 V] [IsBoundedSMul 𝕜 V] {f : E → X → 𝕜} {F : E → X → V}
    (hS : IsSecondDiffRegion S) (hf : SecondDiffClassWith C₁ m₁ S f)
    (hF : SecondDiffClassWith C₂ m₂ S F) :
    SecondDiffClassWith (4 * C₁ * C₂) (m₁ + m₂) S fun ℓ ξ ↦ f ℓ ξ • F ℓ ξ := by
  have hC {ℓ : E} {ξ : X} (h : (ℓ, ξ) ∈ S) : 0 ≤ C₁ * C₂ :=
    mul_nonneg (hf.nonneg hS h) (hF.nonneg hS h)
  refine ⟨fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_⟩
  · -- the bound on `|f • F|`
    refine (norm_smul_le_of_le (hf.norm_le h) (hF.norm_le h)).trans ?_
    rw [zpow_add₀ (hS.norm_pos h).ne']
    have := mul_nonneg (hC h) (mul_nonneg (zpow_nonneg (norm_nonneg ℓ) m₁)
      (zpow_nonneg (norm_nonneg ℓ) m₂))
    linarith
  · -- the first difference: `Δ(f • F) = Δf • F(ℓ, ξ) + f(ℓ, 0) • ΔF`
    rw [show f ℓ ξ • F ℓ ξ - f ℓ 0 • F ℓ 0 =
        (f ℓ ξ - f ℓ 0) • F ℓ ξ + f ℓ 0 • (F ℓ ξ - F ℓ 0) by rw [sub_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans <| (add_le_add
      (norm_smul_le_of_le (hf.norm_sub_le h) (hF.norm_le h))
      (norm_smul_le_of_le (hf.norm_zero_step_le hS h) (hF.norm_sub_le h))).trans ?_
    have := mul_nonneg (mul_nonneg (hC h) (norm_nonneg ξ))
      (zpow_nonneg (norm_nonneg ℓ) (m₁ + m₂ - 1))
    have ha := (hS.norm_pos h).ne'
    have : C₁ * ‖ξ‖ * ‖ℓ‖ ^ (m₁ - 1) * (C₂ * ‖ℓ‖ ^ m₂) + C₁ * ‖ℓ‖ ^ m₁ *
        (C₂ * ‖ξ‖ * ‖ℓ‖ ^ (m₂ - 1)) = 2 * (C₁ * C₂ * ‖ξ‖ * ‖ℓ‖ ^ (m₁ + m₂ - 1)) := by
      simp only [zpow_sub_one₀ ha, zpow_add₀ ha]
      ring
    linarith
  · -- the second difference, by `eq:product-difference`
    change ‖secondCentralDiff ξ (f ℓ • F ℓ) 0‖ ≤ _
    rw [secondCentralDiff_smul]
    simp only [Pi.add_apply, Pi.smul_apply']
    refine norm_add₄_le.trans <| (add_le_add (add_le_add (add_le_add
      (norm_smul_le_of_le (hf.norm_secondCentralDiff_le h) (hF.norm_zero_step_le hS h))
      (norm_smul_le_of_le (hf.norm_zero_step_le hS h) (hF.norm_secondCentralDiff_le h)))
      (norm_smul_le_of_le (hf.norm_fwdDiff_le h) (hF.norm_fwdDiff_le h)))
      (norm_smul_le_of_le (hf.norm_fwdDiff_neg_le hS h)
        (hF.norm_fwdDiff_neg_le hS h))).trans_eq ?_
    simp only [zpow_sub₀ (hS.norm_pos h).ne', zpow_add₀ (hS.norm_pos h).ne', zpow_ofNat]
    ring

/-- **Products of the classes `DC(m)`** in a normed ring (Balaban supplement, proof of
`lem:infrared`, by `eq:product-difference`): `DC(m₁) · DC(m₂) ⊂ DC(m₁ + m₂)`, with the constant
`4 C₁ C₂`. -/
theorem mul {f g : E → X → 𝕜} (hS : IsSecondDiffRegion S) (hf : SecondDiffClassWith C₁ m₁ S f)
    (hg : SecondDiffClassWith C₂ m₂ S g) :
    SecondDiffClassWith (4 * C₁ * C₂) (m₁ + m₂) S fun ℓ ξ ↦ f ℓ ξ * g ℓ ξ :=
  hf.smul hS hg

end Product

/-! ### Reciprocals -/

section Reciprocal

variable {𝕜 : Type*} [NormedField 𝕜] {C c : ℝ} {m : ℤ} {S : Set (E × X)} {F : E → X → 𝕜}

/-- **Reciprocals in the classes `DC(m)`** (Balaban supplement, proof of `lem:infrared`, "A
calculus of second differences"): if `F ∈ DC(m)` with the constant `C` and `|F| ≥ c |ℓ|^m` on
the region, `c > 0`, then `1/F ∈ DC(-m)` with the constant `3 C² / c³`, by the identity
`1/x₊ + 1/x₋ - 2/x₀ = (-x₀ (x₊ + x₋ - 2x₀) - 2 (x₊ - x₀)(x₋ - x₀)) / (x₊ x₋ x₀)`
(`secondCentralDiff_inv_apply`). -/
theorem inv (hS : IsSecondDiffRegion S) (hF : SecondDiffClassWith C m S F) (hc : 0 < c)
    (hFc : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → c * ‖ℓ‖ ^ m ≤ ‖F ℓ ξ‖) :
    SecondDiffClassWith (3 * C ^ 2 / c ^ 3) (-m) S fun ℓ ξ ↦ (F ℓ ξ)⁻¹ := by
  -- the common facts at a point `(ℓ, ξ)` of the region
  have key {ℓ : E} {ξ : X} (h : (ℓ, ξ) ∈ S) : 0 < ‖ℓ‖ ∧ 0 < c * ‖ℓ‖ ^ m ∧ c ≤ C := by
    have hP := zpow_pos (hS.norm_pos h) m
    refine ⟨hS.norm_pos h, mul_pos hc hP, ?_⟩
    exact le_of_mul_le_mul_right ((hFc h).trans (hF.norm_le h)) hP
  have hne {ℓ : E} {ξ : X} (h : (ℓ, ξ) ∈ S) : F ℓ ξ ≠ 0 :=
    norm_pos_iff.mp ((key h).2.1.trans_le (hFc h))
  refine ⟨fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_⟩ <;>
    obtain ⟨ha, hcP, hcC⟩ := key h <;>
    have hP := zpow_pos ha m
  · -- the bound `|1/F| ≤ c⁻¹ |ℓ|^(-m)`
    rw [norm_inv, zpow_neg]
    calc ‖F ℓ ξ‖⁻¹ ≤ (c * ‖ℓ‖ ^ m)⁻¹ := inv_anti₀ hcP (hFc h)
      _ ≤ 3 * C ^ 2 / c ^ 3 * (‖ℓ‖ ^ m)⁻¹ := by
        rw [mul_inv]
        gcongr
        rw [inv_eq_one_div, div_le_div_iff₀ hc (by positivity)]
        nlinarith [mul_le_mul hcC hcC hc.le (hc.le.trans hcC)]
  · -- the first difference, `1/x₊ - 1/x₀ = -(x₊ - x₀) / (x₊ x₀)`
    rw [inv_sub_inv (hne h) (hne (hS.zero_mem h)), norm_div, norm_mul, norm_sub_rev]
    calc ‖F ℓ ξ - F ℓ 0‖ / (‖F ℓ ξ‖ * ‖F ℓ 0‖)
        ≤ C * ‖ξ‖ * ‖ℓ‖ ^ (m - 1) / (c * ‖ℓ‖ ^ m * (c * ‖ℓ‖ ^ m)) :=
          div_le_div₀ (by have := hF.nonneg hS h; positivity) (hF.norm_sub_le h)
            (by positivity) (mul_le_mul (hFc h) (hFc (hS.zero_mem h)) hcP.le (norm_nonneg _))
      _ = C / c ^ 2 * ‖ξ‖ * ‖ℓ‖ ^ (-m - 1) := by
        rw [zpow_sub_one₀ ha.ne', zpow_sub_one₀ ha.ne', zpow_neg]
        field_simp
      _ ≤ 3 * C ^ 2 / c ^ 3 * ‖ξ‖ * ‖ℓ‖ ^ (-m - 1) := by
        have hK : C / c ^ 2 ≤ 3 * C ^ 2 / c ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : C * c * c ^ 2 ≤ C * C * c ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcC (hc.le.trans hcC))
              (by positivity)
          nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg c)]
        gcongr ?_ * _ * _
  · -- the second difference, by `secondCentralDiff_inv_apply`
    have hC := hF.nonneg hS h
    change ‖secondCentralDiff ξ (F ℓ)⁻¹ 0‖ ≤ _
    rw [secondCentralDiff_inv_apply (by simpa using hne h) (by simpa using hne (hS.neg_mem h))
      (hne (hS.zero_mem h)), zero_add, zero_sub, norm_div, norm_mul, norm_mul]
    have hnum : ‖-(F ℓ 0 * secondCentralDiff ξ (F ℓ) 0) - 2 * (Δ_[ξ] (F ℓ) 0 * Δ_[-ξ] (F ℓ) 0)‖ ≤
        C * ‖ℓ‖ ^ m * (C * ‖ξ‖ ^ 2 * ‖ℓ‖ ^ (m - 2)) +
          2 * (C * ‖ξ‖ * ‖ℓ‖ ^ (m - 1) * (C * ‖ξ‖ * ‖ℓ‖ ^ (m - 1))) := by
      refine (_root_.norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg]
        exact norm_mul_le_of_le (hF.norm_zero_step_le hS h) (hF.norm_secondCentralDiff_le h)
      · exact norm_mul_le_of_le (by simpa [one_add_one_eq_two] using norm_add_le (1 : 𝕜) 1)
          (norm_mul_le_of_le (hF.norm_fwdDiff_le h) (hF.norm_fwdDiff_neg_le hS h))
    refine (div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul (mul_le_mul (hFc h)
      (hFc (hS.neg_mem h)) hcP.le (norm_nonneg _)) (hFc (hS.zero_mem h)) hcP.le
        (by positivity))).trans_eq ?_
    simp only [zpow_sub₀ ha.ne', zpow_neg, zpow_ofNat]
    field_simp
    ring

/-- **Quotients in the classes `DC(m)`** (Balaban supplement, proof of `lem:infrared`): if
`f ∈ DC(m₁)`, `F ∈ DC(m₂)` and `|F| ≥ c |ℓ|^(m₂)`, `c > 0`, then `f / F ∈ DC(m₁ - m₂)`. -/
theorem div {C₁ : ℝ} {m₁ : ℤ} {f : E → X → 𝕜} (hS : IsSecondDiffRegion S)
    (hf : SecondDiffClassWith C₁ m₁ S f) (hF : SecondDiffClassWith C m S F) (hc : 0 < c)
    (hFc : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → c * ‖ℓ‖ ^ m ≤ ‖F ℓ ξ‖) :
    SecondDiffClassWith (4 * C₁ * (3 * C ^ 2 / c ^ 3)) (m₁ - m) S fun ℓ ξ ↦ f ℓ ξ / F ℓ ξ := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hf.mul hS (hF.inv hS hc hFc)

end Reciprocal

/-! ### Changing the exponent -/

section Exponent

variable {C K : ℝ} {m m' : ℤ} {S : Set (E × X)} {F : E → X → V}

/-- `DC(m) ⊂ DC(m')` with the constant multiplied by `K`, where `|ℓ|^m ≤ K |ℓ|^(m')` on the
region. -/
theorem of_zpow_le_mul (hS : IsSecondDiffRegion S) (hF : SecondDiffClassWith C m S F)
    (hK : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖ℓ‖ ^ m ≤ K * ‖ℓ‖ ^ m') : SecondDiffClassWith (C * K) m' S F := by
  have key {ℓ : E} {ξ : X} (h : (ℓ, ξ) ∈ S) (k : ℤ) : ‖ℓ‖ ^ (m - k) ≤ K * ‖ℓ‖ ^ (m' - k) := by
    have ha := (hS.norm_pos h).ne'
    rw [zpow_sub₀ ha, zpow_sub₀ ha, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hK h) (by positivity)
  refine ⟨fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_⟩
  · refine (hF.norm_le h).trans ?_
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (key h 0) (hF.nonneg hS h)
  · refine (hF.norm_sub_le h).trans ?_
    have := mul_le_mul_of_nonneg_left (key h 1) (mul_nonneg (hF.nonneg hS h) (norm_nonneg ξ))
    linarith
  · refine (hF.norm_secondCentralDiff_le h).trans ?_
    have := mul_le_mul_of_nonneg_left (key h 2)
      (mul_nonneg (hF.nonneg hS h) (sq_nonneg ‖ξ‖))
    linarith

/-- **`DC(m) ⊂ DC(m')` for `m' ≤ m` on bounded regions** (Balaban supplement, proof of
`lem:infrared`): if `|ℓ| ≤ R` on the region, the constant `C` becomes `C R^(m - m')`. -/
theorem of_le_of_norm_le (hS : IsSecondDiffRegion S) (hF : SecondDiffClassWith C m S F)
    (hm : m' ≤ m)
    {R : ℝ} (hR : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖ℓ‖ ≤ R) : SecondDiffClassWith (C * R ^ (m - m')) m' S F :=
  hF.of_zpow_le_mul hS fun ℓ ξ h ↦ by
    rw [← sub_add_cancel m m', zpow_add₀ (hS.norm_pos h).ne', add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_right
      (zpow_le_zpow_left₀ (sub_nonneg.2 hm) (norm_nonneg _) (hR h)) (by positivity)

/-- `DC(m) ⊂ DC(m')` for `m ≤ m'` on regions away from `ℓ = 0`: if `|ℓ| ≥ r > 0` on the region,
the constant `C` becomes `C r^(m - m')`. -/
theorem of_le_of_le_norm (hS : IsSecondDiffRegion S) (hF : SecondDiffClassWith C m S F)
    (hm : m ≤ m')
    {r : ℝ} (hr : 0 < r) (hr' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → r ≤ ‖ℓ‖) :
    SecondDiffClassWith (C * r ^ (m - m')) m' S F :=
  hF.of_zpow_le_mul hS fun ℓ ξ h ↦ by
    rw [← sub_add_cancel m m', zpow_add₀ (hS.norm_pos h).ne', add_sub_cancel_right,
      ← neg_sub m' m, zpow_neg, zpow_neg]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact inv_anti₀ (zpow_pos hr _) (zpow_le_zpow_left₀ (sub_nonneg.2 hm) hr.le (hr' h))

end Exponent

end SecondDiffClassWith

/-! ### Members of the classes -/

section Members

variable {C : ℝ} {m : ℤ} {S : Set (E × X)}

/-- **Functions of `ℓ` alone**: `g(ℓ) ∈ DC(m)` on a region if `|g(ℓ)| ≤ C |ℓ|^m` there, its
differences in the step vanishing. -/
theorem secondDiffClassWith_const_step (hS : IsSecondDiffRegion S) {g : E → V}
    (hg : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖g ℓ‖ ≤ C * ‖ℓ‖ ^ m) :
    SecondDiffClassWith C m S fun ℓ (_ : X) ↦ g ℓ := by
  have hC {ℓ : E} {ξ : X} (h : (ℓ, ξ) ∈ S) : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg h)) (zpow_pos (hS.norm_pos h) m)
  refine ⟨hg, fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_⟩
  · have := hC h
    simp only [sub_self, norm_zero]
    positivity
  · have := hC h
    simp only [secondCentralDiff_const, Pi.zero_apply, norm_zero]
    positivity

/-- The constants are in `DC(0)`. -/
theorem secondDiffClassWith_const (hS : IsSecondDiffRegion S) (v : V) :
    SecondDiffClassWith ‖v‖ 0 S fun (_ : E) (_ : X) ↦ v :=
  secondDiffClassWith_const_step hS fun _ _ _ ↦ by simp

/-- **A quadratic form of `ℓ + ξ` is in `DC(2)`** on `|ξ| ≤ |ℓ|/2`: for a continuous bilinear
map `B`, `B(ℓ + ξ, ℓ + ξ) ∈ DC(2)` with the constant `5/2 ‖B‖`. -/
theorem secondDiffClassWith_bilin_add {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedSpace 𝕜 V] (B : E →L[𝕜] E →L[𝕜] V) :
    SecondDiffClassWith (5 / 2 * ‖B‖) 2 {p : E × E | ‖p.2‖ ≤ ‖p.1‖ / 2}
      fun ℓ ξ ↦ B (ℓ + ξ) (ℓ + ξ) := by
  have hB := norm_nonneg B
  refine ⟨fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_⟩ <;>
    simp only [Set.mem_ofPred_eq] at h <;>
    have hξ := norm_nonneg ξ
  · have hs : ‖ℓ + ξ‖ ≤ 3 / 2 * ‖ℓ‖ := (norm_add_le _ _).trans (by linarith)
    refine (B.le_opNorm₂ _ _).trans ?_
    rw [zpow_ofNat]
    have := mul_le_mul hs hs (norm_nonneg _) (by positivity)
    nlinarith
  · rw [show B (ℓ + ξ) (ℓ + ξ) - B (ℓ + 0) (ℓ + 0) = B ℓ ξ + B ξ ℓ + B ξ ξ by
      simp only [map_add, add_apply, add_zero]; abel]
    refine (norm_add₃_le).trans ?_
    have h₁ := B.le_opNorm₂ ℓ ξ
    have h₂ := B.le_opNorm₂ ξ ℓ
    have h₃ := B.le_opNorm₂ ξ ξ
    have : ‖B‖ * ‖ξ‖ * ‖ξ‖ ≤ ‖B‖ * ‖ξ‖ * (‖ℓ‖ / 2) := by gcongr
    rw [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one]
    nlinarith
  · rw [show secondCentralDiff ξ (fun v ↦ B (ℓ + v) (ℓ + v)) 0 = (2 : ℕ) • B ξ ξ by
      simp only [secondCentralDiff_apply, zero_add, zero_sub, add_zero, map_add, map_neg,
        map_zero, add_apply, neg_apply, zero_apply, two_nsmul]
      abel]
    refine norm_nsmul_le.trans ?_
    have := B.le_opNorm₂ ξ ξ
    rw [show (2 : ℤ) - 2 = 0 by norm_num, zpow_zero, Nat.cast_ofNat]
    nlinarith

/-- **`|ℓ + ξ|² ∈ DC(2)`** on `|ξ| ≤ |ℓ|/2` (Balaban supplement, proof of `lem:infrared`), with
the constant `5/2`. -/
theorem secondDiffClassWith_norm_add_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    SecondDiffClassWith (5 / 2) 2 {p : H × H | ‖p.2‖ ≤ ‖p.1‖ / 2} fun ℓ ξ ↦ ‖ℓ + ξ‖ ^ 2 := by
  have h := (secondDiffClassWith_bilin_add (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)).weaken
    (C₂ := 5 / 2) (by have := norm_innerSL_le ℝ (E := H); linarith)
  convert h using 3 with ℓ ξ
  exact (real_inner_self_eq_norm_sq _).symm

end Members

/-! ### The classes without constants -/

namespace SecondDiffClass

variable {m m₁ m₂ : ℤ} {S T : Set (E × X)} {F G : E → X → V}

/-- The class on a region restricts to a smaller set. -/
theorem mono (hF : SecondDiffClass m S F) (hTS : T ⊆ S) : SecondDiffClass m T F :=
  let ⟨_, h⟩ := hF; (h.mono hTS).secondDiffClass

/-- `DC(m)` on a region depends only on the values on the region. -/
theorem congr (hS : IsSecondDiffRegion S) (hF : SecondDiffClass m S F)
    (hFG : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → F ℓ ξ = G ℓ ξ) : SecondDiffClass m S G :=
  let ⟨_, h⟩ := hF; (h.congr hS hFG).secondDiffClass

/-- **Sums of the classes `DC(m)`** (Balaban supplement, proof of `lem:infrared`, "A calculus
of second differences"). -/
theorem add (hF : SecondDiffClass m S F) (hG : SecondDiffClass m S G) :
    SecondDiffClass m S fun ℓ ξ ↦ F ℓ ξ + G ℓ ξ :=
  let ⟨_, hF⟩ := hF; let ⟨_, hG⟩ := hG; (hF.add hG).secondDiffClass

/-- Negatives of the classes `DC(m)`. -/
theorem neg (hF : SecondDiffClass m S F) : SecondDiffClass m S fun ℓ ξ ↦ -F ℓ ξ :=
  let ⟨_, hF⟩ := hF; hF.neg.secondDiffClass

/-- Differences of the classes `DC(m)`. -/
theorem sub (hF : SecondDiffClass m S F) (hG : SecondDiffClass m S G) :
    SecondDiffClass m S fun ℓ ξ ↦ F ℓ ξ - G ℓ ξ :=
  let ⟨_, hF⟩ := hF; let ⟨_, hG⟩ := hG; (hF.sub hG).secondDiffClass

/-- **Finite sums of the classes `DC(m)`** (Balaban supplement, proof of `lem:infrared`, "A
calculus of second differences"). -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → E → X → V} (hF : ∀ i ∈ s, SecondDiffClass m S
    (F i)) :
    SecondDiffClass m S fun ℓ ξ ↦ ∑ i ∈ s, F i ℓ ξ := by
  classical
  choose C hC using hF
  refine (SecondDiffClassWith.sum s (C := fun i ↦ if h : i ∈ s then C i h else 0)
    fun i hi ↦ ?_).secondDiffClass
  simpa [hi] using hC i hi

/-- Scalar multiples of the classes `DC(m)`. -/
theorem const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 V] [IsBoundedSMul 𝕜 V]
    (hF : SecondDiffClass m S F) (a : 𝕜) : SecondDiffClass m S fun ℓ ξ ↦ a • F ℓ ξ :=
  let ⟨_, hF⟩ := hF; (hF.const_smul a).secondDiffClass

/-- **Products of the classes `DC(m)`** (Balaban supplement, `eq:product-difference`). -/
theorem smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 V] [IsBoundedSMul 𝕜 V] {f : E → X → 𝕜}
    (hS : IsSecondDiffRegion S) (hf : SecondDiffClass m₁ S f) (hF : SecondDiffClass m₂ S F) :
    SecondDiffClass (m₁ + m₂) S fun ℓ ξ ↦ f ℓ ξ • F ℓ ξ :=
  let ⟨_, hf⟩ := hf; let ⟨_, hF⟩ := hF; (hf.smul hS hF).secondDiffClass

/-- **Products of the classes `DC(m)`** in a normed ring (Balaban supplement,
`eq:product-difference`). -/
theorem mul {𝕜 : Type*} [SeminormedRing 𝕜] {f g : E → X → 𝕜} (hS : IsSecondDiffRegion S)
    (hf : SecondDiffClass m₁ S f) (hg : SecondDiffClass m₂ S g) :
    SecondDiffClass (m₁ + m₂) S fun ℓ ξ ↦ f ℓ ξ * g ℓ ξ :=
  hf.smul hS hg

/-- **Reciprocals in the classes `DC(m)`** (Balaban supplement, proof of `lem:infrared`): if
`F ∈ DC(m)` and `|F| ≥ c |ℓ|^m`, `c > 0`, on the region, then `1/F ∈ DC(-m)`. -/
theorem inv {𝕜 : Type*} [NormedField 𝕜] {F : E → X → 𝕜} {c : ℝ} (hS : IsSecondDiffRegion S)
    (hF : SecondDiffClass m S F) (hc : 0 < c) (hFc : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → c * ‖ℓ‖ ^ m ≤ ‖F ℓ ξ‖) :
    SecondDiffClass (-m) S fun ℓ ξ ↦ (F ℓ ξ)⁻¹ :=
  let ⟨_, hF⟩ := hF; (hF.inv hS hc hFc).secondDiffClass

/-- **Quotients in the classes `DC(m)`** (Balaban supplement, proof of `lem:infrared`). -/
theorem div {𝕜 : Type*} [NormedField 𝕜] {f F : E → X → 𝕜} {c : ℝ} (hS : IsSecondDiffRegion S)
    (hf : SecondDiffClass m₁ S f) (hF : SecondDiffClass m₂ S F) (hc : 0 < c)
    (hFc : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → c * ‖ℓ‖ ^ m₂ ≤ ‖F ℓ ξ‖) :
    SecondDiffClass (m₁ - m₂) S fun ℓ ξ ↦ f ℓ ξ / F ℓ ξ :=
  let ⟨_, hf⟩ := hf; let ⟨_, hF⟩ := hF; (hf.div hS hF hc hFc).secondDiffClass

/-- **`DC(m) ⊂ DC(m')` for `m' ≤ m` on bounded regions** (Balaban supplement, proof of
`lem:infrared`). -/
theorem of_le_of_norm_le {m' : ℤ} (hS : IsSecondDiffRegion S) (hF : SecondDiffClass m S F)
    (hm : m' ≤ m)
    {R : ℝ} (hR : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖ℓ‖ ≤ R) : SecondDiffClass m' S F :=
  let ⟨_, hF⟩ := hF; (hF.of_le_of_norm_le hS hm hR).secondDiffClass

/-- `DC(m) ⊂ DC(m')` for `m ≤ m'` on regions where `|ℓ| ≥ r > 0`. -/
theorem of_le_of_le_norm {m' : ℤ} (hS : IsSecondDiffRegion S) (hF : SecondDiffClass m S F)
    (hm : m ≤ m')
    {r : ℝ} (hr : 0 < r) (hr' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → r ≤ ‖ℓ‖) : SecondDiffClass m' S F :=
  let ⟨_, hF⟩ := hF; (hF.of_le_of_le_norm hS hm hr hr').secondDiffClass

end SecondDiffClass

end Seminormed

/-! ### From bounds on the derivatives -/

namespace SecondDiffClassWith

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {C : ℝ} {m : ℤ} {S : Set (E × X)} {F : E → X → V}

/-- **The classes `DC(m)` from bounds on the derivatives in the step** (Balaban supplement, proof
of `lem:infrared`, "Bounds on N"): if `|F| ≤ C |ℓ|^m` on the region and, on each ball
`|v| ≤ |ξ|`, `F(ℓ, ·)` is twice differentiable with `|D_ξ F(ℓ, v)| ≤ C |ℓ|^(m-1)` and
`|D²_ξ F(ℓ, v)| ≤ C |ℓ|^(m-2)`, then `F ∈ DC(m)` with the constant `C`, by the mean value
theorem (`Convex.norm_image_sub_le_of_norm_fderiv_le`,
`Convex.norm_secondCentralDiff_le_of_norm_fderiv_fderiv_le`). -/
theorem of_fderiv (hF : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖F ℓ ξ‖ ≤ C * ‖ℓ‖ ^ m)
    (hd : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖, DifferentiableAt ℝ (F ℓ) v)
    (hd' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      DifferentiableAt ℝ (fderiv ℝ (F ℓ)) v)
    (hD : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (F ℓ) v‖ ≤ C * ‖ℓ‖ ^ (m - 1))
    (hD' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (fderiv ℝ (F ℓ)) v‖ ≤ C * ‖ℓ‖ ^ (m - 2)) :
    SecondDiffClassWith C m S F := by
  refine ⟨hF, fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_⟩
  · have := (convex_closedBall (0 : X) ‖ξ‖).norm_image_sub_le_of_norm_fderiv_le (hd h) (hD h)
      (mem_closedBall_self (norm_nonneg ξ)) (by simp : ξ ∈ closedBall (0 : X) ‖ξ‖)
    rw [sub_zero] at this
    linarith
  · have := (convex_closedBall (0 : X) ‖ξ‖).norm_secondCentralDiff_le_of_norm_fderiv_fderiv_le
      (hd h) (hd' h) (hD' h) (x := 0) (h := ξ) (by simp) (by simp)
    linarith

/-- **The classes `DC(m)` from bounds on the derivatives in the step**, for maps `F(ℓ, ·)` of
class `C²` near each ball `|v| ≤ |ξ|` (Balaban supplement, proof of `lem:infrared`, "Bounds on
N"); see `of_fderiv`. -/
theorem of_contDiffAt (hF : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖F ℓ ξ‖ ≤ C * ‖ℓ‖ ^ m)
    (hc : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖, ContDiffAt ℝ 2 (F ℓ) v)
    (hD : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (F ℓ) v‖ ≤ C * ‖ℓ‖ ^ (m - 1))
    (hD' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (fderiv ℝ (F ℓ)) v‖ ≤ C * ‖ℓ‖ ^ (m - 2)) :
    SecondDiffClassWith C m S F :=
  of_fderiv hF (fun _ _ h v hv ↦ (hc h v hv).differentiableAt (by norm_num))
    (fun _ _ h v hv ↦ ((hc h v hv).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)) hD hD'

/-- **The classes `DC(m)` from bounds on the derivatives in the step**, for maps `F(ℓ, ·)` of
class `C²`; see `of_contDiffAt`. -/
theorem of_contDiff (hF : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖F ℓ ξ‖ ≤ C * ‖ℓ‖ ^ m)
    (hc : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ContDiff ℝ 2 (F ℓ))
    (hD : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (F ℓ) v‖ ≤ C * ‖ℓ‖ ^ (m - 1))
    (hD' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (fderiv ℝ (F ℓ)) v‖ ≤ C * ‖ℓ‖ ^ (m - 2)) :
    SecondDiffClassWith C m S F :=
  of_contDiffAt hF (fun _ _ h _ _ ↦ (hc h).contDiffAt) hD hD'

end SecondDiffClassWith

end CoreLean.WilsonLoop
