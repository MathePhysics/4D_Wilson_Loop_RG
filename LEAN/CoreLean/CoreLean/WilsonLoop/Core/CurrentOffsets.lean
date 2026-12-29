module

public import CoreLean.Hessian
public import CoreLean.LatticePaths
public import CoreLean.WilsonLoop.Core.BondLocalMapOffsets
public import CoreLean.WilsonLoop.Core.PlaquetteBonds

/-!
# The current as one formula of the values at integer offsets

Core `def:current`, `eq:current`, `lem:current-plaquettes`.  The current
`J(U)_μ(x) = Σ_{ν ≠ μ} (D^*_{U,ν} F(U)_{νμ})(x)`, `F(U)_{νμ}(y) = a⁻² π Im U(∂p_{νμ}(y))`, reads the
configuration on the plaquettes `p_{νμ}(x)`, `p_{νμ}(x - e_ν)` and on the bond `(ν, x - e_ν)`
only (`current_congr`).  On every torus it is one formula `offsetCurrent` of the values
`V(κ, w) = U_κ(x + w)` of the configuration at the integer offsets `w ∈ ℤ^4`
(`current_apply_eq_offsetCurrent`), and that formula reads the offsets in `{-1, 0, 1}^4` only
(`dependsOn_offsetCurrent`).  This is the form in which the current is a bond-local map with
one stencil for all the tori (`BondLocalMapStencil.isStencilOf_ofTorus`).

## Main definitions

* `offsetPlaq V μ ν w`: the plaquette variable `V(μ, w) V(ν, w + e_μ) V(μ, w + e_ν)⁻¹ V(ν, w)⁻¹`,
  the holonomy `plaqHol` of the values on the bonds of the plaquette.
* `offsetCurrent a hG V μ`: the current at the bond `(μ, 0)` of the values `V` at the offsets.

## Main statements

* `offsetPlaq_eq_plaq`, `dependsOn_offsetPlaq`: the plaquette variable of a configuration, and
  the bonds it reads.
* `current_apply_eq_offsetCurrent`: `J(U)_μ(x)` is `offsetCurrent` of `w ↦ U(·, x + w)`.
* `dependsOn_offsetCurrent`: `offsetCurrent` reads the offsets in `{-1, 0, 1}^4` only.

## References

* Core (`BALABAN_CORE.tex`) `def:current`, `eq:current`, `lem:current-plaquettes`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.LatticePaths

variable {N : ℕ} {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The plaquette variable of the values at the integer offsets**: the holonomy (`plaqHol`)
`V(μ, w) V(ν, w + e_μ) V(μ, w + e_ν)⁻¹ V(ν, w)⁻¹` of the values on the four bonds
`(plaqDir μ ν k, w + plaqOffset μ ν k)` of the plaquette at `w`; the value of `U(∂p_{μν}(x + w))`
for `V(κ, w) = U_κ(x + w)` (`offsetPlaq_eq_plaq`). -/
def offsetPlaq (V : Fin 4 × (Fin 4 → ℤ) → GLN) (μ ν : Fin 4) (w : Fin 4 → ℤ) : GLN :=
  plaqHol fun k ↦ V (plaqDir μ ν k, w + plaqOffset μ ν k)

/-- **The plaquette variable of the values of a configuration at the offsets is its plaquette
variable**: `U(∂p_{μν}(x + w))`. -/
theorem offsetPlaq_eq_plaq {n : ℕ} [NeZero n] (U : Config N n) (x : Site n) (μ ν : Fin 4)
    (w : Fin 4 → ℤ) :
    offsetPlaq (fun b ↦ U b.1 (x + fun i ↦ (b.2 i : ZMod n))) μ ν w =
      plaq U μ ν (x + fun i ↦ (w i : ZMod n)) := by
  rw [plaq_eq_plaqHol, offsetPlaq]
  congr 1
  funext k
  simp only [plaqRestrict, Pi.add_apply, Int.cast_add, add_assoc]
  rfl

/-- **The plaquette variable reads the four bonds of the plaquette only.** -/
theorem dependsOn_offsetPlaq (μ ν : Fin 4) (w : Fin 4 → ℤ) :
    DependsOn (fun V : Fin 4 × (Fin 4 → ℤ) → GLN ↦ offsetPlaq V μ ν w)
      (Set.range fun k ↦ (plaqDir μ ν k, w + plaqOffset μ ν k)) :=
  (dependsOn_pi fun k ↦ (dependsOn_apply (α := fun _ : Fin 4 × (Fin 4 → ℤ) ↦ GLN)
    (plaqDir μ ν k, w + plaqOffset μ ν k)).mono
      (Set.singleton_subset_iff.2 (Set.mem_range_self k))).comp plaqHol

/-- **The current at the bond `(μ, 0)` of the values at the integer offsets** (Core `eq:current`):
`Σ_{ν ≠ μ} a⁻¹ (Ad_{V(ν, -e_ν)⁻¹} F_{νμ}(-e_ν) - F_{νμ}(0))`, with
`F_{νμ}(w) = a⁻² π Im` of the plaquette variable `offsetPlaq V ν μ w`. -/
def offsetCurrent (V : Fin 4 × (Fin 4 → ℤ) → GLN) (μ : Fin 4) : Mat :=
  ∑ ν, if ν ≠ μ then
    a⁻¹ • (Ad (V (ν, Pi.single ν (-1)))⁻¹
        ((a ^ 2)⁻¹ • piProj hG (imW (offsetPlaq V ν μ (Pi.single ν (-1))))) -
      (a ^ 2)⁻¹ • piProj hG (imW (offsetPlaq V ν μ 0)))
  else 0

/-- **The current is one formula of the values at the integer offsets** (Core `eq:current`): on
every torus, `J(U)_μ(x)` is `offsetCurrent` of the values `U_κ(x + w)` (`offsetPlaq_eq_plaq`). -/
theorem current_apply_eq_offsetCurrent {n : ℕ} [NeZero n] (U : Config N n) (μ : Fin 4)
    (x : Site n) :
    current a hG U μ x = offsetCurrent a hG (fun b ↦ U b.1 (x + fun i ↦ (b.2 i : ZMod n))) μ := by
  have hneg (ν : Fin 4) : (x + fun i ↦ ((Pi.single ν (-1) : Fin 4 → ℤ) i : ZMod n)) =
      x - unit n ν := by
    funext i
    by_cases h : i = ν <;> simp [unit, Pi.single_apply, h, sub_eq_add_neg]
  have hzero : (x + fun i ↦ ((0 : Fin 4 → ℤ) i : ZMod n)) = x := by
    simpa [ofs] using ofs_zero x
  simp only [current, Ds2, Dbw, curv, offsetCurrent, offsetPlaq_eq_plaq, hneg, hzero]
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- The offsets of the bonds read by the current lie in `{-1, 0, 1}^4`. -/
private theorem mem_offsetBox_plaq {μ ν : Fin 4} {w : Fin 4 → ℤ}
    (hw : w = 0 ∨ w = Pi.single ν (-1)) (k : Fin 4) :
    (plaqDir ν μ k, w + plaqOffset ν μ k) ∈ offsetBox (Fin 4) 1 := by
  intro i
  rcases hw with rfl | rfl <;> fin_cases k <;>
    simp [plaqOffset, Pi.single_apply] <;> split_ifs <;> simp_all

/-- **The current reads the offsets in `{-1, 0, 1}^4` only** (Core `lem:current-plaquettes`): the
plaquette variables at the offsets `0` and `-e_ν` and the value at `(ν, -e_ν)`, `ν ≠ μ`. -/
theorem dependsOn_offsetCurrent (μ : Fin 4) :
    DependsOn (fun V : Fin 4 × (Fin 4 → ℤ) → GLN ↦ offsetCurrent a hG V μ)
      (offsetBox (Fin 4) 1) := by
  refine dependsOn_finsetSum _ fun ν _ ↦ ?_
  by_cases hνμ : ν = μ
  · simpa only [hνμ, ne_eq, not_true_eq_false, ↓reduceIte] using
      (dependsOn_const (0 : Mat)).mono (Set.empty_subset (offsetBox (Fin 4) 1))
  simp only [ne_eq, hνμ, not_false_eq_true, ↓reduceIte]
  have hF (w : Fin 4 → ℤ) (hw : w = 0 ∨ w = Pi.single ν (-1)) :
      DependsOn (fun V ↦ (a ^ 2)⁻¹ • piProj hG (imW (offsetPlaq V ν μ w)))
        (offsetBox (Fin 4) 1) :=
    ((dependsOn_offsetPlaq ν μ w).mono
      (Set.range_subset_iff.2 (mem_offsetBox_plaq hw))).comp
        fun W ↦ (a ^ 2)⁻¹ • piProj hG (imW W)
  have hV : DependsOn (fun V : Fin 4 × (Fin 4 → ℤ) → GLN ↦ V (ν, Pi.single ν (-1)))
      (offsetBox (Fin 4) 1) :=
    (dependsOn_apply _).mono <| Set.singleton_subset_iff.2 fun i ↦ by
      simp only [Pi.single_apply]; split_ifs <;> simp
  exact ((hV.comp₂ (hF _ (.inr rfl)) fun u A ↦ Ad u⁻¹ A).comp₂ (hF 0 (.inl rfl))
    (· - ·)).comp (a⁻¹ • ·)

end CoreLean.WilsonLoop
