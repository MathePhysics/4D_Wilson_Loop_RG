module

public import CoreLean.PolarisationKernel
public import CoreLean.WilsonLoop.Core.CellAffineData
public import CoreLean.WilsonLoop.Core.CellPolarisation

/-!
# The moments of the kernel of a cell

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The moments": the moments `T_{μκ,νλ}` of the kernel of the cell at the origin are bounded by the second moments of the polarisation of the torus, with the factor `M⁴`, and by exponentially small errors.

* `levelNum_eq_mul`, `even_levelNum`: the number of the cells of `T^{(j)}` in a direction.
* `norm_pairMoment_partialKernel_le`: the bound of the moments.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational Polarisation _root_.CoreLean.GaugeGroup

variable {C : CubeSystem} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- The lattice `T^{(j)}` has `M` points in each direction of a cube of `π_j`. -/
theorem levelNum_eq_mul (hn : n + 1 ≤ C.k) : nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) = C.L ^ C.eM * (C.pi (n + 1) hn).num := by
  refine (C.toScales.cellNum_eq_nn hn).symm.trans (Nat.eq_of_mul_eq_mul_left (pow_pos C.L_pos (n + 1)) ?_)
  have h1 : C.L ^ (n + 1) * C.cellNum (n + 1) = C.size := (C.cells (n + 1) hn).side_mul_num
  have h2 : C.L ^ (C.eM + (n + 1)) * (C.pi (n + 1) hn).num = C.size := (C.pi (n + 1) hn).side_mul_num
  refine h1.trans (h2.symm.trans ?_)
  rw [pow_add]
  ring

theorem even_levelNum (hn : n + 1 ≤ C.k) : Even (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1)) :=
  (C.toScales.cellNum_eq_nn hn) ▸ (even_two.mul_right _ : Even (C.cellNum (n + 1)))

theorem gridVector_injective : Function.Injective (gridVector (C := C) hn) := fun u u' h ↦
  (C.pi (n + 1) hn).centre_injective (by rw [← centre_gridPoint, ← centre_gridPoint, Site.cast_injective _ h])

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {P : PairSpaceParams N C G}

/-- **The moments of the kernel of the cell at the origin** (Core, the proof of `lem:cell-energy`, "The moments"): if the translates of the kernel have the sum `Π` up to `ε`, `Π` is invariant under the translations, and the second moments of `Π` are at most `η`, then the moments of the kernel are at most `M⁴ (η + n⁴ (n/2)² ε)` up to the error of the seam. -/
theorem norm_pairMoment_partialKernel_le {Pc Pt : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → ℂ} {Cc ρ ε η : ℝ} (h : IsCellKernel (partialKernel Pc 0) Cc ρ) (hρ : 0 ≤ ρ)
    (hP : ∀ (μ ν : Fin 4) (x y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))), ‖∑ u, partialKernel Pc 0 μ ν (x - gridVector hn u) (y - gridVector hn u) - Pt (zoneBond C.seqDom P.setting.pair hn x μ) (zoneBond C.seqDom P.setting.pair hn y ν)‖ ≤ ε)
    (hinv : ∀ (μ ν : Fin 4) (x y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))), Pt (zoneBond C.seqDom P.setting.pair hn x μ) (zoneBond C.seqDom P.setting.pair hn y ν) = polK C.seqDom P.setting.pair hn Pt μ ν (y - x))
    (hη : ∀ μ ν κ l, ‖∑ z, polK C.seqDom P.setting.pair hn Pt μ ν z * ((nc z κ : ℂ) * (nc z l : ℂ))‖ ≤ η) (μ κ ν l : Fin 4) :
    ‖pairMoment (partialKernel Pc 0) μ κ ν l‖ ≤ ((C.L : ℝ) ^ C.eM) ^ 4 * (η + (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) ^ 4 * (((nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) / 2) ^ 2 * ε)) +
      10 * ((nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) + 2) ^ 13 * (Cc * Real.exp (-ρ * ((nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) / 2 - 2))) := by
  classical
  have h1 := h.norm_pairMoment_le_of_translates (even_levelNum hn) hρ (P := polK C.seqDom P.setting.pair hn Pt) (T := univ.image (gridVector hn)) (univ_nonempty.image _) (ε := ε) (η := η)
    (fun μ ν x y ↦ by
      rw [sum_image fun u _ u' _ hu ↦ gridVector_injective hu, ← hinv]
      exact hP μ ν x y)
    (fun μ ν κ l ↦ (congrArg _ (sum_congr rfl fun z _ ↦ by rw [Complex.real_smul, mul_comm]; push_cast; rfl)).trans_le (hη μ ν κ l)) μ κ ν l
  refine h1.trans_eq ?_
  have hnum : (0 : ℝ) < (C.pi (n + 1) hn).num := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hcard : (#(univ.image (gridVector (C := C) hn)) : ℝ) = ((C.pi (n + 1) hn).num : ℝ) ^ 4 := by
    rw [card_image_of_injective _ gridVector_injective, card_univ, show Fintype.card (C.pi (n + 1) hn).Idx = (C.pi (n + 1) hn).num ^ 4 from Fintype.card_fun.trans (by rw [ZMod.card, Fintype.card_fin]), Nat.cast_pow]
  have hmul : (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) = (C.L : ℝ) ^ C.eM * (C.pi (n + 1) hn).num := by exact_mod_cast levelNum_eq_mul hn
  rw [hcard]
  congr 1
  rw [div_eq_iff (pow_pos hnum 4).ne', hmul]
  ring

end CoreLean.WilsonLoop

end
