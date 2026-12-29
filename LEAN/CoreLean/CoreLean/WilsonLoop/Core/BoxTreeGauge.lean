module

public import CoreLean.WilsonLoop.Core.BoxFactorCovariance

/-!
# Data which are in the gauge of a box on its tree

The tests of a box of the 𝐑-operation read the data `V^{(N)}` in the gauge of
`def:box-fluctuation`(iv) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): transformed, at
the points of the layers of the box, so that they equal the reference data `V₀` on the tree `T^r_0`
(`Label.boxGaugedData`).  This file has the case in which the data equal `V₀` on the tree already:
the data in the gauge are then the data themselves.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxGaugedData_eq_self`: data equal to the reference data on
  `T^r_0` are in the gauge of the box.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxVertices_subset`: the points of the layers lie in
  `Λ_X \ W_h^{∼1}`.

## References

* Core, `def:box-fluctuation`(i), (iii), (iv) and the remark after it, `prop:box-pair`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **The points of the layers of the box lie in `Λ_X` and not in `W_h^{∼1}`** (Core,
`def:box-fluctuation`(iii)): those of the scale `i` lie in `P_{n-i} ⊆ P_0 = Λ_X` and off
`P_{n-i+1} ⊇ P_{N+1} = W_h^{∼1}`. -/
theorem boxVertices_subset :
    ℓ.boxVertices P X ⊆ ℓ.treatedBox P X \ ℓ.oldNbhd X (P.oldOrder n) 1 := fun x hx ↦ by
  obtain ⟨i, hi, hh, hin, y, hy, rfl⟩ := mem_boxVertices.1 hx
  obtain ⟨hy₁, hy₂⟩ := mem_sdiff.1 hy
  rw [mem_boxPoints] at hy₁ hy₂
  rw [mem_sdiff, ← boxShell_zero ℓ P X, ← boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _)]
  refine ⟨hX.boxShell_subset_of_le (Nat.zero_le _) hy₁,
    fun h ↦ hy₂ (hX.boxShell_subset_of_le ?_ h)⟩
  unfold OperationParams.oldOrder at hh
  omega

variable [CompactSpace G.carrier] (hL : 28 ≤ C.L) {R : SignedPerm (Fin 4)}
  {W₀ W : Data G C.toScales}
include hL

/-- **Data equal to the reference data on the tree `T^r_0` are in the gauge of the box** (Core,
`def:box-fluctuation`(iv)): the transformation of (iv) is unique, so it is `1`. -/
theorem boxGaugedData_eq_self
    (hW : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P X R i hi, W i b.1 b.2 = W₀ i b.1 b.2) :
    ℓ.boxGaugedData P X R W₀ W = W := by
  have h : ℓ.IsBoxTreeGauge P X R W₀ W 1 :=
    ⟨fun _ _ ↦ rfl, fun i hi b hb ↦ (congrFun₃ (Data.gauge_one W) i _ _).trans (hW i hi b hb)⟩
  rw [boxGaugedData_def, (hX.existsUnique_isBoxTreeGauge hL R W₀ W).unique
    (hX.isBoxTreeGauge_boxTreeGauge hL R W₀ W) h, Data.gauge_one]

end CoreLean.WilsonLoop.Label.IsSmallOld
