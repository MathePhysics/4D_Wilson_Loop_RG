module

public import CoreLean.WilsonLoop.Core.FluctuationCoordinatesComplex
public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.StepActionChange

/-!
# The move of a step at a complex fluctuation

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`),
the fluctuation `A`, a function on the bonds `𝖻^*(𝒪)` of the unit lattice of `T^{(n+1)}`, moves
the field `V^{(n)}` of the layer `n` by `B'(A) = CA - hD̃(CA)` (`eq:fluctuation-coordinates`,
`DomainSeq.stepMove`).  The proof of `lem:remainder-local` ("The fluctuation") takes `A` with values
in `𝔤^c`: `B'` is defined and holomorphic on a polydisc, bounded by a multiple of `‖A‖_∞`, and its
value at a bond depends on `A` near the bond only.  This file defines that move of the complex
fluctuations, a `1`-form of `T^{(n)}`, and proves these properties and its value at the real
fluctuations.

## Main definitions

* `DomainSeq.stepMoveC`: `B'(A)` at a `𝔤^c`-valued function `A` on `𝖻^*(𝒪)`, a `1`-form of
  `T^{(n)}` (`linearisedFormC` at `V^{(n)}`, moved to `T^{(n)}`).
* `DomainSeq.stepMoveReads`: the bonds of `𝖻^*(𝒪)` which `B'(A)` reads at a bond `c` of `T^{(n)}`:
  `c` itself and, if `c` is the central bond of a bond `c₀` of `𝖼(𝒪)`, the bonds of the two blocks
  of `c₀`.

## Main statements

* `DomainSeq.stepMoveC_apply_congr`: `B'(A)(c)` depends on the values of `A` on
  `stepMoveReads c` only.
* `DomainSeq.IsStepCoordinateSetting.analyticOnNhd_stepMoveC`: `B'` is holomorphic on the polydisc
  `‖A‖_∞ < a_7 / (1 + 2L³C_ul)` (`coordMoveRadius`).
* `DomainSeq.IsStepCoordinateSetting.norm_stepMoveC_le`: `‖B'(A)‖_∞ ≤ 2(1 + 2L³C_ul)‖A‖_∞` there.
* `DomainSeq.IsStepCoordinateSetting.stepMoveC_toLieC`: at a real fluctuation, `B'(A)` is the move
  `stepMove` of the step.
* `DomainSeq.IsStepCoordinateSetting.norm_toLieC_stepMove_le`: the bound of the real move;
  `IsStepCoordinateSetting.norm_stepMoveC_lt`, `IsStepCoordinateSetting.toLieC_stepMove_mem_ball`:
  the moves of the polydisc `‖A‖_∞ < r_*` lie in a ball of radius at least `2(1 + 2L³C_ul) r_*`.

## Implementation notes

* **Units.**  As `stepMove`, the move is the Core's `B'` in the units of the layer `n`; the Core's
  `𝔟 = a_n⁻¹B'` on `𝖻(𝒪)` and `0` on the other bonds of the layers is `B'` read in the field of
  [WL]'s `𝐇(s, B')`, which is taken in these units (`LocalisationField`).  Off `𝖻(𝒪)` the move is
  `0`, so that `B'(A)` is `𝔟` in the units of the step.
* **The locality.**  The Core says that `𝔟` reads `A` "within the distance `2La_n` of the bond";
  `stepMoveReads` is the set of the bonds which the construction reads at a bond
  (`linearisedFormC_apply_congr`), an upper bound of the set on which the move depends, and it lies
  within that distance.  The users state their own locality through this set, so that no distance
  on the bonds of two lattices is needed.
* **The constant.**  The Core bounds `‖B'‖_∞ ≤ 2‖CA‖_∞ ≤ 2(1 + 2L³C_um)‖A‖_∞` with the constant
  `C_um = max{16/r_0², 2/c_um} ≥ 16/r_0²` of `lem:unit-maps`.  The bound of `C` here is that of
  `prop:unit-linearising`(i), with the constant `C_ul = 16/r_0²` of `lem:unit-average-bond`
  (`unitConst`), so that `C_ul ≤ C_um` and the constant `2(1 + 2L³C_ul)` of the bound
  (`coordMoveConst`) is at most the Core's.

## References

* Core, `def:step-setting`, `eq:fluctuation-coordinates`, `thm:fluctuation-coordinates`,
  `lem:unit-maps`(iii), the proof of `lem:remainder-local` ("The fluctuation").
-/

@[expose] public section

open Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

section Reads

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (n : ℕ)
  (hn : n + 1 ≤ S.k)

/-- **The bonds of `𝖻^*(𝒪)` read by the move of a step at a bond `c` of `T^{(n)}`** (Core, the
proof of `lem:remainder-local`, "The fluctuation"; `linearisedFormC_apply_congr`): the bond `c`
itself, read on the unit lattice of `T^{(n+1)}`, and, if `c` is the central bond `b_0(c₀)` of a
bond `c₀ ∈ 𝖼(𝒪)`, the bonds with both ends in the two blocks of `c₀`. -/
def stepMoveReads (c : Fin 4 × Site (S.cellNum n)) : Set (D.stepCoordinateSets n hn).starBonds :=
  {b | (b : Fin 4 × Site (S.L * S.cellNum (n + 1))) =
      (c.1, c.2.cast (S.L_mul_cellNum_succ (by omega)).symm) ∨
    ∃ c₀ ∈ (D.stepCoordinateSets n hn).coarse,
      unitCentralBond S.L c₀ = (c.1, c.2.cast (S.L_mul_cellNum_succ (by omega)).symm) ∧
      blockPair S.L c₀.1 c₀.2 (b : Fin 4 × Site (S.L * S.cellNum (n + 1))).2 ∧
      blockPair S.L c₀.1 c₀.2 ((b : Fin 4 × Site (S.L * S.cellNum (n + 1))).2 +
        unit _ (b : Fin 4 × Site (S.L * S.cellNum (n + 1))).1)}

end Reads

section Move

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
  (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
  (V : Data G S)

/-- **The move `B'(A)` of a step at a complex fluctuation** (Core, `eq:fluctuation-coordinates`,
continued to `𝔤^c` in the proof of `lem:remainder-local`, "The fluctuation"): for a function `A` on
`𝖻^*(𝒪)` with values in `𝔤^c`, the form `CA - hD̃(CA)` at the reference field `V^{(n)}`
(`linearisedFormC` at `stepReference`), read on `T^{(n)}`.  At a real fluctuation it is the move
`stepMove` (`IsStepCoordinateSetting.stepMoveC_toLieC`). -/
def stepMoveC (A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) :
    Form1 N (S.cellNum n) :=
  Form1.cast (S.L_mul_cellNum_succ (by omega))
    (linearisedFormC hG r S.L (D.stepCoordinateSets n hn)
      (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig A)

variable {hr D hG 𝔱 a₀v a₁v n hn V}

/-- **The locality of the move** (Core, the proof of `lem:remainder-local`, "The fluctuation":
"the value of `𝔟` at a bond depends on `A` within the distance `2La_n` of the bond only"): two
fluctuations which agree on the bonds `stepMoveReads c` give moves with the same value at `c`
(`linearisedFormC_apply_congr`). -/
theorem stepMoveC_apply_congr {A A' : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG}
    {c : Fin 4 × Site (S.cellNum n)} (h : ∀ b ∈ D.stepMoveReads n hn c, A b = A' b) :
    D.stepMoveC hr hG 𝔱 a₀v a₁v n hn V A c.1 c.2 =
      D.stepMoveC hr hG 𝔱 a₀v a₁v n hn V A' c.1 c.2 := by
  rw [stepMoveC, stepMoveC, Form1.cast_apply_eq, Form1.cast_apply_eq]
  refine linearisedFormC_apply_congr S.odd_L (by have := S.three_le_cellNum_succ hn; omega)
    (fun _ _ _ _ _ _ _ ↦ rfl) (lieCForm_apply_congr fun hb ↦ h _ (Or.inl rfl))
    fun c₀ hc₀ hcb σ' w' h₁ h₂ ↦ lieCForm_apply_congr fun hb ↦ h _ (Or.inr ⟨c₀, hc₀, hcb, h₁, h₂⟩)

/-! ### The holomorphy and the bound -/

namespace IsStepCoordinateSetting

variable (hcs : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V)
include hcs

/-- **The move is holomorphic on the polydisc** (Core, the proof of `lem:remainder-local`, "The
fluctuation": `B'` is "holomorphic in `A`"): on `‖A‖_∞ < a_7 / (1 + 2L³C_ul)`
(`IsCoordinateSetting.analyticOnNhd_linearisedFormC`; the transport to `T^{(n)}` is linear). -/
theorem analyticOnNhd_stepMoveC :
    AnalyticOnNhd ℂ (D.stepMoveC hr hG 𝔱 a₀v a₁v n hn V) (ball 0 (coordMoveRadius r S.L)) := by
  intro A hA
  have h := hcs.isCoordinateSetting.analyticOnNhd_linearisedFormC hr S.odd_L
    (by have := S.three_le_cellNum_succ hn; omega) A hA
  exact (Form1.castL (S.L_mul_cellNum_succ (by omega))).analyticAt _ |>.comp h

/-- **The bound of the move** (Core, the proof of `lem:remainder-local`, "The fluctuation":
`‖B'‖_∞ ≤ 2‖B‖_∞`, with `C_ul ≤ C_um`, see the module docstring): on the polydisc
`‖A‖_∞ ≤ a_7 / (1 + 2L³C_ul)`, `‖B'(A)‖_∞ ≤ 2(1 + 2L³C_ul)‖A‖_∞`
(`IsCoordinateSetting.norm_linearisedFormC_le`). -/
theorem norm_stepMoveC_le {A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG}
    (hA : ‖A‖ ≤ coordMoveRadius r S.L) :
    ‖D.stepMoveC hr hG 𝔱 a₀v a₁v n hn V A‖ ≤ coordMoveConst r S.L * ‖A‖ := by
  have h := hcs.isCoordinateSetting.norm_linearisedFormC_le hr S.odd_L
    (by have := S.three_le_cellNum_succ hn; omega) hA
  rw [stepMoveC]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun μ ↦
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun x ↦ ?_
  rw [Form1.cast_apply_eq]
  exact (Form1.norm_apply_le _ μ _).trans h

/-- **At a real fluctuation the move is `stepMove`** (Core, `eq:fluctuation-coordinates`;
`linearisedFormC_toLieC`): for `A` with values in `𝔤` on the polydisc
`‖A‖_∞ ≤ a_7 / (1 + 2L³C_ul)`, the move of the complex fluctuation `A` is the move `B'(A)` of the
step, read in `𝔤^c`: on `𝖻(𝒪)` the form `B'_{V^{(n)}}(A)` has values in `𝔤`, the reference field
being a gauge field (`IsRealCoordinateSetting.lieForm_linearisedField`), and off `𝖻(𝒪)` both
vanish. -/
theorem stepMoveC_toLieC {A : D.StepFluct hG n hn}
    (hA : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖ ≤ coordMoveRadius r S.L) :
    D.stepMoveC hr hG 𝔱 a₀v a₁v n hn V (fun b ↦ LieSpace.toLieC hG (A b)) = fun μ x ↦
      (LieSpace.toLieC hG (D.stepMove hr hG 𝔱 a₀v a₁v n hn V 1 A (μ, x)) :
        Matrix (Fin N) (Fin N) ℂ) := by
  have hm : 2 ≤ S.cellNum (n + 1) := by have := S.three_le_cellNum_succ hn; omega
  have hreal := IsRealCoordinateSetting.of_gField hcs.isCoordinateSetting
  have hB : ‖unitProj r S.L (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
      (D.stepCoordinateSets n hn).coarse
        (lieForm hG (D.stepCoordinateSets n hn).starBonds A)‖ ≤ unitFixedRadius r S.L := by
    have h := hcs.isCoordinateSetting.norm_unitProj_lieCForm_le_unitFixedRadius hr S.odd_L hm
      (B := fun b ↦ LieSpace.toLieC hG (A b)) (by rwa [norm_toLieC_comp_eq_norm_lieForm])
    rwa [lieCForm_toLieC] at h
  have hlin := hreal.lieForm_linearisedField hr S.odd_L hm hB
  funext μ x
  rw [stepMoveC, linearisedFormC_toLieC, Form1.cast_apply_eq, LieSpace.coe_toLieC, stepMove,
    one_smul, stepFineMove_apply]
  split_ifs with h
  · rw [← hlin, lieForm_apply_of_mem _ h]
  · rw [linearisedForm_apply_of_notMem_fine _ _ h, map_zero]

/-- **The bound of the real move**: for a real fluctuation `A` on the polydisc, the move `B'(A)`
read in `𝔤^c` has `‖B'(A)‖_∞ ≤ 2(1 + 2L³C_ul)‖A‖_∞` (`norm_stepMoveC_le`, `stepMoveC_toLieC`). -/
theorem norm_toLieC_stepMove_le {A : D.StepFluct hG n hn}
    (hA : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖ ≤ coordMoveRadius r S.L) :
    ‖fun c ↦ LieSpace.toLieC hG (D.stepMove hr hG 𝔱 a₀v a₁v n hn V 1 A c)‖ ≤
      coordMoveConst r S.L * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖ := by
  have hA' : ‖fun b ↦ LieSpace.toLieC hG (A b)‖ ≤ coordMoveRadius r S.L := by
    rwa [norm_toLieC_comp_eq_norm_lieForm]
  have h := hcs.norm_stepMoveC_le hA'
  rw [hcs.stepMoveC_toLieC hA, norm_toLieC_comp_eq_norm_lieForm] at h
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun c ↦ h.trans' ?_
  rw [← Submodule.norm_coe]
  exact Form1.norm_apply_le (fun μ x ↦ (LieSpace.toLieC hG
    (D.stepMove hr hG 𝔱 a₀v a₁v n hn V 1 A (μ, x)) : Matrix (Fin N) (Fin N) ℂ)) c.1 c.2

/-- **The moves of the polydisc of the fluctuations lie in the ball of the field** (Core, the proof
of `lem:remainder-local`, "The fluctuation": `‖𝔟‖ ≤ Cr_*`): for `r_*` at most the radius of the
move and `2(1 + 2L³C_ul) r_* ≤ ε`, the move `B'(A)` of every `A` with `‖A‖_∞ < r_*` has
`‖B'(A)‖_∞ < ε` (`IsStepCoordinateSetting.norm_stepMoveC_le`). -/
theorem norm_stepMoveC_lt {rstar ε : ℝ} (hρ : rstar ≤ coordMoveRadius r S.L)
    (hε : coordMoveConst r S.L * rstar ≤ ε)
    {A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG} (hA : A ∈ ball 0 rstar) :
    ‖D.stepMoveC hr hG 𝔱 a₀v a₁v n hn V A‖ < ε := by
  have hA' := mem_ball_zero_iff.1 hA
  refine (hcs.norm_stepMoveC_le (hA'.le.trans hρ)).trans_lt (lt_of_lt_of_le ?_ hε)
  exact mul_lt_mul_of_pos_left hA' (coordMoveConst_pos hr.pos S.L_pos)

/-- **The real moves of the polydisc of the fluctuations lie in a ball** (Core, the proof of
`lem:remainder-local`, "The fluctuation"): for `r_*` at most the radius of the move and
`2(1 + 2L³C_ul) r_* ≤ a`, the move `B'(A)` of every real `A` with `‖A‖_∞ < r_*`, read in `𝔤^c`,
lies in the ball of radius `a` (`IsStepCoordinateSetting.norm_toLieC_stepMove_le`). -/
theorem toLieC_stepMove_mem_ball {rstar : ℝ} (hρ : rstar ≤ coordMoveRadius r S.L) {a : ℝ}
    (ha : coordMoveConst r S.L * rstar ≤ a)
    {A : D.StepFluct hG n hn} (hA : ‖lieForm hG _ A‖ < rstar) :
    (fun c ↦ LieSpace.toLieC hG (D.stepMove hr hG 𝔱 a₀v a₁v n hn V 1 A c)) ∈ ball 0 a := by
  rw [mem_ball_zero_iff]
  refine (hcs.norm_toLieC_stepMove_le (hA.le.trans hρ)).trans_lt (lt_of_lt_of_le ?_ ha)
  exact mul_lt_mul_of_pos_left hA (coordMoveConst_pos hr.pos S.L_pos)

end IsStepCoordinateSetting

end Move

end DomainSeq

end CoreLean.WilsonLoop
