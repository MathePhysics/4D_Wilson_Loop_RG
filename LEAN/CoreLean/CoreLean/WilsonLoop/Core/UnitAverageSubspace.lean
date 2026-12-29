module

public import CoreLean.WilsonLoop.Core.UnitAverageNearTrivial
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Slope

/-!
# Closed real subspaces preserved by the average on the unit lattice

Part (iv) of `lem:unit-average-bond` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
says that the objects of the average on the unit lattice at a bond `c` preserve `𝔤`, and the
lemma itself states them as maps of `𝔤^c`.  Both are the case of a closed real subspace `S` of
`M_N(ℂ)`: if the left side `F(B)(c)` of `eq:unit-average` lies in `S` for the forms `B` with values
in `S` on the bonds of the blocks `B^1(c)` and `‖B‖_c < a`, then so do its linear part
`D F(0)(c) B = L (Q̃ B)(c)`, the value `(Q̃ B)(c)` and the remainder `C̃(B)(c)`, and `q_c` maps `S`
into itself.  `Core/UnitAverageReal.lean` (`S = 𝔤`) and `Core/UnitAverageLieC.lean` (`S = 𝔤^c`, a
complex subspace seen as a real one) prove the statement on `F` and derive the others from here.

## Main statements

* `CoreLean.WilsonLoop.fderiv_unitAvgLog_apply_mem`: `D F(0)(c) B ∈ S`.
* `CoreLean.WilsonLoop.unitQ_apply_mem`, `unitC_apply_mem`: `(Q̃ B)(c) ∈ S` and `C̃(B)(c) ∈ S`.
* `CoreLean.WilsonLoop.unitQc_mapsTo`: `q_c` maps `S` into itself.

## Implementation notes

* The derivative is the limit of the slopes along the real ray `t ↦ t B`, whose points have
  values in `S` (`fderiv_apply_mem_of_eventually_ofReal_smul_mem`): only real scalars enter, so
  that `S` need only be a real subspace, and only the forms `t B` for small real `t` are used.
* Nothing here uses the hypothesis `IsNearTrivialWith` of the lemma: it enters through the
  statement on `F`.

## References

* Core, `lem:unit-average-bond`(iv) and its proof, `def:unit-average`.
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)} {c : Fin 4 × Site m}
  {S : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ)} {a : ℝ} {B : Form1 N (L * m)}

/-- **The linear part of `F` preserves a closed real subspace `S`** (Core, the proof of
`lem:unit-average-bond`(iv), for `S = 𝔤`): if `F(B')(c) ∈ S` for the forms `B'` with values in `S`
on the bonds of `B^1(c)` and `‖B'‖_c < a`, then `D F(0)(c) B ∈ S` for every form `B` with values in
`S` there.  It is the derivative at `t = 0` of `t ↦ F(tB)(c)`, which lies in `S` for small real `t`
(`fderiv_apply_mem_of_eventually_ofReal_smul_mem`). -/
theorem fderiv_unitAvgLog_apply_mem (hS : IsClosed (S : Set Mat)) (ha : 0 < a)
    (hF : ∀ B, Form1.ValuedIn (blockPair L c.1 c.2) S B → blockNorm L c B < a →
      unitAvgLog r L V B c.1 c.2 ∈ S)
    (hB : Form1.ValuedIn (blockPair L c.1 c.2) S B) :
    fderiv ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2) 0 B ∈ S := by
  refine fderiv_apply_mem_of_eventually_ofReal_smul_mem hS B ?_
  have hℓ : Continuous fun t : ℝ ↦ (t : ℂ) • B := Complex.continuous_ofReal.smul continuous_const
  have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ (t : ℂ) • B) ⁻¹' {B | blockNorm L c B < a} := by
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Complex.ofReal_zero, zero_smul,
      blockNorm_zero] using ha
  filter_upwards [((isOpen_setOf_blockNorm_lt c a).preimage hℓ).mem_nhds h0] with t ht
  rw [zero_add]
  exact hF _ (hB.ofReal_smul t) ht

/-- **`Q̃` preserves a closed real subspace `S`** (Core, the proof of `lem:unit-average-bond`(iv),
for `S = 𝔤`): under the hypothesis of `fderiv_unitAvgLog_apply_mem`, `(Q̃ B)(c) ∈ S` for every form
`B` with values in `S` on the bonds of `B^1(c)`: `(Q̃ B)(c) = L⁻¹ D F(0)(c) B`. -/
theorem unitQ_apply_mem (hS : IsClosed (S : Set Mat)) (ha : 0 < a)
    (hF : ∀ B, Form1.ValuedIn (blockPair L c.1 c.2) S B → blockNorm L c B < a →
      unitAvgLog r L V B c.1 c.2 ∈ S)
    (hB : Form1.ValuedIn (blockPair L c.1 c.2) S B) : unitQ r L V B c.1 c.2 ∈ S := by
  rw [unitQ_apply, show ((L : ℂ))⁻¹ = (((L : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.coe_smul]
  exact S.smul_mem _ (fderiv_unitAvgLog_apply_mem hS ha hF hB)

/-- **`C̃` preserves a closed real subspace `S`** (Core, `lem:unit-average-bond`(iv), for `S = 𝔤`):
under the hypothesis of `fderiv_unitAvgLog_apply_mem`, `C̃(B)(c) ∈ S` for every form `B` with values
in `S` on the bonds of `B^1(c)` and `‖B‖_c < a`: `C̃(B)(c) = F(B)(c) - L (Q̃ B)(c)`. -/
theorem unitC_apply_mem (hS : IsClosed (S : Set Mat)) (ha : 0 < a)
    (hF : ∀ B, Form1.ValuedIn (blockPair L c.1 c.2) S B → blockNorm L c B < a →
      unitAvgLog r L V B c.1 c.2 ∈ S)
    (hBg : Form1.ValuedIn (blockPair L c.1 c.2) S B) (hB : blockNorm L c B < a) :
    unitC r L V B c.1 c.2 ∈ S := by
  rw [unitC, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Nat.cast_smul_eq_nsmul]
  exact S.sub_mem (hF B hBg hB) (S.nsmul_mem (unitQ_apply_mem hS ha hF hBg) L)

/-- **`q_c` preserves a closed real subspace `S`** (Core, `lem:unit-average-bond`(iv), for
`S = 𝔤`): under the hypothesis of `fderiv_unitAvgLog_apply_mem`, `q_c` maps `S` into itself:
`q_c Z = (Q̃ δ_{b_0(c)} Z)(c)`, and `δ_{b_0(c)} Z` has values in `S` for `Z ∈ S`. -/
theorem unitQc_mapsTo (hS : IsClosed (S : Set Mat)) (ha : 0 < a)
    (hF : ∀ B, Form1.ValuedIn (blockPair L c.1 c.2) S B → blockNorm L c B < a →
      unitAvgLog r L V B c.1 c.2 ∈ S) :
    Set.MapsTo (unitQc r L V c) S S := fun _ hZ ↦
  unitQ_apply_mem hS ha hF (Form1.valuedIn_single _ hZ)

end WilsonLoop

end CoreLean
