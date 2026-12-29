module

public import CoreLean.WilsonLoop.Core.TorusUnitDataLatticeSymm
public import CoreLean.WilsonLoop.Core.UnitDataDilation

/-!
# The terms of the form of the torus data under the transports of the pairs

Core `def:unit-form`, `eq:unit-form`, `lem:permuted-grid-maps`, `lem:average`(iv),
`def:grid-maps`(iii): for a symmetry `h` of `T^{(n+1)}` with lift `ĥ`, and a gauge field `U`
with values in `G`, if the pairs of the torus data at `U` and at `ĥU` are related by a transport
(`PairConcrete.Data.Transport`) whose maps on the fine `1`-forms and on the functions on the
bonds of the layers are the pull-backs `ĥ^*_U` (`torusFinePullback`) and `ĥ`
(`torusLayerPullback`), then each of the first two terms of `eq:unit-form` is carried by the
pull-back `k^*_V` of the forms, `k = h.scale L`:

* the first term `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B'⟩`: the pairing of the layers is preserved
  (`pairLB_torusLayerPullback`), the operator of the pair at `ĥU` is the conjugate of that at `U`
  (`PairConcrete.Data.Transport.blockOperator_eq`), and the embedding intertwines `k^*_V` and `ĥ`
  (`embed_torusUnitData_act`);
* the second term `⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩`, where `h` carries the left side of
  `eq:unit-average` at the average `V`: the pairing with the current is preserved
  (`pairForm1_current_torusUnitData_act`), `H₁` is conjugated (`PairConcrete.Data.Transport.H1_eq`),
  and `C̃^{(2)}` and `h` are covariant (`unitC2H_torusUnitData_act`).

The third term `𝐆^{(2)}` is carried where the transports are means, and for the translations at
every configuration (`unitGaugeForm_pullback`, `unitGaugeForm_pullback_translation`).  The form
`Δ` of the unit lattice is the symmetrisation of their sum
(`unitForm_torusUnitData_act_of_transport`).

## Main statements

* `unitFormBlock_torusUnitData_act_of_transport`, `unitFormCurrent_torusUnitData_act_of_transport`:
  the first two terms of `eq:unit-form` are carried by the pull-backs along a transport.

## References

* Core `def:unit-form`, `eq:unit-form`, `lem:permuted-grid-maps`, `lem:average`(iv),
  `def:grid-maps`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

variable [CompactSpace G.carrier] (hr : G.IsLogRadius r)

omit [CompactSpace G.carrier] in
/-- **The first term of the form of the torus data is carried by the pull-backs along a transport
of the pairs** (Core `eq:unit-form`, `lem:permuted-grid-maps`, `def:grid-maps`(iii)): if the
pairs at `U` and at `ĥU` are related by a transport whose maps are the pull-backs `ĥ^*_U` and `ĥ`,
then `⟨k^*_V X, ((Q G₁ Q^*)⁻¹ - 𝖺)_{ĥU} k^*_V X'⟩ = ⟨X, ((Q G₁ Q^*)⁻¹ - 𝖺)_U X'⟩`,
`k = h.scale L` (`unitFormBlock_apply_map`). -/
theorem unitFormBlock_torusUnitData_act_of_transport {U : Config N S.size}
    {h : LatticeSymm (S.cellNum (n + 1))} {e₀ eB}
    (ht : PairConcrete.Data.Transport (S := torusOldSeq S e he R n hn) hG
      (torusUnitData hG S e he R r n hn U).pair
      (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).pair
      e₀ (torusFinePullback S e he R n hn h U).toLinearEquiv eB
      (torusLayerPullback S e he R r n hn h U))
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    unitFormBlock hG (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U))
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config X)
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config X') =
      unitFormBlock hG (torusUnitData hG S e he R r n hn U) X X' := by
  -- the `set`s keep `torusUnitData` folded; without them elaboration unfolds it (whnf timeout)
  set d := torusUnitData hG S e he R r n hn U
  set d' := torusUnitData hG S e he R r n hn
    (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)
  refine unitFormBlock_apply_map hG (d := d) (d' := d') _
    (torusLayerPullback S e he R r n hn h U) (c₁ := 1) (c₂ := 1) (c₃ := 1) (fun f g ↦ ?_) ?_
    (fun B ↦ ?_) (by norm_num) X X'
  · rw [one_mul]
    exact pairLB_torusLayerPullback h U f g
  · rw [one_smul]
    exact ht.blockOperator_eq
  · rw [one_smul]
    exact embed_torusUnitData_act hG h U B

include hr in
/-- **The second term of the form of the torus data is carried by the pull-backs along a transport
of the pairs** (Core `eq:unit-form`, `lem:permuted-grid-maps`, `lem:average`(iv)): at a gauge
field `U` with values in `G` at whose average `V` the symmetry `h` carries the left side of
`eq:unit-average` (`LatticeSymm.IsUnitAvgLogCovariant`), if the pairs at `U` and at `ĥU` are
related by a transport whose maps are the pull-backs `ĥ^*_U` and `ĥ`, then
`⟨H₁ h C̃^{(2)}(k^*_V X, k^*_V X'), 𝐉⟩_{ĥU} = ⟨H₁ h C̃^{(2)}(X, X'), 𝐉⟩_U`, `k = h.scale L`
(`unitFormCurrent_apply_map`). -/
theorem unitFormCurrent_torusUnitData_act_of_transport {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U) {h : LatticeSymm (S.cellNum (n + 1))}
    (hF : h.IsUnitAvgLogCovariant r S.L (torusUnitData hG S e he R r n hn U).config) {e₀ eB}
    (ht : PairConcrete.Data.Transport (S := torusOldSeq S e he R n hn) hG
      (torusUnitData hG S e he R r n hn U).pair
      (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).pair
      e₀ (torusFinePullback S e he R n hn h U).toLinearEquiv eB
      (torusLayerPullback S e he R r n hn h U))
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    unitFormCurrent hG (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U))
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config X)
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config X') =
      unitFormCurrent hG (torusUnitData hG S e he R r n hn U) X X' := by
  -- the `set`s keep `torusUnitData` folded; without them elaboration unfolds it (whnf timeout)
  set d := torusUnitData hG S e he R r n hn U
  set d' := torusUnitData hG S e he R r n hn
    (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)
  refine unitFormCurrent_apply_map hG (d := d) (d' := d') _
    (torusLayerPullback S e he R r n hn h U) (torusFinePullback S e he R n hn h U).toLinearEquiv
    (c₁ := 1) (c₂ := 1) (fun A ↦ ?_) ht.H1_eq (fun B B' ↦ ?_) (by norm_num) X X'
  · rw [one_mul]
    exact pairForm1_current_torusUnitData_act hG hU h A
  · rw [one_smul, show d'.sets.coarse = univ from coarse_torusUnitData hG _,
      show d.sets.coarse = univ from coarse_torusUnitData hG _]
    exact unitC2H_torusUnitData_act hG hr hU hF B B'

end WilsonLoop

end CoreLean
