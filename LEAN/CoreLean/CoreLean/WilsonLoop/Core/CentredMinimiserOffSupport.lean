module

public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.ComplexMinimiserOffSupport
public import CoreLean.WilsonLoop.Core.ComponentSupport

/-!
# The minimiser about a centre on the layer zero and off its support

The minimiser about a centre `Z` on a support `W` (Core, `def:chain-pair`(ii)) is a configuration of
the whole lattice.  Off the bonds of `W` it is the field of the centre, and at the bonds of `W` with
no end in `Ω₁`, which are bonds of the layer zero, it is the prescribed datum.  So two such
minimisers, whose data agree on the layer zero and whose centres are continued in the same way, are
equal at all bonds which leave the domain `Ω₁`, although their supports differ.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsCentredMinimiserDefined.apply_of_notMem_bondsIn`: the value off
  the support.
* `CoreLean.WilsonLoop.DomainSeq.IsCentredMinimiserDefined.apply_eq_datum`: the value at the bonds
  of the layer zero in the support.

## References

* Core, the convention after `def:successive-sequences`, `def:chain-pair`(ii),
  `def:regular-fields`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq.IsCentredMinimiserDefined

open RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v : ℝ}
  {Z : MinimiserCentre G S} {V : ComplexData N S}

/-- **Off the bonds of the support the minimiser about a centre is the field of the centre** (Core,
`def:chain-pair`(ii)). -/
theorem apply_of_notMem_bondsIn (h : D.IsCentredMinimiserDefined hG W a₀v Z V) (hW : D.HasCollar W)
    {b : Fin 4 × Site S.size} (hb : b ∉ bondsIn W) :
    D.centredMinimiser hG W Z V b.1 b.2 = Z.field b.1 b.2 :=
  h.isSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem_bondsIn hW h.layerRows_mem hb

/-- **At the bonds of the layer zero the minimiser about a centre is the datum** (Core,
`def:regular-fields`(ii), `M^0(U) = U`), if the data are a move of those of the centre of a size
`t < log 2`: at the bonds of the support with no end in `Ω₁`. -/
theorem apply_eq_datum [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (ha₀ : 0 ≤ a₀v) (hc : a₀v ≤ regAvgSmallConst G r S.L)
    (h : D.IsCentredMinimiserDefined hG W a₀v Z V) (hW : D.HasCollar W) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht : t < Real.log 2)
    (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W)
      (Z.data.toComplex i) t (V i)) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W)
    (h₁ : b.2 ∉ D.Ω 1) (h₂ : b.2 + unit _ b.1 ∉ D.Ω 1) :
    D.centredMinimiser hG W Z V b.1 b.2 = V 0 b.1 (b.2.cast S.cellNum_zero.symm) := by
  obtain ⟨μ, x⟩ := b
  set V' := (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D
    with hV'
  set B := WilsonLoop.layerRows V' (Z.data.toLayer D) with hB
  -- the rows of the data are at most `t`
  have hBt : ‖B‖ ≤ t := by
    have h := (ComplexData.layerRows_toLayer_mem_rowPolydiscC (D := D) ht₀ ht fun i hi ↦
      GaugeGroup.IsMoveOn.piecewise (s := fun i hi ↦ S.bondsWithin i hi W) (hV i hi) hG ht₀).2
    rwa [ComplexData.toLayer_toComplex] at h
  have hmoved : retainedBackgroundMovedData (Z.data.toLayer D) B = V' :=
    funext fun c ↦ expU_I_smul_layerRows_mul (h.norm_mul_inv_sub_one_lt c)
  have hl : (μ, x.cast S.cellNum_zero.symm) ∈ D.layerBonds 0 (Nat.zero_le _) :=
    mem_layerBonds_zero_cast_iff.2 ⟨h₁, h₂⟩
  have key := h.isSupportBackgroundBase.complexAxialMinimiser_apply_eq_datum hr hRM ha₀ hc hW
    (s := ‖B‖) h.layerRows_mem.2 (hBt.trans_lt ht) (B := B) ⟨h.layerRows_mem.1, le_rfl⟩ hb h₁ h₂ hl
  rw [hmoved] at key
  refine key.trans ((ComplexData.toLayer_toLBond _ _ _ hl).trans ?_)
  refine ComplexData.piecewise_apply_of_mem (Nat.zero_le _) (Scales.mem_bondsWithin.2 ⟨?_, ?_⟩)
  · exact Eq.subst (motive := (· ∈ W)) (S.centre_cells_zero_cast x).symm (mem_bondsIn.1 hb).1
  · exact Eq.subst (motive := (· ∈ W)) (S.centre_cells_zero_cast_add_unit x μ).symm
      (mem_bondsIn.1 hb).2

end CoreLean.WilsonLoop.DomainSeq.IsCentredMinimiserDefined
