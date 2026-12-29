module

public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.BoxWeightSupport
public import CoreLean.WilsonLoop.Core.GaugeFixingAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryLogarithm

/-!
# A field in the support of the weight of a box is near the background of the box

In the support of the weight of a box (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:box-weight`; `CubeTestParams.IsBoxWeightSupport`) the cut-offs bound the logarithms of
`V(b) V^r_Λ(b)⁻¹` on the bonds `b` with an end in the box `Λ`, and the two fields agree on the other
bonds.  So the field is near `V^r_Λ` on every bond (`lem:logarithm`(iii)), and its plaquettes are
near those of `V^r_Λ`.  The proof of `prop:history-regular`, "An operation of an order `n`: the
data", uses this for the data in a relic region.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.IsBoxWeightSupport.norm_sub_le`: the field is within
  `(1 + κ) c` of `V^r_Λ` on every bond, `c` the scale of the cut-offs.
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxWeightSupport.plaqSmallOn`: its plaquettes exceed the
  bound of those of `V^r_Λ` by at most `4(1 + κ) c`.

## References

* Core, `eq:box-weight`, `def:box-background`(iii), `lem:logarithm`(iii), the proof of
  `prop:history-regular`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace CubeTestParams

variable {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)}
  {V : GField G (C.cellNum n)}

/-- **In the support of the weight of the box the field is near `V^r_Λ`** (Core, the proof of
`prop:history-regular`, with `eq:box-weight` and `lem:logarithm`(iii)):
`‖V(b) - V^r_Λ(b)‖ ≤ (1 + κ) c` on every bond, for the softness `κ` and the scale `c` of the
cut-offs.  On the bonds with an end in `Λ` the cut-off bounds the logarithm of `V(b) V^r_Λ(b)⁻¹`; on
the others the two fields agree. -/
theorem IsBoxWeightSupport.norm_sub_le {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hV : P.IsBoxWeightSupport 𝔱 n hn Z Λ s h κ c V) (μ : Fin 4) (x : Site (C.cellNum n)) :
    ‖(((V μ x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) -
      (((P.boxBackground 𝔱 n hn Z Λ s h V μ x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)‖ ≤ (1 + κ) * c := by
  by_cases hb : (μ, x) ∈ C.bondsMeeting n hn Λ
  swap
  · rw [boxBackground_mem_extensions (μ, x) hb, sub_self, norm_zero]
    positivity
  have hcut := boxWeightCutoff_ne_zero_iff.1 hV.2 _ hb
  have hlt := hV.1.bondDeviation_lt_one _ hb
  have hlog : ‖bondLog V (P.boxBackground 𝔱 n hn Z Λ s h V) (μ, x)‖ < (1 + κ) * c :=
    (div_lt_iff₀ hc).1 (lt_of_not_ge (mt (softChiReal_eq_zero hκ) hcut))
  rw [norm_bondLog_eq_norm_logM] at hlog
  rw [bondDeviation_eq_ofReal, ENNReal.ofReal_lt_one] at hlt
  rw [← LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _))]
  exact (norm_sub_one_le_norm_logM (G.unitary _ (Subtype.prop _)) hlt).trans hlog.le

/-- **The plaquettes of a field in the support of the weight of the box** (Core, the proof of
`prop:history-regular`): if the plaquettes of `V^r_Λ` in `Z` are at most `e`, those of the field are
at most `e + 4(1 + κ) c`. -/
theorem IsBoxWeightSupport.plaqSmallOn [NeZero N] {κ c e : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hV : P.IsBoxWeightSupport 𝔱 n hn Z Λ s h κ c V)
    (he : C.PlaqSmallOn n hn Z e (P.boxBackground 𝔱 n hn Z Λ s h V)) :
    C.PlaqSmallOn n hn Z (e + 4 * ((1 + κ) * c)) V := fun p hp ↦
  (GField.plaqDev_le_add_of_norm_sub_le (hV.norm_sub_le hκ hc) p).trans
    (add_le_add (he p hp) le_rfl)

end CubeTestParams

end WilsonLoop

end CoreLean
