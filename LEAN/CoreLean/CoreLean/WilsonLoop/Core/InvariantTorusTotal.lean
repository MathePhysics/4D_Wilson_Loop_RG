module

public import CoreLean.WilsonLoop.Core.PartialTotal
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry

/-!
# The total of an invariant family and the function of the polarisation

Core (`BALABAN_CORE.tex`), `def:polarisation`: the sum of all terms of a family at the minimal
configurations `U_j(e^{iB})` of the torus is the function `Φ` of the polarisation at the real data
`B` near `0`. Here the family is any which is invariant on sets of pairs containing the small fields
(`RegularFamily.IsInvariant`), so that the statements apply to the families of `def:regular-terms`
and of `def:derived-terms`.

## Main statements

* `RegularFamily.IsInvariant.eventually_torusTotal_eq_polPhi`: the total is the function.
* `RegularFamily.IsInvariant.eventually_polPhi_fieldEquiv`: the covariance of the function of the
  polarisation from that of the total.

## Implementation notes

The cases of a family of regular terms are `RegularFamily.IsRegular.eventually_torusTotal_eq_polPhi`
and `RegularFamily.IsRegular.eventually_polPhi_fieldEquiv` (`Core/FamilyTorusTotal.lean`).

## References

* Core `def:polarisation`, `def:regular-terms`, `def:derived-terms`.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedSmallField RetainedGauge _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}

namespace RegularFamily

variable {P₀ : DerivedConstants P.setting.hG C.L}
  {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {r : ℝ} {hr : G.IsLogRadius r}
  {K : MinimiserConstants G r C.L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]

/-- **The total of a family at the minimal configurations is the function of the polarisation at the
real data near `0`** (Core `def:polarisation`), for a family which is invariant on sets of pairs
which contain the small fields: the case of all domains of
`IsInvariant.eventually_torusTotal_torusMovedMinimiser_eq_partialPhi`. -/
theorem IsInvariant.eventually_torusTotal_eq_polPhi {𝔘 : PairSets N (C.pi (n + 1) hn)}
    (hE : E.IsInvariant G 𝔘) (h𝔘 : HasSmallFields P.setting.hG (C.spacing 0 : ℂ) 𝔘)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG),
      E.torusTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) B =
      polPhi C.seqDom c E.toTermFamily
        (zoneField _ P.setting.pair hn (C.toScales.cellNum_eq_nn hn).symm B) := by
  refine (hE.eventually_torusTotal_torusMovedMinimiser_eq_partialPhi hP₀ hP hL H hK hR hLe c
    h𝔘).mono fun B hB ↦ hB.trans ?_
  rw [CubeSystem.cellDomains_univ]
  exact congrFun (partialPhi_polDomains C.seqDom c E.toTermFamily) _

/-- **The covariance of the function of the polarisation at the real data from that of the total**
(Core `def:regular-terms`(iv)). -/
theorem IsInvariant.eventually_polPhi_fieldEquiv {𝔘 : PairSets N (C.pi (n + 1) hn)}
    (hE : E.IsInvariant G 𝔘) (h𝔘 : HasSmallFields P.setting.hG (C.spacing 0 : ℂ) 𝔘)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn)
    {h : LatticeSymm (C.cellNum (n + 1))}
    (hcov : E.torusTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) ∘
          h.fieldEquiv (LieSpace P.setting.hG) =ᶠ[𝓝 0]
      E.torusTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn)) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG),
      polPhi C.seqDom c E.toTermFamily (zoneField _ P.setting.pair hn
        (C.toScales.cellNum_eq_nn hn).symm (h.fieldEquiv (LieSpace P.setting.hG) B)) =
      polPhi C.seqDom c E.toTermFamily
        (zoneField _ P.setting.pair hn (C.toScales.cellNum_eq_nn hn).symm B) := by
  have h1 := hE.eventually_torusTotal_eq_polPhi h𝔘 hP₀ hP hL H hK hR hLe c
  have h2 : Tendsto (h.fieldEquiv (LieSpace P.setting.hG)) (𝓝 0) (𝓝 0) := by
    simpa using (h.fieldEquiv (LieSpace P.setting.hG)).continuous.tendsto 0
  filter_upwards [h1, h2.eventually h1, hcov] with B hB hB₂ hB₃
  rw [← hB₂, ← hB]
  exact hB₃

end RegularFamily

end CoreLean.WilsonLoop

end
