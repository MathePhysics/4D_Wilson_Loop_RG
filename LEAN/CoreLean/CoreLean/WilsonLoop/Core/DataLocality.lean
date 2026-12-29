module

public import CoreLean.WilsonLoop.Core.DataBonds
public import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# The minimiser and the regularity on a union of cells read the bonds in it only

`Data.EqOnBondsUpTo n W` (`Core/DataBonds.lean`), the agreement of data up to the order `n` on the
bonds in `W`, is by definition agreement on the bonds `Scales.bondsUpTo n W`, in the language of
`Data.DependsOnBonds` (`Data.dependsOnBonds_bondsUpTo_iff`).  In that language the minimiser in the
axial gauge on a union `W` of cells of `T^{(n)}` reads the data on `bondsUpTo n W` only (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:minimiser` on a support, `lem:average`(ii)), and so
do its measurable form and the regularity of the data on `W` (`def:regular-data`).

## Main statements

* `Data.dependsOnBonds_isRegularData`: the regularity on a union `W` of cells of `T^{(n)}` reads
  the data on `bondsUpTo n W` only.
* `Data.EqOnBondsUpTo.measurableAxialMinimiser_eq`, `Data.dependsOnBonds_measurableAxialMinimiser`:
  the measurable minimiser on a union `W` of cells of `T^{(n)}` reads the data on `bondsUpTo n W`
  only.

## References

* Core, `thm:minimiser`, `lem:average`(ii), `def:support`, `def:regular-data`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Data

/-! ### The minimiser on a union of cells -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ}

/-- **The measurable minimiser on a union of cells reads the data in it only** (Core,
`thm:minimiser` on a support, `lem:average`(ii)): `Data.EqOnBondsUpTo.axialMinimiser_eq` for
`measurableAxialMinimiser`. -/
theorem EqOnBondsUpTo.measurableAxialMinimiser_eq {V V' : Data G S} (h : V.EqOnBondsUpTo n W V')
    (hn : n ≤ S.k) (hW : (S.cells n hn).IsUnion W) (hΩ1 : D.Ω 1 ⊆ W) (hΩ : D.Ω (n + 1) = ∅) :
    measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v V =
      measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  measurableOrConst_apply_congr (h.axialMinimiser_eq hn hW hΩ1 hΩ)

/-- **The regularity on a union `W` of cells of `T^{(n)}` reads the data on `bondsUpTo n W` only**
(Core, `def:regular-data`, `lem:average`(ii)), if `Ω_{n+1} = ∅`:
`Data.EqOnBondsUpTo.isRegularData_iff`. -/
theorem dependsOnBonds_isRegularData (hn : n ≤ S.k) (hW : (S.cells n hn).IsUnion W)
    (hΩ : D.Ω (n + 1) = ∅) (ε₁ : ℝ) :
    DependsOnBonds (fun V ↦ IsRegularData hr D W V ε₁) (S.bondsUpTo n W) :=
  dependsOnBonds_bondsUpTo_iff.2 fun _ _ h ↦ propext (h.isRegularData_iff hn hW hΩ)

/-- **The measurable minimiser on a union `W` of cells of `T^{(n)}` reads the data on
`bondsUpTo n W` only** (Core, `thm:minimiser` on a support, `lem:average`(ii)), if `Ω₁ ⊆ W` and
`Ω_{n+1} = ∅`. -/
theorem dependsOnBonds_measurableAxialMinimiser (hn : n ≤ S.k) (hW : (S.cells n hn).IsUnion W)
    (hΩ1 : D.Ω 1 ⊆ W) (hΩ : D.Ω (n + 1) = ∅) :
    DependsOnBonds (measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v) (S.bondsUpTo n W) :=
  dependsOnBonds_bondsUpTo_iff.2 fun _ _ h ↦ h.measurableAxialMinimiser_eq hn hW hΩ1 hΩ

end Data

end WilsonLoop

end CoreLean
