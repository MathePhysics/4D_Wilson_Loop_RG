module

public import CoreLean.WilsonLoop.Core.GaussianNormalisation
public import CoreLean.WilsonLoop.Core.UnitFormReparam

/-!
# `Z^{(n)}` does not depend on the block size and the separation of the torus sequence

The Gaussian normalisation `Z^{(n)}(U)` of [WL] `eq:gaussian-normalisation`
(`gaussianNormalisation`) is the normalisation of the data of the form of the unit lattice of the
torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}` (`torusUnitData`, Core `def:polarisation`,
`thm:small-field-step`).  The torus sequence is formed with a block size `M = L^e` and a separation
`R`, which upstream's sequences record (`DomainSeq.torus`, `Lattices.SeqDom`).  Its domains do not
depend on them, so the data at `(e, R)` are those at `(e', R')` reparametrised
(`torusUnitData_eq_reparam`), and the form and the normalisation do not depend on `(e, R)`
(`Core/UnitFormReparam.lean`).  The lemmas comparing two choices of `(e, R)` carry the suffix
`_congr_params`.

## Main statements

* `CoreLean.WalkLocal.retainedBaseReblock_eq_reparam`: upstream's reblocking of a sequence is a
  reparametrisation.
* `CoreLean.WilsonLoop.torusUnitData_eq_reparam`: the data of the torus at `(e, R)` are those at
  `(e', R')` with the parameters `(e, R)`.
* `CoreLean.WilsonLoop.gaussianNormalisation_congr_params`: `Z^{(n)}(U)` does not depend on
  `(e, R)`.

## References

* [WL] `eq:gaussian-normalisation`; Core `def:polarisation`, `def:unit-form`,
  `thm:small-field-step`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices in
/-- **Upstream's reblocking is a reparametrisation**: `WalkLocal.retainedBaseReblock S m`, the
sequence `S` with the smaller block size `L^m` and the separation `R L^{M - m}`
(`RetainedBasePairSetting.lean`), is `S.reparam` at these parameters. -/
theorem WalkLocal.retainedBaseReblock_eq_reparam (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM)
    (hC : WalkLocal.RetainedBaseCells S m) :
    WalkLocal.retainedBaseReblock S m hm hC =
      S.reparam
        { mM := m
          mM_le := hm.trans S.mM_le
          R := S.R * S.L ^ (S.mM - m)
          one_le_R := (WalkLocal.retainedBaseReblock S m hm hC).one_le_R
          cubes := hC
          sep := (WalkLocal.retainedBaseReblock S m hm hC).sep } :=
  rfl

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : Scales) {e e' : ℕ}
  (he : e ≤ S.mT) (he' : e' ≤ S.mT) {R R' : ℕ} [NeZero R] [NeZero R'] (r : ℝ) (n : ℕ)
  (hn : n + 1 ≤ S.k)

omit [NeZero N] in
/-- **The data of the form of the torus at the block size `L^e` and the separation `R` are those
at `L^{e'}` and `R'` with the parameters `(e, R)`**: the domains `𝕋 = Ω_1 = ⋯ = Ω_{n+1}` of the
torus sequence do not depend on its parameters. -/
theorem torusUnitData_eq_reparam (U : Config N S.size) :
    torusUnitData hG S e he R r n hn U =
      (torusUnitData hG S e' he' R' r n hn U).reparam
        (torusUnitData hG S e he R r n hn U).S.params :=
  rfl

/-- **`Z^{(n)}(U)` does not depend on the block size `M = L^e` and the separation `R` of the torus
sequence** ([WL] `eq:gaussian-normalisation`: the normalisation of the step is defined on the full
torus, Core `def:polarisation`, `Ω_1 = ⋯ = Ω_{n+1} = 𝕋`, which has neither). -/
theorem gaussianNormalisation_congr_params (U : Config N S.size) :
    gaussianNormalisation hG S e he R r n hn U = gaussianNormalisation hG S e' he' R' r n hn U :=
  (congrArg (unitGaussianNormalisation hG)
    (torusUnitData_eq_reparam hG S he he' (R' := R') r n hn U)).trans
    (unitGaussianNormalisation_reparam hG _ _)

end WilsonLoop

end CoreLean
