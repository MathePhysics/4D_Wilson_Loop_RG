module

public import CoreLean.PairConcrete
public import CoreLean.WilsonLoop.Core.BondLoops
public import CoreLean.RelativeAverageLinear
public import CoreLean.RelativeAverageReduce

/-!
# The transports read by the operators of a sequence

The operators of a pair of a sequence of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:operators`, `def:landau-operators`) read the transports of the blocks (`def:group-mean`(ii))
of the averaged configurations `M^l(𝐔)` below the layers: the average `Q` of `1`-forms through the
linear parts of the relative averages (`eq:composite-linear-part`, `prop:relative-average`), whose
site factors are made of transports, the part `𝖢^{(2)}` of the second order of the remainder
through the same relative averages, and the average `Q'` of `0`-forms through the block averages
(`eq:block-average`), which transport by them.  The Core uses these operators "at a pair at which
[they] exist" (`def:unit-form`), that is where these transports are the means of
`lem:group-mean`, holomorphic in the configuration.

Upstream's transports (`RelativeAverage.trans`) are total: the exponent of the mean is a chosen
solution of `eq:group-mean` (`MeanTransports.meanV`), which is unique, holomorphic and covariant
only where the relative exponents are small.  This file names the condition under which the
transports read by the operators are the means: upstream's conditions `RelativeAverage.GoodAt`
(the quotients of the holonomies of the paths of a block in the domain of the logarithm, the
relative exponents in the open ball of radius `ϱ_m = 2^{-10}`), `RelativeAverage.LoopsIn` (the
loops of the average of a bond in the domain of the average, where it takes the first branch of
`eq:average`: the set `𝒪_c` of `def:average` for the Core's averages; `Core/BondLoops.lean`) and
`RelativeAverage.LoopsGood` (the loops in the domain of the logarithm series), at the centres of
the relative averages and block averages which the operators read below each bond and each point
of the layers.

## Main definitions

* `CoreLean.WilsonLoop.MeanTransportsConeBond h m k inN log U j κ y`: the cone condition of `Q_j`
  at the bond `(y, κ)` of `T^{(j)}`: `GoodAt` at both ends, and `LoopsIn inN` and `LoopsGood` at
  the centre of each relative average below the bond.
* `CoreLean.WilsonLoop.MeanTransportsConeSite h m k inN log U j y`: the cone condition of `Q'_j` at
  the site `y` of `T^{(j)}`: `GoodAt` at the centre of each block average below `y`.
* `CoreLean.PairConcrete.Data.HasMeanTransports d`: the cone conditions at every bond of the
  layers and at every point of `𝐁`: the transports read by `Q`, `Q^*`, `𝖢^{(2)}`, `Q'` and
  `Q'^*` at the pair are the means of `lem:group-mean`.

## Implementation notes

* **The averages.**  Upstream's cone conditions `SFCov.QGood1`, `SFCov.QGood` are stated for the
  averages `M` with the logarithm series on all of `GL(N, ℂ)` (`inN = True`, `log = LogM`).  The
  Core's averages take the logarithm on the ball of radius `r_G` (`Average.InBall r`,
  `Average.logU`), and the operators of a pair (`PairConcrete.Data`) take the domain and the
  logarithm as data; the conditions here take them as parameters too.  At `(True, LogM)` the
  condition of a bond is upstream's (`meanTransportsConeBond_logM_iff`), and that of a site implies
  upstream's (`MeanTransportsConeSite.qGood`), both in `Core/SFCovBridge.lean`, apart so that this
  file does not import upstream's covariance theory.
* **The sites.**  Upstream's `SFCov.QGood` bounds only the relative exponents of the transports at
  the centres of the blocks.  Since the logarithm `LogM` is a total function, that bound says
  nothing about the quotients of the holonomies, which may be far from `1`: the transports need
  not be the means of `lem:group-mean`, and their covariance under the isometries of a sequence
  (`SignedPerm.trans_config_of_goodAt`) is not available.  `MeanTransportsConeSite` asks `GoodAt`
  there, as `MeanTransportsConeBond` does at the ends of the bonds, so that the transports read by
  `Q'` are means; it is the cone condition of a bond at the first end of the bond
  (`MeanTransportsConeBond.meanTransportsConeSite`).
* **The loops.**  The linear part `Q(V)` of the relative average at a bond (`RelativeAverage.Qlin`)
  is the derivative of the average with the logarithm series, which is holomorphic where the loops
  of the bond lie in the domain `‖W - 1‖ < 1` of the series (`LoopsGood`).  It is the linear part
  of the average `M` of the sequence only where `M` takes the first branch of `eq:average`, that is
  where the loops lie in the domain `inN` of the average (`LoopsIn inN`): for the Core's averages
  this is `V ∈ 𝒪_c`, the loops in the closed ball of radius `r_G` (`def:average`).  The cone
  condition of a bond asks both.  For `inN = Average.InBall r` with `r < 1` the first gives the
  second (`LoopsIn.loopsGood`, `Core/BondLoops.lean`), so that the loop condition is exactly
  the Core's `𝒪_c`; for `inN = True` the first is empty, so that the condition is upstream's.
  (The condition on the transports, `GoodAt`, has upstream's radius `2^{-10}`, where the Core's
  `ϱ_m` is `min {2^{-10}, r_G/8}`: deviation ledger #195.)
* **The cones.**  `Q_j(𝐔) = Q(𝐔^{(j-1)}) ⋯ Q(𝐔^{(0)})` is a composition of linear maps on whole
  lattices, but its value at a bond of `T^{(j)}` reads `Q(𝐔^{(j-1)})` only at that bond, whose
  relative average reads its argument only on the bonds of its box (`RelativeAverage.Qlin_box'`),
  and so on down to `T^{(0)}`; `MeanTransportsConeBond` asks the conditions exactly on that cone,
  as upstream's `SFCov.QGood1` does.  The same holds for `Q'_j` and the blocks of the block
  averages below a site (`SFCov.QGood`).
* **The radius.**  `GoodAt` asks the relative exponents in the open ball of radius `ϱ_m`, the
  radius under which `lem:group-mean` states the covariance of the mean under the complex gauge
  transformations near `G`; the mean itself is defined for exponents up to `2ϱ_m`
  (`def:group-mean`(i)).  The ball is open so that the condition persists for the moved
  configurations `e^{iB}𝐔` with `B` near `0` (`RelativeAverage.eventually_goodAt`), where the
  linear parts and the parts of the second order are derivatives.

## References

* Core, `def:average`, `def:group-mean`, `lem:group-mean`, `prop:relative-average`,
  `eq:block-average`, `eq:composite-linear-part`, `def:operators`, `def:landau-operators`,
  `def:unit-form`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MultiscaleAverages

open RelativeAverage

/-- **The average of a sequence at a bond whose loops lie in its domain** (Core, `def:average`):
if the loops of the bond `(L y, κ)` of `T^{(j)}` lie in the domain `inN` of the group mean, on
which `log` is the series `LogM`, then `M(V)_κ(y)` is upstream's holomorphic average `avgM` at
that bond (`LoopsIn.avgG_eq_avgM`). -/
theorem Mcfg_apply_eq_avgM_of_loopsIn {h m k : ℕ} {inN : GLN → Prop} {log : GLN → Mat} {j : ℕ}
    {V : Config N (nn h m k j)} {κ : Fin 4} {y : Site (nn h m k (j + 1))}
    (hV : LoopsIn inN V (up h m k j y) κ h) (hlog : ∀ W : GLN, inN W → log W = LogM (W : Mat)) :
    Mcfg h m k inN log j V κ y = avgM V (up h m k j y) κ h :=
  hV.avgG_eq_avgM hlog

end MultiscaleAverages

namespace WilsonLoop

open MultiscaleAverages RelativeAverage BlockPaths LatticePaths

/-! ### The cone conditions -/

section Cone

/-- **The cone condition of `Q_j` at a bond** (the transports read by `Q_j(𝐔)` at the bond
`(y, y + e_κ)` of `T^{(j)}` are means, and `Q(𝐔^{(j-1)})` is the linear part of the average
there): the transports of `𝐔^{(j-1)} = M^{j-1}(𝐔)` at both ends of the relative average of the
bond are holomorphic means (`GoodAt`), its loops lie in the domain `inN` of the average, so that
the average takes the first branch of `eq:average` (`LoopsIn`; the Core's `𝒪_c` for
`inN = Average.InBall r_G`, `def:average`), and in the domain of the logarithm series
(`LoopsGood`), and the same holds below every bond of its box.  For `inN = True` this is
upstream's `SFCov.QGood1` (`meanTransportsConeBond_logM_iff`). -/
def MeanTransportsConeBond (h m k : ℕ) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (nn h m k 0)) : (j : ℕ) → Fin 4 → Site (nn h m k j) → Prop
  | 0, _, _ => True
  | j + 1, κ, y => GoodAt (Mpow h m k inN log U j) (up h m k j y) h ∧
      GoodAt (Mpow h m k inN log U j) (cPlus (up h m k j y) κ h) h ∧
      LoopsIn inN (Mpow h m k inN log U j) (up h m k j y) κ h ∧
      LoopsGood (Mpow h m k inN log U j) (up h m k j y) κ h ∧
      ∀ ρ z, BoxBond (up h m k j y) h κ ρ z → MeanTransportsConeBond h m k inN log U j ρ z

/-- **The cone condition of `Q'_j` at a site** (the transports read by `Q'_j(𝐔)` at the site `y`
of `T^{(j)}` are means, `def:group-mean`, `lem:group-mean`): the transports of
`𝐔^{(j-1)} = M^{j-1}(𝐔)` at the centre `L y` of the block average of `y` (`eq:block-average`) are
holomorphic means (`GoodAt`: the quotients of the holonomies of the paths of the block in the
domain of the logarithm, the relative exponents in the open ball of radius `2^{-10}`), and the
same holds below every point of its block.  It is the condition `MeanTransportsConeBond` asks of
the transports at the first end of a bond (`MeanTransportsConeBond.meanTransportsConeSite`).
Upstream's `SFCov.QGood` asks only the bound on the exponents, which follows
(`MeanTransportsConeSite.qGood`).

The radius departs from the Core: `GoodAt`, inherited from upstream, asks the exponents strictly
below `2^{-10}`, where `def:group-mean`(i) asks them at most `2ϱ_m`, with
`ϱ_m = min {2^{-10}, r_G/8}`. -/
def MeanTransportsConeSite (h m k : ℕ) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (nn h m k 0)) : (j : ℕ) → Site (nn h m k j) → Prop
  | 0, _ => True
  | j + 1, y => GoodAt (Mpow h m k inN log U j) (up h m k j y) h ∧
      ∀ x : Pts h, MeanTransportsConeSite h m k inN log U j (ofs (up h m k j y) (offP h x))

variable {h m k : ℕ} (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) {U : Config N (nn h m k 0)}

/-- At the scale `0` the cone condition of a bond is empty. -/
@[simp]
theorem meanTransportsConeBond_zero (κ : Fin 4) (y : Site (nn h m k 0)) :
    MeanTransportsConeBond h m k inN log U 0 κ y :=
  trivial

/-- At the scale `0` the cone condition of a site is empty. -/
@[simp]
theorem meanTransportsConeSite_zero (y : Site (nn h m k 0)) :
    MeanTransportsConeSite h m k inN log U 0 y :=
  trivial

end Cone

end WilsonLoop

/-! ### The pairs at which the operators read means -/

namespace PairConcrete

open Lattices SequenceIndex SequenceAverages WilsonLoop

/-- **The transports read by the operators of the pair are means** (Core, `def:unit-form`: "a pair
at which the operators [...] exist"; `def:average`, `def:group-mean`, `lem:group-mean`): the cone
condition of `Q` at every bond of the layers (`MeanTransportsConeBond`), which covers the
transports read by `Q`, its transpose `Q^*` and the part `𝖢^{(2)}` of the second order of the
remainder, and the loops of the averages read there (in the domain of the average of the pair, the
Core's `𝒪_c` for `pairData`), and that of `Q'` at every point of `𝐁` (`MeanTransportsConeSite`),
which covers those read by `Q'` and `Q'^*`, for the averages of the pair.  These are all the
transports which the operators of `def:landau-operators` read, and the condition asks nothing
elsewhere. -/
structure Data.HasMeanTransports {S : SeqDom} (d : Data S N) : Prop where
  /-- The cone condition of `Q` at every bond of the layers. -/
  layerBond : ∀ c : LBond S,
    MeanTransportsConeBond (hS S) S.mT S.k d.inN d.log d.U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)
  /-- The cone condition of `Q'` at every point of `𝐁`. -/
  layerPoint : ∀ y : BPt S,
    MeanTransportsConeSite (hS S) S.mT S.k d.inN d.log d.U y.1.1 (crd S y.1.1 y.1.2)

end PairConcrete

end CoreLean
