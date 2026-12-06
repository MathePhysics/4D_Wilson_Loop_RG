import CoreLean.PairConcrete
import CoreLean.RelativeAverageLinear
import CoreLean.RelativeAverageReduce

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
`eq:average`: the set `𝒪_c` of `def:average` for the Core's averages) and
`RelativeAverage.LoopsGood` (the loops in the domain of the logarithm series), at the centres of
the relative averages and block averages which the operators read below each bond and each point
of the layers.

## Main definitions

* `CoreLean.RelativeAverage.LoopsIn inN V y μ h`: the loops of the bond from `y` in the direction
  `μ` lie in the set `inN`; for `inN = Average.InBall r` this is `V ∈ 𝒪_c` (`def:average`), and
  for `inN = {W | ‖W - 1‖ < 1}` upstream's `LoopsGood` (`loopsIn_iff_loopsGood`).

* `CoreLean.WilsonLoop.MeanTransportsConeBond h m k inN log U j κ y`: the cone condition of `Q_j`
  at the bond `(y, κ)` of `T^{(j)}`: `GoodAt` at both ends, and `LoopsIn inN` and `LoopsGood` at
  the centre of each relative average below the bond.
* `CoreLean.WilsonLoop.MeanTransportsConeSite h m k inN log U j y`: the cone condition of `Q'_j` at
  the site `y` of `T^{(j)}`: the relative exponents of the transports at the centre of each block
  average below `y` are at most `ϱ_m`.
* `CoreLean.PairConcrete.Data.HasMeanTransports d`: the cone conditions at every bond of the
  layers and at every point of `𝐁`: the transports read by `Q`, `Q^*`, `𝖢^{(2)}`, `Q'` and
  `Q'^*` at the pair are the means of `lem:group-mean`.

## Implementation notes

* **The averages.**  Upstream's cone conditions `SFCov.QGood1`, `SFCov.QGood` are stated for the
  averages `M` with the logarithm series on all of `GL(N, ℂ)` (`inN = True`, `log = LogM`).  The
  Core's averages take the logarithm on the ball of radius `r_G` (`Average.InBall r`,
  `Average.logU`), and the operators of a pair (`PairConcrete.Data`) take the domain and the
  logarithm as data; the conditions here take them as parameters too, and are upstream's at
  `(True, LogM)` (`meanTransportsConeBond_logM_iff`, `meanTransportsConeSite_logM_iff`, in
  `Core/SFCovBridge.lean`, apart so that this file does not import upstream's covariance theory).
* **The loops.**  The linear part `Q(V)` of the relative average at a bond (`RelativeAverage.Qlin`)
  is the derivative of the average with the logarithm series, which is holomorphic where the loops
  of the bond lie in the domain `‖W - 1‖ < 1` of the series (`LoopsGood`).  It is the linear part
  of the average `M` of the sequence only where `M` takes the first branch of `eq:average`, that is
  where the loops lie in the domain `inN` of the average (`LoopsIn inN`): for the Core's averages
  this is `V ∈ 𝒪_c`, the loops in the closed ball of radius `r_G` (`def:average`).  The cone
  condition of a bond asks both.  For `inN = Average.InBall r` with `r < 1` the first gives the
  second (`LoopsIn.loopsGood`), so that the loop condition is exactly the Core's `𝒪_c`; for
  `inN = True` the first is empty, so that the condition is upstream's.  (The condition on the
  transports, `GoodAt`, has upstream's radius `2^{-10}`, where the Core's `ϱ_m` is
  `min {2^{-10}, r_G/8}`: deviation ledger #195.)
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

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The loops of a bond in a set -/

namespace RelativeAverage

open BlockPaths AverageHolo

variable {n : ℕ}

/-- **The loops of a bond lie in a set** (Core, `def:average`): every loop `ℓ_c(x, Γ, Γ')` of the
bond `c = (y, y + L e_μ)`, `L = 2h + 1`, has its holonomy at `V` in the set `inN`.  For the domain
`inN` of an average this says that the average at `c` takes the first branch of `eq:average`
(`Average.avg`); for `inN = Average.InBall r` it is the condition `V ∈ 𝒪_c` of `def:average`, and
for `inN = {W | ‖W - 1‖ < 1}` it is upstream's `LoopsGood` (`loopsIn_iff_loopsGood`).

The ball of `𝒪_c` is closed, as in the Core.  At a configuration with a loop on its boundary,
`‖V(ℓ) - 1‖ = r_G`, the average need not be differentiable, so the Core's `Q(V)` (its linear
part) is not defined there, while `LoopsIn (Average.InBall r_G)` holds and the operators of upstream's
`PairConcrete.Data` are defined by their formulae (`RelativeAverage.Qlin`); as a hypothesis the
condition is therefore slightly weaker than the Core's at that boundary. -/
def LoopsIn (inN : GLN → Prop) (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Prop :=
  ∀ x Γ Γ', inN (V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1)
    (offP h) (ordG h) x Γ Γ'))

variable {inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop} {V : Config N n} {y : Site n}
  {μ : Fin 4} {h : ℕ}

/-- The loops lie in a larger set. -/
theorem LoopsIn.mono (hV : LoopsIn inN V y μ h) (hN : ∀ W : GLN, inN W → inN' W) :
    LoopsIn inN' V y μ h :=
  fun x Γ Γ' ↦ hN _ (hV x Γ Γ')

/-- The loops lie in the whole group: the condition is empty for the averages with the logarithm
series on all of `GL(N, ℂ)`. -/
@[simp]
theorem loopsIn_true : LoopsIn (fun _ ↦ True) V y μ h :=
  fun _ _ _ ↦ trivial

/-- Upstream's `LoopsGood` is `LoopsIn` with the domain `‖W - 1‖ < 1` of the logarithm series. -/
theorem loopsIn_iff_loopsGood :
    LoopsIn (fun W ↦ ‖(W : Mat) - 1‖ < 1) V y μ h ↔ LoopsGood V y μ h :=
  Iff.rfl

/-- If the loops lie in a set inside the domain `‖W - 1‖ < 1` of the logarithm series, they lie in
that domain (`LoopsGood`); for instance the loops of a configuration of the Core's `𝒪_c`, in the
ball `Average.InBall r_G` with `r_G < 1`. -/
theorem LoopsIn.loopsGood (hV : LoopsIn inN V y μ h)
    (hN : ∀ W : GLN, inN W → ‖(W : Mat) - 1‖ < 1) : LoopsGood V y μ h :=
  loopsIn_iff_loopsGood.1 (hV.mono hN)

/-- **Where the loops lie in the domain of an average, it takes the first branch** (Core,
`def:average`, `eq:average`): if the loops of the bond `c = (y, y + L e_μ)`, `L = 2h + 1`, lie in
the domain `inN` of the group mean, on which the logarithm `log` is the series `LogM`, then the
average `M(V)(c)` with `(inN, log)` is upstream's holomorphic average `avgM` (the first branch
`e^{iβ_c(V)} V([c])` with the series).  For the Core's average (`Average.InBall r_G`,
`Average.logU`) this is `M = avgM` on `𝒪_c`; it is why the cone condition of the mean transports
asks `LoopsIn inN`: there the linear part `Qlin` of `avgM` is the linear part of `M`. -/
theorem LoopsIn.avgG_eq_avgM [NeZero n] {log : GLN → Mat} (hV : LoopsIn inN V y μ h)
    (hlog : ∀ W : GLN, inN W → log W = LogM (W : Mat)) :
    avgG inN log V y μ h (2 * h + 1) = avgM V y μ h := by
  have e : ((2 * h + 1 : ℕ) : ℤ) = 2 * (h : ℤ) + 1 := by push_cast; ring
  have hV' : ∀ x Γ Γ', inN (V.hol (lpathZ (ι := Pts h) (P := fun x => Ords (offP h x)) y μ
      (2 * h + 1) (offP h) (ordG h) x Γ Γ')) := by
    rw [← e]
    exact hV
  rw [avgM, avgLogU_eq_avgLogZ, avgLogZ_eq_avgZ, e]
  unfold avgG avgZ Average.avg Average.beta
  have hs : ∀ x Γ Γ', log (V.hol (lpathZ (ι := Pts h) (P := fun x => Ords (offP h x)) y μ
      (2 * h + 1) (offP h) (ordG h) x Γ Γ')) = LogM ((V.hol (lpathZ (ι := Pts h)
      (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) :=
    fun x Γ Γ' ↦ hlog _ (hV' x Γ Γ')
  simp only [loop_eq_holZ, hV', hs, implies_true, ↓reduceIte]

end RelativeAverage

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
of `T^{(j)}` are means): the relative exponents of the transports of `𝐔^{(j-1)} = M^{j-1}(𝐔)` at
the centre of the block average of `y` are at most `ϱ_m = 2^{-10}`, and the same holds below every
point of its block.  This is upstream's `SFCov.QGood` for the averages with the domain `inN` and
the logarithm `log` (`meanTransportsConeSite_logM_iff`). -/
def MeanTransportsConeSite (h m k : ℕ) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (nn h m k 0)) : (j : ℕ) → Site (nn h m k j) → Prop
  | 0, _ => True
  | j + 1, y => (∀ x i, ‖expsG (Mpow h m k inN log U j) (up h m k j y) h x i‖ ≤ 1 / 1024) ∧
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
