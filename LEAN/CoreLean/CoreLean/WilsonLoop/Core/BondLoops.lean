module

public import CoreLean.AverageCanonical
public import CoreLean.RelativeAverageDefs
public import CoreLean.RelativeAverageLinear

/-!
# The loops of a bond lie in a set

The average of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`) at a bond
`c = (y, y + L e_μ)`, `L = 2h + 1`, takes its first branch `e^{iβ_c(V)} V([c])` when every loop
`ℓ_c(x, Γ, Γ')` of the bond (`def:block-paths`) has its holonomy in the domain of the logarithm;
for the Core's average this is the set `𝒪_c` of the configurations whose loops satisfy
`‖V(ℓ) - 1‖ ≤ r_G`.  This file names the condition for an arbitrary set of matrices, so that the
domains of all the averages in use are instances of one notion: the Core's ball
(`Average.InBall r_G`), the open balls on which the average is holomorphic, the domain
`‖W - 1‖ < 1` of upstream's logarithm series (`RelativeAverage.LoopsGood`), and the whole group for
upstream's averages with the series on all of `GL(N, ℂ)`.

## Main definitions

* `CoreLean.RelativeAverage.LoopsIn inN V y μ h`: the loops of the bond from `y` in the direction
  `μ`, with `h` points on each side of the centre of a block, lie in the set `inN`.

## Main statements

* `CoreLean.RelativeAverage.LoopsIn.mono`: the condition is monotone in the set.
* `CoreLean.RelativeAverage.loopsIn_true`: the loops lie in the whole group.
* `CoreLean.RelativeAverage.LoopsIn.avgG_eq_avgM`: where the loops lie in the domain of an average
  on which its logarithm is the series, the average takes the first branch of `eq:average`, and is
  upstream's holomorphic average `avgM`.
* `CoreLean.RelativeAverage.loopsIn_iff_loopsGood`, `CoreLean.RelativeAverage.LoopsIn.loopsGood`:
  upstream's `LoopsGood` is `LoopsIn` for the open unit ball.

## Implementation notes

The file is low in the import graph (it needs only the loops `AverageHolo.lpath`, the block paths
of `CoreLean.BlockPaths`, the average `AverageHolo.avgG`, upstream's `RelativeAverage.avgM` and
upstream's `RelativeAverage.LoopsGood`), so that both the Core's averages on the lattices `L * n`
(`Core/BlockAverageLocality.lean`, where `Config.avgLoopsAt_iff_loopsIn` identifies `𝒪_c` with
`LoopsIn (Average.InBall r)` for odd `L`, and `Core/MultiscaleBridge.lean`, where
`Config.blockAverage_eq_avgM` is `LoopsIn.avgG_eq_avgM`) and upstream's relative averages
(`Core/SequenceMeanTransports.lean`) can use it.  The bounds from small plaquettes
(`loopsIn_of_plaqBoundHS`, `lem:average-domain`(i)) are in `Core/AverageDomain.lean`.

## References

* Core, `def:average`, `eq:average`, `def:block-paths`, `lem:average-domain`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace RelativeAverage

open BlockPaths AverageHolo

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The loops of a bond lie in a set** (Core, `def:average`): every loop `ℓ_c(x, Γ, Γ')` of the
bond `c = (y, y + L e_μ)`, `L = 2h + 1`, has its holonomy at `V` in the set `inN`.  For the domain
`inN` of an average this says that the average at `c` takes the first branch of `eq:average`
(`Average.avg`); for `inN = Average.InBall r` it is the condition `V ∈ 𝒪_c` of `def:average`
(`Config.avgLoopsAt_iff_loopsIn`), and for `inN = {W | ‖W - 1‖ < 1}` it is upstream's `LoopsGood`
(`loopsIn_iff_loopsGood`).

The ball of `𝒪_c` is closed, as in the Core.  At a configuration with a loop on its boundary,
`‖V(ℓ) - 1‖ = r_G`, the average need not be differentiable, so the Core's `Q(V)` (its linear
part) is not defined there, while `LoopsIn (Average.InBall r_G)` holds and the operators of
upstream's `PairConcrete.Data` are defined by their formulae (`RelativeAverage.Qlin`); as a
hypothesis the condition is therefore slightly weaker than the Core's at that boundary. -/
def LoopsIn (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (V : Config N n) (y : Site n) (μ : Fin 4)
    (h : ℕ) : Prop :=
  ∀ x Γ Γ', inN (V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1)
    (offP h) (ordG h) x Γ Γ'))

variable {inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop} {V : Config N n} {y : Site n}
  {μ : Fin 4} {h : ℕ}

/-- The loops lie in a larger set. -/
theorem LoopsIn.mono (hV : LoopsIn inN V y μ h)
    (hN : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, inN W → inN' W) : LoopsIn inN' V y μ h :=
  fun x Γ Γ' ↦ hN _ (hV x Γ Γ')

/-- The loops lie in the whole group: the condition is empty for the averages with the logarithm
series on all of `GL(N, ℂ)`. -/
@[simp]
theorem loopsIn_true : LoopsIn (fun _ ↦ True) V y μ h :=
  fun _ _ _ ↦ trivial

/-! ### The average at a bond whose loops lie in its domain -/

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

/-! ### Upstream's `LoopsGood` -/

section LoopsGood

open scoped Matrix.Norms.L2Operator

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

end LoopsGood

end RelativeAverage

end CoreLean
