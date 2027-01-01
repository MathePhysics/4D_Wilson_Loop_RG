module

public import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
public import CoreLean.WilsonLoop.Core.AverageDomain
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.WeightedActionCongr

/-!
# The first average in the localised artefact — block averages and weighted actions

The first average of run B is taken with the logarithm series on every loop, and is a configuration
of the finest lattice of run A. The localised blocking artefact is bounded for the block average of
a gauge field, with the logarithm of the group. The two agree at a bond whose loops lie in the ball
of the logarithm, and a weighted action only reads the bonds of the plaquettes of nonzero weight.
So the two forms of the artefact agree when the plaquettes near the support of the weight are small.

## Main statements

* `CoreLean.MultiscaleAverages.firstAverage_cast_eq_blockAverage`,
  `CoreLean.MultiscaleAverages.firstAverage_cast_eq_blockAverage_of_avgLoopsAt`: the two averages
  at one bond, for a configuration and for a gauge field.
* `CoreLean.MultiscaleAverages.weightedAction_firstAverage_eq`: the weighted actions of the two
  averages, if the loops of the bonds of the plaquettes of nonzero weight are near `1`.
* `CoreLean.MultiscaleAverages.weightedAction_firstAverage_sub_eq`: the two forms of the artefact
  of a gauge field with small plaquettes near the support of the weight.

## Implementation notes

The bonds of `T^{(0)}` are written on the lattice of the index `1` of run B, and `Site.cast` carries
them to the lattice of the index `0` of run A. The four bonds of a plaquette form a finite set
without a condition on its cardinality, because they can coincide on a small torus.

## References

Supplement, `def:two-local-sequences`, `eq:localised-artefact`, `lem:artefact-increment`,
`prop:two-run-remainder`; Core, `def:average`, `lem:average-domain`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open BlockHolonomies BlockPaths Blocks LatticePaths WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The weighted action of a transported configuration, with the transported weight, is the
weighted action of the configuration (`eq:localised-artefact`, the sum over the fine plaquettes). -/
@[simp]
theorem WilsonLoop.weightedAction_cast {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n')
    (w : Site n → ℝ) (U : Config N n) :
    weightedAction (w ∘ Site.cast e.symm) (U.cast e) = weightedAction w U := by
  subst e
  rfl

namespace MultiscaleAverages

variable {h m k : ℕ} {r : ℝ}

local notation "L" => (2 * h + 1)
local notation "eF" => nn_succ h m (k + 1) 0 (Nat.succ_pos k)
local notation "eC" => nn_succ_succ h m k 0
local notation "avg" => firstAverage (h := h) (m := m) (k := k) (fun _ ↦ True)
  (fun W ↦ LogM (W : Mat))

/-- **The first average at a bond is the block average** (Supplement,
`def:two-local-sequences`(iii); Core, `def:average`), for a configuration whose loops at the bond
lie in the ball of the radius `r`. The bond is written on the lattice of the index `1` of run B. -/
theorem firstAverage_cast_eq_blockAverage (V : Config N (nn h m (k + 1) 0)) (μ : Fin 4)
    (y : Site (nn h m (k + 1) 1)) (hV : (V.cast eF).AvgLoopsAt r L μ y) :
    avg V μ (y.cast eC) = (V.cast eF).blockAverage r L μ y := by
  rw [firstAverage, Config.cast_apply_cast]
  exact Mcfg_LogM_of_avgLoopsAt (Nat.succ_pos k) V μ y hV

/-- **The weighted action of the first average is that of the block average** (Supplement,
`eq:localised-artefact`, the sum over the coarse plaquettes), if the loops of the four bonds of
every plaquette of nonzero weight lie in the ball of the radius `r`. The weight at a coarse site is
that of the centre of its block. -/
theorem weightedAction_firstAverage_eq (V : Config N (nn h m (k + 1) 0))
    (w : Site (nn h m (k + 1) 0) → ℝ)
    (hV : ∀ y : Site (nn h m (k + 1) 1), w ((scaleSite L y).cast (Eq.symm eF)) ≠ 0 →
      ∀ μ ν : Fin 4, μ < ν →
        ∀ b ∈ ({(μ, y), (ν, y + unit _ μ), (μ, y + unit _ ν), (ν, y)} :
          Finset (Fin 4 × Site (nn h m (k + 1) 1))), (V.cast eF).AvgLoopsAt r L b.1 b.2) :
    weightedAction (w ∘ (firstGrid h m k).centre) (avg V) =
      weightedAction (fun y ↦ w ((scaleSite L y).cast (Eq.symm eF)))
        ((V.cast eF).blockAverage r L) := by
  have hc (y : Site (nn h m (k + 1) 1)) :
      (firstGrid h m k).centre (y.cast eC) = (scaleSite L y).cast (Eq.symm eF) := by
    rw [firstGrid_centre_cast, up_eq_cast_scaleSite rfl (Nat.succ_pos k)]
  rw [← weightedAction_cast (Eq.symm eC)]
  simp only [Function.comp_def, hc]
  refine weightedAction_congr_of_plaq fun y hy μ ν hμν ↦ ?_
  have hb (b) (hb : b ∈ ({(μ, y), (ν, y + unit _ μ), (μ, y + unit _ ν), (ν, y)} : Finset _)) :
      (avg V).cast (Eq.symm eC) b.1 b.2 = (V.cast eF).blockAverage r L b.1 b.2 := by
    rw [Config.cast_apply_eq]
    exact firstAverage_cast_eq_blockAverage V b.1 b.2 (hV y hy μ ν hμν b hb)
  rw [plaq_eq, plaq_eq, hb (μ, y) (by simp), hb (ν, y + unit _ μ) (by simp),
    hb (μ, y + unit _ ν) (by simp), hb (ν, y) (by simp)]

variable {G : GaugeGroup N} [CompactSpace G.carrier] (hr : G.IsLogRadius r)

/-- **The first average of a gauge field at a bond is its block average**
(`firstAverage_cast_eq_blockAverage`; Supplement, `def:two-local-sequences`(iii)). -/
theorem firstAverage_cast_eq_blockAverage_of_avgLoopsAt (V : GField G (nn h m (k + 1) 0))
    (μ : Fin 4) (y : Site (nn h m (k + 1) 1)) (hV : (V.cast eF).toConfig.AvgLoopsAt r L μ y) :
    avg V.toConfig μ (y.cast eC) = (blockAverage G hr L (V.cast eF)).toConfig μ y := by
  rw [GField.toConfig_cast] at hV
  rw [firstAverage_cast_eq_blockAverage _ μ y hV, ← GField.toConfig_cast]
  rfl

/-- **The two forms of the localised artefact of a gauge field agree** (Supplement,
`eq:localised-artefact`, as used in `prop:two-run-remainder`(ii)): with the first average of run B,
and with the block average on the lattice `L` times finer. The plaquettes are at most `α`, with
`√N · 4L² α ≤ r`, on the two blocks of each of the four bonds of a coarse plaquette of nonzero
weight (Core, `lem:average-domain`(i)); no condition is made away from the support. -/
theorem weightedAction_firstAverage_sub_eq (V : GField G (nn h m (k + 1) 0))
    (w : Site (nn h m (k + 1) 0) → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.sqrt N * (4 * ((L : ℕ) : ℝ) ^ 2 * α) ≤ r)
    (hP : ∀ y : Site (nn h m (k + 1) 1), w ((scaleSite L y).cast (Eq.symm eF)) ≠ 0 →
      ∀ μ ν : Fin 4, μ < ν →
        ∀ b ∈ ({(μ, y), (ν, y + unit _ μ), (μ, y + unit _ ν), (ν, y)} :
          Finset (Fin 4 × Site (nn h m (k + 1) 1))),
          PlaqBoundHS (V.cast eF).toConfig (RegB (scaleSite L b.2) h ∪
            RegB (ofs (scaleSite L b.2) (Pi.single b.1 ((L : ℕ) : ℤ))) h) α) :
    weightedAction (w ∘ (firstGrid h m k).centre) (avg V.toConfig) -
        weightedAction w V.toConfig =
      weightedAction (fun y ↦ w ((scaleSite L y).cast (Eq.symm eF)))
          (blockAverage G hr L (V.cast eF)).toConfig -
        weightedAction (w ∘ Site.cast (Eq.symm eF)) (V.cast eF).toConfig := by
  have hh : L / 2 = h := by omega
  have hfine : weightedAction (w ∘ Site.cast (Eq.symm eF)) (V.cast eF).toConfig =
      weightedAction w V.toConfig := by
    rw [GField.toConfig_cast, weightedAction_cast]
  rw [hfine, weightedAction_firstAverage_eq (r := r) V.toConfig w fun y hy μ ν hμν b hb ↦ ?_,
    ← GField.toConfig_cast]
  · rfl
  · rw [← GField.toConfig_cast]
    refine (V.cast eF).avgLoopsAt_of_plaqBoundHS ⟨h, rfl⟩ hα hsmall b.1 b.2 ?_
    rw [hh]
    exact hP y hy μ ν hμν b hb

end MultiscaleAverages

end CoreLean
