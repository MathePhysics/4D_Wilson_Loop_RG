module

public import CoreLean.WilsonLoop.Core.LevelGaugeAverage
public import CoreLean.WilsonLoop.Core.SequenceOperatorsStar
public import CoreLean.WilsonLoop.Core.UnitAverageTrivial

/-!
# The composite of the coarse gauge averages

The coarse gauge average of the step `j` is `P̃_j = L² Q'(M^j(U))` compressed to the `𝔤`-valued
`ℓ²` `0`-forms (`levelGaugeAverage`, Supplement `S-eq:linear-setting`).  Where the block averages
`Q'(M^i(U))` preserve the `𝔤`-valued `0`-forms, the compressions compose, so that the composite
`P_j = P̃_{j-1} ⋯ P̃_0` is the compression of `L^{2j}` times upstream's composite
`Q'_j(U) = Q'(U^{(j-1)}) ⋯ Q'(U^{(0)})` (`SequenceOperators.Qpcomp`, Core
`def:relative-average-order`), as for the `1`-forms (`seqComp_levelStep`).

At the trivial configuration the averaged configurations are trivial (`Mpow_one`), the transports
of the blocks are `1`, so the block averages preserve `𝔤` (`QpStep_mem_lie`).  So `P_j(1)`
vanishes exactly on the `𝔤`-valued `0`-forms which `Q'_j(1)` annihilates
(`seqComp_levelGaugeAverage_one_apply_eq_zero_iff`).

## Main statements

* `CoreLean.SequenceOperators.Qpcomp_eq_seqComp`: `Q'_j(U)` is the composite of its steps.
* `CoreLean.SequenceOperators.Qpcomp_mem_lie`: `Q'_j(U)` preserves the `𝔤`-valued `0`-forms where
  its steps do.
* `CoreLean.SequenceOperators.QpStep_Mpow_one_mem_lie`,
  `CoreLean.WilsonLoop.blockAveragesPreserveLie_one`: at `U = 1` the block averages preserve `𝔤`.
* `CoreLean.WilsonLoop.seqComp_levelGaugeAverage`: **`P_j = L^{2j} Q'_j(U)`**, compressed to `𝔤`.
* `CoreLean.WilsonLoop.seqComp_levelGaugeAverage_one_apply_eq_zero_iff`: the kernel of `P_j(1)`.

## References

* Supplement `S-eq:linear-setting`, `S-sec:symbols` ("The operators").
* Core `eq:block-average`, `def:relative-average-order`.
-/

@[expose] public section

open LinearMap
open CoreLean.MultiscaleAverages CoreLean.RelativeAverage

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace SequenceOperators

variable {h m k : ℕ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **Upstream's composite `Q'_j(U)` is the composite of its steps** `Q'(M^i(U))`, `i < j` (Core
`def:relative-average-order`). -/
theorem Qpcomp_eq_seqComp (h m k : ℕ) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn h m k 0)) :
    ∀ j, Qpcomp h m k inN log U j =
      WilsonLoop.seqComp (fun i ↦ QpStep h m k i (Mpow h m k inN log U i)) j
  | 0 => rfl
  | j + 1 => by rw [Qpcomp_succ, WilsonLoop.seqComp_succ, Qpcomp_eq_seqComp h m k inN log U j]

end SequenceOperators

namespace WilsonLoop

open SequenceOperators in
/-- **The block averages `Q'(M^i(U))`, `i < j`, preserve the `𝔤`-valued `0`-forms** (Core
`eq:block-average`, `def:relative-average-order`): the hypothesis under which the composite
`Q'_j(U)` preserves `𝔤` (`SequenceOperators.Qpcomp_mem_lie`) and under which the composite of the
coarse gauge averages of the levels is its compression (`seqComp_levelGaugeAverage`).  It holds
where the transports of the blocks lie in `G`, near `U = 1`
(`MultiscaleAverages.eventually_QpStep_Mpow_mem_lie_nhds_one`) and at `U = 1`
(`blockAveragesPreserveLie_one`). -/
def BlockAveragesPreserveLie (G : GaugeGroup N) (h m k : ℕ)
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn h m k 0))
    (j : ℕ) : Prop :=
  ∀ i < j, ∀ l : Form0 N (nn h m k i), (∀ x, l x ∈ G.lie) →
    ∀ y, QpStep h m k i (Mpow h m k inN log U i) l y ∈ G.lie

end WilsonLoop

namespace SequenceOperators

variable {h m k : ℕ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

open WilsonLoop in
/-- **The composite `Q'_j(U)` of the block averages preserves the `𝔤`-valued `0`-forms** where its
steps `Q'(M^i(U))`, `i < j`, do (`WilsonLoop.seqComp_apply_mem`). -/
theorem Qpcomp_mem_lie {G : GaugeGroup N} (h m k : ℕ) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn h m k 0))
    {j : ℕ} (hQ : BlockAveragesPreserveLie G h m k inN log U j)
    {l : Form0 N (nn h m k 0)} (hl : ∀ x, l x ∈ G.lie) (y : Site (nn h m k j)) :
    Qpcomp h m k inN log U j l y ∈ G.lie := by
  rw [Qpcomp_eq_seqComp]
  exact WilsonLoop.seqComp_apply_mem (p := fun i (l : Form0 N (nn h m k i)) ↦ ∀ x, l x ∈ G.lie)
    hQ hl y

/-- **At the trivial configuration the block averages preserve `𝔤`**: the transports of the
blocks are `1` (`trans_oneC`, `QpStep_mem_lie`). -/
theorem QpStep_one_mem_lie {G : GaugeGroup N} (hG : G.LieInput) {j : ℕ}
    {l : Form0 N (nn h m k j)} (hl : ∀ x, l x ∈ G.lie) (y : Site (nn h m k (j + 1))) :
    QpStep h m k j 1 l y ∈ G.lie :=
  QpStep_mem_lie hG (fun y x ↦ by rw [← oneC_eq_one, trans_oneC]; exact G.carrier.one_mem) hl y

/-- **At the trivial configuration the block averages of every step preserve `𝔤`**, for a logarithm
with `log 1 = 0`: the averaged configurations of `1` are `1` (`Mpow_one`, `QpStep_one_mem_lie`). -/
theorem QpStep_Mpow_one_mem_lie {G : GaugeGroup N} (hG : G.LieInput) (hlog : log 1 = 0) {j : ℕ}
    {l : Form0 N (nn h m k j)} (hl : ∀ x, l x ∈ G.lie) (y : Site (nn h m k (j + 1))) :
    QpStep h m k j (Mpow h m k inN log 1 j) l y ∈ G.lie := by
  rw [Mpow_one hlog]
  exact QpStep_one_mem_lie hG hl y

end SequenceOperators

namespace WilsonLoop

open SequenceOperators GaugeGroup

variable {G : GaugeGroup N} (hG : G.LieInput) (h m k : ℕ)
  (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn h m k 0))

/-- **The composite of the coarse gauge averages is `L^{2j} Q'_j(U)`** (Supplement
`S-eq:linear-setting`; Core `def:relative-average-order`), compressed to the `𝔤`-valued `ℓ²`
`0`-forms, where the block averages `Q'(M^i(U))`, `i < j`, preserve `𝔤`: the compressions then
compose (`LieSpace.seqComp_compressL2`), as for the `1`-forms (`seqComp_levelStep`). -/
theorem seqComp_levelGaugeAverage {j : ℕ}
    (hQ : BlockAveragesPreserveLie G h m k inN log U j) :
    seqComp (levelGaugeAverage hG h m k inN log U) j =
      LieSpace.compressL2 hG
        ((((2 * h + 1 : ℕ) : ℂ) ^ (2 * j) • Qpcomp h m k inN log U j).restrictScalars ℝ) := by
  refine (LieSpace.seqComp_compressL2 fun i hi f y ↦ ?_).trans ?_
  · rw [LinearMap.restrictScalars_apply, LinearMap.smul_apply, Pi.smul_apply, ← Nat.cast_pow]
    exact G.natCast_smul_mem_lie (hQ i hi _ (LieSpace.valL2_apply_mem f) y) _
  · rw [seqComp_restrictScalars, seqComp_smul, ← pow_mul, Qpcomp_eq_seqComp]

variable {h m k inN log} in
include hG in
/-- **At the trivial configuration the block averages of the steps preserve `𝔤`**, for a logarithm
with `log 1 = 0` (`SequenceOperators.QpStep_Mpow_one_mem_lie`). -/
theorem blockAveragesPreserveLie_one (hlog : log 1 = 0) (j : ℕ) :
    BlockAveragesPreserveLie G h m k inN log 1 j :=
  fun _ _ _ hl y ↦ QpStep_Mpow_one_mem_lie hG hlog hl y

/-- **The composite of the coarse gauge averages at `U = 1` is `L^{2j} Q'_j(1)`**, compressed to
`𝔤`, for a logarithm with `log 1 = 0` (`seqComp_levelGaugeAverage`,
`blockAveragesPreserveLie_one`). -/
theorem seqComp_levelGaugeAverage_one (hlog : log 1 = 0) (j : ℕ) :
    seqComp (levelGaugeAverage hG h m k inN log 1) j =
      LieSpace.compressL2 hG
        ((((2 * h + 1 : ℕ) : ℂ) ^ (2 * j) • Qpcomp h m k inN log 1 j).restrictScalars ℝ) :=
  seqComp_levelGaugeAverage hG h m k inN log 1 (blockAveragesPreserveLie_one hG hlog j)

variable {h m k inN log}

/-- **The kernel of `P_j(1)`**: a `𝔤`-valued `0`-form is annihilated by the composite of the coarse
gauge averages at `U = 1` iff its values are annihilated by `Q'_j(1)`.  `P_j(1)` is the projection
on `𝔤` of `L^{2j} Q'_j(1)` (`seqComp_levelGaugeAverage_one`), whose values lie in `𝔤`
(`Qpcomp_mem_lie`), where the projection is injective (`LieSpace.valL2_projL2_of_mem`). -/
theorem seqComp_levelGaugeAverage_one_apply_eq_zero_iff (hlog : log 1 = 0) {j : ℕ}
    {f : LieSpace.L2 hG (Site (nn h m k 0))} :
    seqComp (levelGaugeAverage hG h m k inN log 1) j f = 0 ↔
      Qpcomp h m k inN log 1 j (LieSpace.valL2 hG _ f) = 0 := by
  have hmem : ∀ y, Qpcomp h m k inN log 1 j (LieSpace.valL2 hG _ f) y ∈ G.lie :=
    Qpcomp_mem_lie h m k inN log 1 (blockAveragesPreserveLie_one hG hlog j)
      (LieSpace.valL2_apply_mem f)
  have hc : (((2 * h + 1 : ℕ) : ℂ) ^ (2 * j)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  have hmem' : ∀ y, ((((2 * h + 1 : ℕ) : ℂ) ^ (2 * j) • Qpcomp h m k inN log 1 j).restrictScalars ℝ
      (LieSpace.valL2 hG _ f)) y ∈ G.lie := fun y ↦ by
    rw [LinearMap.restrictScalars_apply, LinearMap.smul_apply, Pi.smul_apply, ← Nat.cast_pow]
    exact G.natCast_smul_mem_lie (hmem y) _
  rw [seqComp_levelGaugeAverage_one hG h m k inN log hlog, LieSpace.compressL2_apply]
  constructor
  · intro e
    have e' := congrArg (LieSpace.valL2 hG _) e
    rw [LieSpace.valL2_projL2_of_mem hmem', map_zero, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply] at e'
    exact (smul_eq_zero.1 e').resolve_left hc
  · intro e
    rw [LinearMap.restrictScalars_apply, LinearMap.smul_apply, e, smul_zero, map_zero]

end WilsonLoop

end CoreLean
