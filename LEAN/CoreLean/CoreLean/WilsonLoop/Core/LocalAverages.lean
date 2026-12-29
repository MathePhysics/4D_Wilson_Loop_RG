module

public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.MinimiserExistence
public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.SequenceSupport

/-!
# The local iterated averages — `M^j = Mpow` on the backward cone of a bond

The average `M` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`) takes the
second branch `U([c])` of `eq:average` at a bond `c` off `𝒪_c`; upstream's holomorphic average
(`CoreLean.MultiscaleAverages.Mpow` with the domain `True` and the series `LogM`, which is
`RetainedGauge.averaged` and enters `RetainedVariational.DataFibre`) does not.  The two agree on
the global domain `𝒪` (`CoreLean.WilsonLoop.toConfig_averagePow_eq_Mpow_LogM`,
`Core/MultiscaleBridge.lean`).  The regular fields `𝔘(α₀)` of `def:regular-fields`(i) control the
plaquettes only on the domains `Ω_j`, so they need not lie in `𝒪`.  This file proves the local
statement that the constraints of `𝔙(V)` (`def:regular-fields`(ii)) need.

By the locality of the average (`lem:average`(ii)), `M^j(U)(c)` reads `M^{j-1}(U)` only on the
bonds of the two blocks `B(c₋) ∪ B(c₊)` of `c`, and so, iterating, `M^j(U)(c)` reads only the
averages of the lower orders on the *backward cone* of `c`.  If every average of this cone takes
the first branch of `eq:average`, then `M^j(U)(c)` is upstream's holomorphic `Mpow U j` at `c`.
On the lattices of a run the cone of a bond `c` of `T^{(i)}` is that of
`CoreLean.WilsonLoop.fineAvgDomainOn` on the blocks `B^i(c₋) ∪ B^i(c₊)` of order `i`
(`CoreLean.WilsonLoop.Scales.bondCells`), and the domain `𝒪_W = layerAvgDomain` asks exactly this
for the bonds of the layers.  For `U ∈ 𝔘_W(α)` with `0 ≤ α ≤ c₂`, a sequence with `2L ≤ RM`,
and a set `W` which contains the blocks of the bonds of the layers with both ends in `W`
(`CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks`: the supports of `def:support` (with
`R₂ M₁ ≥ 2`), the torus, the supports of the cubes;
`CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain`) the constraints
of `𝔙_W(V)` therefore read upstream's holomorphic averages.

## Main statements

* `CoreLean.AverageHolo.avgG_congr`, `CoreLean.WilsonLoop.avgG_scaleSite_congr`,
  `CoreLean.Config.blockAverage_congr`: the locality of the average as an equality, for every
  domain and logarithm of the group mean, and for the average `M` of `def:average`
  (`lem:average`(ii)).
* `CoreLean.Config.blockAverage_mem_of_mem_blockPair`: the average at a bond of a configuration with
  values in `G` on the bonds of its two blocks lies in `G` (`lem:average`(i), (ii)).
* `CoreLean.WilsonLoop.stepAverage_apply_congr`: the locality of the average `M` of a step,
  from `T^{(i)}` to `T^{(i+1)}`, for fields which agree on the bonds of a union of cells containing
  the ends of the bond.
* `CoreLean.MultiscaleAverages.Mcfg_apply_congr`: the locality of upstream's average `Mcfg`, for
  every domain and logarithm.
* `CoreLean.MultiscaleAverages.IsBlockCone`: a union of backward cones of the iterated average.
* `CoreLean.MultiscaleAverages.Mpow_apply_congr_of_cone`: upstream's iterated average, for every
  domain and logarithm of the group mean, reads a configuration on a union of backward cones only
  at its bonds of `T^{(0)}`.
* `CoreLean.MultiscaleAverages.Mpow_LogM_apply_of_cone`: on a family of bonds closed under the
  locality of the average, on which every average takes the first branch of `eq:average`,
  upstream's holomorphic `Mpow` is `Mpow` with the domain and the logarithm of the Core.
* `CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM`: on the domain of the averages read on a
  union `W` of cells of `T^{(j)}`, `M^i(U)(c) = Mpow U i (c)` for `i ≤ j` and the bonds `c` of
  `T^{(i)}` with both ends in `W`.
* `CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM_of_mem_layerAvgDomain`: the same on `𝒪_W`
  for the bonds of the layers.
* `CoreLean.WilsonLoop.mem_fieldsWithData_iff_Mpow_LogM`,
  `CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.mem_constraintSet_iff_Mpow_LogM`: on `𝒪_W`,
  and on `𝔘_W(α)` for `α ≤ c₂`, the constraints of `𝔙_W(V)` are the constraints
  `Mpow U j (c) = V(c)` of upstream's data fibres;
  `CoreLean.WilsonLoop.DomainSeq.Support.mem_constraintSet_iff_Mpow_LogM` and
  `CoreLean.WilsonLoop.mem_constraintSet_iff_Mpow_LogM` are the cases of a support of
  `def:support` and of a union of cells of `T^{(j)}` with `Ω_{j+1} = ∅`.

## Implementation notes

* The locality as an equality has two special cases upstream:
  `CoreLean.StraightExtension.average_locality` (the chart average `avgB`) and
  `CoreLean.RelativeAverage.avgM_local` (the average `avgM` with `Log`, which is `avgG` with the
  domain `True` and the series `LogM`, `CoreLean.RelativeAverage.avgM_eq_avgG` in
  `Core/MultiscaleBridge.lean`).
  `CoreLean.AverageHolo.avgG_congr` states it once for `avgG` with any domain and logarithm,
  reusing upstream's `CoreLean.RelativeAverage.val_eq_of_pos` and
  `CoreLean.StraightExtension.hol_congr_of`.
* Upstream's `CoreLean.RetainedRegionalRegularAverages.retained_regional_chart_agreement`
  (`RetainedRegionalRegularAverages.lean`) is a sibling induction over the backward cone: on the
  averaging regions `Rg` of a bond it compares the holomorphic `Mpow` with the chart averages
  `chartLevels` of a gauge field which agrees with the configuration there and has small
  plaquettes there; `Mpow_LogM_apply_of_cone` compares it with the Core's `M^j` under the
  first-branch condition alone.
* The cone is a hypothesis of `Mpow_LogM_apply_of_cone`: a family `C i` of bonds of upstream's
  lattices `T^{(i)}` which with a bond `c` of `T^{(i+1)}` contains the bonds of `T^{(i)}` of its
  two blocks, read on the lattice `L · nn (i + 1)` of `CoreLean.WilsonLoop.blockPair`.  Any family
  with this property will do; on the lattices of a run it is the family of the bonds with both
  ends in a union of cells.
* Upstream's `RetainedVariational.DataFibre` is stated on the torus with upstream's sequences of
  domains (`Lattices.SeqDom`); `mem_fieldsWithData_iff_Mpow_LogM` is its counterpart on a support
  `W` for our sequences (`CoreLean.WilsonLoop.DomainSeq`).  Identifying the two sets needs, in
  addition, the translation of the sequences of domains.

## References

* Core, `def:average`, `eq:average`, `def:block-paths`, `lem:average`(ii),
  `lem:average-domain`(i), `def:regular-fields`, `def:support`, `prop:regular-averages`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open MultiscaleAverages AverageHolo WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Locality of the average as an equality -/

namespace AverageHolo

open AxialReference BlockPaths LatticePaths StraightExtension

variable {n : ℕ} [NeZero n]

/-- **Locality of the average** (Core, `lem:average`(ii)), as an equality: two configurations
which agree on the bonds with both ends in the two blocks `B(c₋) ∪ B(c₊)` of the bond `c` from `y`
in the direction `μ` have the same average at `c`, for every domain and every logarithm of the
group mean.  Upstream's `CoreLean.StraightExtension.average_locality` (the chart average) and
`CoreLean.RelativeAverage.avgM_local` (the average with `Log`) are special cases. -/
theorem avgG_congr {h : ℕ} (hn : 4 * h + 2 ≤ n) (inN : GLN → Prop) (log : GLN → Mat)
    {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, (Bm y h z ∨ Bp y h μ z) → (Bm y h (z + unit n ν) ∨ Bp y h μ (z + unit n ν)) →
      V ν z = V' ν z) :
    avgG inN log V y μ h (2 * h + 1 : ℕ) = avgG inN log V' y μ h (2 * h + 1 : ℕ) := by
  have hval := RelativeAverage.val_eq_of_pos (S := fun z ↦ Bm y h z ∨ Bp y h μ z) hVV
  have hpath : ∀ γ : List (Bond n), (∀ t ∈ γ, (Bm y h t.site ∨ Bp y h μ t.site) ∧
      (Bm y h t.plus ∨ Bp y h μ t.plus)) → V.hol γ = V'.hol γ := fun γ hγ ↦
    hol_congr_of γ fun t ht ↦ hval t (hγ t ht).1 (hγ t ht).2
  have hnd : ∀ x Γ, (ordG h x Γ).Nodup := fun x Γ ↦ (ordG_perm h x Γ).nodup_iff.2 (by decide)
  have hseg := (paths_in (y := y) hn μ (inM_zero h) [] List.nodup_nil).2.2
  rw [ofs_zero] at hseg
  simp only [avgG, avgZ]
  congr 1
  · exact funext fun x ↦ funext fun Γ ↦ hpath _ (paths_in hn μ (offP_inM h x) _ (hnd x Γ)).1
  · exact funext fun x ↦ hpath _ (paths_in hn μ (offP_inM h x) [] List.nodup_nil).2.2
  · exact funext fun x ↦ funext fun Γ' ↦ hpath _ (paths_in hn μ (offP_inM h x) _ (hnd x Γ')).2.1
  · exact hpath _ hseg

end AverageHolo

/-- **Locality of the average at a bond of the coarse lattice**: two configurations of the lattice
`L` times finer which agree on the bonds of the two blocks `B(c₋) ∪ B(c₊)` of a bond `c` have the
same average at `c`, for an odd `L` and every domain and logarithm of the group mean. -/
theorem WilsonLoop.avgG_scaleSite_congr {n L : ℕ} [NeZero (L * n)] (hL : Odd L) (hn : 2 ≤ n)
    (inN : GLN → Prop) (log : GLN → Mat) (μ : Fin 4) (y : Site n) {U U' : Config N (L * n)}
    (hU : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → U σ w = U' σ w) :
    avgG inN log U (scaleSite L y) μ (L / 2) L = avgG inN log U' (scaleSite L y) μ (L / 2) L := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  unfold blockPair at hU
  rw [hh] at hU ⊢
  exact avgG_congr (by have := Nat.mul_le_mul_left (2 * h + 1) hn; omega) inN log hU

/-- **Locality of the average `M` of `def:average`** (Core, `lem:average`(ii);
`Config.blockAverage`): two configurations which agree on the positive bonds with both ends in
the two blocks `B^1(c_-) ∪ B^1(c_+)` of the bond `c` from `y` in the direction `μ` have the same
average at `c`, for an odd `L` and a block lattice with at least two points per side. -/
theorem Config.blockAverage_congr {r : ℝ} {L m : ℕ} [NeZero (L * m)] (hL : Odd L) (hm : 2 ≤ m)
    {U U' : Config N (L * m)} {μ : Fin 4} {y : Site m}
    (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → U σ w = U' σ w) :
    U.blockAverage r L μ y = U'.blockAverage r L μ y :=
  WilsonLoop.avgG_scaleSite_congr hL hm _ _ μ y h

/-- **The average of a configuration with values in `G` on the two blocks lies in `G`** (Core,
`lem:average`(i), (ii)): a configuration whose values on the positive bonds with both ends in the
two blocks `B^1(c_-) ∪ B^1(c_+)` of the bond `c` lie in `G` has its average at `c` in `G`, for an
odd `L` and a block lattice with at least two points per side, under the first sentence of
`lem:lie-algebra` (`GaugeGroup.LieInput`).  By the locality of the average
(`Config.blockAverage_congr`) it is the average of the configuration which is `1` off these
bonds, a configuration with values in `G` (`Config.blockAverage_mem_of_isGField`). -/
theorem Config.blockAverage_mem_of_mem_blockPair {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ}
    (hr : G.IsLogRadius r) {L m : ℕ} [NeZero (L * m)] (hL : Odd L) (hm : 2 ≤ m)
    {U : Config N (L * m)} {μ : Fin 4} {y : Site m}
    (hU : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → U σ w ∈ G.carrier) :
    U.blockAverage r L μ y ∈ G.carrier := by
  classical
  let U' : Config N (L * m) := fun σ w ↦
    if blockPair L μ y w ∧ blockPair L μ y (w + unit _ σ) then U σ w else 1
  have hU' : LatticeKappa.IsGField G U' := fun σ w ↦ by
    simp only [U']
    split_ifs with h
    · exact hU σ w h.1 h.2
    · exact G.carrier.one_mem
  rw [Config.blockAverage_congr (U' := U') hL hm fun σ w hw hw' ↦ by simp [U', hw, hw']]
  exact Config.blockAverage_mem_of_isGField hG hr L hU' μ y

/-! ### Locality of upstream's average and the backward cone -/

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **Locality of upstream's average** (Core, `lem:average`(ii)): `Mcfg(V)(c)` depends only on
the values of `V` on the bonds of the two blocks `B(c₋) ∪ B(c₊)` of `c`, read on the lattice
`L · nn (j + 1)`, `L = 2h + 1`, for every domain and every logarithm of the group mean. -/
theorem Mcfg_apply_congr (hj : j < k) (inN : GLN → Prop) (log : GLN → Mat)
    {V V' : Config N (nn h m k j)} (κ : Fin 4) (y : Site (nn h m k (j + 1)))
    (hV : ∀ σ w, blockPair (2 * h + 1) κ y w → blockPair (2 * h + 1) κ y (w + unit _ σ) →
      V.cast (nn_succ h m k j hj) σ w = V'.cast (nn_succ h m k j hj) σ w) :
    Mcfg h m k inN log j V κ y = Mcfg h m k inN log j V' κ y := by
  rw [Mcfg_apply hj, Mcfg_apply hj]
  have e := avgG_scaleSite_congr (odd_two_mul_add_one h) (two_le_nn h m k (j + 1)) inN log κ y hV
  rwa [show (2 * h + 1) / 2 = h by omega] at e

/-- **A union of backward cones of the iterated average** (Core, `def:average`,
`lem:average`(ii)): a family `C i` of bonds of the lattices `T^{(i)}`, `i ≤ j`, which with a bond
`c` of `T^{(i+1)}`, `i < j`, contains the bonds of `T^{(i)}` of its two blocks `B(c₋) ∪ B(c₊)`
(`blockPair`).  The iterated average on `C j` reads the configuration only on `C 0`
(`CoreLean.MultiscaleAverages.Mpow_apply_congr_of_cone`).

Upstream's `CoreLean.SFLocality.ConeB` (`SFLocality.lean`) is the least such family over a set of
bonds of `T^{(0)}`, built with the boxes `BoxBond` of the holomorphic average; its locality
`CoreLean.SFLocality.Mpow_local` is stated for the holomorphic `Mpow` (the domain `True` and the
series `LogM`) and for lattices with `4h + 4 ≤ nn`.  This notion serves every domain and logarithm
of the group mean, with no bound on the size of the lattices. -/
def IsBlockCone (hj : j ≤ k) (C : ∀ i, Fin 4 → Site (nn h m k i) → Prop) : Prop :=
  ∀ i (hi : i < j) μ y, C (i + 1) μ y → ∀ σ (w : Site ((2 * h + 1) * nn h m k (i + 1))),
    blockPair (2 * h + 1) μ y w → blockPair (2 * h + 1) μ y (w + unit _ σ) →
      C i σ (w.cast (nn_succ h m k i (by omega)).symm)

/-- A union of backward cones up to the order `j` is one up to every lower order. -/
theorem IsBlockCone.mono {hj : j ≤ k} {C : ∀ i, Fin 4 → Site (nn h m k i) → Prop}
    (hC : IsBlockCone hj C) {i : ℕ} (hij : i ≤ j) : IsBlockCone (hij.trans hj) C :=
  fun l hl ↦ hC l (by omega)

/-- **The locality of the iterated average on a backward cone** (Core, `def:average`,
`lem:average`(ii)): let `C i` be a union of backward cones (`IsBlockCone`).  Two
configurations of `T^{(0)}` which agree at the bonds of `C 0` have the same iterated average
`Mpow` at the bonds of `C j`, for every domain and logarithm of the group mean. -/
theorem Mpow_apply_congr_of_cone (inN : GLN → Prop) (log : GLN → Mat)
    {U U' : Config N (nn h m k 0)} (hj : j ≤ k)
    (C : ∀ i, Fin 4 → Site (nn h m k i) → Prop) (hC : IsBlockCone hj C)
    (hU : ∀ μ y, C 0 μ y → U μ y = U' μ y) {μ : Fin 4} {y : Site (nn h m k j)} (hy : C j μ y) :
    Mpow h m k inN log U j μ y = Mpow h m k inN log U' j μ y := by
  induction j generalizing μ with
  | zero => exact hU μ y hy
  | succ j ih =>
    have hjk : j < k := by omega
    have e := nn_succ h m k j hjk
    change Mcfg h m k _ _ j (Mpow h m k _ _ U j) μ y = Mcfg h m k _ _ j (Mpow h m k _ _ U' j) μ y
    refine Mcfg_apply_congr hjk _ _ μ y fun σ w hw hw' ↦ ?_
    rw [show w = (w.cast e.symm).cast e by simp, Config.cast_apply_cast, Config.cast_apply_cast]
    exact ih hjk.le (hC.mono j.le_succ) (hC j (by omega) μ y hy σ w hw hw')

variable {r : ℝ}

/-- **The local iterated average** (Core, `def:average`, `lem:average`(ii)): let `C i` be a
union of backward cones (`IsBlockCone`), and suppose
that the loops of every bond of `C (i + 1)` lie in the ball of radius `r` for `M^i(U)` (the first
branch of `eq:average` at every step of the cone).  Then on `C j` upstream's holomorphic `Mpow`
(the domain `True` and the series `LogM`, `RetainedGauge.averaged`) agrees with `Mpow` with the
domain and the logarithm of the Core, which is `M^j` (`CoreLean.WilsonLoop.toConfig_averagePow`).
-/
theorem Mpow_LogM_apply_of_cone (U : Config N (nn h m k 0)) (hj : j ≤ k)
    (C : ∀ i, Fin 4 → Site (nn h m k i) → Prop) (hC : IsBlockCone hj C)
    (hU : ∀ i (hi : i < j) μ y, C (i + 1) μ y →
      ((Mpow h m k (Average.InBall r) Average.logU U i).cast
        (nn_succ h m k i (by omega))).AvgLoopsAt r (2 * h + 1) μ y)
    {μ : Fin 4} {y : Site (nn h m k j)} (hy : C j μ y) :
    Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U j μ y =
      Mpow h m k (Average.InBall r) Average.logU U j μ y := by
  induction j generalizing μ with
  | zero => rfl
  | succ j ih =>
    have hjk : j < k := by omega
    have e := nn_succ h m k j hjk
    change Mcfg h m k _ _ j (Mpow h m k _ _ U j) μ y = Mcfg h m k _ _ j (Mpow h m k _ _ U j) μ y
    rw [Mcfg_apply_congr hjk _ _ μ y fun σ w hw hw' ↦ ?_,
      Mcfg_LogM_of_avgLoopsAt hjk _ μ y (hU j (by omega) μ y hy), ← Mcfg_inBall hjk]
    rw [show w = (w.cast e.symm).cast e by simp, Config.cast_apply_cast, Config.cast_apply_cast]
    exact ih hjk.le (hC.mono j.le_succ) (fun i hi ↦ hU i (by omega))
      (hC j (by omega) μ y hy σ w hw hw')

end MultiscaleAverages

/-! ### The local iterated averages on the lattices of a run -/

namespace WilsonLoop

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- The backward cone of the bonds with both ends in a union of cells of `T^{(j)}` is closed under
the locality of the average: the bonds of `T^{(i)}` of the two blocks of a bond of `T^{(i+1)}`,
`i + 1 ≤ j`, with both ends in `W` have both ends in `W`.  This is
`CoreLean.WilsonLoop.Scales.centre_natCast_val_mem` read on upstream's lattices. -/
theorem Scales.centre_cast_mem_of_blockPair {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j) {μ : Fin 4}
    {y : Site (nn S.blockRadius S.mT S.k (i + 1))}
    (hy : (S.cells (i + 1) (by omega)).centre
      (y.cast (Scales.cellNum_eq_nn (by omega)).symm : Site (S.cellNum (i + 1))) ∈ W)
    (hy' : (S.cells (i + 1) (by omega)).centre
      ((y.cast (Scales.cellNum_eq_nn (by omega)).symm : Site (S.cellNum (i + 1))) + unit _ μ) ∈ W)
    {w : Site ((2 * S.blockRadius + 1) * nn S.blockRadius S.mT S.k (i + 1))}
    (hw : blockPair (2 * S.blockRadius + 1) μ y w) :
    (S.cells i (by omega)).centre ((w.cast (nn_succ _ _ _ i (by omega)).symm).cast
      (Scales.cellNum_eq_nn (by omega)).symm : Site (S.cellNum i)) ∈ W := by
  have hn := (Scales.cellNum_eq_nn (S := S) (j := i + 1) (by omega)).symm
  have e : (2 * S.blockRadius + 1) * nn S.blockRadius S.mT S.k (i + 1) =
      S.L * S.cellNum (i + 1) := by
    rw [← S.L_eq_two_mul_blockRadius_add_one, hn]
  have hw' : blockPair S.L μ (y.cast hn) (w.cast e) :=
    (blockPair_cast_iff S.L_eq_two_mul_blockRadius_add_one.symm hn e).2 hw
  have := S.centre_natCast_val_mem hj hW hij hy hy' hw'
  rw [← Site.cast_eq_natCast_val (S.L_mul_cellNum_succ (by omega)), Site.cast_cast] at this
  rwa [Site.cast_cast]

/-- **The local iterated average on the lattices of a run** (Core, `def:average`,
`lem:average`(ii)): if `W` is a union of cells of `T^{(j)}` and the field `U` of the fine lattice
lies in the domain of the averages read on `W` up to the order `j`, then for `i ≤ j` and every bond
`c` of `T^{(i)}` with both ends in `W`, `M^i(U)(c)` is upstream's holomorphic `Mpow U i (c)`
(`RetainedGauge.averaged`), the lattices being identified along `cellNum = nn`. -/
theorem fieldAverage_apply_eq_Mpow_LogM {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {V : GField G S.size}
    (hV : V ∈ fineAvgDomainOn S hr W j hj) {i : ℕ} (hij : i ≤ j) (μ : Fin 4)
    (y : Site (S.cellNum i)) (hy : (S.cells i (by omega)).centre y ∈ W)
    (hy' : (S.cells i (by omega)).centre (y + unit _ μ) ∈ W) :
    (fieldAverage S hr i (by omega) V μ y : GLN) =
      Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
        (V.cast S.size_eq_nn).toConfig i μ (y.cast (Scales.cellNum_eq_nn (by omega))) := by
  set C : ∀ l, Fin 4 → Site (nn S.blockRadius S.mT S.k l) → Prop := fun l μ y ↦
    ∀ hl : l ≤ j,
      (S.cells l (by omega)).centre
          (y.cast (Scales.cellNum_eq_nn (by omega)).symm : Site (S.cellNum l)) ∈ W ∧
        (S.cells l (by omega)).centre
          ((y.cast (Scales.cellNum_eq_nn (by omega)).symm : Site (S.cellNum l)) + unit _ μ) ∈ W
  have key := Mpow_LogM_apply_of_cone (r := r) (V.cast S.size_eq_nn).toConfig (hij.trans hj) C
    (fun l hl μ y hy σ w hw hw' hl' ↦ ⟨?_, ?_⟩) (fun l hl μ y hy ↦ ?_)
    (y := y.cast (Scales.cellNum_eq_nn (by omega))) (μ := μ) fun _ ↦ ?_
  · rw [key, ← toConfig_fieldAverage_cast hr S (by omega), GField.toConfig_cast,
      Config.cast_apply_cast, GField.toConfig_apply]
  · exact S.centre_cast_mem_of_blockPair hj hW (by omega) (hy (by omega)).1 (hy (by omega)).2 hw
  · have := S.centre_cast_mem_of_blockPair hj hW (by omega) (hy (by omega)).1 (hy (by omega)).2
      hw'
    simp only [Site.cast_add, Site.cast_unit, Site.cast_cast] at this ⊢
    exact this
  · obtain ⟨hy1, hy2⟩ := hy (by omega)
    have hn := (Scales.cellNum_eq_nn (S := S) (j := l + 1) (by omega)).symm
    have e : S.L * S.cellNum (l + 1) =
        (2 * S.blockRadius + 1) * nn S.blockRadius S.mT S.k (l + 1) := by
      rw [S.L_eq_two_mul_blockRadius_add_one, ← hn]
    have hl' := hV l (by omega) μ _ hy1 hy2
    rw [← Config.avgLoopsAt_cast_iff S.L_eq_two_mul_blockRadius_add_one hn.symm e,
      Site.cast_cast, Site.cast_rfl] at hl'
    rw [← toConfig_fieldAverage_cast hr S (by omega)]
    simpa only [GField.toConfig_cast, Config.cast_cast] using hl'
  · simpa only [Site.cast_add, Site.cast_unit, Site.cast_cast, Site.cast_rfl] using ⟨hy, hy'⟩

/-- **The average at a bond is upstream's holomorphic average on its backward cone**: on the
domain of the averages read on the blocks `B^i(c₋) ∪ B^i(c₊)` of order `i` of a bond `c` of
`T^{(i)}`, `M^i(U)(c) = Mpow U i (c)` (Core `lem:average`(ii)). -/
theorem fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells {i : ℕ} (hi : i ≤ S.k)
    (b : Fin 4 × Site (S.cellNum i)) {V : GField G S.size}
    (hV : V ∈ fineAvgDomainOn S hr (S.bondCells hi b) i hi) :
    (fieldAverage S hr i hi V b.1 b.2 : GLN) =
      Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
        (V.cast S.size_eq_nn).toConfig i b.1 (b.2.cast (Scales.cellNum_eq_nn hi)) :=
  fieldAverage_apply_eq_Mpow_LogM S hr hi (S.isUnion_bondCells hi b) hV le_rfl b.1 b.2
    (S.centre_mem_bondCells_left hi b) (S.centre_mem_bondCells_right hi b)

/-! ### The locality of the average of a step -/

variable {S} in
/-- **The locality of the average `M` from `T^{(i)}` to `T^{(i+1)}`** (Core, `lem:average`(ii)):
if both ends of a bond of `T^{(i+1)}` are centres in a union `W` of cells of `T^{(j)}`,
`i + 1 ≤ j`, then the averages at the bond of two fields of `T^{(i)}` which agree on the bonds of
the points of `T^{(i)}` in `W` are equal. -/
theorem stepAverage_apply_congr {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j) {V V' : GField G (S.cellNum i)}
    {μ : Fin 4} {y : Site (S.cellNum (i + 1))}
    (hy : (S.cells (i + 1) (by omega)).centre y ∈ W)
    (hy' : (S.cells (i + 1) (by omega)).centre (y + unit _ μ) ∈ W)
    (hV : EqOnBondsIn ((S.cells i (by omega)).pointsIn W) V.toConfig V'.toConfig) :
    stepAverage S hr i (by omega) V μ y = stepAverage S hr i (by omega) V' μ y := by
  have e : S.L * S.cellNum (i + 1) = S.cellNum i := S.L_mul_cellNum_succ (by omega)
  refine Subtype.ext ?_
  change (V.cast e.symm).toConfig.blockAverage r S.L μ y =
    (V'.cast e.symm).toConfig.blockAverage r S.L μ y
  refine Config.blockAverage_congr S.odd_L (S.two_le_cellNum _) fun σ w hw hw' ↦ ?_
  have hc : ∀ x : Site (S.L * S.cellNum (i + 1)),
      (fun τ ↦ ((x τ).val : ZMod (S.cellNum i))) = x.cast e := fun x ↦
    (Site.cast_eq_natCast_val e x).symm
  have h1 := S.centre_natCast_val_mem hj hW hij hy hy' hw
  have h2 := S.centre_natCast_val_mem hj hW hij hy hy' hw'
  rw [hc] at h1 h2
  rw [Site.cast_add_unit] at h2
  simp only [GField.toConfig_apply, GField.cast_apply, hc]
  exact hV (σ, _) (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2 h1, CubeGrid.mem_pointsIn.2 h2⟩)

variable {S} in
/-- **The average `M` off the bonds which meet a union of cells reads the field off the bonds
which meet it only** (Core, `lem:average`(ii)): for a union `X` of cells of `T^{(i+1)}`, the
averages at a bond of `T^{(i+1)}` with no end in `X` of two fields of `T^{(i)}` which agree at the
bonds with no end in `X` are equal (`stepAverage_apply_congr` on the union `Xᶜ` of cells). -/
theorem stepAverage_apply_congr_of_notMem_bondsMeeting {X : Finset (Site S.size)} {i : ℕ}
    (hi : i + 1 ≤ S.k) (hX : (S.cells (i + 1) hi).IsUnion X) {V V' : GField G (S.cellNum i)}
    (h : ∀ b ∉ S.bondsMeeting i (by omega) X, V b.1 b.2 = V' b.1 b.2) {μ : Fin 4}
    {y : Site (S.cellNum (i + 1))} (hy : (μ, y) ∉ S.bondsMeeting (i + 1) hi X) :
    stepAverage S hr i hi V μ y = stepAverage S hr i hi V' μ y := by
  rw [Scales.mem_bondsMeeting, not_or] at hy
  refine stepAverage_apply_congr hr hi hX.compl le_rfl (Finset.mem_compl.2 hy.1)
    (Finset.mem_compl.2 hy.2) fun b hb ↦ ?_
  rw [mem_bondsIn, CubeGrid.mem_pointsIn, CubeGrid.mem_pointsIn, Finset.mem_compl,
    Finset.mem_compl] at hb
  exact congrArg Subtype.val (h b (Scales.mem_bondsMeeting.not.2 (not_or.2 hb)))

/-! ### The constraints of the layers -/

section Layers

variable {S} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)}

/-- **On `𝒪_W` the averages read by the constraints are upstream's holomorphic averages**:
for a fine field in the domain `layerAvgDomain` of the averages read by the constraints of the
layers on `W`, and a bond `c` of a layer `Γ_i` with both ends in `W`, `M^i(U)(c) = Mpow U i (c)`
(Core, `def:regular-fields`(ii), `def:support`). -/
theorem fieldAverage_apply_eq_Mpow_LogM_of_mem_layerAvgDomain {V : GField G S.size}
    (hV : V ∈ layerAvgDomain hr D W) {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ D.layerBonds i hi) (hb1 : (S.cells i hi).centre b.2 ∈ W)
    (hb2 : (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W) :
    (fieldAverage S hr i hi V b.1 b.2 : GLN) =
      Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
        (V.cast S.size_eq_nn).toConfig i b.1 (b.2.cast (Scales.cellNum_eq_nn hi)) :=
  fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells S hr hi b (hV i hi b hb hb1 hb2)

/-- **The constraints of `𝔙_W(V)` on `𝒪_W` are those of upstream's data fibres**: a field on `W`
whose continuation by `V₀` lies in the domain of the averages read by the constraints satisfies
the constraints `M^j(U)(c) = V(c)` of `𝔙_W(V)` (Core, `def:regular-fields`(ii), `def:support`)
if and only if it satisfies `Mpow U j (c) = V(c)` with upstream's holomorphic averages
(`RetainedGauge.layerData`, `RetainedVariational.DataFibre`), at the bonds `c` of the layers with
both ends in `W`. -/
theorem mem_fieldsWithData_iff_Mpow_LogM {V : Data G S} {U : SupportField G W}
    (hU : U ∈ avgDomainOn hr D W V) :
    U ∈ fieldsWithData hr D W V ↔ ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj,
      (S.cells j hj).centre b.2 ∈ W → (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
        Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
          ((U.extend V.background).cast S.size_eq_nn).toConfig j b.1
          (b.2.cast (Scales.cellNum_eq_nn hj)) = (V j b.1 b.2 : GLN) := by
  refine forall₄_congr fun j hj b hb ↦ forall₂_congr fun hb1 hb2 ↦ ?_
  rw [← fieldAverage_apply_eq_Mpow_LogM_of_mem_layerAvgDomain hr hU hj hb hb1 hb2,
    Subtype.coe_inj]

variable [NeZero N]

/-- **The constraint set `𝔘_W(α) ∩ 𝔙_W(V)` in upstream's terms** (Core, `def:minimal`,
`def:support`, `def:regular-fields`): for `0 ≤ α ≤ c₂`, a sequence with `RM ≥ 2L` and a set `W`
which contains the blocks of the bonds of the layers with both ends in `W`, a field on `W` lies in
`𝔘_W(α) ∩ 𝔙_W(V)` if and only if it lies in `𝔘_W(α)` and satisfies the constraints
`Mpow U i (c) = V(c)` of upstream's data fibres at the bonds of the layers with both ends in `W`:
the fields of `𝔘_W(α)` lie in `𝒪_W`
(`CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain`,
`lem:average-domain`(i) and `prop:regular-averages`(ii)), where the two averages agree. -/
theorem DomainSeq.ContainsLayerBlocks.mem_constraintSet_iff_Mpow_LogM
    (hW : D.ContainsLayerBlocks W) (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L) {V : Data G S}
    {U : SupportField G W} :
    U ∈ constraintSet hr D W hG α V ↔ U ∈ regularFields D W hG α ∧
      ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
        (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
          Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            ((U.extend V.background).cast S.size_eq_nn).toConfig i b.1
            (b.2.cast (Scales.cellNum_eq_nn hi)) = (V i b.1 b.2 : GLN) :=
  and_congr_right fun hU ↦ mem_fieldsWithData_iff_Mpow_LogM hr
    (hW.extend_mem_layerAvgDomain hr hRM hG hα hc hU V.background)

/-- **The constraint set on a union of cells in upstream's terms**:
`DomainSeq.ContainsLayerBlocks.mem_constraintSet_iff_Mpow_LogM` for a union `W` of cells of
`T^{(j)}` and `Ω_{j+1} = ∅` (the torus, `W = univ`, `j = k`; the support of a cube). -/
theorem mem_constraintSet_iff_Mpow_LogM (hRM : 2 * S.L ≤ R * S.L ^ e) {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) (hΩ : D.Ω (j + 1) = ∅) (hG : G.LieInput) {α : ℝ}
    (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L) {V : Data G S} {U : SupportField G W} :
    U ∈ constraintSet hr D W hG α V ↔ U ∈ regularFields D W hG α ∧
      ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
        (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
          Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            ((U.extend V.background).cast S.size_eq_nn).toConfig i b.1
            (b.2.cast (Scales.cellNum_eq_nn hi)) = (V i b.1 b.2 : GLN) :=
  (DomainSeq.containsLayerBlocks_of_isUnion hj hW hΩ).mem_constraintSet_iff_Mpow_LogM hr hRM hG
    hα hc

/-- **The constraint set on a support in upstream's terms** (Core, `def:support`, the remark
after it, `def:minimal`): for a support `W` of `def:support` with `R₂ M₁ ≥ 2` (the Core has
`M₁ ≥ L²`), a sequence with `RM ≥ 2L` and `0 ≤ α ≤ c₂`, a field on `W` lies in
`𝔘_W(α) ∩ 𝔙_W(V)` if and only if it lies in `𝔘_W(α)` and satisfies the constraints
`Mpow U i (c) = V(c)` of upstream's data fibres at the bonds of the layers with both ends in
`W`. -/
theorem DomainSeq.Support.mem_constraintSet_iff_Mpow_LogM {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k}
    {R₂ : ℕ} (W : D.Support eM₁ heM₁ R₂) (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hM : 2 ≤ R₂ * S.L ^ eM₁) (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) {V : Data G S} {U : SupportField G W.sites} :
    U ∈ constraintSet hr D W.sites hG α V ↔ U ∈ regularFields D W.sites hG α ∧
      ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
        (S.cells i hi).centre b.2 ∈ W.sites →
          (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
          Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            ((U.extend V.background).cast S.size_eq_nn).toConfig i b.1
            (b.2.cast (Scales.cellNum_eq_nn hi)) = (V i b.1 b.2 : GLN) :=
  (W.containsLayerBlocks hRM hM).mem_constraintSet_iff_Mpow_LogM hr hRM hG hα hc

end Layers

end WilsonLoop

end CoreLean
