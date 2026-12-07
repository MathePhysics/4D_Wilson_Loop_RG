import CoreLean.WilsonLoop.Core.AveragePlaquettes
import CoreLean.WilsonLoop.Core.MeanTransportBridge

/-!
# The mean chains of a field with small plaquettes — `def:axial-gauge`, rule `m`

The axial gauge of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:axial-gauge`) is
stated for fields "for which the averages and the transports below are defined"; for the mean
transports this is `DomainSeq.MeanChainsAt` (`Core/MeanTransportBridge.lean`): along the chain of
a fine site the field lies in the Core's domain of the averages, and its averages lie in the
domain of the mean.  This file proves the clause for the fields the Core feeds to the axial gauge,
those with the plaquettes of a regular field (`def:regular-fields`(i): at most `a (a₀/a_i)²` in
`Ω_i`) with `a` small, as in the proof of `lem:axial-smallness`: the plaquettes of the averages
`M^n(F)` on the cells of the chains are at most `2a` (`prop:regular-averages`(ii)), which puts
the loops of the averages in the ball of radius `r_G` (`lem:average-domain`(i)) and the quotients
`𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of the paths of `𝐆(y, x)` near `1` (`lem:block-holonomies`, the proof of
`lem:axial-smallness`).

## Main definitions

* `CoreLean.WilsonLoop.meanChainConst G r L`: the constant `min {2 c₂, ρ_G/(3 √N L²)}` of the
  mean chains at small plaquettes, `ρ_G = meanRadius G`; it depends on `L`, `G` and `r` only.

## Main statements

* `CoreLean.WilsonLoop.Scales.parent_eq_of_mem_regB_blockCentre`,
  `CoreLean.WilsonLoop.Scales.centre_mem_sites_parent_of_mem_regB_blockCentre`: upstream's block
  `RegB` of the centre of a block of order one is the block, and its points have their centres in
  the cell of the parent.
* `CoreLean.WilsonLoop.Scales.plaqBoundHS_regB_blockCentre_of_plaqDev_le`: the plaquettes of a
  field of `T^{(n)}` on a block of order one, from its plaquettes with corners in a set which
  contains the cell of the block.
* `CoreLean.WilsonLoop.Scales.meanDomain_fieldAverage_of_plaqDev_le`: the averages of a fine
  field with small plaquettes on a union of cells lie in the domain of the mean at the points
  whose blocks lie in it.
* `CoreLean.WilsonLoop.DomainSeq.MeanChainsAt.of_mem_fineAvgDomainOn`: the clause of the chain of
  a site from the domain of the averages on its determining cell `B^{j(x)}(x)` up to the order
  `j(x) - 1` and the domain of the mean along the chain.
* `CoreLean.WilsonLoop.DomainSeq.meanChains_of_plaqDev_le`: a fine field with the plaquettes of a
  regular field with the constant `a`, `0 ≤ a`, `2a ≤ meanChainConst G r L`, has
  `DomainSeq.MeanChains`.
* `CoreLean.WilsonLoop.DomainSeq.axialOnBlock_of_isAxialGauge_mean_of_plaqDev_le`: such a field in
  our axial gauge of the mean rule is in upstream's axial gauge `AxialOnBlock` on every block.

## Implementation notes

* **The domain of the averages** on the cell `B^{n+1}(x)` up to the order `n`, for `n < j(x)`,
  is read off the domain on `Ω_{j(x)}` up to the order `j(x)`, a union of cells of `T^{(j(x))}`
  which contains the cells of the chain (`mem_fineAvgDomainOn_of_plaqDev_le_of_cells`).
* **The domain of the mean** is upstream's bound on the quotients from the plaquettes of the block
  (`Scales.meanDomain_of_plaqBoundHS`, `√N · 6h² α`, `h = (L - 1)/2`); with `α = 2a` the smallness
  `√N · 6h² · 2a ≤ ρ_G` is the second term of `meanChainConst`.  The constant depends on the radius
  `GaugeGroup.meanRadius G` of the domain of the mean rule (ledger #340), as the Core's `c_ax`
  depends on `ϱ_m` (the proof of `lem:axial-smallness`).

## References

* Core, `def:axial-gauge`, `def:group-mean`, `lem:group-mean`, `lem:axial-smallness` (proof),
  `def:regular-fields`(i), `prop:regular-averages`(ii), `lem:average-domain`(i),
  `lem:block-holonomies`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open BlockHolonomies

/-! ### The blocks of order one in upstream's form -/

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **Upstream's block of the centre of a block of order one is the block**: a site of upstream's
block `RegB y h` of half-width `h = (L - 1)/2` about the centre `y` of the block of order one of
`z` lies in that block. -/
theorem parent_eq_of_mem_regB_blockCentre {z w : Site (S.cellNum n)}
    (hw : w ∈ RegB (S.blockCentre n hn z) ((S.L - 1) / 2)) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z := by
  obtain ⟨v, hv, rfl⟩ := hw
  exact S.parent_ofs_blockCentre hn fun μ ↦ by have := hv μ; omega

/-- The centre of a site of upstream's block of the centre of the block of order one of `z`, as a
fine site, lies in the cell of scale `n + 1` of the parent of `z`. -/
theorem centre_mem_sites_parent_of_mem_regB_blockCentre {z w : Site (S.cellNum n)}
    (hw : w ∈ RegB (S.blockCentre n hn z) ((S.L - 1) / 2)) :
    (S.cells n (by omega)).centre w ∈ (S.cells (n + 1) hn).sites
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) :=
  CubeGrid.mem_sites.2 <|
    (CubeGrid.cubeOf_centre_eq_parent (S.cells_side_dvd_cells _ hn n.le_succ) w).trans
      (S.parent_eq_of_mem_regB_blockCentre hn hw)

/-- **The plaquettes of a block of order one** in upstream's form: if the plaquettes of a gauge
field `V` of `T^{(n)}` whose corners are centres in `W` are at most `α`, and `W` contains the
cell of scale `n + 1` of the parent of `z`, then the plaquettes of `V` with corners in upstream's
block `RegB y h` of the centre `y` of the block of order one of `z` are at most `α`. -/
theorem plaqBoundHS_regB_blockCentre_of_plaqDev_le {G : GaugeGroup N} {W : Finset (Site S.size)}
    {V : GField G (S.cellNum n)} {α : ℝ} {z : Site (S.cellNum n)}
    (hz : (S.cells (n + 1) hn).sites
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) ⊆ W)
    (hP : ∀ p : Site (S.cellNum n) × Fin 4 × Fin 4,
      DomainSeq.plaqCornerSites n (by omega) p ⊆ W → (plaqDev V p : ℝ) ≤ α) :
    PlaqBoundHS V.toConfig (RegB (S.blockCentre n hn z) ((S.L - 1) / 2)) α := by
  intro μ ν x ⟨h1, h2, h3, h4⟩
  refine hP (x, μ, ν) ?_
  simp only [DomainSeq.plaqCornerSites, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨hz (S.centre_mem_sites_parent_of_mem_regB_blockCentre hn h1),
    hz (S.centre_mem_sites_parent_of_mem_regB_blockCentre hn h2),
    hz (S.centre_mem_sites_parent_of_mem_regB_blockCentre hn h3),
    hz (S.centre_mem_sites_parent_of_mem_regB_blockCentre hn h4)⟩

end Scales

/-! ### The constant of the mean chains -/

section Const

variable (G : GaugeGroup N) [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {a : ℝ}

/-- **The constant of the mean chains at small plaquettes**: `min {2 c₂, ρ_G/(3 √N L²)}`, with the
constant `c₂` of `prop:regular-averages` (`regAvgSmallConst`) and the radius
`ρ_G = GaugeGroup.meanRadius G` of the domain of the mean rule.  If the plaquettes of a fine
field are those of a regular field with the constant `a` and `2a ≤ meanChainConst G r L`, the
plaquettes of its averages on the cells of the chains are at most `2a`
(`prop:regular-averages`(ii)), the loops of the averages lie in the ball (`a ≤ c₂`,
`lem:average-domain`(i)) and the quotients of the paths of the blocks lie within `ρ_G` of `1`
(`√N · 6h² · 2a ≤ ρ_G`, `h = (L - 1)/2`).  It depends on `L`, `G` and `r` only (the Core's
`c_ax` of `lem:axial-smallness` plays this role). -/
def meanChainConst (r : ℝ) (L : ℕ) : ℝ :=
  min (2 * regAvgSmallConst G r L) (G.meanRadius / (3 * Real.sqrt N * (L : ℝ) ^ 2))

theorem meanChainConst_pos (hr : 0 < r) (hL : 0 < L) : 0 < meanChainConst G r L := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have := regAvgSmallConst_pos G hr hL
  have := G.meanRadius_pos
  exact lt_min (by positivity) (by positivity)

variable {G}

/-- `2a ≤ meanChainConst G r L` gives `a ≤ c₂`, the condition of `prop:regular-averages`(ii). -/
theorem le_regAvgSmallConst_of_two_mul_le_meanChainConst (h : 2 * a ≤ meanChainConst G r L) :
    a ≤ regAvgSmallConst G r L := by
  linarith [h.trans (min_le_left _ _)]

/-- `2a ≤ meanChainConst G r L` gives the bound `√N · 6h² · 2a ≤ ρ_G`, `h = (L - 1)/2`, of the
domain of the mean at plaquettes at most `2a` (`Scales.meanDomain_of_plaqBoundHS`). -/
theorem sqrt_mul_le_meanRadius_of_two_mul_le_meanChainConst (hL : 0 < L)
    (h : 2 * a ≤ meanChainConst G r L) :
    Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * a)) ≤ G.meanRadius := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hpos : 0 < 3 * Real.sqrt N * (L : ℝ) ^ 2 := by positivity
  have h2 : 2 * a * (3 * Real.sqrt N * (L : ℝ) ^ 2) ≤ G.meanRadius :=
    (le_div_iff₀ hpos).1 (h.trans (min_le_right _ _))
  have hh : (2 : ℝ) * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
    have : ((L - 1) / 2 : ℕ) * 2 ≤ L := by omega
    have h' : (((L - 1) / 2 : ℕ) : ℝ) * 2 ≤ L := by exact_mod_cast this
    nlinarith [(Nat.cast_nonneg ((L - 1) / 2) : (0 : ℝ) ≤ _)]
  rcases le_or_gt a 0 with ha | ha
  · have : Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hN.le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    linarith [G.meanRadius_pos]
  · nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 6 * a * Real.sqrt N)]

end Const

/-! ### The domain of the mean at the averages -/

namespace Scales

variable {S : Scales} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}
  (hr : G.IsLogRadius r)

include hr in
/-- **The averages lie in the domain of the mean on a union of cells** (Core, the proof of
`lem:axial-smallness`, with `prop:regular-averages`(ii) and `lem:block-holonomies`): let `W` be a
union of cells of `T^{(J)}`, `J ≤ k`, on which the plaquettes of a fine field `V` are at most
`a (a₀/a_{J-1})²`, `0 ≤ a ≤ c₂`.  For `n < J` and a site `z` of `T^{(n)}` whose block of order one
has its centre in `W` (as a fine site), the average `M^n(V)` lies in the domain of the mean at
`z` of every radius `ρ ≥ √N · 6h² · 2a`, `h = (L - 1)/2`: the plaquettes of `M^n(V)` on the block
are at most `2a` (`plaqDev_fieldAverage_le_two_mul_of_le`), and the quotients of the paths of
`𝐆(y, z)` are near `1` (`meanDomain_of_plaqBoundHS`). -/
theorem meanDomain_fieldAverage_of_plaqDev_le {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) {V : GField G S.size} {a ρ : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν σ, plaqCorners x ν σ ⊆ W →
      (plaqDev V (x, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (J - 1)) ^ 2)
    (hρ : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * a)) ≤ ρ) {n : ℕ}
    (hn : n < J) {z : Site (S.cellNum n)}
    (hz : (S.cells (n + 1) (by omega)).centre
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) (by omega)) z) ∈ W) :
    S.MeanDomain (by omega) ρ (fieldAverage S hr n (by omega) V).toConfig z := by
  have hWn : (S.cells (n + 1) (by omega)).IsUnion W :=
    hW.of_dvd (S.cells_side_dvd_cells _ hJ hn)
  refine S.meanDomain_of_plaqBoundHS (by omega) (GField.isGaugeField_toConfig _)
    (S.plaqBoundHS_regB_blockCentre_of_plaqDev_le (by omega) ((hWn.centre_mem_iff _).1 hz)
      fun p hp ↦ ?_) (by positivity) hρ
  exact plaqDev_fieldAverage_le_two_mul_of_le S hr hJ hW (n := J - 1) (by omega) ha hc hV
    (by omega) p hp

end Scales

/-! ### The mean chains -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {hr : G.IsLogRadius r}

/-- **The mean chains from the domain on the determining cell** (Core, `def:axial-gauge`): the
clause `DomainSeq.MeanChainsAt` at a fine site `x` holds if the field lies in the domain of the
averages read on the cell `B^{j(x)}(x)` of scale `j(x) = D.toDomSeq.sc x` of `x` up to the order
`j(x) - 1` (which contains the cells `B^{n+1}(x)`, `n < j(x)`, of the chain), and its averages
`M^n(F)`, `n < j(x)`, lie in the domain of the mean at the points `x_n` of the chain. -/
theorem MeanChainsAt.of_mem_fineAvgDomainOn {x : Site S.size} {F : GField G S.size}
    (hF : F ∈ fineAvgDomainOn S hr
      ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).sites
        ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).cubeOf x))
      (D.toDomSeq.sc x - 1) ((Nat.sub_le _ _).trans (D.toDomSeq.sc_le x)))
    (hm : ∀ n (hn : n < D.toDomSeq.sc x),
      S.MeanDomain (D.lt_k_of_lt_sc hn) G.meanRadius
        (fieldAverage S hr n (D.lt_k_of_lt_sc hn).le F).toConfig
        ((S.cells n (D.lt_k_of_lt_sc hn).le).cubeOf x)) :
    D.MeanChainsAt hr x F where
  avgDomain n hn := by
    have hsub := ((CubeGrid.isUnion_sites _).of_dvd
      (S.cells_side_dvd_cells (D.lt_k_of_lt_sc hn) (D.toDomSeq.sc_le x) hn)) x
      (CubeGrid.mem_sites_cubeOf x)
    exact fineAvgDomainOn_subset_of_subset S hr hsub _
      (fineAvgDomainOn_anti S hr _ (by omega) _ hF)
  meanDomain := hm

variable [NeZero N]

/-- **The mean chains of a field with small plaquettes** (Core, `def:axial-gauge`: "gauge fields
for which the averages and the transports below are defined", at the fields of the proof of
`lem:axial-smallness`; `prop:regular-averages`(ii), `lem:average-domain`(i),
`lem:block-holonomies`): a fine gauge field `V` whose plaquettes with corners in `Ω_i` are at most
`a (a₀/a_i)²` for every `i ≤ k` (the plaquettes of `𝔘(a)`, `def:regular-fields`(i)), with
`0 ≤ a` and `2a ≤ meanChainConst G r L`, has `DomainSeq.MeanChains`: along the chain of every
fine site the averages and the mean transports are defined.

The chain of a site `x` of the scale `j = j(x)` lies in `Ω_j`, a union of cells of `T^{(j)}` on
which the plaquettes are at most `a (a₀/a_{j-1})²` (`Ω_j ⊆ Ω_{j-1}`). -/
theorem meanChains_of_plaqDev_le {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hα : 2 * a ≤ meanChainConst G r S.L)
    (hV : ∀ i ≤ S.k, ∀ x ν σ, plaqCorners x ν σ ⊆ D.Ω i →
      (plaqDev V (x, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing i) ^ 2) :
    D.MeanChains hr V := by
  intro x
  have hj : D.toDomSeq.sc x ≤ S.k := D.toDomSeq.sc_le x
  have hx : x ∈ D.Ω (D.toDomSeq.sc x) := (Finset.mem_sdiff.1 (D.mem_sdiff_sc x)).1
  have hc := le_regAvgSmallConst_of_two_mul_le_meanChainConst hα
  have hVj : ∀ y ν σ, plaqCorners y ν σ ⊆ D.Ω (D.toDomSeq.sc x) →
      (plaqDev V (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (D.toDomSeq.sc x - 1)) ^ 2 :=
    fun y ν σ hy ↦ hV _ (by omega) y ν σ (hy.trans (D.Ω_anti (by omega)))
  refine MeanChainsAt.of_mem_fineAvgDomainOn
    (fineAvgDomainOn_subset_of_subset S hr (D.isUnion_cells hj x hx) _
      (fineAvgDomainOn_anti S hr _ (by omega) hj
        (mem_fineAvgDomainOn_of_plaqDev_le_of_cells S hr hj (D.isUnion_cells hj) ha hc hVj)))
    fun n hn ↦ S.meanDomain_fieldAverage_of_plaqDev_le hr hj (D.isUnion_cells hj) ha hc hVj
      (sqrt_mul_le_meanRadius_of_two_mul_le_meanChainConst S.L_pos hα) hn ?_
  rw [CubeGrid.parent_cubeOf (S.cells_side_dvd_cells _ _ n.le_succ)]
  exact ((D.isUnion_cells hj).of_dvd (S.cells_side_dvd_cells _ hj hn)).mem_iff_centre x |>.1 hx

/-- **Our axial gauge of the mean rule is upstream's at a field with small plaquettes** (Core,
`def:axial-gauge` for the rule `m`, the rule of the step): a fine gauge field in the axial gauge
of `TransportRule.mean` whose plaquettes with corners in `Ω_i` are at most `a (a₀/a_i)²` for every
`i ≤ k`, with `0 ≤ a` and `2a ≤ meanChainConst G r L`, satisfies upstream's axial equations
`CoreLean.RetainedGaugedBound.AxialOnBlock` on every block of the determining set
(`meanChains_of_plaqDev_le`, `axialOnBlock_of_isAxialGauge_mean_of_meanChains`). -/
theorem axialOnBlock_of_isAxialGauge_mean_of_plaqDev_le [NeZero R] {V : GField G S.size}
    (hax : D.IsAxialGauge (TransportRule.mean G S) hr V) {a : ℝ} (ha : 0 ≤ a)
    (hα : 2 * a ≤ meanChainConst G r S.L)
    (hV : ∀ i ≤ S.k, ∀ x ν σ, plaqCorners x ν σ ⊆ D.Ω i →
      (plaqDev V (x, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing i) ^ 2)
    (p : SequenceIndex.BPt D.toSeqDom) :
    RetainedGaugedBound.AxialOnBlock D.toSeqDom p (V.toConfig.cast D.size_eq_N0) :=
  axialOnBlock_of_isAxialGauge_mean_of_meanChains hax (meanChains_of_plaqDev_le ha hα hV) p

end DomainSeq

end WilsonLoop

end CoreLean
