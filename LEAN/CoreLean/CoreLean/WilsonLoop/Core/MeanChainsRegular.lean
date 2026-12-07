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
`Ω_i`) with `a` small: along the chain of a site of the scale `j`, the plaquettes of the averages
`M^n(F)`, `n < j`, are at most `2a/L²` (`prop:regular-averages`(ii) from the bound on `Ω_j`),
which puts the loops of the averages in the ball of radius `r_G` (`lem:average-domain`(i)) and the
quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of the paths of `𝐆(y, x)` near `1` (`lem:block-holonomies`, the count
of the proof of `lem:axial-smallness`).

## Main definitions

* `CoreLean.WilsonLoop.meanChainConst G r L`: the constant `min {2 c₂, 2ρ_G/(3 √N)}` of the mean
  chains at small plaquettes, `ρ_G = meanRadius G`; it depends on `G` and `r` (and on `L` through
  `c₂`) only.

## Main statements

* `CoreLean.WilsonLoop.meanChainConst_eq_of_le_logRadius`: for `r ≤ r_G = G.logRadius` and
  `L ≥ 2` the second term is redundant, `meanChainConst G r L = 2 c₂`.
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
  which contains the cells of the chain (`mem_fineAvgDomainOn_of_plaqDev_le_of_cells`).  The bound
  `a (a₀/a_j)²` on `Ω_j` is `(a/L²) (a₀/a_{j-1})²`, so the plaquettes of the averages of the orders
  `n ≤ j - 1` are at most `2a/L²`.
* **The domain of the mean** is upstream's bound on the quotients from the plaquettes of the block
  (`Scales.meanDomain_of_plaqBoundHS`, `√N · 6h² α`, `h = (L - 1)/2`); at `α = 2a/L²` it is at most
  `3 √N a`, the count of the proof of `lem:axial-smallness` (`(3/2) √N α₀`, `α₀ = 2a`), and
  `3 √N a ≤ ρ_G` is the second term of `meanChainConst`.  In the Core this smallness is part of
  `a ≤ c₂` (`c₂ ≤ c_s`, `cor:axial-straight`); here the domain of the mean has the radius
  `ρ_G = meanRadius G = ϱ_m` of the chosen `r_G = G.logRadius` (ledger #341), while the averages
  read the parameter `r` of `hr : G.IsLogRadius r`, so the term is kept for a general `r`; it is
  implied by `2a ≤ 2c₂` for `r ≤ G.logRadius` (`meanChainConst_eq_of_le_logRadius`).

## References

* Core, `def:axial-gauge`, `def:group-mean`, `lem:group-mean`, `lem:axial-smallness` (proof),
  `cor:axial-straight`, `def:regular-fields`(i), `prop:regular-averages`(ii),
  `lem:average-domain`(i), `lem:block-holonomies`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

/-! ### The constant of the mean chains -/

section Const

variable (G : GaugeGroup N) [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {a : ℝ}

/-- **The constant of the mean chains at small plaquettes**: `min {2 c₂, 2ρ_G/(3 √N)}`
(`regAvgSmallConstMin`), with the constant `c₂` of `prop:regular-averages` (`regAvgSmallConst`)
and the radius `ρ_G = GaugeGroup.meanRadius G` of the domain of the mean rule.  If the plaquettes
of a fine field are those of a regular field with the constant `a` and
`2a ≤ meanChainConst G r L`, the plaquettes of its averages on the cells of the chains are at most
`2a/L²` (`prop:regular-averages`(ii)), the loops of the averages lie in the ball (`a ≤ c₂`,
`lem:average-domain`(i)) and the quotients of the paths of the blocks lie within `ρ_G` of `1`
(`3 √N a ≤ ρ_G`).  The second term comes from our choice of the radius of the domain of the mean
(`ρ_G` of `r_G = G.logRadius`, ledger #341) against the parameter `r` of the averages; in the Core
the smallness is part of `a ≤ c₂` (`c₂ ≤ c_s`, `cor:axial-straight`), and here too the term is
redundant for `r ≤ G.logRadius` (`meanChainConst_eq_of_le_logRadius`). -/
def meanChainConst (r : ℝ) (L : ℕ) : ℝ :=
  regAvgSmallConstMin G r L (2 * G.meanRadius / (3 * Real.sqrt N))

/-- The constant of the mean chains is positive. -/
theorem meanChainConst_pos (hr : 0 < r) (hL : 0 < L) : 0 < meanChainConst G r L := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have := G.meanRadius_pos
  exact regAvgSmallConstMin_pos G hr hL (by positivity)

/-- **The second term of `meanChainConst` is redundant at the radius of the group**: for
`r ≤ r_G = G.logRadius` and `L ≥ 2`, `2 c₂ ≤ 2ρ_G/(3 √N)`, `ρ_G = min {2^{-10}, r_G/8}`, so that
`meanChainConst G r L = 2 c₂`: `c₂ ≤ 1/(2^{29} N)` gives `3 √N c₂ ≤ 2^{-10}`, and
`c₂ ≤ α_M = r/(8 √N L²)` gives `3 √N c₂ ≤ r_G/8`. -/
theorem meanChainConst_eq_of_le_logRadius (hr : r ≤ G.logRadius) (hL : 2 ≤ L) :
    meanChainConst G r L = 2 * regAvgSmallConst G r L := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
  have hsN : Real.sqrt N ≤ N := by
    nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ N), Real.one_le_sqrt.2 hN1]
  have key : 3 * Real.sqrt N * regAvgSmallConst G r L ≤ G.meanRadius := by
    rcases le_or_gt (regAvgSmallConst G r L) 0 with hc | hc
    · nlinarith [G.meanRadius_pos]
    rw [G.meanRadius_eq_meanRadiusOf, GaugeGroup.meanRadiusOf]
    refine le_min ?_ ?_
    · nlinarith [mul_regAvgSmallConst_le_one G (r := r) (L := L)]
    · have h8 := sqrt_mul_regAvgSmallConst_le G (r := r) (L := L) (by omega)
      have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ L := by exact_mod_cast hL
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ Real.sqrt N *
        regAvgSmallConst G r L)]
  refine min_eq_left ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

variable {G}

/-- `2a ≤ meanChainConst G r L` gives `a ≤ c₂`, the condition of `prop:regular-averages`(ii). -/
theorem le_regAvgSmallConst_of_two_mul_le_meanChainConst (h : 2 * a ≤ meanChainConst G r L) :
    a ≤ regAvgSmallConst G r L :=
  le_regAvgSmallConst_of_two_mul_le_regAvgSmallConstMin h

/-- `2a ≤ meanChainConst G r L` gives the bound `√N · 6h² · (2a/L²) ≤ ρ_G`, `h = (L - 1)/2`, of the
domain of the mean at plaquettes at most `2a/L²` (`Scales.meanDomain_of_plaqBoundHS`): the left
side is at most `3 √N a`. -/
theorem sqrt_mul_le_meanRadius_of_two_mul_le_meanChainConst (h : 2 * a ≤ meanChainConst G r L) :
    Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (a / (L : ℝ) ^ 2))) ≤ G.meanRadius := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hρ := G.meanRadius_pos
  have h3 : 3 * Real.sqrt N * a ≤ G.meanRadius := by
    have h' := le_of_le_regAvgSmallConstMin h
    rw [le_div_iff₀ (by positivity)] at h'
    linarith
  have hb : 6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (a / (L : ℝ) ^ 2)) ≤ 3 * max a 0 := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hh : 4 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
      have : ((L - 1) / 2 : ℕ) * 2 ≤ L := by omega
      have h' : (((L - 1) / 2 : ℕ) : ℝ) * 2 ≤ L := by exact_mod_cast this
      nlinarith [(Nat.cast_nonneg ((L - 1) / 2) : (0 : ℝ) ≤ _)]
    have hq : 12 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc 6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (a / (L : ℝ) ^ 2))
        = 12 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 * a := by ring
      _ ≤ 12 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 * max a 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ 3 * max a 0 := mul_le_mul_of_nonneg_right hq (le_max_right _ _)
  calc _ ≤ Real.sqrt N * (3 * max a 0) := mul_le_mul_of_nonneg_left hb hN.le
    _ ≤ G.meanRadius := by
      rcases le_total a 0 with ha | ha
      · rw [max_eq_right ha]
        linarith
      · rw [max_eq_left ha]
        linarith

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

The chain of a site `x` of the scale `j = j(x) ≥ 1` lies in `Ω_j`, a union of cells of `T^{(j)}`
on which the plaquettes are at most `a (a₀/a_j)² = (a/L²) (a₀/a_{j-1})²`, so that the plaquettes
of the averages `M^n(V)`, `n < j`, there are at most `2a/L²`. -/
theorem meanChains_of_plaqDev_le {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hα : 2 * a ≤ meanChainConst G r S.L)
    (hV : ∀ i ≤ S.k, ∀ x ν σ, plaqCorners x ν σ ⊆ D.Ω i →
      (plaqDev V (x, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing i) ^ 2) :
    D.MeanChains hr V := by
  intro x
  obtain ⟨m, hm⟩ | h0 : (∃ m, D.toDomSeq.sc x = m + 1) ∨ D.toDomSeq.sc x = 0 := by
    rcases Nat.eq_zero_or_pos (D.toDomSeq.sc x) with h | h
    exacts [Or.inr h, Or.inl ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩]
  swap
  · exact ⟨fun n hn ↦ absurd hn (by omega), fun n hn ↦ absurd hn (by omega)⟩
  have hj : D.toDomSeq.sc x ≤ S.k := D.toDomSeq.sc_le x
  have hx : x ∈ D.Ω (D.toDomSeq.sc x) := (Finset.mem_sdiff.1 (D.mem_sdiff_sc x)).1
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
    nlinarith
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ 2 := by linarith
  have ha' : 0 ≤ a / (S.L : ℝ) ^ 2 := by positivity
  have hc : a / (S.L : ℝ) ^ 2 ≤ regAvgSmallConst G r S.L :=
    (div_le_self ha hL2).trans (le_regAvgSmallConst_of_two_mul_le_meanChainConst hα)
  have hVj : ∀ y ν σ, plaqCorners y ν σ ⊆ D.Ω (D.toDomSeq.sc x) →
      (plaqDev V (y, ν, σ) : ℝ) ≤
        a / (S.L : ℝ) ^ 2 * (S.spacing 0 / S.spacing (D.toDomSeq.sc x - 1)) ^ 2 := by
    intro y ν σ hy
    refine (hV _ hj y ν σ hy).trans_eq ?_
    rw [hm, Nat.add_sub_cancel, ← S.spacing_zero_div_succ_sq_mul m, div_mul_eq_mul_div,
      mul_comm, mul_div_assoc, mul_div_cancel_right₀ _ hL0.ne', mul_comm]
  refine MeanChainsAt.of_mem_fineAvgDomainOn
    (fineAvgDomainOn_subset_of_subset S hr (D.isUnion_cells hj x hx) _
      (fineAvgDomainOn_anti S hr _ (by omega) hj
        (mem_fineAvgDomainOn_of_plaqDev_le_of_cells S hr hj (D.isUnion_cells hj) ha' hc hVj)))
    fun n hn ↦ S.meanDomain_fieldAverage_of_plaqDev_le hr hj (D.isUnion_cells hj) ha' hc hVj
      (sqrt_mul_le_meanRadius_of_two_mul_le_meanChainConst hα) hn ?_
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
