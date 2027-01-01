module

public import CoreLean.WilsonLoop.Core.BlockTransportUnitary
import CoreLean.LocalUnitsCubeGeom
import CoreLean.RAF2
import CoreLean.RetainedAdmissibleIdentity
import CoreLean.WilsonLoop.Core.BondLiftLocality
import CoreLean.WilsonLoop.Core.MeanTransport
import CoreLean.WilsonLoop.Core.SmallOnCharts

/-!
# Block transports of a field small on a set of sites

## Main statements

* `WalkLocal.smallOn_one`: the trivial field is small on every set.
* `WalkLocal.SmallOn.mem_carrier`: the links of the region of smallness have values in the group.
* `WalkLocal.exists_Wf_mem_unitary_of_smallOn`: the averaging transports from a determining point
  are unitary if the field is small within two spacings of the point.
* `WalkLocal.exists_trans_mem_of_smallOn`: the transports of a single block average have values in
  the gauge group if the field is small on the block.

## Implementation notes

The other statements use the field only on the region of smallness. There it agrees with a field
with values in the gauge group. The transports in the last two read the field on their own block.

## References

Core `def:walk-cubes`(iv), `lem:block-average-transports`, `lem:group-mean`, `lem:block-holonomies`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WalkLocal

open Lattices SequenceAverages MultiscaleAverages WalkLocalTransports RelativeAverage BlockPaths
  LatticePaths BlockHolonomies SFBounds Blocks RetainedUnit SmallFieldBlocks SmallFieldDecay
  GaugeGroup RetainedGauge AxialReference

variable {N : ℕ}

/-- The trivial field is small on every set at every scale (Core `def:walk-cubes`(iv)). -/
theorem smallOn_one (G : GaugeGroup N) (S : SeqDom) (j : ℕ) (Q : Set (Site (SequenceAverages.N0 S)))
    {α : ℝ} (hα : 0 ≤ α) : SmallOn G S j Q 1 α 0 := by
  refine ⟨1, 0, 0, 1, fun _ ↦ G.carrier.one_mem, fun _ _ ↦ G.zero_mem_lie,
    fun _ _ ↦ lie_subset_lieC G.zero_mem_lie, ?_, ?_, ?_, ?_⟩ <;>
  simp [Config.gauge, Ad, hα]

/-- At zero complex perturbation the links between sites of the region of smallness have values
in `G` (Core `def:walk-cubes`(iv)). -/
theorem SmallOn.mem_carrier {G : GaugeGroup N} {S : SeqDom} {j : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (hs : SmallOn G S j Q U α 0) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ Q)
    (hx' : x + unit _ μ ∈ Q) : U μ x ∈ G.carrier := by
  obtain ⟨V, hV, hv⟩ := smallWith_gField (hs.smallWith_of_le le_rfl)
  exact hv μ x hx hx' ▸ hV μ x

/-- The averaging transports of Core `lem:block-average-transports` from a determining point `y` are
unitary if the field is small on a set which contains all sites within two spacings of `y`. At a
point of index zero the transport is `1` and nothing is assumed about the field near it. The
threshold depends on `N` and `L = 2h + 1` only. -/
theorem exists_Wf_mem_unitary_of_smallOn (N h : ℕ) [NeZero N] (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ (G : GaugeGroup N) j Q U (α : ℝ), 0 ≤ α → α ≤ c → SmallOn G S j Q U α 0 →
      ∀ y ∈ detB S.toDomSeq, S.toDomSeq.sc y ≤ j + 1 →
      (0 < S.toDomSeq.sc y → ∀ z, dist (S.ef z) (S.ef y) ≤ 2 * sp S.L S.k (S.toDomSeq.sc y) →
        z ∈ Q) →
      ∀ x, (Wf S U y x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  obtain ⟨c, hc, hgood⟩ := qgood1_small (unitaryGauge (N := N)) unitaryGauge_isClosed h hh
  refine ⟨c / 2, by positivity, ?_⟩
  intro S he hn G j Q U α hα hcα hs y hy hj hQ x
  obtain ⟨hl, hk, hlat, -⟩ := detB_facts S hy
  rcases Nat.eq_zero_or_pos (S.toDomSeq.sc y) with h0 | hp
  · rw [Wf, dite_eq_left hl]
    have hzero (i : ℕ) (hi : i = 0) (hl' : InLat S.L i y) : Wlev S U i y hl' x = 1 := by
      subst i
      rfl
    rw [hzero _ h0, Units.val_one]
    exact one_mem _
  have hsw := hs.smallWith_of_le (G' := unitaryGauge) G.unitary
  obtain ⟨V, hu, hv⟩ := smallWith_gField hsw
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc y)
  have hpt := levelPoint_crd S hk hlat
  have hball (z) (hz : dinf z y ≤ S.L ^ S.toDomSeq.sc y) : z ∈ Q := by
    refine hQ hp _ ?_
    rw [WalkFamilies.dist_ef_le_dinf]
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hz)
      (eta_pos (k := S.k) S.Lpos).le
    rw [Nat.cast_pow] at h
    exact h.trans (le_mul_of_one_le_left hsp.le one_le_two)
  refine Wf_mem_unitary_of_eqOn S U V hn hu hy
    (fun μ z hz hz' ↦ (hv μ z (hball _ hz) (hball _ hz')).symm) ?_ x
  refine hgood S he hn _ hk (by positivity) le_rfl (by linarith) hj hsw V
    (by rw [AverageHolo.moveC_zero]; exact hv) 0 _ (fun z hz ↦ hQ hp _ ?_) fun z hz ↦ hQ hp _ ?_
  · have hz : dist (S.ef z) _ ≤ _ := hz
    rw [hpt] at hz
    linarith
  · have hz : dist (S.ef z) _ ≤ _ := hz
    have hd := dist_levelPoint_succ S hk (crd S (S.toDomSeq.sc y) (S.ef y)) 0
    rw [hpt, dist_comm] at hd
    linarith [dist_triangle (S.ef z) (levelPoint S _ (crd S (S.toDomSeq.sc y) (S.ef y) + unit _ 0))
      (S.ef y)]

/-- The transports of a single block average (Core `prop:relative-average`, `lem:group-mean`) have
values in `G` if the field is small on the block. The threshold depends on `G` and `h` only. -/
theorem exists_trans_mem_of_smallOn [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    (hG : G.LieInput) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, 4 * h + 2 ≤ SequenceAverages.N0 S →
      ∀ j Q U (α : ℝ), 0 ≤ α → α ≤ c → SmallOn G S j Q U α 0 →
      ∀ y, RegB y h ⊆ Q → ∀ p : Pts h, trans U y h p ∈ G.carrier := by
  obtain ⟨r, hr⟩ := exists_isLogRadius G
  have hm := meanRadiusOf_pos hr.pos
  refine ⟨min 1 (meanRadiusOf r / (24 * √N * h ^ 2 + 1)), by positivity, ?_⟩
  intro S hn j Q U α hα hc hs y hy p
  obtain ⟨V, hV, hv⟩ := smallWith_gField (hs.smallWith_of_le le_rfl)
  have hVU (μ z) (hz : Bm y h z) (hz' : Bm y h (z + unit _ μ)) : V μ z = U μ z :=
    hv μ z (hy (mem_regB_of_bm hz)) (hy (mem_regB_of_bm hz'))
  rw [← trans_local hn hVU]
  have hL : 1 ≤ ((S.L : ℝ) ^ j) ^ 2 :=
    one_le_pow₀ (one_le_pow₀ (by exact_mod_cast S.Lpos))
  have hP : PlaqBoundHS V (RegB y h) (4 * α) := by
    intro μ ν x hx
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hx
    rw [SmallPlaquettes.plaq_congr V U μ ν x (hv _ _ (hy h₀) (hy h₁))
      (hv _ _ (hy h₁) (hy h₃)) (hv _ _ (hy h₂) (by rw [add_right_comm]; exact hy h₃))
      (hv _ _ (hy h₀) (hy h₂))]
    refine (hs.plaqBoundHS_of_le (hc.trans (min_le_left _ _)) μ ν x
      ⟨hy h₀, hy h₁, hy h₂, hy h₃⟩).trans ((div_le_self (by positivity) hL).trans_eq (by ring))
  refine hr.trans_mem_of_norm_quotG_sub_one_le hG hV fun i ↦
    (norm_quotG_sub_one_le_of_plaqBoundHS (fun μ x ↦ G.unitary _ (hV μ x)) hP (by positivity) p
      i).trans ?_
  have h := (le_div_iff₀ (by positivity)).1 (hc.trans (min_le_right _ _))
  nlinarith

end CoreLean.WalkLocal
