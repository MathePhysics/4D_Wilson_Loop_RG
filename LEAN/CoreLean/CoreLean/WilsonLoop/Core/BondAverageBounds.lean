module

public import CoreLean.RetainedAverageWeightedInitial
public import CoreLean.WilsonLoop.Core.CutSource
public import CoreLean.WilsonLoop.Core.LayerLift

/-!
# The bounds of the averages and of their transpose in the setting of the lifts

Let `U` be a gauge field and `X` a form such that at every bond `c` of the layers of a sequence the
plaquettes of `U` and the form `X` are small in and between the blocks of `c`, in the unit of `c`
(`SequenceOperators.IsBondLiftSetting`).  Then at `𝐔 = e^{iX}U` the average `Q_c` is bounded by the
mean of the norms on the bonds of `c` (Core `lem:average-kernels`, `eq:average-kernels`), and the
transpose `Q^T` in the supremum norm (Core `prop:parameter-field`(viii)).

Upstream proves these bounds under the hypotheses of `prop:relative-average-order` on the chart of
every bond (`WalkLocal.retainedAverage_local_of_initial`).  Here they are verified from the bounds
on the fine lattice.

## Main statements

* `SequenceOperators.exists_retainedAverageLocalBounds`: the bounds of the averages, with a constant
  which depends on `L` and `G` only.
* `SequenceOperators.norm_QseqStar_apply_le`: `‖(Q^Tμ)(b)‖ ≤ 16 N C_Q m` if `‖μ(c)‖ ≤ m` at the
  bonds `c` with `b` in or between their blocks.

## References

* Core `lem:average-kernels`, `prop:relative-average-order`, `prop:parameter-field`(viii),
  `lem:cut-source-size`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RegularAverages
  LevelsBridge LatticeKappa SFBounds AverageHolo RelativeAverage AxialStraightLattice WalkLocal
  BlockFormDirichlet.LayerBump RetainedRegionalRegularAverages
open scoped Matrix.Norms.L2Operator

namespace SequenceOperators

variable {S : SeqDom}

omit [NeZero N] in
/-- The sites of the chart of a bond `c` of a layer lie in the blocks of `c`. -/
theorem ef_img_layerChartBase_mem_blocks (c : LBond S) {x : Fin 4 → ℤ}
    (hx : Rg (hS S) c.scale c.1.2.2 0 x) :
    S.ef (img (hS S) (layerChartBase S c 0) 0 x) ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 := by
  have h := region_Xc S (rowIndex_mem S c) x hx
  have h' := (SFBounds.mem_Xc_iff S c.2.1 (initialFine_inLat S c) _ _).1 h
  rw [ef_initialFine] at h'
  rwa [layerChartBase, SFBounds.baseOf_zero S (initialFine_inLat S c), img_zero]

/-- **The hypotheses of `prop:relative-average-order` in the chart of a bond `c`** hold in the
setting of the lift at `c`, for a small constant: the averages of `U` are its chart levels, which
are gauge fields. -/
theorem exists_nonempty_retainedAverageInitialData (G : GaugeGroup N) [CompactSpace G.carrier]
    {L : ℕ} (hL : 3 ≤ L) : ∃ ε₀ > 0, ∀ S : SeqDom, S.L = L → 2 ≤ S.mT → ∀ ε, 0 ≤ ε → ε ≤ ε₀ →
      ∀ (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
        IsBondLiftSetting G (ε / (L : ℝ) ^ 2) U X c →
          Nonempty (RetainedAverageInitialData S G (moveC U X) c ε ε) := by
  obtain ⟨h, hh, hLh⟩ : ∃ h, 1 ≤ h ∧ (L - 1) / 2 = h := ⟨_, by omega, rfl⟩
  obtain ⟨ε₀, hε₀, hchart⟩ := retained_regional_chart_box G G.isClosed_mats h hh
  refine ⟨ε₀, hε₀, fun S hSL hmT ε hε hε' U X c hc ↦ ⟨?_⟩⟩
  obtain rfl : hS S = h := by rw [hS, hSL, hLh]
  subst hSL
  have hn := nn_ge_of S hL hmT
  have hL0 : (0 : ℝ) < S.L := Nat.cast_pos.2 S.Lpos
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 S.Lpos)
  have hQ {x : Fin 4 → ℤ} (hx : Rg (hS S) c.scale c.1.2.2 0 x) :
      img (hS S) (layerChartBase S c 0) 0 x ∈ S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 :=
    ef_img_layerChartBase_mem_blocks c hx
  have hP : PlaqLeOnRegion (hS S) S.mT S.k (c0Of S (initialFine_inLat S c)) c.scale c.1.2.2 U
      (ε * (((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ c.scale) := by
    refine (hc.plaqBound.plaqLeOnRegion hQ).mono ?_
    have hη := Lattices.eta_pos (k := S.k) S.Lpos
    have hsp (i : ℕ) : (a0 S / sp S.L S.k i) ^ 2 = ((S.L : ℝ) ^ 2)⁻¹ ^ i := by
      rw [a0, sp, div_mul_cancel_right₀ hη.ne', inv_pow, inv_pow, pow_right_comm]
    rw [hsp, ← L_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε
    change _ ≤ ((S.L : ℝ) ^ 2)⁻¹ ^ c.1.1 * _
    calc ((S.L : ℝ) ^ 2)⁻¹ ^ (c.1.1 - 1)
        = ((S.L : ℝ) ^ 2)⁻¹ ^ (c.1.1 - 1 + 1) * (S.L : ℝ) ^ 2 := by
          rw [pow_succ _ (c.1.1 - 1), inv_mul_cancel_right₀ (pow_pos hL0 2).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
          (inv_le_one_of_one_le₀ hL1) (by omega)) (by positivity)
  have hX : NormLeOnRegion (hS S) S.mT S.k (c0Of S (initialFine_inLat S c)) c.scale c.1.2.2 X
      (ε * (((2 * hS S + 1 : ℕ) : ℝ) ^ c.scale)⁻¹) := by
    refine (NormLeOnRegion.of_mul_norm_le (Q := S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2)
      (pow_pos hL0 _) hc.mul_norm_le hQ).mono ?_
    rw [← L_eq]
    exact mul_le_mul_of_nonneg_right (div_le_self hε hL1) (by positivity)
  obtain ⟨-, hRel, -⟩ := hchart S.mT S.k c.scale c.1.2.2 c.1.2.2 c.2.1 (fun l _ ↦ hn l)
    (c0Of S (initialFine_inLat S c)) U ε hc.mem_carrier hε hε' fun ν ρ x _ ↦ hP ν ρ x
  have hup (i : ℕ) (hi : i < c.scale) {x : Fin 4 → ℤ} (hx : BoxGeometry.Lat (Lz (hS S)) (i + 1) x) :
      up (hS S) S.mT S.k i (img (hS S) (layerChartBase S c (i + 1)) (i + 1) x) =
        img (hS S) (layerChartBase S c i) i x :=
    up_img (hS S) S.mT S.k (layerChartBase S c) i (hi.trans_le c.2.1)
      (base_up (hS S) S.mT S.k _ c.scale i hi (hi.trans_le c.2.1)) x hx
  exact
    { reference := chartLevels G (hS S) S.mT S.k U
      relative := SFBounds.BchainV (hS S) S.mT S.k (chartLevels G (hS S) S.mT S.k U) X
      gauge := SFBounds.gchainV (hS S) S.mT S.k (chartLevels G (hS S) S.mT S.k U) X
      isGField := chartLevels_real G.isClosed_mats (hS S) S.mT S.k U hc.mem_carrier
      levels := fun i hi ρ x hx ↦ ⟨hRel i hi ρ x hx.1 hx.2.1 hx.2.2,
        mpow_level (hS S) S.mT S.k _ _ c.scale i hi (hi.trans_le c.2.1) ρ x hx.1,
        congrArg (fun z ↦ relLog _ _ z ρ (hS S)) (hup i hi hx.1)⟩
      gauge_levels := fun i hi x hx _ ↦
        congrArg (fun z ↦ SFBounds.gchainV (hS S) S.mT S.k _ X i z * siteFactor _ _ z (hS S))
          (hup i hi hx)
      gauge_zero := fun _ ↦ rfl
      initial_bonds := fun ρ x hx ↦ ⟨rfl, hX ρ x hx.2.1 (by simpa using hx.2.2)⟩
      initial_plaquettes := fun ν ρ x _ ↦ hP ν ρ x }

/-- **The averages of `e^{iX}U` are bounded in the setting of the lifts** (Core
`lem:average-kernels`, the first bound of `eq:average-kernels`), for `L ≥ 3` and a constant
`a > 0` depending on `L` and `G` only.  At each layer bond `c`, `|Q_cA|` is at most twice the
maximum of `|A|` on its support.  The kernel bound sums `|A|` over the bonds of `c` with
coefficient `2 L^{-4j}` at scale `j`. -/
theorem exists_retainedAverageLocalBounds (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ}
    (hL : 3 ≤ L) : ∃ a > 0, ∀ S : SeqDom, S.L = L → 2 ≤ S.mT →
      ∀ (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S)),
        (∀ c, IsBondLiftSetting G a U X c) → RetainedAverageLocalBounds S (moveC U X) 2 := by
  obtain ⟨ε₀, hε₀, hdata⟩ := exists_nonempty_retainedAverageInitialData G hL
  obtain ⟨c₀, hc₀, hloc⟩ := retainedAverage_local_of_initial G G.isClosed_mats ((L - 1) / 2)
    (by omega)
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  have hε : 0 < min ε₀ c₀ := lt_min hε₀ hc₀
  exact ⟨min ε₀ c₀ / (L : ℝ) ^ 2, by positivity, fun S hSL hmT U X hc ↦
    hloc S (by rw [hS, hSL]) _ (fun _ ↦ min ε₀ c₀) (fun _ ↦ min ε₀ c₀)
      (fun _ ↦ ⟨hε.le, hε.le, min_le_right _ _, min_le_right _ _⟩)
      (fun c ↦ hdata S hSL hmT _ hε.le (min_le_left _ _) U X c (hc c)) 2 le_rfl⟩

omit [NeZero N] in
/-- The bonds `c` counted at a bond `b` of the fine lattice have `b` in or between their blocks. -/
theorem mem_Bc_of_mem_layerAveragesThrough {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    {c : LBond S} (hc : c ∈ layerAveragesThrough S x i) :
    (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 := by
  have h : (x, i) ∈ layerAverageSupport S c := by
    unfold layerAveragesThrough at hc
    exact (Finset.mem_filter.1 hc).2
  exact mem_Bc_of_mem_Bq (b := (x, i)) c h

omit [NeZero N] in
/-- At most `16` bonds of the layers have a bond of the fine lattice in or between their blocks
(Core `lem:layer-bonds`), so the norms of `μ` at them have sum at most `16 m`. -/
theorem sum_layerAveragesThrough_norm_le (hR : 2 * S.L ≤ S.R * S.L ^ S.mM) {μ : LBond S → Mat}
    {m : ℝ} (hm : 0 ≤ m) {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h : ∀ c ∈ layerAveragesThrough S x i, ‖μ c‖ ≤ m) :
    ∑ c ∈ layerAveragesThrough S x i, ‖μ c‖ ≤ 16 * m := by
  refine (Finset.sum_le_card_nsmul _ _ m h).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le_ofNat.2
    (retainedAverage_support_card (by exact_mod_cast hR) x i)) hm

/-- **The transpose of the averages is bounded in the supremum norm** (Core
`prop:parameter-field`(viii), the bound of `Q^T`): at a bond `b` of the fine lattice, by the values
of `μ` at the bonds `c` of the layers with `b` in or between their blocks, of which there are at
most `16`. -/
theorem norm_QseqStar_apply_le {V : Config N (SequenceAverages.N0 S)} {CQ : ℝ}
    (hV : RetainedAverageLocalBounds S V CQ) (hR : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {μ : LBond S → Mat} {m : ℝ} (hm : 0 ≤ m) {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h : ∀ c, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → ‖μ c‖ ≤ m) :
    ‖QseqStar S (fun _ ↦ True) logM V μ i x‖ ≤ 16 * N * CQ * m := by
  have hCQ := hV.nonneg
  have hsum := sum_layerAveragesThrough_norm_le hR hm fun c hc ↦
    h c (mem_Bc_of_mem_layerAveragesThrough hc)
  refine (qseqStar_site_le_of_rows S V hCQ hV.kernel_bound μ i x).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  ring

end SequenceOperators

end CoreLean
