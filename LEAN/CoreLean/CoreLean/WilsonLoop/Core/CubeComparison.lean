module

public import CoreLean.WilsonLoop.Core.AxialAveragesCompare
public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.LinkRestriction
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.SpacingRatio
public import CoreLean.WilsonLoop.Core.StepPlaquettes
public import CoreLean.WilsonLoop.Core.SupportRestrictAverages

/-!
# The minimiser of a cube against a critical configuration — `lem:cube-comparison`

Let `Û` be a critical configuration of a sequence of domains `{Ω̂_l}` in the axial gauge, `□` a cube
of `𝗌_i` with `Y = □^{∼4}` in the support and in `Ω̂_i`, and `V = e^{iB} M^i(Û)` a gauge field of
`T^{(i)}` in `Y`.  The Core's `lem:cube-comparison` compares the minimal configuration `U_{i,□}(V)`
of the cube with `Û`: in `□^∼` the plaquettes of the first exceed those of the second by at most
`C_p C_c (ν + 2 e^{-δ₂ M₂ R_i} (C_s α + ν))`, in the unit `(a_0/a_i)²`, for `‖B‖_∞ ≤ ν` and
plaquettes of `Û` of at most `α (a_0/a_i)²` in `Y`.  The proof applies `lem:two-minimisers`(ii)
(the hypothesis `MinimiserConstants.TwoMinimisersComparison`) to the minimal sequence of `Y`: `Û` is
critical for it, and the data of the two configurations differ by `B` on the top layer and by at
most `2 (C_s α + ν)` on the lower layers, which lie near the complement of `Y`.

## Main definitions

* `IsAxialStraightConstants`: `C_s`, `c_s` are numbers of `cor:axial-straight`.
* `MinimiserConstants.IsCubeComparisonSmall`: the conditions `eq:cube-comparison-smallness`.
* `MinimiserConstants.CubeComparison`: the conclusion of the lemma.

## Main statements

* `MinimiserConstants.TwoMinimisersComparison.cubeComparison`: **`lem:cube-comparison`**.
* `MinimiserConstants.exists_forall_isCubeComparisonSmall`: the numbers `C_s`, `c_s` exist, and the
  conditions hold for all small `α` and `ν`.
* `centre_mem_siteNbhd_of_mem_layerBonds_minimalSeq`: the lower layers of a minimal sequence of `X`
  lie within `4 M_c a_n` of the complement of `X`, for `L ≥ 11`.
* `Data.DeviationOnLayersLe.exists_eqOnLayers_expMul_top`: data near `V₁` as `e^{iB'} V₁`, with a
  given function on the top layer.

## Implementation notes

* **The sequence `{Ω̂_l}`** may have any block size `≥ M_c` and any separation; the Core has `M_c`
  and `27`.
* **The plaquettes of `Û`.**  The Core bounds them by `α (a_0/a_l)²` in every `Ω̂_l`; the proof
  reads those in `Y ⊆ Ω̂_i` only, and the hypothesis is asked there.
* **`C_s`.**  The number `C_s` of `cor:axial-straight` is separate from the `C_s` of the numbers `Q`
  of `lem:two-minimisers`, which enters through the threshold `8 C_s B₃ a_∘` only.
* **`L ≥ 11`** is used for the distance of the lower layers from the complement of `Y`; the Core's
  section on the operation assumes `L ≥ 28`.

## References

* Core, `lem:cube-comparison`, `eq:cube-comparison-smallness`, `eq:cube-comparison`,
  `lem:two-minimisers`, `cor:axial-straight`, `lem:chain-transport`(iii), `prop:comparison`(i),
  `prop:regular-averages`(ii), `thm:minimiser`, `def:minimal-sequence`, `def:cube-minimiser`,
  `lem:logarithm`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal
open _root_.CoreLean.GaugeGroup

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-! ### The numbers of `cor:axial-straight` -/

/-- **`C_s` and `c_s` are numbers of `cor:axial-straight`** (Core), which depend on `G` and `r_G`
only: `C_s ≥ 1`, `c_s > 0`, and for the rules `ax` and `m`, a union `R` of blocks of points of
`T^{(j)}` and a gauge field `U` whose plaquettes in `R` are at most `α (a₀/a_j)²`, `0 ≤ α ≤ c_s`,
and whose transports along the chains of the points of `R` are trivial below the order `j`, the
averages `M^i(U)`, `i ≤ j`, are within `C_s α` of those of the straight extension of `M^j(U)` at the
bonds of `T^{(i)}` in `R`. -/
structure IsAxialStraightConstants (hr : G.IsLogRadius r) (hG : G.LieInput) (Cs cs : ℝ) :
    Prop where
  /-- `C_s ≥ 1`. -/
  one_le : 1 ≤ Cs
  /-- `c_s > 0`. -/
  pos : 0 < cs
  /-- The bound of the corollary. -/
  bondDeviation_le : ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃j : ℕ⦄ (hj : j ≤ S.k)
    ⦃R : Finset (Site S.size)⦄, (S.cells j hj).IsUnion R → ∀ (U : GField G S.size) ⦃α : ℝ⦄,
    0 ≤ α → α ≤ cs →
    (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
      (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
    (∀ x ∈ R, ∀ n < j, (TransportRule.ofRetained S hr hG t).chainStep hr U n x = 1) →
    ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (c : Fin 4 × Site (S.cellNum i)),
      (S.cells i (hij.trans hj)).centre c.2 ∈ R →
      (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ R →
      bondDeviation (fieldAverage S hr i (hij.trans hj) U)
        (fieldAverage S hr i (hij.trans hj) (straightExt S j hj (fieldAverage S hr j hj U))) c ≤
        ENNReal.ofReal (Cs * α)

/-- **The numbers of `cor:axial-straight` exist**
(`exists_bondDeviation_fieldAverage_straightExt_le`). -/
theorem exists_isAxialStraightConstants (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs cs : ℝ, IsAxialStraightConstants hr hG Cs cs := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_fieldAverage_straightExt_le hr hG
  exact ⟨Cs, cs, hCs, hcs, H⟩

/-! ### The minimal sequence in a sequence of domains -/

section MinimalSeq

variable {S : Scales} {eMc M₁ : ℕ} {X : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {n : ℕ}
  {hn : n ≤ S.k}

/-- **The domains of the minimal sequence of `X ⊆ Ω_n` of the order `n` lie in those of the sequence
`{Ω_m}`** (Core, the proof of `lem:cube-comparison`). -/
theorem minimalSeq_Ω_subset_of_subset {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
    (hX : X ⊆ D.Ω n) (m : ℕ) : (minimalSeq S eMc M₁ X heMc n hn).Ω m ⊆ D.Ω m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [D.Ω_zero]
    exact subset_univ _
  rcases le_or_gt m n with h | h
  · rw [minimalSeq_Ω_of_le h]
    exact (minimalDomain_subset hm).trans (hX.trans (D.Ω_anti h))
  · rw [minimalSeq_Ω, minimalΩ_of_lt h]
    exact empty_subset _

/-- **The lower layers of a minimal sequence lie near the complement of `X`** (Core, the remark
after `def:minimal-sequence`): for `L ≥ 11` and `M₁ ≤ M_c`, the ends of the bonds of the layers
`j ≠ n` of the minimal sequence of `X` of the order `n` are not in `Ω_n`, hence within `4 M_c a_n`
of the complement of `X` (`minimalDepth_le_four_mul`). -/
theorem centre_mem_siteNbhd_of_mem_layerBonds_minimalSeq (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc)
    {j : ℕ} (hjn : j ≠ n) {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ (minimalSeq S eMc M₁ X heMc n hn).layerBonds j hj) {y : Site (S.cellNum j)}
    (hy : y ∈ bondEnds b) :
    (S.cells j hj).centre y ∈ siteNbhd Xᶜ (4 * S.L ^ eMc * S.L ^ n) := by
  set D := minimalSeq S eMc M₁ X heMc n hn
  have hlt : j < n := lt_of_le_of_ne (DomainSeq.le_of_mem_layerBonds minimalSeq_Ω_succ hb) hjn
  have hyΩ : (S.cells j hj).centre y ∉ D.Ω n := fun h ↦ by
    have h' := D.Ω_anti (Nat.succ_le_of_lt hlt) h
    rcases mem_bondEnds.1 hy with rfl | rfl
    · exact (D.mem_layerBonds.1 hb).2.1 h'
    · exact (D.mem_layerBonds.1 hb).2.2 h'
  obtain ⟨z, hz, hzy⟩ := exists_dinf_le_of_not_distGE fun h ↦
    hyΩ ((minimalSeq_Ω_of_le le_rfl).symm ▸ mem_minimalDomain_of_distGE (by omega) h)
  rw [Blocks.dinf_comm] at hzy
  exact mem_siteNbhd.2 ⟨z, hz, hzy.trans (minimalDepth_le_four_mul hL hM₁ n)⟩

end MinimalSeq

/-! ### The distance from `□^{∼l}` to the lower layers -/

/-- `4 M_c + 2 ≤ M₂ R_i` for `1 ≤ M_c ≤ M₂` and `R_i ≥ 8`: the lower layers of the problem of a cube
of `𝗌_i` and two blocks more fit into one cube of `𝗆_i`. -/
theorem CubeSystem.four_mul_pow_add_two_le {C : CubeSystem} {i eMc : ℕ} (hR : 8 ≤ C.R i)
    (hM₂ : eMc ≤ C.eM₂) : 4 * C.L ^ eMc + 2 ≤ C.M₂ * C.R i := by
  have hM : C.L ^ eMc ≤ C.M₂ := Nat.pow_le_pow_right C.L_pos hM₂
  have hM₀ : 1 ≤ C.L ^ eMc := Nat.pow_pos C.L_pos
  nlinarith

/-- **The weighted distance from `□^{∼l}` to the lower layers of the minimal sequence of
`Y = □^{∼4}`** (Core, the proofs of `lem:cube-comparison` and `prop:preparatory-tests`(v)): let
`1 ≤ M_c ≤ M₂`, `R_i ≥ 8` and `l + s + 1 = 4`, and let the point `z` be within `a_i` of `□^{∼l}`.
Then the centre of the block of `z` is at the weighted distance `s M₂ R_i` from every point within
`4 M_c a_i` of the complement of `Y`, for a sequence of the order `i`: a point of `□^{∼l}` is
`(s + 1) M₂ R_i a_i` away from the complement, and `M₂ R_i ≥ 4 M_c + 2`. -/
theorem CubeSystem.mul_le_siteDist_of_mem_siteNbhd_cubeSupport {C : CubeSystem} {e : ℕ}
    {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R} {i : ℕ} (hi : i ≤ C.k)
    (hΩ : D.Ω (i + 1) = ∅) (hR : 8 ≤ C.R i) {eMc : ℕ} (hM₂ : eMc ≤ C.eM₂) {c : (C.s i hi).Idx}
    {l s : ℕ} (hls : l + (s + 1) = 4) {z y : Site C.size}
    (hz : z ∈ siteNbhd (cubeSupport C i hi c l) (C.L ^ i))
    (hy : y ∈ siteNbhd (cubeSupport C i hi c 4)ᶜ (4 * C.L ^ eMc * C.L ^ i)) :
    s * ((C.M₂ : ℝ) * C.R i) ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) y := by
  obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hy
  obtain ⟨z₀, hz₀, hzz₀⟩ := mem_siteNbhd.1 hz
  have h₁ : (s + 1) * (C.M₂ * C.R i * C.L ^ i) ≤ Blocks.dinf z₀ w - 1 := by
    have h := (C.m i hi).distGE_unionSites_enlargeIter
      (CubeGrid.refine (C.m i hi) (C.s i hi) {c}) l (s + 1) z₀ hz₀ w (by rwa [hls])
    rwa [C.m_side hi] at h
  have hsc : D.toDomSeq.sc z ≤ i := by
    by_contra! h
    exact notMem_empty z (hΩ ▸ D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff z (i + 1)).2 h))
  have h₂ : Blocks.dinf z (SmallFieldBlocks.bc D.toDomSeq z) < C.L ^ i :=
    (SmallFieldBlocks.dinf_bc_lt D.toDomSeq z).trans_le (Nat.pow_le_pow_right C.L_pos hsc)
  have h₃ := Blocks.dinf_triangle z (SmallFieldBlocks.bc D.toDomSeq z) w
  have h₄ := Blocks.dinf_triangle (SmallFieldBlocks.bc D.toDomSeq z) y w
  have h₆ := Blocks.dinf_triangle z₀ z w
  have hpow := Nat.mul_le_mul_right (C.L ^ i) (CubeSystem.four_mul_pow_add_two_le hR hM₂)
  have h₅ : s * (C.M₂ * C.R i) * C.L ^ i ≤ Blocks.dinf (SmallFieldBlocks.bc D.toDomSeq z) y := by
    rw [Blocks.dinf_comm] at hzz₀
    rw [add_mul] at hpow
    rw [add_mul, one_mul] at h₁
    rw [Nat.mul_assoc s]
    omega
  refine le_trans ?_ (D.dinf_div_pow_le_siteDist hΩ _ y)
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 C.L_pos) _)]
  exact_mod_cast h₅

/-! ### The data of the cube against the averages of the critical configuration -/

section Data

variable {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {i : ℕ} {hi : i ≤ S.k}
  {Y : Finset (Site S.size)} {Û : GField G S.size} {V : GField G (S.cellNum i)} {α ν : ℝ}

/-- **The plaquettes of `V` near `M^i(Û)`** (Core, the proof of `lem:cube-comparison`): if the
plaquettes of `Û` in a union `Y` of blocks of `T^{(i)}` are at most `α (a₀/a_i)²`, `α ≤ c₂`, and `V`
deviates from `M^i(Û)` by at most `ν` at the bonds of `T^{(i)}` in `Y`, the plaquettes of `V` in `Y`
are at most `2 α + 4 ν`, by `prop:regular-averages`(ii). -/
theorem plaqSmallOn_of_bondDeviation_fieldAverage_le (hY : (S.cells i hi).IsUnion Y) (hα₀ : 0 ≤ α)
    (hc : α ≤ regAvgUniformConst G r)
    (hα : ∀ x μ ρ, plaqCorners x μ ρ ⊆ Y →
      (plaqDev Û (x, μ, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2) (hν : 0 ≤ ν)
    (hV : ∀ b ∈ S.bondsWithin i hi Y,
      bondDeviation V (fieldAverage S hr i hi Û) b ≤ ENNReal.ofReal ν) :
    S.PlaqSmallOn i hi Y (2 * α + 4 * ν) V := by
  intro p hp
  have hpY := (mem_plaquettesIn.1 hp).2
  refine (GField.plaqDev_le_add_of_bondDeviation_le (R := fieldAverage S hr i hi Û) hν
    fun b hb ↦ hV b ?_).trans (add_le_add ?_ le_rfl)
  · rw [mem_bondsIn] at hb
    exact Scales.mem_bondsWithin.2
      ⟨CubeGrid.mem_pointsIn.1 (hpY hb.1), CubeGrid.mem_pointsIn.1 (hpY hb.2)⟩
  · exact plaqDev_fieldAverage_le_two_mul_of_le_uniform S hr hi hY le_rfl hα₀ hc hα le_rfl p
      (Scales.plaqCorners_subset_pointsIn_iff.1 hpY)

omit [NeZero N] in
/-- **The averages of the straight extension of `V` near those of `Û`** (Core, the proof of
`lem:cube-comparison`): if moreover the transports of `Û` along the chains of the points of `Y` are
trivial below the order `i`, then `M^l(Q^{s*}_i V)` and `M^l(Û)`, `l ≤ i`, deviate by at most
`C_s α + ν` at the bonds of `T^{(l)}` in `Y`, by `cor:axial-straight` and
`lem:chain-transport`(iii). -/
theorem IsAxialStraightConstants.bondDeviation_straightExt_le {Cs cs : ℝ}
    (hs : IsAxialStraightConstants hr hG Cs cs) (t : RetainedGauge.TransportRule)
    (hY : (S.cells i hi).IsUnion Y) (hα₀ : 0 ≤ α) (hc : α ≤ cs)
    (hα : ∀ x μ ρ, plaqCorners x μ ρ ⊆ Y →
      (plaqDev Û (x, μ, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2)
    (hax : ∀ x ∈ Y, ∀ n < i, (TransportRule.ofRetained S hr hG t).chainStep hr Û n x = 1)
    (hν : 0 ≤ ν)
    (hV : ∀ b ∈ S.bondsWithin i hi Y,
      bondDeviation V (fieldAverage S hr i hi Û) b ≤ ENNReal.ofReal ν)
    {l : ℕ} (hl : l ≤ i) {b : Fin 4 × Site (S.cellNum l)}
    (hb : b ∈ S.bondsWithin l (hl.trans hi) Y) :
    bondDeviation (fieldAverage S hr l (hl.trans hi) (straightExt S i hi V))
      (fieldAverage S hr l (hl.trans hi) Û) b ≤ ENNReal.ofReal (Cs * α + ν) := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  rw [add_comm, ENNReal.ofReal_add hν (mul_nonneg (zero_le_one.trans hs.one_le) hα₀)]
  refine (bondDeviation_le_add _
    (fieldAverage S hr l (hl.trans hi) (straightExt S i hi (fieldAverage S hr i hi Û))) _ b).trans
    (add_le_add (bondDeviation_fieldAverage_straightExt_le hr hl hi hY (fun a ha ↦ hV a ?_) h₁ h₂)
      ?_)
  · exact Scales.mem_bondsWithin.2
      ((mem_bondsIn.1 ha).imp CubeGrid.mem_pointsIn.1 CubeGrid.mem_pointsIn.1)
  · rw [bondDeviation_comm]
    exact hs.bondDeviation_le t hi hY Û hα₀ hc hα hax hl b h₁ h₂

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The data as `e^{iB'} V₁`, with a given `B` on the top layer** (Core, the proof of
`lem:cube-comparison`, by `lem:logarithm`(ii), (iii)): for a sequence of the order `i` and data
`V₂` which deviate from `V₁` by at most `δ ≤ r_G` on the layers in `Y`, with `V₂ = e^{iB} V₁` at the
bonds of `T^{(i)}` in `Y`, there is a function `B'` with values in `𝔤` with `V₂ = e^{iB'} V₁` on the
layers in `Y`, which is `B` at the bonds of `T^{(i)}` in `Y` and `0` at the others, and at most
`(π/2) δ` on the lower layers (`Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`). -/
theorem Data.DeviationOnLayersLe.exists_eqOnLayers_expMul_top {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {V₁ V₂ : Data G S} {δ : ℝ} (h : V₂.DeviationOnLayersLe D Y V₁ δ)
    (hr : G.IsLogRadius r) (hδ : 0 ≤ δ) (hδr : δ ≤ r) {B : Fin 4 × Site (S.cellNum i) → LieSpace hG}
    (hB : ∀ b ∈ S.bondsWithin i hi Y, V₂ i b.1 b.2 = LieSpace.expChart (B b) * V₁ i b.1 b.2) :
    ∃ B' : (l : ℕ) → Fin 4 × Site (S.cellNum l) → LieSpace hG,
      V₂.EqOnLayers D Y (Data.expMul hG B' V₁) ∧
      (∀ b ∈ S.bondsWithin i hi Y, B' i b = B b) ∧ (∀ b ∉ S.bondsWithin i hi Y, B' i b = 0) ∧
      ∀ l ≠ i, ∀ b, ‖LieSpace.val (B' l b)‖ ≤ Real.pi / 2 * δ := by
  classical
  obtain ⟨B₀, hB₀, hn⟩ := h.exists_eqOnLayers_expMul hr hG hδ hδr
  refine ⟨Function.update B₀ i fun b ↦ if b ∈ S.bondsWithin i hi Y then B b else 0,
    ⟨fun l hl b hb h₁ h₂ ↦ ?_⟩, fun b hb ↦ by simp [hb], fun b hb ↦ by simp [hb],
    fun l hli b ↦ by simpa only [Function.update_of_ne hli] using hn l b⟩
  rw [Data.expMul_apply]
  rcases eq_or_ne l i with rfl | hli
  · have hbY := Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩
    simpa [hbY] using hB b hbY
  · rw [Function.update_of_ne hli]
    exact hB₀.layer l hl b hb h₁ h₂

end Data

namespace MinimiserConstants

/-! ### The hypotheses and the conclusion -/

/-- **The smallness conditions of `lem:cube-comparison`** (Core, `eq:cube-comparison-smallness`) on
the bound `α` of the plaquettes of the critical configuration and the bound `ν` of `B`, at the
numbers `K` of `thm:minimiser`, `Kd` of `thm:background-field`, `Q` of `lem:two-minimisers` for the
block size `M_c = L^{eMc}`, and the numbers `C_s`, `c_s` of `cor:axial-straight`. -/
structure IsCubeComparisonSmall (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers)
    (eMc : ℕ) (Q : LocalisedBackgroundConstants) (Cs cs α ν : ℝ) : Prop where
  α_nonneg : 0 ≤ α
  ν_nonneg : 0 ≤ ν
  /-- `2 L² α ≤ ε_⋆`. -/
  le_εStar : 2 * ((L : ℝ) ^ 2 * α) ≤ K.εStar Kd eMc
  /-- `2 L² α ≤ 2 c₂`. -/
  le_regAvgSmallConst : (L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r L
  /-- `α ≤ c_s`. -/
  le_cs : α ≤ cs
  /-- `α ≤ c_p`. -/
  le_twoMinimisersThreshold : α ≤ twoMinimisersThreshold N
  /-- `2 α + 4 ν ≤ a^v_1`. -/
  le_a₁v : 2 * α + 4 * ν ≤ K.a₁v
  /-- `3 ν + 2 C_s α ≤ 8 C_s B₃ a_∘`. -/
  le_aCirc : 3 * ν + 2 * (Cs * α) ≤ 8 * Q.Cs * K.B₃ * Q.aCirc
  /-- `3 ν + 2 C_s α ≤ r_G`. -/
  le_r : 3 * ν + 2 * (Cs * α) ≤ r

/-- **The numbers of `cor:axial-straight` exist, and the smallness conditions of
`lem:cube-comparison` hold for all small `α` and `ν`** (Core, `eq:cube-comparison-smallness`): `C_s`
and `c_s` depend on `G` and `r_G` only, and the bound `a` on them and on the numbers `K`, `Kd`,
`Q` and the block size `M_c = L^{eMc}`. -/
theorem exists_forall_isCubeComparisonSmall (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs cs : ℝ, IsAxialStraightConstants hr hG Cs cs ∧
      ∀ (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (eMc : ℕ)
        (Q : LocalisedBackgroundConstants), ∃ a > (0 : ℝ), ∀ ⦃α ν : ℝ⦄, 0 ≤ α → α ≤ a → 0 ≤ ν →
          ν ≤ a → K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν := by
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants hr hG
  refine ⟨Cs, cs, hs, fun K Kd eMc Q ↦ ?_⟩
  have hCs : 0 ≤ Cs := zero_le_one.trans hs.one_le
  have hQ : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc :=
    mul_pos (mul_pos (mul_pos (by norm_num) Q.Cs_pos) K.B₃_pos) Q.aCirc_pos
  -- `c x ≤ m` for `x ≤ m/c`, with `c` at least all the coefficients and `m` the least right side
  obtain ⟨m, hm, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ : ∃ m > (0 : ℝ), m ≤ K.εStar Kd eMc ∧
      m ≤ regAvgSmallConst G r L ∧ m ≤ cs ∧ m ≤ twoMinimisersThreshold N ∧ m ≤ K.a₁v ∧
        m ≤ 8 * Q.Cs * K.B₃ * Q.aCirc ∧ m ≤ r := by
    have h := (((((eventually_le_nhds (K.εStar_pos Kd eMc)).and
      (eventually_le_nhds (regAvgSmallConst_pos G hr.pos K.L_pos))).and
      (eventually_le_nhds hs.pos)).and
      (eventually_le_nhds (twoMinimisersThreshold_pos (N := N)))).and
      (eventually_le_nhds K.a₁v_pos)).and ((eventually_le_nhds hQ).and (eventually_le_nhds hr.pos))
    obtain ⟨m, hm, hm₀⟩ := (h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) |>.exists
    exact ⟨m, hm₀, by tauto⟩
  have hc : (0 : ℝ) < 2 * (L : ℝ) ^ 2 + 6 + 2 * Cs := by positivity
  refine ⟨m / (2 * (L : ℝ) ^ 2 + 6 + 2 * Cs), div_pos hm hc, fun α ν hα₀ hα hν₀ hν ↦ ?_⟩
  rw [le_div_iff₀ hc] at hα hν
  have e₁ := mul_nonneg hα₀ (sq_nonneg (L : ℝ))
  have e₂ := mul_nonneg hν₀ (sq_nonneg (L : ℝ))
  have e₃ := mul_nonneg hα₀ hCs
  have e₄ := mul_nonneg hν₀ hCs
  constructor <;> nlinarith

variable {C : CubeSystem} {eMc : ℕ}

/-- **The conclusion of `lem:cube-comparison`** (Core) for a cube `□` of `𝗌_i`, `Y = □^{∼4}`, the
minimal sequence of `Y` of the order `i`, a gauge field `Û` (the critical configuration), a gauge
field `V` of `T^{(i)}` with `V = e^{iB} M^i(Û)` in `Y`, and a configuration `U` on `Y`, the minimal
configuration `U_{i,□}(V)`. -/
structure CubeComparison (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (Q : LocalisedBackgroundConstants) (Cs α ν : ℝ) (𝔱 : TransportRule G C.toScales)
    (heMc : eMc ≤ C.mT) {i : ℕ} (hi : i ≤ C.k) (c : (C.s i hi).Idx) (Û : GField G C.size)
    (V : GField G (C.cellNum i)) (B : Fin 4 × Site (C.cellNum i) → LieSpace hG)
    (U : SupportField G (cubeSupport C i hi c 4)) : Prop where
  /-- `U_{i,□}(V)` is defined. -/
  isAxialMinimiserDefined : IsAxialMinimiserDefined hr (cubeSeq C eMc K.M₁ heMc i hi c)
    (cubeSupport C i hi c 4) hG 𝔱 K.a₀v K.a₁v (cubeData C hr i hi V)
  /-- `U_{i,□}(V)` is critical on `Y` and lies in `𝔘_Y(a^v_0)`. -/
  isCritical : IsCritical hr (cubeSeq C eMc K.M₁ heMc i hi c) (cubeSupport C i hi c 4) hG K.a₀v
    (cubeData C hr i hi V) U
  /-- The restriction of `Û` to `Y` is critical on `Y`, for its averages, and lies in
  `𝔘_Y(a^v_0)`. -/
  isCritical_restrict : IsCritical hr (cubeSeq C eMc K.M₁ heMc i hi c) (cubeSupport C i hi c 4) hG
    K.a₀v (Data.averages hr Û) (SupportField.restrict (cubeSupport C i hi c 4) Û)
  /-- `U_{i,□}(V)` is in the axial gauge of the minimal sequence of `Y`. -/
  isAxialGaugeOn : (cubeSeq C eMc K.M₁ heMc i hi c).IsAxialGaugeOn (cubeSupport C i hi c 4) 𝔱 hr
    (cubeData C hr i hi V) U
  /-- The restriction of `Û` to `Y` is in the axial gauge of the minimal sequence of `Y`. -/
  isAxialGaugeOn_restrict : (cubeSeq C eMc K.M₁ heMc i hi c).IsAxialGaugeOn
    (cubeSupport C i hi c 4) 𝔱 hr (Data.averages hr Û)
    (SupportField.restrict (cubeSupport C i hi c 4) Û)
  /-- The averages of `Û` on the layers of the minimal sequence are regular with `2 L² α`, which is
  at most `ε_⋆`. -/
  isRegularData : IsRegularData hr (cubeSeq C eMc K.M₁ heMc i hi c) (cubeSupport C i hi c 4)
    (Data.averages hr Û) (2 * ((L : ℝ) ^ 2 * α))
  /-- The data of `U_{i,□}(V)` is `e^{iB'}` times the averages of `Û`, with `B' = B` on the bonds
  of the top layer and `‖B'‖ ≤ 2 (C_s α + ν)` on the bonds of the lower layers. -/
  exists_eqOnLayers_expMul : ∃ B' : (l : ℕ) → Fin 4 × Site (C.cellNum l) → LieSpace hG,
    (cubeData C hr i hi V).EqOnLayers (cubeSeq C eMc K.M₁ heMc i hi c) (cubeSupport C i hi c 4)
      (Data.expMul hG B' (Data.averages hr Û)) ∧
    (∀ b ∈ C.bondsWithin i hi (cubeSupport C i hi c 4), B' i b = B b) ∧
    ∀ l (hl : l ≤ C.k), l ≠ i → ∀ b ∈ (cubeSeq C eMc K.M₁ heMc i hi c).layerBonds l hl,
      ‖LieSpace.val (B' l b)‖ ≤ 2 * (Cs * α + ν)
  /-- The cell centres of both ends of each lower-layer bond lie within `4 M_c a_i` of
  the complement of `Y` (the bound `(4 M_c + 2) a_i` in `lem:cube-comparison` concerns the bond). -/
  mem_siteNbhd : ∀ l (hl : l ≤ C.k), l ≠ i →
    ∀ b ∈ (cubeSeq C eMc K.M₁ heMc i hi c).layerBonds l hl, ∀ y ∈ bondEnds b,
      (C.cells l hl).centre y ∈
        siteNbhd (cubeSupport C i hi c 4)ᶜ (4 * C.L ^ eMc * C.L ^ i)
  /-- `eq:cube-comparison`, at the plaquettes of `T^{(0)}` in `□^∼`. -/
  plaqDev_le : ∀ x μ ρ, plaqCorners x μ ρ ⊆ cubeSupport C i hi c 1 →
    ((C.L : ℝ) ^ i) ^ 2 * plaqDev (U.extend (cubeData C hr i hi V).background) (x, μ, ρ) ≤
      ((C.L : ℝ) ^ i) ^ 2 * plaqDev Û (x, μ, ρ) +
        10 * Q.Cc * (ν + 2 * Real.exp (-(Q.δ₂ * (C.M₂ * C.R i))) * (Cs * α + ν))

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {Cs cs α ν : ℝ}

/-- **`lem:cube-comparison`** (Core): the minimiser of a cube against a critical configuration.  Let
`Û` be a gauge field whose restriction to a support `Ŵ` of a sequence `{Ω̂_l}` is critical in
`𝔘_Ŵ(a^v_0)` and in the axial gauge, `□` a cube of `𝗌_i`, `R_i ≥ 8`, such that `Y = □^{∼4}` lies in
`Ŵ ∩ Ω̂_i`, where the plaquettes of `Û` in `Y` are at most `α (a_0/a_i)²`, and `V = e^{iB} M^i(Û)`
at the bonds of `T^{(i)}` in `Y` with `‖B‖_∞ ≤ ν`.  If `α` and `ν` are small
(`IsCubeComparisonSmall`), then the minimal configuration `U_{i,□}(V)` of the cube is defined, and
the conclusions of the lemma hold (`CubeComparison`), in particular

`(a_i/a_0)² |U_{i,□}(V)(∂p) - 1|
  ≤ (a_i/a_0)² |Û(∂p) - 1| + 10 C_c (ν + 2 e^{-δ₂ M₂ R_i} (C_s α + ν))`

for the plaquettes `p` of `T^{(0)}` in `□^∼`.  The hypothesis `h` is `lem:two-minimisers`(ii); the
transport rule is `ax` or `m`. -/
theorem TwoMinimisersComparison.cubeComparison (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hK : K.IsMinimalOrbit hr hG) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hCL : C.L = L) (hL : 11 ≤ L) {heMc : eMc ≤ C.mT} (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) (t : RetainedGauge.TransportRule)
    -- the sequence `{Ω̂_l}`, its support and the critical configuration `Û`
    {e : ℕ} {he : e ≤ C.mT} (hle : eMc ≤ e) {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R}
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) {Û : GField G C.size}
    {V₀ : Data G C.toScales}
    (hÛ : IsCritical hr D W.sites hG K.a₀v V₀ (SupportField.restrict W.sites Û))
    (hax : D.IsAxialGaugeOn W.sites (TransportRule.ofRetained C.toScales hr hG t) hr V₀
      (SupportField.restrict W.sites Û))
    -- the cube `□` of `𝗌_i`
    {i : ℕ} (hi : i ≤ C.k) (hR : 8 ≤ C.R i) (c : (C.s i hi).Idx)
    (hY : cubeSupport C i hi c 4 ⊆ W.sites ∩ D.Ω i)
    (hα : ∀ x μ ρ, plaqCorners x μ ρ ⊆ cubeSupport C i hi c 4 →
      (plaqDev Û (x, μ, ρ) : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2)
    -- the field `V = e^{iB} M^i(Û)` in `Y`
    {V : GField G (C.cellNum i)} {B : Fin 4 × Site (C.cellNum i) → LieSpace hG}
    (hV : ∀ b ∈ C.bondsWithin i hi (cubeSupport C i hi c 4),
      V b.1 b.2 = LieSpace.expChart (B b) * fieldAverage C.toScales hr i hi Û b.1 b.2)
    (hB : ∀ b ∈ C.bondsWithin i hi (cubeSupport C i hi c 4), ‖LieSpace.val (B b)‖ ≤ ν)
    (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν) :
    K.CubeComparison hr hG Q Cs α ν (TransportRule.ofRetained C.toScales hr hG t) heMc hi c Û V B
      (axialMinimiser hr (cubeSeq C eMc K.M₁ heMc i hi c) (cubeSupport C i hi c 4) hG
        (TransportRule.ofRetained C.toScales hr hG t) K.a₀v K.a₁v (cubeData C hr i hi V)) := by
  subst hCL
  have hα₀ := hsm.α_nonneg
  have hν := hsm.ν_nonneg
  have hCs : 0 ≤ Cs := zero_le_one.trans hs.one_le
  have hs₀ : 0 ≤ Cs * α + ν := by positivity
  have hL1 : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  set 𝔱 := TransportRule.ofRetained C.toScales hr hG t
  set Y := cubeSupport C i hi c 4
  set D' := cubeSeq C eMc K.M₁ heMc i hi c
  have hYU : (C.cells i hi).IsUnion Y := isUnion_cubeSupport C i hi c 4
  have hΩ' : D'.Ω (i + 1) = ∅ := cubeSeq_Ω_succ C eMc K.M₁ heMc i hi c
  have hYW : Y ⊆ W.sites := hY.trans inter_subset_left
  have hYΩ : Y ⊆ D.Ω i := hY.trans inter_subset_right
  have hΩ : ∀ l, D'.Ω l ⊆ D.Ω l := minimalSeq_Ω_subset_of_subset hYΩ
  -- `thm:minimiser` for the minimal sequence of `Y`
  have hfit : K.Fits D := fits_of_le rfl heMc hMc (Nat.pos_of_ne_zero (NeZero.ne R)) hle D
  have hfit' : K.Fits D' := fits_cubeSeq rfl hMc
  have H := (hK.minimiserHyp_cubeSeq rfl hMc hM₂ c (heMc := heMc)).toMinimiserUniquenessHyp
  let W' : D'.Support K.eM₁ heM₁ K.R₂ := cubeSeqSupport C K.R₂_pos hMc hM₂
  have hcol : D'.HasCollar Y := W'.hasCollar hfit'.two_le_R₂_mul
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
  -- the field `V` deviates from `M^i(Û)` by at most `ν` in `Y`
  have hVdev : ∀ b ∈ C.bondsWithin i hi Y,
      bondDeviation V (fieldAverage C.toScales hr i hi Û) b ≤ ENNReal.ofReal ν := fun b hb ↦ by
    refine (bondDeviation_le_of_apply_eq_expChart_mul (g := 1) (X := B b) ?_).trans ?_
    · rw [one_smul]
      exact hV b hb
    · rw [abs_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (hB b hb)
  -- the data of `U_{i,□}(V)` is regular
  have hc₂ : α ≤ regAvgUniformConst G r :=
    ((le_mul_of_one_le_left hα₀ hL1).trans hsm.le_regAvgSmallConst).trans
      (regAvgSmallConst_le_regAvgUniformConst G hr.pos.le C.L_pos)
  have hreg : IsRegularData hr D' Y (cubeData C hr i hi V) K.a₁v :=
    ((plaqSmallOn_of_bondDeviation_fieldAverage_le hYU hα₀ hc₂ hα hν hVdev).isRegularData_cubeData
      hr D' (by positivity) hYU hΩ').mono hsm.le_a₁v
  -- the averages of `Û` are regular
  have hreg₁ : IsRegularData hr D' Y (Data.averages hr Û) (2 * ((C.L : ℝ) ^ 2 * α)) := by
    refine isRegularData_averages hr D' hfit'.two_mul_L_le hcol hα₀ hsm.le_regAvgSmallConst
      fun l hl x μ ρ hx ↦ (hα x μ ρ (hx.trans inter_subset_left)).trans
        (mul_le_mul_of_nonneg_left (C.toScales.antitone_spacing_div_sq ?_) hα₀)
    by_contra! hil
    have hx' := (mem_inter.1 (hx (by simp [plaqCorners] : x ∈ plaqCorners x μ ρ))).2
    exact notMem_empty x (hΩ' ▸ D'.Ω_anti hil hx')
  have hax' : D'.IsAxialGaugeOn Y 𝔱 hr (Data.averages hr Û) (SupportField.restrict Y Û) :=
    hax.restrict_of_Ω_subset hΩ W.Ω_one_subset H.containsΩOneBonds.Ω_one_subset
  -- the transports of `Û` along the chains of the points of `Y`
  have hchain : ∀ x ∈ Y, ∀ m < i, 𝔱.chainStep hr Û m x = 1 := fun x hx m hm ↦
    ((DomainSeq.isAxialGauge_congr W.Ω_one_subset fun _ hb ↦
      SupportField.extend_of_mem _ _ hb).1 hax) x m
        (hm.trans_le ((D.toDomSeq.mem_iff x i).1 (D.mem_toDomSeq_Ω.2 (hYΩ hx))))
  -- the data of `U_{i,□}(V)` as `e^{iB'}` times the averages of `Û`
  have hdev : (cubeData C hr i hi V).DeviationOnLayersLe D' Y (Data.averages hr Û)
      (Cs * α + ν) := fun l hl b hb h₁ h₂ ↦ by
    rw [cubeData_eq_averages, Data.averages_apply_of_le _ _ hl, Data.averages_apply_of_le _ _ hl]
    exact hs.bondDeviation_straightExt_le t hYU hα₀ hsm.le_cs hα hchain hν hVdev
      (DomainSeq.le_of_mem_layerBonds hΩ' hb) (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)
  obtain ⟨B', hEq, hBtop, hBoff, hBlow₀⟩ := hdev.exists_eqOnLayers_expMul_top (B := B) hr hs₀
    (by linarith [hsm.le_r])
    fun b hb ↦ by rw [cubeData_self, Data.averages_apply_of_le _ _ hi]; exact hV b hb
  have hBlow : ∀ l (hl : l ≤ C.k), l ≠ i → ∀ b ∈ D'.layerBonds l hl,
      ‖LieSpace.val (B' l b)‖ ≤ 2 * (Cs * α + ν) := fun l _ hli b _ ↦
    (hBlow₀ l hli b).trans (by nlinarith [Real.pi_le_four])
  have hcrit : IsCritical hr D' Y hG K.a₀v (cubeData C hr i hi V)
      (axialMinimiser hr D' Y hG 𝔱 K.a₀v K.a₁v (cubeData C hr i hi V)) :=
    H.minimalOrbit.isCritical_of_isMinimal K.a₁v_pos.le le_rfl hreg
      (H.isMinimal_axialMinimiser 𝔱 hreg)
  have hcrit₁ : IsCritical hr D' Y hG K.a₀v (Data.averages hr Û) (SupportField.restrict Y Û) :=
    hÛ.restrict_averages_of_Ω_subset hΩ hfit.two_mul_L_le hfit'.two_mul_L_le
      (W.hasCollar hfit.two_le_R₂_mul) hcol hYW
  have hnear : ∀ l (hl : l ≤ C.k), l ≠ i → ∀ b ∈ D'.layerBonds l hl, ∀ y ∈ bondEnds b,
      (C.cells l hl).centre y ∈ siteNbhd Yᶜ (4 * C.L ^ eMc * C.L ^ i) :=
    fun l hl hli b hb y hy ↦
      centre_mem_siteNbhd_of_mem_layerBonds_minimalSeq (by omega) hM₁ hli hb hy
  refine
    { isAxialMinimiserDefined := (isAxialMinimiserDefined_iff_isRegularData H).2 hreg
      isCritical := hcrit
      isCritical_restrict := hcrit₁
      isAxialGaugeOn := H.isAxialGaugeOn_axialMinimiser 𝔱 hreg
      isAxialGaugeOn_restrict := hax'
      isRegularData := hreg₁
      exists_eqOnLayers_expMul := ⟨B', hEq, hBtop, hBlow⟩
      mem_siteNbhd := hnear
      plaqDev_le := fun x μ ρ hx ↦ ?_ }
  -- `lem:two-minimisers`(ii), with `S₂` the bonds of the lower layers
  have hxY : plaqCorners x μ ρ ⊆ Y := hx.trans (cubeSupport_one_subset_four C i hi c)
  have hUeq : ((C.L : ℝ) ^ i) ^ 2 * (plaqDev ((SupportField.restrict Y Û).extend
      (Data.averages hr Û).background) (x, μ, ρ) : ℝ) =
        ((C.L : ℝ) ^ i) ^ 2 * plaqDev Û (x, μ, ρ) := by
    rw [Data.background_averages, SupportField.extend_restrict]
  have hp : ((C.L : ℝ) ^ i) ^ 2 * plaqDev Û (x, μ, ρ) ≤ α := by
    refine (mul_le_mul_of_nonneg_left (hα x μ ρ hxY) (by positivity)).trans_eq ?_
    rw [mul_comm, ← pow_mul, mul_comm i 2, pow_mul, C.mul_spacing_zero_div_sq_mul_pow]
  have h₂ := h W' hfit' le_rfl le_rfl hcrit₁ hcrit
    (hreg₁.mono hsm.le_εStar) B' (fun l ↦ {_b | l ≠ i}) ν (2 * (Cs * α + ν)) hν (by positivity)
    hEq (fun l hl b hb hli ↦ ?_) (fun l hl b hb hli ↦ hBlow l hl hli b hb)
    (by linarith [hsm.le_aCirc]) i x μ ρ (2 * ((C.M₂ : ℝ) * C.R i)) hxY (fun z hz ↦ ?_)
    (hUeq.trans_le (hp.trans hsm.le_twoMinimisersThreshold))
    (fun z hz l hl b hb hli y hy ↦ by
      simpa using CubeSystem.mul_le_siteDist_of_mem_siteNbhd_cubeSupport hi hΩ' hR hM₂ (s := 2) rfl
        (subset_siteNbhd _ _ (hx hz)) (hnear l hl hli b hb y hy))
  · refine h₂.trans_eq ?_
    refine congrArg₂ (· + ·) hUeq ?_
    rw [show Q.δ₂ / 2 * (2 * ((C.M₂ : ℝ) * C.R i)) = Q.δ₂ * (C.M₂ * C.R i) by ring]
    ring
  · obtain rfl : l = i := not_not.1 hli
    by_cases hbY : b ∈ C.bondsWithin l hl Y
    · rw [hBtop b hbY]
      exact hB b hbY
    · simpa [hBoff b hbY] using hν
  · exact (D'.toDomSeq.mem_iff z i).1 (D'.mem_toDomSeq_Ω.2
      (cubeSupport_subset_cubeSeq_Ω C hM₁ hM₂ (l := 1) (by omega) (hx hz)))

end MinimiserConstants

end WilsonLoop

end CoreLean
