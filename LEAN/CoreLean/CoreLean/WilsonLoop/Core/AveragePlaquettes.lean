module

public import CoreLean.WilsonLoop.Core.AverageDomain

/-!
# The plaquettes of the averages of a regular field, and the domain of the averages read

This file proves `prop:regular-averages` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) for the average `CoreLean.WilsonLoop.blockAverage`
(the ball average of `def:average`): (i), `eq:averaged-plaquette`, for one step, and (ii), the
bound uniform in the number of orders, for the iterated averages of a fine field on a union of
cells.  It deduces that the regular fields lie in the domain `layerAvgDomain` of the averages
which the constraints of the layers read (the remark after `def:average`, with
`lem:average-domain`(i)), under a smallness condition independent of the scale; for the problem
of a cube this is the hypothesis `hO` of `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`.

## Main definitions

* `CoreLean.WilsonLoop.regAvgConst`: the constant `c_*` of `prop:regular-averages`(i).
* `CoreLean.WilsonLoop.regAvgSmallConstMin`: the constant `min {2 c₂, b}` of the smallness
  conditions at small plaquettes.
* `CoreLean.WilsonLoop.regAvgSmallConst`: the constant `c₂ = min {α_M, c_*/2, 1/(4C₀)}` of
  `prop:regular-averages`, with `α_M = r_G/(8√N L²)` and `C₀ = 2²⁷ N`.

## Main results

* `CoreLean.WilsonLoop.regAvgConst_spec_mean`: the middle bound of `eq:averaged-plaquette` for
  the chart average, with the constant `regAvgConst`.
* `CoreLean.WilsonLoop.plaq_blockAverage_eq_plaqAvg`: the averaged plaquette is upstream's chart
  average `plaqAvg` when the fine plaquettes in its box are small.
* `CoreLean.WilsonLoop.plaqDev_blockAverage_le`, `CoreLean.WilsonLoop.plaqDev_blockAverage_le_mean`:
  `prop:regular-averages`(i) for `blockAverage`, the outer and the middle bound of
  `eq:averaged-plaquette`.
* `CoreLean.WilsonLoop.Scales.plaqCornerSites_subset_of_plaqIn_boxR`,
  `CoreLean.WilsonLoop.Scales.hs_plaq_cast_le_of_plaqIn_boxR`: the plaquettes of `T^{(i)}` in the
  box of a plaquette of `T^{(i+1)}` whose corners are centres in a union `W` of cells have their
  corners in `W`, and so inherit a bound on the plaquettes with corners in `W`.
* `CoreLean.WilsonLoop.Scales.plaqCornerSites_zero_cast`: the corners of a plaquette of `T^{(0)}`
  are those of the plaquette of the fine lattice.
* `CoreLean.WilsonLoop.plaqDev_fieldAverage_succ_le`,
  `CoreLean.WilsonLoop.plaqDev_fieldAverage_succ_le_mean`: (i) on `T^{(i)}`, the outer and the
  middle bound, for the plaquettes of `M^{i+1}(V)` with corners in a union of cells.
* `CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_cells`,
  `CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_of_cells`: `prop:regular-averages`(ii):
  if the plaquettes of `V` with corners in a union `W` of cells of `T^{(j)}` are at most
  `α (a₀/a_n)²`, `α ≤ c₂`, `n ≤ j`, then those of `M^n(V)` with corners in `W` are at most
  `α + 2C₀α² ≤ 2α`; `CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_of_le`: the bound `2α`
  for `M^l(V)` at every order `l ≤ n`.
* `CoreLean.WilsonLoop.Scales.plaqBoundHS_fieldAverage_blockPair_of_cells`: (ii) near a bond `c`
  of `T^{(n+1)}`, from the bound on the plaquettes in the blocks of order `n + 1` of `c`;
  `CoreLean.WilsonLoop.DomainSeq.plaqBoundHS_fieldAverage_blockPair`: (ii) near a bond `c` of
  `T^{(n+1)}` with an end in `Ω_{n+1}`, for a sequence with `2L ≤ RM`: if the plaquettes of `V`
  with corners in `Ω_n` are at most `α (a₀/a_n)²`, `α ≤ c₂`, those of `M^n(V)` with corners in the
  two blocks of `c` are at most `2α` (the proof of `prop:unit-linearising`(iv), the step).
* `CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le_of_cells`: a fine field whose plaquettes
  on a union `W` of cells of `T^{(J)}` are at most `a (a₀/a_{J-1})²`, `a ≤ c₂`, lies in the domain
  `fineAvgDomainOn W J` of the averages read on `W` (`lem:average-domain`(i) with (ii)).
* `CoreLean.WilsonLoop.DomainSeq.mem_layerAvgDomain_of_plaqDev_le`: a field whose plaquettes in
  `W ∩ Ω_j` are at most `a (a₀/a_j)²`, `a ≤ c₂`, lies in `layerAvgDomain D X`, for a sequence with
  `2L ≤ RM`, if `W` contains the blocks of the bonds of the layers with both ends in `X`;
  `CoreLean.WilsonLoop.DomainSeq.mem_layerAvgDomain_univ_of_plaqDev_le`: for a support `W` and all
  bonds of the layers.
* `CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain`: a field of
  `𝔘_W(a)`, `a ≤ c₂`, continued by any background, lies in `layerAvgDomain D W`, for a sequence
  with `2L ≤ RM` and a set `W` which contains the blocks of the bonds of the layers it reads (a
  support of `def:support`, the torus, the support of a cube);
  `CoreLean.WilsonLoop.extend_mem_layerAvgDomain` is the case of a union of cells of `T^{(j)}`
  with no domain above the order `j`.
* `CoreLean.WilsonLoop.cubeConstraintSet_subset_avgDomainOn`: `hO` for the problem of a cube,
  for `a^v_0 ≤ c₂`, uniformly in `j`; with it
  `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal_of_small` (`Core/MinimalOrbit.lean`) identifies
  the plaquette test with the `f_□` of the Core with no hypothesis on the domain.

## Implementation notes

* **The bridge to `CoreLean`.**  `CoreLean.BlockPaths.regular_averages_i_G` proves
  `prop:regular-averages`(i) for the *chart* average `CoreLean.RegularAverages.avgB` with the
  family `𝐆` of `def:block-paths`, in the Hilbert–Schmidt norm, for any closed `G ≤ U(N)`, with an
  unspecified positive constant depending on `G` only, named here `regAvgConst`; it plays the
  role of the Core's `c_*` (`= r_G/(2¹⁴√N)` in the Core's proof), but is not that value.
  Both bounds of `eq:averaged-plaquette` are carried: the middle one, by the mean of the fine
  plaquettes of the translates of the plaquette (the first conjunct of `regular_averages_i_G`,
  `regAvgConst_spec_mean`), and the outer one `L²α + C₀L⁴α²` (`regAvgConst_spec`).  When
  `√N · 4L² α ≤ r_G` the loops of the four bonds of the plaquette lie in the ball
  (`lem:average-domain`(i)), so that `blockAverage` agrees with the chart average there
  (`CoreLean.Config.blockAverage_eq_avgG_chart`).
* **(ii) is proved here, not taken from `CoreLean.BlockPaths.regular_averages_ii_G`.**  That
  theorem iterates the chart average on a family of lattices in its own coordinates (`img`,
  `InR`, `PlaqR`), with the averages of the levels as hypotheses; the bridge to `fieldAverage` on
  the cells of `Scales` would be longer than the induction of the Core's proof, which is
  `plaqDev_fieldAverage_le_of_le_pow` on top of the step (i).
* **(ii) for fields of the fine lattice.**  The Core states (ii) for a field on any `T^{(i)}`;
  `CoreLean.WilsonLoop.fieldAverage` averages fields of the fine lattice, and (ii) is proved for
  `i = 0`, which is the case the domain of the averages needs.
* **The blocks of a bond of a layer** lie in `Ω_{i-1}` when `RM ≥ 2L` (`lem:layer-bonds`(ii),
  `CoreLean.WilsonLoop.DomainSeq.bondCells_subset_Ω_pred`).  For the minimal sequences of a
  cube, `R = 27` and the Core's `M_c ≥ L`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths BlockPaths BlockHolonomies AverageHolo RegularAverages

/-- The image of the neighbour `y + e_μ` of a coarse site is the image of `y` moved by `L`
fine steps in the direction `μ`. -/
theorem scaleSite_add_unit [NeZero n] (L : ℕ) [NeZero (L * n)] (y : Site n) (μ : Fin 4) :
    scaleSite L (y + unit n μ) = ofs (scaleSite L y) (Pi.single μ (L : ℤ)) := by
  rw [scaleSite_add, scaleSite_unit, ofs_single, natCast_zsmul]

section Constant

variable (G) [CompactSpace G.carrier] [NeZero N]

/-- A constant in the role of `c_*` of `prop:regular-averages`(i), for the family of paths of
`def:block-paths`: the unspecified positive witness of `CoreLean.BlockPaths.regular_averages_i_G`,
which depends on `G` only.  The bound `eq:averaged-plaquette` holds when the plaquettes of the
fine field in the four blocks are at most `α` with `α L² ≤ regAvgConst G`.  The Core's proof
takes `c_* = r_G/(2¹⁴√N)`; this constant is not that value. -/
def regAvgConst : ℝ :=
  (regular_averages_i_G G G.isClosed_mats (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))).choose

theorem regAvgConst_pos : 0 < regAvgConst G :=
  (regular_averages_i_G G G.isClosed_mats (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))).choose_spec.1

/-- `prop:regular-averages`(i) with the constant `regAvgConst G`
(`CoreLean.BlockPaths.regular_averages_i_G`). -/
theorem regAvgConst_spec {m : ℕ} [NeZero m] (U : Config N m) (hU : LatticeKappa.IsGField G U)
    (h : ℕ) (hm : 4 * h + 4 ≤ m) (y₀ : Site m) {μ ν : Fin 4} (hμν : μ ≠ ν) {α : ℝ} (hα : 0 ≤ α)
    (hc : α * ((2 * h + 1 : ℕ) : ℝ) ^ 2 ≤ regAvgConst G)
    (hP : ∀ μ' ν' z, PlaqIn (boxR y₀ (loD h) (hiD h μ ν)) μ' ν' z →
      hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α) :
    hs (((plaqAvg G U y₀ μ ν (2 * h + 1) (offP h) (ordG h) : GLN) : Mat) - 1) ≤
      ((2 * h + 1 : ℕ) : ℝ) ^ 2 * α + 2 ^ 27 * N * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * α ^ 2 := by
  have H := (regular_averages_i_G G G.isClosed_mats
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))).choose_spec.2 U hU h hm y₀ μ ν hμν α hα hc hP
  linarith [H.1, H.2]

/-- `prop:regular-averages`(i), the middle bound of `eq:averaged-plaquette`, with the constant
`regAvgConst G` (the first conjunct of `CoreLean.BlockPaths.regular_averages_i_G`): the averaged
plaquette is at most `L⁻⁴` times the sum of the fine plaquettes of the translates `p'_x`,
`x ∈ B(y₀)`, of the plaquette, plus `2²⁷ N L⁴ α²`. -/
theorem regAvgConst_spec_mean {m : ℕ} [NeZero m] (U : Config N m)
    (hU : LatticeKappa.IsGField G U) (h : ℕ) (hm : 4 * h + 4 ≤ m) (y₀ : Site m) {μ ν : Fin 4}
    (hμν : μ ≠ ν) {α : ℝ} (hα : 0 ≤ α) (hc : α * ((2 * h + 1 : ℕ) : ℝ) ^ 2 ≤ regAvgConst G)
    (hP : ∀ μ' ν' z, PlaqIn (boxR y₀ (loD h) (hiD h μ ν)) μ' ν' z →
      hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α) :
    hs (((plaqAvg G U y₀ μ ν (2 * h + 1) (offP h) (ordG h) : GLN) : Mat) - 1) ≤
      (((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ * ∑ x : Pts h, ∑ i ∈ Finset.range (2 * h + 1),
        ∑ j ∈ Finset.range (2 * h + 1),
          hs (((plaq U μ ν (ofs y₀ (offP h x) + i • unit m μ + j • unit m ν) : GLN) : Mat) - 1) +
        2 ^ 27 * N * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * α ^ 2 :=
  ((regular_averages_i_G G G.isClosed_mats
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))).choose_spec.2 U hU h hm y₀ μ ν hμν α hα hc hP).1

end Constant

/-! ### One step -/

section Step

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- At a bond whose two blocks lie in a set on which the plaquettes of the fine field are at most
`α`, with `√N · 4L² α ≤ r_G`, the average is the chart average of `CoreLean.RegularAverages`
for the family `𝐆` of `def:block-paths` (`lem:average-domain`(i), and
`CoreLean.Config.blockAverage_eq_avgG_chart`). -/
theorem blockAverage_eq_avgB {h : ℕ} [NeZero n] [NeZero ((2 * h + 1) * n)]
    (X : GField G ((2 * h + 1) * n)) {R : Set (Site ((2 * h + 1) * n))} {α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.sqrt N * (4 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * α) ≤ r)
    (hP : ∀ μ' ν' z, PlaqIn R μ' ν' z → hs (((plaq X.toConfig μ' ν' z : GLN) : Mat) - 1) ≤ α)
    (κ : Fin 4) (y : Site n)
    (hR : RegB (scaleSite (2 * h + 1) y) h ∪
      RegB (ofs (scaleSite (2 * h + 1) y) (Pi.single κ ((2 * h + 1 : ℕ) : ℤ))) h ⊆ R) :
    ((blockAverage G hr (2 * h + 1) X κ y : G.carrier) : GLN) =
      avgB G X.toConfig (scaleSite (2 * h + 1) y) κ (2 * h + 1) (offP h) (ordG h) := by
  have hh : (2 * h + 1) / 2 = h := by omega
  have hX := X.isGField_toConfig
  have hloops := X.avgLoopsAt_of_plaqBoundHS ⟨h, rfl⟩ hα hsmall κ y
    (by rw [hh]; exact fun μ' ν' z hz ↦ hP μ' ν' z (hz.mono hR))
  rw [coe_blockAverage_apply, Config.blockAverage_eq_avgG_chart hr _ hX κ y hloops, hh]
  rfl

/-- **The averaged plaquette is the chart average of upstream** (`CoreLean.RegularAverages`): for
`L = 2h + 1`, if the plaquettes of a gauge field `X` of the fine lattice with corners in the box
`Δ(p')` of the plaquette `p' = p_{μν}(y)`, `μ ≠ ν`, of the coarse lattice are at most `α` in the
Hilbert–Schmidt norm, with `√N · 4L² α ≤ r_G`, then the holonomy of `M(X)` around `p'` is
`CoreLean.RegularAverages.plaqAvg` for the family `𝐆` of `def:block-paths`
(`blockAverage_eq_avgB` on the four bonds of `p'`). -/
theorem plaq_blockAverage_eq_plaqAvg {h : ℕ} [NeZero n] [NeZero ((2 * h + 1) * n)]
    (X : GField G ((2 * h + 1) * n)) {α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.sqrt N * (4 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * α) ≤ r) (y : Site n) {μ ν : Fin 4}
    (hμν : μ ≠ ν)
    (hP : ∀ μ' ν' z, PlaqIn (boxR (scaleSite (2 * h + 1) y) (loD h) (hiD h μ ν)) μ' ν' z →
      hs (((plaq X.toConfig μ' ν' z : GLN) : Mat) - 1) ≤ α) :
    plaq (blockAverage G hr (2 * h + 1) X).toConfig μ ν y =
      plaqAvg G X.toConfig (scaleSite (2 * h + 1) y) μ ν (2 * h + 1) (offP h) (ordG h) := by
  set y₀ := scaleSite (2 * h + 1) y with hy₀
  have hbox : ∀ c, IsCorner (2 * h + 1) μ ν c →
      RegB (ofs y₀ c) h ⊆ boxR y₀ (loD h) (hiD h μ ν) := by
    intro c hc z hz
    obtain ⟨v, hv, rfl⟩ := hz
    rw [boxD_eq_blocks rfl y₀ hμν]
    exact ⟨c, hc, v, hv, rfl⟩
  set sμ : Fin 4 → ℤ := Pi.single μ ((2 * h + 1 : ℕ) : ℤ)
  set sν : Fin 4 → ℤ := Pi.single ν ((2 * h + 1 : ℕ) : ℤ)
  have c0 : IsCorner (2 * h + 1) μ ν 0 := ⟨Or.inl rfl, Or.inl rfl, fun _ _ _ ↦ rfl⟩
  have cμ : IsCorner (2 * h + 1) μ ν sμ :=
    ⟨Or.inr (by simp [sμ]), Or.inl (by simp [sμ, Pi.single_eq_of_ne hμν.symm]),
      fun σ h1 _ ↦ by simp [sμ, Pi.single_eq_of_ne h1]⟩
  have cν : IsCorner (2 * h + 1) μ ν sν :=
    ⟨Or.inl (by simp [sν, Pi.single_eq_of_ne hμν]), Or.inr (by simp [sν]),
      fun σ _ h2 ↦ by simp [sν, Pi.single_eq_of_ne h2]⟩
  have cμν : IsCorner (2 * h + 1) μ ν (sμ + sν) :=
    ⟨Or.inr (by simp [sμ, sν, Pi.single_eq_of_ne hμν]),
      Or.inr (by simp [sμ, sν, Pi.single_eq_of_ne hμν.symm]),
      fun σ h1 h2 ↦ by simp [sμ, sν, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]⟩
  have h0 : RegB y₀ h ⊆ boxR y₀ (loD h) (hiD h μ ν) := by
    simpa only [ofs_zero] using hbox 0 c0
  have e1 := blockAverage_eq_avgB hr X hα hsmall hP μ y (Set.union_subset h0 (hbox _ cμ))
  have e2 := blockAverage_eq_avgB hr X hα hsmall hP ν (y + unit n μ) (by
    rw [scaleSite_add_unit, ofs_ofs]
    exact Set.union_subset (hbox _ cμ) (hbox _ cμν))
  have e3 := blockAverage_eq_avgB hr X hα hsmall hP μ (y + unit n ν) (by
    rw [scaleSite_add_unit, ofs_ofs]
    exact Set.union_subset (hbox _ cν) (hbox _ (add_comm sμ sν ▸ cμν)))
  have e4 := blockAverage_eq_avgB hr X hα hsmall hP ν y (Set.union_subset h0 (hbox _ cν))
  rw [scaleSite_add_unit] at e2 e3
  rw [plaq_eq, plaqAvg]
  exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·) (congr_arg₂ (· * ·) e1 e2)
    (congrArg _ e3)) (congrArg _ e4)

/-- **`prop:regular-averages`(i) for the average `blockAverage`** (Core,
`eq:averaged-plaquette`, its outer bound): for an odd `L`, if the plaquettes of a gauge field `X`
of the fine lattice with corners in the box `Δ(p')` of the plaquette `p' = p_{μν}(y)` of the
coarse lattice (the union of the blocks of its four corners) are at most `α` in the
Hilbert–Schmidt norm, with `α L² ≤ c_*` (`c_* = regAvgConst G`) and `√N · 4L² α ≤ r_G`, then
`|M(X)(∂p') - 1| ≤ L² α + 2²⁷ N L⁴ α²`.  The middle bound is `plaqDev_blockAverage_le_mean`. -/
theorem plaqDev_blockAverage_le [NeZero N] {L : ℕ} [NeZero n] [NeZero (L * n)] (hL : Odd L)
    (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) {α : ℝ} (hα : 0 ≤ α)
    (hc : α * (L : ℝ) ^ 2 ≤ regAvgConst G)
    (hsmall : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r) (y : Site n) (μ ν : Fin 4)
    (hP : ∀ μ' ν' z, PlaqIn (boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) μ' ν' z →
      hs (((plaq X.toConfig μ' ν' z : GLN) : Mat) - 1) ≤ α) :
    (plaqDev (blockAverage G hr L X) (y, μ, ν) : ℝ) ≤
      (L : ℝ) ^ 2 * α + 2 ^ 27 * N * (L : ℝ) ^ 4 * α ^ 2 := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  rw [hh] at hP
  rcases eq_or_ne μ ν with rfl | hμν
  · simp only [coe_plaqDev, plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    positivity
  rw [coe_plaqDev, plaq_blockAverage_eq_plaqAvg hr X hα hsmall y hμν hP]
  exact regAvgConst_spec G X.toConfig X.isGField_toConfig h (by omega) _ hμν hα hc hP

/-- **`prop:regular-averages`(i) for the average `blockAverage`, the middle bound** (Core,
`eq:averaged-plaquette`): under the hypotheses of `plaqDev_blockAverage_le`,
`|M(X)(∂p') - 1| ≤ L⁻⁴ Σ_{x ∈ B(Ly)} Σ_{p ⊂ p'_x} |X(∂p) - 1| + 2²⁷ N L⁴ α²`, where `p'_x` is the
translate of `p'` (read on the fine lattice) by `x - Ly`, the union of the `L²` fine plaquettes
`p_{μν}(x + a e_μ + b e_ν)`, `0 ≤ a, b < L`, and the sum is over the `L⁴` points `x` of the block
of `Ly` (`CoreLean.BlockPaths.Pts`, `CoreLean.BlockPaths.offP`). -/
theorem plaqDev_blockAverage_le_mean [NeZero N] {L : ℕ} [NeZero n] [NeZero (L * n)] (hL : Odd L)
    (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) {α : ℝ} (hα : 0 ≤ α)
    (hc : α * (L : ℝ) ^ 2 ≤ regAvgConst G)
    (hsmall : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r) (y : Site n) (μ ν : Fin 4)
    (hP : ∀ μ' ν' z, PlaqIn (boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) μ' ν' z →
      hs (((plaq X.toConfig μ' ν' z : GLN) : Mat) - 1) ≤ α) :
    (plaqDev (blockAverage G hr L X) (y, μ, ν) : ℝ) ≤
      ((L : ℝ) ^ 4)⁻¹ * ∑ x : Pts (L / 2), ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
        (plaqDev X (ofs (scaleSite L y) (offP (L / 2) x) + a • unit _ μ + b • unit _ ν, μ, ν) :
          ℝ) +
        2 ^ 27 * N * (L : ℝ) ^ 4 * α ^ 2 := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  rw [hh] at hP ⊢
  rcases eq_or_ne μ ν with rfl | hμν
  · simp only [coe_plaqDev, plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    positivity
  rw [coe_plaqDev, plaq_blockAverage_eq_plaqAvg hr X hα hsmall y hμν hP]
  exact regAvgConst_spec_mean G X.toConfig X.isGField_toConfig h (by omega) _ hμν hα hc hP

omit [CompactSpace G.carrier] in
/-- The box `Δ(p')` of the plaquette `p' = p_{μν}(y)` of the coarse lattice lies in the blocks
of its two bonds in the direction `μ`, from `y` and from `y + e_ν`
(`CoreLean.RegularAverages.boxD_eq_blocks`). -/
theorem mem_blocks_of_mem_boxR {L : ℕ} (hL : Odd L) [NeZero n] [NeZero (L * n)] {y : Site n}
    {μ ν : Fin 4} (hμν : μ ≠ ν) {z : Site (L * n)}
    (hz : z ∈ boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) :
    z ∈ RegB (scaleSite L y) (L / 2) ∪
        RegB (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (L / 2) ∨
      z ∈ RegB (scaleSite L (y + unit n ν)) (L / 2) ∪
        RegB (ofs (scaleSite L (y + unit n ν)) (Pi.single μ (L : ℤ))) (L / 2) := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  rw [hh] at hz ⊢
  rw [boxD_eq_blocks rfl _ hμν] at hz
  obtain ⟨c, ⟨hcμ, hcν, hc0⟩, v, hv, rfl⟩ := hz
  have key : ∀ a b : ℤ, c μ = a → c ν = b → c = Pi.single μ a + Pi.single ν b := by
    intro a b ha hb
    funext σ
    by_cases h1 : σ = μ
    · subst h1
      simp [ha, Pi.single_eq_of_ne hμν]
    by_cases h2 : σ = ν
    · subst h2
      simp [hb, Pi.single_eq_of_ne (Ne.symm hμν)]
    · simp [hc0 σ h1 h2, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  rw [scaleSite_add_unit, ofs_ofs]
  rcases hcμ with h1 | h1 <;> rcases hcν with h2 | h2 <;> rw [key _ _ h1 h2]
  · exact Or.inl (Or.inl ⟨v, hv, by simp⟩)
  · exact Or.inr (Or.inl ⟨v, hv, by simp [ofs_ofs]⟩)
  · exact Or.inl (Or.inr ⟨v, hv, by simp [ofs_ofs]⟩)
  · exact Or.inr (Or.inr ⟨v, hv, by rw [add_comm (Pi.single μ _)]; simp only [ofs_ofs]⟩)

end Step

/-! ### The iteration over the orders -/

section Orders

variable [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

omit [CompactSpace G.carrier] in
/-- If both bonds `(μ, y)` and `(μ, y + e_ν)` of a plaquette of `T^{(i+1)}`, `i + 1 ≤ j`, have
their ends as centres in a union `W` of cells of `T^{(j)}`, then every site of `T^{(i)}` in the
box of the plaquette is a centre in `W`. -/
theorem Scales.centre_mem_of_mem_boxR {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j) {y : Site (S.cellNum (i + 1))}
    {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hc : DomainSeq.plaqCornerSites (i + 1) (by omega) (y, μ, ν) ⊆ W)
    {z : Site (S.L * S.cellNum (i + 1))}
    (hz : z ∈ boxR (scaleSite S.L y) (loD (S.L / 2)) (hiD (S.L / 2) μ ν)) :
    (S.cells i (by omega)).centre (fun σ ↦ ((z σ).val : ZMod (S.cellNum i))) ∈ W := by
  have hn := S.two_mul_L_add_two_le (by omega : i + 1 ≤ S.k)
  simp only [DomainSeq.plaqCornerSites, Finset.insert_subset_iff,
    Finset.singleton_subset_iff] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  rcases mem_blocks_of_mem_boxR S.odd_L hμν hz with hz | hz
  · exact S.centre_natCast_val_mem hj hW hij h1 h2 (blockPair_of_mem_regB S.odd_L hn hz)
  · refine S.centre_natCast_val_mem hj hW hij h3 ?_ (blockPair_of_mem_regB S.odd_L hn hz)
    convert h4 using 2
    exact add_right_comm _ _ _

/-- The plaquettes of `T^{(i)}` in the box of a plaquette `p'` of `T^{(i+1)}`, `i + 1 ≤ j`, read on
`T^{(i)}`, have their corners as centres in a union `W` of cells of `T^{(j)}` if those of `p'`
are. -/
theorem Scales.plaqCornerSites_subset_of_plaqIn_boxR {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j)
    {y : Site (S.cellNum (i + 1))} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hp : DomainSeq.plaqCornerSites (i + 1) (by omega) (y, μ, ν) ⊆ W) {μ' ν' : Fin 4}
    {z : Site (S.L * S.cellNum (i + 1))}
    (hz : PlaqIn (boxR (scaleSite S.L y) (loD (S.L / 2)) (hiD (S.L / 2) μ ν)) μ' ν' z) :
    DomainSeq.plaqCornerSites i (by omega) ((fun σ ↦ ((z σ).val : ZMod (S.cellNum i))), μ', ν') ⊆
      W := by
  have h2 : S.L * S.cellNum (i + 1) = S.cellNum i := S.L_mul_cellNum_succ (by omega)
  have hc' : ∀ w, w ∈ boxR (scaleSite S.L y) (loD (S.L / 2)) (hiD (S.L / 2) μ ν) →
      (S.cells i (by omega)).centre (fun σ ↦ ((w σ).val : ZMod (S.cellNum i))) ∈ W :=
    fun w hw ↦ S.centre_mem_of_mem_boxR hj hW hij hμν hp hw
  obtain ⟨h1, h2', h3, h4⟩ := hz
  intro w hw
  simp only [DomainSeq.plaqCornerSites, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact hc' z h1
  · convert hc' _ h2' using 2
    exact congrArg _ (natCast_val_add_unit h2 z μ').symm
  · convert hc' _ h3 using 2
    exact congrArg _ (natCast_val_add_unit h2 z ν').symm
  · convert hc' _ h4 using 2
    refine congrArg _ ?_
    rw [natCast_val_add_unit h2, natCast_val_add_unit h2]
    rfl

omit [CompactSpace G.carrier] in
/-- If the plaquettes of a field `V` of `T^{(i)}` whose corners are centres in a union `W` of cells
of `T^{(j)}`, `i + 1 ≤ j`, are at most `α`, so are those of `V`, read on the refinement of
`T^{(i+1)}`, in the box of a plaquette of `T^{(i+1)}` whose corners are centres in `W`: the
hypothesis of `plaqDev_blockAverage_le` for the average `M^{i+1} = M ∘ M^i`. -/
theorem Scales.hs_plaq_cast_le_of_plaqIn_boxR {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j)
    {V : GField G (S.cellNum i)} {α : ℝ}
    (hP : ∀ p : Site (S.cellNum i) × Fin 4 × Fin 4,
      DomainSeq.plaqCornerSites i (by omega) p ⊆ W → (plaqDev V p : ℝ) ≤ α)
    {y : Site (S.cellNum (i + 1))} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hp : DomainSeq.plaqCornerSites (i + 1) (by omega) (y, μ, ν) ⊆ W) (μ' ν' : Fin 4)
    (z : Site (S.L * S.cellNum (i + 1)))
    (hz : PlaqIn (boxR (scaleSite S.L y) (loD (S.L / 2)) (hiD (S.L / 2) μ ν)) μ' ν' z) :
    hs (((plaq (V.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig μ' ν' z : GLN) : Mat) -
      1) ≤ α := by
  change (plaqDev _ (z, μ', ν') : ℝ) ≤ α
  rw [plaqDev_cast]
  exact hP _ (S.plaqCornerSites_subset_of_plaqIn_boxR hj hW hij hμν hp hz)

/-- **The corners of a plaquette of `T^{(0)}`**, as sites of the fine torus: the corners of
`p_{μν}(x)` for the point of `T^{(0)}` with the coordinates of the fine site `x`. -/
theorem Scales.plaqCornerSites_zero_cast (hj : 0 ≤ S.k) (x : Site S.size)
    (μ ν : Fin 4) : DomainSeq.plaqCornerSites (S := S) 0 hj (x.cast S.cellNum_zero.symm, μ, ν) =
      plaqCorners x μ ν :=
  have h₁ := S.centre_cells_zero_cast_add_unit x
  congrArg₂ insert (S.centre_cells_zero_cast x) <| congrArg₂ insert (h₁ μ) <|
    congrArg₂ insert (h₁ ν) <| congrArg singleton <| by
      rw [← Site.cast_add_unit]
      exact S.centre_cells_zero_cast_add_unit (x + unit _ μ) ν

/-- **The order `0`**: if the plaquettes of a fine field with corners in `W` are at most `α`, so
are the plaquettes of `M⁰(V)` whose corners are centres in `W`. -/
theorem plaqDev_fieldAverage_zero_le {W : Finset (Site S.size)} {V : GField G S.size} {α : ℝ}
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W → (plaqDev V (x, ν, ρ) : ℝ) ≤ α)
    (p : Site (S.cellNum 0) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites 0 (Nat.zero_le _) p ⊆ W) :
    (plaqDev (fieldAverage S hr 0 (Nat.zero_le _) V) p : ℝ) ≤ α := by
  have h0 : S.cellNum 0 = S.size := S.cellNum_zero
  change (plaqDev (V.cast h0.symm) p : ℝ) ≤ α
  rw [plaqDev_cast h0.symm]
  refine hV _ _ _ fun z hz ↦ ?_
  simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton] at hz
  have hp' := fun z (hz : z ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le _) p) ↦ hp hz
  simp only [DomainSeq.plaqCornerSites, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, S.centre_cells_zero] at hp'
  rcases hz with rfl | rfl | rfl | rfl
  · exact hp'.1
  · convert hp'.2.1 using 1
    exact (natCast_val_add_unit h0 _ _).symm.trans (S.centre_cells_zero _).symm
  · convert hp'.2.2.1 using 1
    exact (natCast_val_add_unit h0 _ _).symm.trans (S.centre_cells_zero _).symm
  · convert hp'.2.2.2 using 1
    refine Eq.trans ?_ (S.centre_cells_zero _).symm
    exact ((natCast_val_add_unit h0 _ _).trans
      (congrArg (· + unit S.size _) (natCast_val_add_unit h0 _ _))).symm

variable [NeZero N]

/-- **The step from the order `i` to the order `i + 1`** (`prop:regular-averages`(i) on
`T^{(i)}`, the outer bound of `eq:averaged-plaquette` only): let `W` be a union of cells of
`T^{(j)}` and `i + 1 ≤ j`.  If the plaquettes of `M^i(V)` whose corners are centres in `W` are
at most `α ≥ 0`, with `α L² ≤ c_*` and `√N · 4L² α ≤ r_G`, then the plaquettes of `M^{i+1}(V)`
whose corners are centres in `W` are at most `L² α + C₀ L⁴ α²`, `C₀ = 2²⁷ N`. -/
theorem plaqDev_fieldAverage_succ_le {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j) {V : GField G S.size} {α : ℝ}
    (hα : 0 ≤ α) (hc : α * (S.L : ℝ) ^ 2 ≤ regAvgConst G)
    (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α) ≤ r)
    (hP : ∀ p : Site (S.cellNum i) × Fin 4 × Fin 4,
      DomainSeq.plaqCornerSites i (by omega) p ⊆ W →
        (plaqDev (fieldAverage S hr i (by omega) V) p : ℝ) ≤ α)
    (p : Site (S.cellNum (i + 1)) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites (i + 1) (by omega) p ⊆ W) :
    (plaqDev (fieldAverage S hr (i + 1) (by omega) V) p : ℝ) ≤
      (S.L : ℝ) ^ 2 * α + 2 ^ 27 * N * (S.L : ℝ) ^ 4 * α ^ 2 := by
  obtain ⟨y, μ, ν⟩ := p
  rcases eq_or_ne μ ν with rfl | hμν
  · simp only [coe_plaqDev, plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    positivity
  rw [fieldAverage_succ]
  exact plaqDev_blockAverage_le hr S.odd_L (S.two_mul_L_add_two_le (by omega)) _ hα hc hsmall y μ
    ν (S.hs_plaq_cast_le_of_plaqIn_boxR hj hW hij hP hμν hp)

/-- **The step from the order `i` to the order `i + 1`, the middle bound**
(`prop:regular-averages`(i) on `T^{(i)}`, the middle bound of `eq:averaged-plaquette`): under the
hypotheses of `plaqDev_fieldAverage_succ_le`, the plaquette of `M^{i+1}(V)` at `p' = p_{μν}(y)`
is at most `L⁻⁴` times the sum of the plaquettes of `M^i(V)`, read on the refinement of
`T^{(i+1)}`, of the translates of `p'` (`plaqDev_blockAverage_le_mean`), plus `C₀ L⁴ α²`. -/
theorem plaqDev_fieldAverage_succ_le_mean {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j) {V : GField G S.size} {α : ℝ}
    (hα : 0 ≤ α) (hc : α * (S.L : ℝ) ^ 2 ≤ regAvgConst G)
    (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α) ≤ r)
    (hP : ∀ p : Site (S.cellNum i) × Fin 4 × Fin 4,
      DomainSeq.plaqCornerSites i (by omega) p ⊆ W →
        (plaqDev (fieldAverage S hr i (by omega) V) p : ℝ) ≤ α)
    (y : Site (S.cellNum (i + 1))) (μ ν : Fin 4)
    (hp : DomainSeq.plaqCornerSites (i + 1) (by omega) (y, μ, ν) ⊆ W) :
    (plaqDev (fieldAverage S hr (i + 1) (by omega) V) (y, μ, ν) : ℝ) ≤
      ((S.L : ℝ) ^ 4)⁻¹ * ∑ x : Pts (S.L / 2), ∑ a ∈ Finset.range S.L, ∑ b ∈ Finset.range S.L,
        (plaqDev ((fieldAverage S hr i (by omega) V).cast (S.L_mul_cellNum_succ (by omega)).symm)
          (ofs (scaleSite S.L y) (offP (S.L / 2) x) + a • unit _ μ + b • unit _ ν, μ, ν) : ℝ) +
        2 ^ 27 * N * (S.L : ℝ) ^ 4 * α ^ 2 := by
  rcases eq_or_ne μ ν with rfl | hμν
  · simp only [coe_plaqDev, plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    positivity
  rw [fieldAverage_succ]
  exact plaqDev_blockAverage_le_mean hr S.odd_L (S.two_mul_L_add_two_le (by omega)) _ hα hc
    hsmall y μ ν (S.hs_plaq_cast_le_of_plaqIn_boxR hj hW hij hP hμν hp)

end Orders

/-! ### `prop:regular-averages`(ii) -/

section Iterated

variable (G) [NeZero N]

/-- The constant `c₂` of `prop:regular-averages` (Core; `c₂ = min {α_M, c_*/2, 1/(4C₀)}` in the
proof), with `α_M = r_G/(8√N L²)` of `lem:average-domain` (`avgDomainConst`), the constant
`c_* = regAvgConst G` of
`prop:regular-averages`(i), and `C₀ = 2²⁷ N`.  It depends on `L`, `G` and `r_G` only. -/
def regAvgSmallConst [CompactSpace G.carrier] (r : ℝ) (L : ℕ) : ℝ :=
  min (avgDomainConst N r L) (min (regAvgConst G / 2) (1 / (4 * (2 ^ 27 * N))))

variable [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- The constant `c₂` of `prop:regular-averages` is positive. -/
theorem regAvgSmallConst_pos (hr : 0 < r) (hL : 0 < L) : 0 < regAvgSmallConst G r L := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  exact lt_min (avgDomainConst_pos hr hL) (lt_min (half_pos (regAvgConst_pos G)) (by positivity))

/-- `2 c₂ > 0`: the smallness `α = 2 c₂` of the steps with small data at which the averages and
the mean transports of the axial gauge are defined (`Core/StepDataBridge.lean`). -/
theorem two_mul_regAvgSmallConst_pos (hr : 0 < r) (hL : 0 < L) :
    0 < 2 * regAvgSmallConst G r L :=
  mul_pos two_pos (regAvgSmallConst_pos G hr hL)

/-- `c₂ ≤ α_M`, the constant of `lem:average-domain`. -/
theorem regAvgSmallConst_le_avgDomainConst : regAvgSmallConst G r L ≤ avgDomainConst N r L :=
  min_le_left _ _

/-- `c₂ ≤ α_M`: `√N · 8L² c₂ ≤ r_G`. -/
theorem sqrt_mul_regAvgSmallConst_le (hL : 0 < L) :
    Real.sqrt N * (8 * (L : ℝ) ^ 2 * regAvgSmallConst G r L) ≤ r :=
  sqrt_mul_eight_mul_le_of_le_avgDomainConst hL (regAvgSmallConst_le_avgDomainConst G)

variable {G} in
/-- `a ≤ c₂` puts the loops at plaquettes of at most `2a` in the ball of radius `r_G`:
`√N · 4L² (2a) ≤ r_G`, the condition of `lem:average-domain`(i) at the plaquettes of the averages
of `prop:regular-averages`(ii). -/
theorem sqrt_mul_two_mul_le_of_le_regAvgSmallConst (hL : 0 < L) {a : ℝ}
    (ha : a ≤ regAvgSmallConst G r L) : Real.sqrt N * (4 * (L : ℝ) ^ 2 * (2 * a)) ≤ r :=
  calc Real.sqrt N * (4 * (L : ℝ) ^ 2 * (2 * a)) = Real.sqrt N * (8 * (L : ℝ) ^ 2 * a) := by ring
    _ ≤ Real.sqrt N * (8 * (L : ℝ) ^ 2 * regAvgSmallConst G r L) := by gcongr
    _ ≤ r := sqrt_mul_regAvgSmallConst_le G hL

/-- `c₂ ≤ c_*/2`. -/
theorem two_mul_regAvgSmallConst_le : 2 * regAvgSmallConst G r L ≤ regAvgConst G := by
  have h : regAvgSmallConst G r L ≤ regAvgConst G / 2 := by
    unfold regAvgSmallConst
    exact (min_le_right _ _).trans (min_le_left _ _)
  linarith

/-- `c₂ ≤ 1/(4C₀)`. -/
theorem mul_regAvgSmallConst_le_one : 4 * (2 ^ 27 * N) * regAvgSmallConst G r L ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h : regAvgSmallConst G r L ≤ 1 / (4 * (2 ^ 27 * N)) := by
    unfold regAvgSmallConst
    exact (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- **The constant `2 c₂` capped by `b`**: `min {2 c₂, b}`, with the constant `c₂` of
`prop:regular-averages` (`regAvgSmallConst`).  The smallness conditions at small plaquettes take
this form: `2a ≤ regAvgSmallConstMin G r L b` gives `a ≤ c₂`, the condition of
`prop:regular-averages`(ii) and `lem:average-domain`(i)
(`le_regAvgSmallConst_of_two_mul_le_regAvgSmallConstMin`), and `2a ≤ b`, a further condition
(`le_of_le_regAvgSmallConstMin`); see `meanTransportConst`. -/
def regAvgSmallConstMin (r : ℝ) (L : ℕ) (b : ℝ) : ℝ :=
  min (2 * regAvgSmallConst G r L) b

/-- The constant `min {2 c₂, b}` is positive for `b > 0`. -/
theorem regAvgSmallConstMin_pos (hr : 0 < r) (hL : 0 < L) {b : ℝ} (hb : 0 < b) :
    0 < regAvgSmallConstMin G r L b :=
  lt_min (by have := regAvgSmallConst_pos G hr hL; positivity) hb

variable {G} in
/-- `2a ≤ min {2 c₂, b}` gives `a ≤ c₂`. -/
theorem le_regAvgSmallConst_of_two_mul_le_regAvgSmallConstMin {a b : ℝ}
    (h : 2 * a ≤ regAvgSmallConstMin G r L b) : a ≤ regAvgSmallConst G r L := by
  linarith [h.trans (min_le_left _ _)]

variable {G} in
/-- A number at most `min {2 c₂, b}` is at most `b`. -/
theorem le_of_le_regAvgSmallConstMin {x b : ℝ} (h : x ≤ regAvgSmallConstMin G r L b) : x ≤ b :=
  h.trans (min_le_right _ _)

variable {G} (S : Scales) (hr : G.IsLogRadius r)

/-- **The induction of `prop:regular-averages`(ii)** (Core, the proof of (ii)): let `W` be a union
of cells of `T^{(j)}`, `n ≤ j`, and let the plaquettes of a fine field `V` with corners in `W` be
at most `ε ≥ 0`, with `ε L^{2n} ≤ c₂`.  Then for every `m ≤ n` the plaquettes of `M^m(V)` whose
corners are centres in `W` are at most `ε_m (1 + 2C₀ ε_m)`, `ε_m = ε L^{2m}`, `C₀ = 2²⁷ N`. -/
theorem plaqDev_fieldAverage_le_of_le_pow {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {n : ℕ} (hn : n ≤ j) {V : GField G S.size} {ε : ℝ}
    (hε : 0 ≤ ε) (hεn : ε * ((S.L : ℝ) ^ 2) ^ n ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W → (plaqDev V (x, ν, ρ) : ℝ) ≤ ε) :
    ∀ m (hm : m ≤ n) (p : Site (S.cellNum m) × Fin 4 × Fin 4),
      DomainSeq.plaqCornerSites m (by omega) p ⊆ W →
        (plaqDev (fieldAverage S hr m (by omega) V) p : ℝ) ≤
          ε * ((S.L : ℝ) ^ 2) ^ m * (1 + 2 * (2 ^ 27 * N) * (ε * ((S.L : ℝ) ^ 2) ^ m))
  | 0, _ => fun p hp ↦ (plaqDev_fieldAverage_zero_le S hr hV p hp).trans (by
      have h0 : 0 ≤ 2 * (2 ^ 27 * (N : ℝ)) * ε := by positivity
      rw [pow_zero, mul_one]
      exact le_mul_of_one_le_right hε (by linarith))
  | m + 1, hm => fun p hp ↦ by
    have ih := plaqDev_fieldAverage_le_of_le_pow hj hW hn hε hεn hV m (by omega)
    set t := (S.L : ℝ) ^ 2 with ht_def
    set C₀ : ℝ := 2 ^ 27 * N with hC₀
    set c₂ := regAvgSmallConst G r S.L
    set e := ε * t ^ m with he_def
    have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have ht : 9 ≤ t := by nlinarith
    have hC0 : 0 < C₀ := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (NeZero.one_le : 1 ≤ N)
      positivity
    have he0 : 0 ≤ e := by positivity
    have het : e * t ≤ c₂ := by
      refine le_trans ?_ hεn
      rw [he_def, mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hm) hε
    have hc₂ := mul_regAvgSmallConst_le_one G (r := r) (L := S.L)
    have hCe0 : 0 ≤ C₀ * e := by positivity
    have hu : C₀ * e ≤ 1 / 36 := by
      have h1 : C₀ * (e * t) ≤ C₀ * c₂ := mul_le_mul_of_nonneg_left het hC0.le
      nlinarith [mul_nonneg hCe0 (by linarith : (0 : ℝ) ≤ t - 9)]
    set β := e * (1 + 2 * C₀ * e) with hβ_def
    have hβ0 : 0 ≤ β := by positivity
    have hβ : β ≤ 2 * e := by nlinarith [mul_le_mul_of_nonneg_left hu he0]
    have hc0 : 0 ≤ c₂ := le_trans (by positivity) het
    have hβt : β * t ≤ 2 * c₂ := by
      nlinarith [mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ t)]
    have h4 : 4 * t * β ≤ 8 * t * c₂ := by
      have h2 : c₂ ≤ t * c₂ := le_mul_of_one_le_left hc0 (by linarith)
      nlinarith
    have hstep := plaqDev_fieldAverage_succ_le S hr hj hW (by omega : m + 1 ≤ j) hβ0
      (hβt.trans (two_mul_regAvgSmallConst_le G))
      ((mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)).trans
        (sqrt_mul_regAvgSmallConst_le G S.L_pos))
      ih p hp
    refine hstep.trans ?_
    have e1 : (S.L : ℝ) ^ 2 * β + 2 ^ 27 * N * (S.L : ℝ) ^ 4 * β ^ 2 =
        e * t + C₀ * e ^ 2 * t * (2 + t * (1 + 2 * (C₀ * e)) ^ 2) := by
      rw [hβ_def, hC₀, ht_def]
      ring
    have e2 : ε * t ^ (m + 1) = e * t := by rw [he_def, pow_succ, mul_assoc]
    rw [e1, e2]
    have hsq : (1 + 2 * (C₀ * e)) ^ 2 ≤ 6 / 5 := by nlinarith
    have key : 2 + t * (1 + 2 * (C₀ * e)) ^ 2 ≤ 2 * t := by
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ t)]
    have h0 : 0 ≤ C₀ * e ^ 2 * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left key h0]

/-- **`prop:regular-averages`(ii)** (Core) for the averages of the fine lattice, on a union of
cells: let `W` be a union of cells of `T^{(j)}` and `n ≤ j`.  If the plaquettes of a fine field
`V` with corners in `W` are at most `α (a₀/a_n)²` with `0 ≤ α ≤ c₂`, then the plaquettes of
`M^n(V)` whose corners are centres in `W` are at most `α + 2C₀ α²`, `C₀ = 2²⁷ N`.

The Core's hypothesis concerns the plaquettes with corners in the blocks of order `n` of the four
corners of the plaquette `p'` of `T^{(n)}`; these blocks form a union of cells of `T^{(n)}`, and
the statement for this union (`j = n`) is the Core's.  The Core states (ii) for a field on any
`T^{(i)}`, `i ≤ n`; here `i = 0`, the fields of the fine lattice. -/
theorem plaqDev_fieldAverage_le_of_cells {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {n : ℕ} (hn : n ≤ j) {V : GField G S.size} {α : ℝ}
    (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2)
    (p : Site (S.cellNum n) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites n (by omega) p ⊆ W) :
    (plaqDev (fieldAverage S hr n (by omega) V) p : ℝ) ≤ α + 2 * (2 ^ 27 * N) * α ^ 2 := by
  have e : α * (S.spacing 0 / S.spacing n) ^ 2 * ((S.L : ℝ) ^ 2) ^ n = α := by
    rw [mul_assoc, S.spacing_zero_div_sq_mul_pow, mul_one]
  have h := plaqDev_fieldAverage_le_of_le_pow S hr hj hW hn (by positivity) (e.trans_le hc) hV n
    le_rfl p hp
  rw [e] at h
  linarith

/-- **`prop:regular-averages`(ii), the bound `2α` at every order up to `n`** (Core, the proof of
(ii)): let `W` be a union of cells of `T^{(j)}` and `n ≤ j`.  If the plaquettes of a fine field `V`
with corners in `W` are at most `α (a₀/a_n)²` with `0 ≤ α ≤ c₂`, then for every `l ≤ n` the
plaquettes of `M^l(V)` whose corners are centres in `W` are at most `2α`: the bound
`ε_l (1 + 2C₀ ε_l)` of `plaqDev_fieldAverage_le_of_le_pow`, `ε_l = α (a₀/a_n)² L^{2l} ≤ α`. -/
theorem plaqDev_fieldAverage_le_two_mul_of_le {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {n : ℕ} (hn : n ≤ j) {V : GField G S.size} {α : ℝ}
    (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2)
    {l : ℕ} (hl : l ≤ n) (p : Site (S.cellNum l) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites l (by omega) p ⊆ W) :
    (plaqDev (fieldAverage S hr l (by omega) V) p : ℝ) ≤ 2 * α := by
  set ε := α * (S.spacing 0 / S.spacing n) ^ 2 with hε_def
  have hεn : ε * ((S.L : ℝ) ^ 2) ^ n = α := by
    rw [hε_def, mul_assoc, S.spacing_zero_div_sq_mul_pow, mul_one]
  have h := plaqDev_fieldAverage_le_of_le_pow S hr hj hW hn (by positivity) (hεn.trans_le hc) hV
    l hl p hp
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith
  have hpow : ε * ((S.L : ℝ) ^ 2) ^ l ≤ α := by
    rw [← hεn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hl) (by positivity)
  have hC : 0 ≤ (2 : ℝ) ^ 27 * N := by positivity
  have hx1 : 2 * (2 ^ 27 * N) * (ε * ((S.L : ℝ) ^ 2) ^ l) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (hpow.trans hc) hC,
      mul_regAvgSmallConst_le_one G (r := r) (L := S.L)]
  have h0 : 0 ≤ ε * ((S.L : ℝ) ^ 2) ^ l := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx1 h0]

/-- **`prop:regular-averages`(ii), the bound `2α`**: under the hypotheses of
`CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_cells`, the plaquettes of `M^n(V)` whose corners
are centres in `W` are at most `2α` (`plaqDev_fieldAverage_le_two_mul_of_le` at `l = n`). -/
theorem plaqDev_fieldAverage_le_two_mul_of_cells {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {n : ℕ} (hn : n ≤ j) {V : GField G S.size}
    {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2)
    (p : Site (S.cellNum n) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites n (by omega) p ⊆ W) :
    (plaqDev (fieldAverage S hr n (by omega) V) p : ℝ) ≤ 2 * α :=
  plaqDev_fieldAverage_le_two_mul_of_le S hr hj hW hn hα hc hV le_rfl p hp

end Iterated

/-! ### The domain of the averages read by the constraints -/

section Domain

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- **The domain of the averages on a union of cells, from the plaquettes of the fine field**
(Core, `lem:average-domain`(i) with `prop:regular-averages`(ii) at every order): let `W` be a
union of cells of `T^{(J)}`, `J ≤ k`.  If the plaquettes of a fine field `V` with corners in `W`
are at most `a (a₀/a_{J-1})²`, `0 ≤ a ≤ c₂`, then `V ∈ fineAvgDomainOn W J`: the plaquettes of the
averages `M^l(V)`, `l < J`, whose corners are centres in `W` are at most `2a`
(`plaqDev_fieldAverage_le_two_mul_of_le`), and `a ≤ c₂` puts the loops of the averages of the
order `l + 1` in the ball of radius `r_G` (`sqrt_mul_two_mul_le_of_le_regAvgSmallConst`,
`mem_fineAvgDomainOn_of_plaqDev_le`). -/
theorem mem_fineAvgDomainOn_of_plaqDev_le_of_cells {W : Finset (Site S.size)} {J : ℕ}
    (hJ : J ≤ S.k) (hW : (S.cells J hJ).IsUnion W) {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (J - 1)) ^ 2) :
    V ∈ fineAvgDomainOn S hr W J hJ :=
  mem_fineAvgDomainOn_of_plaqDev_le S hr hJ hW (α := fun _ ↦ 2 * a) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ sqrt_mul_two_mul_le_of_le_regAvgSmallConst S.L_pos hc) fun _ _ p hp ↦
      plaqDev_fieldAverage_le_two_mul_of_le S hr hJ hW (n := J - 1) (by omega) ha hc hV
        (by omega) p hp

/-- **A field with small plaquettes on a set lies in the domain of the averages of the layers**
(Core, the remark after `def:average`, `lem:average-domain`(i), `prop:regular-averages`(ii)): let
`D` be a sequence of domains with `2L ≤ R M`, and `X`, `W` sets such that `W` contains the blocks of
every bond of a layer of an order `≥ 1` with both ends in `X`.  A field whose plaquettes in
`W ∩ Ω_j` are at most `a (a₀/a_j)²` for every `j`, `0 ≤ a ≤ c₂`, lies in `layerAvgDomain D X`: for
every bond `c` of a layer `Γ_i` with both ends in `X`, the averages of the orders `l + 1 ≤ i` take
the first branch of `eq:average` on the blocks `B^i(c₋) ∪ B^i(c₊)`.  The order `0` has no average.

The condition on `a` does not depend on the sets.  The blocks lie in `W ∩ Ω_{i-1}`
(`CoreLean.WilsonLoop.DomainSeq.bondCells_subset_Ω_pred`), where the plaquettes of the field are at
most `a (a₀/a_{i-1})²`; by `prop:regular-averages`(ii) those of its averages of the orders `l < i`
there are at most `2a`, and `√N · 4L² · 2a ≤ r_G` puts the loops of the averages of order `l + 1` in
the ball (`lem:average-domain`(i)). -/
theorem DomainSeq.mem_layerAvgDomain_of_plaqDev_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {W X : Finset (Site S.size)}
    (hX : ∀ i (hi : i ≤ S.k), 1 ≤ i → ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ X →
      (S.cells i hi).centre (b.2 + unit _ b.1) ∈ X → S.bondCells hi b ⊆ W)
    {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ j ≤ S.k, ∀ x ν ρ, plaqCorners x ν ρ ⊆ W ∩ D.Ω j →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing j) ^ 2) :
    V ∈ layerAvgDomain hr D X := by
  intro i hi b hb hb₁ hb₂
  rcases i.eq_zero_or_pos with rfl | hi₁
  · rw [fineAvgDomainOn_zero]
    exact Set.mem_univ _
  · exact mem_fineAvgDomainOn_of_plaqDev_le_of_cells S hr hi (S.isUnion_bondCells hi b) ha hc
      fun x ν ρ hx ↦ hV (i - 1) (by omega) x ν ρ (hx.trans
        (Finset.subset_inter (hX i hi hi₁ b hb hb₁ hb₂) (D.bondCells_subset_Ω_pred hRM hi hb)))

/-- **A field with small plaquettes on a support lies in the domain of the averages of all the
layers** (Core, the remark after `def:support`): `DomainSeq.mem_layerAvgDomain_of_plaqDev_le` for a
set `W` with the collar of the width `2 a₁` about `Ω₁` (`DomainSeq.HasCollar`).  The averages at
all bonds of the layers take the first branch, also at those which are not in `W`: the blocks of a
bond of a layer of an order `≥ 1` lie in `W` (`DomainSeq.HasCollar.bondCells_subset`). -/
theorem DomainSeq.mem_layerAvgDomain_univ_of_plaqDev_le {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} (D : DomainSeq S e he R) (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {W : Finset (Site S.size)}
    (hW : D.HasCollar W) {V : GField G S.size} {a : ℝ}
    (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ j ≤ S.k, ∀ x ν ρ, plaqCorners x ν ρ ⊆ W ∩ D.Ω j →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing j) ^ 2) :
    V ∈ layerAvgDomain hr D Finset.univ :=
  D.mem_layerAvgDomain_of_plaqDev_le hr hRM (fun _ hi hi₁ _ hb _ _ ↦
    hW.bondCells_subset hRM hi hi₁ le_rfl
      (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)) ha hc hV

/-- **The regular fields lie in the domain of the averages read by the constraints** (Core, the
remark after `def:average` and the remark after `def:support`, with `def:regular-fields`(i)):
`DomainSeq.mem_layerAvgDomain_of_plaqDev_le` for a set `W` which contains the blocks of the bonds of
the layers with both ends in `W` (`CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks`: a support of
`def:support`, the torus, the support of a cube) and a field `U ∈ 𝔘_W(a)`, `0 ≤ a ≤ c₂`, continued
off `W` by any background. -/
theorem DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    (hW : D.ContainsLayerBlocks W) (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hG : G.LieInput) {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L)
    {U : SupportField G W} (hU : U ∈ regularFields D W hG a) (B : GField G S.size) :
    U.extend B ∈ layerAvgDomain hr D W :=
  D.mem_layerAvgDomain_of_plaqDev_le hr hRM (fun i hi _ ↦ hW i hi) ha hc
    fun _ hj _ _ _ hx ↦ plaqDev_extend_le_of_mem_regularFields D hG ha hU B hj hx

/-- **The plaquettes of `M^n(V)` in the blocks of a bond of `T^{(n+1)}`** (Core,
`prop:regular-averages`(ii), read near one bond): if the plaquettes of a fine field `V` with
corners in the blocks `B^{n+1}(c₋) ∪ B^{n+1}(c₊)` of order `n + 1` of a bond `c` of `T^{(n+1)}`
(`Scales.bondCells`) are at most `α (a₀/a_n)²`, `0 ≤ α ≤ c₂`, then the plaquettes of `M^n(V)`,
read on the unit lattice of `T^{(n+1)}`, with corners in the two blocks `B(c₋) ∪ B(c₊)` of `c` are
at most `2α`.  The form near a bond meeting `Ω_{n+1}`, with the bound on `Ω_n`, is
`DomainSeq.plaqBoundHS_fieldAverage_blockPair`. -/
theorem Scales.plaqBoundHS_fieldAverage_blockPair_of_cells (S : Scales) (hr : G.IsLogRadius r)
    {n : ℕ} (hn : n + 1 ≤ S.k) {V : GField G S.size} {α : ℝ} (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) {c : Fin 4 × Site (S.cellNum (n + 1))}
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ S.bondCells hn c →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2) :
    PlaqBoundHS ((fieldAverage S hr n (by omega) V).cast
        (S.L_mul_cellNum_succ (by omega)).symm).toConfig {z | blockPair S.L c.1 c.2 z} (2 * α) :=
  have hX := S.isUnion_bondCells hn c
  S.plaqBoundHS_cast_blockPair_of_plaqDev_le hn hX le_rfl c.1 c.2
    (S.centre_mem_bondCells_left hn c) (S.centre_mem_bondCells_right hn c)
    (plaqDev_fieldAverage_le_two_mul_of_cells S hr hn hX n.le_succ hα hc hV)

/-- **The plaquettes of `M^n(V)` in the blocks of a bond meeting `Ω_{n+1}`** (Core,
`prop:regular-averages`(ii) with `lem:layer-bonds`(i); the bound on the plaquettes of `V^{(n)}`
near `c` in the proof of `prop:unit-linearising`(iv), the case of a step): let `D` be a sequence
of domains with `2L ≤ RM`.  If the plaquettes of a fine field `V` with corners in `Ω_n` are at
most `α (a₀/a_n)²` (`DomainSeq.HasSmallPlaquettes`), `0 ≤ α ≤ c₂`, then at every bond `c` of
`T^{(n+1)}` with an end in
`Ω_{n+1}` the plaquettes of `M^n(V)`, read on the unit lattice of `T^{(n+1)}`, with corners in the
two blocks `B(c₋) ∪ B(c₊)` of `c` are at most `2α`.  The blocks lie in `Ω_n`
(`DomainSeq.bondCells_subset_Ω_pred_of_mem_bondsMeeting`).  Upstream counterpart:
`CoreLean.RetainedUnit.step_box_regular` (`RetainedUnitLinearisingStep.lean`, (S3) of
`prop:unit-linearising`(iv)), for upstream's holomorphic averages `RetainedGauge.averaged` of a
`RegularField`, through its regional averages and under `4L ≤ RM`; here `2L ≤ RM` suffices. -/
theorem DomainSeq.plaqBoundHS_fieldAverage_blockPair {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} (D : DomainSeq S e he R) (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {n : ℕ} (hn : n + 1 ≤ S.k) {V : GField G S.size} {α : ℝ} (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) (hV : D.HasSmallPlaquettes n V α)
    {c : Fin 4 × Site (S.cellNum (n + 1))} (hcΩ : c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1))) :
    PlaqBoundHS ((fieldAverage S hr n (by omega) V).cast
        (S.L_mul_cellNum_succ (by omega)).symm).toConfig {z | blockPair S.L c.1 c.2 z} (2 * α) :=
  have hXΩ : S.bondCells hn c ⊆ D.Ω n := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hn hcΩ
  S.plaqBoundHS_fieldAverage_blockPair_of_cells hr hn hα hc fun _ _ _ hx ↦
    hV.plaqDev_le (hx.trans hXΩ)

/-- **The regular fields on a union of cells lie in the domain of the averages read by the
constraints**: `DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain` for a union `W` of cells
of `T^{(j)}` and `Ω_{j+1} = ∅` (the torus, `W = univ`, `j = k`; the support of a cube). -/
theorem extend_mem_layerAvgDomain {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) (hΩ : D.Ω (j + 1) = ∅) (hG : G.LieInput) {a : ℝ}
    (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L) {U : SupportField G W}
    (hU : U ∈ regularFields D W hG a) (B : GField G S.size) :
    U.extend B ∈ layerAvgDomain hr D W :=
  (DomainSeq.containsLayerBlocks_of_isUnion hj hW hΩ).extend_mem_layerAvgDomain hr hRM hG ha hc
    hU B

end Domain

/-! ### The hypothesis `hO` for the problem of a cube -/

section Cube

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) (C : CubeSystem)
  {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx}
  {hG : G.LieInput} {a₀v : ℝ}

/-- **`hO`** (Core, the remark after `def:average`, with `lem:average-domain`(i) and
`prop:regular-averages`(ii)): if `0 ≤ a^v_0 ≤ c₂` and `2L ≤ 27 M_c`, the constraint set
`𝔘_W(a^v_0) ∩ 𝔙_W(V_□)` of a cube of `𝗌_j` lies in the domain `𝒪_W` of the averages it reads,
for every `j`.  The condition `2L ≤ 27 M_c` holds for the Core's `M_c ≥ L R₂ M₁ ≥ L`
(`eq:layer-condition`); here `M_c = L^{eMc}` is a parameter. -/
theorem cubeConstraintSet_subset_avgDomainOn (hM : 2 * C.L ≤ 27 * C.L ^ eMc) (ha : 0 ≤ a₀v)
    (hc : a₀v ≤ regAvgSmallConst G r C.L) (V : GField G (C.cellNum j)) :
    cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4)
        (cubeData C hr j hj V) :=
  fun _ hU ↦ extend_mem_layerAvgDomain C.toScales hr _ hM hj (isUnion_cubeSupport C j hj c 4)
    (cubeSeq_Ω_succ C eMc M₁ heMc j hj c) hG ha hc hU.1 _

end Cube

end WilsonLoop

end CoreLean
