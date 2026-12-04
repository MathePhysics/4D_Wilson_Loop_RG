import CoreLean.WilsonLoop.Core.AverageDomain

/-!
# The plaquettes of the averages of a field with small plaquettes

This file proves `prop:regular-averages`(i) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, l.1112, `eq:averaged-plaquette`) for the average
`CoreLean.WilsonLoop.blockAverage` (the ball average of `def:average`, l.1036), iterates it over
the orders on a union `W` of cells of `T^{(j)}`, and deduces the hypothesis `hO` of
`CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`: the constraint set `𝔘_W(a^v_0) ∩ 𝔙_W(V_□)` of a
cube of `𝗌_j` lies in the domain `𝒪_W = avgDomainOn W j` of the averages it reads.  References
`l.N` are to lines of the Core.

## The bridge to `CoreLean`

`CoreLean.BlockPaths.regular_averages_i_G` proves `prop:regular-averages`(i) for the *chart*
average `CoreLean.RegularAverages.avgB` with the family `𝐆` of `def:block-paths`, in the
Hilbert–Schmidt norm, for any closed `G ≤ U(N)`: if the plaquettes of the fine field with corners
in the box `Δ(p')` of a coarse plaquette `p'` are at most `α`, `α L² ≤ c_*`, then
`|M(U)(∂p') - 1| ≤ L² α + 2²⁷ N L⁴ α²`.  Its only hypotheses are these plaquette bounds (no
current bound).  The constant `c_*` is the existential constant of that theorem, named here
`CoreLean.WilsonLoop.regAvgConst`.  When moreover `√N · 4L² α ≤ r_G`, the loops of the four bonds
of `p'` lie in the ball (`lem:average-domain`(i)), so that `blockAverage` agrees with the chart
average there (`CoreLean.Config.blockAverage_eq_avgG_chart`); this gives
`CoreLean.WilsonLoop.plaqDev_blockAverage_le`.

## Departure from the Core: the smallness condition depends on `j`

The Core bounds the averages of the order `i` of a field of `𝔘(α₀)` by
`prop:regular-averages`(ii) (l.1112), with constants independent of the number of orders, using
the bounds `|U(∂p) - 1| ≤ α₀ (a₀/a_i)²` on `Ω_i` (`def:regular-fields`(i), l.4615), and only at
the bonds whose blocks of order `i` lie in `Ω_i` (e.g. the proof of `lem:landau-constraint`(ii),
l.4929: "the points of `B¹(y)` lie in `Ω_{j-1}`, and so do the blocks of the order `j - 1`").
The domain `fineAvgDomainOn W j` of this formalisation asks the first branch of `eq:average` at
*every* bond of `T^{(i+1)}`, `i < j`, with both ends in `W`, including those near `∂W` where a
field of `𝔘_W(a^v_0)` is only known to have plaquettes at most `a^v_0`.  There the iteration of
(i) gives the bound `(2L²)^i a^v_0` on the plaquettes of `M^i(U)`, and the smallness condition is
on `β = (2L²)^j a^v_0`: `β ≤ c_*`, `2²⁷ N β ≤ 1` and `√N · 2β ≤ r_G`.  It is explicit, but not
uniform in `j`.  A uniform condition needs the domain restricted to the bonds the constraints of
the layers actually read, together with the regularity on `Ω_i` and the formalised
`prop:regular-averages`(ii) (`CoreLean.BlockPaths.regular_averages_ii_G`); this is not done.

## Main results

* `CoreLean.WilsonLoop.plaqDev_blockAverage_le`: `prop:regular-averages`(i) for `blockAverage`.
* `CoreLean.WilsonLoop.plaqDev_fieldAverage_le`: the plaquettes of `M^i(V)`, `i < j`, with
  corners in `W` are at most `(2L²)^i a`.
* `CoreLean.WilsonLoop.extend_mem_fineAvgDomainOn`: a field of `𝔘_W(a)`, continued by any
  background, lies in `fineAvgDomainOn W j`.
* `CoreLean.WilsonLoop.cubeConstraintSet_subset_avgDomainOn`: `hO` for the problem of a cube.
* `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal_of_small`: the identification of the plaquette
  test with the `f_□` of the Core with no hypothesis on the domain.
-/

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

/-- A plaquette whose corners lie in `R` has its corners in every superset of `R`. -/
theorem PlaqIn.mono {m : ℕ} {R R' : Set (Site m)} (h : R ⊆ R') {μ ν : Fin 4} {x : Site m}
    (hx : PlaqIn R μ ν x) : PlaqIn R' μ ν x :=
  ⟨h hx.1, h hx.2.1, h hx.2.2.1, h hx.2.2.2⟩

section Constant

variable (G) [CompactSpace G.carrier] [NeZero N]

/-- The constant `c_*` of `prop:regular-averages`(i) (Core, l.1112; `c_* = r_G/(2¹⁴√N)` in the
proof, l.1119) for the family of paths of `def:block-paths`, as provided by
`CoreLean.BlockPaths.regular_averages_i_G`: the bound `eq:averaged-plaquette` holds when the
plaquettes of the fine field in the four blocks are at most `α` with `α L² ≤ c_*`. -/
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

end Constant

/-! ### One step -/

section Step

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- At a bond whose two blocks lie in a set on which the plaquettes of the fine field are at most
`α`, with `√N · 4L² α ≤ r_G`, the average is the chart average of `CoreLean.RegularAverages`
for the family `𝐆` of `def:block-paths` (`lem:average-domain`(i), l.1054, and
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
  have hX : LatticeKappa.IsGField G X.toConfig := fun μ x ↦ (X μ x).2
  have hloops := avgLoopsIn_bond_of_plaqBound ⟨h, rfl⟩ X hα hsmall κ y
    (by rw [hh]; exact fun μ' ν' z hz ↦ hP μ' ν' z (PlaqIn.mono hR hz))
  rw [coe_blockAverage_apply, Config.blockAverage_eq_avgG_chart hr _ hX κ y hloops, hh]
  rfl

/-- **`prop:regular-averages`(i) for the average `blockAverage`** (Core, l.1112,
`eq:averaged-plaquette`): for an odd `L`, if the plaquettes of a gauge field `X` of the fine
lattice with corners in the box `Δ(p')` of the plaquette `p' = p_{μν}(y)` of the coarse lattice
(the union of the blocks of its four corners) are at most `α` in the Hilbert–Schmidt norm, with
`α L² ≤ c_*` and `√N · 4L² α ≤ r_G`, then `|M(X)(∂p') - 1| ≤ L² α + 2²⁷ N L⁴ α²`. -/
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
  · simp only [coe_plaqDev, plaq_self, Units.val_one, sub_self, hs_zero']
    positivity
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
  have hX : LatticeKappa.IsGField G X.toConfig := fun μ x ↦ (X μ x).2
  have e1 := blockAverage_eq_avgB hr X hα hsmall hP μ y (Set.union_subset h0 (hbox _ cμ))
  have e2 := blockAverage_eq_avgB hr X hα hsmall hP ν (y + unit n μ) (by
    rw [scaleSite_add_unit, ofs_ofs]
    exact Set.union_subset (hbox _ cμ) (hbox _ cμν))
  have e3 := blockAverage_eq_avgB hr X hα hsmall hP μ (y + unit n ν) (by
    rw [scaleSite_add_unit, ofs_ofs]
    exact Set.union_subset (hbox _ cν) (hbox _ (add_comm sμ sν ▸ cμν)))
  have e4 := blockAverage_eq_avgB hr X hα hsmall hP ν y (Set.union_subset h0 (hbox _ cν))
  rw [scaleSite_add_unit] at e2 e3
  have e : plaq (blockAverage G hr (2 * h + 1) X).toConfig μ ν y =
      plaqAvg G X.toConfig y₀ μ ν (2 * h + 1) (offP h) (ordG h) := by
    rw [plaq_eq, plaqAvg]
    exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·) (congr_arg₂ (· * ·) e1 e2)
      (congrArg _ e3)) (congrArg _ e4)
  rw [coe_plaqDev, e]
  exact regAvgConst_spec G X.toConfig hX h (by omega) y₀ hμν hα hc hP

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

theorem one_le_two_mul_L_sq : (1 : ℝ) ≤ 2 * (S.L : ℝ) ^ 2 := by
  have : (1 : ℝ) ≤ S.L := by exact_mod_cast (by have := S.three_le_L; omega : 1 ≤ S.L)
  nlinarith

/-- **The step from the order `i` to the order `i + 1`** (`prop:regular-averages`(i), l.1112,
on `T^{(i)}`): let `W` be a union of cells of `T^{(j)}` and `i + 1 ≤ j`.  If the plaquettes of
`M^i(V)` whose corners are centres in `W` are at most `α ≥ 0`, with `α L² ≤ c_*`,
`2²⁷ N L² α ≤ 1` and `√N · 4L² α ≤ r_G`, then the plaquettes of `M^{i+1}(V)` whose corners are
centres in `W` are at most `2L² α`. -/
theorem plaqDev_fieldAverage_succ_le {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j) {V : GField G S.size} {α : ℝ}
    (hα : 0 ≤ α) (hc : α * (S.L : ℝ) ^ 2 ≤ regAvgConst G)
    (hC : 2 ^ 27 * N * (S.L : ℝ) ^ 2 * α ≤ 1)
    (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α) ≤ r)
    (hP : ∀ p : Site (S.cellNum i) × Fin 4 × Fin 4,
      DomainSeq.plaqCornerSites i (by omega) p ⊆ W →
        (plaqDev (fieldAverage S hr i (by omega) V) p : ℝ) ≤ α)
    (p : Site (S.cellNum (i + 1)) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites (i + 1) (by omega) p ⊆ W) :
    (plaqDev (fieldAverage S hr (i + 1) (by omega) V) p : ℝ) ≤ 2 * (S.L : ℝ) ^ 2 * α := by
  obtain ⟨y, μ, ν⟩ := p
  have hik : i + 1 ≤ S.k := by omega
  have hn := S.two_mul_L_add_two_le hik
  have h2 : S.L * S.cellNum (i + 1) = S.cellNum i := S.L_mul_cellNum_succ (by omega)
  have hL0 : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 * α := by positivity
  rcases eq_or_ne μ ν with rfl | hμν
  · simp only [coe_plaqDev, plaq_self, Units.val_one, sub_self, hs_zero']
    positivity
  rw [fieldAverage_succ]
  refine (plaqDev_blockAverage_le hr S.odd_L hn _ hα hc hsmall y μ ν
    fun μ' ν' z hz ↦ ?_).trans (by nlinarith [mul_le_mul_of_nonneg_right hC hL0])
  have hc' : ∀ w, w ∈ boxR (scaleSite S.L y) (loD (S.L / 2)) (hiD (S.L / 2) μ ν) →
      (S.cells i (by omega)).centre (fun σ ↦ ((w σ).val : ZMod (S.cellNum i))) ∈ W :=
    fun w hw ↦ S.centre_mem_of_mem_boxR hj hW hij hμν hp hw
  obtain ⟨h1, h2', h3, h4⟩ := hz
  change (plaqDev _ (z, μ', ν') : ℝ) ≤ α
  rw [plaqDev_cast h2.symm]
  refine hP _ fun w hw ↦ ?_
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

/-- **The plaquettes of the averages of the orders `i < j`** (`prop:regular-averages`(i) iterated,
l.1112): let `W` be a union of cells of `T^{(j)}`, and let the plaquettes of a fine field `V`
with corners in `W` be at most `a ≥ 0`.  If `β = (2L²)^j a` satisfies `β ≤ c_*`,
`2²⁷ N β ≤ 1` and `√N · 2β ≤ r_G`, then for every `i < j` the plaquettes of `M^i(V)` whose
corners are centres in `W` are at most `(2L²)^i a`.

This is the bound in the units of the coarser lattice of the Core; the smallness condition
depends on `j`, since the field is only assumed to have small plaquettes at the scale `0`
(see the module docstring). -/
theorem plaqDev_fieldAverage_le {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hc : (2 * (S.L : ℝ) ^ 2) ^ j * a ≤ regAvgConst G)
    (hC : 2 ^ 27 * N * ((2 * (S.L : ℝ) ^ 2) ^ j * a) ≤ 1)
    (hsmall : Real.sqrt N * (2 * ((2 * (S.L : ℝ) ^ 2) ^ j * a)) ≤ r)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W → (plaqDev V (x, ν, ρ) : ℝ) ≤ a) :
    ∀ i (hi : i < j) (p : Site (S.cellNum i) × Fin 4 × Fin 4),
      DomainSeq.plaqCornerSites i (by omega) p ⊆ W →
        (plaqDev (fieldAverage S hr i (by omega) V) p : ℝ) ≤ (2 * (S.L : ℝ) ^ 2) ^ i * a
  | 0, _ => fun p hp ↦ by
    rw [pow_zero, one_mul]
    exact plaqDev_fieldAverage_zero_le S hr hV p hp
  | i + 1, hi => fun p hp ↦ by
    have ih := plaqDev_fieldAverage_le hj hW ha hc hC hsmall hV i (by omega)
    have hK := one_le_two_mul_L_sq S
    have hKa : (2 * (S.L : ℝ) ^ 2) ^ (i + 1) * a ≤ (2 * (S.L : ℝ) ^ 2) ^ j * a :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) ha
    have h0 : 0 ≤ (2 * (S.L : ℝ) ^ 2) ^ (i + 1) * a := by positivity
    have e : (S.L : ℝ) ^ 2 * ((2 * (S.L : ℝ) ^ 2) ^ i * a) =
        (2 * (S.L : ℝ) ^ 2) ^ (i + 1) * a / 2 := by
      rw [pow_succ]
      ring
    have hα : 0 ≤ (2 * (S.L : ℝ) ^ 2) ^ i * a := by positivity
    have h := plaqDev_fieldAverage_succ_le S hr hj hW (by omega : i + 1 ≤ j) hα
      (by rw [mul_comm, e]; linarith) (by rw [mul_assoc, e]; nlinarith)
      (by rw [mul_assoc, e]; nlinarith [Real.sqrt_nonneg (N : ℝ)]) ih p hp
    rw [pow_succ]
    linarith

/-- **`hO` at every order** (`lem:average-domain`(i), l.1054, with `prop:regular-averages`(i)):
let `W` be a union of cells of `T^{(j)}`.  A field `U ∈ 𝔘_W(a)`, continued off `W` by any
background, lies in the domain `fineAvgDomainOn W j` of the averages of the orders `i ≤ j` at
the bonds with both ends in `W`, if `β = (2L²)^j a` satisfies `β ≤ c_*`, `2²⁷ N β ≤ 1` and
`√N · 2β ≤ r_G`.  Only the plaquette bounds of `def:regular-fields`(i) at the order `0` are
used: the current bounds and the bounds on `Ω_i`, `i ≥ 1`, are not. -/
theorem extend_mem_fineAvgDomainOn {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W)
    (hG : G.LieInput) {a : ℝ} (ha : 0 ≤ a)
    (hc : (2 * (S.L : ℝ) ^ 2) ^ j * a ≤ regAvgConst G)
    (hC : 2 ^ 27 * N * ((2 * (S.L : ℝ) ^ 2) ^ j * a) ≤ 1)
    (hsmall : Real.sqrt N * (2 * ((2 * (S.L : ℝ) ^ 2) ^ j * a)) ≤ r)
    {U : SupportField G W} (hU : U ∈ regularFields D W hG a) (B : GField G S.size) :
    U.extend B ∈ fineAvgDomainOn S hr W j hj := by
  have hK := one_le_two_mul_L_sq S
  refine mem_fineAvgDomainOn_of_plaqDev_le S hr hj hW
    (α := fun i ↦ (2 * (S.L : ℝ) ^ 2) ^ i * a) (fun i _ ↦ by positivity) (fun i hi ↦ ?_)
    (plaqDev_fieldAverage_le S hr hj hW ha hc hC hsmall
      fun x ν ρ hx ↦ plaqDev_extend_le_of_mem_regularFields S D hG ha hU B hx)
  have hKa : (2 * (S.L : ℝ) ^ 2) ^ (i + 1) * a ≤ (2 * (S.L : ℝ) ^ 2) ^ j * a :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) ha
  have e : 4 * (S.L : ℝ) ^ 2 * ((2 * (S.L : ℝ) ^ 2) ^ i * a) =
      2 * ((2 * (S.L : ℝ) ^ 2) ^ (i + 1) * a) := by
    rw [pow_succ]
    ring
  simp only [e]
  exact (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)).trans hsmall

end Orders

/-! ### The hypothesis `hO` for the problem of a cube -/

section Cube

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) (C : CubeSystem)
  {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx}
  {hG : G.LieInput} {a₀v : ℝ}

/-- **`hO`**: if `β = (2L²)^j a^v_0` satisfies `β ≤ c_*`, `2²⁷ N β ≤ 1` and `√N · 2β ≤ r_G`, the
constraint set `𝔘_W(a^v_0) ∩ 𝔙_W(V_□)` of a cube of `𝗌_j` lies in the domain `𝒪_W` of the
averages it reads (`lem:average-domain`(i), l.1054, with `prop:regular-averages`(i)). -/
theorem cubeConstraintSet_subset_avgDomainOn (ha : 0 ≤ a₀v)
    (hc : (2 * (C.L : ℝ) ^ 2) ^ j * a₀v ≤ regAvgConst G)
    (hC : 2 ^ 27 * N * ((2 * (C.L : ℝ) ^ 2) ^ j * a₀v) ≤ 1)
    (hsmall : Real.sqrt N * (2 * ((2 * (C.L : ℝ) ^ 2) ^ j * a₀v)) ≤ r)
    (V : GField G (C.cellNum j)) :
    cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSupport C j hj c 4) j hj (cubeData C hr j hj V) :=
  fun _ hU ↦ extend_mem_fineAvgDomainOn C.toScales hr _ hj (isUnion_cubeSupport C j hj c 4) hG
    ha hc hC hsmall hU.1 _

/-- **Identification with the test of the Core with no hypothesis on the domain**: under
`MinimalOrbit`, regular data, and the smallness of `β = (2L²)^j a^v_0` of
`CoreLean.WilsonLoop.cubeConstraintSet_subset_avgDomainOn`, `f_□(V_j) = φ(U)` for every minimal
field `U` (`CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`). -/
theorem cubeTest_eq_of_isMinimal_of_small {a₁v : ℝ} {β : Type*} [Zero β]
    {Q : SupportField G (cubeSupport C j hj c 4) → Form1 N C.size → β} {B₃ : ℝ}
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG Q a₀v a₁v B₃)
    (ha : 0 ≤ a₀v) (hc : (2 * (C.L : ℝ) ^ 2) ^ j * a₀v ≤ regAvgConst G)
    (hC : 2 ^ 27 * N * ((2 * (C.L : ℝ) ^ 2) ^ j * a₀v) ≤ 1)
    (hsmall : Real.sqrt N * (2 * ((2 * (C.L : ℝ) ^ 2) ^ j * a₀v)) ≤ r)
    {V : GField G (C.cellNum j)} (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U :=
  cubeTest_eq_of_isMinimal H hreg
    (cubeConstraintSet_subset_avgDomainOn hr C ha hc hC hsmall V) hU

end Cube

end WilsonLoop

end CoreLean
