import CoreLean.WilsonLoop.Core.CubeTest
import CoreLean.BlockHolonomiesII
import CoreLean.RelativeAverageLinear
import CoreLean.WilsonLoop.Lattice.PlaqIn
import CoreLean.WilsonLoop.ForMathlib.Algebra.Ring.Parity

/-!
# The domain of the average for fields with small plaquettes

This file proves the single-scale form of `lem:average-domain`(i) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, with the remark after `def:average`)
for the average `CoreLean.WilsonLoop.blockAverage`: if the plaquettes with corners in the two
blocks `B(c₋) ∪ B(c₊)` of a bond `c` satisfy `|U(∂p) - 1| ≤ α` with `√N · 4L² α ≤ r_G`, then
every loop of `c` lies in the ball of radius `r_G`, so that the average at `c` takes the first
branch of `eq:average`.  The proof is `lem:block-holonomies`(i), (ii)
(`CoreLean.BlockHolonomies.loop_close`): a loop is reduced to the trivial path by at most `4L²`
moves across such plaquettes.  It is stated once, for the loops of a bond in a set
(`RelativeAverage.LoopsIn`, `Core/BondLoops.lean`), and read on the Core's lattices through
`Config.avgLoopsAt_iff_loopsIn`.

It then reduces the membership of a field in the domain `fineAvgDomainOn W j` of the averages read
on a union `W` of cells of `T^{(j)}` to bounds on the plaquettes of the averages of the orders
`i < j` (`mem_fineAvgDomainOn_of_plaqDev_le`), and bounds the plaquettes of a regular field on
`W ∩ Ω_j` (`plaqDev_extend_le_of_mem_regularFields`).  These are the two ingredients of the
hypothesis `hO` of `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`, which is proved, with
constants uniform in the scale, in `CoreLean.WilsonLoop.Core.AveragePlaquettes`.

## Main definitions

* `CoreLean.WilsonLoop.avgDomainConst`: the constant `α_M = r_G/(8√N L²)` of
  `lem:average-domain`.

## Main results

* `CoreLean.RelativeAverage.loopsIn_of_plaqBoundHS`: the loops of a bond of a gauge configuration
  whose plaquettes on the two blocks of the bond are at most `α` lie in the closed ball of radius
  `√N · 4 (2h + 1)² α` about `1`, on any lattice and for any half-width `h`;
  `CoreLean.RelativeAverage.loopsGood_of_plaqBoundHS`: in the domain of the logarithm series when
  that radius is `< 1`.
* `CoreLean.Config.avgLoopsAt_of_plaqBoundHS`,
  `CoreLean.WilsonLoop.GField.avgLoopsAt_of_plaqBoundHS`:
  the same on the lattices `L * n` of the Core's average, in the form of `𝒪_c`.
* `CoreLean.WilsonLoop.Scales.plaqBoundHS_of_forall_centre_mem`: the plaquettes of a field of
  `T^{(i)}` on a set of sites whose centres lie in `W`, from those with corners centres in `W`.
* `CoreLean.WilsonLoop.Scales.plaqBoundHS_cast_blockPair_of_plaqDev_le`: the plaquettes with
  corners in the two blocks of a bond of `T^{(i+1)}` whose ends are centres in a union `W` of
  cells are bounded by the plaquettes of the field of `T^{(i)}` with corners in `W`.
* `CoreLean.WilsonLoop.Scales.avgLoopsAt_of_plaqDev_le`: the loops of such a bond lie in the
  ball, from the plaquettes of the field of `T^{(i)}` with corners in `W`.
* `CoreLean.WilsonLoop.avgLoopsIn_of_plaqDev_le`: if every plaquette is at most `α`, the field
  lies in `⋂_c 𝒪_c` (the first condition of `CoreLean.WilsonLoop.avgDomain`).
* `CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le`: if `W` is a union of cells of
  `T^{(j)}` and, for every `i < j`, the plaquettes of `M^i(U)` with corners (as centres) in `W`
  are at most `α_i` with `√N · 4L² α_i ≤ r_G`, then `U ∈ fineAvgDomainOn W j`.
* `CoreLean.WilsonLoop.plaqDev_extend_le_of_mem_regularFields`: the plaquettes of a field of
  `𝔘_W(α)` with corners in `W ∩ Ω_j` are at most `α (a₀/a_j)²` (`def:regular-fields`(i)).
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The loops of a bond near `1` -/

namespace RelativeAverage

open LatticePaths BlockHolonomies

variable {n : ℕ}

/-- Upstream's bound `PlaqBoundHS U R α` on the plaquettes with corners in `R` is antitone in `R`
and monotone in `α`. -/
theorem _root_.CoreLean.BlockHolonomies.PlaqBoundHS.mono [NeZero n] {U : Config N n}
    {R R' : Set (Site n)} {α α' : ℝ} (hP : PlaqBoundHS U R' α) (hR : R ⊆ R') (hα : α ≤ α') :
    PlaqBoundHS U R α' :=
  fun μ ν x hx ↦ (hP μ ν x (hx.mono hR)).trans hα

variable [NeZero n]

/-- **The loops of a bond of a gauge field with small plaquettes are near `1`** (Core,
`lem:average-domain`(i), with `lem:block-holonomies`(ii), (i)): if the plaquettes of a gauge field
with corners in the two blocks `RegB y h ∪ RegB (cPlus y μ h) h` of the bond from `y` in the
direction `μ` are at most `α ≥ 0` in the Hilbert–Schmidt norm, then the loops of the bond lie in
the closed ball of radius `√N · 4 (2h + 1)² α` about `1`: each is reduced to the trivial path by
at most `4 (2h + 1)²` moves across such plaquettes (`BlockHolonomies.loop_close`).  With
`√N · 4 (2h + 1)² α ≤ r_G` the loops lie in the ball of radius `r_G`, the condition of the
Core's `𝒪_c` (`LoopsIn.mono`; `Config.avgLoopsAt_of_plaqBoundHS` on the lattices `L * n`); with
`√N · 4 (2h + 1)² α < 1` in the domain of the logarithm series (`loopsGood_of_plaqBoundHS`). -/
theorem loopsIn_of_plaqBoundHS {U : Config N n} (hU : U.IsGaugeField) {y : Site n}
    {μ : Fin 4} {h : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hP : PlaqBoundHS U (RegB y h ∪ RegB (cPlus y μ h) h) α) :
    LoopsIn (Average.InBall (Real.sqrt N * (4 * (2 * h + 1) ^ 2 * α))) U y μ h :=
  fun x Γ Γ' ↦ (loop_close hU hα y μ hP x Γ Γ').2

/-- **The loops of a bond of a gauge field with small plaquettes lie in the domain of the
logarithm series** (a variant of Core, `lem:average-domain`(i), with `lem:block-holonomies`(ii),
(i)): if the plaquettes of a gauge field with corners in the two blocks
`RegB y h ∪ RegB (cPlus y μ h) h` of the bond from `y` in the direction `μ` are at most `α` in the
Hilbert–Schmidt norm, and `√N · 4 (2h + 1)² α < 1`, then the loops of the bond lie in the domain
`‖W - 1‖ < 1` of upstream's series `LogM` (`LoopsGood`).  This is `loopsIn_of_plaqBoundHS`, which
gives the radius `√N · 4 (2h + 1)² α`; with `√N · 4 (2h + 1)² α ≤ r_G` the same lemma puts the
loops in the domain `𝒪_c` of the Core's average. -/
theorem loopsGood_of_plaqBoundHS {U : Config N n} (hU : U.IsGaugeField) {y : Site n}
    {μ : Fin 4} {h : ℕ} {α : ℝ} (hP : PlaqBoundHS U (RegB y h ∪ RegB (cPlus y μ h) h) α)
    (hα : Real.sqrt N * (4 * (2 * h + 1) ^ 2 * α) < 1) : LoopsGood U y μ h := by
  refine (loopsIn_of_plaqBoundHS hU (le_max_right α 0)
    (hP.mono subset_rfl (le_max_left α 0))).loopsGood fun W hW ↦ hW.trans_lt ?_
  rcases le_total α 0 with h0 | h0
  · rw [max_eq_right h0, mul_zero, mul_zero]
    exact one_pos
  · rwa [max_eq_left h0]

end RelativeAverage

/-! ### The loops of a bond of the Core's average -/

open LatticePaths BlockPaths BlockHolonomies AverageHolo WilsonLoop in
/-- **`lem:average-domain`(i), the loops**: for an odd `L`, if the plaquettes of a gauge
configuration with corners in the two blocks of the bond `c` from `L y` in the direction `μ` are
at most `α ≥ 0`, and `√N · 4L² α ≤ r`, then every loop of `c` lies in the ball of radius `r`:
the configuration lies in `𝒪_c`.  This is `RelativeAverage.loopsIn_of_plaqBoundHS` with
`h = L / 2`, by `Config.avgLoopsAt_iff_loopsIn`. -/
theorem Config.avgLoopsAt_of_plaqBoundHS {n L : ℕ} [NeZero (L * n)] (hL : Odd L)
    {U : Config N (L * n)} (hU : U.IsGaugeField) {r α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r) {μ : Fin 4} {y : Site n}
    (hP : PlaqBoundHS U (RegB (scaleSite L y) (L / 2) ∪
      RegB (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (L / 2)) α) :
    U.AvgLoopsAt r L μ y := by
  refine (Config.avgLoopsAt_iff_loopsIn hL).2
    ((RelativeAverage.loopsIn_of_plaqBoundHS hU hα ?_).mono fun W hW ↦ hW.trans ?_)
  · rwa [RelativeAverage.cPlus, Nat.two_mul_div_two_add_one_of_odd hL]
  · rwa [Nat.two_mul_cast_div_two_add_one_of_odd hL]

namespace WilsonLoop

variable {G : GaugeGroup N} {n : ℕ}

open LatticePaths BlockPaths BlockHolonomies AverageHolo

/-- **`lem:average-domain`(i), the loops**: for an odd `L`, if the plaquettes of a gauge field with
corners in the two blocks of the bond `c` from `L y` in the direction `μ` are at most `α ≥ 0`, and
`√N · 4L² α ≤ r`, then every loop of `c` lies in the ball of radius `r`
(`Config.avgLoopsAt_of_plaqBoundHS`). -/
theorem GField.avgLoopsAt_of_plaqBoundHS {L : ℕ} [NeZero (L * n)] (hL : Odd L)
    (V : GField G (L * n)) {r α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r) (μ : Fin 4) (y : Site n)
    (hP : PlaqBoundHS V.toConfig (RegB (scaleSite L y) (L / 2) ∪
      RegB (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (L / 2)) α) :
    V.toConfig.AvgLoopsAt r L μ y :=
  Config.avgLoopsAt_of_plaqBoundHS hL V.isGaugeField_toConfig hα hsmall hP

@[deprecated GField.avgLoopsAt_of_plaqBoundHS (since := "2026-12-06")]
alias avgLoopsIn_bond_of_plaqBound := GField.avgLoopsAt_of_plaqBoundHS

/-- **`lem:average-domain`(i) on the whole lattice**: if every plaquette of a gauge field satisfies
`|V(∂p) - 1| ≤ α` with `√N · 4L² α ≤ r`, the loops of every bond lie in the ball of radius `r`, so
that every average takes the first branch of `eq:average`. -/
theorem avgLoopsIn_of_plaqDev_le {L : ℕ} [NeZero (L * n)] (hL : Odd L) (V : GField G (L * n))
    {r α : ℝ} (hα : 0 ≤ α) (hsmall : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r)
    (hV : ∀ p, (plaqDev V p : ℝ) ≤ α) : V.toConfig.AvgLoopsIn r L :=
  fun μ y ↦ V.avgLoopsAt_of_plaqBoundHS hL hα hsmall μ y fun ν ρ x _ ↦ hV (x, ν, ρ)

/-! ### The domain read on a support, from bounds on the plaquettes of the averages -/

/-- The deviation of a plaquette of a transported field is that of the transported plaquette. -/
theorem plaqDev_cast {n' : ℕ} [NeZero n] (h : n = n') (V : GField G n)
    (p : Site n' × Fin 4 × Fin 4) :
    plaqDev (V.cast h) p = plaqDev V ((fun σ ↦ ((p.1 σ).val : ZMod n)), p.2) := by
  subst h
  simp only [GField.cast_rfl, ZMod.natCast_zmod_val]

/-- A site lies in the block of a transported centre if and only if its transport lies in the
block of the centre. -/
theorem _root_.CoreLean.BlockHolonomies.mem_regB_cast_iff {n n' : ℕ} [NeZero n] [NeZero n']
    (e : n = n') {y : Site n} {h : ℕ} {z : Site n'} :
    z ∈ RegB (y.cast e) h ↔ z.cast e.symm ∈ RegB y h := by
  subst e
  rfl

/-- The sites of the blocks `B(c₋) ∪ B(c₊)` in the form of `CoreLean.BlockHolonomies.RegB` lie in
the two blocks of the bond. -/
theorem blockPair_of_mem_regB {L p : ℕ} (hL : Odd L) [NeZero p] [NeZero (L * p)]
    (hn : 2 * L + 2 ≤ L * p) {μ : Fin 4} {y : Site p} {z : Site (L * p)}
    (hz : z ∈ RegB (scaleSite L y) (L / 2) ∪
      RegB (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (L / 2)) :
    blockPair L μ y z := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  have hn2 : 4 * h + 2 ≤ (2 * h + 1) * p := by omega
  unfold blockPair
  rw [hh] at hz ⊢
  rcases hz with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact Or.inl (AxialReference.bm_ofs hn2 hv)
  · right
    rw [ofs_ofs]
    exact AxialReference.bp_ofs hn2 (AxialReference.inP_shift hv)

/-- A site of the block `B(L y)` of half-width `L/2`, in the form of
`CoreLean.BlockHolonomies.RegB`, lies in the block of `y`, for odd `L`. -/
theorem blockIdx_of_mem_regB {L p : ℕ} (hL : Odd L) [NeZero p] [NeZero (L * p)]
    (hn : 2 * L + 2 ≤ L * p) {y : Site p} {z : Site (L * p)}
    (hz : z ∈ RegB (scaleSite L y) (L / 2)) (σ : Fin 4) : blockIdx L p (z σ) = y σ := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  rw [hh] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  exact blockIdx_of_bm (AxialReference.bm_ofs (by omega) hv) σ

/-- The constant `α_M = r_G/(8√N L²)` of `lem:average-domain` (Core, the proof of
`lem:average-domain`), for a number `r` in the role of `r_G`: plaquettes at most
`α ≤ α_M` in the blocks of a bond put the loops of the bond in the ball of radius `r_G`
(`CoreLean.WilsonLoop.sqrt_mul_le_of_le_avgDomainConst` with
`CoreLean.WilsonLoop.GField.avgLoopsAt_of_plaqBoundHS`).  It depends on `N`, `r` and `L` only. -/
def avgDomainConst (N : ℕ) (r : ℝ) (L : ℕ) : ℝ :=
  r / (8 * Real.sqrt N * (L : ℝ) ^ 2)

theorem avgDomainConst_pos [NeZero N] {r : ℝ} (hr : 0 < r) {L : ℕ} (hL : 0 < L) :
    0 < avgDomainConst N r L := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  exact div_pos hr (by positivity)

/-- `α ≤ α_M` means `√N · 8L² α ≤ r_G`, for `N, L > 0`. -/
theorem sqrt_mul_eight_mul_le_of_le_avgDomainConst [NeZero N] {r α : ℝ} {L : ℕ} (hL : 0 < L)
    (hα : α ≤ avgDomainConst N r L) : Real.sqrt N * (8 * (L : ℝ) ^ 2 * α) ≤ r := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.sqrt N * (L : ℝ) ^ 2)).1 hα
  linarith

/-- Below `α_M` the bound of `lem:average-domain`(i) applies: `√N · 4L² α ≤ r_G` for
`α ≤ α_M` (the Core's proof has `√N · 4L² α ≤ r_G/2`). -/
theorem sqrt_mul_le_of_le_avgDomainConst {r α : ℝ} (hr : 0 ≤ r) {L : ℕ}
    (hα : α ≤ avgDomainConst N r L) : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r := by
  rcases (by positivity : 0 ≤ Real.sqrt N * (L : ℝ) ^ 2).eq_or_lt with h | h
  · rw [show Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) = 4 * α * (Real.sqrt N * (L : ℝ) ^ 2) by ring,
      ← h, mul_zero]
    exact hr
  · have h8 : α * (8 * Real.sqrt N * (L : ℝ) ^ 2) ≤ r :=
      (le_div_iff₀ (by linarith)).1 hα
    nlinarith

/-- **The plaquettes on a set of sites whose centres lie in `W`**: if the plaquettes of a gauge
field `V` of `T^{(i)}` whose corners are centres in `W` are at most `α`, then so are the
plaquettes of `V` with corners in any set `Y` of sites of `T^{(i)}` whose centres lie in `W`
(upstream's `CoreLean.BlockHolonomies.PlaqBoundHS`). -/
theorem Scales.plaqBoundHS_of_forall_centre_mem (S : Scales) {W : Finset (Site S.size)} {i : ℕ}
    (hi : i ≤ S.k) {V : GField G (S.cellNum i)} {α : ℝ} {Y : Set (Site (S.cellNum i))}
    (hY : ∀ w ∈ Y, (S.cells i hi).centre w ∈ W)
    (hP : ∀ p : Site (S.cellNum i) × Fin 4 × Fin 4,
      DomainSeq.plaqCornerSites i hi p ⊆ W → (plaqDev V p : ℝ) ≤ α) :
    PlaqBoundHS V.toConfig Y α := by
  intro μ ν x ⟨h1, h2, h3, h4⟩
  refine hP (x, μ, ν) ?_
  simp only [DomainSeq.plaqCornerSites, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨hY _ h1, hY _ h2, hY _ h3, hY _ h4⟩

/-- **The plaquettes of the two blocks of a bond of `T^{(i+1)}`, from the plaquettes on a union
of cells**: let `W` be a union of cells of `T^{(j)}`, `i + 1 ≤ j`, and let both ends of a bond `c`
of `T^{(i+1)}` be centres in `W`.  If the plaquettes of a gauge field `V` of `T^{(i)}` whose
corners are centres in `W` are at most `α`, then so are the plaquettes of `V`, read on the unit
lattice of `T^{(i+1)}`, with corners in the two blocks `B(c₋) ∪ B(c₊)` of `c` (`blockPair`). -/
theorem Scales.plaqBoundHS_cast_blockPair_of_plaqDev_le (S : Scales) {W : Finset (Site S.size)}
    {j : ℕ} (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j)
    {V : GField G (S.cellNum i)} {α : ℝ} (μ : Fin 4) (y : Site (S.cellNum (i + 1)))
    (hy : (S.cells (i + 1) (by omega)).centre y ∈ W)
    (hy' : (S.cells (i + 1) (by omega)).centre (y + unit _ μ) ∈ W)
    (hP : ∀ p : Site (S.cellNum i) × Fin 4 × Fin 4,
      DomainSeq.plaqCornerSites i (by omega) p ⊆ W → (plaqDev V p : ℝ) ≤ α) :
    PlaqBoundHS (V.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig
      {z | blockPair S.L μ y z} α := by
  have h2 : S.L * S.cellNum (i + 1) = S.cellNum i := S.L_mul_cellNum_succ (by omega)
  have hc : ∀ z, blockPair S.L μ y z →
      (S.cells i (by omega)).centre (fun σ ↦ ((z σ).val : ZMod (S.cellNum i))) ∈ W :=
    fun z hz ↦ S.centre_natCast_val_mem hj hW (by omega) hy hy' hz
  intro ν ρ x ⟨h1, h2', h3, h4⟩
  change (plaqDev _ (x, ν, ρ) : ℝ) ≤ α
  rw [plaqDev_cast h2.symm]
  refine hP _ fun z hz ↦ ?_
  simp only [DomainSeq.plaqCornerSites, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact hc x h1
  · convert hc _ h2' using 2
    exact congrArg _ (natCast_val_add_unit h2 x ν).symm
  · convert hc _ h3 using 2
    exact congrArg _ (natCast_val_add_unit h2 x ρ).symm
  · convert hc _ h4 using 2
    refine congrArg _ ?_
    rw [natCast_val_add_unit h2, natCast_val_add_unit h2]
    rfl

/-- **`lem:average-domain`(i) at a bond of `T^{(i+1)}`, from the plaquettes on a union of
cells**: let `W` be a union of cells of `T^{(j)}`, `i + 1 ≤ j`, and let both ends of a bond `c` of
`T^{(i+1)}` be centres in `W`.  If the plaquettes of a gauge field `V` of `T^{(i)}` whose corners
are centres in `W` are at most `α ≥ 0`, with `√N · 4L² α ≤ r`, then the loops of `c` lie in the
ball of radius `r`: `V ∈ 𝒪_c`. -/
theorem Scales.avgLoopsAt_of_plaqDev_le (S : Scales) {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j)
    {V : GField G (S.cellNum i)} {r α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α) ≤ r) (μ : Fin 4)
    (y : Site (S.cellNum (i + 1))) (hy : (S.cells (i + 1) (by omega)).centre y ∈ W)
    (hy' : (S.cells (i + 1) (by omega)).centre (y + unit _ μ) ∈ W)
    (hP : ∀ p : Site (S.cellNum i) × Fin 4 × Fin 4,
      DomainSeq.plaqCornerSites i (by omega) p ⊆ W → (plaqDev V p : ℝ) ≤ α) :
    (V.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig.AvgLoopsAt r S.L μ y :=
  GField.avgLoopsAt_of_plaqBoundHS S.odd_L _ hα hsmall μ y
    ((S.plaqBoundHS_cast_blockPair_of_plaqDev_le hj hW hij μ y hy hy' hP).mono
      (fun _ hz ↦ blockPair_of_mem_regB S.odd_L (S.two_mul_L_add_two_le (by omega)) hz) le_rfl)

variable [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- **The domain read on a support from bounds on the plaquettes of the averages**
(`lem:average-domain`(i) at every order): let `W` be a union of cells of `T^{(j)}`.  If,
for every order `i < j`, the plaquettes of `M^i(U)` whose corners are centres in `W` are at most
`α_i` with `√N · 4L² α_i ≤ r_G`, then `U ∈ fineAvgDomainOn W j`: at every bond of `T^{(i+1)}` with
both ends in `W`, the loops of the average of order `i + 1` lie in the ball.  The bounds on the
plaquettes of `M^i(U)` are those of `prop:regular-averages`(ii)
(`CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_cells`). -/
theorem mem_fineAvgDomainOn_of_plaqDev_le {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {V : GField G S.size} {α : ℕ → ℝ} (hα : ∀ i < j, 0 ≤ α i)
    (hsmall : ∀ i < j, Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α i) ≤ r)
    (hP : ∀ i (hi : i < j) (p : Site (S.cellNum i) × Fin 4 × Fin 4),
      DomainSeq.plaqCornerSites i (by omega) p ⊆ W →
        (plaqDev (fieldAverage S hr i (by omega) V) p : ℝ) ≤ α i) :
    V ∈ fineAvgDomainOn S hr W j hj :=
  fun i hi μ y hy hy' ↦ S.avgLoopsAt_of_plaqDev_le hj hW (by omega) (hα i hi) (hsmall i hi) μ y
    hy hy' (hP i hi)

omit [CompactSpace G.carrier] in
/-- **The plaquettes of a regular field on `Ω_j`** (`def:regular-fields`(i)): the plaquettes
of a field of `𝔘_W(α)`, `α ≥ 0`, with corners in `W ∩ Ω_j`, of either orientation and for any
background, are at most `α (a₀/a_j)²`. -/
theorem plaqDev_extend_le_of_mem_regularFields {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) {W : Finset (Site S.size)} (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α)
    {U : SupportField G W} (hU : U ∈ regularFields D W hG α) (B : GField G S.size) {j : ℕ}
    (hj : j ≤ S.k) {x : Site S.size} {ν ρ : Fin 4} (hx : plaqCorners x ν ρ ⊆ W ∩ D.Ω j) :
    (plaqDev (U.extend B) (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 := by
  refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun p hp ↦ ?_) hx
  rw [SupportField.plaqDev_extend_congr B 1 U (plaquettesIn_mono Finset.inter_subset_left hp)]
  exact hU.1 j hj p hp

omit [CompactSpace G.carrier] in
/-- **The plaquettes of a field of the torus in `𝔘(α)` on `Ω_j`** (`def:regular-fields`(i), the
support `W = 𝕋`): the plaquettes of a gauge field `U` of the torus whose restriction lies in
`𝔘(α)`, `α ≥ 0`, with corners in `Ω_j`, are at most `α (a₀/a_j)²`. -/
theorem plaqDev_le_of_restrict_mem_regularFields_univ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) {U : GField G S.size}
    (hU : SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ hG α) {j : ℕ}
    (hj : j ≤ S.k) {x : Site S.size} {ν ρ : Fin 4} (hx : plaqCorners x ν ρ ⊆ D.Ω j) :
    (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 := by
  simpa only [SupportField.extend_restrict] using plaqDev_extend_le_of_mem_regularFields S D hG hα
    hU U hj (Finset.subset_inter (Finset.subset_univ _) hx)

/-- The centre of a point of `T^{(0)}` is the point. -/
theorem Scales.centre_cells_zero (z : Site (S.cellNum 0)) :
    (S.cells 0 (Nat.zero_le _)).centre z = fun σ ↦ ((z σ).val : ZMod S.size) := by
  funext σ
  simp only [CubeGrid.centre, Scales.cells, blockCtr, Scales.grid_side, pow_zero, one_mul]
  rfl

/-- The centre of the point of `T^{(0)}` with the coordinates of a fine site (cast along
`S.cellNum 0 = S.size`, `Scales.cellNum_zero`) is that site. -/
theorem Scales.centre_cells_zero_cast (x : Site S.size) :
    (S.cells 0 (Nat.zero_le _)).centre (x.cast S.cellNum_zero.symm) = x :=
  (S.centre_cells_zero _).trans (funext fun σ ↦ by simp)

end WilsonLoop

end CoreLean
