module

public import CoreLean.WilsonLoop.Core.BallCubes
public import CoreLean.WilsonLoop.Core.JacobianTermHolomorphy
public import CoreLean.WilsonLoop.Core.StraightAverages

@[expose] public section

/-!
# The Jacobian as a sum over polymers — `lem:pair-terms`, `eq:jacobian-polymer`

The Core's `lem:pair-terms` (`Continuum Limit Drafts/BALABAN_CORE.tex`) distributes the numbers
`𝗓_c` of `lem:jacobian-factor`, one for each positive bond `c` of `T^{(n+1)}`, over the polymers
of `π_{n+1}`: `X_c` is the union of the cubes of `π_{n+1}` which contain a point within the
`ℓ^∞`-distance `M a_n` of `c_-`, and

`𝖹(X) = Σ_{c : X_c = X} 𝗓_c`   (`eq:jacobian-polymer`).

With the determinant terms `𝖤^d(X)` of `lem:determinant-polymers`
(`Core/DeterminantPolymerTerms.lean`), `(𝖤^d + 𝖹)/N_X` is the family of order zero of the step.

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.jacobianCubes L g M c`: the set `X_c`, for a grid `g` of the
  lattice `T^{(n)}` with `L * m` sites per side (the cubes of `π_{n+1}`, of side `L M` in units of
  `a_n`) and a positive bond `c` of the lattice `T^{(n+1)}` with `m` sites per side.
* `CoreLean.WilsonLoop.jacobianPolymerTerm hG r L g M X V`: `𝖹(X)` at the configuration `V` of
  `T^{(n)}`, the average `M^n(𝐔)` of the pair.

## Main statements

* `CubeGrid.isConn_jacobianCubes`, `CubeGrid.card_jacobianCubes_le`,
  `CubeGrid.linSize_jacobianCubes_le`: **`lem:pair-terms`(i), the sets**: `X_c` is a polymer of at
  most `2⁴` cubes with `d_{n+1}(X_c) ≤ 15`.
* `CubeGrid.mem_unionSites_jacobianCubes_of_blockPair`: the two blocks of `c` lie in `X_c`.
* `sum_jacobianPolymerTerm`, `sum_domains_jacobianPolymerTerm`: `Σ_X 𝖹(X) = Σ_c 𝗓_c`, over all
  the unions of cubes or over the polymers.
* `norm_jacobianPolymerTerm_le`: **`lem:pair-terms`(ii), `eq:pair-terms-bounds`**:
  `|𝖹(X)| ≤ 22 d (M + 1)⁴`, `d = dim 𝔤`, from the sharper `(64/3) d M⁴`
  (`norm_jacobianPolymerTerm_le_mul_pow`).
* `jacobianPolymerTerm_eq_zero_of_lt`, `isConn_of_jacobianPolymerTerm_ne_zero`,
  `card_le_of_jacobianPolymerTerm_ne_zero`, `linSize_le_of_jacobianPolymerTerm_ne_zero`:
  **`lem:pair-terms`(ii)**: `𝖹(X) = 0` unless `X` is a polymer of at most `2⁴` cubes with
  `d_{n+1}(X) ≤ 15`.
* `jacobianPolymerTerm_congr_config`: `𝖹(X)` depends on the configuration in `X` only.
* `jacobianPolymerTerm_gauge`: **`lem:pair-terms`(ii), the invariance**: `𝖹(X)` is invariant under
  the gauge transformations with values in `G` at the sites of `X`.
* `differentiableOn_jacobianPolymerTerm_moveC`: **`lem:pair-terms`(i), (ii), the holomorphy, at
  the configuration**: `A ↦ 𝖹(X; e^{iA} V)` is holomorphic near the real configurations, with the
  constant `jacobianHoloRadius r L` of `lem:jacobian-factor`(iii).

## Implementation notes

* **The configuration.**  The Core's `𝗓_c(𝐔) = 𝗓_c(M^n(𝐔))` is a function of the pair through the
  average `V = M^n(𝐔)` on `T^{(n)}`; `jacobianPolymerTerm` is defined at `V`, as `jacobianTerm` is.
  The invariance and the holomorphy of the Core's `𝖹(X; ·)` on the pair space `𝔓_X` follow from the
  statements here by the covariance of the average (`lem:average`(iii)) and the holomorphy of
  `M^n(e^{i a_0 A'} U)` in `A'` (`lem:unit-objects`); they are left to the unit which forms the
  family of order zero.
* **The lattices.**  The cubes of `π_{n+1}` are those of a grid `g : CubeGrid (L * m)` of `T^{(n)}`,
  in units of `a_n`, and the bonds `c : Fin 4 × Site m` are the positive bonds of `T^{(n+1)}`,
  `c_- = c.2` read on `T^{(n)}` as `scaleSite L c.2` (`L y`).  The polymers are `Finset g.Idx`,
  `Finset (Fin 4 → ZMod k)` for `k` cubes per direction, the type of the polymers of `𝖤^d(X)`.
* **The count of the bonds.**  A cube of side `L M a_n` contains `M⁴` points of `T^{(n+1)}` in the
  model, where each site lies in exactly one cube (the Core counts `(M + 1)⁴` points of the closed
  cube); so at most `4 · 2⁴ M⁴` bonds have `X_c = X`, and `(64/3) d M⁴ ≤ 22 d (M + 1)⁴`.
* **The radius.**  The bound on the number of cubes of `X_c` needs `2M < L M`, the side of the
  cubes; the invariance needs `⌊L/2⌋ ≤ M`, for the first end `z_c` of the central bond to lie in
  `X_c`; the locality needs `L ≤ M`, for the two blocks of `c` to lie in `X_c`.  All hold in the
  Core's setting, where `L ≥ 3` is odd (the global setting of the Core) and `M ≥ L`
  (`def:parameter-operators`(i)).
* **Not yet here.**  The grid-map covariance `lem:pair-terms`(iii); the passage from the pair space
  `𝔓_{X_c}` to the hypotheses of `lem:jacobian-factor` at `c` (`IsRealNearTrivial`); and the forms
  on the pair space of the locality, the invariance and the holomorphy.

## References

* Core, `lem:pair-terms` and its proof, `eq:jacobian-polymer`, `eq:pair-terms-bounds`,
  `lem:jacobian-factor`(ii), (iii), (v).
-/

open Finset Module

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The sets `X_c` -/

/-- **The first end of the central bond is within `⌊L/2⌋` of `c_-`**: `z_c = L y + ⌊L/2⌋ e_μ`. -/
theorem dinf_unitCentralBond_snd_scaleSite_le {L m : ℕ} [NeZero (L * m)] (c : Fin 4 × Site m) :
    dinf (unitCentralBond L c).2 (scaleSite L c.2) ≤ L / 2 := by
  refine dinf_le_iff.2 fun σ ↦ ?_
  rw [unitCentralBond_snd_apply]
  change cd ((blockCtr L (c.2 σ) : ZMod (L * m)) + _ - blockCtr L (c.2 σ)) ≤ L / 2
  rw [add_sub_cancel_left]
  refine (cd_intCast_le _).trans ?_
  split_ifs
  · rw [Int.natAbs_natCast]
  · simp

namespace CubeGrid

variable {L m : ℕ} [NeZero (L * m)] (g : CubeGrid (L * m))

variable (L) in
/-- **The set `X_c`** (Core, `lem:pair-terms`): the union of the cubes of `π_{n+1}` which contain a
point within the `ℓ^∞`-distance `M a_n` of `c_-`.  Here `g` is the grid of the cubes of
`π_{n+1}` on the lattice `T^{(n)}` with `L * m` sites per side, `c` a positive bond of the lattice
`T^{(n+1)}` with `m` sites per side, and `c_-` read on `T^{(n)}` is `L c_-` (`scaleSite`); the
cubes are those which meet the ball of radius `M` about it (`ballCubes`). -/
def jacobianCubes (M : ℕ) (c : Fin 4 × Site m) : Finset g.Idx :=
  g.ballCubes (scaleSite L c.2) M

variable {g} {M : ℕ}

/-- The cube of the first end of `c` lies in `X_c`. -/
theorem cubeOf_mem_jacobianCubes (c : Fin 4 × Site m) :
    g.cubeOf (scaleSite L c.2) ∈ g.jacobianCubes L M c :=
  cubeOf_self_mem_ballCubes

/-- The sites within `M` of `c_-` lie in `X_c`. -/
theorem mem_unionSites_jacobianCubes {c : Fin 4 × Site m} {x : Site (L * m)}
    (h : dinf x (scaleSite L c.2) ≤ M) : x ∈ g.unionSites (g.jacobianCubes L M c) :=
  mem_unionSites_ballCubes h

/-- **`X_c` is a polymer** (Core, `lem:pair-terms`(i)). -/
theorem isConn_jacobianCubes (c : Fin 4 × Site m) : Cubes.IsConn (g.jacobianCubes L M c) :=
  isConn_ballCubes

/-- **`X_c` has at most `2⁴` cubes** (Core, `lem:pair-terms`(i)), for `2M` less than the side of
the cubes. -/
theorem card_jacobianCubes_le (hM : 2 * M < g.side) (c : Fin 4 × Site m) :
    #(g.jacobianCubes L M c) ≤ 2 ^ 4 :=
  card_ballCubes_le hM

/-- **`d_{n+1}(X_c) ≤ 15`** (Core, `lem:pair-terms`(i)), for `2M` less than the side of the
cubes. -/
theorem linSize_jacobianCubes_le (hM : 2 * M < g.side) (c : Fin 4 × Site m) :
    g.linSize (g.jacobianCubes L M c) ≤ 15 :=
  linSize_ballCubes_le hM

/-! ### The cubes of the points of the coarse lattice -/

variable [NeZero m]

/-- **The cube of `L y` is the cube of `y` for the grid read on the coarse lattice**: for a grid of
side `L M` on the lattice with `L * m` sites per side, the cube of the site `L y` is the cube of
`y` in the grid of side `M` with the same cubes on the lattice with `m` sites per side
(`CubeGrid.coarsen`). -/
theorem cubeOf_scaleSite (hs : g.side = L * M) (y : Site m) :
    g.cubeOf (scaleSite L y) =
      (g.coarsen L M (Nat.pos_of_mul_pos_right (hs ▸ g.side_pos)) rfl hs).cubeOf y := by
  have hodd := Nat.odd_mul.1 (hs ▸ g.odd_side)
  have h' : M * g.num = m :=
    (g.coarsen L M (Nat.pos_of_mul_pos_right (hs ▸ g.side_pos)) rfl hs).side_mul_num
  funext μ
  simp only [cubeOf, coarsen]
  rw [hs, ← blockIdx_blockIdx rfl h' hodd.1 hodd.2]
  exact congrArg _ (blockIdx_blockCtr rfl hodd.1 (y μ))

/-- **The bonds with first end in a union of cubes**: for a grid of side `L M`, the positive bonds
`c` of the coarse lattice with `L c_-` in a union `X` of `k` cubes are `4 M⁴ k`, each cube
containing `M⁴` points of the coarse lattice. -/
theorem card_filter_cubeOf_scaleSite_mem (hs : g.side = L * M) (X : Finset g.Idx) :
    #{c : Fin 4 × Site m | g.cubeOf (scaleSite L c.2) ∈ X} = 4 * (#X * M ^ 4) := by
  have h0 : 0 < L := Nat.pos_of_mul_pos_right (hs ▸ g.side_pos)
  have e : ({c : Fin 4 × Site m | g.cubeOf (scaleSite L c.2) ∈ X} : Finset _) =
      (univ : Finset (Fin 4)) ×ˢ (g.coarsen L M h0 rfl hs).unionSites X := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_product]
    rw [cubeOf_scaleSite hs]
    exact (CubeGrid.mem_unionSites (g := g.coarsen L M h0 rfl hs)).symm
  rw [e, card_product, card_univ, Fintype.card_fin]
  exact congrArg (4 * ·) (card_unionSites (g := g.coarsen L M h0 rfl hs) X)

/-- **The cells of the ends of `c` lie in `X_c`**: for a grid of side `L M` with `L ≤ M`, a site
`w` of the lattice `T^{(n)}` whose block of side `L` (`blockIdx`) is `c_-` or `c_+` lies in `X_c`.
A cube of side `L M` is a union of blocks of side `L` (`blockIdx_blockIdx`), so the cube of `w` is
that of `L c_±`, within `L ≤ M` of `L c_-`. -/
theorem mem_unionSites_jacobianCubes_of_blockIdx (hs : g.side = L * M) (hLM : L ≤ M)
    {c : Fin 4 × Site m} {w : Site (L * m)}
    (hw : (∀ σ, blockIdx L m (w σ) = c.2 σ) ∨ ∀ σ, blockIdx L m (w σ) = (c.2 + unit m c.1) σ) :
    w ∈ g.unionSites (g.jacobianCubes L M c) := by
  have hodd := Nat.odd_mul.1 (hs ▸ g.odd_side)
  have h' : M * g.num = m :=
    (g.coarsen L M (Nat.pos_of_mul_pos_right (hs ▸ g.side_pos)) rfl hs).side_mul_num
  -- the blocks of side `L`, a grid of `T^{(n)}` whose centres are the points `L y`
  let b : CubeGrid (L * m) := ⟨L, m, hodd.1, rfl⟩
  have e : g.cubeOf w = g.cubeOf (scaleSite L (b.cubeOf w)) := by
    rw [cubeOf_scaleSite hs]
    funext μ
    simp only [cubeOf, coarsen]
    rw [hs, blockIdx_blockIdx rfl h' hodd.1 hodd.2]
  rw [mem_unionSites, e]
  refine cubeOf_mem_ballCubes ?_
  rcases hw with h | h
  · rw [show b.cubeOf w = c.2 from funext h, dinf_self]
    exact Nat.zero_le _
  · rw [show b.cubeOf w = c.2 + unit m c.1 from funext h, dinf_comm]
    exact (b.dinf_centre_add_unit_le c.2 c.1).trans hLM

/-- **The two blocks of `c` lie in `X_c`** (Core, `lem:pair-terms`, the locality of `𝗓_c` on
`X_c`): for a grid of side `L M` with `L ≤ M`, the sites of the blocks `B(c_-) ∪ B(c_+)` of the
lattice `T^{(n)}` (`blockPair`) lie in `X_c` (`mem_unionSites_jacobianCubes_of_blockIdx`). -/
theorem mem_unionSites_jacobianCubes_of_blockPair (hs : g.side = L * M) (hLM : L ≤ M)
    {c : Fin 4 × Site m} {w : Site (L * m)} (hw : blockPair L c.1 c.2 w) :
    w ∈ g.unionSites (g.jacobianCubes L M c) :=
  mem_unionSites_jacobianCubes_of_blockIdx hs hLM
    (blockIdx_of_blockPair (Nat.odd_mul.1 (hs ▸ g.odd_side)).1 hw)

end CubeGrid

/-! ### The polymer terms `𝖹(X)` -/

section Term

variable {G : GaugeGroup N} (hG : G.LieInput) (r : ℝ) (L : ℕ) {m : ℕ} [NeZero m]
  [NeZero (L * m)] (g : CubeGrid (L * m)) (M : ℕ)

/-- **The Jacobian term `𝖹(X)` of a polymer** (Core, `eq:jacobian-polymer`):
`𝖹(X) = Σ_{c : X_c = X} 𝗓_c`, the sum over the positive bonds `c` of `T^{(n+1)}` with
`X_c = X` (`CubeGrid.jacobianCubes`) of the numbers `𝗓_c` of `lem:jacobian-factor`
(`jacobianTerm`) at the configuration `V = M^n(𝐔)` of `T^{(n)}`. -/
def jacobianPolymerTerm (X : Finset g.Idx) (V : Config N (L * m)) : ℂ :=
  ∑ c with g.jacobianCubes L M c = X, jacobianTerm hG r L V c

variable {hG r L g M} {X : Finset g.Idx} {V : Config N (L * m)}

theorem jacobianPolymerTerm_def :
    jacobianPolymerTerm hG r L g M X V =
      ∑ c with g.jacobianCubes L M c = X, jacobianTerm hG r L V c :=
  rfl

/-- `𝖹(X) = 0` if `X` is no `X_c`. -/
theorem jacobianPolymerTerm_eq_zero_of_forall_ne (h : ∀ c, g.jacobianCubes L M c ≠ X) :
    jacobianPolymerTerm hG r L g M X V = 0 := by
  rw [jacobianPolymerTerm_def, filter_false_of_mem fun c _ ↦ h c, sum_empty]

/-- A polymer with `𝖹(X) ≠ 0` is a set `X_c`. -/
theorem exists_jacobianCubes_eq_of_ne_zero (h : jacobianPolymerTerm hG r L g M X V ≠ 0) :
    ∃ c, g.jacobianCubes L M c = X := by
  by_contra! h'
  exact h (jacobianPolymerTerm_eq_zero_of_forall_ne h')

/-- **`𝖹(X) = 0` unless `X` is a polymer** (Core, `lem:pair-terms`(ii), by (i)). -/
theorem isConn_of_jacobianPolymerTerm_ne_zero (h : jacobianPolymerTerm hG r L g M X V ≠ 0) :
    Cubes.IsConn X := by
  obtain ⟨c, rfl⟩ := exists_jacobianCubes_eq_of_ne_zero h
  exact CubeGrid.isConn_jacobianCubes c

/-- **`𝖹(X) = 0` unless `X` has at most `2⁴` cubes** (Core, `lem:pair-terms`(ii), by (i)): for
`2M` less than the side of the cubes. -/
theorem card_le_of_jacobianPolymerTerm_ne_zero (hM : 2 * M < g.side)
    (h : jacobianPolymerTerm hG r L g M X V ≠ 0) : #X ≤ 2 ^ 4 := by
  obtain ⟨c, rfl⟩ := exists_jacobianCubes_eq_of_ne_zero h
  exact CubeGrid.card_jacobianCubes_le hM c

/-- **`𝖹(X) = 0` unless `d_{n+1}(X) ≤ 15`** (Core, `lem:pair-terms`(ii), by (i)): for `2M` less
than the side of the cubes. -/
theorem linSize_le_of_jacobianPolymerTerm_ne_zero (hM : 2 * M < g.side)
    (h : jacobianPolymerTerm hG r L g M X V ≠ 0) : g.linSize X ≤ 15 := by
  obtain ⟨c, rfl⟩ := exists_jacobianCubes_eq_of_ne_zero h
  exact CubeGrid.linSize_jacobianCubes_le hM c

/-- **`𝖹(X) = 0` unless `d_{n+1}(X) ≤ 15`** (Core, `lem:pair-terms`(ii)). -/
theorem jacobianPolymerTerm_eq_zero_of_lt (hM : 2 * M < g.side) (h : 15 < g.linSize X) :
    jacobianPolymerTerm hG r L g M X V = 0 := by
  by_contra h'
  exact h.not_ge (linSize_le_of_jacobianPolymerTerm_ne_zero hM h')

variable (hG r L g M V) in
/-- **The terms `𝖹(X)` sum to the sum of the numbers `𝗓_c`** (Core, `eq:jacobian-polymer`, each
bond `c` being counted in exactly one `X = X_c`): `Σ_X 𝖹(X) = Σ_c 𝗓_c`, the sum over all the
unions `X` of cubes. -/
theorem sum_jacobianPolymerTerm :
    ∑ X, jacobianPolymerTerm hG r L g M X V = ∑ c, jacobianTerm hG r L V c :=
  sum_fiberwise univ (g.jacobianCubes L M) _

/-- **The terms `𝖹(X)` of the polymers sum to the sum of the numbers `𝗓_c`** (Core,
`eq:jacobian-polymer`, `lem:pair-terms`(i)): `Σ_X 𝖹(X) = Σ_c 𝗓_c` with the sum over the polymers
`X` of `π_{n+1}` (`Cubes.domains`), the other unions contributing nothing. -/
theorem sum_domains_jacobianPolymerTerm :
    ∑ X ∈ Cubes.domains g.num, jacobianPolymerTerm hG r L g M X V =
      ∑ c, jacobianTerm hG r L V c := by
  rw [← sum_jacobianPolymerTerm]
  exact sum_subset (subset_univ _) fun X _ hX ↦ by_contra fun h ↦
    hX (Cubes.mem_domains.2 (isConn_of_jacobianPolymerTerm_ne_zero h))

/-- **The bound `|𝖹(X)| ≤ (64/3) d M⁴`** (Core, the proof of `lem:pair-terms`(ii)), `d = dim 𝔤`,
for the cubes of `π_{n+1}` of side `L M`, `L ≥ 3`: a nonzero `𝖹(X)` has `X = X_c`, of at most `2⁴`
cubes, the bonds with `X_c = X` have their first ends in `X`, at most `4 · 2⁴ M⁴` of them
(`CubeGrid.card_filter_cubeOf_scaleSite_mem`), and `|𝗓_c| ≤ d/3` (`norm_jacobianTerm_le`,
`lem:jacobian-factor`(ii)). -/
theorem norm_jacobianPolymerTerm_le_mul_pow (hs : g.side = L * M) (hL : 3 ≤ L) :
    ‖jacobianPolymerTerm hG r L g M X V‖ ≤ 64 / 3 * finrank ℝ (LieSpace hG) * M ^ 4 := by
  by_cases hX : ∃ c, g.jacobianCubes L M c = X
  swap
  · rw [jacobianPolymerTerm_eq_zero_of_forall_ne (not_exists.1 hX), norm_zero]
    positivity
  obtain ⟨c₀, hc₀⟩ := hX
  have hM0 : 0 < M := Nat.pos_of_mul_pos_left (hs ▸ g.side_pos)
  have h2M : 2 * M < g.side := by rw [hs]; nlinarith
  -- the count of the bonds with `X_c = X`
  have hcard : #{c | g.jacobianCubes L M c = X} ≤ 4 * (2 ^ 4 * M ^ 4) := by
    calc #{c | g.jacobianCubes L M c = X}
        ≤ #{c : Fin 4 × Site m | g.cubeOf (scaleSite L c.2) ∈ X} := card_le_card fun c hc ↦ by
          simp only [mem_filter, mem_univ, true_and] at hc ⊢
          exact hc ▸ CubeGrid.cubeOf_mem_jacobianCubes c
      _ = 4 * (#X * M ^ 4) := CubeGrid.card_filter_cubeOf_scaleSite_mem hs X
      _ ≤ 4 * (2 ^ 4 * M ^ 4) := by
          gcongr
          exact hc₀ ▸ CubeGrid.card_jacobianCubes_le h2M c₀
  have hcard' : (#{c | g.jacobianCubes L M c = X} : ℝ) ≤ 64 * (M : ℝ) ^ 4 := by
    have := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at this
    linarith
  calc ‖jacobianPolymerTerm hG r L g M X V‖
      ≤ ∑ c with g.jacobianCubes L M c = X, ‖jacobianTerm hG r L V c‖ := norm_sum_le _ _
    _ ≤ #{c | g.jacobianCubes L M c = X} • (finrank ℝ (LieSpace hG) / 3 : ℝ) :=
        sum_le_card_nsmul _ _ _ fun c _ ↦ norm_jacobianTerm_le hG
    _ ≤ 64 * (M : ℝ) ^ 4 * (finrank ℝ (LieSpace hG) / 3) := by
        rw [nsmul_eq_mul]
        gcongr
    _ = 64 / 3 * finrank ℝ (LieSpace hG) * M ^ 4 := by ring

/-- **The bound `|𝖹(X)| ≤ 22 d (M + 1)⁴`** (Core, `lem:pair-terms`(ii), `eq:pair-terms-bounds`),
`d = dim 𝔤`, for the cubes of `π_{n+1}` of side `L M`, `L ≥ 3`: the Core's form of
`norm_jacobianPolymerTerm_le_mul_pow`, `64/3 ≤ 22`. -/
theorem norm_jacobianPolymerTerm_le (hs : g.side = L * M) (hL : 3 ≤ L) :
    ‖jacobianPolymerTerm hG r L g M X V‖ ≤ 22 * finrank ℝ (LieSpace hG) * (M + 1) ^ 4 := by
  refine (norm_jacobianPolymerTerm_le_mul_pow hs hL).trans ?_
  have hd : (0 : ℝ) ≤ finrank ℝ (LieSpace hG) := Nat.cast_nonneg _
  have : (M : ℝ) ^ 4 ≤ ((M : ℝ) + 1) ^ 4 := by gcongr; linarith
  nlinarith [pow_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) 4]

/-- **Locality of `𝖹(X)`** (Core, `lem:pair-terms`, the polymer function `𝖹(X)` depending on the
configuration in `X` only, from the locality of `𝗓_c`, `jacobianTerm_congr_config`): for a grid of
side `L M` with `L ≤ M`, two configurations of `T^{(n)}` which agree on the bonds with both ends
in `X` have the same `𝖹(X)`.  The blocks of each bond `c` with `X_c = X` lie in `X`
(`CubeGrid.mem_unionSites_jacobianCubes_of_blockPair`). -/
theorem jacobianPolymerTerm_congr_config (hs : g.side = L * M) (hLM : L ≤ M) (hm : 2 ≤ m)
    {V' : Config N (L * m)}
    (h : ∀ σ x, x ∈ g.unionSites X → x + unit _ σ ∈ g.unionSites X → V σ x = V' σ x) :
    jacobianPolymerTerm hG r L g M X V = jacobianPolymerTerm hG r L g M X V' := by
  have hL := (Nat.odd_mul.1 (hs ▸ g.odd_side)).1
  refine sum_congr rfl fun c hc ↦ jacobianTerm_congr_config hG hL hm fun σ x hx hx' ↦ ?_
  obtain rfl := (mem_filter.1 hc).2
  exact h σ x (CubeGrid.mem_unionSites_jacobianCubes_of_blockPair hs hLM hx)
    (CubeGrid.mem_unionSites_jacobianCubes_of_blockPair hs hLM hx')

/-- **The gauge invariance of `𝖹(X)`** (Core, `lem:pair-terms`(ii), from (i) and
`lem:jacobian-factor`(v)), at the configuration `V` on `T^{(n)}`: for a gauge transformation `u`
of `T^{(n)}` with values in `G` at the sites of `X`, `𝖹(X; V^u) = 𝖹(X; V)`; the values of `u` at
the other sites are any invertible matrices.  For `⌊L/2⌋ ≤ M`, so that the sites `c_-` and `z_c`
which `𝗓_c` reads lie in `X_c` (`jacobianTerm_gauge`).  The form on the pair space, through
`lem:average`(iii), is not yet here. -/
theorem jacobianPolymerTerm_gauge (hM : L / 2 ≤ M) (u : Site (L * m) → GLN)
    (hu : ∀ x ∈ g.unionSites X, u x ∈ G.carrier) :
    jacobianPolymerTerm hG r L g M X (V.gauge u) = jacobianPolymerTerm hG r L g M X V := by
  refine sum_congr rfl fun c hc ↦ jacobianTerm_gauge hG u ?_ ?_
  · obtain rfl := (mem_filter.1 hc).2
    exact hu _ (CubeGrid.mem_unionSites_jacobianCubes (by simp))
  · obtain rfl := (mem_filter.1 hc).2
    exact hu _ (CubeGrid.mem_unionSites_jacobianCubes
      ((dinf_unitCentralBond_snd_scaleSite_le c).trans hM))

variable (hG) in
/-- **`A ↦ 𝖹(X; e^{iA} V)` is holomorphic near the real configurations** (Core,
`lem:pair-terms`(i), (ii), the holomorphy, from `lem:jacobian-factor`(iii)), with the constant
`c_um = jacobianHoloRadius r L` of `differentiableOn_jacobianTerm_moveC`, which depends on `r` and
`L` only (positive by `jacobianHoloRadius_pos`): for every configuration `V` which satisfies the
hypothesis of `lem:unit-average-bond` with a form with values in `𝔤` and the radius `ρ` at the
bonds `c` with `X_c = X`, the function `A ↦ 𝖹(X; e^{iA} V)` (`AverageHolo.moveC`) of the forms with
values in `𝔤^c` is holomorphic on the set of the `A` with `‖A‖_c + ρ < c_um` at these bonds. -/
theorem differentiableOn_jacobianPolymerTerm_moveC (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) {ρ : ℝ} (hV : ∀ c, g.jacobianCubes L M c = X → IsRealNearTrivial L G V c ρ) :
    DifferentiableOn ℂ
      (fun A : Fin 4 → Site (L * m) → G.lieCSubmodule hG ↦
        jacobianPolymerTerm hG r L g M X (AverageHolo.moveC V fun σ x ↦ (A σ x : Mat)))
      {A | ∀ c, g.jacobianCubes L M c = X →
        blockNorm L c (fun σ x ↦ (A σ x : Mat)) + ρ < jacobianHoloRadius r L} :=
  DifferentiableOn.fun_sum fun c hc ↦
    (differentiableOn_jacobianTerm_moveC hG hr hL hm (hV c (mem_filter.1 hc).2)).mono
      fun _ hA ↦ hA c (mem_filter.1 hc).2

end Term

end CoreLean.WilsonLoop
