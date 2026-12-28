module

public import CoreLean.WilsonLoop.Core.EffectiveAction
public import CoreLean.WilsonLoop.Core.CubeUnion

/-!
# The collection of the terms of the operation — the depth `D_j`, `X^{(D_j)}`, collected domains

A family of `𝐑`-terms at the scale `j` is kept as it is for a number of steps only, the *depth*
`D_j`; then it is collected into terms of the scale `m_j = j + D_j`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:collection`).  A domain `X ∈ 𝐃_j` is
carried to the domain `X^{(D_j)} ∈ 𝐃_{m_j}` by `D_j` applications of the contraction `Z ↦ Z'` of
`lem:contracted-geometry` (the smallest union of cubes of the next grid which contains `Z^∼`,
`CoreLean.WilsonLoop.CubeGrid.meet`), and
it is *collected* for a label of the order `n` when `m_j ≤ n` and `X^{(D_j)}` meets `Ω_{m_j}`
(in the interior if `X^{(D_j)} ⊆ Λ_{m_j}`, at the boundary otherwise).  The collected domains carry
no term of the `𝐑`-part `𝐑_n` of a density (`def:density`(iii)).

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.contractTo`: `X ↦ X^{(m - j)}`, from `π_j` to `π_m`.
* `CoreLean.WilsonLoop.CollectionRadii`: the radii `ρ₀, ρ₁, ρ₂`, the number `θ` and the numbers
  `ρ̄` of `def:collection`; `CollectionRadii.IsDepth` (the four conditions `eq:collection-depth`),
  `CollectionRadii.depth` (`D_j`), `CollectionRadii.collectScale` (`m_j`).
* `CoreLean.WilsonLoop.Label.IsCollected`, `Label.IsCollectedInterior`,
  `Label.IsCollectedBoundary`, `Label.collectedDomains`.
* `CoreLean.WilsonLoop.TermAction.IsCollection`: the collected domains of a term are those of
  `def:collection` (ledger #90).

## Main results

* `CoreLean.WilsonLoop.CubeSystem.IsConn.contractTo`, `CubeSystem.contractTo_mem_domains`:
  `X^{(D)}` of a connected union is connected (`CoreLean.WilsonLoop.CubeGrid.IsConn.meet`,
  `lem:contracted-geometry`), so that `X^{(D)} ∈ 𝐃_m` for `X ∈ 𝐃_j`.
* `CoreLean.WilsonLoop.CubeSystem.linSizeRel_contractTo_succ_le`: one step of `X ↦ X^{(D)}`
  contracts the linear size (`lem:contracted-geometry`(iii)).
* `CoreLean.WilsonLoop.CubeSystem.unionSites_subset_contractTo`,
  `CubeSystem.unionSites_contractTo_subset`: `X ⊆ X^{(D)}`, and `X^{(D)}` increases with `D`.
* `CoreLean.WilsonLoop.CollectionRadii.depth_le_iff`: `D_j ≤ D ↔ D` satisfies
  `eq:collection-depth`, for `D ≥ 1`; `CollectionRadii.two_le_depth`: `D_j ≥ 2` (`def:collection`).
* `CoreLean.WilsonLoop.Label.isCollected_iff`: a connected domain is collected iff it is collected
  in the interior or at the boundary.
* `CoreLean.WilsonLoop.TermAction.rDomains_eq`: under `IsCollection`, the domains of the `𝐑`-part
  are the domains in `Λ_j^{∼-1}` which are not collected.

## Implementation notes

* **The contraction is indexed by its target scale** (`contractTo hj hjm hm`, `j ≤ m ≤ k`), by
  recursion on `m` (`Nat.leRec`), so that `X^{(D_j)}` of the scale `j` lies in the grid of the
  scale `m_j` without a cast, and the domains of all the scales `j` with `m_j = n + 1` are
  contracted into the same grid (`CubeSystem.secondFamily`, `Core/CollectedFamily.lean`).
* `IsCollected` is defined for every union of cubes; the Core classifies the domains
  `X ⊆ Λ_j^{∼-1}` only, and these are the ones which the `𝐑`-part reads (`TermAction.rDomains`).
* The collected family `eq:collected-terms` is `RTermFamily.collect` (`Core/CollectedFamily.lean`).
  The collected boundary terms (`def:collection`(ii)), and the clause of `def:density`(iii) which
  places them among the boundary terms of the scale `m_j`, are not formalised (ledger #113,
  gate #97).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The iterated contraction `X ↦ X^{(D)}` -/

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ} (hj : j ≤ C.k)

/-- **`X^{(m - j)}`** (Core, `def:collection`, `lem:collected-terms`): the union of cubes of
`π_m` obtained from a union `X` of cubes of `π_j`, `j ≤ m`, by `m - j` applications of the
contraction `Z ↦ Z'` of `lem:contracted-geometry` (`CubeGrid.meet`), from the grid `π_i` to the
grid `π_{i+1}`, `j ≤ i < m`.  It is indexed by the target scale `m`, so that the contractions
of the scales `j` with `m_j = n + 1` all land in the grid of the scale `n + 1`. -/
def contractTo {m : ℕ} (hjm : j ≤ m) (hm : m ≤ C.k) (X : Finset (C.pi j hj).Idx) :
    Finset (C.pi m hm).Idx :=
  Nat.leRec (motive := fun m _ ↦ (hm : m ≤ C.k) → Finset (C.pi m hm).Idx) (fun _ ↦ X)
    (fun i _ Y hi ↦ CubeGrid.meet (C.pi i (by omega)) (C.pi (i + 1) hi) (Y (by omega))) hjm hm

variable {C hj}

@[simp]
theorem contractTo_self (hm : j ≤ C.k) (X : Finset (C.pi j hj).Idx) :
    C.contractTo hj le_rfl hm X = X := by
  unfold contractTo
  rw [Nat.leRec_self]

theorem contractTo_succ {i : ℕ} (hji : j ≤ i) (hi : i + 1 ≤ C.k) (X : Finset (C.pi j hj).Idx) :
    C.contractTo hj (hji.trans (Nat.le_succ i)) hi X =
      CubeGrid.meet (C.pi i (by omega)) (C.pi (i + 1) hi) (C.contractTo hj hji (by omega) X) := by
  unfold contractTo
  rw [Nat.leRec_succ]

theorem contractTo_mono {m : ℕ} (hjm : j ≤ m) (hm : m ≤ C.k) {X Y : Finset (C.pi j hj).Idx}
    (hXY : X ⊆ Y) : C.contractTo hj hjm hm X ⊆ C.contractTo hj hjm hm Y := by
  induction m, hjm using Nat.le_induction with
  | base => simpa using hXY
  | succ i hji ih =>
    rw [contractTo_succ hji, contractTo_succ hji]
    exact CubeGrid.meet_mono (ih (by omega))

/-- `X^{(D)}` of a nonempty union is nonempty. -/
theorem contractTo_nonempty {m : ℕ} (hjm : j ≤ m) (hm : m ≤ C.k) {X : Finset (C.pi j hj).Idx}
    (hX : X.Nonempty) : (C.contractTo hj hjm hm X).Nonempty := by
  induction m, hjm using Nat.le_induction with
  | base => simpa using hX
  | succ i hji ih =>
    rw [contractTo_succ hji]
    exact CubeGrid.meet_nonempty (ih (by omega))

/-- **`X^{(D)}` of a connected union is connected** (`lem:contracted-geometry`): `X ∈ 𝐃_j` gives
`X^{(D)} ∈ 𝐃_m`. -/
theorem IsConn.contractTo {m : ℕ} (hjm : j ≤ m) (hm : m ≤ C.k) {X : Finset (C.pi j hj).Idx}
    (hX : Cubes.IsConn X) : Cubes.IsConn (C.contractTo hj hjm hm X) := by
  induction m, hjm using Nat.le_induction with
  | base => simpa using hX
  | succ i hji ih =>
    rw [contractTo_succ hji]
    exact CubeGrid.IsConn.meet (C.pi_side_dvd_pi_of_le (Nat.le_succ i) hm) (ih (by omega))

/-- The domains `X ∈ 𝐃_j` are carried to domains `X^{(D)} ∈ 𝐃_m`. -/
theorem contractTo_mem_domains {m : ℕ} (hjm : j ≤ m) (hm : m ≤ C.k) {X : Finset (C.pi j hj).Idx}
    (hX : X ∈ Cubes.domains (C.pi j hj).num) :
    C.contractTo hj hjm hm X ∈ Cubes.domains (C.pi m hm).num :=
  Cubes.mem_domains.2 (IsConn.contractTo hjm hm (Cubes.mem_domains.1 hX))

/-- **The sets `X^{(D)}` increase with the scale**, as sets of sites: `X^{(i - j)} ⊆ X^{(l - j)}`
for `j ≤ i ≤ l`. -/
theorem unionSites_contractTo_subset {i l : ℕ} (hji : j ≤ i) (hil : i ≤ l) (hl : l ≤ C.k)
    (X : Finset (C.pi j hj).Idx) :
    (C.pi i (hil.trans hl)).unionSites (C.contractTo hj hji (hil.trans hl) X) ⊆
      (C.pi l hl).unionSites (C.contractTo hj (hji.trans hil) hl X) := by
  induction l, hil using Nat.le_induction with
  | base => exact Subset.rfl
  | succ l hil ih =>
    rw [contractTo_succ (hji.trans hil)]
    exact (ih (by omega)).trans
      (CubeGrid.unionSites_subset_meet (C.pi_side_dvd_pi_of_le (Nat.le_succ l) hl) _)

/-- **`X ⊆ X^{(D)}`** as sets of sites (Core, the proof of `lem:collected-terms`(i)). -/
theorem unionSites_subset_contractTo {m : ℕ} (hjm : j ≤ m) (hm : m ≤ C.k)
    (X : Finset (C.pi j hj).Idx) :
    (C.pi j hj).unionSites X ⊆ (C.pi m hm).unionSites (C.contractTo hj hjm hm X) := by
  simpa using unionSites_contractTo_subset (C := C) le_rfl hjm hm X

/-- **One step of `X ↦ X^{(D)}` contracts the linear size** (Core, `lem:contracted-geometry`(iii),
used in `lem:collected-terms`): for a connected `X`, the contraction `X^{(i - j)}` to the scale `i`
and a nonempty `D' ⊆ X^{(i - j)}`, `L d(X^{(i + 1 - j)}; D'') ≤ (1 + 486 / L) d(X^{(i - j)}; D')`,
`D''` the contraction of `D'`. -/
theorem linSizeRel_contractTo_succ_le {i : ℕ} (hji : j ≤ i) (hi : i + 1 ≤ C.k)
    (X : Finset (C.pi j hj).Idx) (hX : Cubes.IsConn X)
    {D' : Finset (C.pi i (by omega)).Idx} (hD' : D' ⊆ C.contractTo hj hji (by omega) X)
    (hD'ne : D'.Nonempty) :
    (C.L : ℝ) * (C.pi (i + 1) hi).linSizeRel (C.contractTo hj (hji.trans (Nat.le_succ i)) hi X)
        (CubeGrid.meet (C.pi i (by omega)) (C.pi (i + 1) hi) D') ≤
      (1 + 486 / (C.L : ℝ)) * (C.pi i (by omega)).linSizeRel
        (C.contractTo hj hji (by omega) X) D' := by
  have hs : (C.pi (i + 1) hi).side = (C.pi i (by omega)).side * C.L := by
    rw [CubeSystem.pi_side, CubeSystem.pi_side, pow_succ, mul_assoc]
  have := CubeGrid.linSizeRel_meet_le (g := C.pi i (by omega)) (G := C.pi (i + 1) hi)
    (C.pi_side_dvd_pi_of_le (by omega) _)
    (by rw [hs]; exact lt_mul_of_one_lt_right (C.pi _ _).side_pos C.one_lt_L)
    (IsConn.contractTo hji (by omega) hX) hD' hD'ne
  rw [hs, Nat.mul_div_cancel_left _ (C.pi _ _).side_pos] at this
  rwa [contractTo_succ hji hi]

end CubeSystem

/-! ### Upstream's names, indexed by the depth -/

namespace CubeSystem

variable (C : CubeSystem)

/-- **`X^{(D)}`, indexed by the depth `D`**: upstream's name for `contractTo`, `X^{(D)}` from the
grid `π_j` to the grid `π_{j+D}`, by recursion on `D` (`contractIter_eq_contractTo`). -/
def contractIter (j : ℕ) : (D : ℕ) → (h : j + D ≤ C.k) → Finset (C.pi j (by omega)).Idx →
    Finset (C.pi (j + D) h).Idx
  | 0, _, X => X
  | D + 1, h, X =>
    CubeGrid.meet (C.pi (j + D) (by omega)) (C.pi (j + D + 1) h) (contractIter j D (by omega) X)

variable {C} {j : ℕ}

@[simp]
theorem contractIter_zero (h : j + 0 ≤ C.k) (X : Finset (C.pi j (by omega)).Idx) :
    C.contractIter j 0 h X = X := rfl

theorem contractIter_succ {D : ℕ} (h : j + (D + 1) ≤ C.k) (X : Finset (C.pi j (by omega)).Idx) :
    C.contractIter j (D + 1) h X =
      CubeGrid.meet (C.pi (j + D) (by omega)) (C.pi (j + D + 1) h)
        (C.contractIter j D (by omega) X) := rfl

/-- `X^{(D)}` indexed by the depth is `contractTo` to the scale `j + D`. -/
theorem contractIter_eq_contractTo {D : ℕ} (h : j + D ≤ C.k)
    (X : Finset (C.pi j (by omega)).Idx) :
    C.contractIter j D h X = C.contractTo (by omega) (Nat.le_add_right j D) h X := by
  induction D with
  | zero => exact (contractTo_self (hj := by omega) h X).symm
  | succ D ih =>
    rw [contractTo_succ (Nat.le_add_right j D) h, ← ih]
    rfl

/-- `X^{(D)}` of a connected union is connected: upstream's name for `IsConn.contractTo`. -/
theorem IsConn.contractIter {D : ℕ} (h : j + D ≤ C.k) {X : Finset (C.pi j (by omega)).Idx}
    (hX : Cubes.IsConn X) : Cubes.IsConn (C.contractIter j D h X) := by
  rw [contractIter_eq_contractTo]
  exact IsConn.contractTo (Nat.le_add_right j D) h hX

/-- `X ⊆ X^{(D)}` as sets of sites: upstream's name for `unionSites_subset_contractTo`. -/
theorem unionSites_subset_contractIter {D : ℕ} (h : j + D ≤ C.k)
    (X : Finset (C.pi j (by omega)).Idx) :
    (C.pi j (by omega)).unionSites X ⊆ (C.pi (j + D) h).unionSites (C.contractIter j D h X) := by
  rw [contractIter_eq_contractTo]
  exact unionSites_subset_contractTo (Nat.le_add_right j D) h X

end CubeSystem

/-! ### The depth -/

/-- **The radii of the collection** (Core, `def:collection`): radii `ρ₀ = (ρ_{0,i})`,
`ρ₁ = (ρ_{1,i})`, `ρ₂ = (ρ_{2,i})` (positive sequences) and a number `θ ∈ [1/2, 1)` as in
`def:evaluation-pairs`, and positive numbers `ρ̄ = (ρ̄₀, ρ̄₁, ρ̄₂)`. -/
structure CollectionRadii where
  /-- The radii `ρ_{0,i}`. -/
  ρ₀ : ℕ → ℝ
  /-- The radii `ρ_{1,i}`. -/
  ρ₁ : ℕ → ℝ
  /-- The radii `ρ_{2,i}`. -/
  ρ₂ : ℕ → ℝ
  /-- The number `θ`. -/
  θ : ℝ
  /-- The number `ρ̄₀`. -/
  ρbar₀ : ℝ
  /-- The number `ρ̄₁`. -/
  ρbar₁ : ℝ
  /-- The number `ρ̄₂`. -/
  ρbar₂ : ℝ
  ρ₀_pos : ∀ i, 0 < ρ₀ i
  ρ₁_pos : ∀ i, 0 < ρ₁ i
  ρ₂_pos : ∀ i, 0 < ρ₂ i
  /-- `θ ∈ [1/2, 1)` (Core, `def:evaluation-pairs`). -/
  θ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) 1
  ρbar₀_pos : 0 < ρbar₀
  ρbar₁_pos : 0 < ρbar₁
  ρbar₂_pos : 0 < ρbar₂

namespace CollectionRadii

variable (R : CollectionRadii) (C : CubeSystem)

/-- Radii of the collection which are all `1`, with `θ = 1/2`.  They are not the Core's, and serve
where no condition reads them. -/
def witness : CollectionRadii where
  ρ₀ _ := 1
  ρ₁ _ := 1
  ρ₂ _ := 1
  θ := 1 / 2
  ρbar₀ := 1
  ρbar₁ := 1
  ρbar₂ := 1
  ρ₀_pos _ := one_pos
  ρ₁_pos _ := one_pos
  ρ₂_pos _ := one_pos
  θ_mem := by norm_num
  ρbar₀_pos := one_pos
  ρbar₁_pos := one_pos
  ρbar₂_pos := one_pos

theorem θ_pos : 0 < R.θ := lt_of_lt_of_le (by norm_num) R.θ_mem.1

/-- **The conditions `eq:collection-depth` on a depth `D` at the scale `j`** (Core,
`def:collection`): `L^D ≥ M R_j`, `L^{-D} ρ̄₀ ≤ θ ρ_{0,j}`, `L^{-D} ρ̄₁ ≤ θ ρ_{1,j}` and
`L^{-D} ρ̄₂ ≤ ρ_{2,j}`. -/
structure IsDepth (j D : ℕ) : Prop where
  /-- `L^D ≥ M R_j`. -/
  M_mul_R_le : C.M * C.R j ≤ C.L ^ D
  /-- `L^{-D} ρ̄₀ ≤ θ ρ_{0,j}`. -/
  ρbar₀_le : ((C.L : ℝ) ^ D)⁻¹ * R.ρbar₀ ≤ R.θ * R.ρ₀ j
  /-- `L^{-D} ρ̄₁ ≤ θ ρ_{1,j}`. -/
  ρbar₁_le : ((C.L : ℝ) ^ D)⁻¹ * R.ρbar₁ ≤ R.θ * R.ρ₁ j
  /-- `L^{-D} ρ̄₂ ≤ ρ_{2,j}`. -/
  ρbar₂_le : ((C.L : ℝ) ^ D)⁻¹ * R.ρbar₂ ≤ R.ρ₂ j

variable {R C}

/-- The conditions `eq:collection-depth` are monotone in the depth. -/
theorem IsDepth.mono {j D D' : ℕ} (h : R.IsDepth C j D) (hD : D ≤ D') : R.IsDepth C j D' where
  M_mul_R_le := h.M_mul_R_le.trans (Nat.pow_le_pow_right C.toScales.L_pos hD)
  ρbar₀_le := Scales.inv_pow_mul_le_of_le R.ρbar₀_pos.le hD h.ρbar₀_le
  ρbar₁_le := Scales.inv_pow_mul_le_of_le R.ρbar₁_pos.le hD h.ρbar₁_le
  ρbar₂_le := Scales.inv_pow_mul_le_of_le R.ρbar₂_pos.le hD h.ρbar₂_le

variable (R C) in
/-- There is a depth `D ≥ 1` with the conditions `eq:collection-depth`. -/
theorem exists_isDepth (j : ℕ) : ∃ D, 1 ≤ D ∧ R.IsDepth C j D := by
  obtain ⟨D₀, h₀⟩ := Scales.exists_inv_pow_mul_le (S := C.toScales) R.ρbar₀
    (mul_pos R.θ_pos (R.ρ₀_pos j))
  obtain ⟨D₁, h₁⟩ := Scales.exists_inv_pow_mul_le (S := C.toScales) R.ρbar₁
    (mul_pos R.θ_pos (R.ρ₁_pos j))
  obtain ⟨D₂, h₂⟩ := Scales.exists_inv_pow_mul_le (S := C.toScales) R.ρbar₂ (R.ρ₂_pos j)
  exact ⟨1 + C.eM + C.eR j + D₀ + D₁ + D₂, by omega,
    { M_mul_R_le := CubeSystem.M_mul_R_le_pow_iff.2 (by omega)
      ρbar₀_le := Scales.inv_pow_mul_le_of_le R.ρbar₀_pos.le (by omega) h₀
      ρbar₁_le := Scales.inv_pow_mul_le_of_le R.ρbar₁_pos.le (by omega) h₁
      ρbar₂_le := Scales.inv_pow_mul_le_of_le R.ρbar₂_pos.le (by omega) h₂ }⟩

open Classical in
variable (R C) in
/-- **The depth `D_j` of the scale `j`** (Core, `def:collection`, `eq:collection-depth`): the least
integer `D ≥ 1` with `L^D ≥ M R_j`, `L^{-D} ρ̄₀ ≤ θ ρ_{0,j}`, `L^{-D} ρ̄₁ ≤ θ ρ_{1,j}` and
`L^{-D} ρ̄₂ ≤ ρ_{2,j}`. -/
def depth (j : ℕ) : ℕ := Nat.find (exists_isDepth R C j)

variable (R C) in
/-- **The scale `m_j = j + D_j`** at which the terms of the operation of the scale `j` are
collected (Core, `def:collection`). -/
def collectScale (j : ℕ) : ℕ := j + R.depth C j

variable (R C) in
theorem self_le_collectScale (j : ℕ) : j ≤ R.collectScale C j :=
  Nat.le_add_right j _

theorem one_le_depth (j : ℕ) : 1 ≤ R.depth C j := by
  classical exact (Nat.find_spec (exists_isDepth R C j)).1

theorem isDepth_depth (j : ℕ) : R.IsDepth C j (R.depth C j) := by
  classical exact (Nat.find_spec (exists_isDepth R C j)).2

/-- The depth is the least admissible one. -/
theorem depth_le_of_isDepth {j D : ℕ} (hD : 1 ≤ D) (h : R.IsDepth C j D) : R.depth C j ≤ D := by
  classical exact Nat.find_min' (exists_isDepth R C j) ⟨hD, h⟩

/-- A depth `D ≥ 1` satisfies `eq:collection-depth` iff it is at least `D_j`. -/
theorem depth_le_iff {j D : ℕ} (hD : 1 ≤ D) : R.depth C j ≤ D ↔ R.IsDepth C j D :=
  ⟨fun h ↦ (isDepth_depth j).mono h, depth_le_of_isDepth hD⟩

/-- `L^{D_j} ≥ M R_j`, that is, `D_j ≥ e_M + e_{R_j}`. -/
theorem eM_add_eR_le_depth (j : ℕ) : C.eM + C.eR j ≤ R.depth C j :=
  CubeSystem.M_mul_R_le_pow_iff.1 (isDepth_depth j).M_mul_R_le

/-- **`D_j ≥ 2`** (Core, `def:collection`: the first condition of `eq:collection-depth` gives
`L^{D_j} ≥ M ≥ L² M₂ ≥ L²`). -/
theorem two_le_depth (j : ℕ) : 2 ≤ R.depth C j := by
  have := eM_add_eR_le_depth (R := R) (C := C) j
  have := C.eM₂_add_two_le
  omega

theorem le_collectScale (j : ℕ) : j + 2 ≤ R.collectScale C j := by
  have := two_le_depth (R := R) (C := C) j
  unfold collectScale
  omega

end CollectionRadii

/-! ### The collected domains of a label -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (R : CollectionRadii)

/-- `X^{(D_j)}` as a set of sites of the torus, for `m_j ≤ n` (Core, `def:collection`): the
contraction of `X` to the scale `m_j`. -/
def collectSites {j : ℕ} (hj : R.collectScale C j ≤ n) (X : Finset (C.pi j (by
    have := R.le_collectScale (C := C) j; have := ℓ.ord_le; omega)).Idx) :
    Finset (Site C.size) :=
  (C.pi (R.collectScale C j) (hj.trans ℓ.ord_le)).unionSites
    (C.contractTo _ (R.self_le_collectScale C j) (hj.trans ℓ.ord_le) X)

/-- `X^{(D_j)}` through the iterated contraction `contractIter` (upstream's form of
`collectSites`). -/
theorem collectSites_eq_contractIter {j : ℕ} (hj : R.collectScale C j ≤ n)
    (X : Finset (C.pi j (by have := R.le_collectScale (C := C) j; have := ℓ.ord_le; omega)).Idx) :
    ℓ.collectSites R hj X = (C.pi (R.collectScale C j) (hj.trans ℓ.ord_le)).unionSites
      (C.contractIter j (R.depth C j) (hj.trans ℓ.ord_le) X) :=
  congrArg _ (CubeSystem.contractIter_eq_contractTo (hj.trans ℓ.ord_le) X).symm

/-- **A domain is collected** for the label (Core, `def:collection`): `m_j ≤ n` and `X^{(D_j)}`
meets `Ω_{m_j}`; that is, it is collected in the interior or at the boundary
(`Label.isCollected_iff`).  If `m_j > n` it is not collected. -/
def IsCollected (j : ℕ) (hj : j ≤ C.k) (X : Finset (C.pi j hj).Idx) : Prop :=
  ∃ h : R.collectScale C j ≤ n, ¬ Disjoint (ℓ.collectSites R h X) (ℓ.Ω (R.collectScale C j))

/-- **A domain is collected in the interior** (Core, `def:collection`): `m_j ≤ n` and
`X^{(D_j)} ⊆ Λ_{m_j}`. -/
def IsCollectedInterior (j : ℕ) (hj : j ≤ C.k) (X : Finset (C.pi j hj).Idx) : Prop :=
  ∃ h : R.collectScale C j ≤ n, ℓ.collectSites R h X ⊆ ℓ.Λ (R.collectScale C j)

/-- **A domain is collected at the boundary** (Core, `def:collection`): `m_j ≤ n`, and `X^{(D_j)}`
meets `Ω_{m_j}` and is not contained in `Λ_{m_j}`. -/
def IsCollectedBoundary (j : ℕ) (hj : j ≤ C.k) (X : Finset (C.pi j hj).Idx) : Prop :=
  ∃ h : R.collectScale C j ≤ n, ¬ Disjoint (ℓ.collectSites R h X) (ℓ.Ω (R.collectScale C j)) ∧
    ¬ ℓ.collectSites R h X ⊆ ℓ.Λ (R.collectScale C j)

/-- **The collected domains of the scale `j`** for the label (Core, `def:collection`). -/
def collectedDomains (j : ℕ) (hj : j ≤ C.k) : Set (Finset (C.pi j hj).Idx) :=
  {X | ℓ.IsCollected R j hj X}

variable {ℓ R} {j : ℕ} {hj : j ≤ C.k} {X : Finset (C.pi j hj).Idx}

@[simp]
theorem mem_collectedDomains : X ∈ ℓ.collectedDomains R j hj ↔ ℓ.IsCollected R j hj X :=
  Iff.rfl

/-- A scale with `m_j > n` is not collected. -/
theorem not_isCollected_of_lt (h : n < R.collectScale C j) : ¬ ℓ.IsCollected R j hj X :=
  fun ⟨h', _⟩ ↦ absurd h' (not_le.2 h)

/-- At the order `0` no domain is collected. -/
theorem not_isCollected_of_ord_zero (ℓ : Label C 0) : ¬ ℓ.IsCollected R j hj X :=
  not_isCollected_of_lt (lt_of_lt_of_le (by norm_num) (R.le_collectScale j))

/-- `X^{(D_j)}` of a nonempty union is nonempty. -/
theorem collectSites_nonempty (h : R.collectScale C j ≤ n) (hX : X.Nonempty) :
    (ℓ.collectSites R h X).Nonempty := by
  obtain ⟨c, hc⟩ := C.contractTo_nonempty (R.self_le_collectScale C j) (h.trans ℓ.ord_le) hX
  exact ⟨_, CubeGrid.mem_unionSites.2 ((CubeGrid.cubeOf_centre c).symm ▸ hc)⟩

/-- A domain collected in the interior is collected. -/
theorem IsCollectedInterior.isCollected (hX : X.Nonempty) (h : ℓ.IsCollectedInterior R j hj X) :
    ℓ.IsCollected R j hj X := by
  obtain ⟨h, hΛ⟩ := h
  refine ⟨h, fun hd ↦ ?_⟩
  obtain ⟨x, hx⟩ := ℓ.collectSites_nonempty h hX
  exact disjoint_left.1 hd hx (ℓ.Λ_subset_Ω _ (hΛ hx))

/-- **The classification of `def:collection`**: a nonempty union of cubes (in particular a domain
of `𝐃_j`) is collected iff it is collected in the interior or at the boundary. -/
theorem isCollected_iff (hX : X.Nonempty) :
    ℓ.IsCollected R j hj X ↔ ℓ.IsCollectedInterior R j hj X ∨ ℓ.IsCollectedBoundary R j hj X := by
  refine ⟨fun ⟨h, hΩ⟩ ↦ ?_, ?_⟩
  · by_cases hΛ : ℓ.collectSites R h X ⊆ ℓ.Λ (R.collectScale C j)
    · exact Or.inl ⟨h, hΛ⟩
    · exact Or.inr ⟨h, hΩ, hΛ⟩
  · rintro (h | ⟨h, hΩ, -⟩)
    · exact h.isCollected hX
    · exact ⟨h, hΩ⟩

/-- A domain is not both collected in the interior and at the boundary. -/
theorem IsCollectedInterior.not_isCollectedBoundary (h : ℓ.IsCollectedInterior R j hj X) :
    ¬ ℓ.IsCollectedBoundary R j hj X :=
  fun ⟨_, _, hΛ⟩ ↦ hΛ h.2

end Label

/-! ### The collected domains of a term -/

namespace TermAction

variable {N : ℕ} {C : CubeSystem} {P : Type*} (T : TermAction N C P) {n : ℕ} (ℓ : Label C n)
  (R : CollectionRadii)

/-- **The collected domains of a term are those of `def:collection`** (Core, `def:density`(iii);
ledger #90): at every scale `1 ≤ j ≤ n`, the domains which carry no term of the `𝐑`-part are the
domains collected for the label of the term, with the depths of the radii `R`. -/
def IsCollection : Prop :=
  ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → T.collected j hj = ℓ.collectedDomains R j hj

variable {T ℓ R}

/-- At the order `0` there is nothing to ask. -/
theorem isCollection_of_ord_zero (T : TermAction N C P) (ℓ : Label C 0) : T.IsCollection ℓ R :=
  fun _ _ h1 h0 ↦ absurd (h1.trans h0) (by norm_num)

open Classical in
/-- **The domains of the `𝐑`-part** of a term whose collected domains are those of
`def:collection`: the domains `X ∈ 𝐃_j` in `Λ_j^{∼-1}` which are not collected (Core,
`def:density`(iii)). -/
theorem rDomains_eq (h : T.IsCollection ℓ R) (j : Fin n) :
    T.rDomains ℓ j = (Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num).filter fun X ↦
      (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.innerΛ (j + 1) (ℓ.succ_le_k j) ∧
        ¬ ℓ.IsCollected R (j + 1) (ℓ.succ_le_k j) X := by
  classical
  ext X
  simp only [rDomains, mem_filter, h (j + 1) (ℓ.succ_le_k j) (Nat.succ_pos _) j.isLt,
    Label.mem_collectedDomains]

end TermAction

end WilsonLoop

end CoreLean
