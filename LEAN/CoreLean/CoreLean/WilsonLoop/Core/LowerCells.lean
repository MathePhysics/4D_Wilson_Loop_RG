module

public import CoreLean.WilsonLoop.Core.BasePointPartition
public import CoreLean.WilsonLoop.Core.LayerCubes
public import CoreLean.WilsonLoop.Core.LinearSizeDiameter
public import CoreLean.WilsonLoop.Core.LocalDensity
public import CoreLean.WilsonLoop.Core.WeightedActionCongr

/-!
# The terms of the lower scales by cells — `def:lower-cells`

A cube of `π_n` contains `L^{4(n-j)} M⁴` base points of a scale `j < n`, and the regular terms of
these points are bounded only in their sum with the counterterm.  The operation of the order `n`
therefore reads these terms by *cells*: a cube `□` of `π_j` gives the *cell term* `T_□`, the sum
over the base points `z` in `□` of the regular terms of the domains near `□` and of the counterterm
of `z` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:lower-cells`).  How far a domain may
reach depends on the layer `i(□)` of the label which contains the centre of `□`.

## Main definitions

* `CoreLean.WilsonLoop.Label.cellLayer`: the index `i(□)`.
* `CoreLean.WilsonLoop.Label.cellReach`: the number `D_*(□)`.
* `CoreLean.WilsonLoop.Label.lowerCellCube`: the cube `Q_*(□)`, as a set of sites.
* `CoreLean.WilsonLoop.Label.cellDomain`: the set of the cell in `π_n`, a domain.
* `CoreLean.WilsonLoop.Label.nearDomains`: the domains of the base point `z` which `T_□` reads.
* `CoreLean.WilsonLoop.TermAction.cellTerm`: the cell term `T_□`, at a configuration `U`.

## Main statements

* `Label.unionSites_subset_lowerCellCube`, `Label.plaqCorners_subset_lowerCellCube`: `Q_*(□)`
  contains the near domains and the plaquettes based in the supports of the functions `h_z`.
* `Label.lowerCellCube_subset_Λ`: `Q_*(□) ⊆ Λ_j` for `i(□) ≥ j + 2`.
* `TermAction.cellTerm_congr`: `T_□` is a function of the pair of `U` on `Q_*(□)`.
* `TermAction.regularSummand_eq_sum_cellTerm`: the terms of one scale of the effective action are
  the cell terms, the far regular terms, the terms of the second family and their counterterms.

## Implementation notes

* **The cube `Q_*(□)`** has the side `(2 D_* + 4) M a_j` about the centre of `□`, which is a site:
  it is the ball of the radius `(D_* + 2) M a_j` in the `ℓ^∞`-distance.  It is not a union of cubes
  of `π_j`.  The cubes of `π_n` which meet it contain a site of it (`CubeGrid.ballCubes`).
* **The terms are read at a configuration `U`**, at the pairs `(U|_X, J(U)|_X)`; `cellTerm_congr`
  says that they depend on the pair of `U` on `Q_*(□)` only.
* **The scale `n`.**  The Core uses cells for `j < n` and keeps the terms of the scale `n` one by
  one.  The definitions make sense, and the identity holds, for every `j ≤ n`.

## References

* Core, `def:lower-cells` and the text after it, `def:density`(ii), `eq:base-point-partition`; the
  steps "Near and far domains" of the proof of `thm:inductive`(iii) and "The near domains" of the
  proof of `lem:cell-smooth`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

noncomputable section

variable {N : ℕ}

/-- A regular term at the pair of `U` on its domain depends only on the pair of `U` on a larger
set. -/
theorem RegularFamily.congr_ofCurrent {n : ℕ} [NeZero n] {G : GaugeGroup N} (a : ℂ)
    (hG : G.LieInput) {π c : CubeGrid n} (E : RegularFamily N π c) {X : Finset π.Idx}
    {S : Finset (Site n)} (hX : π.unionSites X ⊆ S) {U V : Config N n}
    (h : PairOn.ofCurrent a hG S U = PairOn.ofCurrent a hG S V) (z : c.Idx) :
    E X (PairOn.ofCurrent a hG _ U) z = E X (PairOn.ofCurrent a hG _ V) z :=
  congrArg (fun q : PairOn N S ↦ E X (q.restrict hX) z) h

namespace Label

variable {C : CubeSystem} {n j : ℕ} (ℓ : Label C n) (hj : j ≤ C.k)

/-- **The index `i(□)`** of the layer `Ω_i \ Ω_{i+1}` of the label which contains the centre of the
cell `□` (Core, `def:lower-cells`). -/
def cellLayer (Q : (C.pi j hj).Idx) : ℕ := ℓ.topLayer {(C.pi j hj).centre Q}

/-- **The number `D_*(□)`** (Core, `def:lower-cells`): `⌊L^{i(□)-j-1} / 8⌋` if `i(□) ≥ j + 2`, and
`0` otherwise. -/
def cellReach (Q : (C.pi j hj).Idx) : ℕ :=
  if j + 2 ≤ ℓ.cellLayer hj Q then C.L ^ (ℓ.cellLayer hj Q - j - 1) / 8 else 0

/-- **The cube `Q_*(□)`** about the centre of the cell, of the side `(2 D_*(□) + 4) M a_j`; the
*set* of the cell term (Core, `def:lower-cells`(i)). -/
def lowerCellCube (Q : (C.pi j hj).Idx) : Finset (Site C.size) :=
  siteBox ((C.pi j hj).centre Q) ((ℓ.cellReach hj Q + 2) * (C.pi j hj).side)

/-- **The set in `π_n` of a cell term** (Core, `def:lower-cells`(i)): the cubes of `π_n` which meet
`Q_*(□)`, and the cubes which touch these. -/
def cellDomain (Q : (C.pi j hj).Idx) : Finset (C.pi n ℓ.ord_le).Idx :=
  Cubes.enlarge ((C.pi n ℓ.ord_le).ballCubes ((C.pi j hj).centre Q)
    ((ℓ.cellReach hj Q + 2) * (C.pi j hj).side))

/-- The domains of a base point `z` in the region `Λ_j`: the `X ∈ 𝐃_j` with `z ∈ X ⊆ Λ_j`, over
which `eq:regular-sum` runs (`RegularFamily.sumIn`). -/
def baseDomains (z : (C.cells j hj).Idx) : Finset (Finset (C.pi j hj).Idx) :=
  (Cubes.domains (C.pi j hj).num).filter fun X ↦
    z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X) ∧ (C.pi j hj).unionSites X ⊆ ℓ.Λ j

/-- **The near domains** of a base point `z` of the cell `□` (Core, `def:lower-cells`(i)): the
domains `X ∈ 𝐃_j` with `z ∈ X ⊆ Λ_j` and `d_j(X) ≤ D_*(□)`. -/
def nearDomains (Q : (C.pi j hj).Idx) (z : (C.cells j hj).Idx) :
    Finset (Finset (C.pi j hj).Idx) :=
  (ℓ.baseDomains hj z).filter fun X ↦ (C.pi j hj).linSize X ≤ ℓ.cellReach hj Q

/-- **The far domains** of a base point `z` of the cell `□` (Core, `def:lower-cells`(ii)): the
domains `X ∈ 𝐃_j` with `z ∈ X ⊆ Λ_j` and `d_j(X) > D_*(□)`. -/
def farDomains (Q : (C.pi j hj).Idx) (z : (C.cells j hj).Idx) :
    Finset (Finset (C.pi j hj).Idx) :=
  (ℓ.baseDomains hj z).filter fun X ↦ ¬(C.pi j hj).linSize X ≤ ℓ.cellReach hj Q

variable {ℓ hj} {Q : (C.pi j hj).Idx} {z : (C.cells j hj).Idx} {X : Finset (C.pi j hj).Idx}

/-- The centre of the cell lies in `Ω_{i(□)}`. -/
theorem centre_mem_Ω_cellLayer : (C.pi j hj).centre Q ∈ ℓ.Ω (ℓ.cellLayer hj Q) := by
  have h0 : 0 ∈ (range (n + 1)).filter
      fun i ↦ ¬Disjoint {(C.pi j hj).centre Q} (ℓ.Ω i) := by simp [ℓ.Ω_zero]
  obtain ⟨i, hi, hsup⟩ := exists_mem_eq_sup _ ⟨0, h0⟩ (id : ℕ → ℕ)
  have hi' := (mem_filter.1 hi).2
  rw [disjoint_singleton_left, not_not] at hi'
  rwa [cellLayer, topLayer, hsup]

/-- The centre of the cell does not lie in `Ω_i` for `i > i(□)`. -/
theorem centre_notMem_Ω {i : ℕ} (hi : ℓ.cellLayer hj Q < i) :
    (C.pi j hj).centre Q ∉ ℓ.Ω i := fun hmem ↦ by
  rcases le_or_gt i n with hin | hin
  · exact hi.not_ge (ℓ.le_topLayer hin (by simpa using hmem))
  · simp [ℓ.Ω_of_lt i hin] at hmem

/-- The index `i(□)` is `i` if and only if the centre of the cell lies in the layer
`Ω_i \ Ω_{i+1}`. -/
theorem cellLayer_eq_iff {i : ℕ} :
    ℓ.cellLayer hj Q = i ↔ (C.pi j hj).centre Q ∈ ℓ.Ω i \ ℓ.Ω (i + 1) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    exact mem_sdiff.2 ⟨centre_mem_Ω_cellLayer, centre_notMem_Ω (Nat.lt_succ_self _)⟩
  · obtain ⟨hx, hx'⟩ := mem_sdiff.1 h
    exact le_antisymm
      (Nat.le_of_not_gt fun h ↦ hx' (ℓ.toDomainSeq.Ω_anti h centre_mem_Ω_cellLayer))
      (Nat.le_of_not_gt fun h ↦ centre_notMem_Ω h hx)

theorem mem_nearDomains : X ∈ ℓ.nearDomains hj Q z ↔ Cubes.IsConn X ∧
    (C.cells j hj).centre z ∈ (C.pi j hj).unionSites X ∧ (C.pi j hj).unionSites X ⊆ ℓ.Λ j ∧
      (C.pi j hj).linSize X ≤ ℓ.cellReach hj Q := by
  simp [nearDomains, baseDomains, Cubes.mem_domains, and_assoc]

/-- **`Q_*(□)` contains the near domains** (Core, `def:lower-cells`(i); the step "The near domains"
of the proof of `lem:cell-smooth`). -/
theorem unionSites_subset_lowerCellCube (hz : (C.cells j hj).centre z ∈ (C.pi j hj).sites Q)
    (hX : X ∈ ℓ.nearDomains hj Q z) : (C.pi j hj).unionSites X ⊆ ℓ.lowerCellCube hj Q := by
  obtain ⟨hconn, hzX, -, hsize⟩ := mem_nearDomains.1 hX
  refine CubeGrid.unionSites_subset_siteBox_centre hconn hsize ?_
  rwa [CubeGrid.mem_unionSites, CubeGrid.mem_sites.1 hz] at hzX

/-- **`Q_*(□)` contains the plaquettes of the counterterm** (Core, `def:lower-cells`(i)): the
corners of the plaquettes based in the support of `h_z`, for a base point `z` of the cell, lie in
`Q_*(□)`. -/
theorem plaqCorners_subset_lowerCellCube (hz : (C.cells j hj).centre z ∈ (C.pi j hj).sites Q)
    {x : Site C.size} (hx : (C.cells j hj).hat z x ≠ 0) (μ ν : Fin 4) :
    plaqCorners x μ ν ⊆ ℓ.lowerCellCube hj Q := fun y hy ↦ by
  have h1 := CubeGrid.dinf_lt_of_hat_ne_zero hx
  have h2 := mem_siteBox.1 (CubeGrid.sites_subset_siteBox Q hz)
  have h3 : dinf y x ≤ 2 := by
    have hstep : ∀ (v : Site C.size) (σ : Fin 4), dinf (v + unit C.size σ) v ≤ 1 := fun v σ ↦
      dinf_le_iff.2 fun τ ↦ by simpa using cd_unit_apply_le C.size σ τ
    have := dinf_triangle (x + unit C.size μ + unit C.size ν) (x + unit C.size μ) x
    simp only [plaqCorners, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · simp
    · exact (hstep _ _).trans one_le_two
    · exact (hstep _ _).trans one_le_two
    · exact this.trans (add_le_add (hstep _ _) (hstep _ _))
  have h4 : (C.cells j hj).side ≤ (C.pi j hj).side :=
    Nat.le_of_dvd (C.pi j hj).side_pos (CubeSystem.cells_side_dvd_pi hj)
  have h5 := dinf_triangle y x ((C.cells j hj).centre z)
  have h6 := dinf_triangle y ((C.cells j hj).centre z) ((C.pi j hj).centre Q)
  refine mem_siteBox.2 ((by omega : dinf y ((C.pi j hj).centre Q) ≤ 2 * (C.pi j hj).side).trans ?_)
  exact Nat.mul_le_mul_right _ (by omega)

/-- **`Q_*(□) ⊆ Λ_j` for a cell of a layer `i(□) ≥ j + 2`** (Core, the text after `def:lower-cells`;
the step "Near and far domains" of the proof of `thm:inductive`(iii)), so that the condition
`X ⊆ Λ_j` removes no near domain of such a cell. -/
theorem lowerCellCube_subset_Λ (hQ : j + 2 ≤ ℓ.cellLayer hj Q) : ℓ.lowerCellCube hj Q ⊆ ℓ.Λ j := by
  have hin : ℓ.cellLayer hj Q ≤ n := ℓ.topLayer_le _
  obtain ⟨e, he⟩ : ∃ e, ℓ.cellLayer hj Q = j + 1 + e + 1 := ⟨ℓ.cellLayer hj Q - (j + 2), by omega⟩
  have hmem : (C.pi j hj).centre Q ∈ ℓ.Ω (j + 1 + e + 1) := he ▸ centre_mem_Ω_cellLayer
  -- the half side of `Q_*(□)` is at most `27 M a_{i-1}`
  have hD : (ℓ.cellReach hj Q + 2) * (C.pi j hj).side ≤ 27 * C.M * C.L ^ (j + 1 + e) + 1 := by
    have h1 : ℓ.cellReach hj Q ≤ C.L ^ (e + 1) := by
      rw [cellReach, ite_eq_left hQ, he, show j + 1 + e + 1 - j - 1 = e + 1 by omega]
      exact Nat.div_le_self _ _
    have h2 : 1 ≤ C.L ^ (e + 1) := Nat.one_le_pow _ _ C.L_pos
    calc (ℓ.cellReach hj Q + 2) * (C.pi j hj).side
        ≤ (3 * C.L ^ (e + 1)) * (C.M * C.L ^ j) := by
          rw [CubeSystem.pi_side]
          exact Nat.mul_le_mul_right _ (by omega)
      _ = 3 * (C.M * C.L ^ (j + 1 + e)) := by ring
      _ ≤ 27 * C.M * C.L ^ (j + 1 + e) + 1 := by nlinarith [Nat.zero_le (C.M * C.L ^ (j + 1 + e))]
  -- so that `Q_*(□)` lies in `Ω_{i-1} ⊆ Ω_{j+1} ⊆ Λ_j`
  refine fun x hx ↦ ℓ.Ω_succ_subset_Λ j ?_
  have hx' : x ∈ ℓ.Ω (j + 1 + e) :=
    (ℓ.sep (j + 1 + e) (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _) hmem
      ((mem_siteBox.1 hx).trans hD)
  exact antitone_nat_of_succ_le ℓ.Ω_succ_subset (Nat.le_add_right _ _) hx'

/-- The union of the cubes of `π_n` of the set of the cell contains `Q_*(□)`. -/
theorem lowerCellCube_subset_unionSites_cellDomain :
    ℓ.lowerCellCube hj Q ⊆ (C.pi n ℓ.ord_le).unionSites (ℓ.cellDomain hj Q) :=
  CubeGrid.siteBox_subset_unionSites_ballCubes.trans
    (CubeGrid.unionSites_mono (Cubes.subset_enlarge _))

/-- **The set in `π_n` of a cell term is a domain**: a connected union of cubes. -/
theorem isConn_cellDomain : Cubes.IsConn (ℓ.cellDomain hj Q) :=
  CubeGrid.isConn_ballCubes.enlarge

end Label

namespace TermAction

variable {C : CubeSystem} {P : Type*} (T : TermAction N C P) (D : DensityCouplings N C) {n j : ℕ}
  (ℓ : Label C n) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) (hj : j ≤ C.k)

/-- **The cell term `T_□`** (Core, `def:lower-cells`(i)) at a configuration `U`:
`∑_{z ∈ T^{(j)} ∩ □} [∑_X (𝐄^{(j)}(X, U, z) - 𝐄^{(j)}(X, 1, z)) - β_j A(φ_j h_z, U)]`, the inner sum
over the near domains.  The restriction of the Core to the base points `z ∈ Λ_j^{∼-1}` applies to
the regular terms, the inner sum, only: the counterterm runs over all the base points `z` in `□`,
which `∑_z h_z = 1` needs (`regularSummand_eq_sum_cellTerm`). -/
def cellTerm (Q : (C.pi j hj).Idx) (U : Config N C.size) : ℂ :=
  ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites Q),
    ((if (C.cells j hj).centre z ∈ ℓ.innerΛ j hj then
        ∑ X ∈ ℓ.nearDomains hj Q z, (D.E j hj X (PairOn.ofCurrent a hG _ U) z -
          D.E j hj X (PairOn.ofCurrent a hG _ 1) z) else 0) -
      (D.β j : ℂ) * weightedAction (T.cutoff j * (C.cells j hj).hat z) U)

/-- **The cell term is a function of the pair on `Q_*(□)`** (Core, `def:lower-cells`(i)): the cube
`Q_*(□)` is the set of the term. -/
theorem cellTerm_congr {Q : (C.pi j hj).Idx} {U V : Config N C.size}
    (h : PairOn.ofCurrent a hG (ℓ.lowerCellCube hj Q) U =
      PairOn.ofCurrent a hG (ℓ.lowerCellCube hj Q) V) :
    T.cellTerm D ℓ a hG hj Q U = T.cellTerm D ℓ a hG hj Q V := by
  have hU : EqOnBondsIn (ℓ.lowerCellCube hj Q) U V := fun b hb ↦
    congrFun (congrArg PairOn.U h) ⟨b, hb⟩
  refine sum_congr rfl fun z hz ↦ ?_
  have hz' := CubeGrid.mem_pointsIn.1 hz
  refine congrArg₂ (· - ·) (if_congr Iff.rfl (sum_congr rfl fun X hX ↦ ?_) rfl)
    (congrArg _ (weightedAction_congr_of_bondsIn hU fun x hx μ ν _ ↦
      Label.plaqCorners_subset_lowerCellCube hz' (right_ne_zero_of_mul hx) μ ν))
  exact congrArg (· - _)
    ((D.E j hj).congr_ofCurrent a hG (Label.unionSites_subset_lowerCellCube hz' hX) h z)

/-- **The terms of one scale by cells** (Core, the text after `def:lower-cells`): the regular terms
of both families and the action of the coupling of the scale `j`, the summand of the regular part
`regularPart`, are the sum of the cell terms, of the far regular terms, of the terms of the second
family, and of the counterterms of the second family. -/
theorem regularSummand_eq_sum_cellTerm (U : Config N C.size) :
    (∑ z ∈ (C.cells j hj).pointsIn (ℓ.innerΛ j hj),
        ((D.E j hj).sumIn a hG (ℓ.Λ j) U z - (D.E j hj).sumIn a hG (ℓ.Λ j) 1 z +
          ((D.Ec j hj).sumIn a hG (ℓ.Λ j) U z - (D.Ec j hj).sumIn a hG (ℓ.Λ j) 1 z))) -
      ((D.β j + D.βc j : ℝ) : ℂ) * weightedAction (T.cutoff j) U =
    ∑ Q, T.cellTerm D ℓ a hG hj Q U +
      ∑ Q, ∑ z ∈ (C.cells j hj).pointsIn (ℓ.innerΛ j hj) with
          (C.cells j hj).centre z ∈ (C.pi j hj).sites Q,
        ∑ X ∈ ℓ.farDomains hj Q z, (D.E j hj X (PairOn.ofCurrent a hG _ U) z -
          D.E j hj X (PairOn.ofCurrent a hG _ 1) z) +
      ∑ z ∈ (C.cells j hj).pointsIn (ℓ.innerΛ j hj),
        ((D.Ec j hj).sumIn a hG (ℓ.Λ j) U z - (D.Ec j hj).sumIn a hG (ℓ.Λ j) 1 z) -
      ∑ z, (D.βc j : ℂ) * weightedAction (T.cutoff j * (C.cells j hj).hat z) U := by
  classical
  -- the base points are sorted by their cells
  set q : (C.cells j hj).Idx → (C.pi j hj).Idx := C.cellCube j hj with hq
  have hcells : ∀ (s : Finset (C.cells j hj).Idx) (F : (C.pi j hj).Idx → (C.cells j hj).Idx → ℂ),
      ∑ Q, ∑ z ∈ s with (C.cells j hj).centre z ∈ (C.pi j hj).sites Q, F Q z = ∑ z ∈ s, F (q z) z :=
    fun s F ↦ by
      rw [← sum_fiberwise s q]
      refine sum_congr rfl fun Q _ ↦ ?_
      simp only [CubeGrid.mem_sites]
      exact sum_congr rfl fun z hz ↦ by rw [← (mem_filter.1 hz).2]
  -- the near and the far domains of a base point
  have hsplit : ∀ z, ∑ X ∈ ℓ.nearDomains hj (q z) z, (D.E j hj X (PairOn.ofCurrent a hG _ U) z -
        D.E j hj X (PairOn.ofCurrent a hG _ 1) z) +
      ∑ X ∈ ℓ.farDomains hj (q z) z, (D.E j hj X (PairOn.ofCurrent a hG _ U) z -
        D.E j hj X (PairOn.ofCurrent a hG _ 1) z) =
      (D.E j hj).sumIn a hG (ℓ.Λ j) U z - (D.E j hj).sumIn a hG (ℓ.Λ j) 1 z := fun z ↦
    (sum_filter_add_sum_filter_not (ℓ.baseDomains hj z) _ _).trans (sum_sub_distrib _ _)
  -- the cell terms
  have hcell : ∑ Q, T.cellTerm D ℓ a hG hj Q U =
      ∑ z ∈ (C.cells j hj).pointsIn (ℓ.innerΛ j hj), ∑ X ∈ ℓ.nearDomains hj (q z) z,
          (D.E j hj X (PairOn.ofCurrent a hG _ U) z - D.E j hj X (PairOn.ofCurrent a hG _ 1) z) -
        ∑ z, (D.β j : ℂ) * weightedAction (T.cutoff j * (C.cells j hj).hat z) U := by
    refine (hcells univ fun Q z ↦ (if (C.cells j hj).centre z ∈ ℓ.innerΛ j hj then
      ∑ X ∈ ℓ.nearDomains hj Q z, (D.E j hj X (PairOn.ofCurrent a hG _ U) z -
        D.E j hj X (PairOn.ofCurrent a hG _ 1) z) else 0) -
      (D.β j : ℂ) * weightedAction (T.cutoff j * (C.cells j hj).hat z) U).trans ?_
    rw [sum_sub_distrib, ← sum_filter]
    rfl
  -- the counterterms
  have hnum : 2 ≤ (C.cells j hj).num := C.two_le_cellNum j
  rw [hcell, hcells, CubeGrid.weightedAction_eq_sum_hat hnum (T.cutoff j) U, ← mul_sum, ← mul_sum,
    sum_add_distrib, ← sum_congr rfl fun z _ ↦ hsplit z, sum_add_distrib]
  push_cast
  ring

end TermAction

end

end CoreLean.WilsonLoop
