module

public import CoreLean.WilsonLoop.Core.BallCubes
public import CoreLean.WilsonLoop.Core.LowerCells
public import CoreLean.WilsonLoop.Core.LowerScaleDomains

/-!
# The terms of a label whose sets lie in a union of cubes

Core (`BALABAN_CORE.tex`), `def:left-behind`, (K1)–(K3): a term of the effective action of a label counts in the body of a component when its set in `π_n` is contained there.  This file has the
sums of the regular terms of both families, of the terms of the coupling, and of the `𝐑`-terms which count in a set `Y`, for the terms of `def:lower-cells`: at the scales `j < n` the cell terms, the far
terms, the terms of the second family with their counterterms, and the `𝐑`-terms; at the scale `n` the terms of `def:left-behind`.

* `CubeSystem.scaleSet`: the set in `π_n` of a term with a domain of `𝐃_j` (`def:term-pieces`): `X^{(n-j)}` for `j < n`, and `X` for `j = n`.
* `Label.couplingDomain`: the domain of the term `A(φ_j h_z, ·)` of the coupling, the cubes of `π_j` which meet the box of the points within `a_j` of `z` (F662 of `FINDINGS.md`).
* `TermAction.regularPartIn`, `TermAction.rPartIn`: the sums.
* `CubeSystem.three_mul_le_dinf_of_scaleSet`, `CubeSystem.pow_pred_le_dinf_of_scaleSet`: the distances of a domain from the complement of a set which contains its set in `π_n`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

namespace CubeSystem

variable (C) in
/-- **The set in `π_n` of a domain of the scale `j ≤ n`** (Core `def:term-pieces`): `X^{(n-j)}` for `j < n`, and `X` itself for `j = n`. -/
def scaleSet {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ C.k) (X : Finset (C.pi j (hjn.trans hn)).Idx) : Finset (Site C.size) :=
  if h : j < n then (C.pi n hn).unionSites (C.scaleDomain h hn X) else (C.pi j (hjn.trans hn)).unionSites X

variable {j : ℕ}

theorem scaleSet_of_lt (hjn : j < n) (hn : n ≤ C.k) (X : Finset (C.pi j (hjn.le.trans hn)).Idx) : C.scaleSet hjn.le hn X = (C.pi n hn).unionSites (C.scaleDomain hjn hn X) :=
  dif_pos hjn

/-- The set in `π_n` contains the domain. -/
theorem unionSites_subset_scaleSet (hjn : j ≤ n) (hn : n ≤ C.k) (X : Finset (C.pi j (hjn.trans hn)).Idx) : (C.pi j (hjn.trans hn)).unionSites X ⊆ C.scaleSet hjn hn X := by
  unfold scaleSet
  split_ifs with h
  · exact (unionSites_mono (subset_enlargeIter 3 X)).trans (unionSites_enlargeIter_three_subset_scaleDomain h hn X)
  · exact Subset.rfl

/-- **The margin of three cubes** (Core `lem:lower-scale-domains`(i)): the points of a domain of a scale `j < n` have a distance of at least `3Ma_j` from the complement of a set which contains the set in `π_n`. -/
theorem three_mul_le_dinf_of_scaleSet {hjn : j ≤ n} {hn : n ≤ C.k} (h : j < n) {X : Finset (C.pi j (hjn.trans hn)).Idx} {Y : Finset (Site C.size)} (hY : C.scaleSet hjn hn X ⊆ Y)
    {x y : Site C.size} (hx : x ∈ (C.pi j (hjn.trans hn)).unionSites X) (hy : y ∉ Y) : 3 * (C.M * C.L ^ j) ≤ dinf x y := by
  rw [scaleSet_of_lt h] at hY
  have h1 := distGE_unionSites_enlargeIter (g := C.pi j (hjn.trans hn)) X 0 3 x hx y (mem_compl.2 fun h' => hy (hY (unionSites_enlargeIter_three_subset_scaleDomain h hn X h')))
  rw [CubeSystem.pi_side] at h1
  exact h1.trans (Nat.sub_le _ _)

/-- **The margin of the last contraction** (Core `lem:lower-scale-domains`): the points of a domain of a scale `j < n` have a distance of at least `Ma_{n-1}` from the complement of a set which contains the set in `π_n`. -/
theorem pow_pred_le_dinf_of_scaleSet {hjn : j ≤ n} {hn : n ≤ C.k} (h : j < n) {X : Finset (C.pi j (hjn.trans hn)).Idx} {Y : Finset (Site C.size)} (hY : C.scaleSet hjn hn X ⊆ Y)
    {x y : Site C.size} (hx : x ∈ (C.pi j (hjn.trans hn)).unionSites X) (hy : y ∉ Y) : C.M * C.L ^ (n - 1) ≤ dinf x y := by
  rcases (Nat.succ_le_of_lt h).eq_or_lt with h1 | h1
  · have h2 := three_mul_le_dinf_of_scaleSet h hY hx hy
    rw [show n - 1 = j by omega]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hjm : j < m := by omega
    rw [scaleSet_of_lt h, scaleDomain_succ hjm hn] at hY
    have hx' : x ∈ (C.pi m (Nat.le_of_succ_le hn)).unionSites (C.scaleDomain hjm (Nat.le_of_succ_le hn) X) := by
      have h2 := unionSites_subset_scaleSet hjm.le (Nat.le_of_succ_le hn) X hx
      rwa [scaleSet_of_lt hjm] at h2
    have h2 := distGE_unionSites_enlargeIter (g := C.pi m (Nat.le_of_succ_le hn)) (C.scaleDomain hjm (Nat.le_of_succ_le hn) X) 0 1 x hx' y
      (mem_compl.2 fun h' => hy (hY (unionSites_enlarge_subset_meet (C.pi_side_dvd_pi_of_le (Nat.le_succ m) hn) _ (by rwa [zero_add, enlargeIter_one] at h'))))
    rw [one_mul, CubeSystem.pi_side] at h2
    exact h2.trans (Nat.sub_le _ _)

end CubeSystem

namespace Label

variable (ℓ : Label C n) (Y : Finset (Site C.size))

/-- The cells of a scale `j < n` whose cell terms count in `Y` (Core `def:lower-cells`(i), `def:left-behind`). -/
def cellsIn (j : Fin n) : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx :=
  univ.filter fun b => (j : ℕ) + 1 < n ∧ (C.pi n ℓ.ord_le).unionSites (ℓ.cellDomain (ℓ.succ_le_k j) b) ⊆ Y

/-- The domains of a scale `j ≤ n` whose sets in `π_n` lie in `Y` (Core `def:left-behind`). -/
def domainsIn (j : Fin n) : Finset (Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) :=
  (Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num).filter fun X => C.scaleSet j.2 ℓ.ord_le X ⊆ Y

/-- **The domain of the term `A(φ_j h_z, ·)` of the coupling**: the cubes of `π_j` which meet the box of the points within `a_j` of `z`. -/
def couplingDomain (j : Fin n) (z : (C.cells (j + 1) (ℓ.succ_le_k j)).Idx) : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx :=
  (C.pi (j + 1) (ℓ.succ_le_k j)).ballCubes ((C.cells (j + 1) (ℓ.succ_le_k j)).centre z) (C.L ^ ((j : ℕ) + 1))

variable {ℓ Y}

theorem mem_cellsIn {j : Fin n} {b : (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} :
    b ∈ ℓ.cellsIn Y j ↔ (j : ℕ) + 1 < n ∧ (C.pi n ℓ.ord_le).unionSites (ℓ.cellDomain (ℓ.succ_le_k j) b) ⊆ Y := by
  simp [cellsIn]

theorem mem_domainsIn {j : Fin n} {X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} :
    X ∈ ℓ.domainsIn Y j ↔ X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num ∧ C.scaleSet j.2 ℓ.ord_le X ⊆ Y :=
  mem_filter

/-- The domain of a term of the coupling is a domain of `𝐃_j`. -/
theorem couplingDomain_mem_domains (j : Fin n) (z : (C.cells (j + 1) (ℓ.succ_le_k j)).Idx) : ℓ.couplingDomain j z ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num :=
  Cubes.mem_domains.2 isConn_ballCubes

/-- The cube of the base point lies in the domain of a term of the coupling. -/
theorem cubeOf_mem_couplingDomain (j : Fin n) (z : (C.cells (j + 1) (ℓ.succ_le_k j)).Idx) :
    (C.pi (j + 1) (ℓ.succ_le_k j)).cubeOf ((C.cells (j + 1) (ℓ.succ_le_k j)).centre z) ∈ ℓ.couplingDomain j z :=
  cubeOf_self_mem_ballCubes

/-- A domain which counts in `Y` lies in `Y`. -/
theorem unionSites_subset_of_mem_domainsIn {j : Fin n} {X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} (h : X ∈ ℓ.domainsIn Y j) : (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ Y :=
  (CubeSystem.unionSites_subset_scaleSet _ _ X).trans (mem_domainsIn.1 h).2

end Label

namespace TermAction

variable {P : Type*} (T : TermAction N C P) (D : DensityCouplings N C) (ℓ : Label C n) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) (Y : Finset (Site C.size))

/-- The cell terms of the scales `j < n` which count in `Y` (Core `def:lower-cells`(i)). -/
def cellPartIn (U : Config N C.size) : ℂ := ∑ j : Fin n, ∑ b ∈ ℓ.cellsIn Y j, T.cellTerm D ℓ a hG (ℓ.succ_le_k j) b U

/-- The far terms of the first family of the scales `j < n` which count in `Y` (Core `def:lower-cells`(ii)). -/
def farPartIn (U : Config N C.size) : ℂ :=
  ∑ j : Fin n, ∑ b, ∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)) with (C.cells (j + 1) (ℓ.succ_le_k j)).centre z ∈ (C.pi (j + 1) (ℓ.succ_le_k j)).sites b,
    ∑ X ∈ ℓ.farDomains (ℓ.succ_le_k j) b z with X ∈ (if (j : ℕ) + 1 < n then ℓ.domainsIn Y j else ∅),
      (D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) z - D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) z)

/-- The regular terms of the first family at the scale `n` which count in `Y` (Core `def:left-behind`). -/
def lastPartIn (U : Config N C.size) : ℂ :=
  ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) + 1 = n), ∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)), ∑ X ∈ ℓ.baseDomains (ℓ.succ_le_k j) z with X ∈ ℓ.domainsIn Y j,
    (D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) z - D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) z)

/-- The terms of the second family of the scales `j ≤ n` which count in `Y` (Core `def:lower-cells`(ii), `def:left-behind`). -/
def secondPartIn (U : Config N C.size) : ℂ :=
  ∑ j : Fin n, ∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)), ∑ X ∈ ℓ.baseDomains (ℓ.succ_le_k j) z with X ∈ ℓ.domainsIn Y j,
    (D.Ec (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) z - D.Ec (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) z)

/-- The terms of the coupling which count in `Y`: those with the coefficients `β^c_j` of the scales `j < n`, and those with `β_n + β^c_n` (Core `def:lower-cells`(ii), `def:left-behind`). -/
def couplingPartIn (U : Config N C.size) : ℂ :=
  ∑ j : Fin n, ∑ z with ℓ.couplingDomain j z ∈ ℓ.domainsIn Y j,
    ((if (j : ℕ) + 1 = n then D.β (j + 1) + D.βc (j + 1) else D.βc (j + 1) : ℝ) : ℂ) * weightedAction (T.cutoff (j + 1) * (C.cells (j + 1) (ℓ.succ_le_k j)).hat z) U

/-- **The regular terms of both families and the terms of the coupling which count in `Y`** (Core `def:left-behind`, (K1)–(K3)). -/
def regularPartIn (U : Config N C.size) : ℂ :=
  T.cellPartIn D ℓ a hG Y U + farPartIn D ℓ a hG Y U + lastPartIn D ℓ a hG Y U + secondPartIn D ℓ a hG Y U - T.couplingPartIn D ℓ Y U

/-- **The `𝐑`-terms which count in `Y`** (Core `def:left-behind`, (K1)–(K3)). -/
def rPartIn (U : Config N C.size) : ℂ :=
  ∑ j : Fin n, ∑ X ∈ T.rDomains ℓ j with X ∈ ℓ.domainsIn Y j,
    (T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) - T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1))

end TermAction

end CoreLean.WilsonLoop

end
