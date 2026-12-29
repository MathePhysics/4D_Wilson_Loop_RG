module

public import CoreLean.WilsonLoop.Core.LinearSizeDiameter
public import CoreLean.WilsonLoop.Core.PartialTotal

/-!
# The domains which leave the cube of a cell — `lem:cell-energy`, (P)

The sum `𝔈_□` of Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`) contains, for
the points of the cell `□`, the terms of the domains in the cube `Q_c` of the side `½ ℓ_𝕋` about the
centre `c` of `□`.  Here `Q_c` is the set of the sites within `¼ ℓ_𝕋 - a₀` of `c`, one site less on
each side than the Core's: the closed cells of the Core's cube fill a cube of the side `½ ℓ_𝕋`, and
`def:regular-terms`(v), which the proof of the lemma applies to the domains in `Q_c`, asks for less
than half the torus (`Scales.fitsHalfTorus_siteBox`).  The property (P) of the proof compares the
sum over the translates of the cell with the total of the family, and "the other domains contribute
`ε`, by `def:regular-terms`(iii)".  This file has this estimate: a domain which contains a point of
`□` and leaves `Q_c` has a linear size of order `ℓ_𝕋/(M a_j)`, and a part of the rate `κ` gives a
factor which is exponentially small in it.

## Main definitions

* `largeTerms E j d₀`: the terms of a family of the domains with `d_j(X) ≥ d₀`.
* `CubeSystem.innerDomains`, `CubeSystem.outerDomains`: the domains in `Q_c` of the points of a
  cell, and those domains of any point which are not in the cube `Q_c` of its cell.

## Main statements

* `HasNearBounds.largeTerms`: the terms of the large domains have the bounds of
  `prop:near-derivatives` with the factor `e^{−(κ − κ') d₀}` and the rate `κ'`.
* `CubeSystem.partialPhi_eq_sum_innerDomains`: the sum over all the domains is the sum over the
  cells and the outer domains.
* `CubeSystem.le_linearSize_of_mem_outerDomains`: the outer domains have `d_{j+1}(X) ≥ ¼ m − 3`,
  `m = ℓ_𝕋/(M a_{j+1})`.

## References

* Core `lem:cell-energy`, the proof, (P); `def:regular-terms`(iii); `lem:cube-count`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField MultiscaleAverages SequenceAverages Lattices
  SequenceIndex Polarisation RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-! ### The terms of the large domains -/

section Large

variable {S : SeqDom}

open Classical in
/-- **The terms of the domains of the linear size at least `d₀`** of a family: the terms of the
other domains are replaced by `0`. -/
def largeTerms (E : TermFamily (N := N) S) (j : ℕ) (d₀ : ℝ) : TermFamily (N := N) S :=
  fun X p z ↦ if d₀ ≤ linearSize S j X then E X p z else 0

variable {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
  {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ d₀ : ℝ}
  {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))}

theorem nearTerm_largeTerms_of_le {X : Set (Tor (ellT S.L S.mT))} (h : d₀ ≤ linearSize S j X)
    (z : Tor (ellT S.L S.mT)) : nearTerm c (largeTerms E j d₀) X z = nearTerm c E X z :=
  funext fun _ ↦ ite_eq_left h

theorem nearTerm_largeTerms_of_lt {X : Set (Tor (ellT S.L S.mT))} (h : linearSize S j X < d₀)
    (z : Tor (ellT S.L S.mT)) : nearTerm c (largeTerms E j d₀) X z = 0 :=
  funext fun _ ↦ ite_eq_right h.not_ge

/-- A part of the sum with large domains only is the same for the terms of the large domains. -/
theorem partialPhi_largeTerms (h : ∀ y, ∀ X ∈ D y, d₀ ≤ linearSize S j X) :
    partialPhi S c (largeTerms E j d₀) D = partialPhi S c E D :=
  funext fun _ ↦ Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun X hX ↦
    congrFun (nearTerm_largeTerms_of_le (h y X hX) _) _

/-- **The terms of the large domains are small** (Core `def:regular-terms`(iii), as it is used for
"the other domains" in the proof of `lem:cell-energy`): a part `κ − κ'` of the rate in `d_j(X)`
gives the factor `e^{−(κ − κ') d₀}`. -/
theorem HasNearBounds.largeTerms (h : HasNearBounds c E r A κ δ) {κ' : ℝ} (hκ : κ' ≤ κ) (d₀ : ℝ) :
    HasNearBounds c (largeTerms E j d₀) r (A * Real.exp (-(κ - κ') * d₀)) κ' δ where
  pos := h.pos
  nonneg := mul_nonneg h.nonneg (Real.exp_pos _).le
  analyticAt y X hX B hB := by
    rcases le_or_gt d₀ (linearSize S j X) with hd | hd
    · rw [nearTerm_largeTerms_of_le hd]
      exact h.analyticAt y X hX B hB
    · rw [nearTerm_largeTerms_of_lt hd]
      exact analyticAt_const
  gauge_eq y X hX lam B hlam hB W hW := by
    rcases le_or_gt d₀ (linearSize S j X) with hd | hd
    · rw [nearTerm_largeTerms_of_le hd]
      exact h.gauge_eq y X hX lam B hlam hB W hW
    · rw [nearTerm_largeTerms_of_lt hd]
      rfl
  norm_le y X hX v i := by
    have hA := h.nonneg
    rcases le_or_gt d₀ (linearSize S j X) with hd | hd
    · rw [nearTerm_largeTerms_of_le hd]
      refine (h.norm_le y X hX v i).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        (by positivity)
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
      linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.2 hκ)]
    · rw [nearTerm_largeTerms_of_lt hd]
      have h₀ : iteratedFDeriv ℂ 2 (0 : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → ℂ) 0
          v = 0 := by
        exact DFunLike.congr_fun (congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℂ)
          (E := LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) two_ne_zero (0 : ℂ)) 0) v
      rw [h₀, norm_zero]
      positivity

end Large

/-! ### The domains which leave the cube `Q_c` -/

namespace CubeSystem

variable {C : CubeSystem} {j : ℕ} (hj : j + 1 ≤ C.k)

/-- The cell of the grid `π_{j+1}` of a point of `T^{(j+1)}`. -/
def levelCube (y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))) :
    (C.pi (j + 1) hj).Idx :=
  (C.pi (j + 1) hj).cubeOf ((C.cells (j + 1) hj).centre (C.levelCellEquiv hj y))

variable (C) in
/-- **The domains in `Q_c` with a base point in the cell** (Core `eq:cell-energy`): the domains
`X ⊂ Q_c` of the points of the cube `a` of `π_{j+1}`, `c` the centre of `a`. -/
def innerDomains (a : (C.pi (j + 1) hj).Idx) :
    Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1)) →
      Finset (Set (Tor (ellT C.seqDom.L C.seqDom.mT))) :=
  C.cellDomains hj (siteBox ((C.pi (j + 1) hj).centre a) (C.size / 4 - 1))
    ((C.pi (j + 1) hj).sites a)

variable (C) in
open Classical in
/-- **The other domains** (Core `lem:cell-energy`, the proof, (P)): the domains of a point which do
not lie in the cube `Q_c` of the cell of the point. -/
def outerDomains (y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))) :
    Finset (Set (Tor (ellT C.seqDom.L C.seqDom.mT))) :=
  polDomains C.seqDom hj (levelPoint C.seqDom (j + 1) y) \ C.innerDomains hj (levelCube hj y) y

theorem innerDomains_subset (a : (C.pi (j + 1) hj).Idx)
    (y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))) :
    C.innerDomains hj a y ⊆ polDomains C.seqDom hj (levelPoint C.seqDom (j + 1) y) :=
  cellDomains_subset _ _ y

theorem innerDomains_eq_empty {a : (C.pi (j + 1) hj).Idx}
    {y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))} (h : a ≠ levelCube hj y) :
    C.innerDomains hj a y = ∅ :=
  cellDomains_eq_empty fun hy ↦ h (CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hy)).symm

/-- **The sum over the domains is the sum over the cells and the rest** (Core `lem:cell-energy`, the
proof, (P)). -/
theorem partialPhi_eq_sum_innerDomains {hG : G.LieInput} {Q : PairSetting hG C.seqDom}
    (c : ZoneChart C.seqDom Q univ (j + 1) hj) (E : TermFamily (N := N) C.seqDom)
    (B : LBond (zoneT C.seqDom Q univ (j + 1) hj) → G.lieCSubmodule hG) :
    partialPhi C.seqDom c E (fun y ↦ polDomains C.seqDom hj (levelPoint C.seqDom (j + 1) y)) B =
      ∑ a, partialPhi C.seqDom c E (C.innerDomains hj a) B +
        partialPhi C.seqDom c E (C.outerDomains hj) B := by
  classical
  simp only [partialPhi]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single (levelCube hj y) (fun a _ ha ↦ by
    rw [innerDomains_eq_empty hj ha, Finset.sum_empty]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  exact ((add_comm _ _).trans (Finset.sum_sdiff (innerDomains_subset hj _ y))).symm

/-- **The domains which leave `Q_c` are large**: `d_{j+1}(X) ≥ ¼ m − 3`, `m = ℓ_𝕋/(M a_{j+1})` the
number of the cubes of `π_{j+1}` in a direction.  Such a domain contains the cube of its point, and
a point at the distance `¼ ℓ_𝕋` of the centre of this cube. -/
theorem le_linearSize_of_mem_outerDomains
    {y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))}
    {X : Set (Tor (ellT C.seqDom.L C.seqDom.mT))} (hX : X ∈ C.outerDomains hj y) :
    ((C.pi (j + 1) hj).num : ℝ) / 4 - 3 ≤ linearSize C.seqDom (j + 1) X := by
  classical
  obtain ⟨hX, hX'⟩ := Finset.mem_sdiff.1 hX
  rw [← congrFun (cellDomains_univ (hj := hj)) y, cellDomains,
    ite_eq_left (CubeGrid.mem_pointsIn.2 (Finset.mem_univ _))] at hX
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨hF, hyF, -⟩ := Finset.mem_filter.1 hF
  have hy : C.levelCellEquiv hj y ∈ (C.cells (j + 1) hj).pointsIn
      ((C.pi (j + 1) hj).sites (levelCube hj y)) :=
    CubeGrid.mem_pointsIn.2 (CubeGrid.mem_sites_cubeOf _)
  have hsub : ¬(C.pi (j + 1) hj).unionSites F ⊆
      siteBox ((C.pi (j + 1) hj).centre (levelCube hj y)) (C.size / 4 - 1) := fun h ↦ hX' <| by
    rw [innerDomains, cellDomains, ite_eq_left hy]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hF, hyF, h⟩)
  have hconn := Cubes.mem_domains.1 hF
  have hlin : linearSize C.seqDom (j + 1) (C.domainSet hj F) = (C.pi (j + 1) hj).linSize F :=
    DomainSeq.linearSize_toTorus_unionSites
      (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) hj (Or.inr hconn)
  rw [hlin]
  by_contra! hlt
  -- the size `D` for which the domain lies in `Q_c`
  have h0 : (0 : ℝ) ≤ (C.pi (j + 1) hj).linSize F := by
    rw [← hlin, linearSize_eq_size _ hj]
    exact size_nonneg (gridSide_pos _ _ _) _
  have hnum : 12 ≤ (C.pi (j + 1) hj).num := by
    have : (12 : ℝ) < (C.pi (j + 1) hj).num := by linarith
    exact_mod_cast this.le
  refine hsub ((CubeGrid.unionSites_subset_siteBox_centre (D := (C.pi (j + 1) hj).num / 4 - 2)
    hconn (hlt.le.trans ?_) (CubeGrid.mem_unionSites.1 (CubeGrid.mem_pointsIn.1 hyF))).trans
      (siteBox_mono _ ?_))
  · have h₁ : (C.pi (j + 1) hj).num / 4 - 2 + 3 = (C.pi (j + 1) hj).num / 4 + 1 := by omega
    have h₂ : ((C.pi (j + 1) hj).num : ℝ) / 4 ≤ ((C.pi (j + 1) hj).num / 4 + 1 : ℕ) := by
      rw [div_le_iff₀ four_pos]
      exact_mod_cast (by omega : (C.pi (j + 1) hj).num ≤ ((C.pi (j + 1) hj).num / 4 + 1) * 4)
    rw [← h₁] at h₂
    push_cast at h₂ ⊢
    linarith
  · -- `ℓ_𝕋 = 2 L^{m_𝕋 + k}` and the side `s = M L^{j+1} ≥ 3` is odd, so that the number of the
    -- cubes in a direction is `m = 4b + 2`, and `(m / 4) s = b s ≤ ¼ ℓ_𝕋 - 1`
    rw [Nat.sub_add_cancel (by omega)]
    have key (s m e : ℕ) (hs : Odd s) (h3 : 3 ≤ s) (he : Odd e) (h : s * m = 2 * e) :
        m / 4 * s ≤ 2 * e / 4 - 1 := by
      obtain ⟨t, rfl⟩ : Even m :=
        (Nat.even_mul.1 (by rw [h]; exact even_two_mul e)).resolve_left (Nat.not_even_iff_odd.2 hs)
      have hst : s * t = e := by
        have : 2 * (s * t) = 2 * e := by rw [← h]; ring
        omega
      obtain ⟨b, rfl⟩ := (Nat.odd_mul.1 (by rw [hst]; exact he)).2
      obtain ⟨a, rfl⟩ := he
      rw [show (2 * b + 1 + (2 * b + 1)) / 4 = b by omega]
      have hbs : 2 * (b * s) + s = 2 * a + 1 := by rw [← hst]; ring
      generalize b * s = P at hbs ⊢
      omega
    refine key _ _ _ ?_ ?_ C.odd_L.pow (C.pi (j + 1) hj).side_mul_num
    · rw [C.pi_side]
      exact C.odd_L.pow.mul C.odd_L.pow
    · rw [C.pi_side]
      calc 3 ≤ C.L := C.three_le_L
        _ ≤ C.L ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) _
        _ ≤ C.M * C.L ^ (j + 1) := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)

end CubeSystem

end WilsonLoop

end CoreLean
