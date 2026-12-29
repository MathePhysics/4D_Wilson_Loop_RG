module

public import CoreLean.WilsonLoop.Core.Collection

/-!
# The collected terms

Core (`BALABAN_CORE.tex`) `def:collection`(i), (ii) and `eq:collected-terms`: the terms of a family
of `𝐑`-terms at the scale `j` collected into terms of the scale `m = j + D`.

* `CubeSystem.unionSites_enlargeIter_subset_contractIter`: `X^{∼w} ⊆ X^{(D)}` for `w = 0`, and for
  `w ≤ 3` if `D ≥ 2` (`lem:collected-terms`(i)).
* `RTermFamily.valueOn`: `𝐑(X, q|_X)` for a pair `q` on a set which contains `X^{∼w}`.
* `RTermFamily.collectedFamily`: the family `eq:collected-terms` (`def:collection`(i)).
* `Label.collectedWeight`, `RTermFamily.collectedBoundary`: the collected boundary term
  (`def:collection`(ii)).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- The parents of two cubes within distance `r` are within distance `r'` if `r ≤ t r'`, `t` the
ratio of the sides. -/
theorem Near.parent_of_le (h : g.side ∣ G.side) {r r' : ℕ} (hr : r ≤ G.side / g.side * r')
    {c c' : g.Idx} (hcc' : Cubes.Near r c c') :
    Cubes.Near r' (CubeGrid.parent g G c) (CubeGrid.parent g G c') := near_iff.2 fun μ => by
  have ht := odd_div_side h
  have hmul := div_side_mul_num h
  simp only [CubeGrid.parent]
  rw [← cd_sub_blockCtr_le_iff hmul ht]
  calc cd (c μ - blockCtr (G.side / g.side) (blockIdx (G.side / g.side) G.num (c' μ)))
      ≤ cd (c μ - c' μ) +
        cd (c' μ - blockCtr (G.side / g.side) (blockIdx (G.side / g.side) G.num (c' μ))) :=
        cd_sub_le _ _ _
    _ ≤ r + (G.side / g.side - 1) / 2 :=
        add_le_add (near_iff.1 hcc' μ) (cd_sub_blockCtr_blockIdx_le hmul ht _)
    _ ≤ (G.side / g.side - 1) / 2 + G.side / g.side * r' := by
        rw [add_comm]; exact Nat.add_le_add_left hr _

/-- `X^{∼r} ⊆ (X')^{∼1}` for the cover `X'` of `X` by cubes of `G`, if `r ≤ t`. -/
theorem unionSites_enlargeIter_subset_enlarge_cover (h : g.side ∣ G.side) {r : ℕ}
    (hr : r ≤ G.side / g.side) (X : Finset g.Idx) :
    g.unionSites (enlargeIter r X) ⊆ G.unionSites (enlarge (cover g G X)) := by
  intro x hx
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 (mem_unionSites.1 hx)
  refine mem_unionSites.2 (mem_enlarge.2 ⟨parent g G c, mem_cover.2 ⟨c, hc, rfl⟩, ?_⟩)
  rw [← parent_cubeOf h]
  exact CubeGrid.Near.parent_of_le (r' := 1) h (by rwa [mul_one]) hcx

end CubeGrid

namespace CubeSystem

variable {C : CubeSystem} {j : ℕ}

/-- **`X^{∼w} ⊆ X^{(D)}`** (Core, `lem:collected-terms`(i)), for `w = 0`, and for `w ≤ 3` if
`D ≥ 2`. -/
theorem unionSites_enlargeIter_subset_contractIter {D w : ℕ} (hw : w = 0 ∨ w ≤ 3 ∧ 2 ≤ D)
    (h : j + D ≤ C.k) (X : Finset (C.pi j (by omega)).Idx) :
    (C.pi j (by omega)).unionSites (enlargeIter w X) ⊆
      (C.pi (j + D) h).unionSites (C.contractIter j D h X) := by
  rcases hw with rfl | ⟨hw, hD⟩
  · exact unionSites_subset_contractIter h X
  induction D, hD using Nat.le_induction with
  | base =>
    have hs := C.pi_side_dvd_pi_of_le (j := j) (i := j + 1) (by omega) (by omega)
    have hr : w ≤ (C.pi (j + 1) (by omega)).side / (C.pi j (by omega)).side := by
      have h3 := C.three_le_L
      have hM : 0 < C.M * C.L ^ j := by have := (C.pi j (by omega)).side_pos; rwa [C.pi_side] at this
      rw [CubeSystem.pi_side, CubeSystem.pi_side, pow_succ, ← mul_assoc, Nat.mul_div_cancel_left _ hM]
      omega
    refine (CubeGrid.unionSites_enlargeIter_subset_enlarge_cover hs hr X).trans ?_
    refine (CubeGrid.unionSites_mono (enlarge_mono (CubeGrid.cover_subset_meet X))).trans ?_
    exact CubeGrid.unionSites_enlarge_subset_meet (C.pi_side_dvd_pi_of_le (by omega) _) _
  | succ D _ ih =>
    exact (ih (by omega) X).trans
      (CubeGrid.unionSites_subset_meet (C.pi_side_dvd_pi_of_le (by omega) _) _)

end CubeSystem

variable {N : ℕ}

/-- **`𝐑(X, q|_X)`** at a pair `q` on a set `Y`: the term at the restriction of `q` to the set
`X^{∼w}` of the term, if `Y` contains it. -/
def RTermFamily.valueOn {n : ℕ} [NeZero n] {π : CubeGrid n} (R : RTermFamily N π)
    (X : Finset π.Idx) {Y : Finset (Site n)} (q : PairOn N Y) : ℂ := by
  classical exact if h : R.sites X ⊆ Y then R X (q.restrict h) else 0

theorem RTermFamily.valueOn_eq {n : ℕ} [NeZero n] {π : CubeGrid n} (R : RTermFamily N π)
    {X : Finset π.Idx} {Y : Finset (Site n)} (h : R.sites X ⊆ Y) (q : PairOn N Y) :
    R.valueOn X q = R X (q.restrict h) := by
  rw [valueOn, dite_eq_left h]

open Classical in
/-- The domains `X ∈ 𝐃_j` with `X^{(D)} = X̂`. -/
def CubeSystem.collectedFrom (C : CubeSystem) (j D : ℕ) (h : j + D ≤ C.k)
    (Xh : Finset (C.pi (j + D) h).Idx) : Finset (Finset (C.pi j (by omega)).Idx) :=
  (Cubes.domains (C.pi j (by omega)).num).filter fun X ↦ C.contractIter j D h X = Xh

variable {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}

/-- **The collected family** of a family of `𝐑`-terms (Core, `eq:collected-terms`,
`def:collection`(i)): `𝐄'(X̂, q, z) = N_{X̂}^{-1} Σ_{X^{(D)} = X̂} 𝐑(X, q|_X)`, with the number `N_{X̂}`
of the points of `T^{(j+D)}` in `X̂`. -/
def RTermFamily.collectedFamily (R : RTermFamily N (C.pi j hj)) (D : ℕ) (h : j + D ≤ C.k) :
    RegularFamily N (C.pi (j + D) h) (C.cells (j + D) h) where
  toFun Xh q _ :=
    (((C.cells (j + D) h).pointsIn ((C.pi (j + D) h).unionSites Xh)).card : ℂ)⁻¹ *
      ∑ X ∈ CubeSystem.collectedFrom C j D h Xh, R.valueOn X q

open Classical in
/-- **The weight `w_{X̂}`** of a collected boundary term (Core, `def:collection`(ii)): `1` if `X̂` is
not contained in `Λ_m`, and otherwise the fraction of the points of `T^{(m)}` in `X̂` which do not
lie in `Λ_m^{∼-1}`. -/
def Label.collectedWeight {n : ℕ} (ℓ : Label C n) (m : ℕ) (hm : m ≤ C.k)
    (Xh : Finset (C.pi m hm).Idx) : ℝ :=
  if (C.pi m hm).unionSites Xh ⊆ ℓ.Λ m then
    (((C.cells m hm).pointsIn ((C.pi m hm).unionSites Xh \ ℓ.innerΛ m hm)).card : ℝ) /
      ((C.cells m hm).pointsIn ((C.pi m hm).unionSites Xh)).card
  else 1

open Classical in
/-- **The collected boundary term** of a family of `𝐑`-terms (Core, `def:collection`(ii)):
`𝐁(X̂, q) = w_{X̂} Σ_X 𝐑(X, q|_X)`, the sum over the domains `X` in `Λ_j^{∼-1}` with `X^{(D)} = X̂`. -/
def RTermFamily.collectedBoundary (R : RTermFamily N (C.pi j hj)) {n : ℕ} (ℓ : Label C n) (D : ℕ)
    (h : j + D ≤ C.k) (Xh : Finset (C.pi (j + D) h).Idx)
    (q : PairOn N ((C.pi (j + D) h).unionSites Xh)) : ℂ :=
  ℓ.collectedWeight (j + D) h Xh *
    ∑ X ∈ (CubeSystem.collectedFrom C j D h Xh).filter fun X ↦ (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj,
      R.valueOn X q

theorem Label.collectedWeight_mem {n : ℕ} (ℓ : Label C n) (m : ℕ) (hm : m ≤ C.k)
    (Xh : Finset (C.pi m hm).Idx) : ℓ.collectedWeight m hm Xh ∈ Set.Icc (0 : ℝ) 1 := by
  unfold collectedWeight
  split_ifs
  · refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    exact_mod_cast card_le_card fun z hz ↦ by
      rw [CubeGrid.mem_pointsIn] at hz ⊢
      exact (mem_sdiff.1 hz).1
  · exact ⟨zero_le_one, le_rfl⟩

end CoreLean.WilsonLoop

end
