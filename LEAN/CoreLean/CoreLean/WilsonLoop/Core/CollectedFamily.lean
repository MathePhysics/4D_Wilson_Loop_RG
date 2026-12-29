module

public import CoreLean.WilsonLoop.Core.Collection

/-!
# The collected family of a family of `𝐑`-terms, and the second family of a step

A family of `𝐑`-terms at the scale `j` is kept for `D_j` steps and then *collected* into a family
of regular terms of the scale `m_j = j + D_j` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:collection`(i), `lem:collected-terms`, `eq:collected-terms`):

`𝐄'(X̂, q, z) = (1 / N_X̂) ∑_{X : X^{(D)} = X̂} 𝐑(X, q|_X)`,

the sum over the domains `X ∈ 𝐃_j` which the contraction `X ↦ X^{(D)}` carries to `X̂ ∈ 𝐃_m`, and
`N_X̂` the number of the points of `T^{(m)}` in `X̂`: the sum of the terms is divided equally among
these points.  The second family of regular terms of the step `n + 1` (Core `thm:collected-step`,
`eq:collected-step`) is

`𝐄^{(n+1)}_c = 𝐄^{(n+1)}_g + ∑_{j : m_j = n + 1} 𝐄'_j`,
`𝐄^{(n+1)}_g(X, ·, z) = (𝖤_c - 𝖤)(X; ·) / N_X`,

whose first part is the increment of the fluctuation integral by the second families, divided
equally among the points of the polymer in the same way.

## Main definitions

* `CoreLean.WilsonLoop.RegularFamily.ofPolymer F`, `RegularFamily.ofPolymerₗ`: the family which
  divides a function `F(X̂; ·)` of the pairs on the unions of cubes equally among the points of the
  lattice in `X̂`, a `ℂ`-linear map; the
  additive structure of the families of regular terms (`AddCommGroup`, `Module ℂ`).
* `CoreLean.WilsonLoop.RTermFamily.collectSum`, `RTermFamily.collect`,
  `RTermFamily.collectDomain`: the sum `∑_{X^{(D)} = X̂} 𝐑(X, q|_X)`, the collected family
  `eq:collected-terms` and the pairs at which it is defined.
* `CoreLean.WilsonLoop.CubeSystem.secondFamily`: the family `eq:collected-step`, for a given
  increment `𝖤_c - 𝖤` of the fluctuation integral and given families of `𝐑`-terms.

## Main statements

* `CubeSystem.unionSites_enlargeIter_three_subset_contractTo`,
  `RTermFamily.sites_subset_contractTo`:
  **`lem:collected-terms`(i), first part**: `X^{∼w} ⊆ X^{(D)}` for `w = 0`, and for `w = 3` if
  `D ≥ 2`.
* `RegularFamily.sum_pointsIn_ofPolymer`: the terms of `ofPolymer F` at the points of `X̂` sum to
  `F(X̂; ·)`.
* `RTermFamily.sum_sumIn_collect`: **`lem:collected-terms`(iii), first sentence**: on the torus,
  the sum over the points `z` of the collected family at a configuration is the sum of the
  `𝐑`-terms over all the domains, "every `X` having exactly one set `X^{(D)}`";
  `CubeSystem.sum_sumIn_secondFamily`: the same for the second family of a step.
* `RTermFamily.trivial_mem_collectDomain`: the collected term is defined at the trivial pair.

## Implementation notes

* **`N_X̂`** is the number of the points of `T^{(m)}` in `X̂` (`lem:collected-terms`, before
  `eq:collected-terms`; `def:collection`(i): the sum "divided equally among the points of
  `T^{(m_j)}` in `X̂`"), `#(T^{(m)} ∩ X̂) = #X̂ M⁴` (`CubeGrid.card_pointsIn_unionSites`).  The
  value of `𝐄'(X̂, q, z)` does not depend on `z`; the families are total functions, and only their
  values at the points of `X̂` are read (`RegularFamily.sumIn`).
* **The restriction `q|_X`** is the restriction to the set `X^{∼w}` of the term
  (`RTermFamily.sites`); it is defined when `X^{∼w} ⊆ X̂`, which holds under the hypotheses of
  `lem:collected-terms` (`RTermFamily.sites_subset_contractTo`).  The definition reads the term
  where the inclusion holds and `0` elsewhere, so it is total; under the hypotheses of the lemma
  the second case does not occur.
* **The contraction** `X ↦ X^{(D)}` is `CubeSystem.contractTo` (`Core/Collection.lean`), indexed
  by its target scale, so that the scales `j` with `m_j = n + 1` are all collected into the grid of
  the scale `n + 1`; the collected domains of a label (`Label.collectSites`) use the same map.
* **What is not here.**  The increment `𝖤_c - 𝖤` of the fluctuation integral by the second
  families (Core `thm:small-field-step`, `thm:collected-step`) is not formalised: `secondFamily`
  takes it as an argument.  The families of `𝐑`-terms of the run are not formed yet
  (`thm:r-operation`(ii)–(iv)).  The bound `eq:collected-bound`, (ii), the reflections of (iii),
  (iv) and (v) of `lem:collected-terms` are not proved here.

## References

* Core, `def:collection`, `lem:collected-terms`, `eq:collected-terms`, `thm:collected-step`,
  `eq:collected-step`, `lem:contracted-geometry`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The contraction to a scale -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- Every cube is its own parent in its own grid. -/
@[simp]
theorem parent_self (c : g.Idx) : parent g g c = c := by
  rw [← cubeOf_centre_eq_parent dvd_rfl, cubeOf_centre]

/-- A union of cubes of a grid refined in the same grid is itself. -/
@[simp]
theorem refine_self (X : Finset g.Idx) : refine g g X = X := by
  ext c
  rw [mem_refine, parent_self]

/-- **The sites of `X^{∼k}`**: the sites within `(side - 1) / 2 + k side` of the centre of a cube
of `X`. -/
theorem unionSites_enlargeIter (X : Finset g.Idx) (k : ℕ) :
    g.unionSites (Cubes.enlargeIter k X) =
      X.biUnion fun Q ↦ siteBox (g.centre Q) ((g.side - 1) / 2 + k * g.side) := by
  simpa using unionSites_enlargeIter_refine (dvd_refl g.side) X k

/-- **A nonempty union of cubes contains a point of a finer lattice**: the lattice of a grid `c`
whose side divides that of `π`. -/
theorem pointsIn_unionSites_nonempty {c π : CubeGrid n} (h : c.side ∣ π.side) {X : Finset π.Idx}
    (hX : X.Nonempty) : (c.pointsIn (π.unionSites X)).Nonempty := by
  rw [← card_pos, card_pointsIn_unionSites h]
  have : 0 < π.side / c.side := Nat.div_pos (Nat.le_of_dvd π.side_pos h) c.side_pos
  positivity

end CubeGrid

namespace CubeSystem

variable {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}

/-- **`X^{∼3} ⊆ X^{(D)}` for `D ≥ 2`** (Core, the proof of `lem:collected-terms`(i)): `X^{(2)}`
contains the cubes of `π_{j+1}` which touch `X^{(1)} ⊇ X`, hence every site within the distance
`M a_{j+1} = L M a_j ≥ 3 M a_j` of `X`, which contains `X^{∼3}`. -/
theorem unionSites_enlargeIter_three_subset_contractTo {m : ℕ} (hjm : j + 2 ≤ m) (hm : m ≤ C.k)
    (X : Finset (C.pi j hj).Idx) :
    (C.pi j hj).unionSites (Cubes.enlargeIter 3 X) ⊆
      (C.pi m hm).unionSites (C.contractTo hj (by omega) hm X) := by
  have h1 : j + 1 ≤ C.k := by omega
  have h2 : j + 2 ≤ C.k := by omega
  have hgG := C.pi_side_dvd_pi_of_le (j := j) (Nat.le_succ j) h1
  have hYX : C.contractTo hj (Nat.le_succ j) h1 X =
      CubeGrid.meet (C.pi j hj) (C.pi (j + 1) h1) X := by
    rw [contractTo_succ le_rfl h1, contractTo_self]
  have hside : (C.pi (j + 1) h1).side = (C.pi j hj).side * C.L := by
    simp only [CubeSystem.pi_side, pow_succ, mul_assoc]
  have hL : 3 ≤ C.L := C.three_le_L
  have step₁ : (C.pi j hj).unionSites (Cubes.enlargeIter 3 X) ⊆
      (C.pi (j + 1) h1).unionSites (Cubes.enlarge (C.contractTo hj (Nat.le_succ j) h1 X)) := by
    refine (CubeGrid.unionSites_mono (Cubes.enlargeIter_mono
      (hYX ▸ CubeGrid.subset_refine_meet X) 3)).trans ?_
    rw [← Cubes.enlargeIter_one, CubeGrid.unionSites_enlargeIter_refine hgG,
      CubeGrid.unionSites_enlargeIter]
    refine biUnion_mono fun Q _ ↦ siteBox_mono _ ?_
    rw [hside]
    nlinarith [(C.pi j hj).side_pos]
  refine step₁.trans ((CubeGrid.unionSites_enlarge_subset_meet
    (C.pi_side_dvd_pi_of_le (Nat.le_succ _) h2) _).trans ?_)
  rw [← contractTo_succ (Nat.le_succ j) h2]
  exact unionSites_contractTo_subset (by omega) hjm hm X

end CubeSystem

/-! ### The additive structure of the families of regular terms -/

namespace RegularFamily

variable {N n : ℕ} [NeZero n] {π c : CubeGrid n}

instance : Add (RegularFamily N π c) := ⟨fun E E' ↦ ⟨fun X q z ↦ E X q z + E' X q z⟩⟩

instance : Neg (RegularFamily N π c) := ⟨fun E ↦ ⟨fun X q z ↦ -E X q z⟩⟩

instance : Sub (RegularFamily N π c) := ⟨fun E E' ↦ ⟨fun X q z ↦ E X q z - E' X q z⟩⟩

instance {R : Type*} [SMul R ℂ] : SMul R (RegularFamily N π c) :=
  ⟨fun r E ↦ ⟨fun X q z ↦ r • E X q z⟩⟩

@[simp] theorem add_apply (E E' : RegularFamily N π c) (X : Finset π.Idx)
    (q : PairOn N (π.unionSites X)) (z : c.Idx) : (E + E') X q z = E X q z + E' X q z := rfl

@[simp] theorem neg_apply (E : RegularFamily N π c) (X : Finset π.Idx)
    (q : PairOn N (π.unionSites X)) (z : c.Idx) : (-E) X q z = -E X q z := rfl

@[simp] theorem sub_apply (E E' : RegularFamily N π c) (X : Finset π.Idx)
    (q : PairOn N (π.unionSites X)) (z : c.Idx) : (E - E') X q z = E X q z - E' X q z := rfl

@[simp] theorem smul_apply {R : Type*} [SMul R ℂ] (r : R) (E : RegularFamily N π c)
    (X : Finset π.Idx) (q : PairOn N (π.unionSites X)) (z : c.Idx) :
    (r • E) X q z = r • E X q z := rfl

theorem toFun_injective :
    Function.Injective (toFun : RegularFamily N π c → (X : Finset π.Idx) →
      PairOn N (π.unionSites X) → c.Idx → ℂ) :=
  fun _ _ h ↦ ext fun X q z ↦ congrFun (congrFun (congrFun h X) q) z

/-- **The families of regular terms form a group** under the addition of the terms: the sums of
families of `eq:collected-step` and of `def:density`(ii). -/
instance : AddCommGroup (RegularFamily N π c) :=
  toFun_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The terms of a family, as an additive map of the families. -/
def coeFnAddMonoidHom :
    RegularFamily N π c →+ ((X : Finset π.Idx) → PairOn N (π.unionSites X) → c.Idx → ℂ) where
  toFun := toFun
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The families of regular terms form a complex vector space. -/
instance : Module ℂ (RegularFamily N π c) :=
  toFun_injective.module ℂ coeFnAddMonoidHom fun _ _ ↦ rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (E : ι → RegularFamily N π c) (X : Finset π.Idx)
    (q : PairOn N (π.unionSites X)) (z : c.Idx) : (∑ i ∈ s, E i) X q z = ∑ i ∈ s, E i X q z := by
  change coeFnAddMonoidHom (∑ i ∈ s, E i) X q z = _
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  rfl

variable {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) (Λ : Finset (Site n)) (U : Config N n)
  (z : c.Idx)

/-- The sum over the domains in `Λ` is additive in the family. -/
@[simp]
theorem sumIn_add (E E' : RegularFamily N π c) :
    (E + E').sumIn a hG Λ U z = E.sumIn a hG Λ U z + E'.sumIn a hG Λ U z := by
  simp only [sumIn, add_apply, sum_add_distrib]

@[simp]
theorem sumIn_zero : (0 : RegularFamily N π c).sumIn a hG Λ U z = 0 := by
  simp [sumIn]

@[simp]
theorem sumIn_sum {ι : Type*} (s : Finset ι) (E : ι → RegularFamily N π c) :
    (∑ i ∈ s, E i).sumIn a hG Λ U z = ∑ i ∈ s, (E i).sumIn a hG Λ U z := by
  simp only [sumIn, sum_apply]
  exact Finset.sum_comm

/-- **The sum of a family over the domains of the torus and the points of the lattice** is the
sum over the domains `X ∈ 𝐃_j` of the sums of its terms over the points of `T^{(j)}` in `X`. -/
theorem sum_sumIn_univ (E : RegularFamily N π c) :
    ∑ z, E.sumIn a hG univ U z =
      ∑ X ∈ Cubes.domains π.num, ∑ z ∈ c.pointsIn (π.unionSites X),
        E X (PairOn.ofCurrent a hG (π.unionSites X) U) z := by
  simp only [sumIn, subset_univ, and_true]
  exact Finset.sum_comm' fun z X ↦ by simp [and_comm]

/-! ### Dividing a function of the pairs equally among the points -/

variable (c) in
/-- **The family which divides a function equally among the points** (Core, `def:collection`(i):
the collected family "divides the sum of the terms … equally among the points of `T^{(m_j)}` in
`X̂`"; `eq:collected-terms`, `eq:collected-step`): for a function `F(X; ·)` of the pairs on the
unions `X` of cubes of the grid `π`, the term `F(X; q) / N_X` at every point `z`, `N_X` the number
of the points of the lattice of `c` in `X`.  Only its values at the points of `X` are read. -/
def ofPolymer (F : (X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ) : RegularFamily N π c :=
  ⟨fun X q _ ↦ F X q / #(c.pointsIn (π.unionSites X))⟩

@[simp]
theorem ofPolymer_apply (F : (X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ)
    (X : Finset π.Idx) (q : PairOn N (π.unionSites X)) (z : c.Idx) :
    ofPolymer c F X q z = F X q / #(c.pointsIn (π.unionSites X)) := rfl

@[simp]
theorem ofPolymer_zero : ofPolymer c (0 : (X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ) = 0 :=
  ext fun _ _ _ ↦ zero_div _

@[simp]
theorem ofPolymer_add (F F' : (X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ) :
    ofPolymer c (F + F') = ofPolymer c F + ofPolymer c F' :=
  ext fun _ _ _ ↦ add_div _ _ _

@[simp]
theorem ofPolymer_smul (r : ℂ) (F : (X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ) :
    ofPolymer c (r • F) = r • ofPolymer c F :=
  ext fun _ _ _ ↦ mul_div_assoc _ _ _

variable (N π c) in
/-- **`ofPolymer` is `ℂ`-linear**: the family which divides a function equally among the points,
as a linear map of the functions. -/
def ofPolymerₗ :
    ((X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ) →ₗ[ℂ] RegularFamily N π c where
  toFun := ofPolymer c
  map_add' := ofPolymer_add
  map_smul' := ofPolymer_smul

@[simp]
theorem ofPolymerₗ_apply (F : (X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ) :
    ofPolymerₗ N π c F = ofPolymer c F :=
  rfl

/-- **The terms at the points of `X` sum to `F(X; ·)`** if `X` contains a point of the lattice. -/
theorem sum_pointsIn_ofPolymer (F : (X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ)
    {X : Finset π.Idx} (hX : (c.pointsIn (π.unionSites X)).Nonempty)
    (q : PairOn N (π.unionSites X)) :
    ∑ z ∈ c.pointsIn (π.unionSites X), ofPolymer c F X q z = F X q := by
  simp only [ofPolymer_apply, sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hX.card_pos.ne')

/-- **The sum of `ofPolymer F` over the torus** is the sum of `F` over the domains, at the pairs of
a configuration. -/
theorem sum_sumIn_univ_ofPolymer (h : c.side ∣ π.side)
    (F : (X : Finset π.Idx) → PairOn N (π.unionSites X) → ℂ) :
    ∑ z, (ofPolymer c F).sumIn a hG univ U z =
      ∑ X ∈ Cubes.domains π.num, F X (PairOn.ofCurrent a hG (π.unionSites X) U) := by
  rw [sum_sumIn_univ]
  exact sum_congr rfl fun X hX ↦ sum_pointsIn_ofPolymer F
    (CubeGrid.pointsIn_unionSites_nonempty h (Cubes.mem_domains.1 hX).nonempty) _

end RegularFamily

/-! ### The collected family -/

namespace RTermFamily

section FitsCollection

variable {N n : ℕ} [NeZero n] {π : CubeGrid n} (R : RTermFamily N π)

/-- **A family of `𝐑`-terms fits a collection of the depth `D`** (Core `lem:collected-terms`(i)):
its width `w` is `0`, or `3` with `D ≥ 2`, so that the set `X^{∼w}` of every term lies in
`X^{(D)}` (`sites_subset_contractTo`) and the term can be read on the collected domain. -/
def FitsCollection (D : ℕ) : Prop :=
  R.width = 0 ∨ R.width = 3 ∧ 2 ≤ D

variable {R}

theorem FitsCollection.mono {D D' : ℕ} (h : R.FitsCollection D) (hD : D ≤ D') :
    R.FitsCollection D' :=
  h.imp_right fun h ↦ ⟨h.1, h.2.trans hD⟩

/-- A family of the width `0` or `3` fits every collection of a depth `D ≥ 2`. -/
theorem fitsCollection_of_width_eq (h : R.width = 0 ∨ R.width = 3) {D : ℕ} (hD : 2 ≤ D) :
    R.FitsCollection D :=
  h.imp_right fun h ↦ ⟨h, hD⟩

/-- A family of the width `0` or `3` fits the collection of its scale, of the depth `D_j ≥ 2`
(`CollectionRadii.two_le_depth`). -/
theorem fitsCollection_depth (h : R.width = 0 ∨ R.width = 3) (ρ : CollectionRadii)
    (C : CubeSystem) (j : ℕ) : R.FitsCollection (ρ.depth C j) :=
  fitsCollection_of_width_eq h (ρ.two_le_depth j)

/-- The bounded families of `𝐑`-terms (`RTermFamily.IsBounded`, of the width `0` or `3`) fit every
collection of a depth `D ≥ 2`. -/
theorem IsBounded.fitsCollection {G : GaugeGroup N}
    {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {ρ : CubeGrid n} {ϱ κ : ℝ}
    (h : R.IsBounded G 𝔘 ρ ϱ κ) {D : ℕ} (hD : 2 ≤ D) :
    R.FitsCollection D :=
  fitsCollection_of_width_eq h.width_eq hD

end FitsCollection

variable {N : ℕ} {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k} (R : RTermFamily N (C.pi j hj)) {m : ℕ}
  (hjm : j ≤ m) (hm : m ≤ C.k)

/-- **`X^{∼w} ⊆ X^{(D)}`** (Core, `lem:collected-terms`(i), first part) for a family which fits
the collection of the depth `D = m - j`: of the width `w = 0`, or of the width `3` if `D ≥ 2`. -/
theorem sites_subset_contractTo (hw : R.FitsCollection (m - j)) (X : Finset (C.pi j hj).Idx) :
    R.sites X ⊆ (C.pi m hm).unionSites (C.contractTo hj hjm hm X) := by
  rcases hw with hw | ⟨hw, hjm₂⟩
  · simpa [RTermFamily.sites, hw, Cubes.enlargeIter] using
      CubeSystem.unionSites_subset_contractTo hjm hm X
  · rw [RTermFamily.sites, hw]
    exact CubeSystem.unionSites_enlargeIter_three_subset_contractTo (by omega) hm X

/-- **The sum of the terms collected at `X̂`** (Core, `eq:collected-terms` without the factor
`1 / N_X̂`, and the sum of the collected boundary term of `def:collection`(ii) without the weight):
`∑_{X ∈ 𝐃_j, X^{(D)} = X̂} 𝐑(X, q|_X)`, `D = m - j`, the restriction `q|_X` to the set `X^{∼w}` of
the term.  A term whose set does not lie in `X̂` (which does not occur under the hypotheses of
`lem:collected-terms`, `sites_subset_contractTo`) counts as `0`. -/
def collectSum (Y : Finset (C.pi m hm).Idx) (q : PairOn N ((C.pi m hm).unionSites Y)) : ℂ :=
  ∑ X ∈ Cubes.domains (C.pi j hj).num with C.contractTo hj hjm hm X = Y,
    if h : R.sites X ⊆ (C.pi m hm).unionSites Y then R X (q.restrict h) else 0

/-- **The collected family** of a family of `𝐑`-terms at the scale `j`, at the scale `m ≥ j`
(Core, `def:collection`(i), `lem:collected-terms`, `eq:collected-terms`):
`𝐄'(X̂, q, z) = (1 / N_X̂) ∑_{X : X^{(D)} = X̂} 𝐑(X, q|_X)`, `D = m - j`, `N_X̂` the number of the
points of `T^{(m)}` in `X̂`.  The Core collects the family of the scale `j` at `m = m_j = j + D_j`
(`CollectionRadii.collectScale`). -/
def collect : RegularFamily N (C.pi m hm) (C.cells m hm) :=
  RegularFamily.ofPolymer (C.cells m hm) (R.collectSum hjm hm)

/-- **The pairs at which the collected term is defined** (Core, `lem:collected-terms`: "at the pairs
`q` on `X̂` whose restrictions lie in the domains of these terms"). -/
def collectDomain (Y : Finset (C.pi m hm).Idx) : Set (PairOn N ((C.pi m hm).unionSites Y)) :=
  {q | ∀ X ∈ Cubes.domains (C.pi j hj).num, C.contractTo hj hjm hm X = Y →
    ∃ h : R.sites X ⊆ (C.pi m hm).unionSites Y, q.restrict h ∈ R.domain X}

@[simp]
theorem collect_apply (Y : Finset (C.pi m hm).Idx) (q : PairOn N ((C.pi m hm).unionSites Y))
    (z : (C.cells m hm).Idx) :
    R.collect hjm hm Y q z =
      R.collectSum hjm hm Y q / #((C.cells m hm).pointsIn ((C.pi m hm).unionSites Y)) :=
  rfl

/-- **The trivial pair is a pair of the collected term** when it lies in the domains of the
terms (`RTermFamily.IsBounded.trivial_mem`), under the hypotheses of `lem:collected-terms`. -/
theorem trivial_mem_collectDomain (hw : R.FitsCollection (m - j))
    (htriv : ∀ X ∈ Cubes.domains (C.pi j hj).num, PairOn.trivial ∈ R.domain X)
    (Y : Finset (C.pi m hm).Idx) : PairOn.trivial ∈ R.collectDomain hjm hm Y := by
  rintro X hX rfl
  exact ⟨R.sites_subset_contractTo hjm hm hw X, by
    rw [PairOn.restrict_trivial]; exact htriv X hX⟩

@[simp]
theorem collect_zero : (0 : RTermFamily N (C.pi j hj)).collect hjm hm = 0 :=
  RegularFamily.ext fun _ _ _ ↦ by
    rw [collect_apply, collectSum, sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl, zero_div]
    rfl

/-- **The sum of the collected family over the torus is the sum of the `𝐑`-terms** (Core,
`lem:collected-terms`(iii), first sentence: "every `X` has exactly one set `X^{(D)}`, so that the
sum over `X̂ ∈ 𝐃_m` and over `z` of the functions `eq:collected-terms` at a pair `(U, J(U))` is
`∑_X 𝐑(X, (U, J(U))|_X)`, over all the domains `X ∈ 𝐃_j`"). -/
theorem sum_sumIn_collect {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) (U : Config N C.size)
    (hw : R.FitsCollection (m - j)) :
    ∑ z, (R.collect hjm hm).sumIn a hG univ U z =
      ∑ X ∈ Cubes.domains (C.pi j hj).num, R X (PairOn.ofCurrent a hG (R.sites X) U) := by
  rw [collect, RegularFamily.sum_sumIn_univ_ofPolymer _ _ _ (C.cells_side_dvd_pi hm),
    ← sum_fiberwise_of_maps_to (fun X hX ↦ CubeSystem.contractTo_mem_domains hjm hm hX)]
  refine sum_congr rfl fun Y _ ↦ sum_congr rfl fun X hX ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd ((R.sites_subset_contractTo hjm hm hw X).trans (by rw [(mem_filter.1 hX).2])) h

end RTermFamily

/-! ### The second family of regular terms of a step -/

namespace CubeSystem

variable {N : ℕ} (C : CubeSystem) (ρ : CollectionRadii)

variable {C} (R : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) {n : ℕ} (hn : n + 1 ≤ C.k)
  (inc : (X : Finset (C.pi (n + 1) hn).Idx) → PairOn N ((C.pi (n + 1) hn).unionSites X) → ℂ)

/-- **The second family of regular terms of the step `n + 1`** (Core, `thm:collected-step`,
`eq:collected-step`):

`𝐄^{(n+1)}_c = 𝐄^{(n+1)}_g + ∑_{j : m_j = n + 1} 𝐄'_j`,
`𝐄^{(n+1)}_g(X, ·, z) = (𝖤_c - 𝖤)(X; ·) / N_X`,

with the collected families `𝐄'_j` of the families `𝐑^{(j)}` of `𝐑`-terms of the scales
`1 ≤ j ≤ n` whose collection scale `m_j = j + D_j` (`CollectionRadii.collectScale`, for the radii
`ρ`) is `n + 1`, and the increment `inc = 𝖤_c - 𝖤` of the function `eq:polymer-logarithm` of the
fluctuation integral by the second families, divided equally among the points of `T^{(n+1)}` in
the polymer `X`.  The increment is an argument: its construction (Core `thm:small-field-step`
with the potentials of the second families) is not formalised. -/
def secondFamily : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn) :=
  RegularFamily.ofPolymer _ inc +
    ∑ j : Fin (n + 1), if 1 ≤ (j : ℕ) ∧ ρ.collectScale C j = n + 1 then
      (R j (by omega)).collect j.isLt.le hn else 0

/-- **The sum of the second family of a step over the torus** (Core `lem:collected-terms`(iii),
first sentence, for each collected family): at a configuration `U`, the sum over the domains of the
increment of the fluctuation integral, and of the `𝐑`-terms over all the domains of the scales
`j` collected at `n + 1`, for families which fit the collections of their scales. -/
theorem sum_sumIn_secondFamily {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) (U : Config N C.size)
    (hw : ∀ j (hj : j ≤ C.k), (R j hj).FitsCollection (ρ.depth C j)) :
    ∑ z, (secondFamily ρ R hn inc).sumIn a hG univ U z =
      ∑ X ∈ Cubes.domains (C.pi (n + 1) hn).num,
          inc X (PairOn.ofCurrent a hG ((C.pi (n + 1) hn).unionSites X) U) +
        ∑ j : Fin (n + 1), if 1 ≤ (j : ℕ) ∧ ρ.collectScale C j = n + 1 then
          ∑ X ∈ Cubes.domains (C.pi j (by omega)).num,
            R j (by omega) X (PairOn.ofCurrent a hG ((R j (by omega)).sites X) U) else 0 := by
  simp only [secondFamily, RegularFamily.sumIn_add, RegularFamily.sumIn_sum, sum_add_distrib]
  rw [RegularFamily.sum_sumIn_univ_ofPolymer _ _ _ (C.cells_side_dvd_pi hn), Finset.sum_comm]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · refine RTermFamily.sum_sumIn_collect _ _ _ a hG U ?_
    have h : n + 1 - j = ρ.depth C j := by
      have := hj.2
      simp only [CollectionRadii.collectScale] at this
      omega
    rw [h]
    exact hw j _
  · simp

end CubeSystem

end WilsonLoop

end CoreLean
