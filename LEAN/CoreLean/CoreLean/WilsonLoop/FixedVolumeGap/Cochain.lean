module

public import CoreLean.WilsonLoop.FixedVolumeGap.Torus
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Cochains of the periodic lattice, their coboundary and their periods

The periodic lattice with sides `n : Fin d → ℕ` is a cubical complex: its cells are the pairs
`(S, x)` of a set `S ⊆ {0, …, d - 1}` of directions and a base point `x`, the cell spanned at `x`
by the unit vectors `e_i`, `i ∈ S`; the `k`-cells are those with `|S| = k` (sites, bonds,
plaquettes, cubes, …), oriented by the order of the directions.  A cochain with values in an
additive group `A` is a value on every cell (`TorusCochain A n`); a `k`-cochain is read on the
`k`-cells only.  The coboundary is

`(dc)(S, x) = ∑_{i ∈ S} (-1)^{#{j ∈ S | j < i}} (c(S ∖ i, x + e_i) - c(S ∖ i, x))`,

which raises the degree by one.  The period of a `2`-cochain `w` in the coordinate plane `(μ, ν)`
is its sum over the coordinate two-torus through the origin.  For a `2`-cocycle on the
three-torus, the three periods are the class in `H²(𝕋³; A) ≅ A³` which labels the magnetic flux
sectors of [FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:224–260), and the periods
of a coboundary vanish (`period_coboundary`).

## Main definitions

* `CoreLean.WilsonLoop.TorusCochain A n`: the cochains of the periodic lattice.
* `CoreLean.WilsonLoop.TorusCochain.coboundary`: the coboundary `d`.
* `CoreLean.WilsonLoop.TorusCochain.IsCocycle k c`: `dc = 0` on the `(k + 1)`-cells.
* `CoreLean.WilsonLoop.TorusCochain.supported P`: the cochains vanishing off the cells satisfying
  `P`, an additive subgroup.
* `CoreLean.WilsonLoop.CoordinatePlane d`: the coordinate planes `(μ, ν)`, `μ < ν`.
* `CoreLean.WilsonLoop.TorusCochain.periods`: the periods of a `2`-cochain.
* `CoreLean.WilsonLoop.TorusSite.IsWithin D x y`: `x` and `y` differ by at most `D` in each
  periodic coordinate.
* `CoreLean.WilsonLoop.TorusSite.supDist x y`: the `ℓ^∞`-distance on the periodic lattice.
* `CoreLean.WilsonLoop.TorusCochain.restrict P c`: the restriction of `c` to the cells satisfying
  `P`.
* `CoreLean.WilsonLoop.TorusCochain.IsFace S y T x`: the cell `(S, y)` is a face of `(T, x)`.

## Main statements

* `CoreLean.WilsonLoop.TorusCochain.coboundary_coboundary`: `d ∘ d = 0`.
* `CoreLean.WilsonLoop.TorusCochain.coboundary_mem_supported_card`: the coboundary raises the
  degree by one.
* `CoreLean.WilsonLoop.TorusCochain.coboundary_insert`: the coboundary on a cell, split into the
  face pair in one direction and the others.
* `CoreLean.WilsonLoop.TorusCochain.period_coboundary`: the periods of the coboundary of a
  `1`-cochain vanish.
* `CoreLean.WilsonLoop.TorusCochain.planeSum_eq_period`: the sum of a `2`-cocycle over any
  coordinate two-torus parallel to the plane `(μ, ν)` is its period (parallel two-tori are
  homologous).
* `CoreLean.WilsonLoop.TorusCochain.period_eq_zero_of_forall_eq_zero`: a `2`-cocycle which
  vanishes on some coordinate two-torus has period zero in its plane.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {d : ℕ}

/-! ### Distances on the periodic lattice -/

/-- `x` and `y` differ by at most `D` lattice units in each periodic coordinate: the distance
`|x_i - y_i|` on `ℤ / n_i ℤ` is the absolute value of the representative of least absolute
value. -/
def TorusSite.IsWithin {n : Fin d → ℕ} (D : ℕ) (x y : TorusSite n) : Prop :=
  ∀ i, (ZMod.valMinAbs (n := n i) (x i - y i)).natAbs ≤ D

theorem TorusSite.isWithin_refl {n : Fin d → ℕ} (D : ℕ) (x : TorusSite n) :
    TorusSite.IsWithin D x x := by
  simp [TorusSite.IsWithin]

theorem TorusSite.IsWithin.symm {n : Fin d → ℕ} {D : ℕ} {x y : TorusSite n}
    (h : TorusSite.IsWithin D x y) : TorusSite.IsWithin D y x := fun i ↦ by
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
  exact h i

theorem TorusSite.IsWithin.mono {n : Fin d → ℕ} {D D' : ℕ} {x y : TorusSite n}
    (h : TorusSite.IsWithin D x y) (hD : D ≤ D') : TorusSite.IsWithin D' x y :=
  fun i ↦ (h i).trans hD

/-- The triangle inequality for `IsWithin`. -/
theorem TorusSite.IsWithin.trans {n : Fin d → ℕ} {D D' : ℕ} {x y z : TorusSite n}
    (h : TorusSite.IsWithin D x y) (h' : TorusSite.IsWithin D' y z) :
    TorusSite.IsWithin (D + D') x z := fun i ↦ by
  rw [← sub_add_sub_cancel (x i) (y i) (z i)]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans <| (Int.natAbs_add_le _ _).trans <|
    Nat.add_le_add (h i) (h' i)

/-- **The `ℓ^∞`-distance on the periodic lattice**: the largest of the distances
`|x_i - y_i|` on `ℤ / n_i ℤ`.  `IsWithin D x y` says `supDist x y ≤ D`
(`TorusSite.isWithin_iff_supDist_le`). -/
def TorusSite.supDist {n : Fin d → ℕ} (x y : TorusSite n) : ℕ :=
  Finset.univ.sup fun i ↦ (ZMod.valMinAbs (n := n i) (x i - y i)).natAbs

theorem TorusSite.isWithin_iff_supDist_le {n : Fin d → ℕ} {D : ℕ} {x y : TorusSite n} :
    TorusSite.IsWithin D x y ↔ TorusSite.supDist x y ≤ D := by
  simp [TorusSite.IsWithin, TorusSite.supDist]

instance {n : Fin d → ℕ} (D : ℕ) (x y : TorusSite n) : Decidable (TorusSite.IsWithin D x y) :=
  decidable_of_iff _ TorusSite.isWithin_iff_supDist_le.symm

theorem TorusSite.isWithin_supDist {n : Fin d → ℕ} (x y : TorusSite n) :
    TorusSite.IsWithin (TorusSite.supDist x y) x y :=
  TorusSite.isWithin_iff_supDist_le.2 le_rfl

@[simp]
theorem TorusSite.supDist_self {n : Fin d → ℕ} (x : TorusSite n) : TorusSite.supDist x x = 0 :=
  Nat.le_zero.1 <| TorusSite.isWithin_iff_supDist_le.1 (TorusSite.isWithin_refl 0 x)

theorem TorusSite.supDist_comm {n : Fin d → ℕ} (x y : TorusSite n) :
    TorusSite.supDist x y = TorusSite.supDist y x :=
  le_antisymm (TorusSite.isWithin_iff_supDist_le.1 (TorusSite.isWithin_supDist y x).symm)
    (TorusSite.isWithin_iff_supDist_le.1 (TorusSite.isWithin_supDist x y).symm)

theorem TorusSite.supDist_triangle {n : Fin d → ℕ} (x y z : TorusSite n) :
    TorusSite.supDist x z ≤ TorusSite.supDist x y + TorusSite.supDist y z :=
  TorusSite.isWithin_iff_supDist_le.1 <|
    (TorusSite.isWithin_supDist x y).trans (TorusSite.isWithin_supDist y z)

theorem TorusSite.eq_of_isWithin_zero {n : Fin d → ℕ} {x y : TorusSite n}
    (h : TorusSite.IsWithin 0 x y) : x = y := funext fun i ↦ by
  have := h i
  rwa [Nat.le_zero, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at this

/-! ### Cochains and the coboundary -/

/-- **The cochains of the periodic lattice** with sides `n`, with values in `A`: a value `c(S, x)`
on each cell, the cell spanned at the base point `x` by the unit vectors `e_i`, `i ∈ S`.  A
`k`-cochain is read on the cells with `|S| = k`. -/
abbrev TorusCochain (A : Type*) (n : Fin d → ℕ) :=
  Finset (Fin d) → TorusSite n → A

namespace TorusCochain

variable {n : Fin d → ℕ} {A : Type*} [AddCommGroup A]

/-- The orientation sign `(-1)^{#{j ∈ S | j < i}}` of the face of the cell `S` opposite to the
direction `i`. -/
def faceSign (S : Finset (Fin d)) (i : Fin d) : ℤ :=
  (-1) ^ (S.filter (· < i)).card

/-- **The coboundary** `(dc)(S, x) = ∑_{i ∈ S} ± (c(S ∖ i, x + e_i) - c(S ∖ i, x))`, with the sign
`faceSign S i`.  On the plaquettes, `(dc)({μ, ν}, x)` for `μ < ν` is the circulation
`c_μ(x) + c_ν(x + e_μ) - c_μ(x + e_ν) - c_ν(x)` of the `1`-cochain `c` (`coboundary_pair`). -/
def coboundary : TorusCochain A n →+ TorusCochain A n where
  toFun c S x := ∑ i ∈ S, faceSign S i •
    (c (S.erase i) (x + TorusSite.unit i) - c (S.erase i) x)
  map_zero' := by
    ext
    simp
  map_add' c c' := by
    ext S x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    abel_nf

theorem coboundary_apply (c : TorusCochain A n) (S : Finset (Fin d)) (x : TorusSite n) :
    coboundary c S x = ∑ i ∈ S, faceSign S i •
      (c (S.erase i) (x + TorusSite.unit i) - c (S.erase i) x) :=
  rfl

/-- On a plaquette the coboundary of a `1`-cochain is its circulation. -/
theorem coboundary_pair (c : TorusCochain A n) {μ ν : Fin d} (h : μ < ν) (x : TorusSite n) :
    coboundary c {μ, ν} x =
      c {μ} x + c {ν} (x + TorusSite.unit μ) - c {μ} (x + TorusSite.unit ν) - c {ν} x := by
  have hne : μ ≠ ν := h.ne
  have hμ : ({μ, ν} : Finset (Fin d)).filter (· < μ) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and, not_lt]
    rintro (rfl | rfl)
    exacts [le_rfl, h.le]
  have hν : ({μ, ν} : Finset (Fin d)).filter (· < ν) = {μ} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hj⟩
      · rfl
      · exact absurd hj (lt_irrefl _)
    · rintro rfl
      exact ⟨Or.inl rfl, h⟩
  have hμ' : ({μ, ν} : Finset (Fin d)).erase μ = {ν} := by
    rw [Finset.erase_insert (by simpa using hne)]
  have hν' : ({μ, ν} : Finset (Fin d)).erase ν = {μ} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simpa using hne.symm)]
  rw [coboundary_apply, Finset.sum_pair hne, faceSign, faceSign, hμ, hν, hμ', hν']
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one, neg_smul]
  abel

/-- Removing the direction `i` from the cell `S` changes the sign of the face opposite to `j` by
`-1` if `i < j`. -/
theorem faceSign_erase {S : Finset (Fin d)} {i j : Fin d} (hi : i ∈ S) :
    faceSign (S.erase i) j = (if i < j then -1 else 1) * faceSign S j := by
  unfold faceSign
  rw [Finset.filter_erase]
  split_ifs with h
  · have hm : i ∈ S.filter (· < j) := Finset.mem_filter.2 ⟨hi, h⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨i, hm⟩).ne'
    rw [Finset.card_erase_of_mem hm, hk, Nat.succ_sub_one, pow_succ]
    ring
  · rw [Finset.erase_eq_of_notMem (by simp [h]), one_mul]

/-- **The coboundary squares to zero**: `d (d c) = 0`.  The terms of `d (d c)` on a cell `S` come in
pairs `(i, j)`, `(j, i)` of directions of `S`, with opposite signs (`faceSign_erase`). -/
theorem coboundary_coboundary (c : TorusCochain A n) : coboundary (coboundary c) = 0 := by
  ext S x
  -- the term of the ordered pair `(i, j)` of directions of `S`
  let F : Fin d → Fin d → A := fun i j ↦ c ((S.erase i).erase j)
    (x + TorusSite.unit i + TorusSite.unit j) - c ((S.erase i).erase j) (x + TorusSite.unit i) -
    c ((S.erase i).erase j) (x + TorusSite.unit j) + c ((S.erase i).erase j) x
  let g : (_ : Fin d) × Fin d → A := fun p ↦
    (faceSign S p.1 * faceSign (S.erase p.1) p.2) • F p.1 p.2
  have hF (i j : Fin d) : F j i = F i j := by
    simp only [F, Finset.erase_right_comm, add_right_comm x (TorusSite.unit j)]
    abel
  have hsum : coboundary (coboundary c) S x = ∑ p ∈ S.sigma fun i ↦ S.erase i, g p := by
    rw [Finset.sum_sigma, coboundary_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coboundary_apply, coboundary_apply, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, F, mul_smul, ← smul_sub]
    congr 2
    abel
  rw [hsum, Pi.zero_apply, Pi.zero_apply]
  refine Finset.sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p hp _ h ↦ ?_)
    (fun p hp ↦ ?_) fun _ _ ↦ rfl
  · obtain ⟨hi, hj⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    simp only [g, hF, faceSign_erase hi, faceSign_erase hj, ← add_smul]
    rcases lt_or_gt_of_ne hji with h | h
    · simp [h, h.not_gt, mul_comm (faceSign S p.1)]
    · simp [h, h.not_gt, mul_comm (faceSign S p.1)]
  · obtain ⟨-, hj⟩ := Finset.mem_sigma.1 hp
    exact (Finset.mem_erase.1 hj).1 (congrArg Sigma.fst h)
  · obtain ⟨hi, hj⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    exact Finset.mem_sigma.2 ⟨hj, Finset.mem_erase.2 ⟨hji.symm, hi⟩⟩

/-- **A `k`-cocycle**: the coboundary vanishes on every `(k + 1)`-cell. -/
def IsCocycle (k : ℕ) (c : TorusCochain A n) : Prop :=
  ∀ S : Finset (Fin d), S.card = k + 1 → coboundary c S = 0

/-- A coboundary is a cocycle. -/
theorem isCocycle_coboundary (k : ℕ) (c : TorusCochain A n) : IsCocycle k (coboundary c) :=
  fun S _ ↦ by rw [coboundary_coboundary]; rfl

/-! ### Cochains supported on a set of cells -/

/-- **The cochains supported on the cells satisfying `P`**: those which vanish on every other
cell, an additive subgroup. -/
def supported (P : Finset (Fin d) → TorusSite n → Prop) : AddSubgroup (TorusCochain A n) where
  carrier := {c | ∀ S x, c S x ≠ 0 → P S x}
  zero_mem' := by simp
  add_mem' {c c'} hc hc' S x h := by
    by_contra hP
    have h₁ : c S x = 0 := by_contra fun h₁ ↦ hP (hc S x h₁)
    have h₂ : c' S x = 0 := by_contra fun h₂ ↦ hP (hc' S x h₂)
    simp [h₁, h₂] at h
  neg_mem' {c} hc S x h := hc S x (by simpa using h)

variable {P Q : Finset (Fin d) → TorusSite n → Prop} {c w : TorusCochain A n}

theorem mem_supported : c ∈ supported P ↔ ∀ S x, c S x ≠ 0 → P S x :=
  Iff.rfl

theorem apply_eq_zero_of_mem_supported (hc : c ∈ supported P) {S : Finset (Fin d)}
    {x : TorusSite n} (h : ¬ P S x) : c S x = 0 :=
  by_contra fun h' ↦ h (hc S x h')

theorem supported_mono (h : ∀ S x, P S x → Q S x) : supported (A := A) P ≤ supported Q :=
  fun _ hc S x hx ↦ h S x (hc S x hx)

theorem mem_supported_and : c ∈ supported (fun S x ↦ P S x ∧ Q S x) ↔
    c ∈ supported P ∧ c ∈ supported Q :=
  ⟨fun h ↦ ⟨supported_mono (fun _ _ h ↦ h.1) h, supported_mono (fun _ _ h ↦ h.2) h⟩,
    fun h S x hx ↦ ⟨h.1 S x hx, h.2 S x hx⟩⟩

/-- A nonzero value of a coboundary comes from a nonzero value of the cochain on a face. -/
theorem exists_apply_ne_zero_of_coboundary_ne_zero {S : Finset (Fin d)} {x : TorusSite n}
    (h : coboundary c S x ≠ 0) :
    ∃ i ∈ S, c (S.erase i) (x + TorusSite.unit i) ≠ 0 ∨ c (S.erase i) x ≠ 0 := by
  rw [coboundary_apply] at h
  obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨i, hi, ?_⟩
  by_contra! h'
  simp [h'.1, h'.2] at h

/-- **The coboundary raises the degree**: the coboundary of a cochain supported on the
`(k - 1)`-cells is supported on the `k`-cells. -/
theorem coboundary_mem_supported_card {k : ℕ} (hc : c ∈ supported fun S _ ↦ S.card + 1 = k) :
    coboundary c ∈ supported fun S (_ : TorusSite n) ↦ S.card = k := fun S x h ↦ by
  obtain ⟨i, hi, h⟩ := exists_apply_ne_zero_of_coboundary_ne_zero h
  have : (S.erase i).card + 1 = k := h.elim (hc _ _) (hc _ _)
  rwa [Finset.card_erase_of_mem hi, Nat.sub_add_cancel (Finset.card_pos.2 ⟨i, hi⟩)] at this

/-- A `k`-cocycle has `d w = 0` on every cell when it is supported on the `k`-cells. -/
theorem coboundary_eq_zero_of_isCocycle {k : ℕ} (hw : IsCocycle k w)
    (hk : w ∈ supported fun S (_ : TorusSite n) ↦ S.card = k) (S : Finset (Fin d))
    (x : TorusSite n) : coboundary w S x = 0 := by
  by_cases hS : S.card = k + 1
  · exact congrFun (hw S hS) x
  · exact apply_eq_zero_of_mem_supported
      (coboundary_mem_supported_card (k := k + 1) (by simpa using hk)) hS

/-! ### The faces of a cell in a direction -/

/-- `(-1)^{[j < i]}`: adding the direction `j ∉ S` to the cell `S` changes the sign of the face
opposite to `i` when `j < i`. -/
theorem faceSign_insert {S : Finset (Fin d)} {i j : Fin d} (hj : j ∉ S) :
    faceSign (insert j S) i = (if j < i then -1 else 1) * faceSign S i := by
  unfold faceSign
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
    ring
  · rw [one_mul]

/-- The signs of the faces of `insert j (S.erase i)` and of `S`, against those of
`insert j S`. -/
theorem faceSign_mul_faceSign_insert_erase {S : Finset (Fin d)} {i j : Fin d} (hi : i ∈ S)
    (hj : j ∉ S) : faceSign S i * faceSign (insert j (S.erase i)) j =
      -(faceSign (insert j S) i * faceSign (insert j S) j) := by
  have hij : i ≠ j := ne_of_mem_of_not_mem hi hj
  have h : insert j (S.erase i) = (insert j S).erase i := by
    rw [Finset.erase_insert_of_ne hij.symm]
  rw [h, faceSign_erase (Finset.mem_insert_of_mem hi), faceSign_insert (i := i) hj]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt]
    ring
  · rw [ite_eq_right h.not_gt, ite_eq_left h]
    ring

theorem faceSign_mul_self (S : Finset (Fin d)) (i : Fin d) : faceSign S i * faceSign S i = 1 := by
  rw [faceSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The coboundary on the cell `insert j S`, `j ∉ S`, split into the face pair in the direction
`j` and the others. -/
theorem coboundary_insert {S : Finset (Fin d)} {j : Fin d} (hj : j ∉ S) (x : TorusSite n) :
    coboundary w (insert j S) x = faceSign (insert j S) j • (w S (x + TorusSite.unit j) - w S x) +
      ∑ i ∈ S, faceSign (insert j S) i •
        (w (insert j (S.erase i)) (x + TorusSite.unit i) - w (insert j (S.erase i)) x) := by
  rw [coboundary_apply, Finset.sum_insert hj, Finset.erase_insert hj]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi hj).symm]

/-- The difference of two cocycles is a cocycle. -/
theorem IsCocycle.sub {k : ℕ} {w' : TorusCochain A n} (hw : IsCocycle k w) (hw' : IsCocycle k w') :
    IsCocycle k (w - w') := fun S hS ↦ by
  rw [map_sub, Pi.sub_apply, hw S hS, hw' S hS, sub_zero]

/-- A cocycle minus a coboundary is a cocycle. -/
theorem IsCocycle.sub_coboundary {k : ℕ} (hw : IsCocycle k w) (c : TorusCochain A n) :
    IsCocycle k (w - coboundary c) := fun S hS ↦ by
  rw [map_sub, coboundary_coboundary, sub_zero]
  exact hw S hS

/-! ### Faces, and the restriction of a cochain to a set of cells -/

/-- **The cell `(S, y)` is a face of the cell `(T, x)`**: `S = T ∖ {i}` for some `i ∈ T`, and
`y = x` or `y = x + e_i`.  The coboundary on `(T, x)` reads the cochain on these faces only
(`coboundary_apply_congr`). -/
def IsFace (S : Finset (Fin d)) (y : TorusSite n) (T : Finset (Fin d)) (x : TorusSite n) : Prop :=
  ∃ i ∈ T, S = T.erase i ∧ (y = x + TorusSite.unit i ∨ y = x)

/-- A face has one direction less than the cell. -/
theorem IsFace.card_add_one {S T : Finset (Fin d)} {x y : TorusSite n} (h : IsFace S y T x) :
    S.card + 1 = T.card := by
  obtain ⟨i, hi, rfl, -⟩ := h
  exact Finset.card_erase_add_one hi

/-- **The coboundary on a cell depends only on the values on its faces.** -/
theorem coboundary_apply_congr {T : Finset (Fin d)} {x : TorusSite n}
    (h : ∀ S y, IsFace S y T x → c S y = w S y) : coboundary c T x = coboundary w T x := by
  simp only [coboundary_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h _ _ ⟨i, hi, rfl, .inl rfl⟩, h _ _ ⟨i, hi, rfl, .inr rfl⟩]

open scoped Classical in
/-- **The restriction of a cochain to the cells satisfying `P`**: its values on these cells, and
`0` elsewhere. -/
def restrict (P : Finset (Fin d) → TorusSite n → Prop) : TorusCochain A n →+ TorusCochain A n where
  toFun c S x := if P S x then c S x else 0
  map_zero' := by ext; simp
  map_add' c c' := by ext S x; split_ifs <;> simp [*]

theorem restrict_apply_of_pos {S : Finset (Fin d)} {x : TorusSite n} (h : P S x) :
    restrict P c S x = c S x := by
  classical
  simp [restrict, h]

theorem restrict_apply_of_neg {S : Finset (Fin d)} {x : TorusSite n} (h : ¬ P S x) :
    restrict P c S x = 0 := by
  classical
  simp [restrict, h]

theorem restrict_mem_supported (P : Finset (Fin d) → TorusSite n → Prop) (c : TorusCochain A n) :
    restrict P c ∈ supported P := fun _ _ h ↦ by_contra fun hP ↦ h (restrict_apply_of_neg hP)

theorem restrict_eq_self_iff : restrict P c = c ↔ c ∈ supported P := by
  refine ⟨fun h ↦ h ▸ restrict_mem_supported P c, fun hc ↦ funext₂ fun S x ↦ ?_⟩
  by_cases hP : P S x
  · exact restrict_apply_of_pos hP
  · rw [restrict_apply_of_neg hP, apply_eq_zero_of_mem_supported hc hP]

/-- **The restriction of a cocycle is a cocycle when it does not cut a cell**: if, on every
`(k + 1)`-cell, the faces on which `w` does not vanish lie either all in `P` or all outside `P`,
then the restriction of the `k`-cocycle `w` to `P` is a `k`-cocycle. -/
theorem IsCocycle.restrict {k : ℕ} (hw : IsCocycle k w)
    (hP : ∀ T x, T.card = k + 1 → ∀ S y S' y', IsFace S y T x → IsFace S' y' T x →
      w S y ≠ 0 → w S' y' ≠ 0 → P S y → P S' y') :
    IsCocycle k (restrict P w) := fun T hT ↦ funext fun x ↦ by
  by_cases h : ∃ S y, IsFace S y T x ∧ w S y ≠ 0 ∧ P S y
  · obtain ⟨S, y, hS, hwS, hPS⟩ := h
    refine (coboundary_apply_congr fun S' y' hS' ↦ ?_).trans (congrFun (hw T hT) x)
    by_cases hw' : w S' y' = 0
    · by_cases hP' : P S' y'
      · exact restrict_apply_of_pos hP'
      · rw [restrict_apply_of_neg hP', hw']
    · exact restrict_apply_of_pos (hP T x hT S y S' y' hS hS' hwS hw' hPS)
  · push Not at h
    refine (coboundary_apply_congr (w := 0) fun S y hS ↦ ?_).trans (by simp)
    by_cases hP' : P S y
    · rw [restrict_apply_of_pos hP', Pi.zero_apply, Pi.zero_apply]
      exact not_not.1 fun hw ↦ h S y hS hw hP'
    · rw [restrict_apply_of_neg hP']
      rfl

/-- **A cochain is the sum of its restrictions to the pieces of a partition of its support**:
if each cell on which `w` does not vanish satisfies exactly one of the `P b`, then
`w = ∑ b, restrict (P b) w`. -/
theorem sum_restrict {ι : Type*} [Fintype ι] {P : ι → Finset (Fin d) → TorusSite n → Prop}
    (h : ∀ S x, w S x ≠ 0 → ∃! b, P b S x) : ∑ b, restrict (P b) w = w := by
  ext S x
  rw [Finset.sum_apply, Finset.sum_apply]
  by_cases hw : w S x = 0
  · rw [hw]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hP : P b S x
    · rw [restrict_apply_of_pos hP, hw]
    · exact restrict_apply_of_neg hP
  · obtain ⟨b, hb, hb'⟩ := h S x hw
    rw [Finset.sum_eq_single b (fun b' _ hb'b ↦ restrict_apply_of_neg fun hP ↦ hb'b (hb' b' hP))
      (by simp), restrict_apply_of_pos hb]

end TorusCochain

/-! ### Periods of `2`-cochains -/

/-- **The coordinate planes** `(μ, ν)`, `μ < ν`, of the lattice of dimension `d`: the index set of
the periods of a `2`-cochain.  For `d = 3` these are the three planes `(1, 2)`, `(1, 3)`, `(2, 3)`
of the spatial labels `m = (m₁₂, m₁₃, m₂₃)` of [FV] §4 (fv:264). -/
abbrev CoordinatePlane (d : ℕ) :=
  {p : Fin d × Fin d // p.1 < p.2}

namespace TorusCochain

variable {A : Type*} [AddCommGroup A] {n : Fin d → ℕ} [∀ i, NeZero (n i)]

/-- **The period of a `2`-cochain** `w` in the plane `(μ, ν)`: its sum
`∑_{a, b} w({μ, ν}, a e_μ + b e_ν)` over the plaquettes of the coordinate two-torus through the
origin. -/
def period (w : TorusCochain A n) (μ ν : Fin d) : A :=
  ∑ a : ZMod (n μ), ∑ b : ZMod (n ν), w {μ, ν} (Pi.single μ a + Pi.single ν b)

/-- **The periods of a `2`-cochain** in the coordinate planes, as an additive map. -/
def periods : TorusCochain A n →+ (CoordinatePlane d → A) where
  toFun w p := period w p.1.1 p.1.2
  map_zero' := by
    ext
    simp [period]
  map_add' w w' := by
    ext
    simp [period, Finset.sum_add_distrib]

theorem periods_apply (w : TorusCochain A n) (p : CoordinatePlane d) :
    periods w p = period w p.1.1 p.1.2 :=
  rfl

/-- The sum of `f (x + e_i)` over the `i`-th periodic coordinate is the sum of `f x`. -/
theorem sum_single_add_unit {μ : Fin d} (f : TorusSite n → A) (y : TorusSite n) :
    ∑ a : ZMod (n μ), f (Pi.single μ a + y + TorusSite.unit μ) =
      ∑ a : ZMod (n μ), f (Pi.single μ a + y) := by
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun a ↦ ?_
  simp only [Equiv.coe_addRight, TorusSite.unit, Pi.single_add]
  abel_nf

/-- **The periods of a coboundary vanish.** -/
theorem period_coboundary (c : TorusCochain A n) {μ ν : Fin d} (h : μ < ν) :
    period (coboundary c) μ ν = 0 := by
  have h₁ (b : ZMod (n ν)) := sum_single_add_unit (μ := μ) (c {ν}) (Pi.single ν b)
  have h₂ (a : ZMod (n μ)) : ∑ b : ZMod (n ν), c {μ} (Pi.single μ a + Pi.single ν b +
      TorusSite.unit ν) = ∑ b : ZMod (n ν), c {μ} (Pi.single μ a + Pi.single ν b) := by
    simpa only [add_comm (Pi.single ν _)] using
      sum_single_add_unit (μ := ν) (c {μ}) (Pi.single μ a)
  have hsplit (x : TorusSite n) : c {μ} x + c {ν} (x + TorusSite.unit μ) -
      c {μ} (x + TorusSite.unit ν) - c {ν} x =
      (c {μ} x - c {μ} (x + TorusSite.unit ν)) + (c {ν} (x + TorusSite.unit μ) - c {ν} x) := by
    abel
  simp only [period, coboundary_pair c h, hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    h₂, sub_self, zero_add]
  rw [Finset.sum_comm]
  simp only [h₁]
  exact sub_eq_zero.2 Finset.sum_comm

theorem periods_coboundary (c : TorusCochain A n) : periods (coboundary c) = 0 :=
  funext fun p ↦ period_coboundary c p.2

/-! ### The periods do not depend on the slice -/

/-- **The sum over the coordinate two-torus** in the plane `(μ, ν)` through `y`:
`f ↦ ∑_{a, b} f(a e_μ + b e_ν + y)`. -/
def planeSum (μ ν : Fin d) (y : TorusSite n) : (TorusSite n → A) →+ A where
  toFun f := ∑ a : ZMod (n μ), ∑ b : ZMod (n ν), f (Pi.single μ a + Pi.single ν b + y)
  map_zero' := by simp
  map_add' f g := by simp [Finset.sum_add_distrib]

theorem planeSum_apply (μ ν : Fin d) (y : TorusSite n) (f : TorusSite n → A) :
    planeSum μ ν y f = ∑ a : ZMod (n μ), ∑ b : ZMod (n ν), f (Pi.single μ a + Pi.single ν b + y) :=
  rfl

/-- The period of `w` in the plane `(μ, ν)` is its sum over the two-torus through the origin. -/
theorem period_eq_planeSum (w : TorusCochain A n) (μ ν : Fin d) :
    period w μ ν = planeSum μ ν 0 (w {μ, ν}) := by
  simp [period, planeSum_apply]

/-- The sum over a two-torus through `y + e_κ` is the sum of the translate by `e_κ` through `y`. -/
theorem planeSum_add_unit (μ ν κ : Fin d) (y : TorusSite n) (f : TorusSite n → A) :
    planeSum μ ν (y + TorusSite.unit κ) f = planeSum μ ν y fun x ↦ f (x + TorusSite.unit κ) := by
  simp only [planeSum_apply, add_assoc]

/-- The sum over a two-torus is invariant under the translations along its first direction. -/
theorem planeSum_comp_add_unit_left (μ ν : Fin d) (y : TorusSite n) (f : TorusSite n → A) :
    (planeSum μ ν y fun x ↦ f (x + TorusSite.unit μ)) = planeSum μ ν y f := by
  simp only [planeSum_apply]
  rw [Finset.sum_comm, Finset.sum_comm (γ := ZMod (n μ))]
  refine Finset.sum_congr rfl fun b _ ↦ Fintype.sum_equiv (Equiv.addRight 1) _ _ fun a ↦ ?_
  simp only [Equiv.coe_addRight, TorusSite.unit, Pi.single_add]
  abel_nf

/-- The sum over a two-torus is invariant under the translations along its second direction. -/
theorem planeSum_comp_add_unit_right (μ ν : Fin d) (y : TorusSite n) (f : TorusSite n → A) :
    (planeSum μ ν y fun x ↦ f (x + TorusSite.unit ν)) = planeSum μ ν y f := by
  simp only [planeSum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Fintype.sum_equiv (Equiv.addRight 1) _ _ fun b ↦ ?_
  simp only [Equiv.coe_addRight, TorusSite.unit, Pi.single_add]
  abel_nf

/-- **The periods of a `2`-cocycle do not depend on the slice** ([FV] fv:264, "parallel two-tori
are homologous"): the sum of a `2`-cocycle `w` over the two-torus of the plane `(μ, ν)` through
any site `y` is its period.  Translating the two-torus along `e_μ` or `e_ν` permutes its
plaquettes; translating it along `e_κ`, `κ ∉ {μ, ν}`, changes the sum by the sum of `dw` over the
cubes `{κ, μ, ν}` between the two slices, up to sums of differences along `e_μ` and `e_ν`, which
vanish. -/
theorem planeSum_eq_period {w : TorusCochain A n} (hw : IsCocycle 2 w) {μ ν : Fin d} (h : μ < ν)
    (y : TorusSite n) : planeSum μ ν y (w {μ, ν}) = period w μ ν := by
  rw [period_eq_planeSum]
  refine TorusSite.apply_eq_apply_zero (f := fun y ↦ planeSum μ ν y (w {μ, ν})) (fun κ y ↦ ?_) y
  simp only [planeSum_add_unit]
  by_cases hκμ : κ = μ
  · subst hκμ
    exact planeSum_comp_add_unit_left _ _ _ _
  by_cases hκν : κ = ν
  · subst hκν
    exact planeSum_comp_add_unit_right _ _ _ _
  -- the cocycle condition on the cubes `{κ, μ, ν}`, summed over the two-torus through `y`
  have hκ : κ ∉ ({μ, ν} : Finset (Fin d)) := by simp [hκμ, hκν]
  set S : Finset (Fin d) := insert κ {μ, ν} with hSdef
  have hS : S.card = 2 + 1 := by
    rw [hSdef, Finset.card_insert_of_notMem hκ, Finset.card_pair h.ne]
  have h0 := congrArg (planeSum μ ν y) (hw S hS)
  have hfun : coboundary w S = ∑ i ∈ S, faceSign S i •
      ((fun x ↦ w (S.erase i) (x + TorusSite.unit i)) - w (S.erase i)) := by
    ext x
    simp [coboundary_apply, Finset.sum_apply]
  rw [hfun, map_zero, map_sum, hSdef, Finset.sum_insert hκ, Finset.sum_pair h.ne] at h0
  simp only [map_zsmul, map_sub, planeSum_comp_add_unit_left, planeSum_comp_add_unit_right,
    sub_self, smul_zero, add_zero] at h0
  rw [Finset.erase_insert hκ] at h0
  have hsign : faceSign S κ * faceSign S κ = 1 := by
    rw [faceSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [← sub_eq_zero, ← one_smul ℤ (_ - _), ← hsign, mul_smul, h0, smul_zero]

/-- **A `2`-cocycle which vanishes on a coordinate two-torus has period zero in its plane.** -/
theorem period_eq_zero_of_forall_eq_zero {w : TorusCochain A n} (hw : IsCocycle 2 w) {μ ν : Fin d}
    (h : μ < ν) (y : TorusSite n)
    (hy : ∀ a b, w {μ, ν} (Pi.single μ a + Pi.single ν b + y) = 0) : period w μ ν = 0 := by
  rw [← planeSum_eq_period hw h y, planeSum_apply]
  simp [hy]

end TorusCochain

end WilsonLoop

end CoreLean
