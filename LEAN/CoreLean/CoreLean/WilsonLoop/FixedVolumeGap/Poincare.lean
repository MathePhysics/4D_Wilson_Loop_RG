module

public import CoreLean.WilsonLoop.FixedVolumeGap.Cochain

/-!
# The lattice Poincaré lemma in a box

A `k`-cocycle of the periodic lattice with sides `n` which is supported in a box
`∏_i [a_i, a_i + D_i]` with `D_i + 1 < n_i` (a box which does not wrap around the torus) is, for
`k < d`, the coboundary of a `(k - 1)`-cochain supported in the same box.  This is the vanishing
of the compactly supported cohomology of a cube below the top degree, and the second half of step
(b) of [FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, `lem:correction`, fv:258–268:
"each component of its dual two-cycle bounds a three-chain in a box").  In particular the periods
of a `2`-cocycle supported in such boxes vanish, and two flux cocycles which differ by such
cocycles have the same flux class (`TorusCochain.periods_eq_of_sub_eq_sum`).

## Main definitions

* `CoreLean.WilsonLoop.TorusSite.offset a x i`: the coordinate `(x_i - a_i) mod n_i ∈ [0, n_i)` of
  `x` seen from the corner `a`.
* `CoreLean.WilsonLoop.TorusSite.IsCellInBox a D S x`: the cell `(S, x)` lies in the box
  `∏_i [a_i, a_i + D_i]`.
* `CoreLean.WilsonLoop.TorusCochain.supported P`: the cochains vanishing off the cells satisfying
  `P`, an additive subgroup.
* `CoreLean.WilsonLoop.TorusCochain.IsThinCell a J S x`: the cell contains the directions of `J`
  and starts on the bottom layer of the box in these directions.
* `CoreLean.WilsonLoop.TorusCochain.lowerStep a j l w`: the lower faces of the vertical cells of
  the layer `l`, one step of the cone construction.
* `CoreLean.WilsonLoop.TorusCochain.IsBoxCocycleSum k w`: on the `k`-cells, `w` is a finite sum of
  cocycles supported in boxes which do not wrap around the torus.

## Main statements

* `CoreLean.WilsonLoop.TorusCochain.exists_coboundary_eq_of_isCocycle`: the lattice Poincaré lemma
  in a box.
* `CoreLean.WilsonLoop.TorusCochain.periods_eq_zero_of_isCocycle`: a `2`-cocycle supported in a box
  has zero periods.
* `CoreLean.WilsonLoop.TorusCochain.periods_eq_of_sub_eq_sum`: two `2`-cochains which differ by a
  sum of `2`-cocycles supported in boxes have the same periods.
* `CoreLean.WilsonLoop.TorusCochain.IsBoxCocycleSum.exists_coboundary_eq`,
  `CoreLean.WilsonLoop.TorusCochain.IsBoxCocycleSum.periods_eq_zero`: a sum of box cocycles is a
  coboundary, and has zero periods.

## Implementation notes

The proof is the cubical cone construction, one direction `j` at a time.  The vertical cells
(those containing `j`) of the top layer of the box are the coboundaries of their lower faces
(`TorusCochain.lowerStep`), and subtracting these coboundaries moves the cocycle one layer down;
the horizontal cells of the top and of the bottom layer vanish for a cocycle supported in the box
(`TorusCochain.apply_eq_zero_of_offset_eq`, `TorusCochain.apply_eq_zero_of_offset_eq_zero`).  After
these moves the cocycle lives on cells which contain `j` and start on the bottom layer
(`TorusCochain.IsThinCell`), and moving on to the next direction keeps this.  When every
direction has been treated the cocycle lives on top-dimensional cells, hence vanishes in degree
`k < d`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {d : ℕ} {n : Fin d → ℕ}

/-! ### Offsets and boxes -/

namespace TorusSite

/-- The coordinate `(x_i - a_i) mod n_i ∈ [0, n_i)` of `x` seen from the corner `a`, in the
direction `i`. -/
def offset (a x : TorusSite n) (i : Fin d) : ℕ :=
  (x i - a i).val

theorem offset_add_unit_of_ne (a x : TorusSite n) {i l : Fin d} (h : l ≠ i) :
    offset a (x + unit l) i = offset a x i := by
  simp [offset, unit, h.symm]

variable [∀ i, NeZero (n i)]

theorem offset_lt (a x : TorusSite n) (i : Fin d) : offset a x i < n i :=
  ZMod.val_lt _

theorem offset_add_unit_self (a x : TorusSite n) (i : Fin d) :
    offset a (x + unit i) i = (offset a x i + 1) % n i := by
  simp only [offset, unit, Pi.add_apply, Pi.single_eq_same, add_sub_right_comm, ZMod.val_add,
    ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

theorem offset_add_unit_self_of_lt (a x : TorusSite n) {i : Fin d} (h : offset a x i + 1 < n i) :
    offset a (x + unit i) i = offset a x i + 1 := by
  rw [offset_add_unit_self, Nat.mod_eq_of_lt h]

/-- The cell `(S, x)`, spanned at `x` by the unit vectors `e_i`, `i ∈ S`, **lies in the box**
`∏_i [a_i, a_i + D_i]`: `x_i ∈ [a_i, a_i + D_i]` for every `i`, and `x_i + 1 ≤ a_i + D_i` for
`i ∈ S`, the offsets being read from the corner `a`. -/
def IsCellInBox (a : TorusSite n) (D : Fin d → ℕ) (S : Finset (Fin d)) (x : TorusSite n) : Prop :=
  ∀ i, offset a x i ≤ D i ∧ (i ∈ S → offset a x i < D i)

omit [∀ i, NeZero (n i)] in
theorem IsCellInBox.mono {a : TorusSite n} {D D' : Fin d → ℕ} {S S' : Finset (Fin d)}
    {x : TorusSite n} (h : IsCellInBox a D S x) (hD : D ≤ D') (hS : S' ⊆ S) :
    IsCellInBox a D' S' x := fun i ↦
  ⟨(h i).1.trans (hD i), fun hi ↦ ((h i).2 (hS hi)).trans_le (hD i)⟩

end TorusSite

open TorusSite

namespace TorusCochain

variable {A : Type*} [AddCommGroup A]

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

/-- The cells which contain all the directions of `J` and start, in these directions, on the
bottom layer of the box with the corner `a`. -/
def IsThinCell (a : TorusSite n) (J : Finset (Fin d)) (S : Finset (Fin d)) (x : TorusSite n) :
    Prop :=
  J ⊆ S ∧ ∀ j ∈ J, offset a x j = 0

/-- The coboundary of a cochain supported on thin cells is supported on thin cells. -/
theorem coboundary_mem_supported_isThinCell {a : TorusSite n} {J : Finset (Fin d)}
    (hc : c ∈ supported (IsThinCell a J)) : coboundary c ∈ supported (IsThinCell a J) :=
  fun S x h ↦ by
  obtain ⟨i, hi, h⟩ := exists_apply_ne_zero_of_coboundary_ne_zero h
  have hiJ (hJ : J ⊆ S.erase i) : i ∉ J := fun h ↦ (Finset.mem_erase.1 (hJ h)).1 rfl
  rcases h with h | h
  · obtain ⟨hJ, hoff⟩ := hc _ _ h
    refine ⟨hJ.trans (Finset.erase_subset _ _), fun j hj ↦ ?_⟩
    rw [← hoff j hj, offset_add_unit_of_ne _ _ (ne_of_mem_of_not_mem hj (hiJ hJ)).symm]
  · obtain ⟨hJ, hoff⟩ := hc _ _ h
    exact ⟨hJ.trans (Finset.erase_subset _ _), hoff⟩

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

/-- A cocycle minus a coboundary is a cocycle. -/
theorem IsCocycle.sub_coboundary {k : ℕ} (hw : IsCocycle k w) (c : TorusCochain A n) :
    IsCocycle k (w - coboundary c) := fun S hS ↦ by
  rw [map_sub, coboundary_coboundary, sub_zero]
  exact hw S hS

variable {a : TorusSite n}

/-! ### Moving a cocycle down by one layer -/

/-- **The lower faces of the vertical cells of the layer `l`** in the direction `j`: the cochain
`c(S, y) = -(± w(S ∪ {j}, y))` on the horizontal cells `S ∌ j` at the offset `l` in the direction
`j` from `a`, and `0` elsewhere, the sign being that of the face `S` of `S ∪ {j}`.  Subtracting its
coboundary from `w` moves the vertical cells of the layer `l` down by one layer
(`coboundary_lowerStep_of_mem`, `coboundary_lowerStep_of_notMem`): one step of the cubical cone
construction. -/
def lowerStep (a : TorusSite n) (j : Fin d) (l : ℕ) (w : TorusCochain A n) : TorusCochain A n :=
  fun S y ↦ if j ∉ S ∧ offset a y j = l then -(faceSign (insert j S) j • w (insert j S) y) else 0

/-- The coboundary of `lowerStep` on a vertical cell. -/
theorem coboundary_lowerStep_of_mem {j : Fin d} {l : ℕ} {T : Finset (Fin d)} (hj : j ∈ T)
    (x : TorusSite n) : coboundary (lowerStep a j l w) T x =
      (if offset a x j = l then w T x else 0) -
        if offset a (x + TorusSite.unit j) j = l then w T (x + TorusSite.unit j) else 0 := by
  rw [coboundary_apply, Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd hj h)]
  · simp only [lowerStep, Finset.notMem_erase, not_false_eq_true, true_and,
      Finset.insert_erase hj]
    split_ifs <;>
      simp only [smul_sub, smul_neg, smul_zero, smul_smul, faceSign_mul_self, one_smul] <;> abel
  · have hj' : j ∈ T.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
    simp [lowerStep, hj']

/-- The coboundary of `lowerStep` on a horizontal cell: by the cocycle condition on `T ∪ {j}`
it is the difference of `w` on the cell and on the cell above. -/
theorem coboundary_lowerStep_of_notMem {j : Fin d} {l : ℕ} {T : Finset (Fin d)} (hj : j ∉ T)
    (x : TorusSite n) : coboundary (lowerStep a j l w) T x =
      if offset a x j = l then w T x - w T (x + TorusSite.unit j) +
        faceSign (insert j T) j • coboundary w (insert j T) x else 0 := by
  rw [coboundary_apply]
  have hji (i : Fin d) : j ∉ T.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
  split_ifs with hx
  · rw [coboundary_insert hj, smul_add, Finset.smul_sum, smul_smul, faceSign_mul_self, one_smul,
      show ∀ u v z : A, u - v + (v - u + z) = z from fun _ _ _ ↦ by abel]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := ne_of_mem_of_not_mem hi hj
    simp only [lowerStep, hji, not_false_eq_true, true_and, offset_add_unit_of_ne _ _ hij, hx,
      ite_true]
    rw [smul_smul, mul_comm (faceSign _ j), ← neg_neg (faceSign (insert j T) i * _),
      ← faceSign_mul_faceSign_insert_erase hi hj, neg_smul, mul_smul]
    simp only [smul_sub, smul_neg]
    abel
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [lowerStep, offset_add_unit_of_ne _ _ (ne_of_mem_of_not_mem hi hj), hx]

/-! ### The top and the bottom layer of a box -/

/-- **A cocycle is invariant along `e_j` on the horizontal cells of a layer without vertical
cells**: if the `k`-cocycle `w`, supported on the `k`-cells, vanishes on the cells which contain
`j` and start at the offset of `x` in the direction `j`, then `w(S, x + e_j) = w(S, x)` for
`j ∉ S` (the cocycle condition on the cell `S ∪ {j}` at `x`). -/
theorem apply_add_unit_eq_of_isCocycle {k : ℕ} (hw : IsCocycle k w)
    (hk : w ∈ supported fun S (_ : TorusSite n) ↦ S.card = k)
    {S : Finset (Fin d)} {j : Fin d} (hj : j ∉ S) {x : TorusSite n}
    (hv : ∀ T y, j ∈ T → offset a y j = offset a x j → w T y = 0) :
    w S (x + TorusSite.unit j) = w S x := by
  have h := coboundary_eq_zero_of_isCocycle hw hk (insert j S) x
  rw [coboundary_insert hj, Finset.sum_eq_zero fun i hi ↦ ?_, add_zero] at h
  · have := congrArg (faceSign (insert j S) j • ·) h
    simpa [smul_smul, faceSign_mul_self, sub_eq_zero] using this
  · rw [hv _ _ (Finset.mem_insert_self _ _)
      (offset_add_unit_of_ne _ _ (ne_of_mem_of_not_mem hi hj)),
      hv _ _ (Finset.mem_insert_self _ _) rfl, sub_self, smul_zero]

variable [∀ i, NeZero (n i)] {D : Fin d → ℕ} {k : ℕ}

/-- **A cocycle supported in a box vanishes on the horizontal cells of the top layer**: the cell
above is outside the box, and so are the vertical cells of the top layer. -/
theorem apply_eq_zero_of_offset_eq (hw : IsCocycle k w)
    (hk : w ∈ supported fun S (_ : TorusSite n) ↦ S.card = k)
    (hbox : w ∈ supported (IsCellInBox a D)) {j : Fin d} (hDj : D j + 1 < n j)
    {S : Finset (Fin d)} (hj : j ∉ S) {x : TorusSite n} (hx : offset a x j = D j) : w S x = 0 := by
  rw [← apply_add_unit_eq_of_isCocycle hw hk hj (a := a) fun T y hT hy ↦
    apply_eq_zero_of_mem_supported hbox fun h ↦ ((h j).2 hT).ne (hy.trans hx)]
  refine apply_eq_zero_of_mem_supported hbox fun h ↦ ?_
  have := (h j).1
  rw [offset_add_unit_self_of_lt _ _ (by omega), hx] at this
  omega

/-- **A cocycle supported in a box vanishes on the horizontal cells of the bottom layer**: the
cell below is outside the box, and so are the vertical cells of the layer below. -/
theorem apply_eq_zero_of_offset_eq_zero (hw : IsCocycle k w)
    (hk : w ∈ supported fun S (_ : TorusSite n) ↦ S.card = k)
    (hbox : w ∈ supported (IsCellInBox a D)) {j : Fin d} (hDj : D j + 1 < n j)
    {S : Finset (Fin d)} (hj : j ∉ S) {x : TorusSite n} (hx : offset a x j = 0) : w S x = 0 := by
  have hxy : x = x - TorusSite.unit j + TorusSite.unit j := (sub_add_cancel x _).symm
  have hy : offset a (x - TorusSite.unit j) j = n j - 1 := by
    have h1 := offset_add_unit_self a (x - TorusSite.unit j) j
    rw [← hxy, hx] at h1
    have h2 := offset_lt a (x - TorusSite.unit j) j
    rcases Nat.lt_or_ge (offset a (x - TorusSite.unit j) j + 1) (n j) with h | h
    · rw [Nat.mod_eq_of_lt h] at h1
      omega
    · omega
  rw [hxy, apply_add_unit_eq_of_isCocycle hw hk hj (a := a) fun T z hT hz ↦
    apply_eq_zero_of_mem_supported hbox fun h ↦ ?_]
  · exact apply_eq_zero_of_mem_supported hbox fun h ↦ by
      have := (h j).1
      omega
  · have := (h j).2 hT
    omega


/-! ### The cone construction -/

omit [∀ i, NeZero (n i)] in
/-- The lower faces of the vertical cells of a cochain supported in a box and on thin cells are
supported in the box and on thin cells, one degree lower. -/
theorem lowerStep_mem_supported {J : Finset (Fin d)} {j : Fin d} (hjJ : j ∉ J) (l : ℕ)
    (hw : w ∈ supported fun S x ↦ S.card = k ∧ IsCellInBox a D S x ∧ IsThinCell a J S x) :
    lowerStep a j l w ∈
      supported fun S x ↦ S.card + 1 = k ∧ IsCellInBox a D S x ∧ IsThinCell a J S x := by
  intro S y h
  simp only [lowerStep] at h
  split_ifs at h with hc
  · obtain ⟨hcard, hbox, hJ, hoff⟩ := hw _ _ fun h' ↦ h (by rw [h', smul_zero, neg_zero])
    refine ⟨by rwa [Finset.card_insert_of_notMem hc.1] at hcard,
      hbox.mono le_rfl (Finset.subset_insert _ _), fun i hi ↦ ?_, hoff⟩
    exact (Finset.mem_insert.1 (hJ hi)).resolve_left (ne_of_mem_of_not_mem hi hjJ)
  · exact absurd rfl h

/-- **One step of the cone construction**: subtracting from a cocycle supported in a box the
coboundary of the lower faces of the vertical cells of the layer below the top
(`lowerStep a j (D j - 1) w`) leaves a cochain supported in the box lowered by one layer in the
direction `j`. -/
theorem sub_coboundary_lowerStep_mem_supported (hw : IsCocycle k w)
    (hsupp : w ∈ supported fun S x ↦ S.card = k ∧ IsCellInBox a D S x) {j : Fin d}
    (hDj : D j + 1 < n j) (h2 : 2 ≤ D j) :
    w - coboundary (lowerStep a j (D j - 1) w) ∈
      supported (IsCellInBox a (Function.update D j (D j - 1))) := by
  obtain ⟨hk, hbox⟩ := mem_supported_and.1 hsupp
  intro T x h
  rw [Pi.sub_apply, Pi.sub_apply] at h
  have hx1 (y : TorusSite n) (hy : offset a y j = D j - 1) :
      offset a (y + TorusSite.unit j) j = D j := by
    rw [offset_add_unit_self_of_lt _ _ (by omega), hy]
    omega
  -- the bounds in the directions other than `j` are those of the box
  have hother (y : TorusSite n) (hy : w T y ≠ 0) (i : Fin d) (hi : i ≠ j) :
      offset a y i ≤ Function.update D j (D j - 1) i ∧
        (i ∈ T → offset a y i < Function.update D j (D j - 1) i) := by
    rw [Function.update_of_ne hi]
    exact hbox T y hy i
  by_cases hjT : j ∈ T
  · rw [coboundary_lowerStep_of_mem hjT] at h
    by_cases hxl : offset a x j = D j - 1
    · rw [ite_eq_left hxl, ite_eq_right (by rw [hx1 x hxl]; omega), sub_zero, sub_self] at h
      exact absurd rfl h
    rw [ite_eq_right hxl, zero_sub, sub_neg_eq_add] at h
    split_ifs at h with hxl'
    · -- the cell lies at the offset `D j - 2` or carries the mass moved down from above
      have hlt : offset a x j < D j - 1 := by
        have h3 := offset_add_unit_self a x j
        rw [hxl'] at h3
        have h4 := offset_lt a x j
        rcases Nat.lt_or_ge (offset a x j + 1) (n j) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h3
          omega
        · have h5 : offset a x j + 1 = n j := by omega
          rw [h5, Nat.mod_self] at h3
          omega
      intro i
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        exact ⟨hlt.le, fun _ ↦ hlt⟩
      · by_cases hwx : w T x = 0
        · rw [hwx, zero_add] at h
          have := hother _ h i hij
          rwa [offset_add_unit_of_ne _ _ (Ne.symm hij)] at this
        · exact hother x hwx i hij
    · rw [add_zero] at h
      intro i
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        have := (hbox T x h i).2 hjT
        exact ⟨by omega, fun _ ↦ by omega⟩
      · exact hother x h i hij
  · rw [coboundary_lowerStep_of_notMem hjT, coboundary_eq_zero_of_isCocycle hw hk, smul_zero,
      add_zero] at h
    split_ifs at h with hxl
    · rw [sub_sub_cancel] at h
      exact absurd (apply_eq_zero_of_offset_eq hw hk hbox hDj hjT (hx1 x hxl)) h
    · rw [sub_zero] at h
      intro i
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        have hne : offset a x i ≠ D i := fun hx ↦
          h (apply_eq_zero_of_offset_eq hw hk hbox hDj hjT hx)
        exact ⟨by have := (hbox T x h i).1; omega, fun hi ↦ absurd hi hjT⟩
      · exact hother x h i hij

/-- **A cocycle in a box of height at most one lives on thin cells**: if the box has at most two
layers in the direction `j`, a cocycle supported in it vanishes on the horizontal cells (the
bottom and the top layer), and its vertical cells start on the bottom layer. -/
theorem mem_supported_isThinCell_insert (hw : IsCocycle k w) {J : Finset (Fin d)} {j : Fin d}
    (hsupp : w ∈ supported fun S x ↦ S.card = k ∧ IsCellInBox a D S x ∧ IsThinCell a J S x)
    (hDj : D j + 1 < n j) (h1 : D j ≤ 1) :
    w ∈ supported fun S x ↦ S.card = k ∧ IsCellInBox a D S x ∧ IsThinCell a (insert j J) S x := by
  have hk : w ∈ supported fun S (_ : TorusSite n) ↦ S.card = k :=
    supported_mono (fun _ _ h ↦ h.1) hsupp
  have hbox : w ∈ supported (IsCellInBox a D) := supported_mono (fun _ _ h ↦ h.2.1) hsupp
  intro T x h
  obtain ⟨hcard, hTx, hJ, hoff⟩ := hsupp T x h
  have hjT : j ∈ T := by
    by_contra hjT
    rcases Nat.eq_zero_or_pos (offset a x j) with h0 | h0
    · exact h (apply_eq_zero_of_offset_eq_zero hw hk hbox hDj hjT h0)
    · exact h (apply_eq_zero_of_offset_eq hw hk hbox hDj hjT (by have := (hTx j).1; omega))
  refine ⟨hcard, hTx, Finset.insert_subset hjT hJ, fun i hi ↦ ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi
  · have := (hTx i).2 hjT
    omega
  · exact hoff i hi

/-- **The cone construction in one direction**: a cocycle supported in a box and on the thin
cells of `J` is, up to the coboundary of a cochain supported in the box and on the thin cells of
`J`, supported on the thin cells of `J ∪ {j}`.  By induction on the height `D j` of the box, one
layer at a time (`sub_coboundary_lowerStep_mem_supported`). -/
theorem exists_sub_coboundary_mem_supported_insert {J : Finset (Fin d)} {j : Fin d} (hjJ : j ∉ J)
    (m : ℕ) : ∀ {D : Fin d → ℕ} {w : TorusCochain A n}, (∀ i, D i + 1 < n i) → D j ≤ m + 1 →
      IsCocycle k w →
      w ∈ supported (fun S x ↦ S.card = k ∧ IsCellInBox a D S x ∧ IsThinCell a J S x) →
      ∃ c ∈ supported (fun S x ↦ S.card + 1 = k ∧ IsCellInBox a D S x ∧ IsThinCell a J S x),
        w - coboundary c ∈
          supported fun S x ↦ S.card = k ∧ IsCellInBox a D S x ∧ IsThinCell a (insert j J) S x := by
  induction m with
  | zero =>
    intro D w hD hm hw hsupp
    exact ⟨0, zero_mem _, by
      simpa using mem_supported_isThinCell_insert hw hsupp (hD j) (by omega)⟩
  | succ m ih =>
    intro D w hD hm hw hsupp
    by_cases h1 : D j ≤ 1
    · exact ⟨0, zero_mem _, by simpa using mem_supported_isThinCell_insert hw hsupp (hD j) h1⟩
    -- move the top layer down, then continue in the lower box
    set D' := Function.update D j (D j - 1)
    have hDD' : D' ≤ D := fun i ↦ by
      rcases eq_or_ne i j with rfl | hi
      · simp [D']
      · simp [D', Function.update_of_ne hi]
    set c₁ := lowerStep a j (D j - 1) w
    have hc₁ := lowerStep_mem_supported hjJ (D j - 1) hsupp
    have hw₁ : w - coboundary c₁ ∈
        supported fun S x ↦ S.card = k ∧ IsCellInBox a D' S x ∧ IsThinCell a J S x := by
      have hk₁ : w - coboundary c₁ ∈ supported fun S (_ : TorusSite n) ↦ S.card = k :=
        sub_mem (supported_mono (fun _ _ h ↦ h.1) hsupp)
          (coboundary_mem_supported_card (supported_mono (fun _ _ h ↦ h.1) hc₁))
      have hJ₁ : w - coboundary c₁ ∈ supported (IsThinCell a J) :=
        sub_mem (supported_mono (fun _ _ h ↦ h.2.2) hsupp)
          (coboundary_mem_supported_isThinCell (supported_mono (fun _ _ h ↦ h.2.2) hc₁))
      have hbox₁ := sub_coboundary_lowerStep_mem_supported hw
        (supported_mono (fun _ _ h ↦ ⟨h.1, h.2.1⟩) hsupp) (hD j) (by omega)
      exact fun S x h ↦ ⟨hk₁ S x h, hbox₁ S x h, hJ₁ S x h⟩
    obtain ⟨c₂, hc₂, hw₂⟩ := ih (fun i ↦ (Nat.add_le_add_right (hDD' i) 1).trans_lt (hD i))
      (by simp only [D', Function.update_self]; omega) (hw.sub_coboundary c₁) hw₁
    refine ⟨c₁ + c₂, add_mem hc₁ (supported_mono (fun S x h ↦
      ⟨h.1, h.2.1.mono hDD' subset_rfl, h.2.2⟩) hc₂), ?_⟩
    rw [map_add, ← sub_sub]
    exact supported_mono (fun S x h ↦ ⟨h.1, h.2.1.mono hDD' subset_rfl, h.2.2⟩) hw₂

/-- **The cone construction in the directions of `J`**: a cocycle supported in a box is, up to the
coboundary of a cochain supported in the box, supported on the thin cells of `J`. -/
theorem exists_sub_coboundary_mem_supported_isThinCell (J : Finset (Fin d))
    (hD : ∀ i, D i + 1 < n i) (hw : IsCocycle k w)
    (hsupp : w ∈ supported fun S x ↦ S.card = k ∧ IsCellInBox a D S x) :
    ∃ c ∈ supported (fun S x ↦ S.card + 1 = k ∧ IsCellInBox a D S x),
      w - coboundary c ∈
        supported fun S x ↦ S.card = k ∧ IsCellInBox a D S x ∧ IsThinCell a J S x := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨0, zero_mem _, by
      simpa using supported_mono (fun S x h ↦ ⟨h.1, h.2, by simp [IsThinCell]⟩) hsupp⟩
  | insert j J hjJ ih =>
    obtain ⟨c₁, hc₁, hw₁⟩ := ih
    obtain ⟨c₂, hc₂, hw₂⟩ := exists_sub_coboundary_mem_supported_insert hjJ (D j) hD
      (Nat.le_succ _) (hw.sub_coboundary c₁) hw₁
    refine ⟨c₁ + c₂, add_mem hc₁ (supported_mono (fun _ _ h ↦ ⟨h.1, h.2.1⟩) hc₂), ?_⟩
    rw [map_add, ← sub_sub]
    exact hw₂

omit [∀ i, NeZero (n i)] in
/-- The part of a cochain in the degree `k`, which has the same coboundary on the
`(k + 1)`-cells. -/
theorem coboundary_ite_card {k : ℕ} (w : TorusCochain A n) {S : Finset (Fin d)}
    (hS : S.card = k + 1) :
    coboundary (fun T x ↦ if T.card = k then w T x else 0) S = coboundary w S := by
  ext x
  simp only [coboundary_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [Finset.card_erase_of_mem hi, hS]

/-- **The lattice Poincaré lemma in a box** ([FV] §4, `lem:correction`, fv:258–268: the
components of the difference of two corrections "bound a three-chain in a box"): for `k < d`, a
`k`-cocycle `w` of the periodic lattice whose values on the `k`-cells are supported in a box
`∏_i [a_i, a_i + D_i]` with `D_i + 1 < n_i` is, on the `k`-cells, the coboundary of a
`(k - 1)`-cochain supported in the same box.  The cone construction, one direction at a time
(`exists_sub_coboundary_mem_supported_isThinCell`); a cocycle on the thin cells of all directions
lives on the cells of dimension `d`.  The hypothesis `k < d` is necessary: a `d`-cochain supported
in a box is a coboundary there only if its sum vanishes. -/
theorem exists_coboundary_eq_of_isCocycle (hk : k < d) (hw : IsCocycle k w) (a : TorusSite n)
    (hD : ∀ i, D i + 1 < n i) (hbox : ∀ S x, S.card = k → w S x ≠ 0 → IsCellInBox a D S x) :
    ∃ c ∈ supported (fun S x ↦ S.card + 1 = k ∧ IsCellInBox a D S x),
      ∀ S : Finset (Fin d), S.card = k → coboundary c S = w S := by
  set w' : TorusCochain A n := fun T x ↦ if T.card = k then w T x else 0 with hw'
  have hcoc : IsCocycle k w' := fun S hS ↦ by rw [hw', coboundary_ite_card w hS]; exact hw S hS
  have hsupp : w' ∈ supported fun S x ↦ S.card = k ∧ IsCellInBox a D S x := fun S x h ↦ by
    by_cases hS : S.card = k
    · simp only [hw', hS, ↓reduceIte] at h
      exact ⟨hS, hbox S x hS h⟩
    · simp [hw', hS] at h
  obtain ⟨c, hc, hwc⟩ :=
    exists_sub_coboundary_mem_supported_isThinCell Finset.univ hD hcoc hsupp
  refine ⟨c, hc, fun S hS ↦ funext fun x ↦ ?_⟩
  have h0 : (w' - coboundary c) S x = 0 := apply_eq_zero_of_mem_supported hwc fun h ↦ by
    have := Finset.card_le_card h.2.2.1
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at h0
  rw [← h0]
  simp [hw', hS]

/-- **A `2`-cocycle supported in a box has zero periods** (`d ≥ 3`): it is the coboundary of a
`1`-cochain (`exists_coboundary_eq_of_isCocycle`), whose periods vanish
(`period_coboundary`). -/
theorem periods_eq_zero_of_isCocycle (hd : 2 < d) (hw : IsCocycle 2 w) (a : TorusSite n)
    (hD : ∀ i, D i + 1 < n i) (hbox : ∀ S x, S.card = 2 → w S x ≠ 0 → IsCellInBox a D S x) :
    periods w = 0 := by
  obtain ⟨c, -, hc⟩ := exists_coboundary_eq_of_isCocycle hd hw a hD hbox
  ext p
  have h := period_coboundary c p.2
  rw [period, hc _ (Finset.card_pair p.2.ne)] at h
  rw [periods_apply, period, h, Pi.zero_apply]

/-- **The flux class is unique on the sparse event** ([FV] §4, fv:258–268, fv:276–277: "the
periods agree for all choices on the common sparse event"): two `2`-cochains whose difference on
the plaquettes is a finite sum of `2`-cocycles, each supported in a box which does not wrap around
the torus, have the same periods.  On [FV]'s sparse event the difference of two flux cocycles
`z - c_b`, `z - c_b'` is such a sum, one term for each cluster of marks (`lem:correction`). -/
theorem periods_eq_of_sub_eq_sum (hd : 2 < d) {w w' : TorusCochain A n} {ι : Type*}
    (s : Finset ι) (v : ι → TorusCochain A n) (hv : ∀ b ∈ s, IsCocycle 2 (v b))
    (a : ι → TorusSite n) (D : ι → Fin d → ℕ) (hD : ∀ b ∈ s, ∀ i, D b i + 1 < n i)
    (hbox : ∀ b ∈ s, ∀ S x, S.card = 2 → v b S x ≠ 0 → IsCellInBox (a b) (D b) S x)
    (h : ∀ S : Finset (Fin d), S.card = 2 → w S - w' S = ∑ b ∈ s, v b S) :
    periods w = periods w' := by
  have hsum : periods (w - w') = periods (∑ b ∈ s, v b) := by
    ext p
    have hp (x : TorusSite n) := congrFun (h _ (Finset.card_pair p.2.ne)) x
    simp only [Pi.sub_apply, Finset.sum_apply] at hp
    simp only [periods_apply, period, Pi.sub_apply, Finset.sum_apply, hp]
  rw [← sub_eq_zero, ← map_sub, hsum, map_sum]
  exact Finset.sum_eq_zero fun b hb ↦
    periods_eq_zero_of_isCocycle hd (hv b hb) (a b) (hD b hb) (hbox b hb)

/-- **A sum of box cocycles** in the degree `k`: on the `k`-cells, `w` is a finite sum of
`k`-cocycles, each supported in a box `∏_i [a_i, a_i + D_i]` with `D_i + 1 < n_i`, a box which
does not wrap around the torus.  On [FV]'s sparse event the difference of two flux cocycles is
such a sum, one term for each cluster of marks (`lem:correction`, fv:258–268). -/
def IsBoxCocycleSum (k : ℕ) (w : TorusCochain A n) : Prop :=
  ∃ (m : ℕ) (v : Fin m → TorusCochain A n) (a : Fin m → TorusSite n) (D : Fin m → Fin d → ℕ),
    (∀ b, IsCocycle k (v b)) ∧ (∀ b i, D b i + 1 < n i) ∧
    (∀ b S x, S.card = k → v b S x ≠ 0 → IsCellInBox (a b) (D b) S x) ∧
    ∀ S : Finset (Fin d), S.card = k → w S = ∑ b, v b S

omit [∀ i, NeZero (n i)] in
theorem isBoxCocycleSum_zero (k : ℕ) : IsBoxCocycleSum k (0 : TorusCochain A n) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun b ↦ b.elim0, fun b ↦ b.elim0, fun b ↦ b.elim0,
    fun S _ ↦ by simp⟩

/-- **A sum of box cocycles is a coboundary** on the `k`-cells, `k < d`
(`exists_coboundary_eq_of_isCocycle` for each term). -/
theorem IsBoxCocycleSum.exists_coboundary_eq (hk : k < d) (h : IsBoxCocycleSum k w) :
    ∃ c : TorusCochain A n, ∀ S : Finset (Fin d), S.card = k → coboundary c S = w S := by
  obtain ⟨m, v, a, D, hv, hD, hbox, hw⟩ := h
  choose c _ hc using fun b ↦ exists_coboundary_eq_of_isCocycle hk (hv b) (a b) (hD b) (hbox b)
  refine ⟨∑ b, c b, fun S hS ↦ ?_⟩
  rw [map_sum, Finset.sum_apply, hw S hS]
  exact Finset.sum_congr rfl fun b _ ↦ hc b S hS

/-- **A sum of `2`-dimensional box cocycles has zero periods** (`d ≥ 3`). -/
theorem IsBoxCocycleSum.periods_eq_zero (hd : 2 < d) (h : IsBoxCocycleSum 2 w) :
    periods w = 0 := by
  obtain ⟨m, v, a, D, hv, hD, hbox, hw⟩ := h
  simpa using periods_eq_of_sub_eq_sum hd (w' := 0) Finset.univ v (fun b _ ↦ hv b) a D
    (fun b _ ↦ hD b) (fun b _ ↦ hbox b) fun S hS ↦ by simpa using hw S hS

end TorusCochain

end WilsonLoop

end CoreLean
