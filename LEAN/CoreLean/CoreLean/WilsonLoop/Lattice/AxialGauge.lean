module

public import CoreLean.LatticePaths
public import CoreLean.WilsonLoop.Lattice.GField

/-!
# The axial gauge in a box — boxes, axial paths, the axial gauge transformation, strips

Let `B` be a box of side `D` in the lattice `Site n = (ℤ / n ℤ)⁴`, with corner `o`, and let
`γ_y` be the path from `o` to a site `y` of `B` which changes first the coordinate `0`, then
`1`, `2` and `3`.  The *axial gauge* of a gauge field `U` is its gauge transform by
`y ↦ U(γ_y)`: on a bond `b = (y, y')` of `B` it is `U^γ(b) = U(γ_y) U(b) U(γ_{y'})⁻¹`, the
holonomy of the closed path `γ_y b γ_{y'}⁻¹` at `o`.  If the plaquettes of `B` are within `t`
of `1`, so are the bonds of `U^γ` up to the factor `3D`: `U^γ(b)` is conjugate to the holonomy
of the boundary of a strip of at most `3D` plaquettes ([WL] `lem:flat-holonomy`, proof,
`eq:axial-bond`).

## Main definitions

* `CoreLean.WilsonLoop.LatticeBox n`: a box of side `D < n` in the lattice, with
  `LatticeBox.sites` (upstream's `CoreLean.LatticePaths.boxR`) and `LatticeBox.IsBond`.
* `CoreLean.WilsonLoop.LatticeBox.offset`: the offsets `y - o ∈ {0, …, n - 1}⁴` of a site.
* `CoreLean.WilsonLoop.LatticeBox.axialPath`: the path `γ_y`, upstream's staircase
  `CoreLean.LatticePaths.stair` in the order `0, 1, 2, 3`.
* `CoreLean.WilsonLoop.LatticeBox.axialGauge`: the gauge transformation `y ↦ U(γ_y)`.

## Main statements

* `CoreLean.LatticePaths.Chain.isPathFromTo_endpt`: a chain of bonds (upstream's
  `CoreLean.LatticePaths.Chain`, the form of `stair`) is a path from its start to its end.
* `CoreLean.WilsonLoop.LatticeBox.norm_axialGauge_smul_val_sub_one_le`: [WL] `eq:axial-bond`,
  in the sharper additive form `‖U^γ(b) - 1‖ ≤ 3Dt` for every bond `b` of `B`.
* `CoreLean.WilsonLoop.LatticeBox.norm_axialGauge_smul_hol_sub_one_le`: for a path `C` of `P`
  bonds of `B`, `‖U^γ(C) - 1‖ ≤ 3DPt`.
* `CoreLean.WilsonLoop.LatticeBox.axialGauge_smul_hol`: for a closed path `C` at `x`,
  `U^γ(C) = U(γ_x) U(C) U(γ_x)⁻¹`.

## Implementation notes

* The strip bound is upstream's `CoreLean.LatticePaths.strip` (Core `eq:axial-strip`), which
  telescopes along the strip with `CoreLean.LatticePaths.ladder`.  Its plaquette hypothesis is
  `CoreLean.LatticePaths.PlaqBound U B.sites t`: every plaquette with its four corners in `B` is
  within `t` of `1` in the operator norm.
* The bound `‖U^γ(b) - 1‖ ≤ 3Dt` is sharper than the bound `(1 + t)^{3D} - 1` of
  `eq:axial-bond`: for unitary factors `‖W₁W₂ - 1‖ ≤ ‖W₁ - 1‖ + ‖W₂ - 1‖`.
* A bond of `B` joins two sites `o + m`, `o + m ± e_ν` of `B` whose offsets differ by `± e_ν`.
  When `D = n - 1` the sites of `B` fill a period, and a bond which closes the period joins two
  sites of `B` without being a bond of `B`; `LatticeBox.IsBond` excludes it.  For such a bond
  the bound fails: on a flat field, a straight loop which winds around the torus has a holonomy
  which need not be `1`.
* Upstream's `CoreLean.treeGauge` (`CubeGauge.lean`, Core `lem:cube-gauge`) is the analogous
  construction for the order `3, 2, 1, 0` with the Hilbert–Schmidt norm.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open LatticePaths

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A chain of bonds is a path from its start to its end. -/
theorem _root_.CoreLean.LatticePaths.Chain.isPathFromTo_endpt {x : Site n} {γ : List (Bond n)}
    (h : Chain x γ) : IsPathFromTo x γ (endpt x γ) := by
  induction γ generalizing x with
  | nil => rfl
  | cons b γ ih => exact isPathFromTo_cons.2 ⟨h.1, ih h.2⟩

/-- A box of side `D` in the lattice `Site n`: the sites `o + m` with `0 ≤ m_μ ≤ D`, for a
corner `o` and `D < n`, so that `m ↦ o + m` embeds the cube `{0, …, D}⁴` in the lattice
([WL] `lem:flat-holonomy`: "a box `B` of side `Dη` in it, with `D` smaller than every
period"). -/
structure LatticeBox (n : ℕ) where
  /-- The corner `o` of the box with the smallest coordinates. -/
  corner : Site n
  /-- The side `D` of the box, in lattice units. -/
  side : ℕ
  /-- The side is smaller than the period. -/
  side_lt : side < n

namespace LatticeBox

variable (B : LatticeBox n)

/-- The offsets `m ∈ {0, …, D}⁴` of the sites of the box. -/
def InCube (m : Fin 4 → ℤ) : Prop := InBox 0 (fun _ ↦ (B.side : ℤ)) m

/-- The sites of the box, as upstream's `CoreLean.LatticePaths.boxR`. -/
def sites : Set (Site n) := boxR B.corner 0 fun _ ↦ (B.side : ℤ)

/-- `b` is a bond of the box: it joins two sites `o + m` and `o + m ± e_ν` of the box, whose
offsets differ by `± e_ν`. -/
def IsBond (b : Bond n) : Prop :=
  ∃ m, B.InCube m ∧ B.InCube (m + Pi.single b.dir (if b.pos then 1 else -1)) ∧
    b.site = ofs B.corner m

/-- The offsets `(y - o)_μ ∈ {0, …, n - 1}` of a site `y` from the corner `o`. -/
def offset (y : Site n) : Fin 4 → ℤ := fun μ ↦ ((y - B.corner) μ).val

/-- The order `0, 1, 2, 3` in which the axial paths change the coordinates. -/
def axialOrder : List (Fin 4) := [0, 1, 2, 3]

/-- The axial path `γ_y` from the corner `o` to `y`, which changes first the coordinate `0`,
then `1`, `2` and `3` ([WL] `lem:flat-holonomy`, proof). -/
def axialPath (y : Site n) : List (Bond n) := stair B.corner (B.offset y) axialOrder 0

/-- The axial gauge transformation `y ↦ U(γ_y)` of a gauge field `U`: the gauge transform
`U^γ = B.axialGauge U • U` has the values `U^γ(b) = U(γ_y) U(b) U(γ_{y'})⁻¹` on the bonds
`b = (y, y')` ([WL] `lem:flat-holonomy`, proof). -/
def axialGauge {G : GaugeGroup N} (U : GField G n) : GaugeTransform G.carrier n :=
  GaugeTransform.ofFun fun y ↦ U.hol (B.axialPath y)

@[simp]
theorem axialGauge_apply {G : GaugeGroup N} (U : GField G n) (y : Site n) :
    B.axialGauge U y = U.hol (B.axialPath y) := rfl

/-! ### Offsets -/

variable {B}

/-- A box has a site, so the lattice is not empty. -/
theorem neZero (B : LatticeBox n) : NeZero n := ⟨by have := B.side_lt; omega⟩

/-- The offsets of the site `o + m` of the box are `m`. -/
theorem offset_ofs {m : Fin 4 → ℤ} (hm : B.InCube m) : B.offset (ofs B.corner m) = m := by
  funext μ
  obtain ⟨h0, h1⟩ := hm μ
  simp only [Pi.zero_apply] at h0
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  have hkn : k < n := by have := B.side_lt; simp only at h1; omega
  simp [offset, ofs, hk, ZMod.val_natCast_of_lt hkn]

/-- The sites of the box are the sites `o + m` with `m ∈ {0, …, D}⁴`. -/
theorem mem_sites_iff {y : Site n} : y ∈ B.sites ↔ ∃ m, B.InCube m ∧ y = ofs B.corner m :=
  Iff.rfl

/-- The initial site of a bond of the box is a site of the box. -/
theorem IsBond.site_mem {b : Bond n} (hb : B.IsBond b) : b.site ∈ B.sites :=
  let ⟨m, hm, _, hbm⟩ := hb
  ⟨m, hm, hbm⟩

/-- The final site of a bond of the box is a site of the box. -/
theorem IsBond.plus_mem {b : Bond n} (hb : B.IsBond b) : b.plus ∈ B.sites := by
  have := B.neZero
  obtain ⟨m, -, hm', hbm⟩ := hb
  refine ⟨_, hm', ?_⟩
  obtain ⟨y, ν, s⟩ := b
  dsimp only at hbm ⊢
  cases s <;> simp [Bond.plus, hbm, ofs_add_single, sub_eq_add_neg]

/-- `offs m [0, 1, 2, 3] = m`. -/
theorem offs_axialOrder (m : Fin 4 → ℤ) : offs m axialOrder = m := by
  funext μ
  fin_cases μ <;> simp [offs, axialOrder]

/-- The axial order lists each coordinate once. -/
theorem nodup_axialOrder : axialOrder.Nodup := by decide

/-- The coordinate `ν` splits the axial order into the coordinates before it and at most three
coordinates after it. -/
theorem exists_axialOrder_eq_append (ν : Fin 4) :
    ∃ P S : List (Fin 4), axialOrder = P ++ ν :: S ∧ S.length ≤ 3 := by
  fin_cases ν
  exacts [⟨[], [1, 2, 3], rfl, le_rfl⟩, ⟨[0], [2, 3], rfl, by simp⟩,
    ⟨[0, 1], [3], rfl, by simp⟩, ⟨[0, 1, 2], [], rfl, by simp⟩]

/-! ### Boxes with a bond -/

/-- If `o + m` and `o + m + e_ν` are sites of the box, then `D ≥ 1`. -/
theorem one_le_side_of_inCube {m : Fin 4 → ℤ} {ν : Fin 4} (hm : B.InCube m)
    (hm' : B.InCube (m + Pi.single ν 1)) : 1 ≤ B.side := by
  obtain ⟨h0, -⟩ := hm ν
  obtain ⟨-, h1⟩ := hm' ν
  simp only [Pi.zero_apply, Pi.add_apply, Pi.single_eq_same] at h0 h1
  omega

/-- If the box has a bond, so that `D ≥ 1`, then a bound `t` on its plaquettes is
nonnegative. -/
theorem nonneg_of_plaqBound {U : Config N n} {t : ℝ} (hU : PlaqBound U B.sites t)
    (hD : 1 ≤ B.side) : 0 ≤ t := by
  have := B.neZero
  have hmem : ∀ m : Fin 4 → ℤ, (∀ μ, 0 ≤ m μ ∧ m μ ≤ 1) → ofs B.corner m ∈ B.sites :=
    fun m hm ↦ ⟨m, fun μ ↦ ⟨(hm μ).1, (hm μ).2.trans (show (1 : ℤ) ≤ B.side by exact_mod_cast hD)⟩,
      rfl⟩
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have e1 : B.corner + unit n 0 = ofs B.corner (0 + Pi.single 0 1) := by
    rw [ofs_add_single, ofs_zero, one_smul]
  have e2 : B.corner + unit n 1 = ofs B.corner (0 + Pi.single 1 1) := by
    rw [ofs_add_single, ofs_zero, one_smul]
  have e3 : B.corner + unit n 0 + unit n 1 = ofs B.corner (0 + Pi.single 0 1 + Pi.single 1 1) := by
    rw [ofs_add_single, ← e1, one_smul]
  refine (norm_nonneg _).trans (hU 0 1 B.corner h01 ⟨?_, ?_, ?_, ?_⟩)
  · simpa [ofs_zero] using hmem 0 fun _ ↦ ⟨le_rfl, zero_le_one⟩
  · rw [e1]
    exact hmem _ fun μ ↦ by by_cases h : μ = 0 <;> simp [h]
  · rw [e2]
    exact hmem _ fun μ ↦ by by_cases h : μ = 1 <;> simp [h]
  · rw [e3]
    refine hmem _ fun μ ↦ ?_
    by_cases h : μ = 0
    · subst h; simp [h01]
    · by_cases h' : μ = 1 <;> simp [h, h']

/-- A bond of the box forces `D ≥ 1`. -/
theorem one_le_side_of_isBond {b : Bond n} (hb : B.IsBond b) : 1 ≤ B.side := by
  obtain ⟨m, hm, hm', -⟩ := hb
  obtain ⟨h0, h1⟩ := hm b.dir
  obtain ⟨h0', h1'⟩ := hm' b.dir
  simp only [Pi.zero_apply, Pi.add_apply, Pi.single_eq_same] at h0 h1 h0' h1'
  split_ifs at h0' h1' <;> omega

/-! ### The bonds of the axial gauge -/

variable {G : GaugeGroup N}

/-- [WL] `eq:axial-bond` for a positive bond `b = (o + m, o + m + e_ν)` of the box: if the
plaquettes of the box are within `t` of `1`, then `‖U^γ(b) - 1‖ ≤ 3Dt`. -/
theorem norm_axialGauge_smul_val_pos_sub_one_le {U : GField G n} {t : ℝ}
    (hU : PlaqBound U.toConfig B.sites t) {m : Fin 4 → ℤ} {ν : Fin 4} (hm : B.InCube m)
    (hm' : B.InCube (m + Pi.single ν 1)) :
    ‖((((B.axialGauge U • U).val ⟨ofs B.corner m, ν, true⟩ : G.carrier) : GLN) : Mat) - 1‖ ≤
      3 * B.side * t := by
  have := B.neZero
  have ht := B.nonneg_of_plaqBound hU (B.one_le_side_of_inCube hm hm')
  obtain ⟨P, S, hPS, hS⟩ := exists_axialOrder_eq_append ν
  have hnd : (P ++ ν :: S).Nodup := hPS ▸ nodup_axialOrder
  have h0 : B.InCube 0 := fun _ ↦ ⟨le_rfl, by simp⟩
  have hstrip := strip U.isGaugeField_toConfig ht hU m P S ν hnd h0 hm hm'
  have hplus : (⟨ofs B.corner m, ν, true⟩ : Bond n).plus = ofs B.corner (m + Pi.single ν 1) := by
    simp [Bond.plus, ofs_add_single]
  rw [← hPS, offs_axialOrder] at hstrip
  rw [GField.val_smul, hplus, axialGauge_apply, axialGauge_apply, axialPath, axialPath,
    offset_ofs hm, offset_ofs hm']
  refine hstrip.trans (mul_le_mul_of_nonneg_right ?_ ht)
  calc ((S.map fun σ ↦ (m σ).natAbs).sum : ℝ) ≤ S.length * B.side := by
        have : ∀ x ∈ S.map fun σ ↦ (m σ).natAbs, x ≤ B.side := by
          simp only [List.mem_map]
          rintro _ ⟨σ, -, rfl⟩
          obtain ⟨h0, h1⟩ := hm σ
          dsimp only [Pi.zero_apply] at h0 h1
          omega
        exact_mod_cast (List.sum_le_length_nsmul _ _ this).trans (by simp)
    _ ≤ 3 * B.side := by gcongr; exact_mod_cast hS

/-- [WL] `eq:axial-bond`, in the sharper additive form: if the plaquettes of the box are within
`t` of `1`, then `‖U^γ(b) - 1‖ ≤ 3Dt` for every bond `b` of the box.  For negative bonds
this follows from `U^γ(b⁻¹) = U^γ(b)⁻¹`. -/
theorem norm_axialGauge_smul_val_sub_one_le {U : GField G n} {t : ℝ}
    (hU : PlaqBound U.toConfig B.sites t) {b : Bond n} (hb : B.IsBond b) :
    ‖((((B.axialGauge U • U).val b : G.carrier) : GLN) : Mat) - 1‖ ≤ 3 * B.side * t := by
  have := B.neZero
  obtain ⟨m, hm, hm', hbm⟩ := hb
  obtain ⟨y, ν, s⟩ := b
  dsimp only at hm' hbm
  subst hbm
  cases s with
  | true => exact norm_axialGauge_smul_val_pos_sub_one_le hU hm hm'
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hm'
    have hrev : (⟨ofs B.corner m, ν, false⟩ : Bond n) =
        (⟨ofs B.corner (m + Pi.single ν (-1)), ν, true⟩ : Bond n).rev := by
      simp only [Bond.rev, Bond.plus, ↓reduceIte, Bool.not_true, Bond.mk.injEq, and_true]
      rw [ofs_add_single]
      simp
    have hm'' : B.InCube (m + Pi.single ν (-1) + Pi.single ν 1) := by
      rwa [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
    have h := norm_axialGauge_smul_val_pos_sub_one_le (ν := ν) hU hm' hm''
    rw [hrev, GField.val_rev, InvMemClass.coe_inv, norm_inv_sub_one' ?_]
    · exact h
    · exact G.unitary _ (Subtype.prop _)

/-- For a path `C` of bonds of the box, `‖U^γ(C) - 1‖ ≤ 3D t |C|`. -/
theorem norm_axialGauge_smul_hol_sub_one_le {U : GField G n} {t : ℝ}
    (hU : PlaqBound U.toConfig B.sites t) {C : List (Bond n)} (hC : ∀ b ∈ C, B.IsBond b) :
    ‖((((B.axialGauge U • U).hol C : G.carrier) : GLN) : Mat) - 1‖ ≤
      C.length * (3 * B.side * t) := by
  have := B.neZero
  induction C with
  | nil => simp
  | cons b C ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hC
    rw [GField.hol_cons, Subgroup.coe_mul, List.length_cons, Nat.cast_succ, add_one_mul,
      add_comm]
    exact (norm_mul_sub_one_le (G.unitary _ (Subtype.prop _))).trans
      (add_le_add (norm_axialGauge_smul_val_sub_one_le hU hC.1) (ih hC.2))

/-- For a closed path `C` at `x`, `U^γ(C) = U(γ_x) U(C) U(γ_x)⁻¹` is conjugate to `U(C)`. -/
theorem axialGauge_smul_hol (U : GField G n) {x : Site n} {C : List (Bond n)}
    (hC : IsPathFromTo x C x) :
    (B.axialGauge U • U).hol C = U.hol (B.axialPath x) * U.hol C * (U.hol (B.axialPath x))⁻¹ :=
  have := B.neZero
  GField.hol_smul _ U hC

end LatticeBox

end WilsonLoop

end CoreLean
