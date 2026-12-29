module

public import CoreLean.AverageCanonical

/-!
# The loops of a coarse bond, contracted across plaquettes — [WL] `eq:loop-area`

A loop `ℓ_c(x, Γ, Γ') = Γ [x, x + c] Γ'⁻¹ [c]⁻¹` of a bond `c` of the coarse lattice (Core,
`def:block-paths`) is contracted to the trivial path across plaquettes of the fine lattice: the
orders of the coordinates in `Γ'` and in the translate of `Γ` are exchanged, and the straight path
`[x, x + c]` is moved back along `Γ`.  The second step sweeps `L` plaquettes for each bond of `Γ`
which is not parallel to `c`, and none for a bond parallel to `c` ([WL], the proof of
`lem:coarse-loop`, `eq:loop-area`).  With `|x_σ - (c₋)_σ| ≤ h` the number of the plaquettes is at
most `3Lh + 6h²`, which is at most `3L²` for `L = 2h + 1`, and the transport of a gauge field
whose plaquettes are within `β` of `1` around the loop is within `3L²β` of `1`.

## Main statements

* `CoreLean.LatticePaths.hol_seg_mul_val_shift`: a bond parallel to a straight path slides along
  it, `U([z, z + kd]) U(t + kd) = U(t) U([t₊, t₊ + kd])`.
* `CoreLean.LatticePaths.norm_hol_strip_sub_one_le`: for the translate of a path `γ` by `k` bonds
  `d = ±e_ρ`, `‖U([z, z + kd]) U(γ + kd) (U(γ) U([z', z' + kd]))⁻¹ - 1‖ ≤ k m β`, with `m` the
  number of the bonds of `γ` which are not in the direction `ρ`.
* `CoreLean.LatticePaths.norm_hol_bondLoop_sub_one_le_of_boxR`,
  `CoreLean.LatticePaths.norm_hol_bondLoop_sub_one_le`: `‖U(ℓ_c(x, Γ, Γ')) - 1‖ ≤ (3Lh + 6h²) β`,
  for a field with small plaquettes on a box which contains the loop, and on the whole lattice.
* `CoreLean.Config.norm_hol_lpathZ_sub_one_le_of_boxR`,
  `CoreLean.Config.norm_hol_lpathZ_sub_one_le`: for the blocks of the Core, with `L / 2` points
  on each side of the centre, `‖U(ℓ_c(x, Γ, Γ')) - 1‖ ≤ 3L²β`.

## Implementation notes

* Upstream's `CoreLean.LatticePaths.iterated_ladder` counts `k |γ|` plaquettes for the strip, and
  `CoreLean.LatticePaths.loop_bound` hence `(4Lh + 6h²) β`, which is at most `7L²β/2` for
  `L = 2h + 1`
  (the Core's `lem:block-holonomies`(ii) states `4L²`).  The count of [WL] is the one here; the
  constant `a₄ = 7.2 = 2.4 · 3` of [WL] `lem:coarse-loop` rests on it.
* The bounds are additive, `m β` for `m` plaquettes, where [WL] writes `(1 + β)^m - 1`: the
  transports of a gauge field are unitary, and `‖gh - 1‖ ≤ ‖g - 1‖ + ‖h - 1‖` for a unitary `g`
  (upstream's `CoreLean.LatticePaths.norm_mul_sub_one_le`).
* The strip is stated for the plaquettes with corners in a set `R`, as upstream's.  The loops are
  stated for a field whose plaquettes with corners in a box which contains the loop are within
  `β` of `1` (the hypotheses of upstream's `loop_bound`), and for a field all of whose plaquettes
  are (`PlaqBound U Set.univ β`), the hypothesis of [WL] `lem:coarse-loop`.
* `ladderIn_boxR_map_shift_stair` is a step of the proof of upstream's `loop_bound`, where it is
  not a separate statement; that proof could use it.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `lem:coarse-loop`,
  `eq:loop-area`.
* Core, `def:block-paths`, `lem:block-holonomies`(ii).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace LatticePaths

variable {n : ℕ} [NeZero n] {U : Config N n}

/-! ### The strip swept by a path -/

omit [NeZero n] in
/-- The bonds of a straight path in the direction `±e_ρ` have the direction `ρ`. -/
theorem dir_eq_of_mem_seg {ρ : Fin 4} {s : Bool} :
    ∀ {k : ℕ} {z : Site n} {t : Bond n}, t ∈ seg ρ s z k → t.dir = ρ
  | 0, _, _, h => by simp [seg] at h
  | k + 1, z, t, h => by
    simp only [seg, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact dir_eq_of_mem_seg h

/-- The bonds of a signed straight path along `e_ρ` have the direction `ρ`. -/
theorem dir_eq_of_mem_segZ {ρ : Fin 4} {z : Site n} {k : ℤ} {t : Bond n}
    (h : t ∈ segZ ρ z k) : t.dir = ρ := by
  rw [segZ_eq] at h
  exact dir_eq_of_mem_seg h

/-- **A bond parallel to a straight path slides along it**: for a bond `t` in the direction
`±e_ρ` and the straight path of `k` bonds `d = ±e_ρ`,
`U([t₋, t₋ + kd]) U(t + kd) = U(t) U([t₊, t₊ + kd])`.  Both sides are the transport along a
straight line; where `t` runs against `d`, a bond is traversed back and forth ([WL], the proof of
`lem:coarse-loop`: moving `[x, x']` back along `Γ` sweeps no plaquette for a bond of direction
`±e_μ`). -/
theorem hol_seg_mul_val_shift (U : Config N n) {ρ : Fin 4} (s : Bool) (k : ℕ) {t : Bond n}
    (ht : t.dir = ρ) :
    U.hol (seg ρ s t.site k) * U.val (t.shift (k • dvec ρ s)) =
      U.val t * U.hol (seg ρ s t.plus k) := by
  obtain ⟨z, ρ', s'⟩ := t
  obtain rfl : ρ' = ρ := ht
  rcases Bool.eq_or_eq_not s' s with rfl | rfl
  · -- the bond runs along `d`: both sides are the straight path of `k + 1` bonds
    have e : U.hol (seg ρ' s' z k) * U.val ⟨z + k • dvec ρ' s', ρ', s'⟩ =
        U.hol (seg ρ' s' z (k + 1)) := by
      rw [seg_succ_end, hol_append, hol_cons, hol_nil, mul_one]
    rw [rung_plus]
    exact e.trans (hol_cons _ _)
  · -- the bond runs against `d`: a bond is traversed back and forth on each side
    have hp : (⟨z, ρ', !s⟩ : Bond n).plus = z - dvec ρ' s := by
      rw [rung_plus]; cases s <;> simp [dvec, sub_eq_add_neg]
    rw [hp]
    cases k with
    | zero => simp [seg, Bond.shift]
    | succ k =>
      have e1 : (⟨z + (k + 1) • dvec ρ' s, ρ', !s⟩ : Bond n) =
          (⟨z + k • dvec ρ' s, ρ', s⟩ : Bond n).rev := by
        simp only [Bond.rev, rung_plus, succ_nsmul]
        congr 1; abel
      have e2 : (⟨z - dvec ρ' s, ρ', s⟩ : Bond n) = (⟨z, ρ', !s⟩ : Bond n).rev := by
        simp only [Bond.rev, hp, Bool.not_not]
      have e3 : U.hol (seg ρ' s (z - dvec ρ' s) (k + 1)) =
          U.val ⟨z - dvec ρ' s, ρ', s⟩ * U.hol (seg ρ' s z k) := by
        rw [show seg ρ' s (z - dvec ρ' s) (k + 1) =
          ⟨z - dvec ρ' s, ρ', s⟩ :: seg ρ' s (z - dvec ρ' s + dvec ρ' s) k from rfl, hol_cons,
          sub_add_cancel]
      rw [seg_succ_end, hol_append, hol_cons, hol_nil, mul_one, e3, e2, Config.val_rev,
        show (⟨z, ρ', !s⟩ : Bond n).shift ((k + 1) • dvec ρ' s) =
          ⟨z + (k + 1) • dvec ρ' s, ρ', !s⟩ from rfl, e1, Config.val_rev]
      group

/-- **The strip swept by a path**: for a path `γ` from `z` to `z'` and its translate by `k` bonds
`d = ±e_ρ`, `‖U([z, z + kd]) U(γ + kd) (U(γ) U([z', z' + kd]))⁻¹ - 1‖ ≤ k m β`, where `m` is the
number of the bonds of `γ` which are not in the direction `ρ`, if the plaquettes of the squares
between `γ` and its translates are within `β` of `1` ([WL], the proof of `lem:coarse-loop`).
Upstream's `iterated_ladder` has `|γ|` in the place of `m`. -/
theorem norm_hol_strip_sub_one_le (hU : U.IsGaugeField) {R : Set (Site n)} {β : ℝ} (hβ : 0 ≤ β)
    (hP : PlaqBound U R β) (ρ : Fin 4) (s : Bool) (k : ℕ) :
    ∀ (γ : List (Bond n)) (z : Site n), Chain z γ →
      (∀ j < k, LadderIn R (dvec ρ s) (γ.map (Bond.shift · (j • dvec ρ s)))) →
      ‖((U.hol (seg ρ s z k) * U.hol (γ.map (Bond.shift · (k • dvec ρ s))) *
        (U.hol γ * U.hol (seg ρ s (endpt z γ) k))⁻¹ : GLN) : Mat) - 1‖ ≤
        k * (γ.countP fun t ↦ t.dir ≠ ρ) * β
  | [], z, _, _ => by simp [endpt]
  | t :: γ, z, ⟨hz, hc⟩, hR => by
    subst hz
    have ih := norm_hol_strip_sub_one_le hU hβ hP ρ s k γ t.plus hc fun j hj t' ht' ↦
      hR j hj t' (by
        rw [List.map_cons]
        exact List.mem_cons_of_mem _ ht')
    -- the strip of the first bond, and the conjugate of the strip of the rest
    set X₁ := U.hol (seg ρ s t.site k) * U.val (t.shift (k • dvec ρ s)) *
      (U.val t * U.hol (seg ρ s t.plus k))⁻¹ with hX₁
    set X := U.hol (seg ρ s t.plus k) * U.hol (γ.map (Bond.shift · (k • dvec ρ s))) *
      (U.hol γ * U.hol (seg ρ s (endpt t.plus γ) k))⁻¹ with hX
    have e : U.hol (seg ρ s t.site k) * U.hol ((t :: γ).map (Bond.shift · (k • dvec ρ s))) *
        (U.hol (t :: γ) * U.hol (seg ρ s (endpt t.site (t :: γ)) k))⁻¹ =
        X₁ * (U.val t * X * (U.val t)⁻¹) := by
      simp only [List.map_cons, hol_cons, endpt, hX₁, hX]
      group
    have hX₁U : IsU X₁ :=
      ((hol_isU hU _).mul (val_isU hU _)).mul ((val_isU hU _).mul (hol_isU hU _)).inv
    rw [e]
    refine (norm_mul_sub_one_le hX₁U).trans ?_
    rw [norm_conj_sub_one' (val_isU hU t), List.countP_cons]
    by_cases ht : t.dir = ρ
    · have h1 : X₁ = 1 := by
        rw [hX₁, hol_seg_mul_val_shift U s k ht, mul_inv_cancel]
      simpa [h1, ht] using ih
    · have h := iterated_ladder hU hβ hP ρ s k [t] t.site ⟨rfl, trivial⟩ fun j hj t' ht' ↦
        hR j hj t' (by
          rw [List.map_cons]
          rw [List.map_cons, List.map_nil, List.mem_singleton] at ht'
          exact ht' ▸ List.mem_cons_self)
      simp only [List.map_cons, List.map_nil, hol_cons, hol_nil, mul_one, endpt,
        List.length_singleton, Nat.cast_one] at h
      rw [← hX₁] at h
      simp only [ne_eq, ht, not_false_eq_true, decide_true, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]
      linarith

/-! ### The loops of a coarse bond -/

/-- The number of the bonds of a staircase path which are not in the direction `μ` is at most `h`
for each other coordinate of the path, if the offsets are at most `h`. -/
theorem countP_dir_ne_stair_le (y : Site n) {m : Fin 4 → ℤ} {h : ℕ}
    (hm : ∀ σ, (m σ).natAbs ≤ h) (μ : Fin 4) :
    ∀ (l : List (Fin 4)) (o : Fin 4 → ℤ),
      ((stair y m l o).countP fun t ↦ t.dir ≠ μ) ≤ (l.countP fun σ ↦ σ ≠ μ) * h
  | [], _ => by simp [stair]
  | σ :: l, o => by
    rw [stair_cons, List.countP_append, List.countP_cons, add_mul, add_comm]
    refine add_le_add (countP_dir_ne_stair_le y hm μ l _) ?_
    by_cases hσ : σ = μ
    · have : ((segZ σ (ofs y o) (m σ)).countP fun t ↦ t.dir ≠ μ) = 0 :=
        List.countP_eq_zero.2 fun t ht ↦ by simp [dir_eq_of_mem_segZ ht, hσ]
      rw [this]
      exact Nat.zero_le _
    · refine (List.countP_le_length).trans ?_
      rw [length_segZ]
      simpa [hσ] using hm σ

/-- **The squares swept by a staircase path moved along a coarse bond lie in the box**: if the box
`[lo, hi]` at `y` contains the offsets `0`, `m`, `L e_μ` and `L e_μ + m`, the squares between the
translates by `j` and `j + 1` bonds `e_μ`, `j < L`, of a staircase path from `y` to `y + m` have
their corners in the box (the step of upstream's `loop_bound`). -/
theorem ladderIn_boxR_map_shift_stair {y : Site n} {lo hi : Fin 4 → ℤ} (μ : Fin 4) (L : ℕ)
    {m : Fin 4 → ℤ} (h0 : InBox lo hi 0) (hm : InBox lo hi m)
    (hL : InBox lo hi (Pi.single μ (L : ℤ))) (hmL : InBox lo hi (Pi.single μ (L : ℤ) + m))
    {l : List (Fin 4)} (hl : l.Perm [0, 1, 2, 3]) {j : ℕ} (hj : j < L) :
    LadderIn (boxR y lo hi) (dvec μ true)
      ((stair y m l 0).map (Bond.shift · (j • dvec μ true))) := by
  have hd : dvec μ true = (unit n μ : Site n) := by simp [dvec]
  have hnd : l.Nodup := hl.nodup_iff.2 (by decide)
  have hmem : ∀ σ, σ ∈ l := fun σ ↦ hl.mem_iff.2 (by fin_cases σ <;> simp)
  intro t ht
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
  obtain ⟨v, v', hv, hv', hs, hp⟩ := mem_stair y m l 0 hnd t₀ ht₀
  have inb : ∀ w, Partial 0 m l w → ∀ j' : ℕ, j' ≤ L →
      ofs y w + j' • dvec μ true ∈ boxR y lo hi := by
    intro w hw j' hj'
    refine ⟨w + Pi.single μ (j' : ℤ), fun σ ↦ ?_, by rw [ofs_add_single, hd, natCast_zsmul]⟩
    have hb : Btw (w σ) (m σ) := by simpa using (hw σ).2 (hmem σ)
    obtain ⟨a1, a2⟩ := h0 σ
    obtain ⟨b1, b2⟩ := hm σ
    simp only [Pi.zero_apply] at a1 a2
    unfold Btw at hb
    by_cases hσ : σ = μ
    · rw [hσ] at hb a1 a2 b1 b2 ⊢
      obtain ⟨c1, c2⟩ := hL μ
      obtain ⟨d1, d2⟩ := hmL μ
      simp only [Pi.add_apply, Pi.single_eq_same] at c1 c2 d1 d2 ⊢
      constructor <;> omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]
      constructor <;> omega
  simp only [Bond.shift_plus]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change t₀.site + j • dvec μ true ∈ _
    rw [hs]; exact inb v hv j hj.le
  · rw [hp]; exact inb v' hv' j hj.le
  · change t₀.site + j • dvec μ true + dvec μ true ∈ _
    rw [hs, add_assoc, ← succ_nsmul]; exact inb v hv (j + 1) hj
  · rw [hp, add_assoc, ← succ_nsmul]; exact inb v' hv' (j + 1) hj

/-- **The loops of a coarse bond, for a field with small plaquettes on a box** ([WL]
`eq:loop-area`).  For the bond `c` from `y` to `y + L e_μ`, a point `x = y + Σ m_σ e_σ` with
`|m_σ| ≤ h`, and paths `Γ ∈ 𝐆(c₋, x)`, `Γ' ∈ 𝐆(c₊, x + c)` (the orders `l`, `l'` of the
coordinates), the loop `ℓ_c(x, Γ, Γ') = Γ [x, x + c] Γ'⁻¹ [c]⁻¹` of a gauge field has
`‖U(ℓ) - 1‖ ≤ (3Lh + 6h²) β`, if the plaquettes with corners in a box at `y` which contains the
offsets `0`, `m`, `L e_μ` and `L e_μ + m` are within `β` of `1` (the hypotheses of upstream's
`loop_bound`): the exchange of the orders sweeps at most `6h²` plaquettes (upstream's
`paths_pair_bound`), and moving `[x, x + c]` back along `Γ` sweeps `L` for each of the at most
`3h` bonds of `Γ` which are not in the direction `μ`.  Upstream's `loop_bound` has `4Lh` in the
place of `3Lh`. -/
theorem norm_hol_bondLoop_sub_one_le_of_boxR (hU : U.IsGaugeField) {y : Site n}
    {lo hi : Fin 4 → ℤ} {β : ℝ} (hβ : 0 ≤ β) (hP : PlaqBound U (boxR y lo hi) β) (μ : Fin 4)
    (L : ℕ) {m : Fin 4 → ℤ} {h : ℕ} (hm : ∀ σ, (m σ).natAbs ≤ h) (h0 : InBox lo hi 0)
    (hmB : InBox lo hi m) (hL : InBox lo hi (Pi.single μ (L : ℤ)))
    (hmL : InBox lo hi (Pi.single μ (L : ℤ) + m)) {l l' : List (Fin 4)}
    (hl : l.Perm [0, 1, 2, 3]) (hl' : l'.Perm [0, 1, 2, 3]) :
    ‖((U.hol (stair y m l 0) * U.hol (segZ μ (ofs y m) L) *
        (U.hol (stair (ofs y (Pi.single μ (L : ℤ))) m l' 0))⁻¹ * (U.hol (segZ μ y L))⁻¹ : GLN) :
        Mat) - 1‖ ≤ (3 * L * h + 6 * (h : ℝ) ^ 2) * β := by
  have hd : dvec μ true = (unit n μ : Site n) := by simp [dvec]
  have hseg : ∀ z : Site n, segZ μ z (L : ℤ) = seg μ true z L := fun z ↦ by
    rw [segZ_eq]; simp [sgn]
  obtain ⟨hc, he⟩ := chain_endpt_stair y m l 0
  rw [ofs_zero] at hc
  rw [ofs_zero, zero_add, offs_perm m hl] at he
  -- the strip swept by `Γ`
  have hsh : (stair y m l 0).map (Bond.shift · (L • dvec μ true)) =
      stair (ofs y (Pi.single μ (L : ℤ))) m l 0 := by
    rw [stair_base, add_zero, hd, ← stair_shift_nat y m μ l 0 L, zero_add]
  have hstrip := norm_hol_strip_sub_one_le hU hβ hP μ true L (stair y m l 0) y hc
    fun _ hj ↦ ladderIn_boxR_map_shift_stair μ L h0 hmB hL hmL hl hj
  rw [hsh, he, ← hseg, ← hseg] at hstrip
  have hcount : (((stair y m l 0).countP fun t ↦ t.dir ≠ μ : ℕ) : ℝ) ≤ 3 * h := by
    have key : ∀ ν : Fin 4, (([0, 1, 2, 3] : List (Fin 4)).countP fun σ ↦ σ ≠ ν) = 3 := by
      decide
    have h3 : (l.countP fun σ ↦ σ ≠ μ) = 3 := by rw [hl.countP_eq, key]
    have := countP_dir_ne_stair_le y hm μ l 0
    rw [h3] at this
    exact_mod_cast this
  -- the two paths of `𝐆(c₊, x + c)`
  have hpair := paths_pair_bound hU hβ
    (plaqBound_mono (boxR_shift_subset y (Pi.single μ (L : ℤ)) lo hi) hP) m
    (inBox_shift (by simpa using hL)) (inBox_shift hmL) (h := (h : ℝ))
    (fun σ ↦ by exact_mod_cast hm σ) l l' hl hl'
  rw [norm_sub_one_eq_of_eq (Y := (U.hol (segZ μ y L) *
      U.hol (stair (ofs y (Pi.single μ (L : ℤ))) m l 0) *
      (U.hol (stair y m l 0) * U.hol (segZ μ (ofs y m) L))⁻¹)⁻¹ *
    (U.hol (segZ μ y L) * (U.hol (stair (ofs y (Pi.single μ (L : ℤ))) m l 0) *
      (U.hol (stair (ofs y (Pi.single μ (L : ℤ))) m l' 0))⁻¹) * (U.hol (segZ μ y L))⁻¹))
    (by group)]
  refine (norm_mul_sub_one_le ((((hol_isU hU _).mul (hol_isU hU _)).mul
    ((hol_isU hU _).mul (hol_isU hU _)).inv).inv)).trans ?_
  rw [norm_inv_sub_one' (((hol_isU hU _).mul (hol_isU hU _)).mul
      ((hol_isU hU _).mul (hol_isU hU _)).inv), norm_conj_sub_one' (hol_isU hU _)]
  have h1 : (L : ℝ) * ((stair y m l 0).countP fun t ↦ t.dir ≠ μ : ℕ) * β ≤ L * (3 * h) * β :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg _)) hβ
  linarith [hstrip, hpair, h1]

/-- The box `[-h, L + h]⁴` contains the offsets of a loop of a coarse bond. -/
theorem inBox_bondLoop (μ : Fin 4) (L : ℕ) {m : Fin 4 → ℤ} {h : ℕ}
    (hm : ∀ σ, (m σ).natAbs ≤ h) :
    InBox (fun _ ↦ -(h : ℤ)) (fun _ ↦ (L + h : ℤ)) 0 ∧
      InBox (fun _ ↦ -(h : ℤ)) (fun _ ↦ (L + h : ℤ)) m ∧
      InBox (fun _ ↦ -(h : ℤ)) (fun _ ↦ (L + h : ℤ)) (Pi.single μ (L : ℤ)) ∧
      InBox (fun _ ↦ -(h : ℤ)) (fun _ ↦ (L + h : ℤ)) (Pi.single μ (L : ℤ) + m) := by
  refine ⟨fun σ ↦ ?_, fun σ ↦ ?_, fun σ ↦ ?_, fun σ ↦ ?_⟩
  · change -(h : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ L + h
    constructor <;> omega
  · have := hm σ
    change -(h : ℤ) ≤ m σ ∧ m σ ≤ L + h
    constructor <;> omega
  · change -(h : ℤ) ≤ (Pi.single μ (L : ℤ) : Fin 4 → ℤ) σ ∧ _ ≤ (L + h : ℤ)
    by_cases hσ : σ = μ
    · subst hσ; simp only [Pi.single_eq_same]; constructor <;> omega
    · simp only [Pi.single_eq_of_ne hσ]; constructor <;> omega
  · have := hm σ
    change -(h : ℤ) ≤ (Pi.single μ (L : ℤ) + m : Fin 4 → ℤ) σ ∧
      (Pi.single μ (L : ℤ) + m : Fin 4 → ℤ) σ ≤ (L + h : ℤ)
    by_cases hσ : σ = μ
    · subst hσ; simp only [Pi.add_apply, Pi.single_eq_same]; constructor <;> omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ]; constructor <;> omega

/-- **The loops of a coarse bond** ([WL] `eq:loop-area`), for a gauge field all of whose plaquettes
are within `β` of `1`: `‖U(ℓ_c(x, Γ, Γ')) - 1‖ ≤ (3Lh + 6h²) β`
(`norm_hol_bondLoop_sub_one_le_of_boxR`, with the box `[-h, L + h]⁴`). -/
theorem norm_hol_bondLoop_sub_one_le (hU : U.IsGaugeField) {β : ℝ} (hβ : 0 ≤ β)
    (hP : PlaqBound U Set.univ β) (y : Site n) (μ : Fin 4) (L : ℕ) {m : Fin 4 → ℤ} {h : ℕ}
    (hm : ∀ σ, (m σ).natAbs ≤ h) {l l' : List (Fin 4)} (hl : l.Perm [0, 1, 2, 3])
    (hl' : l'.Perm [0, 1, 2, 3]) :
    ‖((U.hol (stair y m l 0) * U.hol (segZ μ (ofs y m) L) *
        (U.hol (stair (ofs y (Pi.single μ (L : ℤ))) m l' 0))⁻¹ * (U.hol (segZ μ y L))⁻¹ : GLN) :
        Mat) - 1‖ ≤ (3 * L * h + 6 * (h : ℝ) ^ 2) * β :=
  have hb := inBox_bondLoop μ L hm
  norm_hol_bondLoop_sub_one_le_of_boxR hU hβ (plaqBound_mono (Set.subset_univ _) hP) μ L hm
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hl hl'

end LatticePaths

open LatticePaths BlockPaths AverageHolo in
/-- **The loops of a bond of the average are within `3L²β` of `1`, for a field with small
plaquettes near the bond** ([WL] `eq:loop-area`, with `d = 4`): for a gauge field `U`, and the
bond `c` of the coarse lattice from the fine site `c₋` in the direction `μ`, every loop
`ℓ_c(x, Γ, Γ')` of Core, `def:block-paths`, has `‖U(ℓ) - 1‖ ≤ 3L²β`, if the plaquettes with
corners in the box `c₋ + [-⌊L/2⌋, L + ⌊L/2⌋]⁴`, which contains the blocks of the two ends of `c`,
are within `β` of `1`. -/
theorem Config.norm_hol_lpathZ_sub_one_le_of_boxR {n L : ℕ} [NeZero n] {U : Config N n}
    (hU : U.IsGaugeField) {β : ℝ} (hβ : 0 ≤ β) (c : Site n)
    (hP : PlaqBound U (boxR c (fun _ ↦ -((L / 2 : ℕ) : ℤ)) fun _ ↦ (L + (L / 2 : ℕ) : ℤ)) β)
    (μ : Fin 4) (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)) :
    ‖((U.hol (lpathZ c μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') : GLN) : Mat) - 1‖ ≤
      3 * (L : ℝ) ^ 2 * β := by
  have hm : ∀ σ, (offP (L / 2) x σ).natAbs ≤ L / 2 := fun σ ↦ by
    have := offP_inM (L / 2) x σ
    omega
  have hb := inBox_bondLoop μ L hm
  rw [hol_lpathZ]
  refine (norm_hol_bondLoop_sub_one_le_of_boxR hU hβ hP μ L hm hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    (ordG_perm _ x Γ) (ordG_perm _ x Γ')).trans ?_
  have h2 : 2 * ((L / 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.mul_div_le L 2
  have h0 : (0 : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hβ
  nlinarith

open LatticePaths BlockPaths AverageHolo in
/-- **The loops of a bond of the average are within `3L²β` of `1`** ([WL] `eq:loop-area`, with
`d = 4`): for a gauge field `U` whose plaquettes are within `β` of `1`, and the bond
`c` of the coarse lattice from the fine site `c₋` in the direction `μ`, every loop
`ℓ_c(x, Γ, Γ')` of Core, `def:block-paths`, has `‖U(ℓ) - 1‖ ≤ 3L²β`. -/
theorem Config.norm_hol_lpathZ_sub_one_le {n L : ℕ} [NeZero n] {U : Config N n}
    (hU : U.IsGaugeField) {β : ℝ} (hβ : 0 ≤ β) (hP : PlaqBound U Set.univ β) (c : Site n)
    (μ : Fin 4) (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)) :
    ‖((U.hol (lpathZ c μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') : GLN) : Mat) - 1‖ ≤
      3 * (L : ℝ) ^ 2 * β :=
  Config.norm_hol_lpathZ_sub_one_le_of_boxR hU hβ c (plaqBound_mono (Set.subset_univ _) hP) μ x
    Γ Γ'

end CoreLean
