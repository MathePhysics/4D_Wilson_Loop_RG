module

public import CoreLean.BlockHolonomiesII
public import CoreLean.WilsonLoop.Core.TensorDivergence
import CoreLean.BlockFormBumpStrip
import CoreLean.WilsonLoop.Core.ComplexAverage
import CoreLean.WilsonLoop.Core.ContractedLayers

/-!
# A gauge in which the field is small on a cell and its neighbours

Let `q` be a cell of side `s` of a grid, and let `N` be a union of cells which touch `q`, among them
`q`. If the plaquettes near `N` are within `α` of `1` in the Hilbert–Schmidt norm, then there is a
gauge in which the bonds near `N` are within `9 s α` of `1`. The set `N` is not a box, and the field
is small near `N` only. So the paths of the axial gauge are bent: the path of a site `x` first runs
to the nearest point `x_q` of `q`, and then in `q` to the first corner of `q`.

## Main definitions

* `clampOff lo hi v`: the point of the box `[lo, hi]` of `ℤ⁴` nearest to `v`.
* `clampPath y lo hi v`: the path from `y + v` to `y + lo` through the nearest point of the box.
* `ClampClosed lo hi K`: the set `K` contains the box spanned by each of its points and the nearest
  point of `[lo, hi]`.

## Main statements

* `hs_hol_mul_inv_sub_one_le_of_redTo`: paths related by `m` moves across plaquettes have holonomies
  within `m α` of each other.
* `hs_clampPath_bond_sub_one_le`: one bond in the gauge of the paths `clampPath`.
* `CubeGrid.exists_gauge_siteNbhd_unionSites_of_lt`: the gauge near a union of cells touching `q`,
  for every margin `r ≥ 1` for which the region does not wrap around the torus.
* `CubeGrid.exists_gauge_siteNbhd_unionSites`: the same with the number `9 s α`, for `r ≤ s`.
* `exists_gauge_tensorPatch`: the gauge near the patch of `q` in a domain.

## Implementation notes

The cells are discrete cubes, and adjacent ones share no site. So a site near a cell `q'` is joined
to its nearest point of `q` near `q'` only if the margin `r` is at least one.

## References

Supplement `lem:moved-image`, "The patches and their gauge"; Core `lem:block-holonomies`(i).
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open Blocks LatticePaths BlockHolonomies AxialReference LatticeKappa

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Moves across plaquettes -/

section Moves

variable {U : Config N n} {R : Set (Site n)} {α : ℝ}

/-- If `γ` is moved to `δ` by `m` moves across plaquettes within `α` of `1`, then `U(γ) U(δ)⁻¹` is
within `m α` of `1` in the Hilbert–Schmidt norm (Core `lem:block-holonomies`(i)). -/
theorem hs_hol_mul_inv_sub_one_le_of_redTo (hU : U.IsGaugeField) {m : ℕ} {γ δ : List (Bond n)}
    (h : RedTo U α m γ δ) : hs (((U.hol γ * (U.hol δ)⁻¹ : GLN) : Mat) - 1) ≤ m * α := by
  have h₁ : RedTo U α m (γ ++ RegularAverages.rv δ) [] := by
    simpa using redTo_trans (redTo_context h [] (RegularAverages.rv δ)) (redTo_cancel_rv δ)
  have h₂ := (block_holonomies_i hU (reduces_of_redTo h₁ Reduces.nil)).1
  rwa [hol_append, show U.hol (RegularAverages.rv δ) = (U.hol δ)⁻¹ from Transports.hol_rev U δ,
    add_zero] at h₂

/-- **The ladder in the Hilbert–Schmidt norm**: a bond at the start of a path and the parallel bond
at its end differ by one plaquette for each bond of the path (Core `lem:block-holonomies`(i)). -/
theorem hs_ladder_sub_one_le (hU : U.IsGaugeField) (hP : PlaqBoundHS U R α) (κ : Fin 4)
    {γ : List (Bond n)} {x : Site n} (hγ : Chain x γ) (hL : LadderIn R (unit n κ) γ) :
    hs (((U κ x * U.hol (γ.map (Bond.shift · (unit n κ))) *
      (U.hol γ * U κ (endpt x γ))⁻¹ : GLN) : Mat) - 1) ≤ γ.length * α := by
  have hd : dvec κ true = (unit n κ : Site n) := by simp [dvec]
  have h := hs_hol_mul_inv_sub_one_le_of_redTo hU (ladder_moves hP κ true γ x hγ (by rwa [hd]))
  simpa [hd, hol_append, hol_cons, Config.val] using h

/-- The corners of the ladder along a staircase path whose steps leave the coordinate `κ` fixed. -/
theorem ladderIn_stair {y : Site n} {v m : Fin 4 → ℤ} {P : List (Fin 4)} {κ : Fin 4}
    (hP : P.Nodup) (hκ : κ ∉ P ∨ m κ = 0)
    (h : ∀ u : Fin 4 → ℤ, (∀ σ, LatticePaths.Btw (u σ) (m σ)) → u κ = 0 →
      ofs y (v + u) ∈ R ∧ ofs y (v + u + Pi.single κ 1) ∈ R) :
    LadderIn R (unit n κ) (stair (ofs y v) m P 0) := by
  have key (u : Fin 4 → ℤ) (hu : Partial 0 m P u) :
      ofs (ofs y v) u ∈ R ∧ ofs (ofs y v) u + unit n κ ∈ R := by
    have hb (σ) : LatticePaths.Btw (u σ) (m σ) := by
      by_cases hσ : σ ∈ P
      · simpa using (hu σ).2 hσ
      · have := (hu σ).1 hσ
        simp only [Pi.zero_apply] at this
        unfold LatticePaths.Btw
        omega
    have h₀ : u κ = 0 := by
      rcases hκ with hκ | hκ
      · simpa using (hu κ).1 hκ
      · have := hb κ
        unfold LatticePaths.Btw at this
        omega
    have := h u hb h₀
    rwa [ofs_add_single, one_smul, ← ofs_ofs] at this
  intro t ht
  obtain ⟨u, u', hu, hu', hs, hp⟩ := mem_stair _ m P 0 hP t ht
  rw [hs, hp]
  exact ⟨(key u hu).1, (key u' hu').1, (key u hu).2, (key u' hu').2⟩

end Moves

/-! ### The paths through the nearest point of a box -/

/-- The point of the box `[lo, hi]` of `ℤ⁴` nearest to `v`, coordinate by coordinate: the point
`x_q` of Supplement `lem:moved-image`. In the lattice `Fin 4 → ℤ` it is `lo ⊔ v ⊓ hi`; Mathlib has
the projection `Set.projIcc`, with values in the subtype. -/
def clampOff (lo hi v : Fin 4 → ℤ) : Fin 4 → ℤ := fun σ ↦ max (lo σ) (min (v σ) (hi σ))

theorem clampOff_apply (lo hi v : Fin 4 → ℤ) (σ : Fin 4) :
    clampOff lo hi v σ = max (lo σ) (min (v σ) (hi σ)) := rfl

private theorem add_single_one_apply (v : Fin 4 → ℤ) (κ σ : Fin 4) :
    (v + Pi.single κ 1 : Fin 4 → ℤ) σ = if σ = κ then v σ + 1 else v σ := by
  by_cases hσ : σ = κ
  · subst hσ
    simp
  · simp [hσ]

/-- The nearest point of the box moves with the bond, if the coordinate of the bond lies in the
box. -/
theorem clampOff_add_single {lo hi v : Fin 4 → ℤ} {κ : Fin 4} (h : lo κ ≤ v κ)
    (h' : v κ + 1 ≤ hi κ) :
    clampOff lo hi (v + Pi.single κ 1) = clampOff lo hi v + Pi.single κ 1 := by
  funext σ
  simp only [add_single_one_apply, clampOff_apply]
  split_ifs with hσ
  · subst hσ
    omega
  · rfl

/-- The nearest point of the box does not move with the bond, if the coordinate of the bond does not
lie in the box. -/
theorem clampOff_add_single_eq {lo hi v : Fin 4 → ℤ} {κ : Fin 4} (hle : lo κ ≤ hi κ)
    (h : ¬ (lo κ ≤ v κ ∧ v κ + 1 ≤ hi κ)) :
    clampOff lo hi (v + Pi.single κ 1) = clampOff lo hi v := by
  funext σ
  simp only [add_single_one_apply, clampOff_apply]
  split_ifs with hσ
  · subst hσ
    omega
  · rfl

/-- The path from `y + v` to the nearest point of the box `y + [lo, hi]`, and from there to the
corner `y + lo`. This is a path as in Supplement `lem:moved-image`, run from the site to the corner;
each part changes the coordinates in the order of the directions, so it is not the reverse of the
path of the source. -/
def clampPath (y : Site n) (lo hi v : Fin 4 → ℤ) : List (Bond n) :=
  stair (ofs y v) (clampOff lo hi v - v) [0, 1, 2, 3] 0 ++
    stair (ofs y (clampOff lo hi v)) (lo - clampOff lo hi v) [0, 1, 2, 3] 0

/-- The set `K` contains, with every point `v`, the box spanned by `v` and the point of `[lo, hi]`
nearest to `v` (Supplement `lem:moved-image`). -/
def ClampClosed (lo hi : Fin 4 → ℤ) (K : Set (Fin 4 → ℤ)) : Prop :=
  ∀ v ∈ K, ∀ w : Fin 4 → ℤ, (∀ σ, min (v σ) (clampOff lo hi v σ) ≤ w σ ∧
    w σ ≤ max (v σ) (clampOff lo hi v σ)) → w ∈ K

/-- The directions in their order, split at `κ`. -/
private theorem exists_split (κ : Fin 4) : ∃ P T : List (Fin 4), [0, 1, 2, 3] = P ++ κ :: T ∧
    κ ∉ P ∧ κ ∉ T ∧ P.Nodup := by
  refine ⟨[0, 1, 2, 3].take κ, [0, 1, 2, 3].drop (κ + 1), ?_⟩
  fin_cases κ <;> decide

/-- The length of a staircase path which does not use the direction `κ`. -/
private theorem length_stair_le_sum_erase (y : Site n) {m : Fin 4 → ℤ} {P : List (Fin 4)}
    {κ : Fin 4} (hP : P.Nodup) (hκ : κ ∉ P ∨ m κ = 0) :
    (stair y m P 0).length ≤ ∑ σ ∈ univ.erase κ, (m σ).natAbs := by
  rw [length_stair, ← List.sum_toFinset _ hP]
  refine sum_le_sum_of_ne_zero fun σ hσ h ↦ mem_erase.2 ⟨?_, mem_univ _⟩
  rintro rfl
  rcases hκ with hκ | hκ
  · exact hκ (List.mem_toFinset.1 hσ)
  · exact h (by simp [hκ])

section Clamp

variable {U : Config N n} {R : Set (Site n)} {α : ℝ} {y : Site n} {lo hi v : Fin 4 → ℤ}
  {K : Set (Fin 4 → ℤ)} {κ : Fin 4}

/-- **Two staircase paths to one point**: the paths of `y + v` and `y + v + e_κ` to `y + p` differ
by one plaquette for each step in a direction other than `κ` (Supplement `lem:moved-image`). -/
private theorem hs_stair_to_sub_one_le (hU : U.IsGaugeField) (hP : PlaqBoundHS U R α) (hα : 0 ≤ α)
    {p : Fin 4 → ℤ} (h : ∀ u : Fin 4 → ℤ, (∀ σ, LatticePaths.Btw (u σ) ((p - v) σ)) → u κ = 0 →
      ofs y (v + u) ∈ R ∧ ofs y (v + u + Pi.single κ 1) ∈ R) :
    hs (((U κ (ofs y v) * U.hol (stair (ofs y (v + Pi.single κ 1)) (p - (v + Pi.single κ 1))
        [0, 1, 2, 3] 0) * (U.hol (stair (ofs y v) (p - v) [0, 1, 2, 3] 0))⁻¹ : GLN) : Mat) - 1) ≤
      (∑ σ ∈ univ.erase κ, ((p - v) σ).natAbs : ℕ) * α := by
  obtain ⟨P, T, e, hκP, hκT, hnd⟩ := exists_split κ
  have hs := BlockFormDirichlet.LayerBump.forward_strip U hU (ofs y v) (p - v) P T κ hκP hκT hP
    (ladderIn_stair hnd (.inl hκP) h)
  dsimp only at hs
  rw [← e, sub_sub, ← one_smul ℤ (unit n κ), ← ofs_add_single] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (length_stair_le_sum_erase _ hnd (.inl hκP))) hα)

/-- **Parallel staircase paths**: the translate by `e_κ` of a path without steps in the direction
`κ` differs from it by one plaquette for each step (Supplement `lem:moved-image`). -/
private theorem hs_stair_shift_sub_one_le (hU : U.IsGaugeField) (hP : PlaqBoundHS U R α)
    (hα : 0 ≤ α) {p : Fin 4 → ℤ} (hκ : (p - v) κ = 0)
    (h : ∀ u : Fin 4 → ℤ, (∀ σ, LatticePaths.Btw (u σ) ((p - v) σ)) → u κ = 0 →
      ofs y (v + u) ∈ R ∧ ofs y (v + u + Pi.single κ 1) ∈ R) :
    hs (((U κ (ofs y v) * U.hol (stair (ofs y (v + Pi.single κ 1)) (p - v) [0, 1, 2, 3] 0) *
        (U.hol (stair (ofs y v) (p - v) [0, 1, 2, 3] 0) * U κ (ofs y p))⁻¹ : GLN) : Mat) - 1) ≤
      (∑ σ ∈ univ.erase κ, ((p - v) σ).natAbs : ℕ) * α := by
  have hl : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
  obtain ⟨hc, he⟩ := chain_endpt_stair (ofs y v) (p - v) [0, 1, 2, 3] 0
  rw [ofs_zero] at hc he
  rw [zero_add, offs_perm _ (List.Perm.refl _), ofs_ofs, add_sub_cancel] at he
  have hs := hs_ladder_sub_one_le hU hP κ hc (ladderIn_stair hl (.inr hκ) h)
  rw [he, ← stair_add_base, ← one_smul ℤ (unit n κ), ← ofs_add_single] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (length_stair_le_sum_erase _ hl (.inr hκ))) hα)

/-- The squares along the path from `v` to the nearest point of the box lie in `K`. -/
private theorem ClampClosed.add_mem (hK : ClampClosed lo hi K) (hv : v ∈ K)
    (hv' : v + Pi.single κ 1 ∈ K) {u : Fin 4 → ℤ}
    (hu : ∀ σ, LatticePaths.Btw (u σ) ((clampOff lo hi v - v) σ)) (h₀ : u κ = 0) :
    v + u ∈ K ∧ v + u + Pi.single κ 1 ∈ K := by
  refine ⟨hK v hv _ fun σ ↦ ?_, hK _ hv' _ fun σ ↦ ?_⟩ <;> have h := hu σ
  · simp only [LatticePaths.Btw, Pi.sub_apply, Pi.add_apply] at h ⊢
    omega
  · simp only [LatticePaths.Btw, Pi.sub_apply, clampOff_apply, add_single_one_apply,
      Pi.add_apply v u] at h ⊢
    split_ifs with hσ
    · subst hσ
      omega
    · omega

/-- The squares along the path in the box from the nearest point `p` of `v` to the corner lie in the
box, if the coordinate `κ` of `v` and `v + e_κ` lies in the box. -/
private theorem inBox_clampOff_add (hle : ∀ σ, lo σ ≤ hi σ) (h : lo κ ≤ v κ)
    (h' : v κ + 1 ≤ hi κ) {u : Fin 4 → ℤ}
    (hu : ∀ σ, LatticePaths.Btw (u σ) ((lo - clampOff lo hi v) σ)) (h₀ : u κ = 0) :
    LatticePaths.InBox lo hi (clampOff lo hi v + u) ∧
      LatticePaths.InBox lo hi (clampOff lo hi v + u + Pi.single κ 1) := by
  refine ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩ <;> have h₁ := hu σ <;> have h₂ := hle σ
  · simp only [LatticePaths.Btw, Pi.sub_apply, Pi.add_apply, clampOff_apply] at h₁ ⊢
    omega
  · simp only [LatticePaths.Btw, Pi.sub_apply, add_single_one_apply, Pi.add_apply _ u,
      clampOff_apply] at h₁ ⊢
    split_ifs with hσ
    · subst hσ
      omega
    · omega

/-- **One bond in the gauge of the bent paths** (Supplement `lem:moved-image`): for a bond from
`y + v` to `y + v + e_κ` in `K`, the closed path through the corner of the box is removed by at most
one move for each step of the path of `y + v` in a direction other than `κ`. -/
theorem hs_clampPath_bond_sub_one_le (hU : U.IsGaugeField) (hP : PlaqBoundHS U R α) (hα : 0 ≤ α)
    (hle : ∀ σ, lo σ ≤ hi σ) (hK : ClampClosed lo hi K)
    (hbox : ∀ w, LatticePaths.InBox lo hi w → w ∈ K) (hKR : ∀ w ∈ K, ofs y w ∈ R) (hv : v ∈ K)
    (hv' : v + Pi.single κ 1 ∈ K) :
    hs (((U κ (ofs y v) * U.hol (clampPath y lo hi (v + Pi.single κ 1)) *
      (U.hol (clampPath y lo hi v))⁻¹ : GLN) : Mat) - 1) ≤
      (∑ σ ∈ univ.erase κ, (((clampOff lo hi v - v) σ).natAbs +
        ((lo - clampOff lo hi v) σ).natAbs) : ℕ) * α := by
  have hsq (u : Fin 4 → ℤ) (hu : ∀ σ, LatticePaths.Btw (u σ) ((clampOff lo hi v - v) σ))
      (h₀ : u κ = 0) : ofs y (v + u) ∈ R ∧ ofs y (v + u + Pi.single κ 1) ∈ R :=
    (hK.add_mem hv hv' hu h₀).imp (hKR _) (hKR _)
  rw [sum_add_distrib, Nat.cast_add, add_mul, clampPath, clampPath, hol_append, hol_append]
  by_cases hκ : lo κ ≤ v κ ∧ v κ + 1 ≤ hi κ
  · -- the nearest point moves with the bond: a strip outside the box and a strip in it
    have hpκ : (clampOff lo hi v - v) κ = 0 := by
      simp only [Pi.sub_apply, clampOff_apply]
      omega
    have h₁ := hs_stair_shift_sub_one_le hU hP hα hpκ hsq
    have h₂ := hs_stair_to_sub_one_le (y := y) (v := clampOff lo hi v) (p := lo) (κ := κ) hU hP hα
      fun u hu h₀ ↦ (inBox_clampOff_add hle hκ.1 hκ.2 hu h₀).imp (fun h ↦ hKR _ (hbox _ h))
        fun h ↦ hKR _ (hbox _ h)
    rw [clampOff_add_single hκ.1 hκ.2, add_sub_add_right_eq_sub]
    set p := clampOff lo hi v
    set A := U.hol (stair (ofs y v) (p - v) [0, 1, 2, 3] 0)
    set A' := U.hol (stair (ofs y (v + Pi.single κ 1)) (p - v) [0, 1, 2, 3] 0)
    set B := U.hol (stair (ofs y p) (lo - p) [0, 1, 2, 3] 0)
    set B' := U.hol (stair (ofs y (p + Pi.single κ 1)) (lo - (p + Pi.single κ 1)) [0, 1, 2, 3] 0)
    have hA : IsU A := hol_isU hU _
    have hB : IsU (A⁻¹⁻¹ * (U κ (ofs y p) * B' * B⁻¹) * A⁻¹) :=
      (hA.inv.inv.mul ((IsU.mul (hU κ _) (hol_isU hU _)).mul (hol_isU hU _).inv)).mul hA.inv
    rw [show U κ (ofs y v) * (A' * B') * (A * B)⁻¹ =
      U κ (ofs y v) * A' * (A * U κ (ofs y p))⁻¹ *
        (A⁻¹⁻¹ * (U κ (ofs y p) * B' * B⁻¹) * A⁻¹) by group]
    refine (hs_mul_sub_one hB).trans (add_le_add h₁ ?_)
    rw [hs_conj_sub_one hA.inv]
    exact h₂
  · -- the nearest point does not move: a strip outside the box
    rw [clampOff_add_single_eq (hle κ) hκ]
    set B := U.hol (stair (ofs y (clampOff lo hi v)) (lo - clampOff lo hi v) [0, 1, 2, 3] 0)
    rw [show ∀ a b c : GLN, a * (b * B) * (c * B)⁻¹ = a * b * c⁻¹ from fun a b c ↦ by group]
    exact (hs_stair_to_sub_one_le hU hP hα hsq).trans (le_add_of_nonneg_right (by positivity))

end Clamp

/-! ### The offsets of the sites near a union of cells -/

namespace CubeGrid

variable (d : CubeGrid n)

/-- The offsets from the centre of the cell `q` of the sites within `r` of a cell of `Q` which
touches `q` (Supplement `lem:moved-image`, the set `N(q)^+`). -/
def nearOffsets (Q : Finset d.Idx) (q : d.Idx) (r : ℕ) : Set (Fin 4 → ℤ) :=
  {v | ∃ δ : Fin 4 → ℤ, (∀ σ, |δ σ| ≤ 1) ∧ q + (fun σ ↦ (δ σ : ZMod d.num)) ∈ Q ∧
    ∀ σ, |v σ - d.side * δ σ| ≤ ((d.side : ℤ) - 1) / 2 + r}

variable {d} {Q : Finset d.Idx} {q : d.Idx} {r h : ℕ} {v : Fin 4 → ℤ}

/-- An offset of `nearOffsets` is the offset of a site near `Q`. -/
theorem ofs_mem_siteNbhd_of_mem_nearOffsets (hv : v ∈ d.nearOffsets Q q r) :
    ofs (d.centre q) v ∈ siteNbhd (d.unionSites Q) r := by
  obtain ⟨δ, -, hQ, hv⟩ := hv
  obtain ⟨h, hh⟩ := d.odd_side
  -- the nearest point of the cell
  let w := clampOff (fun σ ↦ d.side * δ σ - h) (fun σ ↦ d.side * δ σ + h) v
  refine mem_siteNbhd.2 ⟨ofs (d.centre q) w, mem_unionSites.2 ?_, dinf_le_iff.2 fun σ ↦ ?_⟩
  · rw [cubeOf_ofs_centre]
    convert hQ using 1
    funext σ
    refine congrArg (q σ + ·) ?_
    refine congrArg (Int.cast : ℤ → ZMod d.num) ((arcIdx_eq_iff d.odd_side).2 ?_)
    have : w σ = max (d.side * δ σ - h) (min (v σ) (d.side * δ σ + h)) := rfl
    rw [abs_le]
    omega
  · have e : ofs (d.centre q) v σ - ofs (d.centre q) w σ = ((v σ - w σ : ℤ) : ZMod n) := by
      simp [ofs]
    have hw : w σ = max (d.side * δ σ - h) (min (v σ) (d.side * δ σ + h)) := rfl
    have := abs_le.1 (hv σ)
    rw [e]
    refine (cd_intCast_le _).trans ?_
    omega

/-- Every site near `Q` has an offset in `nearOffsets`, if the cells of `Q` touch `q`. -/
theorem exists_mem_nearOffsets_of_mem_siteNbhd (hQ : Q ⊆ Cubes.enlarge {q}) {x : Site n}
    (hx : x ∈ siteNbhd (d.unionSites Q) r) :
    ∃ v ∈ d.nearOffsets Q q r, ofs (d.centre q) v = x := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  have hy := mem_unionSites.1 hy
  have hn : Cubes.Near 1 q (d.cubeOf y) := by
    have := hQ hy
    rw [← Cubes.enlargeIter_one, Cubes.mem_enlargeIter] at this
    simpa using this
  obtain ⟨δ, hδ, e⟩ := Cubes.near_iff_exists_int.1 hn
  obtain ⟨w, hw, rfl⟩ := d.exists_ofs_centre_eq (y := q) (δ := δ) e
  refine ⟨fun σ ↦ w σ + (x σ - ofs (d.centre q) w σ).valMinAbs,
    ⟨δ, by simpa using hδ, e ▸ hy, fun σ ↦ ?_⟩, funext fun σ ↦ ?_⟩
  · have h₁ := (arcIdx_eq_iff d.odd_side).1 (hw σ)
    have h₂ : (x σ - ofs (d.centre q) w σ).valMinAbs.natAbs ≤ r := dinf_le_iff.1 hxy σ
    dsimp only
    rw [abs_le] at h₁ ⊢
    omega
  · simp only [ofs, Pi.add_apply, Int.cast_add, ZMod.coe_valMinAbs]
    ring

omit [NeZero n] in
/-- The offsets near `Q` are bounded. -/
theorem abs_le_of_mem_nearOffsets (hv : v ∈ d.nearOffsets Q q r) (σ : Fin 4) :
    |v σ| ≤ ((d.side : ℤ) - 1) / 2 + d.side + r := by
  obtain ⟨δ, hδ, -, hv⟩ := hv
  have h₁ := abs_le.1 (hv σ)
  have h₂ := abs_le.1 (hδ σ)
  rw [abs_le]
  constructor <;> nlinarith

omit [NeZero n] in
/-- **The box spanned by a site near `Q` and its nearest point of `q` is near `Q`** (Supplement
`lem:moved-image`). Adjacent cells have the distance one, whence `1 ≤ r`. -/
theorem clampClosed_nearOffsets (hs : d.side = 2 * h + 1) (hr : 1 ≤ r) :
    ClampClosed (fun _ ↦ -(h : ℤ)) (fun _ ↦ h) (d.nearOffsets Q q r) := by
  rintro v ⟨δ, hδ, hQ, hv⟩ w hw
  refine ⟨δ, hδ, hQ, fun σ ↦ ?_⟩
  have h₁ := abs_le.1 (hv σ)
  have h₂ := hw σ
  have h₃ := abs_le.1 (hδ σ)
  rw [clampOff_apply] at h₂
  rw [abs_le]
  rw [hs] at h₁ ⊢
  obtain h₀ | h₀ | h₀ : δ σ = -1 ∨ δ σ = 0 ∨ δ σ = 1 := by omega
  all_goals
    rw [h₀] at h₁ ⊢
    push_cast at h₁ ⊢
    omega

omit [NeZero n] in
/-- The box of the cell `q` is near `Q`. -/
theorem mem_nearOffsets_of_inBox (hs : d.side = 2 * h + 1) (hq : q ∈ Q)
    (hv : LatticePaths.InBox (fun _ ↦ -(h : ℤ)) (fun _ ↦ h) v) : v ∈ d.nearOffsets Q q r := by
  refine ⟨0, by simp, ?_, fun σ ↦ ?_⟩
  · convert hq using 1
    funext σ
    simp
  have := hv σ
  dsimp only at this
  rw [hs, abs_le]
  simp only [Pi.zero_apply, mul_zero, sub_zero]
  push_cast
  omega

/-! ### The gauge -/

/-- The gauge near `Q` for a field with values in `G` on all bonds. -/
private theorem exists_gauge_of_isGField {G : GaugeGroup N} (hn : 3 * d.side + 2 * r < n)
    (hQ : Q ⊆ Cubes.enlarge {q}) (hq : q ∈ Q) (hr : 1 ≤ r) {V : Config N n}
    (hV : IsGField G V) {α : ℝ} (hP : PlaqBoundHS V (siteNbhd (d.unionSites Q) r) α)
    (hα : 0 ≤ α) :
    ∃ u : Site n → G.carrier, ∀ b ∈ bondsIn (siteNbhd (d.unionSites Q) r),
      hs ((V.gauge (fun x ↦ u x) b.1 b.2 : Mat) - 1) ≤ (6 * d.side + 3 * r) * α := by
  obtain ⟨h, hh⟩ := d.odd_side
  let c := d.centre q
  let lo : Fin 4 → ℤ := fun _ ↦ -(h : ℤ)
  let hi : Fin 4 → ℤ := fun _ ↦ h
  have hbound {v : Fin 4 → ℤ} (hv : v ∈ d.nearOffsets Q q r) (σ) :
      -(h + d.side + r : ℤ) ≤ v σ ∧ v σ ≤ h + d.side + r := by
    have := abs_le.1 (abs_le_of_mem_nearOffsets hv σ)
    omega
  -- the sites near `Q` have unique offsets
  have hrep {v : Fin 4 → ℤ} (hv : v ∈ d.nearOffsets Q q r) :
      rep c (h + d.side + r) (ofs c v) = v := rep_ofs c _ fun σ ↦ by
    have := hbound hv σ
    push_cast
    omega
  let g : Site n → GLN := fun x ↦ V.hol (clampPath c lo hi (rep c (h + d.side + r) x))
  have hg (x) : g x ∈ G.carrier := hV.hol_mem _
  have hgv {v : Fin 4 → ℤ} (hv : v ∈ d.nearOffsets Q q r) :
      g (ofs c v) = V.hol (clampPath c lo hi v) := by simp only [g, hrep hv]
  refine ⟨fun x ↦ ⟨(g x)⁻¹, inv_mem (hg x)⟩, fun ⟨κ, x⟩ hb ↦ ?_⟩
  obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
  obtain ⟨v, hv, rfl⟩ := exists_mem_nearOffsets_of_mem_siteNbhd hQ hx
  obtain ⟨v', hv', e'⟩ := exists_mem_nearOffsets_of_mem_siteNbhd hQ hx'
  have e : ofs c (v + Pi.single κ 1) = ofs c v + unit n κ := by rw [ofs_add_single, one_smul]
  obtain rfl : v' = v + Pi.single κ 1 := by
    rw [← hrep hv', show ofs c v' = ofs c (v + Pi.single κ 1) from e'.trans e.symm]
    refine rep_ofs c _ fun σ ↦ ?_
    have := hbound hv σ
    rw [add_single_one_apply]
    push_cast
    split_ifs <;> omega
  have hbond := hs_clampPath_bond_sub_one_le (y := c) (lo := lo) (hi := hi)
    (fun μ x ↦ G.unitary _ (hV μ x)) hP hα (fun _ ↦ by simp only [lo, hi]; omega)
    (clampClosed_nearOffsets hh hr) (fun w hw ↦ mem_nearOffsets_of_inBox hh hq hw)
    (fun w hw ↦ ofs_mem_siteNbhd_of_mem_nearOffsets hw) hv hv'
  have hcount : (∑ σ ∈ univ.erase κ, (((clampOff lo hi v - v) σ).natAbs +
      ((lo - clampOff lo hi v) σ).natAbs)) ≤ 6 * d.side + 3 * r := by
    refine (sum_le_card_nsmul _ _ (2 * d.side + r) fun σ _ ↦ ?_).trans_eq ?_
    · have := hbound hv σ
      simp only [Pi.sub_apply, clampOff_apply, lo, hi]
      omega
    · rw [card_erase_of_mem (mem_univ κ), card_univ, Fintype.card_fin, smul_eq_mul]
      ring
  have hgauge : V.gauge (fun x ↦ (g x)⁻¹) κ (ofs c v) =
      (g (ofs c v))⁻¹ * (V κ (ofs c v) * g (ofs c (v + Pi.single κ 1)) * (g (ofs c v))⁻¹) *
        g (ofs c v) := by
    rw [Config.gauge, e]
    group
  change hs ((V.gauge (fun x ↦ (g x)⁻¹) κ (ofs c v) : Mat) - 1) ≤ _
  rw [hgauge, hs_conj_sub_one (G.unitary _ (hg _)), hgv hv, hgv hv']
  exact hbond.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hα)

/-- **A gauge in which the field is small near a union of cells touching `q`, for every margin**
(Supplement `lem:moved-image`, "The patches and their gauge"): let `q` be a cell of side `s`, let
`Q` be a set of cells which touch `q`, among them `q`, and let `1 ≤ r` and `3 s + 2 r < n`, so that
the region does not wrap around the torus. If the plaquettes within `r` of `Q` are within `α` of
`1`, there is a gauge with values in `G` in which the bonds within `r` of `Q` are within
`(6 s + 3 r) α` of `1`. -/
theorem exists_gauge_siteNbhd_unionSites_of_lt (G : GaugeGroup N) (hn : 3 * d.side + 2 * r < n)
    (hQ : Q ⊆ Cubes.enlarge {q}) (hq : q ∈ Q) (hr : 1 ≤ r) {U : Config N n}
    (hU : ∀ b ∈ bondsIn (siteNbhd (d.unionSites Q) r), U b.1 b.2 ∈ G.carrier) {α : ℝ}
    (hP : PlaqBoundHS U (siteNbhd (d.unionSites Q) r) α) (hα : 0 ≤ α) :
    ∃ u : Site n → G.carrier, ∀ b ∈ bondsIn (siteNbhd (d.unionSites Q) r),
      hs ((U.gauge (fun x ↦ u x) b.1 b.2 : Mat) - 1) ≤ (6 * d.side + 3 * r) * α := by
  set Y := siteNbhd (d.unionSites Q) r
  have hVU : EqOnBondsIn Y (U.restrictOn Y) U := Config.eqOnBondsIn_restrictOn Y U
  have hV : IsGField G (U.restrictOn Y) := fun μ x ↦ by
    rw [Config.restrictOn]
    split_ifs with hx
    exacts [hU _ hx, G.carrier.one_mem]
  have hVP : PlaqBoundHS (U.restrictOn Y) Y α := fun μ ν x hx ↦ by
    rw [plaq_congr_of_bondsIn hVU (plaqCorners_subset_iff.2 hx)]
    exact hP μ ν x hx
  obtain ⟨u, hu⟩ := exists_gauge_of_isGField hn hQ hq hr hV hVP hα
  refine ⟨u, fun b hb ↦ ?_⟩
  have := hu b hb
  rwa [Config.gauge, hVU b hb] at this

/-- **A gauge in which the field is small near a union of cells touching `q`** (Supplement
`lem:moved-image`, "The patches and their gauge"): let `q` be a cell of side `s`, let `Q` be a set
of cells which touch `q`, among them `q`, and let `1 ≤ r ≤ s` and `6 s ≤ n`. If the plaquettes
within `r` of `Q` are within `α` of `1`, there is a gauge with values in `G` in which the bonds
within `r` of `Q` are within `9 s α` of `1`. This is `exists_gauge_siteNbhd_unionSites_of_lt` for a
margin of at most one side. -/
theorem exists_gauge_siteNbhd_unionSites (G : GaugeGroup N) (hn : 6 * d.side ≤ n)
    (hQ : Q ⊆ Cubes.enlarge {q}) (hq : q ∈ Q) (hr : 1 ≤ r) (hrs : r ≤ d.side) {U : Config N n}
    (hU : ∀ b ∈ bondsIn (siteNbhd (d.unionSites Q) r), U b.1 b.2 ∈ G.carrier) {α : ℝ}
    (hP : PlaqBoundHS U (siteNbhd (d.unionSites Q) r) α) (hα : 0 ≤ α) :
    ∃ u : Site n → G.carrier, ∀ b ∈ bondsIn (siteNbhd (d.unionSites Q) r),
      hs ((U.gauge (fun x ↦ u x) b.1 b.2 : Mat) - 1) ≤ 9 * d.side * α := by
  have hs := d.side_pos
  obtain ⟨u, hu⟩ := exists_gauge_siteNbhd_unionSites_of_lt G (by omega) hQ hq hr hU hP hα
  refine ⟨u, fun b hb ↦ (hu b hb).trans (mul_le_mul_of_nonneg_right ?_ hα)⟩
  have : (r : ℝ) ≤ d.side := by exact_mod_cast hrs
  linarith

end CubeGrid

/-- **A gauge in which the field is small on the patch of a cell** (Supplement `lem:moved-image`,
"The patches and their gauge"): the patch `N(q)` consists of the cells of the domain `X` which touch
the cell `q` of `X`. If the plaquettes within `r` of the patch, `1 ≤ r ≤ s`, are within `α` of `1`
in the Hilbert–Schmidt norm, there is a gauge with values in `G` in which the bonds there are within
`9 s α` of `1`; here `s` is the side of the cells. The source has the margin `6 a_0` and the number
`24 a_j / a`. The patch is a union of cells for every set `X` of sites, so the hypothesis that `X`
is a union of cells is not used. -/
theorem exists_gauge_tensorPatch (G : GaugeGroup N) {n : ℕ} [NeZero n] (d : CubeGrid n)
    {X : Finset (Site n)} (_hX : d.IsUnion X) (hn : 6 * d.side ≤ n) {q : d.Idx}
    (hq : q ∈ d.inner X) {r : ℕ} (hr : 1 ≤ r) (hrs : r ≤ d.side) {U : Config N n}
    (hU : ∀ b ∈ bondsIn (siteNbhd (d.tensorPatch X q) r), U b.1 b.2 ∈ G.carrier) {α : ℝ}
    (hP : PlaqBoundHS U (siteNbhd (d.tensorPatch X q) r) α) (hα : 0 ≤ α) :
    ∃ u : Site n → G.carrier, ∀ b ∈ bondsIn (siteNbhd (d.tensorPatch X q) r),
      hs ((U.gauge (fun x ↦ u x) b.1 b.2 : Mat) - 1) ≤ 9 * d.side * α :=
  CubeGrid.exists_gauge_siteNbhd_unionSites G hn inter_subset_right
    (mem_inter.2 ⟨hq, Cubes.subset_enlarge _ (mem_singleton_self q)⟩)
    hr hrs hU hP hα

end CoreLean.WilsonLoop
