module

public import CoreLean.RetainedAdmissibleIdentity
public import CoreLean.ContractedCoarse
public import CoreLean.InteriorAverages

@[expose] public section

/-! Parent bonds for the interior-averages induction. The chain stops when the
two ends of a bond have the same parent, where the one-block estimate applies. -/

noncomputable section

namespace CoreLean.RetainedInteriorParentChain

open Lattices SeqDom SequenceAverages MultiscaleAverages LevelsBridge RetainedGauge
  LatticePaths AxialReference Contracted.Grid

local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- The coordinates of the coarser centre of a finer site. -/
def parent (S : SeqDom) (j : ℕ) (x : Level[S,j]) : Level[S,j + 1] :=
  fun ν => ((Kz (hS S) (x ν).val : ℤ) : ZMod (nn (hS S) S.mT S.k (j + 1)))

private theorem parent_rep (S : SeqDom) {j : ℕ} (hj : j < S.k) (x : Level[S,j])
    {ν : Fin 4} {v : ℤ} (hv : (v : ZMod (nn (hS S) S.mT S.k j)) = x ν) :
    parent S j x ν = ((Kz (hS S) v : ℤ) : ZMod (nn (hS S) S.mT S.k (j + 1))) := by
  let n := nn (hS S) S.mT S.k j
  let n' := nn (hS S) S.mT S.k (j + 1)
  have hv' : (((x ν).val : ℤ) : ZMod n) = x ν := by simp
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 (hv.trans hv'.symm)
  have en : n = (2 * hS S + 1) * n' := nn_succ (hS S) S.mT S.k j hj
  have e : ((x ν).val : ℤ) = v + ((2 * hS S + 1 : ℕ) : ℤ) * (n' * q) := by
    rw [en] at hq
    push_cast at hq ⊢
    linarith only [hq]
  simp only [parent]
  rw [e, Kz_add_mul]
  push_cast
  simp [n']

/-- The finer site lies in the ordinary block of its coarser centre. -/
theorem parent_offset (S : SeqDom) {j : ℕ} (hj : j < S.k) (x : Level[S,j]) :
    ∃ d : Fin 4 → ℤ, InM (hS S) d ∧
      x = ofs (up (hS S) S.mT S.k j (parent S j x)) d := by
  let h := hS S
  let v : Fin 4 → ℤ := fun ν => (x ν).val
  let d : Fin 4 → ℤ := fun ν => v ν - ((2 * h + 1 : ℕ) : ℤ) * Kz h (v ν)
  have hd : InM h d := by
    intro ν
    have H := Kz_spec (h := h) (v ν)
    rw [abs_le] at H
    exact H
  refine ⟨d, hd, ?_⟩
  unfold parent
  rw [up_intCast _ _ _ _ hj]
  funext ν
  simp only [ofs, Pi.add_apply, d, v, h]
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

/-- The parent of the positive neighbouring site is either the same site
or the next parent site in the same direction. -/
theorem parent_neighbour (S : SeqDom) {j : ℕ} (hj : j < S.k) (x : Level[S,j]) (ν : Fin 4) :
    parent S j (x + unit _ ν) = parent S j x ∨
      parent S j (x + unit _ ν) = parent S j x + unit _ ν := by
  let h := hS S
  let v : ℤ := (x ν).val
  have hv : (v : ZMod (nn h S.mT S.k j)) = x ν := by simp [v]
  have hv' : ((v + 1 : ℤ) : ZMod (nn h S.mT S.k j)) = (x + unit _ ν : Level[S,j]) ν := by
    simp only [Int.cast_add, Int.cast_one, hv, Pi.add_apply, unit, Pi.single_eq_same]
  have hOther (σ : Fin 4) (hσ : σ ≠ ν) :
      parent S j (x + unit _ ν) σ = parent S j x σ := by
    have hvσ : (((x σ).val : ℤ) : ZMod (nn h S.mT S.k j)) = (x + unit _ ν : Level[S,j]) σ := by
      simp [unit, Pi.single_eq_of_ne hσ]
    exact parent_rep S hj _ hvσ
  have hUp := Kz_close (h := h) v 1 (by simp)
  have hMono : Kz h v ≤ Kz h (v + 1) := by
    apply Int.ediv_le_ediv (by positivity)
    omega
  rw [abs_le] at hUp
  have he : Kz h (v + 1) = Kz h v ∨ Kz h (v + 1) = Kz h v + 1 := by omega
  rcases he with h₀ | h₁
  · left
    funext σ
    by_cases hσ : σ = ν
    · subst σ
      rw [parent_rep S hj _ hv', parent_rep S hj _ hv, h₀]
    · exact hOther σ hσ
  · right
    funext σ
    by_cases hσ : σ = ν
    · subst σ
      rw [parent_rep S hj _ hv']
      have h₁' : Kz (hS S) (v + 1) = Kz (hS S) v + 1 := h₁
      simp only [Pi.add_apply, parent_rep S hj _ hv, h₁', Int.cast_add, Int.cast_one, unit,
        Pi.single_eq_same]
    · rw [hOther σ hσ]
      simp [unit, Pi.single_eq_of_ne hσ]

/-- The physical finer site and its parent belong to the same coarse cell. -/
theorem parent_cell (S : SeqDom) {j : ℕ} (hj : j < S.k) (x : Level[S,j]) :
    levelPoint S j x ∈ Δ S.L S.k S.mT (j + 1) (levelPoint S (j + 1) (parent S j x)) := by
  obtain ⟨d, hd, hx⟩ := parent_offset S hj x
  have H := child_mem_parent_cell S hj (parent S j x) d hd
  rwa [← hx] at H

/-- Belonging to the next domain is constant on every child block. -/
theorem parent_mem_Ω_iff (S : SeqDom) {j : ℕ} (hj : j < S.k) (x : Level[S,j]) :
    levelPoint S (j + 1) (parent S j x) ∈ S.Ω (j + 1) ↔ levelPoint S j x ∈ S.Ω (j + 1) := by
  let x' := levelPoint S j x
  let y := levelPoint S (j + 1) (parent S j x)
  have hj' := Nat.succ_le_of_lt hj
  have hy := levelPoint_mem_lattice S hj' (parent S j x)
  have hCell := parent_cell S hj x
  constructor
  · intro hΩ
    rw [S.Ω_eq_cells hj']
    exact Set.mem_iUnion₂.2 ⟨y, ⟨hy, hΩ⟩, hCell⟩
  · intro hΩ
    rw [S.Ω_eq_cells hj'] at hΩ
    obtain ⟨y', ⟨hy'T, hy'Ω⟩, hy'Cell⟩ := Set.mem_iUnion₂.1 hΩ
    have hxT := SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hj.le x)
    obtain ⟨_, _, hUniq⟩ := S.unique_cell hj' hxT
    have he := (hUniq y' ⟨hy'T, hy'Cell⟩).trans (hUniq y ⟨hy, hCell⟩).symm
    change y ∈ S.Ω (j + 1)
    rwa [← he]

/-- Coordinates obtained by repeatedly taking the parent of the first end. -/
def chainSite (S : SeqDom) (n : ℕ) (x : Level[S,n]) : ∀ r, Level[S,n + r]
  | 0 => x
  | r + 1 => parent S (n + r) (chainSite S n x r)

/-- A chain continues while both ends belong to the next domain and have
distinct parents. -/
def Continues (S : SeqDom) (j : ℕ) (x : Level[S,j]) (ν : Fin 4) : Prop :=
  levelPoint S j x ∈ S.Ω (j + 1) ∧
  levelPoint S j (x + unit _ ν) ∈ S.Ω (j + 1) ∧
  parent S j (x + unit _ ν) ≠ parent S j x

/-- In a continuing step the positive parent bond lies inside the next domain. -/
theorem parent_bond_interior (S : SeqDom) {j : ℕ} (hj : j < S.k) (x : Level[S,j])
    (ν : Fin 4) (hx : Continues S j x ν) :
    levelPoint S (j + 1) (parent S j x) ∈ S.Ω (j + 1) ∧
    levelPoint S (j + 1) (parent S j x + unit _ ν) ∈ S.Ω (j + 1) := by
  have he := (parent_neighbour S hj x ν).resolve_left hx.2.2
  exact ⟨(parent_mem_Ω_iff S hj x).2 hx.1,
    he ▸ (parent_mem_Ω_iff S hj (x + unit _ ν)).2 hx.2.1⟩

/-- The first stopping level exists. Every step before it uses an interior
positive parent bond. -/
theorem exists_parent_chain_stop (S : SeqDom) {n : ℕ} (hn : n ≤ S.k)
    (x : Level[S,n]) (ν : Fin 4) :
    ∃ r ≤ S.k - n,
      ¬ Continues S (n + r) (chainSite S n x r) ν ∧
      ∀ l < r, Continues S (n + l) (chainSite S n x l) ν := by
  classical
  let p := fun r => ¬ Continues S (n + r) (chainSite S n x r) ν
  have hk : p (S.k - n) := by
    intro H
    have hLeft := H.1
    rw [S.Ω_top _ (by omega)] at hLeft
    exact hLeft
  have h : ∃ r, p r := ⟨S.k - n, hk⟩
  have hr : Nat.find h ≤ S.k - n := Nat.find_min' h hk
  refine ⟨Nat.find h, hr, Nat.find_spec h, ?_⟩
  intro l hl
  by_contra hFail
  have hBad : p l := hFail
  have := Nat.find_min' h hBad
  omega

/-- All origins above the first bond of a continuing chain lie in their
corresponding domains. -/
theorem parent_chain_origins_interior (S : SeqDom) {n r : ℕ} (hr : n + r ≤ S.k)
    (x : Level[S,n]) (ν : Fin 4) (hSteps : ∀ l < r, Continues S (n + l) (chainSite S n x l) ν)
    {i : ℕ} (hi₀ : 0 < i) (hi : i ≤ r) :
    levelPoint S (n + i) (chainSite S n x i) ∈ S.Ω (n + i) ∧
    levelPoint S (n + i) (chainSite S n x i + unit _ ν) ∈ S.Ω (n + i) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi₀)
  have hl : l < r := by omega
  exact parent_bond_interior S (by omega) (chainSite S n x l) ν (hSteps l hl)

/-- The distance from the first end of a bond to the first end at the
stopping scale. At each step the finer site is within half a parent spacing. -/
theorem parent_chain_origin_distance (S : SeqDom) {n r : ℕ} (hr : n + r ≤ S.k)
    (x : Level[S,n]) {i : ℕ} (hi : i ≤ r) :
    dist (levelPoint S (n + i) (chainSite S n x i))
        (levelPoint S (n + r) (chainSite S n x r)) ≤
      sp S.L S.k (n + r) - sp S.L S.k (n + i) := by
  let X := fun i => levelPoint S (n + i) (chainSite S n x i)
  change dist (X i) (X r) ≤ _
  refine Nat.decreasingInduction'
    (motive := fun l => dist (X l) (X r) ≤ sp S.L S.k (n + r) - sp S.L S.k (n + l))
    ?_ hi (by simp)
  intro l hl _ ih
  have hCell := parent_cell S (j := n + l) (by omega) (chainSite S n x l)
  have hOne : dist (X l) (X (l + 1)) ≤ sp S.L S.k (n + l + 1) / 2 := by
    change dist (levelPoint S (n + l) (chainSite S n x l))
      (levelPoint S (n + l + 1) (parent S (n + l) (chainSite S n x l))) ≤ _
    simpa only [Δ, mem_cell, dist_eq_norm] using hCell
  have hA := Lattices.sp_pos (k := S.k) S.Lpos (n + l)
  have hL : (2 : ℝ) ≤ S.L := by exact_mod_cast (show 2 ≤ S.L by have := S.three_le_L; omega)
  have hSpacing : sp S.L S.k (n + l) ≤ sp S.L S.k (n + l + 1) / 2 := by
    have he : sp S.L S.k (n + l + 1) = (S.L : ℝ) * sp S.L S.k (n + l) := by
      simp only [sp, pow_succ]; ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hL hA.le]
  simp only [← Nat.add_assoc] at ih
  exact (dist_triangle (X l) (X (l + 1)) (X r)).trans
    ((add_le_add hOne ih).trans (by linarith only [hSpacing]))

/-- The numerical downward induction on a parent chain, using the scaled
one-step estimate and a terminal straddling or one-block bound. -/
theorem retained_parent_chain_bound (r : ℕ) (δ : ℕ → ℝ) {L Cax α₀ α₁ cax : ℝ}
    (hL : 3 ≤ L) (hC : 0 ≤ Cax) (hα₀ : 0 ≤ α₀)
    (hTop : δ r ≤ (1 + 48 * Real.pi * L) * α₁ + 2 * L ^ 2 * Cax * α₀)
    (hSmall : 2 * L ^ 2 * α₀ + ((1 + 48 * Real.pi * L) * α₁ + 5 * L ^ 2 * Cax * α₀) ≤ cax)
    (hStep : ∀ l < r,
      let a := 2 * L ^ 2 * α₀ * (L ^ 2)⁻¹ ^ (r - 1 - l)
      a + δ (l + 1) ≤ cax → δ l ≤ Cax * a + δ (l + 1)) :
    ∀ l ≤ r, δ l ≤ (1 + 48 * Real.pi * L) * α₁ + 5 * L ^ 2 * Cax * α₀ := by
  let a := fun l => 2 * L ^ 2 * α₀ * (L ^ 2)⁻¹ ^ (r - 1 - l)
  have ha : ∀ l, 0 ≤ a l := fun l => by dsimp [a]; positivity
  have hK₀ : 0 ≤ (L ^ 2)⁻¹ := by positivity
  have hK₁ : (L ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hMax (l : ℕ) : a l ≤ 2 * L ^ 2 * α₀ :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hK₀ hK₁)
  have hBudget (l : ℕ) : ∑ t ∈ Finset.Ico l r, a t ≤ 3 * L ^ 2 * α₀ :=
    InteriorAverages.geom_alpha hL hα₀ r l
  have H := InteriorAverages.downward r δ a hC ha hMax (fun l _ => hBudget l) hTop
    (by rw [add_assoc, InteriorAverages.alpha_prime]; exact hSmall) hStep
  intro l hl
  refine (H l hl).trans ?_
  rw [← InteriorAverages.alpha_prime]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hBudget l) hC)

end CoreLean.RetainedInteriorParentChain
