module

public import CoreLean.WilsonLoop.Core.SupportReach
public import CoreLean.WilsonLoop.Core.BoundarySupport

@[expose] public section

/-!
# The support of a new boundary term contains the supports of the old terms which it reads

Core, `def:other-terms`(ii), `lem:support-reach`, and the proof of `thm:step-density`. A new boundary term with the domain `X` at scale `n + 1` has the width `0` and the range
`⌊R_{n+1}/8⌋ + 1`. An old term at scale `j ≤ n` with a width `w ≤ 3` and a range `k ≤ ⌊R_j/8⌋ + 4` whose set `X₀^{∼w}` lies in `X` has its support in the support of the new term, also with
the blocks of the old sequence which meet it: `(⌊R_j/8⌋ + 4)Ma_j + a_n ≤ (⌊R_{n+1}/8⌋ + 1)Ma_{n+1}` for `L ≥ 33` and `M ≥ 8`, because `R_ja_j ≤ R_{n+1}a_{n+1}`.

* `Label.mem_boundarySupport_of_old`.
-/

open Finset

namespace CoreLean.WilsonLoop

open Cubes Blocks CubeGrid

variable {C : CubeSystem}

namespace Label

/-- **A site of the support of an old term with `X₀^{∼w} ⊂ X`** lies in `X₀^{∼w}`, or the sites within the distance `a_n` of it lie in one of the sets in which the new boundary term reads the
boundary field: the layers about the region of the large fields, and the first layer of cubes of `π_{n+1}` about a relic region. -/
theorem exists_reach_of_old {n m m' : ℕ} {ℓ : Label C m} {ℓ' : Label C m'} (hn : n + 1 ≤ C.k) (hnm : n + 1 ≤ m') (hL : 33 ≤ C.L) (hM : 8 ≤ C.M) (hr : ℓ.relics ⊆ ℓ'.relics)
    {j : ℕ} (hjn : j ≤ n) {hj : j ≤ C.k} (hZ : ℓ.Z j ⊆ ℓ'.Z (n + 1)) {w k : ℕ} (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4) {X₀ : Finset (C.pi j hj).Idx} {X : Finset (C.pi (n + 1) hn).Idx}
    (hX : ∀ u ∈ (C.pi j hj).unionSites (enlargeIter w X₀), ∀ v, (C.pi n (Nat.le_of_succ_le hn)).cubeOf v = (C.pi n (Nat.le_of_succ_le hn)).cubeOf u → v ∈ (C.pi (n + 1) hn).unionSites X)
    {y : Site C.size} (hy : y ∈ ℓ.boundarySupport j hj w k X₀) :
    y ∈ (C.pi j hj).unionSites (enlargeIter w X₀) ∨ ∃ A ∈ ℓ'.boundaryFieldReach (n + 1) hn 0 (C.R (n + 1) / 8 + 1) X, ∀ x, dinf x y ≤ C.L ^ n → x ∈ A := by
  have hL0 := C.L_pos
  have h0 : enlargeIter 0 X = X := Cubes.enlargeIter_zero X
  -- the units
  have hpow : C.M * C.L ^ j ≤ C.M * C.L ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL0 hjn)
  have hsucc : 33 * (C.M * C.L ^ n) ≤ C.M * C.L ^ (n + 1) := by
    calc 33 * (C.M * C.L ^ n) ≤ C.L * (C.M * C.L ^ n) := Nat.mul_le_mul_right _ hL
      _ = C.M * C.L ^ (n + 1) := by ring
  have h8 : 8 * C.L ^ n ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _ hM
  have hR : C.R j * (C.M * C.L ^ j) ≤ C.R (n + 1) * (C.M * C.L ^ (n + 1)) := by
    have h1 := C.M_mul_R_mul_pow_le (hjn.trans (Nat.le_succ n)) hn
    calc C.R j * (C.M * C.L ^ j) = C.M * C.R j * C.L ^ j := by ring
      _ ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := h1
      _ = C.R (n + 1) * (C.M * C.L ^ (n + 1)) := by ring
  have hreach : k * (C.M * C.L ^ j) + C.L ^ n ≤ (C.R (n + 1) / 8 + 1) * (C.M * C.L ^ (n + 1)) := by
    have h1 : 8 * k ≤ C.R j + 32 := by omega
    have h2 : 8 * (k * (C.M * C.L ^ j)) ≤ C.R j * (C.M * C.L ^ j) + 32 * (C.M * C.L ^ j) := by
      rw [← mul_assoc, ← add_mul]
      exact Nat.mul_le_mul_right _ h1
    have h3 : C.R (n + 1) + 1 ≤ 8 * (C.R (n + 1) / 8 + 1) := by omega
    have h4 : C.R (n + 1) * (C.M * C.L ^ (n + 1)) + C.M * C.L ^ (n + 1) ≤ 8 * ((C.R (n + 1) / 8 + 1) * (C.M * C.L ^ (n + 1))) := by
      calc C.R (n + 1) * (C.M * C.L ^ (n + 1)) + C.M * C.L ^ (n + 1) = (C.R (n + 1) + 1) * (C.M * C.L ^ (n + 1)) := by ring
        _ ≤ 8 * (C.R (n + 1) / 8 + 1) * (C.M * C.L ^ (n + 1)) := Nat.mul_le_mul_right _ h3
        _ = 8 * ((C.R (n + 1) / 8 + 1) * (C.M * C.L ^ (n + 1))) := by ring
    omega
  rcases ℓ.mem_boundarySupport.1 hy with h1 | h1 | ⟨r, h1, h2⟩
  · exact Or.inl h1
  · -- the layers about the region of the large fields
    refine Or.inr ⟨_, mem_insert_of_mem (mem_insert_self _ _), fun x hxy => ?_⟩
    rw [h0]
    obtain ⟨c, hcm, hcy⟩ := mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 h1)
    obtain ⟨hcY, hcZ⟩ := mem_inter.1 hcm
    obtain ⟨d, hd, hdc⟩ := mem_enlargeIter.1 hcZ
    obtain ⟨u, hu, hyu⟩ := (C.pi j hj).exists_cubeOf_eq_dinf_le hcy.symm
    obtain ⟨z, hz, huz⟩ := (C.pi j hj).exists_cubeOf_eq_dinf_le (x := u) (hu ▸ hdc.symm)
    rw [C.pi_side] at hyu huz
    have huX : u ∈ (C.pi (n + 1) hn).unionSites X := hX u (CubeGrid.mem_unionSites.2 (hu ▸ hcY)) u rfl
    have hzZ : z ∈ ℓ'.Z (n + 1) := hZ (ℓ.mem_largeCubes.1 hd (CubeGrid.mem_sites.2 hz))
    have hzc : (C.pi (n + 1) hn).cubeOf z ∈ ℓ'.largeCubes (n + 1) hn := by
      refine ℓ'.mem_largeCubes.2 fun v hv => mem_compl.2 fun hvΛ => mem_compl.1 hzZ (ℓ'.isUnion_Λ (n + 1) hnm v hvΛ (CubeGrid.mem_sites.2 ?_))
      exact (CubeGrid.mem_sites.1 hv).symm
    refine CubeGrid.mem_unionSites.2 (mem_enlargeIter.2 ⟨(C.pi (n + 1) hn).cubeOf u, mem_inter.2 ⟨CubeGrid.mem_unionSites.1 huX, mem_enlargeIter.2 ⟨_, hzc, ?_⟩⟩, ?_⟩)
    · refine CubeGrid.near_of_dinf_le ?_
      rw [dinf_comm, C.pi_side]
      omega
    · refine CubeGrid.near_of_dinf_le ?_
      rw [dinf_comm, C.pi_side]
      have := dinf_triangle x y u
      omega
  · -- the relic regions
    obtain ⟨hr1, hr2, hr3⟩ := ℓ.mem_nearRelics.1 h1
    refine Or.inr ⟨_, mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (ℓ'.mem_nearRelics.2 ⟨hr hr1, hr2.trans (hjn.trans (Nat.le_succ n)), fun hd =>
      hr3 (hd.mono le_rfl (fun u hu => by rw [h0]; exact hX u hu u rfl) Subset.rfl)⟩))), fun x hxy => ?_⟩
    obtain ⟨⟨v, hv, hyv⟩, -⟩ := ℓ.exists_dinf_le_of_mem_relicLayers hw hr1 hr2 h2
    refine CubeGrid.mem_unionSites.2 (mem_enlarge.2 ⟨(C.pi (n + 1) hn).cubeOf v, CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨v, hv, rfl⟩, CubeGrid.near_of_dinf_le ?_⟩)
    rw [dinf_comm, C.pi_side]
    have h3 := dinf_triangle x y v
    have h4 : (w + 4) * (C.M * C.L ^ j) ≤ 7 * (C.M * C.L ^ j) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **The support of a new boundary term contains the supports of the old terms with `X₀^{∼w} ⊂ X`**, with the sites within the distance `a_n` in the same cubes of `π_n`. -/
theorem mem_boundarySupport_of_old {n m m' : ℕ} {ℓ : Label C m} {ℓ' : Label C m'} (hn : n + 1 ≤ C.k) (hnm : n + 1 ≤ m') (hL : 33 ≤ C.L) (hM : 8 ≤ C.M) (hr : ℓ.relics ⊆ ℓ'.relics)
    {j : ℕ} (hjn : j ≤ n) {hj : j ≤ C.k} (hZ : ℓ.Z j ⊆ ℓ'.Z (n + 1)) {w k : ℕ} (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4) {X₀ : Finset (C.pi j hj).Idx} {X : Finset (C.pi (n + 1) hn).Idx}
    (hX : ∀ u ∈ (C.pi j hj).unionSites (enlargeIter w X₀), ∀ v, (C.pi n (Nat.le_of_succ_le hn)).cubeOf v = (C.pi n (Nat.le_of_succ_le hn)).cubeOf u → v ∈ (C.pi (n + 1) hn).unionSites X)
    {x y : Site C.size} (hy : y ∈ ℓ.boundarySupport j hj w k X₀) (hc : (C.pi n (Nat.le_of_succ_le hn)).cubeOf x = (C.pi n (Nat.le_of_succ_le hn)).cubeOf y) (hxy : dinf x y ≤ C.L ^ n) :
    x ∈ ℓ'.boundarySupport (n + 1) hn 0 (C.R (n + 1) / 8 + 1) X := by
  rcases exists_reach_of_old hn hnm hL hM hr hjn hZ hw hk hX hy with h1 | ⟨A, hA, h1⟩
  · exact ℓ'.mem_boundarySupport.2 (Or.inl (by rw [Cubes.enlargeIter_zero]; exact hX y h1 x hc))
  · exact ℓ'.subset_boundarySupport_of_mem_boundaryFieldReach hA (h1 x hxy)

/-- **Two sites of the support of an old term within the distance `a_n`** lie in one of the sets in which the new boundary term reads the boundary field: the bonds of the old boundary fields which
an old term reads are read by the new term. -/
theorem exists_reach_of_old_pair {n m m' : ℕ} {ℓ : Label C m} {ℓ' : Label C m'} (hn : n + 1 ≤ C.k) (hnm : n + 1 ≤ m') (hL : 33 ≤ C.L) (hM : 8 ≤ C.M) (hr : ℓ.relics ⊆ ℓ'.relics)
    {j : ℕ} (hjn : j ≤ n) {hj : j ≤ C.k} (hZ : ℓ.Z j ⊆ ℓ'.Z (n + 1)) {w k : ℕ} (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4) {X₀ : Finset (C.pi j hj).Idx} {X : Finset (C.pi (n + 1) hn).Idx}
    (hX : ∀ u ∈ (C.pi j hj).unionSites (enlargeIter w X₀), ∀ v, (C.pi n (Nat.le_of_succ_le hn)).cubeOf v = (C.pi n (Nat.le_of_succ_le hn)).cubeOf u → v ∈ (C.pi (n + 1) hn).unionSites X)
    {x y : Site C.size} (hx : x ∈ ℓ.boundarySupport j hj w k X₀) (hy : y ∈ ℓ.boundarySupport j hj w k X₀) (hxy : dinf x y ≤ C.L ^ n) :
    ∃ A ∈ ℓ'.boundaryFieldReach (n + 1) hn 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ y ∈ A := by
  have h0 : dinf y y ≤ C.L ^ n := (dinf_self y).trans_le (Nat.zero_le _)
  have h0' : dinf x x ≤ C.L ^ n := (dinf_self x).trans_le (Nat.zero_le _)
  rcases exists_reach_of_old hn hnm hL hM hr hjn hZ hw hk hX hy with h1 | ⟨A, hA, h1⟩
  · rcases exists_reach_of_old hn hnm hL hM hr hjn hZ hw hk hX hx with h2 | ⟨A, hA, h2⟩
    · refine ⟨_, mem_insert_self _ _, ?_, ?_⟩ <;> rw [Cubes.enlargeIter_zero]
      exacts [hX x h2 x rfl, hX y h1 y rfl]
    · exact ⟨A, hA, h2 x h0', h2 y (by rw [dinf_comm]; exact hxy)⟩
  · exact ⟨A, hA, h1 x hxy, h1 y h0⟩

end Label

end CoreLean.WilsonLoop

end
