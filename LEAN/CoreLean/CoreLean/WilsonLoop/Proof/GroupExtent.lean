module

public import CoreLean.WilsonLoop.Proof.RootedSums
public import CoreLean.WilsonLoop.Proof.TermConstituents

/-!
# The extent of a connected group — [WL] `lem:group-covering`(iv)

## Main statements

* `IsStepLoops.exists_mem_bondCubes_of_mem_traversalFill` proves that filling gaps
  in one traversal adds no cubes ([WL] `lem:group-covering`(iii)).
* `IsStepLoops.dinf_le_of_mem_traversalSites` bounds the diameter of one traversal.
* `InsertionGroup.reachIndex_le_of_diameter`, `InsertionGroup.comparisonRadius_le_of_diameter`
  and `InsertionGroup.extentRadius_le_of_diameter` use the diameter of the fine sites.
* `InsertionGroup.reachIndex_le_div_add_one` and `InsertionGroup.extent_le_of_isTouchConn`
  bound the comparison radii and the extent in terms of the number of cubes of the domain.

## Implementation notes

Each traversal of an interval has a fine site in the domain. Thus in fine units the
diameter bound `N * side` of `lem:coarse-cubes` suffices for the first reach. The comparison
ball adds at most three increments and changing the centre costs at most one traversal
in addition to the diameter. Keeping the diameter in fine bonds also applies to the
regular groups of Supplement `prop:operation-groups`(iv), independently of the cube count.

## References

[WL] `def:dressed-loop`(ii), `lem:coarse-cubes`, `lem:group-covering`(iv).
-/

@[expose] public section

open Finset CoreLean.Blocks

namespace CoreLean.WilsonLoop

variable {n m s M : ℕ} [NeZero n] [NeZero m] {κ : Type*}
  {γ : κ → List (Bond n)} {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}

/-- The traversal length of the grid of step `j` ([WL] `def:groups-of-step`). -/
theorem CubeSystem.pi_side_div_M {C : CubeSystem} {j : ℕ} (hj : j ≤ C.k) :
    (C.pi j hj).side / C.M = C.L ^ j := by
  rw [C.pi_side, CubeSystem.M, Nat.mul_div_cancel_left _ (pow_pos C.L_pos _)]

/-- Sharing a cube or wall implies contact ([WL] `lem:group-covering`(ii)). -/
theorem Cubes.touch_of_eq_or_adj {x y : Fin 4 → ZMod n}
    (h : x = y ∨ (wallGraph (ZMod n)).Adj x y) : Cubes.Touch x y :=
  h.elim (fun e ↦ by rw [e]; exact Cubes.near_refl _ _) Cubes.touch_of_adj

/-- **The end cubes of a bond lie in the enlargement of every set of cubes which contains one of
them**: they are equal or share a wall ([WL] `lem:group-covering`(i)). -/
theorem CubeGrid.bondCubes_subset_enlarge (g : CubeGrid n) {b : Bond n} {Δ : g.Idx}
    {X : Finset g.Idx} (hb : Δ ∈ g.bondCubes b) (hX : Δ ∈ X) :
    g.bondCubes b ⊆ Cubes.enlarge X := fun _ hΔ' ↦
  Cubes.mem_enlarge.2 ⟨Δ, hX, Cubes.touch_of_eq_or_adj
    (or_iff_not_imp_left.2 (g.isClique_bondCubes b hb hΔ'))⟩

private theorem blockIdx_between {d i : ℕ} (hd : d ≤ s) (hi : i ≤ d) (x : ZMod n)
    (h : s * m = n) : blockIdx s m (x + (i : ZMod n)) = blockIdx s m x ∨
      blockIdx s m (x + (i : ZMod n)) = blockIdx s m (x + (d : ZMod n)) := by
  have hs := Nat.pos_of_mul_pos_right (h.symm ▸ NeZero.pos n : 0 < s * m)
  suffices ∀ a : ℕ, (a + i) / s = a / s ∨ (a + i) / s = (a + d) / s by
    have hcast (k : ℕ) : blockIdx s m (x + (k : ZMod n)) =
        (((x.val + (s - 1) / 2 + k) / s : ℕ) : ZMod m) := by
      rw [add_right_comm, ← blockIdx_natCast h, Nat.cast_add, ZMod.natCast_zmod_val]
    have h0 := hcast 0
    simp only [Nat.cast_zero, add_zero] at h0
    rw [hcast i, hcast d, h0]
    exact (this _).imp (congrArg Nat.cast) (congrArg Nat.cast)
  intro a
  have h₁ := Nat.div_le_div_right (c := s) (Nat.le_add_right a i)
  have h₂ := Nat.div_le_div_right (c := s) (Nat.add_le_add_left hi a)
  have h₃ := Nat.div_le_div_right (c := s) (Nat.add_le_add_left hd a)
  rw [Nat.add_div_right _ hs] at h₃
  omega

open Loop in
private theorem Loop.cubeOf_siteAt_between (D : Loop n) (g : CubeGrid n) {u v j : ℕ}
    (hc : ∀ i, u < i → i < v → ¬D.IsCornerAt i) (hd : v - u ≤ g.side)
    (hu : u ≤ j) (hv : j ≤ v) :
    g.cubeOf (D.siteAt j) = g.cubeOf (D.siteAt u) ∨
    g.cubeOf (D.siteAt j) = g.cubeOf (D.siteAt v) := by
  let μ := (D.orientAt u).1
  have lift (i) (hi : u ≤ i) (hi' : i ≤ v)
      (he : g.cubeOf (D.siteAt j) μ = g.cubeOf (D.siteAt i) μ) :
      g.cubeOf (D.siteAt j) = g.cubeOf (D.siteAt i) := by
    funext ν
    by_cases h : ν = μ
    · exact h.symm ▸ he
    simp [CubeGrid.cubeOf, D.siteAt_eq_add_of_forall_not_isCornerAt hc hu hv,
      D.siteAt_eq_add_of_forall_not_isCornerAt hc hi hi', orientVec_apply_ne _ h]
  have huv := hu.trans hv
  apply Or.imp (lift u le_rfl huv) (lift v huv le_rfl)
  have hj := D.siteAt_eq_add_of_forall_not_isCornerAt hc hu hv μ
  have hend := D.siteAt_eq_add_of_forall_not_isCornerAt hc huv le_rfl μ
  rcases orientVec_apply_self (D.orientAt u) with ho | ho
  · simp only [μ, ho, Int.cast_one, mul_one] at hj hend
    simpa only [CubeGrid.cubeOf, μ, hj, hend] using
      blockIdx_between hd (Nat.sub_le_sub_right hv u) (D.siteAt u μ) g.side_mul_num
  · simp only [μ, ho, Int.cast_neg, Int.cast_one, mul_neg_one] at hj hend
    have he : D.siteAt j μ = D.siteAt v μ + ((v - j : ℕ) : ZMod n) := by
      rw [hj, hend, Nat.cast_sub hv, Nat.cast_sub hu, Nat.cast_sub huv]
      abel
    have he' : D.siteAt v μ + ((v - u : ℕ) : ZMod n) = D.siteAt u μ := by rw [hend]; abel
    simpa only [CubeGrid.cubeOf, he, he'] using
      (blockIdx_between hd (Nat.sub_le_sub_left hu v) (D.siteAt v μ) g.side_mul_num).symm

/-- A straight traversal no longer than the cube side meets only its endpoint cubes
between two given bonds ([WL] `lem:group-covering`(iii)). -/
theorem IsStepLoops.bondCubes_subset_of_between (hγ : IsStepLoops γ s m h ℓ Λ a)
    (g : CubeGrid n) (hs : s ≤ g.side) {c : κ} {u p v : Fin (γ c).length}
    (hu : u.val / s = p.val / s) (hv : v.val / s = p.val / s) (hup : u ≤ p) (hpv : p ≤ v) :
    g.bondCubes ((γ c).get p) ⊆ g.bondCubes ((γ c).get u) ∪ g.bondCubes ((γ c).get v) := by
  subst h
  have hs0 := Nat.pos_of_mul_pos_right (NeZero.pos (s * m))
  revert u p v
  rw [hγ.eq_bonds_refine hs0 c]
  intro u p v hu hv hup hpv Δ hΔ
  let D := (ℓ c).refine s hs0
  have hlow := Nat.div_mul_le_self u.val s
  have hhigh := Nat.lt_div_mul_add (a := v.val) hs0
  rw [hv, ← hu] at hhigh
  have hc : ∀ i, u.val < i → i < v.val + 1 → ¬D.IsCornerAt i := by
    intro i hi hi' hcorner
    obtain ⟨j, rfl⟩ := (ℓ c).dvd_of_isCornerAt_refine s hs0 hcorner
    rw [mul_comm s j] at hi hi'
    have hj : u.val / s < j := (Nat.div_lt_iff_lt_mul hs0).2 hi
    have := Nat.mul_le_mul_right s hj
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨j, hj, hj', rfl⟩ := D.exists_cubeOf_siteAt_eq_of_mem_bondCubes g p.isLt hΔ
  have hb (x : Fin D.bonds.length) : g.bondCubes (D.bonds.get x) =
      {g.cubeOf (D.siteAt x), g.cubeOf (D.siteAt (x.val + 1))} := by
    rw [List.get_eq_getElem, D.getElem_congr x.isLt (Nat.mod_eq_of_lt x.isLt).symm,
      D.bondCubes_getElem_mod]
  rw [mem_union, hb, hb]
  rcases D.cubeOf_siteAt_between g hc (by omega) ((Fin.le_def.1 hup).trans hj)
    (by omega) with e | e
  · exact Or.inl (mem_insert.2 (.inl e))
  · exact Or.inr (mem_insert_of_mem (mem_singleton.2 e))

/-- The cube of a fine bond added in the final filling already meets one of the
original bonds of its traversal ([WL] `lem:group-covering`(iii)). -/
theorem IsStepLoops.exists_mem_bondCubes_of_mem_traversalFill {C : CubeSystem} {κ : Type*}
    {γ : κ → List (Bond C.size)} {k : ℕ} {hk' : k + 1 ≤ C.k} {Λ : ℝ} {m : ℕ} [NeZero m]
    {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)
    {S : Set (Σ c, Fin (γ c).length)} {p}
    (hp : p ∈ traversalFill (γ := γ) (C.L ^ (k + 1)) S)
    {Δ} (hΔ : Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ p.1).get p.2)) :
    ∃ q ∈ S, Δ ∈ (C.pi (k + 1) hk').bondCubes ((γ q.1).get q.2) := by
  rcases p with ⟨c, p⟩
  obtain ⟨⟨i, u⟩, hu, ⟨j, v⟩, hv, eu, ev, hup, hpv⟩ := Set.mem_blockFill.1 hp
  obtain rfl : i = c := congrArg Prod.fst eu
  obtain rfl : j = i := congrArg Prod.fst ev
  have hs : C.L ^ (k + 1) ≤ (C.pi (k + 1) hk').side := by
    rw [C.pi_side]
    exact Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  rcases mem_union.1 (hγ.bondCubes_subset_of_between _ hs (u := u) (p := p) (v := v)
    (congrArg Prod.snd eu) (congrArg Prod.snd ev) hup hpv hΔ) with h | h
  · exact ⟨_, hu, h⟩
  · exact ⟨_, hv, h⟩

/-- A traversal of `s` fine bonds has diameter at most `s` ([WL] `lem:group-covering`(iv)). -/
theorem IsStepLoops.dinf_le_of_mem_traversalSites [Finite κ] (hγ : IsStepLoops γ s m h ℓ Λ a)
    {t : κ × ℕ} {x y : Site n} (hx : x ∈ traversalSites γ s t)
    (hy : y ∈ traversalSites γ s t) : dinf x y ≤ s := by
  classical
  let _ := Fintype.ofFinite κ
  subst h
  have hs : 0 < s := Nat.pos_of_mul_pos_right (NeZero.pos (s * m))
  have key (z : Site (s * m)) (hz : z ∈ traversalSites γ s t) :=
    (hγ.exists_siteAt_mem_of_mem_traversalsMeetingSites hs
      (mem_traversalsMeetingSites_of_mem_traversalSites hz (mem_singleton_self z))).2
  obtain ⟨i, hi, hi', hix⟩ := key x hx
  obtain ⟨j, hj, hj', hjy⟩ := key y hy
  rw [← mem_singleton.1 hix, ← mem_singleton.1 hjy]
  rcases le_total i j with hij | hji
  · exact (Loop.dinf_siteAt_le _ hij).trans (by omega)
  · rw [dinf_comm]
    exact (Loop.dinf_siteAt_le _ hji).trans (by omega)

namespace InsertionGroup

variable [DecidableEq κ] {g : CubeGrid n} {W : InsertionGroup g γ} {t : κ × ℕ}

omit [NeZero n] in
/-- A traversal counted by a group has a site in its domain ([WL] `lem:group-covering`(iv)). -/
theorem exists_site_mem_domain (ht : t ∈ W.traversals M) :
    ∃ x ∈ traversalSites γ (g.side / M) t, g.cubeOf x ∈ W.domain := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
  exact ⟨((γ p.1).get p.2).site, mem_biUnion.2 ⟨p.2, by simp, by simp⟩,
    W.bondCubes_subset_domain hp (CubeGrid.cubeOf_site_mem_bondCubes _)⟩

variable {D : ℕ}

/-- The first reach of a traversal from a fine-site diameter bound. In the proof of
[WL] `lem:group-covering`(iv), count whole cube sides before rounding to a positive index. -/
theorem reachIndex_le_of_diameter (hg : g.side = M * s)
    (hD : dinfDiam (g.unionSites W.domain) ≤ D) (ht : t ∈ W.traversals M) :
    W.reachIndex M (boxConstant * M) t ≤ D / g.side / boxConstant + 1 := by
  obtain ⟨x, hx, hxd⟩ := exists_site_mem_domain ht
  refine Nat.sInf_le ⟨Nat.le_add_left _ _, fun y hy ↦ mem_siteNbhd.2 ⟨x, hx, ?_⟩⟩
  refine ((dinf_le_dinfDiam hy (CubeGrid.mem_unionSites.2 hxd)).trans hD).trans ?_
  have hside : M * (g.side / M) = g.side := Nat.mul_div_cancel' ⟨s, hg⟩
  rw [mul_right_comm boxConstant M, mul_assoc _ M, hside]
  have hB : 0 < boxConstant := by norm_num [boxConstant]
  have hlt := (Nat.div_lt_iff_lt_mul g.side_pos).1 (Nat.lt_mul_div_succ (D / g.side) hB)
  exact hlt.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))

/-- The radius of each comparison region in fine bonds ([WL] `lem:group-covering`(iv)).
Only the three box increments are added to the diameter. -/
theorem comparisonRadius_le_of_diameter (hg : g.side = M * s)
    (hD : dinfDiam (g.unionSites W.domain) ≤ D) (ht : t ∈ W.traversals M) :
    boxConstant * M * (W.reachIndex M (boxConstant * M) t + 2) * (g.side / M) ≤
      D + 3 * boxConstant * g.side := by
  have hside : M * (g.side / M) = g.side := Nat.mul_div_cancel' ⟨s, hg⟩
  rw [mul_right_comm boxConstant M, mul_assoc _ M, hside]
  calc _
      ≤ boxConstant * (D / g.side / boxConstant + 1 + 2) * g.side := by
        gcongr
        exact reachIndex_le_of_diameter hg hD ht
    _ = boxConstant * (D / g.side / boxConstant) * g.side + 3 * boxConstant * g.side := by
        ring
    _ ≤ _ := Nat.add_le_add_right
        ((Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)).trans (Nat.div_mul_le_self _ _)) _

/-- The extent radius in fine bonds from the diameter of the whole domain
([WL] `lem:group-covering`(iv), Supplement `prop:operation-groups`(iv)). Changing traversals
costs at most a traversal length and one further diameter. -/
theorem extentRadius_le_of_diameter [Finite κ] (hg : g.side = M * s)
    (hγ : IsStepLoops γ s m h ℓ Λ a) (hD : dinfDiam (g.unionSites W.domain) ≤ D) :
    W.extentRadius M (boxConstant * M) ≤ 2 * D + (3 * boxConstant + 1) * g.side := by
  have hM : 0 < M := Nat.pos_of_mul_pos_right (hg ▸ g.side_pos : 0 < M * s)
  have hd : g.side / M = s := by rw [hg, Nat.mul_div_cancel_left _ hM]
  have hl : s ≤ g.side := by rw [hg]; exact Nat.le_mul_of_pos_left _ hM
  refine Nat.sInf_le fun t ht z hz ↦ ?_
  obtain ⟨x, hx, hxd⟩ := exists_site_mem_domain ht
  refine mem_siteNbhd.2 ⟨x, hx, ?_⟩
  have hdist := fun y hy ↦ dinfDiam_le_iff.1 hD y hy x (CubeGrid.mem_unionSites.2 hxd)
  rcases mem_union.1 hz with hz | hz
  · exact (hdist z hz).trans (by omega)
  obtain ⟨u, hu, hzu⟩ := mem_biUnion.1 hz
  obtain ⟨v, hv, hzv⟩ := mem_siteNbhd.1 hzu
  obtain ⟨y, hy, hyd⟩ := exists_site_mem_domain hu
  rw [hd] at hv hy
  have hvy := hγ.dinf_le_of_mem_traversalSites hv hy
  have hyx := hdist y (CubeGrid.mem_unionSites.2 hyd)
  have hzv' := hzv.trans (comparisonRadius_le_of_diameter hg hD hu)
  rw [add_mul, one_mul]
  exact (dinf_triangle z y x).trans
    ((Nat.add_le_add_right (dinf_triangle z v y) _).trans (by omega))

/-- The least reach index from the number of cubes in a connected domain
([WL] `lem:group-covering`(iv)). -/
theorem reachIndex_le_div_add_one (hg : g.side = M * s) (hW : Cubes.IsTouchConn W.domain)
    (ht : t ∈ W.traversals M) :
    W.reachIndex M (boxConstant * M) t ≤ #W.domain / boxConstant + 1 := by
  simpa only [Nat.mul_div_cancel _ g.side_pos] using
    reachIndex_le_of_diameter hg hW.dinfDiam_unionSites_le ht

/-- **[WL] `lem:group-covering`(iv), extent**, for any insertion group with a connected
domain, on the loops of a step. -/
theorem extent_le_of_isTouchConn [Finite κ] (hg : g.side = M * s)
    (hγ : IsStepLoops γ s m h ℓ Λ a) (hW : Cubes.IsTouchConn W.domain) :
    W.extent M (boxConstant * M) ≤ 2 * (#W.domain : ℝ) + 3 * boxConstant + 1 := by
  have hb := extentRadius_le_of_diameter hg hγ hW.dinfDiam_unionSites_le
  rw [← mul_assoc, ← add_mul, ← add_assoc] at hb
  have hside : M * (g.side / M) = g.side := Nat.mul_div_cancel' ⟨s, hg⟩
  rw [extent, hside, div_le_iff₀ (by exact_mod_cast g.side_pos : (0 : ℝ) < g.side)]
  exact_mod_cast hb

end InsertionGroup

end CoreLean.WilsonLoop
