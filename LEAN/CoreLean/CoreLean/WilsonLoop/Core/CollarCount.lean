module

public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.WilsonTailFree
public import CoreLean.WilsonLoop.Lattice.SiteBoundary

/-!
# The count of the sites next to the boundary of a component

A sequence localised to a component `X` (Core, `def:minimal-sequence`, `def:label-data`(i)) has next
to the complement of `X` the layer `0`, whatever the label.  Here the sites of this layer are
counted from below: there are at least `(M L^n)³` of them, as on a face of a cube of the grid `π_n`
in `X`.  So the counts of the sites of `X` in the units of their layers, `𝒩ˢ_X` of
`cor:label-data-orders` and `𝒩_𝖻` of `lem:wilson-tail` with these layers, are at least `(M L^n)³`.
As long as `R_n` and the depth `N` stay bounded, this exceeds every `C (L M R_n)⁴ N` with a constant
`C` independent of `n` for large `n`.  The sites outside of `W_h` at a distance of at least
`½ M R_n a_n` from the complement of `X` do have a bound of this kind
(`Label.IsSmallOld.scaledSiteCount_sdiff_oldNbhd_le`).

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.side_pow_three_le_card_boundary`: a union of cubes has at least
  `s³` sites next to its complement, `s` the side of the cubes.
* `CoreLean.WilsonLoop.DomainSeq.sc_localisedSeq_eq_zero`: these sites have the layer `0`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.pow_three_le_scaledSiteCount`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.pow_three_le_wilsonCount`: the lower bounds of `𝒩ˢ_X` and of
  `𝒩_𝖻`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_forall_lt_scaledSiteCount`: no constant `C` with
  `𝒩ˢ_X ≤ C (L M R_n)⁴ N` for all `n`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B2)), `cor:label-data-orders`, `lem:wilson-tail`,
  `def:minimal-sequence`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

/-- **The sites next to the boundary of a union of cubes** (Core, `def:minimal-sequence`): a union
`A` of cubes of the side `s` which is neither empty nor the torus has at least `s³` sites with a
neighbour outside of `A`: a face of one of the cubes. -/
theorem CubeGrid.side_pow_three_le_card_boundary {m : ℕ} [NeZero m] (g : CubeGrid m)
    {A : Finset g.Idx} (hA : (g.unionSites A).Nonempty) (hA' : g.unionSites A ≠ univ) :
    g.side ^ 3 ≤ #{x ∈ g.unionSites A | ∃ μ, x + unit m μ ∉ g.unionSites A} := by
  classical
  obtain ⟨x, μ, hx, hμ⟩ := Site.exists_boundary_bond hA.to_set
    (Set.nonempty_compl.2 fun h ↦ hA' (by exact_mod_cast h))
  rw [mem_coe] at hx hμ
  -- the sites of the cube of `x` with the coordinate `x_μ`
  let F : Finset (Site m) := Fintype.piFinset fun ν ↦
    if ν = μ then {x ν} else univ.filter fun v ↦ blockIdx g.side g.num v = g.cubeOf x ν
  have hF : #F = g.side ^ 3 := by
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ μ)]
    rw [ite_eq_left rfl, card_singleton, one_mul]
    rw [prod_congr rfl fun ν hν ↦ by
      rw [ite_eq_right (ne_of_mem_erase hν), card_filter_blockIdx_eq g.side_mul_num g.odd_side]]
    simp
  rw [← hF]
  refine card_le_card fun y hy ↦ ?_
  have hyμ : y μ = x μ := by simpa using Fintype.mem_piFinset.1 hy μ
  have hyν (ν) (hν : ν ≠ μ) : g.cubeOf y ν = g.cubeOf x ν := by
    have := Fintype.mem_piFinset.1 hy ν
    rw [ite_eq_right hν] at this
    exact (mem_filter.1 this).2
  refine mem_filter.2 ⟨?_, μ, ?_⟩
  · rw [mem_unionSites] at hx ⊢
    convert hx using 1
    funext ν
    obtain rfl | hν := eq_or_ne ν μ
    · rw [cubeOf, cubeOf, hyμ]
    · exact hyν ν hν
  · rw [mem_unionSites] at hμ ⊢
    convert hμ using 2
    funext ν
    obtain rfl | hν := eq_or_ne ν μ
    · rw [cubeOf, cubeOf, Pi.add_apply, Pi.add_apply, hyμ]
    · have := hyν ν hν
      rw [cubeOf, cubeOf] at this ⊢
      rw [Pi.add_apply, Pi.add_apply, show unit m μ ν = 0 by simp [unit, hν], add_zero, add_zero,
        this]

/-- **The layer next to the boundary of a localised sequence** (Core, `def:minimal-sequence`): a
site with a neighbour outside of `X` has the layer `0` of every sequence localised to `X`, as
`Ω_1(X)` has at least the distance `M₁ ≥ 2` from the complement of `X`. -/
theorem DomainSeq.sc_localisedSeq_eq_zero {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) {eMc M₁ : ℕ} (hM₁ : 2 ≤ M₁) {X : Finset (Site S.size)}
    {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {p : ℕ} {hp : p ≤ S.k}
    {x : Site S.size} {μ : Fin 4} (hμ : x + unit _ μ ∉ X) :
    (D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).toDomSeq.sc x = 0 := by
  by_contra h₀
  have h₁ := (mem_inter.1 (((D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).toDomSeq.mem_iff x 1).2
    (Nat.one_le_iff_ne_zero.2 h₀))).2
  rw [minimalSeq_Ω, minimalΩ] at h₁
  split_ifs at h₁
  · rw [minimalDomain] at h₁
    split_ifs at h₁
    · have h₂ := CubeGrid.distGE_deep _ _ _ (mem_compl.2 hμ) x h₁
      have h₃ := dinf_add_unit x μ
      omega
    · exact absurd h₁ (notMem_empty _)
  · exact absurd h₁ (notMem_empty _)

namespace Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The sites next to the boundary of a component count at least `(M L^n)³`** (Core,
`lem:wilson-tail`, `cor:label-data-orders`): the sum of `(a₀/a_{j(x)})⁴` over the sites `x` of a set
`T ⊇ X \ W_h`, for layers `j` which are `0` at the sites of `X` with a neighbour outside of `X`. -/
theorem pow_three_le_sum_spacing (hX : ℓ.IsSmallOld P X) {j : Site C.size → ℕ}
    (hj : ∀ x μ, x + unit _ μ ∉ (C.pi n ℓ.ord_le).unionSites X → j x = 0)
    {T : Finset (Site C.size)}
    (hT : (C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (P.oldOrder n) 0 ⊆ T) :
    ((C.M : ℝ) * C.L ^ n) ^ 3 ≤ ∑ x ∈ T, (C.spacing 0 / C.spacing (j x)) ^ 4 := by
  classical
  have hne : (C.pi n ℓ.ord_le).unionSites X ≠ univ := fun h ↦ by
    obtain ⟨w, hw⟩ := hX.inShortBox.exists_forall_ne 0
    exact hw (fun _ ↦ w) (h ▸ mem_univ _) rfl
  have hcard := (C.pi n ℓ.ord_le).side_pow_three_le_card_boundary
    (CubeGrid.unionSites_nonempty.2 (nonempty_of_mem_largeComponents hX.mem_largeComponents)) hne
  rw [CubeSystem.pi_side] at hcard
  -- the sites next to the boundary are not in `W_h`
  have hsub : {x ∈ (C.pi n ℓ.ord_le).unionSites X |
      ∃ μ, x + unit _ μ ∉ (C.pi n ℓ.ord_le).unionSites X} ⊆ T := fun x hx ↦ by
    obtain ⟨hx, μ, hμ⟩ := mem_filter.1 hx
    refine hT (mem_sdiff.2 ⟨hx, fun h ↦ ?_⟩)
    have hd := distGE_oldNbhd hX.oldOrder_lt 0 10 x h _ (mem_compl.2 fun hy ↦
      hμ (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt le_rfl hy))
    have hs := (C.r (P.oldOrder n + 1) (hX.oldOrder_lt.trans_le ℓ.ord_le)).side_pos
    rw [CubeSystem.r_side] at hs
    have := dinf_self_add_unit x μ
    omega
  calc ((C.M : ℝ) * C.L ^ n) ^ 3
      ≤ ∑ x ∈ (C.pi n ℓ.ord_le).unionSites X with
          ∃ μ, x + unit _ μ ∉ (C.pi n ℓ.ord_le).unionSites X, (1 : ℝ) := by
        rw [sum_const, nsmul_one]
        exact_mod_cast hcard
    _ = ∑ x ∈ (C.pi n ℓ.ord_le).unionSites X with
          ∃ μ, x + unit _ μ ∉ (C.pi n ℓ.ord_le).unionSites X,
          (C.spacing 0 / C.spacing (j x)) ^ 4 := sum_congr rfl fun x hx ↦ by
        obtain ⟨-, μ, hμ⟩ := mem_filter.1 hx
        rw [hj x μ hμ, div_self (C.spacing_pos 0).ne', one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

/-- **The number `𝒩ˢ_X` is at least `(M L^n)³`** (Core, `cor:label-data-orders`,
`prop:wilson-local-complex`, Step B, (B2)): for the sequence of any stage, localised to a small and
old component `X`, and any set of sites which contains `X \ W_h`.  The condition `2 ≤ M₁` holds for
the numbers of `thm:minimiser` (`MinimiserConstants.ten_le_M₁`). -/
theorem pow_three_le_scaledSiteCount (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (hM₁ : 2 ≤ 𝔫.cubeTest.M₁) (m : ℕ) {T : Finset (Site C.size)}
    (hT : (C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (P.oldOrder n) 0 ⊆ T) :
    ((C.M : ℝ) * C.L ^ n) ^ 3 ≤ (hX.stageLocalSeq hL 𝔫 m).scaledSiteCount T := by
  rw [DomainSeq.scaledSiteCount_eq_sum]
  exact hX.pow_three_le_sum_spacing (fun _ _ ↦ DomainSeq.sc_localisedSeq_eq_zero _ hM₁) hT

/-- **`𝒩ˢ_X ≤ C (L M R_n)⁴ N` does not hold with one constant for all orders `n`** (Core,
`prop:wilson-local-complex`, Step B, (B2)): for every `c` and every bound of `M`, `R_n` and the
depth `N` there is an order `n₀`, such that `𝒩ˢ_X > c (L M R_n)⁴ N` for every small and old
component `X` of an order `n ≥ n₀`, for the sequence of any stage localised to `X`.  The number `n₀`
depends on `c` and the three bounds only, not on `L`, the label or the gauge group. -/
theorem exists_forall_lt_scaledSiteCount (c : ℝ) (M₀ R₀ N₀ : ℕ) :
    ∃ n₀ : ℕ, ∀ {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
      (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G), 2 ≤ 𝔫.cubeTest.M₁ →
      C.M ≤ M₀ → C.R n ≤ R₀ → P.depth ≤ N₀ → n₀ ≤ n → ∀ m : ℕ,
      c * (C.L * C.M * C.R n) ^ 4 * P.depth <
        (hX.stageLocalSeq hL 𝔫 m).scaledSiteCount ((C.pi n ℓ.ord_le).unionSites X) := by
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (|c| * M₀ * R₀ ^ 4 * N₀) one_lt_two
  refine ⟨max n₁ 2, ?_⟩
  intro N G C n ℓ P X hX hL 𝔫 hM₁ hM hR hN hn m
  refine lt_of_lt_of_le ?_ (hX.pow_three_le_scaledSiteCount hL 𝔫 hM₁ m sdiff_subset)
  have hL₂ : (2 : ℝ) ≤ C.L := by exact_mod_cast (by omega : 2 ≤ C.L)
  have hM₀ : (0 : ℝ) < C.M := by
    have := (C.pi n ℓ.ord_le).side_pos
    rw [CubeSystem.pi_side] at this
    exact_mod_cast Nat.pos_of_mul_pos_right this
  have hpow : (2 : ℝ) ^ n₁ * (C.L : ℝ) ^ 4 ≤ ((C.L : ℝ) ^ n) ^ 3 := by
    calc (2 : ℝ) ^ n₁ * (C.L : ℝ) ^ 4 ≤ (C.L : ℝ) ^ n₁ * (C.L : ℝ) ^ 4 := by gcongr
      _ ≤ (C.L : ℝ) ^ (n * 3) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by have := le_max_left n₁ 2; omega)
      _ = _ := pow_mul ..
  calc c * (C.L * C.M * C.R n) ^ 4 * P.depth
      ≤ |c| * (C.L * C.M * C.R n) ^ 4 * P.depth := by gcongr; exact le_abs_self c
    _ = (|c| * C.M * C.R n ^ 4 * P.depth) * (C.L ^ 4 * C.M ^ 3) := by ring
    _ ≤ (|c| * M₀ * R₀ ^ 4 * N₀) * (C.L ^ 4 * C.M ^ 3) := by gcongr
    _ < 2 ^ n₁ * (C.L ^ 4 * C.M ^ 3) := by gcongr
    _ = 2 ^ n₁ * C.L ^ 4 * C.M ^ 3 := by ring
    _ ≤ ((C.L : ℝ) ^ n) ^ 3 * C.M ^ 3 := by gcongr
    _ = _ := by ring

/-- **The number `𝒩_𝖻` is at least `(M L^n)³`** (Core, `lem:wilson-tail`), if its layers are those
of the sequence of the label localised to `X`. -/
theorem pow_three_le_wilsonCount (hX : ℓ.IsSmallOld P X) (𝔟 : BoundaryParams C G)
    (hM₁ : 2 ≤ 𝔟.M₁) :
    ((C.M : ℝ) * C.L ^ n) ^ 3 ≤
      ℓ.wilsonCount P X (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc :=
  hX.pow_three_le_sum_spacing (fun _ _ ↦ DomainSeq.sc_localisedSeq_eq_zero _ hM₁)
    (sdiff_subset_sdiff (ℓ.unionSites_subset_componentNbhd X) Subset.rfl)

end Label.IsSmallOld

end CoreLean.WilsonLoop
