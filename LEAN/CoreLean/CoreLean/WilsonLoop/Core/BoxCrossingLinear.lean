module

public import CoreLean.WilsonLoop.Core.BoxCrossingTorus
public import CoreLean.WilsonLoop.Core.Circulation

/-!
# Functions on the bonds of a shell and on the bonds which enter the next box, on the torus

The linear form of `Core/BoxCrossingTorus.lean` (Core, `lem:box-tree-values`(ii)): a function on the bonds with values in a normed space which vanishes on the trees is
bounded, on the bonds between `P \ P'` and the outermost layer of `P'`, by the curvatures of the two shells and by the distance `κ` of its values in the outermost
layer from the sums along the straight paths of the finer lattice. For the linear part of the average `M` in the place of these values, `κ²` is a number depending on
`L` times the curvature of the finer shell.

* `LatticePath.exists_finset_plq_sum_le`: the plaquettes of a shell in the coordinates of `ℤ⁴`, and their curvature.
* `LatticePath.IsNestedBox.sq_norm_le`: the bonds which enter `P'`.
* `LatticePath.sq_norm_le_of_eq_zero_on_shellTree`: the bonds of `P \ P'`.

## Implementation notes

The printed statement has the straight averages `a_l Q_l(1) A` of a one-form `A` in the place of the function on the outermost layer. These differ from the linear part of
`M` by the block means of the transports at the two ends of a bond, which no plaquette bounds, and with them the statement fails for `A = D λ`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.LatticePath

variable {E : Type*} [NormedAddCommGroup E]

/-- The sum along a path of a function which vanishes on its bonds. -/
theorem pathSum_walk_eq_zero {β : Fin 4 × Pt → E} {x : Pt} {l : List Step} (h : ∀ b ∈ bonds x l, β b = 0) : pathSum β (walk x l) = 0 := by
  have h1 : FreeGroup.lift (fun b => Multiplicative.ofAdd (β b)) (walk x l) = FreeGroup.lift (fun _ => (1 : Multiplicative E)) (walk x l) :=
    lift_walk_congr fun b hb => by rw [h b hb]; rfl
  have h2 : (FreeGroup.lift fun _ : Fin 4 × Pt => (1 : Multiplicative E)) = 1 := by ext; simp
  rw [pathSum, h1, h2]; rfl

section Torus

variable {m : ℕ} [NeZero m]

/-- The sum along `k` increasing steps. -/
theorem pathSum_walk_replicate (γ : Fin 4 × Site m → E) (x₀ : Site m) (p : Pt) (μ : Fin 4) (k : ℕ) :
    pathSum (fun b => γ (b.1, proj x₀ b.2)) (walk p (List.replicate k (μ, true))) = ∑ i ∈ range k, γ (μ, proj x₀ p + i • unit m μ) := by
  induction k generalizing p with
  | zero => simp [walk, pathSum]
  | succ k ih =>
    rw [List.replicate_succ, walk, pathSum_mul, show stepBd p (μ, true) = bd μ p from rfl, pathSum_bd, show stepTo p (μ, true) = p + e μ from rfl, ih,
      sum_range_succ', zero_smul, add_zero, add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [proj_add_e, succ_nsmul', ← add_assoc]

/-- **The plaquettes of a shell in coordinates** and the squares of the curvature on them: every plaquette of the shell is counted with its two orders of directions. -/
theorem exists_finset_plq_sum_le {x₀ : Site m} {Sh : Pt → Prop} {W : Finset (Site m)}
    (hsub : ∀ q : Plq, q.In Sh → plaqCorners (proj x₀ q.2) q.1.1 q.1.2 ⊆ W) (hcoord : ∀ z, Sh z → coord x₀ (proj x₀ z) = z) (A : Fin 4 × Site m → E) :
    ∃ P : Finset Plq, (∀ q : Plq, q.In Sh → q ∈ P) ∧
      ∑ q ∈ P, ‖dPlq (fun b => A (b.1, proj x₀ b.2)) q‖ ^ 2 ≤ 2 * curvatureEnergyOn A (plaquettesIn W) := by
  classical
  let T : Finset (Site m × Fin 4 × Fin 4) := univ.filter fun p => plaqCorners p.1 p.2.1 p.2.2 ⊆ W
  let f : Site m × Fin 4 × Fin 4 → Plq := fun p => ((p.2.1, p.2.2), coord x₀ p.1)
  let g : Site m × Fin 4 × Fin 4 → ℝ := fun p => ‖bondCurvature A p.2.1 p.2.2 p.1‖ ^ 2
  have hf : Function.Injective f := fun p p' h => by
    have h1 : p.1 = p'.1 := by rw [← proj_coord x₀ p.1, ← proj_coord x₀ p'.1]; exact congrArg (fun q : Plq => proj x₀ q.2) h
    have h2 : (p.2.1, p.2.2) = (p'.2.1, p'.2.2) := congrArg (fun q : Plq => q.1) h
    exact Prod.ext h1 h2
  refine ⟨T.image f, fun q hq => mem_image.2 ⟨(proj x₀ q.2, q.1.1, q.1.2), mem_filter.2 ⟨mem_univ _, hsub q hq⟩, ?_⟩, ?_⟩
  · exact Prod.ext rfl (hcoord q.2 hq.1)
  · rw [sum_image fun p _ p' _ h => hf h]
    have h1 : ∀ p, ‖dPlq (fun b => A (b.1, proj x₀ b.2)) (f p)‖ ^ 2 = g p := fun p => by
      simp only [dPlq, f, g, proj_add_e, proj_coord, bondCurvature]
      congr 2
      change _ = (A (p.2.2, p.1 + unit m p.2.1) - A (p.2.2, p.1)) - (A (p.2.1, p.1 + unit m p.2.2) - A (p.2.1, p.1))
      abel
    rw [sum_congr rfl fun p _ => h1 p]
    -- the two orders of the directions
    let sw : Site m × Fin 4 × Fin 4 → Site m × Fin 4 × Fin 4 := fun p => (p.1, p.2.2, p.2.1)
    have hsw : ∀ p, g (sw p) = g p := fun p => by simp only [g, sw, bondCurvature_swap A p.2.2 p.2.1, norm_neg]
    have hcor : ∀ p : Site m × Fin 4 × Fin 4, plaqCorners p.1 p.2.2 p.2.1 = plaqCorners p.1 p.2.1 p.2.2 := fun p => by
      ext z
      simp only [plaqCorners, mem_insert, mem_singleton, add_right_comm p.1 (unit m p.2.2) (unit m p.2.1)]
      tauto
    have h2 : T ⊆ plaquettesIn W ∪ (plaquettesIn W).image sw ∪ univ.filter fun p => p.2.1 = p.2.2 := fun p hp => by
      have hp2 := (mem_filter.1 hp).2
      rcases lt_trichotomy p.2.1 p.2.2 with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_plaquettesIn.2 ⟨h, hp2⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨sw p, mem_plaquettesIn.2 ⟨h, (hcor p).trans_subset hp2⟩, rfl⟩))
    have h3 : ∑ p ∈ univ.filter (fun p : Site m × Fin 4 × Fin 4 => p.2.1 = p.2.2), g p = 0 := sum_eq_zero fun p hp => by
      simp only [g, (mem_filter.1 hp).2, bondCurvature_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have h4 : ∑ p ∈ (plaquettesIn W).image sw, g p = ∑ p ∈ plaquettesIn W, g p := by
      rw [sum_image fun p _ p' _ h => by
        have h5 := congrArg sw h
        exact h5]
      exact sum_congr rfl fun p _ => hsw p
    have g0 : ∀ p, 0 ≤ g p := fun p => sq_nonneg _
    have hun : ∀ s t : Finset (Site m × Fin 4 × Fin 4), ∑ p ∈ s ∪ t, g p ≤ ∑ p ∈ s, g p + ∑ p ∈ t, g p := fun s t => by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun p _ => g0 p)
    calc ∑ p ∈ T, g p ≤ ∑ p ∈ plaquettesIn W ∪ (plaquettesIn W).image sw ∪ univ.filter fun p => p.2.1 = p.2.2, g p :=
          sum_le_sum_of_subset_of_nonneg h2 fun p _ _ => g0 p
      _ ≤ ∑ p ∈ plaquettesIn W ∪ (plaquettesIn W).image sw, g p + ∑ p ∈ univ.filter (fun p : Site m × Fin 4 × Fin 4 => p.2.1 = p.2.2), g p :=
          hun _ _
      _ ≤ ∑ p ∈ plaquettesIn W, g p + ∑ p ∈ (plaquettesIn W).image sw, g p := by rw [h3, add_zero]; exact hun _ _
      _ = 2 * curvatureEnergyOn A (plaquettesIn W) := by rw [h4, two_mul]; rfl

/-- **A function on the bonds of a shell** (Core, `lem:box-tree-values`(ii), the first case): if it vanishes on the tree of `(P, P')`, its square on a bond with both
ends in `P \ P'` is at most `30K²` times the curvature of the shell. -/
theorem sq_norm_le_of_eq_zero_on_shellTree {x₀ : Site m} {ℓv r s : Fin 4 → ℕ} (hr : ∀ μ, 0 < r μ) (hs : ∀ μ, 0 < s μ) (hrs : ∀ μ, r μ + s μ < ℓv μ)
    (hℓ : ∀ μ, ℓv μ < m) {K : ℕ} (hK : ∀ μ, ℓv μ ≤ K) {β : Fin 4 × Site m → E}
    (hT : ∀ b ∈ shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r) s), β b = 0) {μ : Fin 4} {y : Site m} (hy : y ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s)
    (hy' : y + unit m μ ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s) :
    ‖β (μ, y)‖ ^ 2 ≤ 30 * K ^ 2 * curvatureEnergyOn β (plaquettesIn (Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s)) := by
  obtain ⟨P, hP, hPs⟩ := exists_finset_plq_sum_le (x₀ := x₀) (Sh := (shellBoxes ℓv r s hr hs hrs).Shell) (W := Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s)
    (fun q hq z hz => by
      simp only [plaqCorners, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact proj_mem hℓ hq.1
      · exact proj_add_e x₀ q.2 _ ▸ proj_mem hℓ hq.2.1
      · exact proj_add_e x₀ q.2 _ ▸ proj_mem hℓ hq.2.2.1
      · rw [← proj_add_e, ← proj_add_e]; exact proj_mem hℓ hq.2.2.2) (fun z hz => funext fun ν => val_proj_sub hℓ hz ν) β
  have key := sq_norm_step_le (B := shellBoxes ℓv r s hr hs hrs) (K := K) (fun ν => by change (ℓv ν : ℤ) - 1 - 0 < K; have := hK ν; omega)
    (β := fun b => β (b.1, proj x₀ b.2)) (fun x hx => pathSum_walk_eq_zero fun b hb => hT _ (mem_shellTree_of_mem_bonds hℓ hx hb)) hP
    (x := coord x₀ y) (s := (μ, true)) (shell_coord hℓ hy) (by
      change (shellBoxes ℓv r s hr hs hrs).Shell (coord x₀ y + e μ)
      rw [← coord_add_unit hℓ (mem_sdiff.1 hy).1 μ]; exact shell_coord hℓ hy')
  rw [show stepBd (coord x₀ y) (μ, true) = bd μ (coord x₀ y) from rfl, pathSum_bd, proj_coord] at key
  refine key.trans ?_
  calc 15 * (K : ℝ) ^ 2 * _ ≤ 15 * K ^ 2 * (2 * curvatureEnergyOn β (plaquettesIn (Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s))) :=
        mul_le_mul_of_nonneg_left hPs (by positivity)
    _ = _ := by ring

end Torus

/-- **A function on the bonds which enter the next box** (Core, `lem:box-tree-values`(ii), the second case). The function `β` on the bonds of `T^{(n+1)}` vanishes on the
tree of `(P, P')` and on the bond of the direction `0` to the first corner of `P'`, the function `γ` on the bonds of `T^{(n)}` on the tree of the next pair of boxes,
and on the bonds of the outermost layer of `P'` the value of `β` is within `κ` of the sum of `γ` over the `L` bonds of the straight path between the centres. -/
theorem IsNestedBox.sq_norm_le {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k} {x₀ : Site (S.cellNum (n + 1))} {ℓv r s : Fin 4 → ℕ} {z₀ : Site (S.cellNum n)}
    {rf sf : Fin 4 → ℕ} (H : IsNestedBox S n hn x₀ ℓv r s z₀ rf sf) {K : ℕ} (hK : ∀ μ, ℓv μ ≤ K) (hKF : ∀ μ, S.L * s μ ≤ K)
    {β : Fin 4 × Site (S.cellNum (n + 1)) → E} {γ : Fin 4 × Site (S.cellNum n) → E}
    (hT : ∀ b ∈ shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r) s), β b = 0) (he : ∀ b ∈ axialRoot (Cubes.box (pt x₀ r) s), β b = 0)
    (hTF : ∀ b ∈ shellTree (Cubes.box z₀ fun μ => S.L * s μ) (Cubes.box (pt z₀ rf) sf), γ b = 0) {κ : ℝ} (h0κ : 0 ≤ κ)
    (hκ : ∀ μ y, y ∈ boxSurface (pt x₀ r) s → y + unit _ μ ∈ boxSurface (pt x₀ r) s →
      ‖β (μ, y) - ∑ i ∈ range S.L, γ (μ, S.centreChild n hn y + i • unit _ μ)‖ ≤ κ)
    {μ : Fin 4} {y : Site (S.cellNum (n + 1))}
    (hy : (y ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s ∧ y + unit _ μ ∈ boxSurface (pt x₀ r) s) ∨
      (y ∈ boxSurface (pt x₀ r) s ∧ y + unit _ μ ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s)) :
    ‖β (μ, y)‖ ^ 2 ≤ K ^ 2 * (3360 * curvatureEnergyOn β (plaquettesIn (Cubes.box x₀ ℓv \ Cubes.box (pt x₀ (r + 1)) (s - 2))) +
      1800 * curvatureEnergyOn γ (plaquettesIn (Cubes.box z₀ (fun μ => S.L * s μ) \ Cubes.box (pt z₀ rf) sf)) + 75 * κ ^ 2) := by
  have hcoord : ∀ z, (H.boxes.shrink H.corner_lt).Shell z → coord x₀ (proj x₀ z) = z := fun z hz => funext fun ν => by
    have h1 : (0 : ℤ) ≤ z ν := (hz.1 ν).1
    have h2 : z ν ≤ ℓv ν - 1 := (hz.1 ν).2
    have h3 := H.short ν
    rw [coord, proj, add_sub_cancel_left, ZMod.val_intCast, Int.emod_eq_of_lt h1 (by omega)]
  obtain ⟨P, hP, hPs⟩ := exists_finset_plq_sum_le (fun q hq => H.plaqCorners_subset_of_shrink hq) hcoord β
  obtain ⟨PF, hPF, hPFs⟩ := exists_finset_plq_sum_le (fun q hq => H.plaqCorners_subset_of_fine hq) (fun z hz => funext fun ν => val_proj_sub H.fine_short hz ν) γ
  obtain ⟨x, τ, hx, hx', hst⟩ := H.exists_step hy
  have key := sq_norm_crossing_le H.corner_lt H.isRefinement (K := K) (fun ν => by change (ℓv ν : ℤ) - 1 - 0 < K; have := hK ν; omega)
    (fun ν => by change ((S.L * s ν : ℕ) : ℤ) - 1 - 0 < K; have := hKF ν; omega) (β := fun b => β (b.1, proj x₀ b.2)) (γ := fun b => γ (b.1, proj z₀ b.2))
    (fun x hx => pathSum_walk_eq_zero fun b hb => hT _ (mem_shellTree_of_mem_bonds H.short hx hb)) (he _ H.mem_axialRoot)
    (fun x hx => pathSum_walk_eq_zero fun b hb => hTF _ (mem_shellTree_of_mem_bonds H.fine_short hx hb)) hP hPF h0κ
    (fun μ w h1 h2 => by
      rw [pathSum_walk_replicate, ← H.centreChild_proj w]
      exact hκ μ _ (H.proj_mem_boxSurface h1) (proj_add_e x₀ w μ ▸ H.proj_mem_boxSurface h2)) hx hx'
  have hval : ‖pathSum (fun b => β (b.1, proj x₀ b.2)) (stepBd x (μ, τ))‖ = ‖β (μ, y)‖ := by
    rw [hst]
    cases τ
    · simp only [Bool.false_eq_true, ite_false, pathSum_inv, pathSum_bd, proj_coord, norm_neg]
    · simp only [ite_true, pathSum_bd, proj_coord]
  rw [hval] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith

end CoreLean.WilsonLoop.LatticePath
