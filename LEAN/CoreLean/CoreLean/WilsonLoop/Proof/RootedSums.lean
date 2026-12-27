module

public import CoreLean.WilsonLoop.Proof.CubeSets
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.ENNRealFiberwise

/-!
# The rooted sums of the member vertices

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:count`, "The rooted
sums") bounds the sums of the weights of the vertices at a cube of `π_{k+1}`, which the tree bound
(`lem:tree-bound`, `SimpleGraph.tsum_prod_le_of_rootedSumLE`) turns into the bound on the sum
over the groups of the step `k + 1` (`thm:size-bound`).  This file treats the member vertices: the
groups `W` of the term of `ϱ_k`, with the cube sets `K(W)` of `Proof/CubeSets.lean`.

The class of dressed loops at the step `k` bounds sums over the groups with a traversal of the step
`k` in an interval; the rooted sums are sums over the groups whose cube set contains a cube.  The
passage from traversals to cubes is `prop:rooted-sums`(i): a group at a cube has a traversal near
the cube (`TermGroup.exists_traversal_near_of_mem_cubeSet`), and the weight of the extent pays
for the distance.  The traversals of the step `k` at a distance in `[t M, (t + 1) M)` of a cube are
at most `6 Λ L M (t + 3)⁵` (`IsStepLoops.card_traversalsMeetingSites_le` of
`Proof/StepLoops.lean`), and the sum over these shells is the constant `K_box`.

## Main definitions

* `DressedLoopForm.groupsAt`: the groups of the term with a traversal of the step `k` in an
  interval, of every species.
* `DressedLoopForm.supWeight`, `DressedLoopForm.oldSum`: the weighted supremum
  `e^{θ(W) + λ_c ν σ(W) + ν_e ext(W)} ‖Y_W‖_{(k)}` and `𝖤_k` (`eq:old-sum`).
* `CoreLean.WilsonLoop.rootRate`, `CoreLean.WilsonLoop.boxCount`: the constants `c_r` and
  `K_box` of `eq:count-constants`.
* `CoreLean.WilsonLoop.traversalsNear`, `CoreLean.WilsonLoop.nearShell`: the traversals of the
  step `k` within `(r + 1) M` of a cube of `π_{k+1}`, and the shell of a traversal about the cube.
* `DressedLoopForm.memberWeight`: the weight `w(W) = ‖Y_W‖_{(k)} e^{4 ν s(W)}` of a member vertex
  (`eq:vertex-weights`); its second weight is `b(W) = ν |K(W)|`.

## Main statements

* `CoreLean.WilsonLoop.summable_boxCount`: the series of `K_box` converges.
* `CoreLean.WilsonLoop.rootRate_mul_add_le`: the weights of the size and of the extent pay for the
  distance of a group from a cube.
* `CoreLean.WilsonLoop.IsStepLoops.card_traversalsMeetingSites_siteNbhd_le`: at most
  `6 Λ L M (t + 3)⁵` traversals of the step `k` within `(t + 1) M` of a cube of `π_{k+1}`.
* `CoreLean.WilsonLoop.IsStepLoops.sum_nearShell_le_boxCount`: the traversals near a cube, weighted
  by their shells, sum to at most `K_box`.
* `CoreLean.WilsonLoop.TermGroup.exists_mem_traversalsNear_exp_le`: a group at a cube is charged
  to a traversal near the cube.
* `CoreLean.WilsonLoop.TermGroup.tsum_cubeSet_le`: [WL] `prop:rooted-sums`(i) for any set of groups
  and weights bounded at the traversals.
* `DressedLoopForm.IsDressed.tsum_stepNorm_cubeSet_le`,
  `DressedLoopForm.IsDressed.tsum_productionSize_cubeSet_le`: [WL] `prop:rooted-sums`(i).
* `CoreLean.WilsonLoop.TermGroup.four_mul_cubeSize_add_le`: [WL] `eq:member-share`.
* `DressedLoopForm.IsDressed.tsum_memberWeight_cubeSet_le`: [WL] `prop:rooted-sums`(ii), from (i)
  and `lem:cube-set-sizes`(i).

## Implementation notes

[WL] writes `Λ̄` for the largest chord–arc constant of the loops and `Λ_*` for the bound of the
construction, with `Λ̄ u_⋆ ≥ Λ_*`.  Here the loops are read with the chord–arc bound `Λ` of the
constants of the class (`IsStepLoops … Λ …`), so that `Λ̄ = Λ_* = Λ`, and `u_⋆ = 1` by the
definition of the size (`InsertionGroup.size`); then `c_r = ν / (11664 Λ)` is half the extent rate
`ν_e = ν / (2 C_box Λ)`.

## References

* [WL] `sec:count`, `eq:old-sum`, `eq:count-constants`, `eq:vertex-weights`, `prop:rooted-sums`.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The constants of the count -/

/-- **The rate of the rooted sums** `c_r = ν / (11664 Λ̄ u_⋆)` ([WL] `eq:count-constants`), with
`u_⋆ = 1` and `Λ̄ = Λ`. -/
def rootRate (ν Λ : ℝ) : ℝ := ν / (11664 * Λ)

/-- **The count of the traversals near a cube** ([WL] `eq:count-constants`), with `u_⋆ = 1` and
`Λ̄ = Λ`: `K_box = 6 Λ̄ L M Σ_{t ≥ 0} (t + 3)⁵ e^{-c_r (t - 2Λ̄)_+}`. -/
def boxCount (ν Λ : ℝ) (L M : ℕ) : ℝ :=
  6 * Λ * L * M * ∑' t : ℕ, ((t : ℝ) + 3) ^ 5 * Real.exp (-(rootRate ν Λ * max ((t : ℝ) - 2 * Λ) 0))

/-- `c_r` is half the extent rate `ν_e = ν / (2 C_box Λ)`. -/
theorem two_mul_rootRate (ν Λ : ℝ) : 2 * rootRate ν Λ = extentRate ν Λ := by
  rw [rootRate, extentRate, boxConstant]
  push_cast
  ring

/-- **The series of `K_box` converges**, for `ν > 0` and `Λ > 0`: its terms are at most
`e^{c_r (2Λ + 3)} (t + 3)⁵ e^{-c_r (t + 3)}`. -/
theorem summable_boxCount {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    Summable fun t : ℕ ↦
      ((t : ℝ) + 3) ^ 5 * Real.exp (-(rootRate ν Λ * max ((t : ℝ) - 2 * Λ) 0)) := by
  have hr : 0 < rootRate ν Λ := div_pos hν (by positivity)
  have hs := ((Real.summable_pow_mul_exp_neg_nat_mul 5 hr).comp_injective
    (add_left_injective 3)).mul_right (Real.exp (rootRate ν Λ * (2 * Λ + 3)))
  refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun t ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, mul_assoc, ← Real.exp_add]
  gcongr
  nlinarith [le_max_left ((t : ℝ) - 2 * Λ) 0]

/-- `K_box ≥ 0`, for `Λ ≥ 0`. -/
theorem boxCount_nonneg (ν : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (L M : ℕ) : 0 ≤ boxCount ν Λ L M :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

/-- **The weights of the size and of the extent pay for the distance** ([WL] `prop:rooted-sums`(i),
its proof): if `t ≤ max (e + 1, 2 Λ (σ + 1))`, then `c_r (t - 2 Λ)_+ + (ν/16) σ ≤ λ_c ν σ + ν_e e`,
for `ν > 0`, `Λ ≥ 1/2` and `σ, e ≥ 0`.  In the first case `(t - 2 Λ)_+ ≤ e` and `c_r = ν_e / 2`;
in the second `(t - 2 Λ)_+ ≤ 2 Λ σ` and `2 Λ c_r = ν / 5832`, with `1/16 + 1/5832 ≤ λ_c`. -/
theorem rootRate_mul_add_le {ν Λ σ e t : ℝ} (hν : 0 < ν) (hΛ : 1 ≤ 2 * Λ) (hσ : 0 ≤ σ)
    (he : 0 ≤ e) (ht : t ≤ max (e + 1) (2 * Λ * (σ + 1))) :
    rootRate ν Λ * max (t - 2 * Λ) 0 + ν / 16 * σ ≤
      supSizeRate * ν * σ + extentRate ν Λ * e := by
  have hΛ0 : 0 < Λ := by linarith
  have hr : 0 ≤ rootRate ν Λ := (div_pos hν (by positivity)).le
  have hmax : max (t - 2 * Λ) 0 ≤ e + 2 * Λ * σ := by
    refine max_le ?_ (by positivity)
    rcases le_max_iff.1 ht with h | h <;> nlinarith
  have h2Λ : rootRate ν Λ * (2 * Λ) = ν / 5832 := by
    rw [rootRate]
    field_simp
    ring
  have hext := two_mul_rootRate ν Λ
  have hre : 0 ≤ rootRate ν Λ * e := mul_nonneg hr he
  have hνσ : 0 ≤ ν * σ := mul_nonneg hν.le hσ
  calc rootRate ν Λ * max (t - 2 * Λ) 0 + ν / 16 * σ
      ≤ rootRate ν Λ * (e + 2 * Λ * σ) + ν / 16 * σ := by gcongr
    _ = rootRate ν Λ * e + (1 / 5832 + 1 / 16) * (ν * σ) := by
        rw [mul_add, show rootRate ν Λ * (2 * Λ * σ) = rootRate ν Λ * (2 * Λ) * σ by ring, h2Λ]
        ring
    _ ≤ _ := by
        rw [supSizeRate, ← hext]
        nlinarith

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {d : κ → ℕ} {π : ∀ c, UnitaryRep G (d c)}
  {γ : κ → List (Bond C.size)}

/-! ### The share of a member vertex -/

/-- **[WL] `eq:member-share`**: for a group `W` of the step `k` with a touch-connected domain,
`4 ν s(W) + 2 b(W) ≤ 6 ν s(W) ≤ 1/60 + (ν/32) σ(W)`, with `b(W) = ν |K(W)|`, by
`lem:cube-set-sizes`(i) and the first two conditions of `eq:count-conditions`,
`ν ≤ 1 / (1.2 · 10⁶ Λ̄)` and `L ≥ 6 · 10⁶ Λ̄ u_⋆`. -/
theorem TermGroup.four_mul_cubeSize_add_le [Finite κ] {hk : k ≤ C.k} (W : TermGroup C γ hk)
    (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hX : Cubes.IsTouchConn W.2.domain)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ ≤ C.L) :
    4 * ν * W.cubeSize (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ +
        2 * (ν * #(W.cubeSet (C.pi (k + 1) hk') Λ)) ≤ 1 / 60 + ν / 32 * W.2.size C.M := by
  set g := C.pi (k + 1) hk'
  set σ := W.2.size C.M
  set s := W.cubeSize g (C.L ^ (k + 1)) Λ
  have : Nonempty κ := ⟨W.2.loops_nonempty.choose⟩
  have hΛ0 : (0 : ℝ) < Λ := by linarith [hγ.two_le]
  have hL0 : (0 : ℝ) < C.L := by linarith
  have hs : s ≤ 3000 * Λ + 3 * 10 ^ 4 * Λ * σ / C.L := W.cubeSize_le hk' hγ hX (by linarith)
  have hK : (#(W.cubeSet g Λ) : ℝ) ≤ s := le_add_of_nonneg_right (by positivity)
  have hνΛ : ν * Λ ≤ 1 / (1.2 * 10 ^ 6) := by
    rwa [le_div_iff₀ (by positivity), mul_comm (1.2 * 10 ^ 6 : ℝ), ← mul_assoc,
      ← le_div_iff₀ (by norm_num)] at hν
  have hΛL : Λ / C.L ≤ 1 / (6 * 10 ^ 6) := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]
    linarith
  have hνσ : 0 ≤ ν * σ := mul_nonneg hν0 (by linarith [W.2.one_le_size C.M])
  have h2 : ν * σ * (Λ / C.L) ≤ ν * σ * (1 / (6 * 10 ^ 6)) := mul_le_mul_of_nonneg_left hΛL hνσ
  have h1 : ν * s ≤ 3000 * (ν * Λ) + 3 * 10 ^ 4 * (ν * σ * (Λ / C.L)) :=
    calc ν * s ≤ ν * (3000 * Λ + 3 * 10 ^ 4 * Λ * σ / C.L) := mul_le_mul_of_nonneg_left hs hν0
      _ = _ := by ring
  have hK' : ν * #(W.cubeSet g Λ) ≤ ν * s := mul_le_mul_of_nonneg_left hK hν0
  linarith

/-! ### The traversals near a cube -/

/-- A traversal with a site in a set meets the set. -/
theorem mem_traversalsMeetingSites_of_mem_traversalSites {n : ℕ} [Fintype κ]
    {γ : κ → List (Bond n)} {s : ℕ} {S : Finset (Site n)} {𝔫 : κ × ℕ} {y : Site n}
    (hy : y ∈ traversalSites γ s 𝔫) (hyS : y ∈ S) : 𝔫 ∈ traversalsMeetingSites γ s S := by
  obtain ⟨p, hp, hy⟩ := mem_biUnion.1 hy
  refine mem_image.2 ⟨⟨𝔫.1, p⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
  · rcases mem_insert.1 hy with rfl | hy
    · exact .inl hyS
    · exact .inr (mem_singleton.1 hy ▸ hyS)
  · simp [(mem_filter.1 hp).2]

/-- **The traversals of the step `k` near a cube of `π_{k+1}`** ([WL] `prop:rooted-sums`(i), its
proof): for the loops of the step `k + 1` (`IsStepLoops`, with lengths `L² M`) and `L ≥ 2`, at
most `6 Λ L M (t + 3)⁵` traversals of `L^k` fine bonds meet the sites within
`(t + 1) M L^k - 1` fine bonds of a cube of `π_{k+1}`, those at a distance less than `(t + 1) M`
in the units of the scale `k`.  They meet a set of diameter `(L M + 2 (t + 1) M) L^k`; read at the
step `k` (`IsStepLoops.refine`), the loops are `L³ M` apart, so that at most `(t + 3)⁴` of them
meet it, each in at most `2 Λ (L M + 2 (t + 1) M + 1) ≤ 6 Λ L M (t + 3)` traversals
(`IsStepLoops.card_traversalsMeetingSites_le`). -/
theorem IsStepLoops.card_traversalsMeetingSites_siteNbhd_le [Fintype κ] [Nonempty κ]
    (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hL : 2 ≤ C.L)
    (Δ : (C.pi (k + 1) hk').Idx) (r : ℕ) :
    (#(traversalsMeetingSites γ (C.L ^ k)
        (siteNbhd ((C.pi (k + 1) hk').sites Δ) ((r + 1) * (C.M * C.L ^ k) - 1))) : ℝ) ≤
      6 * Λ * C.L * C.M * ((r : ℝ) + 3) ^ 5 := by
  have : NeZero C.L := ⟨C.L_pos.ne'⟩
  have : NeZero (C.L * m) := ⟨Nat.mul_ne_zero C.L_pos.ne' (NeZero.ne m)⟩
  have hγk := hγ.refine (s := C.L ^ k) (pow_succ C.L k).symm C.L_pos
  have hΛ := hγ.two_le
  have hM1 : 1 ≤ C.M := Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'
  have hLR : (2 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hMR : (1 : ℝ) ≤ C.M := by exact_mod_cast hM1
  have hrR : (0 : ℝ) ≤ r := r.cast_nonneg
  set D : ℝ := C.L * C.M + 2 * (r + 1) * C.M
  -- the diameter of the neighbourhood of the cube
  have hD : ∀ x ∈ siteNbhd ((C.pi (k + 1) hk').sites Δ) ((r + 1) * (C.M * C.L ^ k) - 1),
      ∀ y ∈ siteNbhd ((C.pi (k + 1) hk').sites Δ) ((r + 1) * (C.M * C.L ^ k) - 1),
        (Blocks.dinf x y : ℝ) ≤ D * (C.L ^ k : ℕ) := by
    intro x hx y hy
    obtain ⟨x', hx', hxx'⟩ := mem_siteNbhd.1 hx
    obtain ⟨y', hy', hyy'⟩ := mem_siteNbhd.1 hy
    have h1 := Blocks.dinf_triangle x x' y
    have h2 := Blocks.dinf_triangle x' y' y
    have h3 := CubeGrid.dinf_le_side_sub_one_of_mem_sites hx' hy'
    rw [Blocks.dinf_comm y' y, CubeSystem.pi_side] at *
    have hnat : Blocks.dinf x y ≤ C.M * C.L ^ (k + 1) + 2 * ((r + 1) * (C.M * C.L ^ k)) := by
      omega
    calc (Blocks.dinf x y : ℝ) ≤ ((C.M * C.L ^ (k + 1) + 2 * ((r + 1) * (C.M * C.L ^ k)) : ℕ) :
          ℝ) := by exact_mod_cast hnat
      _ = D * (C.L ^ k : ℕ) := by simp only [D]; push_cast; ring
  have hD0 : 0 ≤ D := by positivity
  have hcard := hγk.card_traversalsMeetingSites_le (by positivity) hD0 hD
  -- `⌊2 D / (L³ M)⌋ ≤ r + 2`
  have ha : (0 : ℝ) < ((C.L * (C.L ^ 2 * C.M) : ℕ) : ℝ) := by
    have := C.L_pos
    positivity
  have hfloor : ((⌊2 * D / ((C.L * (C.L ^ 2 * C.M) : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) + 1 ≤ r + 3 := by
    have : ⌊2 * D / ((C.L * (C.L ^ 2 * C.M) : ℕ) : ℝ)⌋₊ ≤ r + 2 := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ ha]
      push_cast
      have h1 : 4 * (C.L : ℝ) * C.M ≤ C.L * (C.L ^ 2 * C.M) := by
        have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ C.L ^ 2 by nlinarith)
          (by positivity : (0 : ℝ) ≤ C.L * C.M)
        linarith
      have h2 : (r : ℝ) * C.M ≤ r * C.L * C.M := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ C.L by linarith)
          (by positivity : (0 : ℝ) ≤ r * C.M)
        linarith
      have h3 : 2 * (C.L : ℝ) * C.M + 4 * C.M ≤ 8 * C.L * C.M := by nlinarith
      have h4 : ((r : ℝ) + 2) * (4 * C.L * C.M) ≤ (r + 2) * (C.L * (C.L ^ 2 * C.M)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      simp only [D]
      nlinarith
    have : ((⌊2 * D / ((C.L * (C.L ^ 2 * C.M) : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) ≤ r + 2 := by
      exact_mod_cast this
    linarith
  refine hcard.trans ?_
  have h2 : 2 * Λ * (D + 1) ≤ 6 * Λ * C.L * C.M * (r + 3) := by
    have : D + 1 ≤ 3 * C.L * C.M * (r + 3) := by
      have h1 : (1 : ℝ) ≤ C.L * C.M := by nlinarith
      have h2 : 2 * (r : ℝ) * C.M ≤ 3 * r * C.L * C.M := by
        have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 3 * C.L by linarith)
          (by positivity : (0 : ℝ) ≤ r * C.M)
        linarith
      simp only [D]
      nlinarith
    nlinarith
  calc _ ≤ ((r : ℝ) + 3) ^ 4 * (6 * Λ * C.L * C.M * (r + 3)) := by
        gcongr
    _ = _ := by ring

variable (γ) in
/-- **The traversals of the step `k` near a cube** `Δ` of `π_{k+1}` ([WL] `prop:rooted-sums`(i),
its proof): those which meet the sites within `(r + 1) M L^k - 1` fine bonds of `Δ`, the
traversals at a distance less than `(r + 1) M` from `Δ` in the units of the scale `k`.  At
`r = C.size` they are all the traversals near `Δ`. -/
def traversalsNear [Fintype κ] (hk' : k + 1 ≤ C.k) (Δ : (C.pi (k + 1) hk').Idx) (r : ℕ) :
    Finset (κ × ℕ) :=
  traversalsMeetingSites γ (C.L ^ k)
    (siteNbhd ((C.pi (k + 1) hk').sites Δ) ((r + 1) * (C.M * C.L ^ k) - 1))

variable (γ) in
/-- **The shell of a traversal about a cube** `Δ` of `π_{k+1}`: the least `r` at which it is near
`Δ` (`traversalsNear`), so that its distance from `Δ` lies in `[r M, (r + 1) M)` in the units of the
scale `k`. -/
def nearShell [Fintype κ] (hk' : k + 1 ≤ C.k) (Δ : (C.pi (k + 1) hk').Idx) (𝔫 : κ × ℕ) : ℕ :=
  sInf {r | 𝔫 ∈ traversalsNear γ hk' Δ r}

/-- **The shells about a cube sum to `K_box`** ([WL] `prop:rooted-sums`(i), its proof): the
traversals of the step `k` near a cube of `π_{k+1}`, each with the weight `e^{-c_r (t - 2Λ)_+}` of
its shell `t`, sum to at most `K_box`, since the shell `t` holds at most `6 Λ L M (t + 3)⁵` of them
(`IsStepLoops.card_traversalsMeetingSites_siteNbhd_le`). -/
theorem IsStepLoops.sum_nearShell_le_boxCount [Fintype κ] [Nonempty κ] (hk' : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hL : 2 ≤ C.L) {ν : ℝ}
    (hν : 0 < ν) (Δ : (C.pi (k + 1) hk').Idx) (R : ℕ) :
    ∑ 𝔫 ∈ traversalsNear γ hk' Δ R, ENNReal.ofReal (Real.exp
      (-(rootRate ν Λ * max ((nearShell γ hk' Δ 𝔫 : ℝ) - 2 * Λ) 0))) ≤
        ENNReal.ofReal (boxCount ν Λ C.L C.M) := by
  have hΛ := hγ.two_le
  set φ : ℕ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (Real.exp (-(rootRate ν Λ * max ((t : ℝ) - 2 * Λ) 0)))
  refine (sum_comp_le_tsum _ (nearShell γ hk' Δ) φ
    (fun t ↦ #(traversalsNear γ hk' Δ t)) fun t ↦ ?_).trans ?_
  · refine Nat.cast_le.2 (card_le_card fun 𝔫 h𝔫 ↦ ?_)
    obtain ⟨h𝔫R, rfl⟩ := mem_filter.1 h𝔫
    exact Nat.sInf_mem (s := {t | 𝔫 ∈ traversalsNear γ hk' Δ t}) ⟨R, h𝔫R⟩
  have hsum := summable_boxCount hν (by linarith : (0 : ℝ) < Λ)
  rw [boxCount, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun r ↦ ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb := IsStepLoops.card_traversalsMeetingSites_siteNbhd_le hk' hγ hL Δ r
  have he : 0 ≤ Real.exp (-(rootRate ν Λ * max ((r : ℝ) - 2 * Λ) 0)) := (Real.exp_pos _).le
  calc (#(traversalsNear γ hk' Δ r) : ℝ) * Real.exp (-(rootRate ν Λ * max ((r : ℝ) - 2 * Λ) 0))
      ≤ 6 * Λ * C.L * C.M * ((r : ℝ) + 3) ^ 5 *
          Real.exp (-(rootRate ν Λ * max ((r : ℝ) - 2 * Λ) 0)) :=
        mul_le_mul_of_nonneg_right hb he
    _ = _ := by ring

namespace TermGroup

open scoped ENNReal

/-- **A group at a cube is charged to a traversal near the cube** ([WL] `prop:rooted-sums`(i), its
proof): a group `W` of the step `k` at a cube `Δ` of `π_{k+1}`, with a touch-connected domain, has a
traversal `𝔫` of the step `k` in an interval, near `Δ`, such that the weight of its size and its
extent pays for the shell `t` of `𝔫`:
`e^{(ν/16) σ(W)} ≤ e^{-c_r (t - 2 Λ)_+} e^{λ_c ν σ(W) + ν_e ext(W)}`.  The traversal is that of
`exists_traversal_near_of_mem_cubeSet`, within `max(ext(W) M + 1, 2 Λ (σ(W) + 1) M)` of `Δ`, and the
inequality is `rootRate_mul_add_le`. -/
theorem exists_mem_traversalsNear_exp_le [Fintype κ] {hk : k ≤ C.k} (hk' : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hL : 81 * Λ ≤ C.L)
    {ν : ℝ} (hν : 0 < ν) {W : TermGroup C γ hk} (hX : Cubes.IsTouchConn W.2.domain)
    {Δ : (C.pi (k + 1) hk').Idx} (hΔ : Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ) :
    ∃ 𝔫 ∈ traversalsNear γ hk' Δ C.size, 𝔫 ∈ W.2.traversalsAt (C.L ^ k) ∧
      Real.exp (ν / 16 * W.2.size C.M) ≤
        Real.exp (-(rootRate ν Λ * max ((nearShell γ hk' Δ 𝔫 : ℝ) - 2 * Λ) 0)) *
          Real.exp (supSizeRate * ν * W.2.size C.M + extentRate ν Λ * W.extent) := by
  have : Nonempty κ := ⟨W.2.loops_nonempty.choose⟩
  have hΛ := hγ.two_le
  set U := C.M * C.L ^ k
  have hU : 0 < U := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  obtain ⟨𝔫, h𝔫, x, hx, y, hy, hxy⟩ := W.exists_traversal_near_of_mem_cubeSet hk' hγ hX hL hΔ
  set d := Blocks.dinf x y
  have hball : 𝔫 ∈ traversalsNear γ hk' Δ (d / U) := by
    refine mem_traversalsMeetingSites_of_mem_traversalSites hy (mem_siteNbhd.2 ⟨x, hx, ?_⟩)
    have := Nat.lt_mul_div_succ d hU
    rw [Blocks.dinf_comm]
    rw [mul_comm] at this
    change d ≤ (d / U + 1) * U - 1
    omega
  refine ⟨𝔫, traversalsMeetingSites_mono (siteNbhd_mono subset_rfl ?_) hball, h𝔫, ?_⟩
  · have : d / U ≤ C.size := (Nat.div_le_self _ _).trans
      ((Blocks.dinf_le_half x y).trans (Nat.div_le_self _ _))
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) _
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- the shell of `𝔫` is at most `max(ext(W) + 1, 2 Λ (σ(W) + 1))`
  have hσ := W.2.one_le_size C.M
  have hext : 0 ≤ W.extent := InsertionGroup.extent_nonneg _ _ _
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'
  have hUR : (0 : ℝ) < U := by exact_mod_cast hU
  have hshell : ((nearShell γ hk' Δ 𝔫 : ℕ) : ℝ) ≤
      max (W.extent + 1) (2 * Λ * (W.2.size C.M + 1)) := by
    have h1 : ((nearShell γ hk' Δ 𝔫 : ℕ) : ℝ) ≤ ((d / U : ℕ) : ℝ) := by
      exact_mod_cast Nat.sInf_le hball
    refine h1.trans (Nat.cast_div_le.trans ?_)
    rw [div_le_iff₀ hUR]
    refine hxy.trans ?_
    have hmax : max (W.extent * C.M + 1) (2 * Λ * (W.2.size C.M + 1) * C.M) ≤
        C.M * max (W.extent + 1) (2 * Λ * (W.2.size C.M + 1)) := by
      rw [mul_max_of_nonneg _ _ (by positivity)]
      exact max_le_max (by nlinarith) (by linarith)
    calc max (W.extent * C.M + 1) (2 * Λ * (W.2.size C.M + 1) * C.M) * C.L ^ k
        ≤ C.M * max (W.extent + 1) (2 * Λ * (W.2.size C.M + 1)) * C.L ^ k := by gcongr
      _ = _ := by simp only [U]; push_cast; ring
  linarith [rootRate_mul_add_le hν (by linarith) (by linarith) hext hshell]

/-- **[WL] `prop:rooted-sums`(i), from the traversals to the cubes**: for a set `S` of groups of
the step `k` with touch-connected domains, the loops of the step `k + 1` (`IsStepLoops`, with
`L ≥ 81 Λ`), weights `u ≥ 0` and `ν > 0`, if at every traversal `𝔫` of the step `k` the groups of
`S` with `𝔫` in an interval satisfy `Σ_{W ∋ 𝔫} e^{λ_c ν σ(W) + ν_e ext(W)} u(W) ≤ B`, then at every
cube `Δ` of `π_{k+1}` the groups of `S` at `Δ` satisfy `Σ_{W at Δ} e^{(ν/16) σ(W)} u(W) ≤ K_box B`.

A group at `Δ` is charged to a traversal `𝔫` of the step `k` in one of its intervals, near `Δ`,
with the weight `e^{-c_r (t - 2 Λ)_+}` of the shell `t` of `𝔫`
(`exists_mem_traversalsNear_exp_le`), and the sum of these weights is at most `K_box`
(`IsStepLoops.sum_nearShell_le_boxCount`). -/
theorem tsum_cubeSet_le [Finite κ] {hk : k ≤ C.k} (hk' : k + 1 ≤ C.k) {m : ℕ} [NeZero m]
    {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hL : 81 * Λ ≤ C.L)
    {ν : ℝ} (hν : 0 < ν) {S : Set (TermGroup C γ hk)}
    (hS : ∀ W ∈ S, Cubes.IsTouchConn W.2.domain) (u : TermGroup C γ hk → ℝ≥0∞) {B : ℝ≥0∞}
    (hB : ∀ 𝔫 : κ × ℕ, ∑' W, {W | W ∈ S ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (supSizeRate * ν * W.2.size C.M +
        extentRate ν Λ * W.extent)) * u W) W ≤ B)
    (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' W, {W | W ∈ S ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (ν / 16 * W.2.size C.M)) * u W) W ≤
        ENNReal.ofReal (boxCount ν Λ C.L C.M) * B := by
  classical
  have := Fintype.ofFinite κ
  -- without loops there are no groups
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have : IsEmpty (TermGroup C γ hk) := ⟨fun W ↦ hκ.false W.2.loops_nonempty.choose⟩
    simp
  have hL2 : 2 ≤ C.L := by
    have : (2 : ℝ) ≤ C.L := by linarith [hγ.two_le]
    exact_mod_cast this
  set V := traversalsNear γ hk' Δ C.size
  set φ : κ × ℕ → ℝ≥0∞ := fun 𝔫 ↦ ENNReal.ofReal (Real.exp
    (-(rootRate ν Λ * max ((nearShell γ hk' Δ 𝔫 : ℝ) - 2 * Λ) 0)))
  set w : TermGroup C γ hk → ℝ≥0∞ := fun W ↦ ENNReal.ofReal (Real.exp (supSizeRate * ν *
    W.2.size C.M + extentRate ν Λ * W.extent)) * u W
  set A : κ × ℕ → Set (TermGroup C γ hk) := fun 𝔫 ↦
    {W | W ∈ S ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}
  -- each group at `Δ` is charged to a traversal of one of its intervals near `Δ`
  have hpt : ∀ W, {W | W ∈ S ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (ν / 16 * W.2.size C.M)) * u W) W ≤
        ∑ 𝔫 ∈ V, φ 𝔫 * (A 𝔫).indicator w W := by
    intro W
    by_cases hW : W ∈ {W | W ∈ S ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}
    swap
    · rw [Set.indicator_of_notMem hW]
      exact zero_le
    rw [Set.indicator_of_mem hW]
    obtain ⟨𝔫, hV, h𝔫, hle⟩ := exists_mem_traversalsNear_exp_le hk' hγ hL hν (hS W hW.1) hW.2
    refine le_trans ?_ (single_le_sum (f := fun 𝔫 ↦ φ 𝔫 * (A 𝔫).indicator w W)
      (fun _ _ ↦ zero_le) hV)
    rw [Set.indicator_of_mem (show W ∈ A 𝔫 from ⟨hW.1, h𝔫⟩)]
    simp only [φ, w]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _
  calc ∑' W, _ ≤ ∑' W, ∑ 𝔫 ∈ V, φ 𝔫 * (A 𝔫).indicator w W := tsum_le_tsum hpt
    _ = ∑ 𝔫 ∈ V, φ 𝔫 * ∑' W, (A 𝔫).indicator w W := by
        rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑ 𝔫 ∈ V, φ 𝔫 * B := sum_le_sum fun 𝔫 _ ↦ mul_le_mul' le_rfl (hB 𝔫)
    _ = (∑ 𝔫 ∈ V, φ 𝔫) * B := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul' (hγ.sum_nearShell_le_boxCount hk' hL2 hν Δ C.size) le_rfl

end TermGroup

namespace DressedLoopForm

variable (F : DressedLoopForm t γ (d := d))

/-! ### The old sum -/

/-- **The groups of the term at a traversal** `𝔫` of the step `k`: those with `𝔫` in an interval,
of every species ([WL] `eq:old-sum`). -/
def groupsAt (𝔫 : κ × ℕ) : Set (TermGroup C γ t.label.ord_le) :=
  {W | W ∈ F.groups ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}

theorem deviationGroups_subset_groupsAt (𝔫 : κ × ℕ) : F.deviationGroups 𝔫 ⊆ F.groupsAt 𝔫 :=
  fun _ hW ↦ ⟨hW.1.1, hW.2⟩

/-- **The weighted supremum of a group** `e^{θ(W) + λ_c ν σ(W) + ν_e ext(W)} ‖Y_W‖_{(k)}`, the
summand of `eq:sup-clause` and of `eq:old-sum`. -/
def supWeight (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (F.θ W + supSizeRate * c.ν * W.2.size C.M +
    extentRate c.ν Λ * W.extent)) * F.stepNorm W

/-- **The old sum** `𝖤_k = sup_𝔫 Σ_{W ∋ 𝔫} e^{θ(W) + λ_c ν σ(W) + ν_e ext(W)} ‖Y_W‖_{(k)}` ([WL]
`eq:old-sum`): the supremum over the traversals of the step `k` of the sum over all the groups of
the term with the traversal in an interval. -/
def oldSum (c : DressedLoopConstants Λ) : ℝ≥0∞ :=
  ⨆ 𝔫 : κ × ℕ, ∑' W, (F.groupsAt 𝔫).indicator (F.supWeight c) W

theorem tsum_supWeight_le_oldSum (c : DressedLoopConstants Λ) (𝔫 : κ × ℕ) :
    ∑' W, (F.groupsAt 𝔫).indicator (F.supWeight c) W ≤ F.oldSum c :=
  le_iSup (fun 𝔫 ↦ ∑' W, (F.groupsAt 𝔫).indicator (F.supWeight c) W) 𝔫

/-! ### The weights of the member vertices -/

/-- **The weight of a member vertex** `w(W) = act(W) e^{4 ν s(W)}` ([WL] `eq:vertex-weights`),
with the activity `act(W) = ‖Y_W‖_{(k)}` of a member and the number `s(W) = |K(W)| + n(W)/M` of
its cube set on `π_{k+1}` and its traversals of the step `k + 1`.  Its second weight is
`b(W) = ν |K(W)|`. -/
def memberWeight (c : DressedLoopConstants Λ) (hk' : k + 1 ≤ C.k)
    (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (4 * c.ν * W.cubeSize (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ)) *
    F.stepNorm W

/-! ### `prop:rooted-sums`(i)–(ii) -/

namespace IsDressed

variable [Fintype κ] {F} {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ}
  {hG : G.LieInput}

/-- **[WL] `prop:rooted-sums`(i), the old sum**: at a cube `Δ` of `π_{k+1}`,
`Σ_{W at Δ} ‖Y_W‖_{(k)} e^{(ν/16) σ(W)} ≤ K_box 𝖤_k`, the sum over the groups of the term whose
cube set contains `Δ`.  The loops are read at the step `k + 1` (`IsStepLoops`, from
`lem:stopping-index`), with the chord–arc bound `Λ` of the class and `L ≥ 81 Λ`; read at the step
`k`, they are the same loops refined `L` times (`IsStepLoops.refine`).  This is
`TermGroup.tsum_cubeSet_le` with the bound `𝖤_k` of `eq:old-sum` at the traversals, as
`θ(W) ≥ 0`. -/
theorem tsum_stepNorm_cubeSet_le (h : F.IsDressed π c b a hG) (hk' : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hL : 81 * Λ ≤ C.L) (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' W, {W | W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (c.ν / 16 * W.2.size C.M)) * F.stepNorm W) W ≤
        ENNReal.ofReal (boxCount c.ν Λ C.L C.M) * F.oldSum c := by
  refine TermGroup.tsum_cubeSet_le hk' hγ hL c.ν_pos (fun W hW ↦ h.isConnected_domain W hW)
    F.stepNorm (fun 𝔫 ↦ le_trans (tsum_le_tsum fun W ↦ ?_) (F.tsum_supWeight_le_oldSum c 𝔫)) Δ
  by_cases hW : W ∈ F.groupsAt 𝔫
  · have hW' : W ∈ {W | W ∈ F.groups ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)} := hW
    rw [Set.indicator_of_mem hW', Set.indicator_of_mem hW, supWeight]
    gcongr
    linarith [h.θ_nonneg W hW.1]
  · have hW' : W ∉ {W | W ∈ F.groups ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)} := hW
    rw [Set.indicator_of_notMem hW']
    exact zero_le

/-- **[WL] `prop:rooted-sums`(i), the production**: on the term without large-field regions, at a
cube `Δ` of `π_{k+1}`, `Σ_{W at Δ} S_W e^{(ν/16) σ(W)} ≤ 2 K_box C_{S'} ρ_k`, the sum over the
groups made at the step `k` (`eq:production-clause` at the traversals of the step `k`,
`b.productionBound = 2 C_{S'} ρ_k`).  This is `TermGroup.tsum_cubeSet_le` with the bound of
`eq:production-clause` at the traversals, as `θ(W) ≥ 0`, `ℓ_W ≥ 1` and `ν σ(W) ≥ λ_c ν σ(W)`. -/
theorem tsum_productionSize_cubeSet_le (h : F.IsDressed π c b a hG)
    (hZ : t.label.NoLargeFields) (hk' : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hL : 81 * Λ ≤ C.L) (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' W, {W | W ∈ F.groups ∧ (W.1 : ℕ) + 1 = k ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (c.ν / 16 * W.2.size C.M)) * F.productionSize W) W ≤
        ENNReal.ofReal (boxCount c.ν Λ C.L C.M * b.productionBound) := by
  -- without loops there are no groups
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have : IsEmpty (TermGroup C γ t.label.ord_le) :=
      ⟨fun W ↦ hκ.false W.2.loops_nonempty.choose⟩
    simp
  have hset : {W : TermGroup C γ t.label.ord_le | W ∈ F.groups ∧ (W.1 : ℕ) + 1 = k ∧
      Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ} = {W | W ∈ {W : TermGroup C γ t.label.ord_le |
        W ∈ F.groups ∧ (W.1 : ℕ) + 1 = k} ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ} :=
    Set.ext fun _ ↦ and_assoc.symm
  rw [hset, ENNReal.ofReal_mul (boxCount_nonneg _ (by linarith [hγ.two_le]) _ _)]
  refine TermGroup.tsum_cubeSet_le hk' hγ hL c.ν_pos
    (S := {W | W ∈ F.groups ∧ (W.1 : ℕ) + 1 = k}) (fun W hW ↦ h.isConnected_domain W hW.1)
    F.productionSize (fun 𝔫 ↦ le_trans (tsum_le_tsum fun W ↦ ?_)
      (h.tsum_productionWeight_le hZ (.inl 𝔫))) Δ
  by_cases hW : W ∈ {W : TermGroup C γ t.label.ord_le | W ∈ {W : TermGroup C γ t.label.ord_le |
      W ∈ F.groups ∧ (W.1 : ℕ) + 1 = k} ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}
  · obtain ⟨⟨hW1, hW2⟩, hW3⟩ := id hW
    have hW' : W ∈ {W | W ∈ F.groups ∧ W.IsMadeAt (.inl 𝔫)} := ⟨hW1, hW2, hW3⟩
    rw [Set.indicator_of_mem hW, Set.indicator_of_mem hW', productionWeight]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hℓ : (1 : ℝ) ≤ W.2.domain.card := by exact_mod_cast W.2.domain_nonempty.card_pos
    have hθ := h.θ_nonneg W hW1
    have hσ : supSizeRate * c.ν * W.2.size C.M ≤ c.ν * W.2.size C.M := by
      have := c.ν_pos
      have := W.2.one_le_size C.M
      rw [supSizeRate]
      nlinarith
    refine (Real.exp_le_exp.2 ?_).trans (le_mul_of_one_le_right (Real.exp_pos _).le hℓ)
    rw [TermGroup.sizeWeight]
    linarith
  · rw [Set.indicator_of_notMem hW]
    exact zero_le

/-- **The weight of a member vertex at its cubes** ([WL] `prop:rooted-sums`(ii), its proof):
`w(W) e^{2 b(W)} ≤ e^{1/60} e^{(ν/16) σ(W)} ‖Y_W‖_{(k)}`, by `eq:member-share`
(`TermGroup.four_mul_cubeSize_add_le`), under the first two conditions of `eq:count-conditions`. -/
theorem memberWeight_mul_le (h : F.IsDressed π c b a hG) (hk' : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ ≤ C.L) {W} (hW : W ∈ F.groups) :
    F.memberWeight c hk' W *
        ENNReal.ofReal (Real.exp (2 * (c.ν * #(W.cubeSet (C.pi (k + 1) hk') Λ)))) ≤
      ENNReal.ofReal (Real.exp (1 / 60)) *
        (ENNReal.ofReal (Real.exp (c.ν / 16 * W.2.size C.M)) * F.stepNorm W) := by
  have hexp := W.four_mul_cubeSize_add_le hk' hγ (h.isConnected_domain W hW) c.ν_pos.le hν hL
  have hσ : c.ν / 32 * W.2.size C.M ≤ c.ν / 16 * W.2.size C.M := by
    have := c.ν_pos
    have := W.2.one_le_size C.M
    gcongr
    norm_num
  rw [memberWeight, mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
    ← Real.exp_add]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))) _

/-- **[WL] `prop:rooted-sums`(ii)**: the member vertices at a cube `Δ` of `π_{k+1}` satisfy
`Σ_{W at Δ} w(W) e^{2 b(W)} ≤ e^{1/60} K_box 𝖤_k`, under the first two conditions of
`eq:count-conditions`, `ν ≤ 1 / (1.2 · 10⁶ Λ̄)` and `L ≥ 6 · 10⁶ Λ̄ u_⋆`. -/
theorem tsum_memberWeight_cubeSet_le (h : F.IsDressed π c b a hG) (hk' : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ ≤ C.L)
    (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' W, {W | W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
      (fun W ↦ F.memberWeight c hk' W *
        ENNReal.ofReal (Real.exp (2 * (c.ν * #(W.cubeSet (C.pi (k + 1) hk') Λ))))) W ≤
        ENNReal.ofReal (Real.exp (1 / 60)) *
          (ENNReal.ofReal (boxCount c.ν Λ C.L C.M) * F.oldSum c) := by
  calc _ ≤ ∑' W, {W | W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
        (fun W ↦ ENNReal.ofReal (Real.exp (1 / 60)) *
          (ENNReal.ofReal (Real.exp (c.ν / 16 * W.2.size C.M)) * F.stepNorm W)) W := by
        refine tsum_le_tsum fun W ↦ ?_
        by_cases hW : W ∈ {W | W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}
        · rw [Set.indicator_of_mem hW, Set.indicator_of_mem hW]
          exact h.memberWeight_mul_le hk' hγ hν hL hW.1
        · rw [Set.indicator_of_notMem hW, Set.indicator_of_notMem hW]
    _ = ENNReal.ofReal (Real.exp (1 / 60)) * ∑' W,
        {W | W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
          (fun W ↦ ENNReal.ofReal (Real.exp (c.ν / 16 * W.2.size C.M)) * F.stepNorm W) W := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        ext W
        rw [Set.indicator_mul_right]
    _ ≤ _ := by
        gcongr
        have hΛ : 0 < Λ := by
          by_contra hΛ
          have : 1 / (1.2 * 10 ^ 6 * Λ) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos zero_le_one (by nlinarith)
          linarith [c.ν_pos]
        exact h.tsum_stepNorm_cubeSet_le hk' hγ (by linarith) Δ

end IsDressed

end DressedLoopForm

end CoreLean.WilsonLoop
