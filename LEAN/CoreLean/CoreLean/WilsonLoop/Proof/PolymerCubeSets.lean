module

public import CoreLean.WilsonLoop.Proof.StepGroup

/-!
# Polymer vertices and their cube sets — [WL] `lem:cube-set-sizes`(ii)

## Main definitions

`Cubes.clusterCubeCount` counts cubes with multiplicity inside a cluster.
`MarkedConstituent.clusters` forgets which links carried a cluster. The reach
`reachHat` uses `cubeCount` and the sizes of the tagged groups. The number
`polymerCubeSize` counts `vertexCubes` and `vertexTraversals`, including the windows
of the touched members and counting overlaps once.

## Main statements

`reach_le_reachHat` bounds the diameter and `exists_dinf_le_of_mem_vertexCubes`
bounds the distance from any vertex cube to any polymer cube.
`polymerCubeSize_le` bounds the size of a marked vertex in terms of the number of
polymer and cluster cubes and the sizes of its members.

## Implementation notes

Lengths are in fine units. Thus a coarse cube has side `M L^(k+1)`.
In `reachHat` the distances are divided by this side.

## References

[WL] `sec:count`, `eq:polymer-reach`, `eq:polymer-cube-set`.
-/

@[expose] public section

open Finset
noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace Cubes

open _root_.CoreLean.PolymerGrid

variable {m : ℕ}

/-- Total cube count `N(Γ)` with multiplicities ([WL] `eq:polymer-reach`). -/
def clusterCubeCount (Γ : Multiset (Finset (Cube m))) : ℕ := (Γ.map card).sum

/-- Real-valued `N(Γ)` in [WL] `eq:vertex-constants`. -/
def clusterVolume (Γ : Multiset (Finset (Cube m))) : ℝ := clusterCubeCount Γ

/-- The volume in [WL] `eq:vertex-constants` is nonnegative. -/
theorem clusterVolume_nonneg (Γ : Multiset (Finset (Cube m))) : 0 ≤ clusterVolume Γ :=
  Nat.cast_nonneg _

end Cubes

namespace MarkedConstituent

variable (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- Distinct clusters of the links and vacuum occurrences ([WL] `eq:bodies`). -/
def clusters : Finset (Multiset (Finset (C.pi (k + 1) hk').Idx)) :=
  M.links.image Prod.snd ∪ M.vacuum

omit [DecidableEq κ] in
variable {M} in
/-- **A retained cluster is incompatible with its carrier** ([WL] `eq:link-factor`,
`eq:vacuum-occurrences`): the cluster of a link is incompatible with every member of its set `T`,
which contains the carrier, and a vacuum occurrence is incompatible with the carrier. -/
theorem CarriesValidly.clusterNotSim (h : M.CarriesValidly)
    {Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)} (hΓ : Γ ∈ M.clusters) :
    Cubes.ClusterNotSim Γ M.polymer := by
  rcases mem_union.1 hΓ with hΓl | hv
  · obtain ⟨l, hl, rfl⟩ := mem_image.1 hΓl
    exact h.notSim_of_mem_links l hl _ (h.polymer_mem_of_mem_links l hl)
  · exact h.notSim_of_mem_vacuum Γ hv

/-- Cube count of the polymer and its clusters, with multiplicities inside each cluster
([WL] `eq:polymer-reach`). -/
def cubeCount : ℕ :=
  #M.polymer + ∑ Γ ∈ M.clusters, Cubes.clusterCubeCount Γ

/-- The reach in coarse cube widths ([WL] `eq:polymer-reach`). -/
def reachHat (u : ℝ) : ℝ :=
  M.cubeCount + ∑ W ∈ M.touched, (u * W.2.size + 1) / C.L

variable [Finite κ]

/-- The cube set of a polymer vertex ([WL] `lem:cube-set-sizes`(ii)). -/
def vertexCubes (Λ : ℝ) : Finset (C.pi (k + 1) hk').Idx :=
  TermConstituent.cubeSet Λ (.inr M) ∪
    M.touched.biUnion fun W ↦ W.cubeSet (C.pi (k + 1) hk') Λ

/-- The traversals of a polymer vertex ([WL] `lem:cube-set-sizes`(ii)). -/
def vertexTraversals (Λ : ℝ) : Finset (κ × ℕ) :=
  TermConstituent.windowTraversals Λ (.inr M) ∪
    M.touched.biUnion fun W ↦ W.windowTraversals (C.L ^ (k + 1)) Λ

/-- The number `s(v)` of a polymer vertex ([WL] `eq:polymer-cube-set`). -/
def polymerCubeSize (Λ : ℝ) : ℝ :=
  #(M.vertexCubes Λ) + #(M.vertexTraversals Λ) / C.M

end MarkedConstituent

namespace StepGroup

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  (A : StepGroup hk' F P)
  {M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le)}
  [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
  (hΛ : 2 ≤ Λ) (hL : 81 * Λ ≤ C.L) (hM : .inr M ∈ A.constituents)

include hM

omit [Fintype κ] in
/-- Every touched member belongs to the old form ([WL] `lem:cube-set-sizes`(ii)). -/
theorem mem_groups_of_mem_touched {W} (hw : W ∈ M.touched) : W ∈ F.groups :=
  A.mem_groups W (A.isTerm.touchingValid.mem_of_mem_touched M hM W hw)

omit [Fintype κ] in
/-- The width of a connected union of cubes and member bodies in fine units
([WL] `lem:cube-set-sizes`(ii)). One site represents a unit cell. -/
theorem reach_le_sum_reach (hconn : ∀ Γ ∈ M.clusters, ∀ Z ∈ Γ, Cubes.IsConn Z) :
    M.reach ≤ M.cubeCount * (C.pi (k + 1) hk').side +
      ∑ W ∈ M.touched, (W.reach + 1) := by
  sorry

include hF hP hΛ hL

/-- The width of the connected union in [WL] `lem:cube-set-sizes`(ii), before using
the size clause. A touched body costs one extra old cube width for its neighbourhood. -/
theorem reach_le_sum_width :
    (M.reach : ℝ) ≤ M.cubeCount * ((C.pi (k + 1) hk').side : ℝ) +
      ∑ W ∈ M.touched, (#W.2.domain + 1 : ℝ) * C.M * C.L ^ k := by
  norm_cast
  refine (A.reach_le_sum_reach hM ?_).trans (Nat.add_le_add_left (sum_le_sum ?_) _)
  · intro Γ hΓ Z hZ
    apply hP Z
    rcases mem_union.1 hΓ with h | h
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 h
      exact (A.isTerm.isVac_of_mem_links hM hl).2 Z hZ
    exact (A.isTerm.isVac_of_mem_vacuum hM h).2 Z hZ
  intro W hw
  have hW := A.mem_groups_of_mem_touched hM hw
  have hs : (C.groupGrid t.label.ord_le W.1).side ≤ C.M * C.L ^ k := by
    rw [CubeSystem.pi_side]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos W.1.isLt)
  have hl : 17 ≤ C.L := by exact_mod_cast (show (17 : ℝ) ≤ C.L by linarith)
  have hk₀ : 0 < k := Nat.zero_lt_of_lt W.1.isLt
  have he : 17 * C.M ≤ C.M * C.L ^ k := by
    rw [mul_comm 17]
    exact Nat.mul_le_mul_left _ (hl.trans (Nat.le_self_pow hk₀.ne' _))
  have hr := (W.reach_le (hF.isConnected_domain W hW)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _)
  rw [mul_assoc, add_mul, one_mul]
  have hM₀ : 0 < C.M := pow_pos C.L_pos _
  omega

/-- The diameter estimate of [WL] `lem:cube-set-sizes`(ii), in fine units. -/
theorem reach_le_reachHat :
    (M.reach : ℝ) ≤ M.reachHat (unitConstant Λ) * (C.pi (k + 1) hk').side := by
  refine (A.reach_le_sum_width hF hP hΛ hL hM).trans ?_
  rw [MarkedConstituent.reachHat, add_mul, sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun W hW ↦ ?_)
  have hg := hF.geomSize_le W (A.mem_groups_of_mem_touched hM hW)
  have h := (W.2.card_domain_le_geomSize C.M).trans hg
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  rw [C.pi_side, Nat.cast_mul, Nat.cast_pow, pow_succ]
  refine le_trans (b := (unitConstant Λ * W.2.size + 1) * C.M * C.L ^ k) (by gcongr) ?_
  exact le_of_eq (by field_simp)

include hγ

/-- The part of the count outside the windows of touched members
([WL] `lem:cube-set-sizes`(ii)). On one loop use the length of the extended
shortest arc. Across loops count the traversals in the polymer cubes instead. -/
theorem card_vertexCubes_sdiff_add_le :
    (#(M.vertexCubes Λ \
        M.touched.biUnion fun W ↦ W.cubeSet (C.pi (k + 1) hk') Λ) : ℝ) +
      #(M.vertexTraversals Λ \
        M.touched.biUnion fun W ↦ W.windowTraversals (C.L ^ (k + 1)) Λ) / (C.M : ℝ) ≤
      33 + 81 * M.cubeCount + 80 * Λ *
        max (M.reach / ((C.pi (k + 1) hk').side : ℝ)) M.cubeCount := by
  sorry

/-- The window count of [WL] `lem:cube-set-sizes`(ii), before charging the members.
Only the part outside the windows of touched members needs the arc count. -/
theorem polymerCubeSize_le_of_reach :
    M.polymerCubeSize Λ ≤
      33 + 81 * M.cubeCount + 80 * Λ *
        max (M.reach / ((C.pi (k + 1) hk').side : ℝ)) M.cubeCount +
        ∑ W ∈ M.touched, W.cubeSize (C.pi (k + 1) hk') (C.L ^ (k + 1)) Λ := by
  have h := A.card_vertexCubes_sdiff_add_le hF hP hγ hΛ hL hM
  refine le_trans ?_ (add_le_add_left h _)
  simp only [MarkedConstituent.polymerCubeSize, TermGroup.cubeSize, sum_add_distrib, ← sum_div]
  rw [add_add_add_comm, ← add_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by positivity))
  all_goals
    norm_cast
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_biUnion_le _)

/-- [WL] `eq:polymer-cube-set`, with the class size of the tagged members. -/
theorem polymerCubeSize_le :
    M.polymerCubeSize Λ ≤ 33 + 121 * Λ * M.cubeCount +
      ∑ W ∈ M.touched, (3001 * Λ + 30100 * Λ * (unitConstant Λ * W.2.size) / C.L) := by
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hd := (div_le_iff₀ (Nat.cast_pos.mpr (C.pi (k + 1) hk').side_pos)).2
    (A.reach_le_reachHat hF hP hΛ hL hM)
  have hc : (M.cubeCount : ℝ) ≤ M.reachHat (unitConstant Λ) := by
    refine le_add_of_nonneg_right (sum_nonneg fun W hw ↦ ?_)
    have hs := (W.2.one_le_geomSize C.M).trans
      (hF.geomSize_le W (A.mem_groups_of_mem_touched hM hw))
    exact div_nonneg (by linarith) hL₀.le
  refine (A.polymerCubeSize_le_of_reach hF hP hγ hΛ hL hM).trans
    ((add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (max_le hd hc) (by positivity : 0 ≤ 80 * Λ)) _) _).trans ?_)
  rw [MarkedConstituent.reachHat, mul_add, mul_sum, ← add_assoc, add_assoc _ (∑ _ ∈ _, _),
    ← sum_add_distrib]
  refine add_le_add ?_ (sum_le_sum fun W hW ↦ ?_)
  · nlinarith [Nat.cast_nonneg (α := ℝ) M.cubeCount]
  have hw := A.mem_groups_of_mem_touched hM hW
  refine (add_le_add_right (W.cubeSize_le hk' hγ (hF.isConnected_domain W hw) hL) _).trans ?_
  have hs := hF.geomSize_le W hw
  have h1 := (W.2.one_le_geomSize C.M).trans hs
  have h80 : (80 : ℝ) ≤ C.L := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Λ),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Λ),
    mul_le_mul_of_nonneg_left h80 (by positivity : 0 ≤ Λ), hΛ]

/-- A cube of a polymer vertex is within one window length of the body
([WL] `lem:cube-set-sizes`(ii), last paragraph). -/
theorem exists_near_body_of_mem_vertexCubes {Δ} (h : Δ ∈ M.vertexCubes Λ) :
    ∃ x ∈ (C.pi (k + 1) hk').sites Δ, ∃ y ∈ M.body,
      (Blocks.dinf x y : ℝ) ≤ 8 * Λ * M.reach := by
  sorry

/-- [WL] `lem:cube-set-sizes`(ii), distance from every cube of the marked polymer.
We exhibit sites of the two cubes, in fine units. -/
theorem exists_dinf_le_of_mem_vertexCubes {Δ Δ'} (h : Δ ∈ M.vertexCubes Λ) (h' : Δ' ∈ M.polymer) :
    ∃ x ∈ (C.pi (k + 1) hk').sites Δ, ∃ y ∈ (C.pi (k + 1) hk').sites Δ',
      (Blocks.dinf x y : ℝ) ≤
        9 * Λ * M.reachHat (unitConstant Λ) * (C.pi (k + 1) hk').side := by
  obtain ⟨x, hx, z, hz, hxz⟩ := A.exists_near_body_of_mem_vertexCubes hF hP hγ hΛ hL hM h
  let g := C.pi (k + 1) hk'
  have hy : g.centre Δ' ∈ M.body := mem_union_left _ (CubeGrid.mem_unionSites.2 (by
    rw [g.cubeOf_centre]
    exact mem_union_left _ (M.polymer_subset_domain h')))
  have hzy : Blocks.dinf z (g.centre Δ') ≤ M.reach :=
    le_min (Blocks.dinf_le_half _ _) ((Blocks.dinf_le_dinfDiam hz hy).trans (Nat.le_succ _))
  refine ⟨x, hx, _, g.centre_mem_sites Δ', ?_⟩
  rw [mul_assoc (9 * Λ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.reach_le_reachHat hF hP hΛ hL hM)
    (by positivity))
  have ht := Blocks.dinf_triangle x z (g.centre Δ')
  have ht' : (Blocks.dinf x (g.centre Δ') : ℝ) ≤ Blocks.dinf x z + (M.reach : ℝ) := by
    exact_mod_cast ht.trans (Nat.add_le_add_left hzy _)
  nlinarith [Nat.cast_nonneg (α := ℝ) M.reach]

end StepGroup

end CoreLean.WilsonLoop
