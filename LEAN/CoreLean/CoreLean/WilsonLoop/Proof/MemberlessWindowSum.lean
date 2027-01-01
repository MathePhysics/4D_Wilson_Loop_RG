module

public import CoreLean.WilsonLoop.Proof.GroupCovering
public import CoreLean.WilsonLoop.Proof.MemberlessQuadruples
public import CoreLean.WilsonLoop.Proof.MemberlessWindow
public import CoreLean.WilsonLoop.Proof.PolymerExponent
public import CoreLean.WilsonLoop.Proof.PolymerRootReduction
public import CoreLean.WilsonLoop.Proof.VacuumClusterSums

/-!
# The rooted sum at a window cube over the polymer vertices without members

The bound [WL] `prop:rooted-sums`(iv) sums the weights `w(v) e^{2 b(v)}` over the polymer vertices
without members whose cube set `K(v)` contains a given cube. This file proves it for every set of
polymer vertices without members (`MarkedConstituent.IsMemberlessQuadruple`), whether or not they
occur in a group of the step. The root is moved from the cube set to the polymer
(`eq:root-reduction`), the exponent is distributed over the polymer and its clusters, and the sum
at a cube of the polymer is `MarkedConstituent.rootedSumLE_memberless_majorant`.

## Main statements

* `MarkedConstituent.four_mul_polymerCubeSize_add_rootCharge_le_of_touched_eq_empty`: the exponent
  `4 ν s(v) + 2 b(v) + g(v)` is at most `198 ν` and `1 / 800` per cube of the polymer and its
  clusters.
* `MarkedConstituent.rootedSumLE_vertexCubes_of_isMemberlessQuadruple`: `eq:root-reduction` for any
  nonnegative weight on polymer vertices without members.
* `MarkedConstituent.rootedSumLE_memberless_window`: the rooted sums of `prop:rooted-sums`(iv), and
  `MarkedConstituent.summable_and_tsum_memberless_window_le`, the series at a cube.
* `MarkedConstituent.rootedSumLE_memberless_window_clusterWeight`: the case of the cluster weights
  of vacuum-bounded activities on connected polymers.

## Implementation notes

A polymer vertex without members need not have clusters with a connected support, and without this
its cube set can lie far from its polymer. The bounds `B` of the cluster weights are therefore
assumed to vanish on the multisets with a disconnected support. The vertices which retain such a
multiset then have weight zero, and `SimpleGraph.RootedSumLE.of_ne_zero` drops them before the root
is moved. The weights `‖φ^T‖` have this property, since they vanish off the clusters.

## References

[WL] `eq:vertex-constants`, `eq:polymer-activity`, `eq:vertex-weights`, `eq:count-conditions`,
`eq:root-reduction`, `prop:rooted-sums`(iv), `lem:cube-set-sizes`(ii).
-/

@[expose] public section

open Finset SimpleGraph
open _root_.CoreLean.PolymerGrid (cKP)

namespace CoreLean.WilsonLoop.MarkedConstituent

variable {C : CubeSystem} {κ : Type*} {γ : κ → List (Bond C.size)} {k : ℕ} {h : k ≤ C.k}
  {hk : k + 1 ≤ C.k}

section Vertex

variable (v : MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h))

/-- The conditions on a polymer vertex without members, written out ([WL] the polymer vertices
before `prop:rooted-sums`, with `𝔅_v = ∅`). -/
theorem isMemberlessQuadruple_iff :
    v.IsMemberlessQuadruple ↔
      v.forgetLinks = v ∧ v.touched = ∅ ∧ Cubes.IsConn v.polymer ∧
      (wallGraph (ZMod (C.pi k h).num)).IsComponentFamily v.components ∧
      v.components.Nonempty ∧
      v.components.sup id ⊆ CubeGrid.refine (C.pi k h) (C.pi (k + 1) hk) v.polymer ∧
      ∀ Γ ∈ v.clusters, Cubes.ClusterNotSim Γ v.polymer :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

variable {v}

/-- Without touched members the reach is the number of cubes ([WL] `eq:polymer-reach`). -/
theorem reachHat_of_touched_eq_empty (ht : v.touched = ∅) (u : ℝ) :
    v.reachHat u = v.cubeCount := by
  simp [reachHat, ht]

/-- Without touched members the charge of [WL] `eq:root-reduction` is `1 / 1600` per cube. -/
theorem rootCharge_of_touched_eq_empty (ht : v.touched = ∅) (ν : ℝ) :
    v.rootCharge ν = v.cubeCount / 1600 := by
  simp [rootCharge, ht]

/-- **The exponent of a polymer vertex without members** ([WL] the proof of
`prop:rooted-sums`(iv), with the charge `g(v)` of `eq:root-reduction`): from the bound
`eq:polymer-cube-set` of `s(v)` and the first of `eq:count-conditions`,
`4 ν s(v) + 2 b(v) + g(v) ≤ 198 ν + (#(M) + ∑ N(𝒞)) / 800`. -/
theorem four_mul_polymerCubeSize_add_rootCharge_le_of_touched_eq_empty [DecidableEq κ] [Finite κ]
    {Λ ν : ℝ} (hΛ : 0 < Λ) (hν₀ : 0 ≤ ν) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (ht : v.touched = ∅) (hs : v.polymerCubeSize Λ ≤ 33 + 121 * Λ * v.cubeCount) :
    4 * ν * v.polymerCubeSize Λ + 2 * (ν * #(v.vertexCubes Λ)) + v.rootCharge ν ≤
      198 * ν + v.cubeCount / 800 := by
  have hνΛ : ν * Λ ≤ 1 / (1.2 * 10 ^ 6) := by
    rw [le_div_iff₀ (by positivity)] at hν ⊢
    linarith
  have hK := mul_le_mul_of_nonneg_left (v.card_vertexCubes_le_polymerCubeSize Λ) hν₀
  have hS := mul_le_mul_of_nonneg_left hs hν₀
  have hQ := mul_le_mul_of_nonneg_right hνΛ (Nat.cast_nonneg (α := ℝ) v.cubeCount)
  rw [rootCharge_of_touched_eq_empty ht]
  linarith [Nat.cast_nonneg (α := ℝ) v.cubeCount]

end Vertex

section Window

variable [DecidableEq κ] [Finite κ] {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size}
  {ℓ : κ → Loop m} {Λ ν : ℝ}
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
  (hL : 81 * Λ ≤ C.L) (hν₀ : 0 < ν)

include hγ hΛ hL hν₀

/-- **[WL] `eq:root-reduction` for polymer vertices without members**, occurring or not, whose
retained clusters have connected supports: for any nonnegative weight `f`, the sums over the
vertices at a cube are at most `C_root` times a bound of the sums of `f(v) e^{g(v)}` over the
vertices whose polymer contains a cube. -/
theorem rootedSumLE_vertexCubes_of_isMemberlessQuadruple
    {p : MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h) → Prop}
    {f : MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h) → ℝ} {E : ℝ}
    (hp : ∀ v, p v → v.IsMemberlessQuadruple)
    (hc : ∀ v, p v → ∀ Γ ∈ v.clusters, Cubes.IsConn Γ.sup)
    (hf : ∀ v, p v → 0 ≤ f v)
    (hE : RootedSumLE (fun v ↦ v.polymer) p (fun v ↦ f v * Real.exp (v.rootCharge ν)) E) :
    RootedSumLE (fun v ↦ v.vertexCubes Λ) p f
      (polymerRootCount (polymerRootRate ν Λ (unitConstant Λ) C.L) * E) := by
  have hΛ₀ : 0 < Λ := by linarith
  have hu := one_le_unitConstant (by linarith : 1 ≤ Λ)
  have hr := polymerRootRate_pos hν₀ hΛ₀ (zero_lt_one.trans_le hu) C.L_pos
  refine rootedSumLE_of_polymerRootCharge hr hf (fun v hv ↦ (hp v hv).isConn_polymer.nonempty)
    (fun v hv Δ hΔ Δ₀ h₀ ↦ ?_) hE
  have hq := hp v hv
  have hd := (v.window_bounds_of_touched_eq_empty hγ hΛ hL hq.touched_eq hq.sup_components_subset
    hq.isConn_polymer fun Γ hΓ ↦ ⟨hc v hv Γ hΓ, hq.clusterNotSim Γ hΓ⟩).2 Δ hΔ Δ₀ h₀
  rw [← reachHat_of_touched_eq_empty hq.touched_eq (unitConstant Λ)] at hd
  exact (mul_le_mul_of_nonneg_left hd hr.le).trans (v.polymerRootRate_mul_reachHat_le hν₀ hΛ₀ hu)

variable {U : Set (MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h))}
  {B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ} {r u κ' α : ℝ}
  (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hr : 10 ≤ r) (hα : 0 ≤ α)
  (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ 1)

include hν hr hα hκ

section Bound

variable (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
  (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
  (hconn : ∀ Γ, B Γ ≠ 0 → Cubes.IsConn Γ.sup) (hU : ∀ v ∈ U, v.IsMemberlessQuadruple)

include hu hB hconn hU

/-- **[WL] `prop:rooted-sums`(iv)** for every set `U` of polymer vertices without members, whether
or not they occur in a group of the step: at every cube, the sums of
`e^{4 ν s(v) + 2 b(v)} α e^{-(r - u) #(M)} e^{-κ' #(𝔜_v)} ∏_{𝒞 ∈ 𝒦_v} ξ(𝒞)` over the vertices of `U`
whose cube set contains it are at most `C_root · 2 α L⁴ e^{-κ'}`. This is the weight
`w(v) e^{2 b(v)}` of `eq:vertex-weights` when `α = c_a ρ_k`, `r = r_κ` and `u = c`. The bounds `B`
of the cluster weights vanish on the multisets with a disconnected support, as the weights of
clusters of connected polymers do. The last of `eq:count-conditions` enters only through
`L⁴ e^{-κ'} ≤ 1`, and the second only through `81 Λ ≤ L`. -/
theorem rootedSumLE_memberless_window :
    RootedSumLE (fun v ↦ v.vertexCubes Λ) (· ∈ U)
      (fun v ↦ Real.exp (4 * ν * v.polymerCubeSize Λ + 2 * (ν * #(v.vertexCubes Λ))) *
        (α * Real.exp (-(r - u) * #v.polymer) * Real.exp (-κ' * #(v.components.sup id)) *
          ∏ Γ ∈ v.clusters, Cubes.linkArgument B Γ * Real.exp (Cubes.linkArgument B Γ)))
      (polymerRootCount (polymerRootRate ν Λ (unitConstant Λ) C.L) *
        (2 * α * (C.L : ℝ) ^ 4 * Real.exp (-κ'))) := by
  have hB₀ : ∀ Γ, 0 ≤ B Γ := (hB ∅).nonneg
  refine RootedSumLE.of_ne_zero ?_
  -- A vertex of nonzero weight retains only multisets with a connected support.
  have hc (v : MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h))
      (hv : ∏ Γ ∈ v.clusters, Cubes.linkArgument B Γ * Real.exp (Cubes.linkArgument B Γ) ≠ 0) :
      ∀ Γ ∈ v.clusters, Cubes.IsConn Γ.sup := fun Γ hΓ ↦
    hconn Γ fun h0 ↦ prod_ne_zero_iff.1 hv Γ hΓ (by simp [Cubes.linkArgument, h0])
  refine rootedSumLE_vertexCubes_of_isMemberlessQuadruple hγ hΛ hL hν₀ (fun v hv ↦ hU v hv.1)
    (fun v hv ↦ hc v (right_ne_zero_of_mul (right_ne_zero_of_mul hv.2)))
    (fun v _ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (prod_nonneg fun Γ _ ↦
      mul_nonneg (Cubes.linkArgument_nonneg (hB₀ Γ)) (Real.exp_pos _).le))) ?_
  refine (rootedSumLE_memberless_majorant (by linarith) hν hr hα hκ hu hB hU).mono
    (fun v hv ↦ hv.1) fun v hv ↦ ?_
  have hq := hU v hv.1
  have hs := (v.window_bounds_of_touched_eq_empty hγ hΛ hL hq.touched_eq hq.sup_components_subset
    hq.isConn_polymer fun Γ hΓ ↦
      ⟨hc v (right_ne_zero_of_mul (right_ne_zero_of_mul hv.2)) Γ hΓ, hq.clusterNotSim Γ hΓ⟩).1
  have hE := four_mul_polymerCubeSize_add_rootCharge_le_of_touched_eq_empty (by linarith) hν₀.le hν
    hq.touched_eq hs
  rw [cast_cubeCount] at hE
  have hm := Cubes.exp_mul_le_polymerMajorant B 0 (r := r) (c := u) (κ' := κ') v.polymer
    (v.components.sup id) v.clusters (∅ : Finset Unit) 0 0 hα hB₀ (by simp) (by simpa using hE)
  simp only [prod_empty, mul_one] at hm
  rwa [mul_right_comm, ← Real.exp_add]

/-- **The series form of [WL] `prop:rooted-sums`(iv)** for every set of polymer vertices without
members (`rootedSumLE_memberless_window`): the series of the weights over the vertices at a cube
converges, with sum at most `C_root · 2 α L⁴ e^{-κ'}`. -/
theorem summable_and_tsum_memberless_window_le (Δ : (C.pi (k + 1) hk).Idx) :
    (Summable fun v : {v // Δ ∈ v.vertexCubes Λ ∧ v ∈ U} ↦
      Real.exp (4 * ν * v.1.polymerCubeSize Λ + 2 * (ν * #(v.1.vertexCubes Λ))) *
        (α * Real.exp (-(r - u) * #v.1.polymer) * Real.exp (-κ' * #(v.1.components.sup id)) *
          ∏ Γ ∈ v.1.clusters, Cubes.linkArgument B Γ * Real.exp (Cubes.linkArgument B Γ))) ∧
    ∑' v : {v // Δ ∈ v.vertexCubes Λ ∧ v ∈ U},
      Real.exp (4 * ν * v.1.polymerCubeSize Λ + 2 * (ν * #(v.1.vertexCubes Λ))) *
        (α * Real.exp (-(r - u) * #v.1.polymer) * Real.exp (-κ' * #(v.1.components.sup id)) *
          ∏ Γ ∈ v.1.clusters, Cubes.linkArgument B Γ * Real.exp (Cubes.linkArgument B Γ)) ≤
      polymerRootCount (polymerRootRate ν Λ (unitConstant Λ) C.L) *
        (2 * α * (C.L : ℝ) ^ 4 * Real.exp (-κ')) :=
  (rootedSumLE_memberless_window hγ hΛ hL hν₀ hν hr hα hκ hu hB hconn hU).summable_and_tsum_le
    (fun v _ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (prod_nonneg fun Γ _ ↦
      mul_nonneg (Cubes.linkArgument_nonneg ((hB ∅).nonneg Γ)) (Real.exp_pos _).le))) Δ

end Bound

/-- **[WL] `prop:rooted-sums`(iv) with the cluster weights of the vacuum activities**: the case of
`rootedSumLE_memberless_window` in which `B(Γ) = |φ^T(Γ)|` (`eq:vacuum-cluster-weight`) for
activities `H` on connected polymers with the bound `eq:vacuum-activity-bound`, and `u` is the
constant `c = (9/64) e^{-4κ}` of Core `lem:fluctuation-kp`. The majorant `φ̄` of
`eq:vertex-constants` is the case of the activities `CubeGrid.exists_clusterWeight_majorant`. -/
theorem rootedSumLE_memberless_window_clusterWeight {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) {H : P → ℂ} {κ₀ : ℝ}
    (hH : (C.pi (k + 1) hk).IsVacuumBounded κ₀ H) (hκ₀ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ₀)
    (hU : ∀ v ∈ U, v.IsMemberlessQuadruple) :
    RootedSumLE (fun v ↦ v.vertexCubes Λ) (· ∈ U)
      (fun v ↦ Real.exp (4 * ν * v.polymerCubeSize Λ + 2 * (ν * #(v.vertexCubes Λ))) *
        (α * Real.exp (-(r - cKP κ₀) * #v.polymer) * Real.exp (-κ' * #(v.components.sup id)) *
          ∏ Γ ∈ v.clusters, Cubes.linkArgument (fun Γ ↦ ‖Cubes.clusterWeight P H Γ‖) Γ *
            Real.exp (Cubes.linkArgument (fun Γ ↦ ‖Cubes.clusterWeight P H Γ‖) Γ)))
      (polymerRootCount (polymerRootRate ν Λ (unitConstant Λ) C.L) *
        (2 * α * (C.L : ℝ) ^ 4 * Real.exp (-κ'))) :=
  rootedSumLE_memberless_window hγ hΛ hL hν₀ hν hr hα hκ
    (Cubes.collar_cost_le_one (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]))
    (hH.weightedClusterBound hP hκ₀)
    (fun Γ hΓ ↦ Cubes.IsCluster.isConn_sup (by
      by_contra hn
      exact hΓ (by rw [Cubes.clusterWeight_eq_zero_of_not_isCluster H hn, norm_zero])) hP) hU

end Window

end CoreLean.WilsonLoop.MarkedConstituent
