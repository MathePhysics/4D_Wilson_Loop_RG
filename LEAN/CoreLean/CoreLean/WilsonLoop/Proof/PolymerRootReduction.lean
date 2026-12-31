module

public import CoreLean.WilsonLoop.Core.CubeGridDistance
public import CoreLean.WilsonLoop.Core.DinfShellCount
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.RootedConnectedSum
public import CoreLean.WilsonLoop.Proof.GroupWeight

/-!
# Moving the root of a polymer vertex — [WL] `eq:root-reduction`

## Main definitions

`polymerRootRate` gives the rate of the shell series `polymerRootCount`
of [WL] `eq:count-constants` in `Core/DinfShellCount`. The cost of moving the
root from the window to the polymer is `MarkedConstituent.rootCharge`. The
resulting weight at a polymer cube is `polymerRootWeight`.

## Main statements

* `rootedSumLE_of_polymerRootCharge` transfers a bound at polymer cubes to the
  windows for arbitrary nonnegative weights.
* `DressedLoopForm.IsDressed.rootedSumLE_polymerWeight` applies the transfer to
  the weights of [WL] `eq:vertex-weights`, for both classes of polymer vertices.
  `summable_and_tsum_polymerWeight_le` gives the corresponding series bound.

## Implementation notes

A vertex is a quadruple. The group witnessing membership in a vertex set is
used only for geometry. The finite sums range over distinct canonical vertices.

## References

[WL] `lem:cube-set-sizes`(ii), `eq:polymer-reach`, `prop:rooted-sums`(iv),(v)
and `prop:collar-count`.
-/

@[expose] public section

open Finset SimpleGraph

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

/-- The rate `c_p` for polymer vertices in [WL] `eq:count-constants`. -/
def polymerRootRate (ν Λ u : ℝ) (L : ℕ) : ℝ :=
  min (1 / (28800 * Λ)) (ν * L / (1152 * Λ * u))

/-- Positivity of the polymer rate of [WL] `eq:count-constants`. -/
theorem polymerRootRate_pos {ν Λ u : ℝ} {L : ℕ}
    (hν : 0 < ν) (hΛ : 0 < Λ) (hu : 0 < u) (hL : 0 < L) :
    0 < polymerRootRate ν Λ u L := by
  unfold polymerRootRate
  positivity

/-- The finite covering argument of [WL] `eq:root-reduction`. A vertex with
window `K v` can be charged to any cube of its nonempty polymer `M v`.
For [WL] `prop:collar-count`, the arbitrary charge `g` can include the
collar occurrences in the distance estimate. -/
theorem rootedSumLE_of_polymerRootCharge {n : ℕ} [NeZero n] {V : Type*}
    {K M : V → Finset (Pt n)} {p : V → Prop} {f g : V → ℝ} {r B : ℝ}
    (hr : 0 < r) (hf : ∀ v, p v → 0 ≤ f v) (hne : ∀ v, p v → (M v).Nonempty)
    (hg : ∀ v, p v → ∀ x ∈ K v, ∀ y ∈ M v, r * max ((dinf x y : ℝ) - 1) 0 ≤ g v)
    (hB : RootedSumLE M p (fun v ↦ f v * Real.exp (g v)) B) :
    RootedSumLE K p f (polymerRootCount r * B) := by
  classical
  intro x s hs
  let a (y : Pt n) := r * max ((dinf x y : ℝ) - 1) 0
  calc
    ∑ v ∈ s, f v ≤ ∑ v ∈ s, ∑ y : Pt n, if y ∈ M v then f v else 0 := by
      refine sum_le_sum fun v hv ↦ ?_
      obtain ⟨y, hy⟩ := hne v (hs v hv).2
      simpa only [hy, ↓reduceIte] using
        (single_le_sum (f := fun z ↦ if z ∈ M v then f v else 0)
          (fun z _ ↦ ite_nonneg (hf v (hs v hv).2) le_rfl) (mem_univ y))
    _ = ∑ y : Pt n, ∑ v ∈ s with y ∈ M v, f v := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ y : Pt n, Real.exp (-a y) * B := by
      refine sum_le_sum fun y _ ↦ ?_
      have hy := hB y (s.filter fun v ↦ y ∈ M v) fun v hv ↦
        ⟨(mem_filter.mp hv).2, (hs v (mem_filter.mp hv).1).2⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le)
      rw [mul_sum]
      refine sum_le_sum fun v hv ↦ ?_
      obtain ⟨hv, hyv⟩ := mem_filter.mp hv
      obtain ⟨hx, hp⟩ := hs v hv
      have hcost : a y ≤ g v := hg v hp x hx y hyv
      rw [mul_left_comm, ← Real.exp_add]
      exact le_mul_of_one_le_right (hf v hp) (Real.one_le_exp_iff.mpr (by linarith))
    _ ≤ polymerRootCount r * B := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_exp_dinf_le_polymerRootCount x hr) (hB.nonneg x)

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace MarkedConstituent

omit [DecidableEq κ]

variable (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- The additional exponent `g(v)` of [WL] `eq:root-reduction`. -/
def rootCharge (ν : ℝ) : ℝ :=
  M.cubeCount / 1600 + ν / 64 * ∑ W ∈ M.touched, (W.2.size + 1)

/-- The charge depends only on the quadruple ([WL] `eq:root-reduction`). -/
@[simp] theorem rootCharge_forgetLinks (ν : ℝ) :
    M.forgetLinks.rootCharge ν = M.rootCharge ν := by
  simp [rootCharge]

/-- The rate times the geometric bound is paid by the charge. Each member's
contribution to the reach is in units of `1 / L` ([WL] `eq:polymer-reach`,
`eq:root-reduction`). -/
theorem polymerRootRate_mul_reachHat_le {ν Λ u : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hu : 1 ≤ u) :
    polymerRootRate ν Λ u C.L * (9 * Λ * M.reachHat u) ≤ M.rootCharge ν := by
  have hu' : 0 < u := by linarith
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  rw [reachHat, rootCharge, ← mul_assoc, mul_add, mul_sum, mul_sum]
  refine add_le_add ?_ (sum_le_sum fun W _ ↦ ?_)
  · refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)) ?_
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) M.cubeCount]
  have hs := W.2.size_pos
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity)) ?_
  field_simp
  nlinarith [mul_pos hu' hs]

end MarkedConstituent

-- The two sides of [WL] `eq:root-reduction`, at a window cube and a polymer
-- cube respectively. Keep the expanded expressions in the public statements.
local notation "wK(" w ", " ν ", " Λ ", " v ")" =>
  w v * Real.exp (2 * (ν * #(MarkedConstituent.vertexCubes v Λ)))
local notation "wM(" w ", " ν ", " Λ ", " v ")" =>
  w v * Real.exp (2 * (ν * #(MarkedConstituent.vertexCubes v Λ)) + MarkedConstituent.rootCharge v ν)

section

variable [Finite κ]
  (w : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk) → ℝ)
  (ν Λ : ℝ) (v : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- The weight `w(v) exp(2 b(v) + g(v))` at a polymer cube on the right of
[WL] `eq:root-reduction`. -/
abbrev polymerRootWeight : ℝ :=
  wM(w, ν, Λ, v)

/-- Moving the root to a polymer cube adds the charge `g(v)` to the exponent
of the window weight ([WL] `eq:vertex-weights`, `eq:root-reduction`). -/
@[simp] theorem polymerRootWeight_apply :
    polymerRootWeight w ν Λ v =
      rootedWeight (fun u ↦ u.vertexCubes Λ) ν w v * Real.exp (v.rootCharge ν) := by
  rw [polymerRootWeight, rootedWeight_apply, Real.exp_add, mul_assoc]

end

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}

local notation "Vertex" => MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
  (TermGroup C γ t.label.ord_le)

namespace StepGroup

variable (A : StepGroup hk' F P)

/-- Every polymer vertex comes from a marked constituent, including when
`vertexOf` was applied to a touched member ([WL] `eq:vertex-weights`). -/
theorem exists_forgetLinks_eq_of_mem_vertexSet {v : Vertex} (hv : .inr v ∈ A.vertexSet) :
    ∃ M, .inr M ∈ A.constituents ∧ M.forgetLinks = v := by
  classical
  rw [← mem_toRight, toRight_vertexSet, mem_image] at hv
  exact hv.imp fun M hM ↦ ⟨mem_toRight.mp hM.1, hM.2⟩

end StepGroup

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
  (hΛ : 2 ≤ Λ) (hL : 81 * Λ ≤ C.L)

include hF hP hγ hΛ hL

/-- [WL] `lem:cube-set-sizes`(ii) on cube indices, with the loss of one
cube width in `eq:root-reduction`. -/
theorem StepGroup.dinf_sub_one_le_of_mem_vertexCubes (A : StepGroup hk' F P)
    {M : Vertex} (hM : .inr M ∈ A.constituents) {Δ Δ₀}
    (h : Δ ∈ M.vertexCubes Λ) (h₀ : Δ₀ ∈ M.polymer) :
    max ((dinf Δ Δ₀ : ℝ) - 1) 0 ≤ 9 * Λ * M.reachHat (unitConstant Λ) := by
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    A.exists_dinf_le_of_mem_vertexCubes hF hP hγ hΛ hL hM h h₀
  exact (C.pi (k + 1) hk').dinf_sub_one_le_of_mem_sites hx hy hxy

namespace DressedLoopForm.IsDressed

variable {p : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le) → Prop}
  (hp : ∀ v, p v → ∃ A : StepGroup hk' F P, .inr v ∈ A.vertexSet)
  {B : ℝ}

include hp

/-- [WL] `eq:root-reduction` for any nonnegative weight on a family of
occurring quadruples. Each quadruple contributes once, even if many groups
give the same vertex. -/
theorem rootedSumLE_vertexCubes {ν : ℝ} (hν : 0 < ν) {f : Vertex → ℝ}
    (hf : ∀ v : Vertex, p v → 0 ≤ f v)
    (hB : RootedSumLE (fun v : Vertex ↦ v.polymer) p (fun v ↦ f v * Real.exp (v.rootCharge ν)) B) :
    RootedSumLE (fun v : Vertex ↦ v.vertexCubes Λ) p f
      (polymerRootCount (polymerRootRate ν Λ (unitConstant Λ) C.L) * B) := by
  have hΛ' : 0 < Λ := by linarith
  have hu := one_le_unitConstant (by linarith : 1 ≤ Λ)
  have hr := polymerRootRate_pos hν hΛ' (lt_of_lt_of_le zero_lt_one hu) C.L_pos
  refine rootedSumLE_of_polymerRootCharge hr hf ?_ ?_ hB
  all_goals
    intro v hv
    obtain ⟨A, hA⟩ := hp v hv
    obtain ⟨M, hM, rfl⟩ := A.exists_forgetLinks_eq_of_mem_vertexSet hA
  · exact A.isTerm.polymer_nonempty M hM
  intro Δ hΔ Δ₀ h₀
  rw [MarkedConstituent.vertexCubes_forgetLinks] at hΔ
  rw [MarkedConstituent.rootCharge_forgetLinks]
  exact (mul_le_mul_of_nonneg_left
    (A.dinf_sub_one_le_of_mem_vertexCubes hF hP hγ hΛ hL hM hΔ h₀) hr.le).trans
    (M.polymerRootRate_mul_reachHat_le hν hΛ' hu)

/-- The common reduction for [WL] `prop:rooted-sums`(iv),(v) with the weight
`w(v) exp(2 b(v))` of `eq:vertex-weights`. The predicate selects either class.
For `prop:collar-count`, `w` may include the extra activities. This reduction
and its series form account for collar occurrences in the reach and root
charge only if they are stored among `M.clusters`. -/
theorem rootedSumLE_polymerWeight {w : Vertex → ℝ} (hw : ∀ v : Vertex, p v → 0 ≤ w v)
    (hB : RootedSumLE (fun v : Vertex ↦ v.polymer) p (fun v ↦ wM(w, c.ν, Λ, v)) B) :
    RootedSumLE (fun v : Vertex ↦ v.vertexCubes Λ) p (fun v ↦ wK(w, c.ν, Λ, v))
      (polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) * B) := by
  refine hF.rootedSumLE_vertexCubes hP hγ hΛ hL hp c.ν_pos
    (fun v hv ↦ mul_nonneg (hw v hv) (Real.exp_pos _).le) ?_
  convert hB using 1
  funext v
  exact (polymerRootWeight_apply w c.ν Λ v).symm

/-- The series version of [WL] `eq:root-reduction`, with any uniform upper
bound for the sums on the right. Summability is part of both bounds. -/
theorem summable_and_tsum_polymerWeight_le {w : Vertex → ℝ}
    (hw : ∀ v : Vertex, p v → 0 ≤ w v)
    (hB : ∀ Δ₀ : (C.pi (k + 1) hk').Idx,
      (Summable fun v : {v : Vertex | Δ₀ ∈ v.polymer ∧ p v} ↦ wM(w, c.ν, Λ, v.val)) ∧
      ∑' v : {v : Vertex | Δ₀ ∈ v.polymer ∧ p v}, wM(w, c.ν, Λ, v.val) ≤ B)
    (Δ : (C.pi (k + 1) hk').Idx) :
    (Summable fun v : {v : Vertex | Δ ∈ v.vertexCubes Λ ∧ p v} ↦ wK(w, c.ν, Λ, v.val)) ∧
    ∑' v : {v : Vertex | Δ ∈ v.vertexCubes Λ ∧ p v}, wK(w, c.ν, Λ, v.val) ≤
      polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) * B := by
  refine (hF.rootedSumLE_polymerWeight hP hγ hΛ hL hp hw ?_).summable_and_tsum_le
    (fun v hv ↦ mul_nonneg (hw v hv) (Real.exp_pos _).le) Δ
  exact RootedSumLE.of_summable_tsum_le
    (fun v hv ↦ mul_nonneg (hw v hv) (Real.exp_pos _).le) hB

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
