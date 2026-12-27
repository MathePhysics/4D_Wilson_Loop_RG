module

public import CoreLean.WilsonLoop.Proof.CubeSets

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
for the distance.

## Main definitions

* `DressedLoopForm.groupsAt`: the groups of the term with a traversal of the step `k` in an
  interval, of every species.
* `DressedLoopForm.supWeight`, `DressedLoopForm.oldSum`: the weighted supremum
  `e^{θ(W) + λ_c ν σ(W) + ν_e ext(W)} ‖Y_W‖_{(k)}` and `𝖤_k` (`eq:old-sum`).
* `CoreLean.WilsonLoop.rootRate`, `CoreLean.WilsonLoop.boxCount`: the constants `c_r` and
  `K_box` of `eq:count-constants`.
* `DressedLoopForm.memberWeight`: the weight `w(W) = ‖Y_W‖_{(k)} e^{4 ν s(W)}` of a member vertex
  (`eq:vertex-weights`); its second weight is `b(W) = ν |K(W)|`.

## Main statements

* `DressedLoopForm.IsDressed.tsum_stepNorm_cubeSet_le`,
  `DressedLoopForm.IsDressed.tsum_productionSize_cubeSet_le`: [WL] `prop:rooted-sums`(i)
  (`sorry`).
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

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {d : κ → ℕ} {π : ∀ c, UnitaryRep G (d c)}
  {γ : κ → List (Bond C.size)}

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

/-- **[WL] `prop:rooted-sums`(i), the old sum** (`sorry`): at a cube `Δ` of `π_{k+1}`,
`Σ_{W at Δ} ‖Y_W‖_{(k)} e^{(ν/16) σ(W)} ≤ K_box 𝖤_k`, the sum over the groups of the term whose
cube set contains `Δ`.  The loops are read at the steps `k` and `k + 1` (`IsStepLoops`, from
`lem:stopping-index`), with the chord–arc bound `Λ ≥ 2` of the class and `L ≥ 81 Λ`. -/
theorem tsum_stepNorm_cubeSet_le (h : F.IsDressed π c b a hG) (hk' : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    {m' : ℕ} [NeZero m'] {hm' : C.L ^ k * m' = C.size} {ℓ' : κ → Loop m'}
    (hγ' : IsStepLoops γ (C.L ^ k) m' hm' ℓ' Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hL : 81 * Λ ≤ C.L) (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' W, {W | W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (c.ν / 16 * W.2.size C.M)) * F.stepNorm W) W ≤
        ENNReal.ofReal (boxCount c.ν Λ C.L C.M) * F.oldSum c := by
  sorry

/-- **[WL] `prop:rooted-sums`(i), the production** (`sorry`): on the term without large-field
regions, at a cube `Δ` of `π_{k+1}`, `Σ_{W at Δ} S_W e^{(ν/16) σ(W)} ≤ 2 K_box C_{S'} ρ_k`, the
sum over the groups made at the step `k` (`eq:production-clause` at the traversals of the step
`k`, `b.productionBound = 2 C_{S'} ρ_k`). -/
theorem tsum_productionSize_cubeSet_le (h : F.IsDressed π c b a hG)
    (hZ : t.label.NoLargeFields) (hk' : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    {m' : ℕ} [NeZero m'] {hm' : C.L ^ k * m' = C.size} {ℓ' : κ → Loop m'}
    (hγ' : IsStepLoops γ (C.L ^ k) m' hm' ℓ' Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hL : 81 * Λ ≤ C.L) (Δ : (C.pi (k + 1) hk').Idx) :
    ∑' W, {W | W ∈ F.groups ∧ (W.1 : ℕ) + 1 = k ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk') Λ}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (c.ν / 16 * W.2.size C.M)) * F.productionSize W) W ≤
        ENNReal.ofReal (boxCount c.ν Λ C.L C.M * b.productionBound) := by
  sorry

/-- **The weight of a member vertex at its cubes** ([WL] `prop:rooted-sums`(ii), its proof):
`w(W) e^{2 b(W)} ≤ e^{1/60} e^{(ν/16) σ(W)} ‖Y_W‖_{(k)}`, since `4 ν s(W) + 2 ν |K(W)| ≤ 6 ν s(W)`
and `6 ν s(W) ≤ 1/60 + ν σ(W)/16` by `lem:cube-set-sizes`(i) and the first two conditions of
`eq:count-conditions`. -/
theorem memberWeight_mul_le (h : F.IsDressed π c b a hG) (hk' : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ ≤ C.L) {W} (hW : W ∈ F.groups) :
    F.memberWeight c hk' W *
        ENNReal.ofReal (Real.exp (2 * (c.ν * #(W.cubeSet (C.pi (k + 1) hk') Λ)))) ≤
      ENNReal.ofReal (Real.exp (1 / 60)) *
        (ENNReal.ofReal (Real.exp (c.ν / 16 * W.2.size C.M)) * F.stepNorm W) := by
  set g := C.pi (k + 1) hk'
  set σ := W.2.size C.M
  set s := W.cubeSize g (C.L ^ (k + 1)) Λ
  have hν0 := c.ν_pos.le
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hL0 : (0 : ℝ) < C.L := by linarith
  have hs : s ≤ 3000 * Λ + 3 * 10 ^ 4 * Λ * σ / C.L :=
    W.cubeSize_le hk' hγ (h.isConnected_domain W hW) hΛ (by linarith)
  have hK : (#(W.cubeSet g Λ) : ℝ) ≤ s := le_add_of_nonneg_right (by positivity)
  have hνΛ : c.ν * Λ ≤ 1 / (1.2 * 10 ^ 6) := by
    rwa [le_div_iff₀ (by positivity), mul_comm (1.2 * 10 ^ 6 : ℝ), ← mul_assoc,
      ← le_div_iff₀ (by norm_num)] at hν
  have hΛL : Λ / C.L ≤ 1 / (6 * 10 ^ 6) := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]
    linarith
  have hνσ : 0 ≤ c.ν * σ := mul_nonneg hν0 (by linarith [W.2.one_le_size C.M])
  have h2 : c.ν * σ * (Λ / C.L) ≤ c.ν * σ * (1 / (6 * 10 ^ 6)) :=
    mul_le_mul_of_nonneg_left hΛL hνσ
  have h1 : c.ν * s ≤ 3000 * (c.ν * Λ) + 3 * 10 ^ 4 * (c.ν * σ * (Λ / C.L)) :=
    calc c.ν * s ≤ c.ν * (3000 * Λ + 3 * 10 ^ 4 * Λ * σ / C.L) :=
          mul_le_mul_of_nonneg_left hs hν0
      _ = _ := by ring
  have hK' : c.ν * #(W.cubeSet g Λ) ≤ c.ν * s := mul_le_mul_of_nonneg_left hK hν0
  have hexp : 4 * c.ν * s + 2 * (c.ν * #(W.cubeSet g Λ)) ≤ 1 / 60 + c.ν / 16 * σ := by
    linarith
  rw [memberWeight, mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
    ← Real.exp_add]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp)) _

/-- **[WL] `prop:rooted-sums`(ii)**: the member vertices at a cube `Δ` of `π_{k+1}` satisfy
`Σ_{W at Δ} w(W) e^{2 b(W)} ≤ e^{1/60} K_box 𝖤_k`, under the first two conditions of
`eq:count-conditions`, `ν ≤ 1 / (1.2 · 10⁶ Λ̄)` and `L ≥ 6 · 10⁶ Λ̄ u_⋆`. -/
theorem tsum_memberWeight_cubeSet_le (h : F.IsDressed π c b a hG) (hk' : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    {m' : ℕ} [NeZero m'] {hm' : C.L ^ k * m' = C.size} {ℓ' : κ → Loop m'}
    (hγ' : IsStepLoops γ (C.L ^ k) m' hm' ℓ' Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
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
          exact h.memberWeight_mul_le hk' hγ hΛ hν hL hW.1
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
        exact h.tsum_stepNorm_cubeSet_le hk' hγ hγ' hΛ (by linarith) Δ

end IsDressed

end DressedLoopForm

end CoreLean.WilsonLoop
