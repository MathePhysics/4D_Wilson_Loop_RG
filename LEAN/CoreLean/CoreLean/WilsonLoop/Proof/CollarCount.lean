module

public import CoreLean.WilsonLoop.Proof.CollarCountPair
public import CoreLean.WilsonLoop.Proof.GroupProductionSize
public import CoreLean.WilsonLoop.Proof.ProductionConstant
public import CoreLean.WilsonLoop.Proof.StepCountTotals

/-!
# The count at a new region — [WL] `prop:collar-count`

On a term with a new large-field region, a polymer vertex without members has the amplitude
`α = c_a ρ_k` only if its polymer has no cube in the collar `𝒩_{k+1}`. Otherwise its amplitude
is `α' = b_k / ε_H`. This adds the total `E'_α = C'_α α'` of `eq:collar-total` to those of
`eq:rooted-totals`.

## Main statements

* `DressedLoopForm.IsDressed.exists_rootedTotals_collar`: the rooted totals with the two
  amplitudes, `2Jα + 2Jα' + 3JKϖE` for the polymer vertices and `E_o` for the others.
* `DressedLoopForm.IsDressed.exists_sizeBound_collar`: the cube estimate with the bracket of
  `eq:collar-count`.
* `DressedLoopForm.IsDressed.exists_sizeBound_and_prodSize_le_collar`: the same products also
  bound the sizes of the insertions after the flat subtraction.

## Implementation notes

`J` is `C_root L⁴ e^{-κ'}` and `K` is the box count, so `2J` is the constant `C'_α` of
`eq:collar-total`. The set `𝒩` is arbitrary, and with `𝒩 = ∅` the amplitude `α'` does not occur.
The rooted totals are the case `IsDressed.countWeights` of
`CountWeights.exists_vertexTotals_collar`, which holds for arbitrary weights of the members and
occurrences.
`Cubes.rootedSumLE_collar` has the totals `E_α`, `E'_α` of the two classes separately, for an
abstract set of polymer vertices; here they enter the rooted totals of the groups.

The amplitude `ϖ` of the vertices with members is separate from `α'`. In [WL] it is
`b_k / min(ε_H, r_α)` (`sec:count`), while `eq:collar-total` has `b_k / ε_H` for the vertices at the
collar.

The old term has no large-field regions (`hZ`), as in [WL] `sec:new-region`: the region is new at
the step `k + 1`, and the members and occurrences are those of the flat step.

The groups are those of `StepGroup`. The collar occurrences `𝒦'_v`, which are a further datum of a
polymer vertex in [WL] with the charges `ξ'`, are not a separate datum of `StepGroup`. If `V` is the
extension by zero of the activities of the term with the region (`Cubes.extendActivity`) and `V₀`
are the reference data of the term without regions, they are among the links
(`CubeGrid.IsVacuumBounded.hasSum_linkExpansion_of_subset`), and the count includes them.

Still open for `prop:collar-count` are the exterior tensors, which are not represented in
`StepGroup`, the suprema on the domain of each group, and the bounds of the marked activities. The
amplitude `α'` is free, so it can include the number of centres of an exterior tensor. The suprema
here are over one arbitrary set `D` for all groups, whose points can include the outer fields; [WL]
takes the collar space on `X_𝒢` for the group `𝒢`.

## References

[WL] `eq:collar-total`, `prop:collar-count`, `eq:collar-count`, `prop:rooted-sums`(iv), (v),
`eq:rooted-totals`, `thm:size-bound`, `cor:production-bound`, `prop:marked-size`,
`prop:collar-size`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

-- The bound of the marked factors with the two amplitudes, written out in the statements.
local notation "collarActivity[" F ", " L ", " r ", " r₁ ", " u ", " 𝒩 ", " α ", " α' ", " ϖ ", "
    v "]" =>
  ENNReal.ofReal
    (ite (MarkedConstituent.touched v = ∅)
        (ite (Disjoint (MarkedConstituent.polymer v) 𝒩) α α') ϖ *
      Real.exp (-(markedPolymerRate r - u) * #(MarkedConstituent.polymer v)) *
      Real.exp (-componentRate L r r₁ * #(Finset.sup (MarkedConstituent.components v) id)) *
      ∏ W ∈ MarkedConstituent.touched v, ENNReal.toReal (DressedLoopForm.stepNorm F W))

namespace DressedLoopForm.IsDressed

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
  {γ : κ → List (Bond C.size)} {k : ℕ} (hk : k + 1 ≤ C.k)
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) (P : Finset (Finset (C.pi (k + 1) hk).Idx))
  {Λ : ℝ} (c : DressedLoopConstants Λ) {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  (𝒩 : Finset (C.pi (k + 1) hk).Idx) (r r₁ α α' ϖ E J K S ρ : ℝ)

variable (hF : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
  (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
  (hc : CountConditions c.ν Λ C.L r r₁)
  (hα : 0 ≤ α) (hα' : 0 ≤ α') (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E)
  (hold : F.oldSum c ≤ ENNReal.ofReal E)
  (hK : K = boxCount c.ν Λ (unitConstant Λ) C.L C.M)
  (hJ : J = polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) *
    ((C.L : ℝ) ^ 4 * Real.exp (-componentRate C.L r r₁)))
  (hsmall : Real.exp (1 / 50) * K * E ≤ 1 / 2)
  (hb : 0 ≤ b.productionBound) (hprod : b.productionBound ≤ 2 * S * ρ)
  (hocc : 10368 * unitConstant Λ * Real.exp (1 / 60) * S * ρ ≤ c.ν)

include hF hZ hP hγ hΛ hc hα hα' hϖ hE hold hK hJ hsmall hb hprod hocc

open Classical in
/-- **The rooted totals at a new region** ([WL] `prop:rooted-sums`(iv), (v), `eq:collar-total`,
in the proof of `prop:collar-count`). The polymer vertices without members have the amplitude `α`
if their polymer is disjoint from `𝒩` and `α'` otherwise, those with members have `ϖ`. Their
totals are `E_α = 2Jα`, `E'_α = 2Jα'` and `E_β = 3JKϖE`; the members and occurrences have
`E_o`. The bound `hR` of the marked factors, the marked activities times the reference
exponentials, is assumed here: for the activities it is expected from `prop:marked-size` away from
the collar and from `prop:collar-size` at it, and the factor `e^{u #M}` pays for the exponentials
(Core `lem:fluctuation-kp`(ii)). -/
theorem exists_rootedTotals_collar (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞) (u : ℝ)
    (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hR : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
      R v ≤ collarActivity[F, C.L, r, r₁, u, 𝒩, α, α', ϖ, v]) :
    ∃ w, StepGroup.RootedTotals hk F P c B R w
      (2 * J * α + 2 * J * α' + 3 * J * K * ϖ * E) (oldRootedTotal K S E ρ) := by
  obtain ⟨q, hq⟩ := (hF.countWeights hZ hold).exists_vertexTotals_collar B R 𝒩 r r₁ u α α' ϖ ρ S
    K J hF hZ hP hγ hΛ hc hu hB hα hα' hϖ hE hK hJ hsmall hb hprod hocc hR
  exact ⟨q, (StepGroup.rootedTotals_iff ..).mpr
    (by rw [StepGroup.vertexActivity_eq_constituentActivity]; exact hq)⟩

variable (htot : 2 * J * α + 2 * J * α' + 3 * J * K * ϖ * E + oldRootedTotal K S E ρ ≤ c.ν / 2)
  {τ : ℝ} (hτ : τ ≤ c.ν / C.M) {X : Type*} {D : Set X}
  {H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞}
  (V : X → P → ℂ) (V₀ : P → ℂ) (hr : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ r)
  (h₀ : (C.pi (k + 1) hk).IsVacuumBounded r V₀)
  (hD : ∀ x ∈ D, (C.pi (k + 1) hk).IsVacuumBounded r (V x))
  (hH : open Classical in ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P → ∀ x ∈ D,
    H v x ≤ collarActivity[F, C.L, r, r₁, PolymerGrid.cKP r, 𝒩, α, α', ϖ, v])

include htot hτ hr h₀ hD hH

open Classical in
/-- **The count at a new region** ([WL] `prop:collar-count`, `eq:collar-count`) for the groups of
`StepGroup`, without exterior tensors. If the four totals sum to at most `ν / 2`, there are real
products `P(𝒢)` of `eq:group-product` which satisfy the cube estimate with the bracket of
`eq:collar-count`. The clusters are those of the vacuum activities `V x` at the points `x` of `D`
and of the reference data `V₀`, on one family `P`. For the term with the region, `V x` is the
extension by zero of its activities and `V₀` the data of the term without regions; the links then
contain the collar occurrences.

`H` is the marked activity times the reference exponential `e^{-Ψ₀(M)}`. Its bound `hH` is assumed
here: for the activity it is expected from `prop:marked-size` away from `𝒩` and from
`prop:collar-size` at it, and the factor `e^{u #M}`, `u = c_KP(r)`, pays for the exponential
(Core `lem:fluctuation-kp`(ii)). -/
theorem exists_sizeBound_collar :
    ∃ f : StepGroup hk F P → ℝ, (∀ g, 0 ≤ f g) ∧
      (∀ g Δ, g.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (f g) = g.groupProduct τ (g.factorProduct D
          (fun x ↦ Cubes.clusterWeight P (V x)) (Cubes.clusterWeight P V₀) H)) ∧
      StepGroup.SizeBound c.ν (extentRate c.ν Λ)
        (sizeBoundTotal c.ν (2 * J * α + 2 * J * α') (3 * J * K * ϖ * E)
          (oldRootedTotal K S E ρ)) f := by
  have h := exists_sizeBound_of_vacuumBounded (H := H) hk F P c r r₁ ϖ E 1 (S * ρ) (α + α') K J
    (2 * J * (α + α')) (3 * J * K) hF hZ hP hγ hΛ hc hϖ hE zero_le_one (by linarith)
    (add_nonneg hα hα') hold hK hJ le_rfl le_rfl hsmall hb (by linarith) (by linarith)
    (by rwa [oldRootedTotal_mul_one, mul_one, mul_add]) hτ V V₀ hr h₀ hD
    fun v hv x hx ↦ by
      rw [mul_one]
      exact (hH v hv x hx).trans (v.ofReal_collarAmplitude_mul_le 𝒩 _ ϖ _ _ hα hα')
  rwa [oldRootedTotal_mul_one, mul_one, mul_add] at h

open Classical in
/-- **The count at a new region with the sizes of the insertions** ([WL] `prop:collar-count`,
`cor:production-bound`), for the groups of `StepGroup`. The products of
`exists_sizeBound_collar` also bound the size of each insertion `Y g` after the flat subtraction.
A group which is not split, as the groups at the collar, has the flat value `z g = 0`.

Assumed here are the bound `hY` of the insertions (expected from `eq:group-sup`), the bound `hU` of
the transports along the traversals of a group, the bound `hz` of a flat value which is not zero by
the insertion at a point of `D`, and the bound `hH` of the marked activities times the reference
exponentials, as in `exists_sizeBound_collar`. -/
theorem exists_sizeBound_and_prodSize_le_collar
    {W : StepGroup hk F P → Type*} [∀ g, NormedAddCommGroup (W g)] [∀ g, NormedSpace ℂ (W g)]
    {Y U : ∀ g, X → W g} {z : StepGroup hk F P → ℂ}
    (hY : ∀ (g : StepGroup hk F P) Δ, g.IsMadeAt (.inr Δ) → ∀ x ∈ D,
      ‖Y g x‖ₑ ≤ g.groupProduct τ (g.factorProduct D
        (fun x ↦ Cubes.clusterWeight P (V x)) (Cubes.clusterWeight P V₀) H))
    (hU : ∀ (g : StepGroup hk F P) Δ, g.IsMadeAt (.inr Δ) → ∀ x ∈ D,
      ‖U g x‖ ≤ Real.exp (τ * (g.toInsertionGroup.traversals C.M).card))
    (hz : ∀ (g : StepGroup hk F P) Δ, g.IsMadeAt (.inr Δ) →
      z g = 0 ∨ ∃ x ∈ D, ‖z g‖ ≤ ‖Y g x‖) :
    ∃ f : StepGroup hk F P → ℝ, (∀ g, 0 ≤ f g) ∧
      StepGroup.SizeBound c.ν (extentRate c.ν Λ)
        (sizeBoundTotal c.ν (2 * J * α + 2 * J * α') (3 * J * K * ϖ * E)
          (oldRootedTotal K S E ρ)) f ∧
      (∀ (g : StepGroup hk F P) Δ, g.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (f g) = g.groupProduct τ (g.factorProduct D
          (fun x ↦ Cubes.clusterWeight P (V x)) (Cubes.clusterWeight P V₀) H)) ∧
      ∀ p (g : StepGroup hk F P), g.IsMadeAt p →
        (⨆ x ∈ D, ‖Y g x - z g • U g x‖ₑ) + ‖z g‖ₑ ≤
          ENNReal.ofReal (3 * Real.exp (c.ν * g.toInsertionGroup.size C.M) * f g) := by
  obtain ⟨B, hB, hcluster⟩ := StepGroup.exists_clusterBounds_clusterWeight P hP D V V₀ r hr h₀ hD
  have hr₁ : 1 ≤ r := by linarith [Real.log_nonneg one_le_two]
  obtain ⟨w, hw⟩ := exists_rootedTotals_collar hk F P c 𝒩 r r₁ α α' ϖ E J K S ρ hF hZ hP hγ hΛ hc
    hα hα' hϖ hE hold hK hJ hsmall hb hprod hocc B _ _ (Cubes.collar_cost_le_one hr₁) hB
    fun _ _ ↦ le_rfl
  have hK₀ : 0 ≤ K := hK.symm ▸ boxCount_nonneg _ (by linarith only [hΛ]) _ _ _
  have hJ₀ : 0 ≤ J := hJ ▸ mul_nonneg (polymerRootCount_nonneg _) (by positivity)
  exact StepGroup.exists_sizeBound_and_prodSize_le hF hP hγ hΛ hτ hcluster hH hw (by positivity)
    (by positivity) htot hY hU hz

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
