module

public import CoreLean.WilsonLoop.Proof.ClusterValueBox
public import CoreLean.WilsonLoop.Proof.CommonPairMajorant
public import CoreLean.WilsonLoop.Proof.StepGroupPairKP
import CoreLean.WilsonLoop.Proof.ProductionReserve
import CoreLean.WilsonLoop.Proof.StepCountTotals

/-!
# The size bound for the pairs of two tori — [WL] `thm:size-bound`

[WL] `prop:torus-consistency`(iii) counts the pairs which the groups on one torus form with their
partners on a larger one. Here the count of `thm:size-bound` is made for the pair weights, with the
charged rooted totals of `eq:rooted-totals` proved instead of assumed.

## Main statements

* `DressedLoopForm.CountWeights.exists_vertexTotals_of_isVacuumBounded`: the charged vertex totals
  for arbitrary count weights, when the clusters are charged with the weights of one activity
  `Hm` with the vacuum bound of Core `lem:fluctuation-kp`.
* `StepGroup.exists_common_groupProduct_pairNorm`: one size bound for the pair weights, equal at
  each made group to the product of the box of the cluster values bounded by `‖clusterWeight P Hm‖`.
* `StepGroup.exists_common_pair_majorant_pairNorm`: the common majorant of the ordinary and the
  paired activities with this size bound.
* `StepGroup.kp_gas_pair_pairNorm`: the Kotecký–Preiss condition and the rooted sums for the pair
  norms, with the rooted totals of `StepGroup.exists_vertexTotals_pairNorm`.

## Implementation notes

By `eq:vacuum-factor-pair` a pair pays the cost of the charges twice, so the vertex totals are
taken at the cost `2 cKP r`. The cluster sum of `Hm` has the cost `cKP r`, which is at most this
(`Cubes.WeightedClusterBound.mono`), and `Cubes.collar_cost_two_mul_le_one` leaves the reserve for
the polymer count. The total `sizeBoundTotal` in the size bound depends on the constants of the
step only, not on the cover.

The statements for pairs have the same inputs, collected in the section `Pair`.

## References

[WL] `eq:polymer-activity`, `eq:group-sup`, `lem:group-weight`, `prop:rooted-sums`,
`eq:rooted-totals`, `thm:size-bound`, `eq:size-bound-new`, `lem:pair-norm`,
`prop:torus-consistency`(iii), `eq:vacuum-factor-pair`, `eq:root-bound-pair`; Core
`lem:fluctuation-kp`(iv), `eq:vacuum-activity-bound`.
-/

public section

open Finset
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

namespace StepGroup

open TermConstituent

variable {C : CubeSystem} {k : ℕ} {hk : k + 1 ≤ C.k}

/-- The charged activity of `eq:polymer-activity` is the activity with charged marked factors. -/
theorem constituentActivity_mul_sumElim {κ : Type*} {γ : κ → List (Bond C.size)} {h₀ : k ≤ C.k}
    (y : TermGroup C γ h₀ → ℝ≥0∞) (z : Multiset (TermGroup C γ h₀) → ℝ)
    (R χ : MarkedConstituent (C.pi k h₀) (C.pi (k + 1) hk) (TermGroup C γ h₀) → ℝ≥0∞)
    (v : TermConstituent γ h₀ hk) :
    constituentActivity y z R v * Sum.elim (fun _ ↦ 1) χ v =
      constituentActivity y z (fun M ↦ R M * χ M) v := by
  rcases v with (W | o) | M <;> simp [constituentActivity]

/-- The cluster bounds on the box of the values bounded by the weights of one vacuum-bounded
activity `Hm` that dominates the reference activity (Core `lem:fluctuation-kp`(iv)). -/
theorem clusterBounds_clusterValueBox_of_isVacuumBounded
    {P : Finset (Finset (C.pi (k + 1) hk).Idx)} {κv : ℝ} (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κv) {Hm H₀ : P → ℂ}
    (hHm : (C.pi (k + 1) hk).IsVacuumBounded κv Hm) (h₀ : ∀ Z, ‖H₀ Z‖ ≤ ‖Hm Z‖) :
    ClusterBounds P (clusterValueBox P fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) id
      (Cubes.clusterWeight P H₀) (fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) :=
  clusterBounds_of_weightedClusterBound P _ id _ _ κv hκ
    (fun M ↦ CubeGrid.IsVacuumBounded.weightedClusterBound hHm hP hκ M)
    (fun Γ _ ↦ Cubes.norm_clusterWeight_le h₀ Γ) fun Γ hΓ _ hx ↦ mem_clusterValueBox.1 hx Γ hΓ

end StepGroup

namespace DressedLoopForm

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {Λ : ℝ}
  [Fintype κ] {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hk : k + 1 ≤ C.k} {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  {y : TermGroup C γ t.label.ord_le → ℝ≥0∞} {z : Multiset (TermGroup C γ t.label.ord_le) → ℝ}
  {w : TermGroup C γ t.label.ord_le → ℝ} {E Q : ℝ}

open Classical in
/-- **The charged rooted totals for arbitrary count weights** ([WL] `prop:rooted-sums`,
`eq:rooted-totals`, with Core `lem:fluctuation-kp`(iv)): the vertex totals of the activities of
`CountWeights`, each marked polymer charged with the weights `φ̄ = ‖clusterWeight P Hm‖` of one
vacuum-bounded activity. The cost `u ≥ cKP r` of the charges is paid by the marked bound `hR`;
`u = 2 cKP r` is the doubled cost of `eq:vacuum-factor-pair`.

This is `CountWeights.exists_vertexTotals` with its weighted cluster bound proved. The bound `hR`
is assumed here (expected from `prop:marked-size` and `eq:vacuum-factor-pair`), as is the vacuum
bound of `Hm` (expected from Core `lem:activity-sum`(i)). -/
theorem CountWeights.exists_vertexTotals_of_isVacuumBounded (hW : F.CountWeights c y z w E Q)
    (P : Finset (Finset (C.pi (k + 1) hk).Idx)) (Hm : P → ℂ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (r r₁ u ϖ ρ S ca K J A Cβ : ℝ)
    (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hc : CountConditions c.ν Λ C.L r r₁)
    (hr : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ r) (hHm : (C.pi (k + 1) hk).IsVacuumBounded r Hm)
    (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1) (hcu : PolymerGrid.cKP r ≤ u)
    (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E) (hρ : 0 ≤ ρ) (hca : 0 ≤ ca)
    (hK : K = boxCount c.ν Λ (unitConstant Λ) C.L C.M)
    (hJ : J = polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) *
      ((C.L : ℝ) ^ 4 * Real.exp (-componentRate C.L r r₁)))
    (hA : 2 * J * ca ≤ A) (hβ : 3 * J * K ≤ Cβ)
    (hsmall : Real.exp (1 / 50) * K * E ≤ 1 / 2)
    (hQ : 0 ≤ Q) (hQS : Q ≤ 2 * S * ρ)
    (hocc : 10368 * unitConstant Λ * Real.exp (1 / 60) * S * ρ ≤ c.ν)
    (hR : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P → R v ≤
      ENNReal.ofReal (ite (v.touched = ∅) (ca * ρ) ϖ *
        Real.exp (-(markedPolymerRate r - u) * #v.polymer) *
        Real.exp (-componentRate C.L r r₁ * #(v.components.sup id)) *
        ∏ W ∈ v.touched, (y W).toReal)) :
    ∃ q, StepGroup.VertexTotals hk F P c
      (fun v ↦ StepGroup.constituentActivity y z R v * Sum.elim (fun _ ↦ 1)
        (fun M ↦ ∏ Γ ∈ M.clusters,
          StepGroup.clusterCharge (fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) Γ) v)
      q (A * ρ + Cβ * ϖ * E) (oldRootedTotal K S E ρ) := by
  obtain ⟨q, hq⟩ := hW.exists_vertexTotals P _ R r r₁ u ϖ ρ S ca K J A Cβ h hZ hP hγ hΛ hc hu
    (fun M ↦ (CubeGrid.IsVacuumBounded.weightedClusterBound hHm hP hr M).mono
      (mul_le_mul_of_nonneg_right hcu (Nat.cast_nonneg _)))
    hϖ hE hρ hca hK hJ hA hβ hsmall hQ hQS hocc hR
  exact ⟨q, by simpa only [StepGroup.constituentActivity_mul_sumElim] using hq⟩

end DressedLoopForm

namespace StepGroup

section Pair

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
  {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k}
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}

/-- The constants of the count of [WL] `thm:size-bound` are nonnegative. -/
private theorem count_constants_nonneg {ν r r₁ K J ca Cα Cβ : ℝ} (hΛ : 2 ≤ Λ) (hca : 0 ≤ ca)
    (hK : K = boxCount ν Λ (unitConstant Λ) C.L C.M)
    (hJ : J = polymerRootCount (polymerRootRate ν Λ (unitConstant Λ) C.L) *
      ((C.L : ℝ) ^ 4 * Real.exp (-componentRate C.L r r₁)))
    (hA : 2 * J * ca ≤ Cα) (hβ : 3 * J * K ≤ Cβ) : 0 ≤ K ∧ 0 ≤ Cα ∧ 0 ≤ Cβ := by
  have hK₀ : 0 ≤ K := hK.symm ▸ boxCount_nonneg _ (by linarith only [hΛ]) _ _ _
  have hJ₀ : 0 ≤ J := hJ ▸ mul_nonneg (polymerRootCount_nonneg _) (by positivity)
  exact ⟨hK₀, le_trans (by positivity) hA, le_trans (by positivity) hβ⟩

variable {ι : Type*} (H : HardCoreGas ι)
  (f : TermGroup C γ t.label.ord_le → ι) (w : ℝ≥0)
  (D : Set (TermGroup C γ t.label.ord_le)) (T : Set (Multiset (TermGroup C γ t.label.ord_le)))
  (y Y : TermGroup C γ t.label.ord_le → ℝ≥0∞) (Hm : P → ℂ)
  (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
  (r r₁ ϖ ρ S E Q ca K J Cα Cβ : ℝ)
  (hF : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
  (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
  (hc : CountConditions c.ν Λ C.L r r₁)
  (hD : ∀ W ∈ F.groups, W ∈ D → F.IsDeviationSpecies W)
  (hold : ∀ 𝔫, ∑' W, (F.deviationGroups 𝔫 ∩ D).indicator (fun W ↦ ENNReal.ofReal
    (Real.exp (F.θ W + supSizeRate * c.ν * W.2.size + extentRate c.ν Λ * W.extent)) * y W) W ≤
      ENNReal.ofReal E)
  (hprod : ∀ p, ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∈ D}.indicator (fun W ↦
    ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) *
      (Y W + ENNReal.ofReal (pairNorm ℂ w (F.subtracted W, H.activity (f W))))) W ≤
        ENNReal.ofReal Q)
  (hT : ∀ Γ ∈ T, ∀ W ∈ Γ, W ∈ D)
  (hf : ∀ Γ ∈ T, Set.InjOn f {W | W ∈ Γ})
  (hi : ∀ Γ ∈ T, ∀ W ∈ Γ, ∀ V ∈ Γ, H.Incompatible (f W) (f V) ↔ F.Incompatible W V)
  (hr : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ r) (hHm : (C.pi (k + 1) hk).IsVacuumBounded r Hm)
  (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E) (hρ : 0 ≤ ρ) (hca : 0 ≤ ca)
  (hK : K = boxCount c.ν Λ (unitConstant Λ) C.L C.M)
  (hJ : J = polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) *
    ((C.L : ℝ) ^ 4 * Real.exp (-componentRate C.L r r₁)))
  (hA : 2 * J * ca ≤ Cα) (hβ : 3 * J * K ≤ Cβ)
  (hsmall : Real.exp (1 / 50) * K * E ≤ 1 / 2)
  (hQ : 0 ≤ Q) (hQS : Q ≤ 2 * S * ρ)
  (hocc : 10368 * unitConstant Λ * Real.exp (1 / 60) * S * ρ ≤ c.ν)

include hF hZ hP hγ hΛ hc hD hold hprod hT hf hi hr hHm hϖ hE hρ hca hK hJ hA hβ hsmall hQ hQS hocc

open Classical in
/-- **The charged rooted totals for the pair weights** ([WL] `eq:rooted-totals`,
`prop:torus-consistency`(iii)): `CountWeights.exists_vertexTotals_of_isVacuumBounded` for the
weights of `DressedLoopForm.countWeights_pairNorm`, at the doubled cost `2 cKP r` of
`eq:vacuum-factor-pair`. The inputs are those of `exists_common_groupProduct_pairNorm`. -/
theorem exists_vertexTotals_pairNorm
    (hR : ∀ v, .inr v ∈ occurringVertices hk F P → R v ≤
      ENNReal.ofReal (ite (v.touched = ∅) (ca * ρ) ϖ *
        Real.exp (-(markedPolymerRate r - 2 * PolymerGrid.cKP r) * #v.polymer) *
        Real.exp (-componentRate C.L r r₁ * #(v.components.sup id)) *
        ∏ W ∈ v.touched, (D.indicator y W).toReal)) :
    ∃ q, VertexTotals hk F P c
      (fun v ↦ constituentActivity (D.indicator y)
        (T.indicator fun Γ ↦ pairNorm ℂ w (F.clusterNumber Γ, H.clusterWeight (Γ.map f))) R v *
        Sum.elim (fun _ ↦ 1)
          (fun M ↦ ∏ Γ ∈ M.clusters, clusterCharge (fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) Γ) v)
      q (Cα * ρ + Cβ * ϖ * E) (oldRootedTotal K S E ρ) := by
  have hW := DressedLoopForm.countWeights_pairNorm (c := c) H f w D T Y hD hold hprod hT hf hi
  have hr₁ : 1 ≤ r := by linarith [Real.log_nonneg one_le_two]
  have hcKP : PolymerGrid.cKP r ≤ 2 * PolymerGrid.cKP r := by
    have : 0 ≤ PolymerGrid.cKP r := by unfold PolymerGrid.cKP; positivity
    linarith
  exact hW.exists_vertexTotals_of_isVacuumBounded P Hm R r r₁ (2 * PolymerGrid.cKP r)
    ϖ ρ S ca K J Cα Cβ hF hZ hP hγ hΛ hc hr hHm (Cubes.collar_cost_two_mul_le_one hr₁) hcKP hϖ hE
    hρ hca hK hJ hA hβ hsmall hQ hQS hocc hR

variable (H₀ : P → ℂ) (h₀ : ∀ Z, ‖H₀ Z‖ ≤ ‖Hm Z‖) {τ : ℝ} (hτ : τ ≤ c.ν / C.M)

include h₀ hτ

open Classical in
/-- **[WL] `thm:size-bound` for pairs** (`prop:torus-consistency`(iii), with `lem:group-weight`,
`prop:rooted-sums`, `eq:vacuum-factor-pair` and Core `lem:fluctuation-kp`(iv)): for the pair
weights of `DressedLoopForm.countWeights_pairNorm` there is one nonnegative size bound `B` with
the cube estimate of `eq:size-bound-new`. At each made group it equals the product of the box of
the values bounded by `φ̄ = ‖clusterWeight P Hm‖`, and it bounds the product of every presentation
with cluster values in the box and dominated vertex activities.

The charged vertex totals are proved here. The following inputs are assumed.
* The bound `hR` of the marked factors before the charges, at the rate reduced by the doubled cost
  `2 cKP r`, is expected from `prop:marked-size` and `eq:vacuum-factor-pair`.
* The vacuum bound of `Hm` and the domination `h₀` are expected from Core `lem:activity-sum`(i),
  with `Hm` the supremum `H̄` of Core `lem:fluctuation-kp`(iv).
* The sums `hold`, `hprod` and the conditions `hD`, `hT`, `hf`, `hi` on the compared groups are
  those of `DressedLoopForm.countWeights_pairNorm`.
* The smallness `htot` is expected from `cor:production-bound`. -/
theorem exists_common_groupProduct_pairNorm
    (hR : ∀ v, .inr v ∈ occurringVertices hk F P → R v ≤
      ENNReal.ofReal (ite (v.touched = ∅) (ca * ρ) ϖ *
        Real.exp (-(markedPolymerRate r - 2 * PolymerGrid.cKP r) * #v.polymer) *
        Real.exp (-componentRate C.L r r₁ * #(v.components.sup id)) *
        ∏ W ∈ v.touched, (D.indicator y W).toReal))
    (htot : Cα * ρ + Cβ * ϖ * E + oldRootedTotal K S E ρ ≤ c.ν / 2) :
    ∃ B : StepGroup hk F P → ℝ, (∀ A, 0 ≤ B A) ∧
      SizeBound c.ν (extentRate c.ν Λ)
        (sizeBoundTotal c.ν (Cα * ρ) (Cβ * ϖ * E) (oldRootedTotal K S E ρ)) B ∧
      ∀ (A : StepGroup hk F P) Δ, A.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (B A) = A.groupProduct τ (A.weightProduct
          (clusterValueBox P fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) id
          (Cubes.clusterWeight P H₀)
          (constituentActivity (D.indicator y)
            (T.indicator fun Γ ↦ pairNorm ℂ w (F.clusterNumber Γ, H.clusterWeight (Γ.map f)))
            R)) ∧
        ∀ {Y' : Type*} (D' : Set Y') (ψ : Y' → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
          (u : TermConstituent γ t.label.ord_le hk → ℝ≥0∞),
          (∀ v ∈ A.vertexSet, u v ≤ constituentActivity (D.indicator y)
            (T.indicator fun Γ ↦ pairNorm ℂ w (F.clusterNumber Γ, H.clusterWeight (Γ.map f)))
            R v) →
          (∀ x ∈ D', ψ x ∈ clusterValueBox P fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) →
          A.groupProduct τ (A.weightProduct D' ψ (Cubes.clusterWeight P H₀) u) ≤
            ENNReal.ofReal (B A) := by
  obtain ⟨_, hv⟩ := exists_vertexTotals_pairNorm H f w D T y Y Hm R r r₁ ϖ ρ S E Q ca K J Cα Cβ
    hF hZ hP hγ hΛ hc hD hold hprod hT hf hi hr hHm hϖ hE hρ hca hK hJ hA hβ hsmall hQ hQS hocc hR
  obtain ⟨-, hCα, hCβ⟩ := count_constants_nonneg hΛ hca hK hJ hA hβ
  obtain ⟨hv₀, hs⟩ := clusterBounds_clusterValueBox_iff.1
    (clusterBounds_clusterValueBox_of_isVacuumBounded hP hr hHm h₀)
  exact exists_common_groupProduct_clusterValueBox hF hP hγ hΛ hτ hv₀ hs _ hv
    (mul_nonneg hCα hρ) (mul_nonneg (mul_nonneg hCβ hϖ) hE) htot

open Classical in
/-- **The common majorant of the ordinary and paired new activities** ([WL]
`prop:torus-consistency`(iii), the count leading to `eq:root-bound-pair`):
`StepGroup.exists_common_pair_majorant` with the size bound of
`StepGroup.exists_common_groupProduct_pairNorm`, under the inputs assumed there. The smallness
`htot` of that statement follows here from `hsm`.

Three further inputs are assumed. The ordinary value and each pair norm are bounded in `hb` by the
product of the box (expected from `eq:group-sup` and `lem:pair-norm`), both vanish on single
members in `hs` (expected from `sec:assembly`), and the total is small in `hsm` (expected from
`cor:production-bound` and `eq:amplitude-bound`). -/
theorem exists_common_pair_majorant_pairNorm
    (hR : ∀ v, .inr v ∈ occurringVertices hk F P → R v ≤
      ENNReal.ofReal (ite (v.touched = ∅) (ca * ρ) ϖ *
        Real.exp (-(markedPolymerRate r - 2 * PolymerGrid.cKP r) * #v.polymer) *
        Real.exp (-componentRate C.L r r₁ * #(v.components.sup id)) *
        ∏ W ∈ v.touched, (D.indicator y W).toReal))
    (z : StepGroup hk F P → ℂ) (partners : StepGroup hk F P → Set ℂ) (ρ' : ℝ≥0)
    (hs : ∀ A, A.IsSingleMember → z A = 0 ∧ ∀ x ∈ partners A, x = 0)
    (hb : ∀ A Δ, A.IsMadeAt (.inr Δ) →
      ‖z A‖ₑ ≤ A.groupProduct τ (A.weightProduct
          (clusterValueBox P fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) id
          (Cubes.clusterWeight P H₀)
          (constituentActivity (D.indicator y)
            (T.indicator fun Γ ↦ pairNorm ℂ w (F.clusterNumber Γ, H.clusterWeight (Γ.map f)))
            R)) ∧
        ∀ x ∈ partners A, ENNReal.ofReal (pairNorm ℂ ρ' (z A, x)) ≤
          A.groupProduct τ (A.weightProduct
            (clusterValueBox P fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) id
            (Cubes.clusterWeight P H₀)
            (constituentActivity (D.indicator y)
              (T.indicator fun Γ ↦ pairNorm ℂ w (F.clusterNumber Γ, H.clusterWeight (Γ.map f)))
              R)))
    (hsm : Real.exp (2 * c.ν) / c.ν *
      sizeBoundTotal c.ν (Cα * ρ) (Cβ * ϖ * E) (oldRootedTotal K S E ρ) ≤ c.ν / 32) :
    ∃ v : StepGroup hk F P → ℝ, (∀ A, ‖z A‖ ≤ v A) ∧
      (∀ A, ∀ x ∈ partners A, pairNorm ℂ ρ' (z A, x) ≤ v A) ∧
      (gas z).KP (fun A ↦ v A * Real.exp (c.ν / 32 * A.toInsertionGroup.size C.M))
        (fun A ↦ c.ν / 32 * A.toInsertionGroup.size C.M) ∧
      ∀ p (U : Set (StepGroup hk F P)), (∀ A ∈ U, A.IsSingleMember ∨ A.IsMadeAt p) →
        ∃ e ≤ 2 * (Real.exp (2 * c.ν) / c.ν *
            sizeBoundTotal c.ν (Cα * ρ) (Cβ * ϖ * E) (oldRootedTotal K S E ρ)),
          HasSum (fun A : U ↦ v A * Real.exp (c.ν / 32 * A.1.toInsertionGroup.size C.M +
            c.ν / 32 * A.1.toInsertionGroup.size C.M)) e := by
  obtain ⟨hK₀, hCα, hCβ⟩ := count_constants_nonneg hΛ hca hK hJ hA hβ
  have hα₀ : 0 ≤ Cα * ρ := mul_nonneg hCα hρ
  have hβ₀ : 0 ≤ Cβ * ϖ * E := mul_nonneg (mul_nonneg hCβ hϖ) hE
  have hO : 0 ≤ oldRootedTotal K S E ρ := oldRootedTotal_nonneg hK₀ hE (by linarith)
  have hν := c.ν_pos
  have hR₀ : 0 ≤ sizeBoundTotal c.ν (Cα * ρ) (Cβ * ϖ * E) (oldRootedTotal K S E ρ) := by
    unfold sizeBoundTotal
    positivity
  have htot := add_le_half_of_sizeBoundTotal_le hν c.ν_le_one hα₀ hβ₀ hO (by
    rw [mul_div_assoc, mul_assoc]
    linarith only [hsm, hν])
  obtain ⟨B, hB, hsize, hprodB⟩ := exists_common_groupProduct_pairNorm.{_, _, 0} H f w D T y Y Hm
    R r r₁ ϖ ρ S E Q ca K J Cα Cβ hF hZ hP hγ hΛ hc hD hold hprod hT hf hi hr hHm hϖ hE hρ hca hK
    hJ hA hβ hsmall hQ hQS hocc H₀ h₀ hτ hR htot
  exact exists_common_pair_majorant hF hγ z partners ρ' hν.le
    c.extentRate_pos.le hR₀ hB hsize hs
    (fun A Δ hΔ ↦ by
      rw [(hprodB A Δ hΔ).1]
      exact hb A Δ hΔ) hsm

open Classical in
/-- **The gas of the pairs with its totals proved** ([WL] `eq:root-bound-pair`,
`prop:torus-consistency`(iii)): `kp_gas_pair_of_vertexTotals_of_add_le` for the pair weights, with
the rooted totals of `exists_vertexTotals_pairNorm` and the fibre bound of `lem:group-weight` on the
box. Besides the inputs of `exists_vertexTotals_pairNorm` and the domination `h₀`, vanishing on
single members, the comparison `hz` with the product of the box and the smallness `hsm` are assumed
here, as in `kp_gas_pair_of_vertexTotals_of_add_le`. -/
theorem kp_gas_pair_pairNorm
    (hR : ∀ v, .inr v ∈ occurringVertices hk F P → R v ≤
      ENNReal.ofReal (ite (v.touched = ∅) (ca * ρ) ϖ *
        Real.exp (-(markedPolymerRate r - 2 * PolymerGrid.cKP r) * #v.polymer) *
        Real.exp (-componentRate C.L r r₁ * #(v.components.sup id)) *
        ∏ W ∈ v.touched, (D.indicator y W).toReal))
    (ρ' : ℝ≥0) (z z' : StepGroup hk F P → ℂ)
    (hsingle : ∀ A, A.IsSingleMember → z A = 0 ∧ z' A = 0)
    (hz : ∀ A Δ, A.IsMadeAt (.inr Δ) → ENNReal.ofReal (pairNorm ℂ ρ' (z A, z' A)) ≤
      ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M)) *
        A.groupProduct τ (A.weightProduct
          (clusterValueBox P fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) id (Cubes.clusterWeight P H₀)
          (constituentActivity (D.indicator y)
            (T.indicator fun Γ ↦ pairNorm ℂ w (F.clusterNumber Γ, H.clusterWeight (Γ.map f)))
            R)))
    {x x' : ℝ} (hx' : 0 ≤ x') (hxx' : x + x' ≤ c.ν)
    (hsm : 6 * Real.exp (2 * c.ν) / c.ν *
      sizeBoundTotal c.ν (Cα * ρ) (Cβ * ϖ * E) (oldRootedTotal K S E ρ) ≤ x) :
    (gas z).KP (fun A ↦ pairNorm ℂ ρ' (z A, z' A) * Real.exp (x' * A.toInsertionGroup.size C.M))
        (fun A ↦ x * A.toInsertionGroup.size C.M) ∧
      HasRootedSumBound c.ν (fun A ↦ pairNorm ℂ ρ' (z A, z' A))
        (6 * Real.exp (2 * c.ν) / c.ν *
          sizeBoundTotal c.ν (Cα * ρ) (Cβ * ϖ * E) (oldRootedTotal K S E ρ)) := by
  obtain ⟨_, hv⟩ := exists_vertexTotals_pairNorm H f w D T y Y Hm R r r₁ ϖ ρ S E Q ca K J Cα Cβ
    hF hZ hP hγ hΛ hc hD hold hprod hT hf hi hr hHm hϖ hE hρ hca hK hJ hA hβ hsmall hQ hQS hocc hR
  obtain ⟨-, hCα, hCβ⟩ := count_constants_nonneg hΛ hca hK hJ hA hβ
  exact kp_gas_pair_of_vertexTotals_of_add_le hF hP hγ hΛ hτ ρ' z z' hsingle hv
    (mul_nonneg hCα hρ) (mul_nonneg (mul_nonneg hCβ hϖ) hE)
    (fun A ↦ tsum_weightProduct_le_prod
      (clusterBounds_clusterValueBox_of_isVacuumBounded hP hr hHm h₀) _ A.vertexSet)
    hz hx' hxx' hsm

end Pair

end StepGroup

end CoreLean.WilsonLoop
