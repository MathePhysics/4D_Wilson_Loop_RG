module

public import CoreLean.WilsonLoop.Proof.InductiveStepConditions
public import CoreLean.WilsonLoop.Proof.PolymerRootedTotals
import CoreLean.WilsonLoop.Proof.RootedProductionNumbers

/-!
# The three rooted totals for arbitrary weights

## Main statements

* `DressedLoopForm.CountWeights.exists_vertexTotals` gives [WL] `eq:rooted-totals` for
  the three activities of `prop:torus-consistency`(iii) on a term without large fields.
* `Cubes.collar_cost_two_mul_le_one` allows the doubled cost of `eq:vacuum-factor-pair`.

## Implementation notes

The same cost pays both for the vacuum factor and for summing the cluster charges.
The doubled cost therefore requires a stronger numerical inequality than the two
inequalities in [WL] `prop:torus-consistency`(iii).

## References

[WL] `prop:rooted-sums`, `eq:rooted-totals`, `prop:marked-size`, `eq:vacuum-factor-pair`,
`prop:torus-consistency`(iii).
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- Even doubling the cost in both places in [WL] `prop:torus-consistency`(iii)
leaves the reserve needed for the polymer count, for every `κ ≥ 1`. -/
theorem Cubes.collar_cost_two_mul_le_one {κ : ℝ} (hκ : 1 ≤ κ) :
    (6 * Real.exp 1 + 1) * (2 * PolymerGrid.cKP κ) + 1 / 800 ≤ 1 := by
  have h : Real.exp (-4 * κ) ≤ 1 / 9 := by
    rw [show -4 * κ = -(2 * κ + 2 * κ) by ring, Real.exp_neg, ← one_div, Real.exp_add]
    have := Real.add_one_le_exp (2 * κ)
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  unfold PolymerGrid.cKP
  have h' := mul_le_mul (show 6 * Real.exp 1 + 1 ≤ 19 by linarith [Real.exp_one_lt_three])
    h (Real.exp_pos _).le (by norm_num)
  linarith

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
/-- **[WL] `eq:rooted-totals` for arbitrary count weights.** On occurring vertices the
two polymer classes cost at most `A ρ + Cβ ϖ E`, the old members and occurrences together
at most `exp(1/60) K E + 6 K S ρ`. For pairs, the bound `hR` before the carried clusters
is assumed here (expected from `prop:marked-size` and `eq:vacuum-factor-pair` as in
`prop:torus-consistency`(iii)). The weighted cluster bound `hB` is assumed here
(expected from Core `lem:fluctuation-kp`(iv)). -/
theorem CountWeights.exists_vertexTotals (hW : F.CountWeights c y z w E Q)
    (P : Finset (Finset (C.pi (k + 1) hk).Idx))
    (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (r r₁ u ϖ ρ S ca K J A Cβ : ℝ)
    (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hc : CountConditions c.ν Λ C.L r r₁)
    (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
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
      (StepGroup.constituentActivity y z fun M ↦
        R M * ∏ Γ ∈ M.clusters, StepGroup.clusterCharge B Γ)
      q (A * ρ + Cβ * ϖ * E) (oldRootedTotal K S E ρ) := by
  have hΛ₀ : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hdecay := hc.pow_mul_exp_le
  rw [show (1.6 : ℝ) * 10 ^ 5 = 160000 by norm_num] at hdecay
  obtain ⟨q, hq⟩ := IsDressed.exists_vertexTotals_of_polymer_le hk F P c B (ca * ρ) ϖ
    (markedPolymerRate r) u (componentRate C.L r r₁) E hW R h hP hγ hZ hΛ hc.ν_le hc.le_L
    hc.ten_le_markedPolymerRate hdecay hu hB (mul_nonneg hca hρ) hϖ hE (hK ▸ hsmall) hQ
    (occurrence_condition_of_le (unitConstant_pos hΛ₀).le hQS hocc) hR
  rw [← hK] at hq
  have hK₀ : 0 ≤ K := hK.symm ▸ boxCount_nonneg _ hΛ₀.le _ _ _
  refine ⟨q, { hq with
    free := ?_
    dependent := fun Δ s hs ↦
      (hq.dependent Δ s hs).trans (dependentRootedTotal_le_oldRootedTotal hK₀ hQS) }⟩
  intro Δ s hs
  refine (hq.free Δ s hs).trans ?_
  calc
    _ = 2 * J * ca * ρ + 3 * J * K * ϖ * E := by rw [hJ]; ring
    _ ≤ _ := by gcongr

end DressedLoopForm

end CoreLean.WilsonLoop
