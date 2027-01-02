module

public import CoreLean.WilsonLoop.Proof.PolymerExponent

/-!
# Real weights of polymer vertices — [WL] `eq:vertex-weights`

## Main statements

* `StepGroup.prod_clusterCharge_eq_ofReal` identifies the cluster product of
  `lem:group-weight` with the image of the real product in `eq:polymer-activity`.
* `DressedLoopForm.IsDressed.exists_polymerWeight_majorant` supplies one real weight
  for both the polymer part of `eq:rooted-totals` and the pointwise estimate after
  `eq:root-reduction`.

## Implementation notes

The weight uses the explicit bound on the activity before the cluster factors.
Thus the lower comparison only needs monotonicity in that activity. The upper
comparison uses `polymerWeight_mul_exp_le` at the same occurring vertex.

## References

[WL] `eq:vertex-constants`, `eq:polymer-activity`, `eq:vertex-weights`,
`lem:group-weight`, `prop:rooted-sums`(iv),(v), `eq:root-reduction`, `eq:rooted-totals`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- The cluster factors in [WL] `lem:group-weight` are the image of the product of
`ξ` in `eq:polymer-activity`. Each retained cluster contributes once, with its full
multiset of polymers in the argument of `ξ`. -/
theorem StepGroup.prod_clusterCharge_eq_ofReal {C : CubeSystem} {k : ℕ} {hk : k + 1 ≤ C.k}
    {B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ}
    (T : Finset (Multiset (Finset (C.pi (k + 1) hk).Idx))) (hB : ∀ Γ ∈ T, 0 ≤ B Γ) :
    ∏ Γ ∈ T, clusterCharge B Γ =
      ENNReal.ofReal (∏ Γ ∈ T, Cubes.linkArgument B Γ * Real.exp (Cubes.linkArgument B Γ)) := by
  rw [ENNReal.ofReal_prod_of_nonneg fun Γ hΓ ↦
    mul_nonneg (Cubes.linkArgument_nonneg (hB Γ hΓ)) (Real.exp_pos _).le]
  rfl

open Classical in
/-- **The polymer weight of [WL] `eq:vertex-weights` for the rooted totals.**
Given an upper bound on `R` by `eq:polymer-activity` before the cluster factors,
one nonnegative real weight majorises the polymer factor of `lem:group-weight`
and satisfies the display after `eq:root-reduction` on all occurring polymer vertices.
The amplitude is `α` without touched members and `ϖ` otherwise. The estimate keeps
the member product of `prop:rooted-sums`(iv),(v) with arbitrary weights `y` in both cases. -/
theorem DressedLoopForm.IsDressed.exists_polymerWeight_majorant_of_weight_le
    {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
    {γ : κ → List (Bond C.size)} {k : ℕ} (hk : k + 1 ≤ C.k)
    {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
    (F : DressedLoopForm t γ (d := d)) (P : Finset (Finset (C.pi (k + 1) hk).Idx))
    {Λ : ℝ} (c : DressedLoopConstants Λ) {π : ∀ i, UnitaryRep G (d i)}
    {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ) (α ϖ r u κ' : ℝ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hα : 0 ≤ α) (hϖ : 0 ≤ ϖ) (hB : ∀ Γ, 0 ≤ B Γ)
    (y : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (hR : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
      R v ≤ ENNReal.ofReal ((if v.touched = ∅ then α else ϖ) * Real.exp (-(r - u) * #v.polymer) *
        Real.exp (-κ' * #(v.components.sup id)) * ∏ W ∈ v.touched, (y W).toReal)) :
    ∃ w : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ,
      ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
      0 ≤ w v ∧
      ENNReal.ofReal (Real.exp (4 * c.ν * v.polymerCubeSize Λ)) *
        (R v * ∏ Γ ∈ v.clusters, StepGroup.clusterCharge B Γ) ≤ ENNReal.ofReal (w v) ∧
      w v * Real.exp (2 * (c.ν * #(v.vertexCubes Λ)) + v.rootCharge c.ν) ≤
        Cubes.polymerMajorant B 0 c.ν (if v.touched = ∅ then α else ϖ) r u κ'
          v.polymer (v.components.sup id) v.clusters ∅ *
        ∏ W ∈ v.touched, (y W).toReal *
          Real.exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size) := by
  let activity (v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le)) :=
    (if v.touched = ∅ then α else ϖ) * Real.exp (-(r - u) * #v.polymer) *
      Real.exp (-κ' * #(v.components.sup id)) * ∏ W ∈ v.touched, (y W).toReal
  refine ⟨fun v ↦ Real.exp (4 * c.ν * v.polymerCubeSize Λ) *
    (activity v * ∏ Γ ∈ v.clusters, Cubes.linkArgument B Γ * Real.exp (Cubes.linkArgument B Γ)),
    fun v hv ↦ ?_⟩
  have ha : 0 ≤ if v.touched = ∅ then α else ϖ := by split <;> assumption
  have hact : 0 ≤ activity v :=
    mul_nonneg (mul_nonneg (mul_nonneg ha (Real.exp_pos _).le) (Real.exp_pos _).le)
      (prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  refine ⟨mul_nonneg (Real.exp_pos _).le (mul_nonneg hact ?_), ?_, ?_⟩
  · exact prod_nonneg fun Γ _ ↦
      mul_nonneg (Cubes.linkArgument_nonneg (hB Γ)) (Real.exp_pos _).le
  · rw [StepGroup.prod_clusterCharge_eq_ofReal _ (fun Γ _ ↦ hB Γ),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hact]
    exact mul_le_mul' le_rfl (mul_le_mul' (hR v hv) le_rfl)
  · rw [mul_right_comm, ← Real.exp_add, ← add_assoc]
    exact hF.polymerWeight_mul_exp_le hP hγ hΛ hν hL hv B (fun W ↦ (y W).toReal)
      r u κ' ha hB (fun _ _ ↦ ENNReal.toReal_nonneg)

open Classical in
/-- A real polymer majorant in [WL] `eq:vertex-weights` with the step norms. -/
theorem DressedLoopForm.IsDressed.exists_polymerWeight_majorant
    {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
    {γ : κ → List (Bond C.size)} {k : ℕ} (hk : k + 1 ≤ C.k)
    {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
    (F : DressedLoopForm t γ (d := d)) (P : Finset (Finset (C.pi (k + 1) hk).Idx))
    {Λ : ℝ} (c : DressedLoopConstants Λ) {π : ∀ i, UnitaryRep G (d i)}
    {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ) (α ϖ r u κ' : ℝ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hα : 0 ≤ α) (hϖ : 0 ≤ ϖ) (hB : ∀ Γ, 0 ≤ B Γ)
    (hR : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
      R v ≤ ENNReal.ofReal ((if v.touched = ∅ then α else ϖ) * Real.exp (-(r - u) * #v.polymer) *
        Real.exp (-κ' * #(v.components.sup id)) * ∏ W ∈ v.touched, (F.stepNorm W).toReal)) :
    ∃ w : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ,
      ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
      0 ≤ w v ∧
      ENNReal.ofReal (Real.exp (4 * c.ν * v.polymerCubeSize Λ)) *
        (R v * ∏ Γ ∈ v.clusters, StepGroup.clusterCharge B Γ) ≤ ENNReal.ofReal (w v) ∧
      w v * Real.exp (2 * (c.ν * #(v.vertexCubes Λ)) + v.rootCharge c.ν) ≤
        Cubes.polymerMajorant B 0 c.ν (if v.touched = ∅ then α else ϖ) r u κ'
          v.polymer (v.components.sup id) v.clusters ∅ *
        ∏ W ∈ v.touched, (F.stepNorm W).toReal *
          Real.exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size) :=
  DressedLoopForm.IsDressed.exists_polymerWeight_majorant_of_weight_le hk F P c B α ϖ r u κ' R
    hF hP hγ hΛ hν hL hα hϖ hB F.stepNorm hR

end CoreLean.WilsonLoop
