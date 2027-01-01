module

public import CoreLean.WilsonLoop.Proof.CrossWrappingRun
public import CoreLean.WilsonLoop.Proof.InductiveStepConditions
public import CoreLean.WilsonLoop.Proof.InductiveStepData
public import CoreLean.WilsonLoop.Proof.PolymerRootedTotals
import CoreLean.WilsonLoop.Proof.RootedProductionNumbers
public import CoreLean.WilsonLoop.Proof.UniformClusterWeights

/-!
# The three rooted totals of the flat step — [WL] `eq:rooted-totals`

## Main definition

* `DressedLoopForm.polymerActivityBound` bounds the marked factor of
  `eq:polymer-activity` before the charges for the carried clusters.

## Main statements

* `DressedLoopForm.IsDressed.exists_rootedTotals_of_countConditions` gives one weight for
  the polymer, member and occurrence vertices with totals `E_α + E_β` and `E_o`.
* `DressedLoopForm.IsDressed.exists_sizeBound_of_countConditions` gives the real products
  of `eq:group-product` and the cube estimate of `eq:size-bound-new`.
* `DressedLoopForm.IsDressed.exists_sizeBound_of_vacuumBounded` takes the cluster weights
  of vacuum activities and a pointwise bound for the marked activities.
* `ParameterConstants.ChainRunSetting.IsInductiveStepSetting.exists_sizeBound_of_isFullyDressed`
  proves the cube estimate on a flat term given a fully dressed form with
  `ControlsProductionSize`.
* `ParameterConstants.ChainRunSetting.InductiveStepData.exists_sizeBound_oldForm`
  applies this estimate to a flat old term with the bounds of the run.

## Implementation notes

`K` is the box count, `J` is the common factor `C_root L⁴ exp(-κ')` of the two polymer
coefficients. We allow upper bounds for both coefficients and for the old production.
The cluster cost `u` in the activity is separate from the unit constant `u_⋆` of the count.
All vertex estimates here are restricted to vertices occurring in groups of the step.

## References

[WL] `eq:marked-size-constants`, `eq:marked-size-ca`, `eq:polymer-activity`, `eq:count-constants`,
`eq:count-conditions`, `prop:rooted-sums`, `thm:size-bound`, `eq:rooted-totals`,
`lem:cross-wrapping`, `sec:assembly`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- The shell count `C_root` of [WL] `eq:count-constants` is nonnegative at every rate. -/
theorem polymerRootCount_nonneg (r : ℝ) : 0 ≤ polymerRootCount r :=
  tsum_nonneg fun _ ↦ by positivity

-- Expand the expression in the public hypotheses so they keep their original types,
-- including the parameter `L` of the run in the two induction statements.
local notation "activity[" F ", " L ", " r ", " r₁ ", " u ", " ϖ ", " ρ ", " ca ", " v "]" =>
  ENNReal.ofReal (ite (MarkedConstituent.touched v = ∅) (ca * ρ) ϖ *
    Real.exp (-(markedPolymerRate r - u) * #(MarkedConstituent.polymer v)) *
    Real.exp (-componentRate L r r₁ * #(Finset.sup (MarkedConstituent.components v) id)) *
    ∏ W ∈ MarkedConstituent.touched v, ENNReal.toReal (DressedLoopForm.stepNorm F W))

open Classical in
/-- The bound of [WL] `eq:polymer-activity` before the cluster factors, with cluster cost
`u` in place of `PolymerGrid.cKP r`. Count the cubes of the union of the components.
With no touched members the prefactor is `ca * ρ` and the product is one. Otherwise the
prefactor is `ϖ` and each touched member contributes its step norm. -/
noncomputable def DressedLoopForm.polymerActivityBound {C : CubeSystem}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
    {k N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
    (F : DressedLoopForm t γ (d := d)) {hk : k + 1 ≤ C.k} (r r₁ u ϖ ρ ca : ℝ)
    (v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le)) : ℝ≥0∞ :=
  activity[F, C.L, r, r₁, u, ϖ, ρ, ca, v]

namespace DressedLoopForm.IsDressed

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
  {γ : κ → List (Bond C.size)} {k : ℕ} (hk : k + 1 ≤ C.k)
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) (P : Finset (Finset (C.pi (k + 1) hk).Idx))
  {Λ : ℝ} (c : DressedLoopConstants Λ) {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ)
  (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
  (r r₁ u ϖ E ρ S ca K J A Cβ : ℝ)
  (hF : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
  (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
  (hc : CountConditions c.ν Λ C.L r r₁)
  (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
  (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
  (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E) (hρ : 0 ≤ ρ)

include hF hZ hP hγ hΛ hc hϖ hE hρ

include hu hB in
open Classical in
/-- **The three totals of [WL] `eq:rooted-totals` on the flat term.** Under
`eq:count-conditions` and the smallness assumptions of `prop:rooted-sums`(iii),(v), the
polymer vertices cost at most `A ρ + Cβ ϖ E`, and the members and occurrences together cost
at most `exp(1/60) K E + 6 K S ρ`. The same weight majorises all three kinds of vertex.
We retain the sign condition on `S` of the step, though only the production bound and the
occurrence condition on `S ρ` are needed here. -/
theorem exists_rootedTotals_of_countConditions
    (_hS : 0 ≤ S) (hca : 0 ≤ ca)
    (hold : F.oldSum c ≤ ENNReal.ofReal E)
    (hK : K = boxCount c.ν Λ (unitConstant Λ) C.L C.M)
    (hJ : J = polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) *
      ((C.L : ℝ) ^ 4 * Real.exp (-componentRate C.L r r₁)))
    (hA : 2 * J * ca ≤ A) (hβ : 3 * J * K ≤ Cβ)
    (hsmall : Real.exp (1 / 50) * K * E ≤ 1 / 2)
    (hb : 0 ≤ b.productionBound) (hprod : b.productionBound ≤ 2 * S * ρ)
    (hocc : 10368 * unitConstant Λ * Real.exp (1 / 60) * S * ρ ≤ c.ν)
    (hR : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
      R v ≤ activity[F, C.L, r, r₁, u, ϖ, ρ, ca, v]) :
    ∃ w, StepGroup.RootedTotals hk F P c B R w
      (A * ρ + Cβ * ϖ * E) (oldRootedTotal K S E ρ) := by
  change ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
    R v ≤ F.polymerActivityBound r r₁ u ϖ ρ ca v at hR
  have hΛ₀ : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hdecay := hc.pow_mul_exp_le
  rw [show (1.6 : ℝ) * 10 ^ 5 = 160000 by norm_num] at hdecay
  obtain ⟨w, hw⟩ := exists_rootedTotals_of_polymer_le hk F P c B (ca * ρ) ϖ
    (markedPolymerRate r) u (componentRate C.L r r₁) E R hF hP hγ hZ hΛ hc.ν_le hc.le_L
    hc.ten_le_markedPolymerRate hdecay hu hB (mul_nonneg hca hρ) hϖ hE hold
    (hK ▸ hsmall) hb (occurrence_condition_of_le (unitConstant_pos hΛ₀).le hprod hocc) hR
  rw [← hK] at hw
  have hK₀ : 0 ≤ K := hK.symm ▸ boxCount_nonneg _ hΛ₀.le _ _ _
  refine ⟨w, { hw with
    free := ?_
    dependent := fun Δ s hs ↦
      (hw.dependent Δ s hs).trans (dependentRootedTotal_le_oldRootedTotal hK₀ hprod) }⟩
  intro Δ s hs
  refine (hw.free Δ s hs).trans ((freeRootedTotal_le (polymerRootCount_nonneg _)
    (by positivity) (le_refl (ca * ρ))).trans ?_)
  calc
    _ = 2 * J * ca * ρ + 3 * J * K * ϖ * E := by rw [hJ]; ring
    _ ≤ _ := by gcongr

variable (hS : 0 ≤ S) (hca : 0 ≤ ca)
  (hold : F.oldSum c ≤ ENNReal.ofReal E)
  (hK : K = boxCount c.ν Λ (unitConstant Λ) C.L C.M)
  (hJ : J = polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) *
    ((C.L : ℝ) ^ 4 * Real.exp (-componentRate C.L r r₁)))
  (hA : 2 * J * ca ≤ A) (hβ : 3 * J * K ≤ Cβ)
  (hsmall : Real.exp (1 / 50) * K * E ≤ 1 / 2)
  (hb : 0 ≤ b.productionBound) (hprod : b.productionBound ≤ 2 * S * ρ)
  (hocc : 10368 * unitConstant Λ * Real.exp (1 / 60) * S * ρ ≤ c.ν)
  (hR : open Classical in ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
    R v ≤ activity[F, C.L, r, r₁, u, ϖ, ρ, ca, v])
  {τ : ℝ} {X : Type*} {D : Set X}
  {H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞}

include hS hca hold hK hJ hA hβ hsmall hb hprod hocc

include hu hB hR in
/-- **[WL] `eq:size-bound-new` from the count conditions.** If the three totals sum to at most
`ν/2`, the cluster bounds for the same `B` and the comparison of the marked activities with
`R` give nonnegative real products agreeing with `eq:group-product` on groups made at cubes. -/
theorem exists_sizeBound_of_countConditions
    (htot : A * ρ + Cβ * ϖ * E + oldRootedTotal K S E ρ ≤ c.ν / 2)
    (hτ : τ ≤ c.ν / C.M)
    {φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
    {φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
    (hcluster : StepGroup.ClusterBounds P D φ φ₀ B)
    (hH : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P → ∀ x ∈ D, H v x ≤ R v) :
    ∃ f : StepGroup hk F P → ℝ, (∀ g, 0 ≤ f g) ∧
      (∀ g Δ, g.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (f g) = g.groupProduct τ (g.factorProduct D φ φ₀ H)) ∧
      StepGroup.SizeBound c.ν (extentRate c.ν Λ)
        (sizeBoundTotal c.ν (A * ρ) (Cβ * ϖ * E) (oldRootedTotal K S E ρ)) f := by
  change ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P →
    R v ≤ F.polymerActivityBound r r₁ u ϖ ρ ca v at hR
  obtain ⟨w, hw⟩ := exists_rootedTotals_of_countConditions hk F P c B R r r₁ u ϖ E ρ S ca K J A Cβ
    hF hZ hP hγ hΛ hc hu hB hϖ hE hρ hS hca hold hK hJ hA hβ hsmall hb hprod hocc hR
  have hK₀ : 0 ≤ K := hK.symm ▸ boxCount_nonneg _ (by linarith only [hΛ]) _ _ _
  have hJ₀ : 0 ≤ J := by
    rw [hJ]
    exact mul_nonneg (polymerRootCount_nonneg _) (by positivity)
  have hA₀ : 0 ≤ A := le_trans (by positivity) hA
  have hβ₀ : 0 ≤ Cβ := le_trans (by positivity) hβ
  exact StepGroup.exists_sizeBound_of_rootedSumLE hF hP hγ hΛ hτ hcluster hH hw
    (mul_nonneg hA₀ hρ) (mul_nonneg (mul_nonneg hβ₀ hϖ) hE) htot

open Classical in
/-- **[WL] `thm:size-bound` on the flat term with vacuum cluster weights.** The vacuum bounds
at the reference point and on `D` supply the common cluster majorant. For the marked factors
it suffices to check `eq:polymer-activity` before the cluster charges at each point of `D`. -/
theorem exists_sizeBound_of_vacuumBounded
    (htot : A * ρ + Cβ * ϖ * E + oldRootedTotal K S E ρ ≤ c.ν / 2)
    (hτ : τ ≤ c.ν / C.M) (V : X → P → ℂ) (V₀ : P → ℂ)
    (hr : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ r)
    (h₀ : (C.pi (k + 1) hk).IsVacuumBounded r V₀)
    (hD : ∀ x ∈ D, (C.pi (k + 1) hk).IsVacuumBounded r (V x))
    (hH : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P → ∀ x ∈ D,
      H v x ≤ activity[F, C.L, r, r₁, PolymerGrid.cKP r, ϖ, ρ, ca, v]) :
    ∃ f : StepGroup hk F P → ℝ, (∀ g, 0 ≤ f g) ∧
      (∀ g Δ, g.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (f g) = g.groupProduct τ (g.factorProduct D
          (fun x ↦ Cubes.clusterWeight P (V x)) (Cubes.clusterWeight P V₀) H)) ∧
      StepGroup.SizeBound c.ν (extentRate c.ν Λ)
        (sizeBoundTotal c.ν (A * ρ) (Cβ * ϖ * E) (oldRootedTotal K S E ρ)) f := by
  obtain ⟨B, hB, hcluster⟩ := StepGroup.exists_clusterBounds_clusterWeight P hP D V V₀ r hr h₀ hD
  have hr₁ : 1 ≤ r := by
    have h := hc.ten_le_markedPolymerRate
    unfold markedPolymerRate at h
    linarith only [h]
  exact exists_sizeBound_of_countConditions hk F P c B
    (F.polymerActivityBound r r₁ (PolymerGrid.cKP r) ϖ ρ ca)
    r r₁ (PolymerGrid.cKP r) ϖ E ρ S ca K J A Cβ hF hZ hP hγ hΛ hc
    (Cubes.collar_cost_le_one hr₁) hB hϖ hE hρ hS hca hold hK hJ hA hβ hsmall hb hprod hocc
    (fun _ _ ↦ le_rfl) htot hτ hcluster hH

end DressedLoopForm.IsDressed

namespace ParameterConstants.ChainRunSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {Z : PC.ChainRunSetting G P eMc O Hc} {Λ : ℝ} {γs : StoppingCouplingBound}
  {c : DressedRunConstants Λ PC.A₁ PC.p₀} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}
  (D : Z.InductiveStepData Λ γs c q E n h)
  (i : (Z.density n (Nat.le_of_succ_le h)).Index)
  (Q : Finset (Finset (Z.setting.cubeSystem.pi (n + 1) h).Idx))

open Classical in
/-- **[WL] `sec:assembly`, the cube estimate on a flat old term.** The old form supplies the
production bound `2 C_{S'} ρ` and, given the size comparison of `lem:space-inclusion` and the
numerical conditions of `lem:cross-wrapping`, the old sum bound `(C_c + 8 C_{S'}) ρ`.
The vacuum and marked activity estimates are inputs at the points of the new evaluation set.
The conclusion concerns the products before the flat subtraction (`eq:group-product`). -/
theorem IsInductiveStepSetting.exists_sizeBound_of_isFullyDressed
    {rg : RGConstruction G L} (hZ : Z.IsInductiveStepSetting Λ γs rg q E)
    {d : Fin E.loops.length → ℕ} {π : ∀ j, UnitaryRep G (d j)} {a : ℂ} {hG : G.LieInput}
    {F : FullDressedLoopForm ((Z.density n (Nat.le_of_succ_le h)).term i)
      (Z.setting.loopPath hZ.isLevel.le E) (d := d)}
    (hF : F.IsFullyDressed π c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) a hG)
    (hi : ((Z.density n (Nat.le_of_succ_le h)).term i).label.NoLargeFields)
    (hs : Z.setting.SpeciesSumConditions c Z.run.x (Z.setting.K - q) n)
    (hsize : F.ControlsProductionSize)
    (hΛ : 2 ≤ Λ) (hQ : ∀ U ∈ Q, Cubes.IsConn U)
    (r r₁ ϖ old ρ ca K J A Cβ : ℝ)
    (hr : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ r)
    (hc : CountConditions c.ν Λ L r r₁)
    (hϖ : 0 ≤ ϖ) (hca : 0 ≤ ca)
    (hρ : ρ = c.params.rho ((Z.setting.parameterSystem Z.run.x).coupling n))
    (he : (c.Cc + 8 * c.CS') * ρ ≤ old)
    (hK : K = boxCount c.ν Λ (unitConstant Λ) L Z.setting.cubeSystem.M)
    (hJ : J = polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) L) *
      ((L : ℝ) ^ 4 * Real.exp (-componentRate L r r₁)))
    (hA : 2 * J * ca ≤ A) (hβ : 3 * J * K ≤ Cβ)
    (hsmall : Real.exp (1 / 50) * K * old ≤ 1 / 2)
    (hocc : 10368 * unitConstant Λ * Real.exp (1 / 60) * c.CS' * ρ ≤ c.ν)
    (htot : A * ρ + Cβ * ϖ * old + oldRootedTotal K c.CS' old ρ ≤ c.ν / 2)
    {τ : ℝ} (hτ : τ ≤ c.ν / Z.setting.cubeSystem.M)
    {X : Type*} {U : Set X} (V : X → Q → ℂ) (V₀ : Q → ℂ)
    (h₀ : (Z.setting.cubeSystem.pi (n + 1) h).IsVacuumBounded r V₀)
    (hU : ∀ x ∈ U, (Z.setting.cubeSystem.pi (n + 1) h).IsVacuumBounded r (V x))
    {H : MarkedConstituent (Z.setting.cubeSystem.pi n (Nat.le_of_succ_le h))
      (Z.setting.cubeSystem.pi (n + 1) h)
      (TermGroup Z.setting.cubeSystem (Z.setting.loopPath hZ.isLevel.le E)
        (Nat.le_of_succ_le h)) → X → ℝ≥0∞}
    (hH : ∀ v, .inr v ∈ StepGroup.occurringVertices h F.toDressedLoopForm Q →
      ∀ x ∈ U, H v x ≤
        activity[F.toDressedLoopForm, L, r, r₁, PolymerGrid.cKP r, ϖ, ρ, ca, v]) :
    ∃ f : StepGroup h F.toDressedLoopForm Q → ℝ, (∀ g, 0 ≤ f g) ∧
      (∀ g Δ, g.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (f g) = g.groupProduct τ (g.factorProduct U
          (fun x ↦ Cubes.clusterWeight Q (V x)) (Cubes.clusterWeight Q V₀) H)) ∧
      StepGroup.SizeBound c.ν (extentRate c.ν Λ)
        (sizeBoundTotal c.ν (A * ρ) (Cβ * ϖ * old) (oldRootedTotal K c.CS' old ρ)) f := by
  change ∀ v, .inr v ∈ StepGroup.occurringVertices h F.toDressedLoopForm Q →
    ∀ x ∈ U, H v x ≤ F.toDressedLoopForm.polymerActivityBound r r₁ (PolymerGrid.cKP r)
      ϖ ρ ca v at hH
  subst ρ
  have hn := (Nat.le_of_succ_le h).trans hZ.k_le_sub_level
  have hγ := hZ.isStepLoops (r := Z.setting.K - q - (n + 1)) h
    (Nat.add_sub_of_le (h.trans hZ.k_le_sub_level))
  obtain ⟨hx, hw⟩ := hF.hasSpeciesProduction hi hsize
  have hold := TubeSetting.oldSum_runBounds_le hF.toIsDressed hi hn hs hx hw
  have hb := (Z.setting.runBounds_nonneg c Z.run.x E (Nat.le_of_succ_le h)).productionBound
  have hρ₀ := c.params.rho_nonneg ((Z.setting.parameterSystem Z.run.x).coupling n)
  have hS := c.CS'_nonneg
  have hCc := c.Cc_nonneg
  have he₀ : 0 ≤ old := le_trans (mul_nonneg (by positivity) hρ₀) he
  exact DressedLoopForm.IsDressed.exists_sizeBound_of_vacuumBounded h _ Q c.toDressedLoopConstants
    r r₁ ϖ old _ c.CS' ca K J A Cβ hF.toIsDressed hi hQ hγ hΛ hc hϖ he₀ hρ₀ hS hca
    (hold.trans (ENNReal.ofReal_le_ofReal he)) hK hJ hA hβ hsmall hb le_rfl hocc
    htot hτ V V₀ hr h₀ hU hH

open Classical in
/-- Apply the cube estimate of [WL] `sec:assembly` to the old form of the induction.
For the exponent in `def:dressed-loop`(i) the proof uses only the bounds of `IsFullyDressed`.
The size comparison of `lem:cross-wrapping`(ii) is assumed separately. -/
theorem InductiveStepData.exists_sizeBound_oldForm
    (hi : ((Z.density n (Nat.le_of_succ_le h)).term i).label.NoLargeFields)
    (hs : Z.setting.SpeciesSumConditions c Z.run.x (Z.setting.K - q) n)
    (hsize : (D.oldForm i).ControlsProductionSize)
    (hΛ : 2 ≤ Λ) (hQ : ∀ U ∈ Q, Cubes.IsConn U)
    (r r₁ ϖ old ρ ca K J A Cβ : ℝ)
    (hr : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ r)
    (hc : CountConditions c.ν Λ L r r₁)
    (hϖ : 0 ≤ ϖ) (hca : 0 ≤ ca)
    (hρ : ρ = c.params.rho ((Z.setting.parameterSystem Z.run.x).coupling n))
    (he : (c.Cc + 8 * c.CS') * ρ ≤ old)
    (hK : K = boxCount c.ν Λ (unitConstant Λ) L Z.setting.cubeSystem.M)
    (hJ : J = polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) L) *
      ((L : ℝ) ^ 4 * Real.exp (-componentRate L r r₁)))
    (hA : 2 * J * ca ≤ A) (hβ : 3 * J * K ≤ Cβ)
    (hsmall : Real.exp (1 / 50) * K * old ≤ 1 / 2)
    (hocc : 10368 * unitConstant Λ * Real.exp (1 / 60) * c.CS' * ρ ≤ c.ν)
    (htot : A * ρ + Cβ * ϖ * old + oldRootedTotal K c.CS' old ρ ≤ c.ν / 2)
    {τ : ℝ} (hτ : τ ≤ c.ν / Z.setting.cubeSystem.M)
    {X : Type*} {U : Set X} (V : X → Q → ℂ) (V₀ : Q → ℂ)
    (h₀ : (Z.setting.cubeSystem.pi (n + 1) h).IsVacuumBounded r V₀)
    (hU : ∀ x ∈ U, (Z.setting.cubeSystem.pi (n + 1) h).IsVacuumBounded r (V x))
    {H : MarkedConstituent (Z.setting.cubeSystem.pi n (Nat.le_of_succ_le h))
      (Z.setting.cubeSystem.pi (n + 1) h)
      (TermGroup Z.setting.cubeSystem (Z.setting.loopPath D.isLevel.le E)
        (Nat.le_of_succ_le h)) → X → ℝ≥0∞}
    (hH : ∀ v, .inr v ∈ StepGroup.occurringVertices h (D.oldForm i).toDressedLoopForm Q →
      ∀ x ∈ U, H v x ≤
        activity[(D.oldForm i).toDressedLoopForm, L, r, r₁, PolymerGrid.cKP r, ϖ, ρ, ca, v]) :
    ∃ f : StepGroup h (D.oldForm i).toDressedLoopForm Q → ℝ, (∀ g, 0 ≤ f g) ∧
      (∀ g Δ, g.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (f g) = g.groupProduct τ (g.factorProduct U
          (fun x ↦ Cubes.clusterWeight Q (V x)) (Cubes.clusterWeight Q V₀) H)) ∧
      StepGroup.SizeBound c.ν (extentRate c.ν Λ)
        (sizeBoundTotal c.ν (A * ρ) (Cβ * ϖ * old) (oldRootedTotal K c.CS' old ρ)) f := by
  change ∀ v, .inr v ∈ StepGroup.occurringVertices h (D.oldForm i).toDressedLoopForm Q →
    ∀ x ∈ U, H v x ≤ (D.oldForm i).toDressedLoopForm.polymerActivityBound r r₁
      (PolymerGrid.cKP r) ϖ ρ ca v at hH
  exact D.isInductiveStepSetting.exists_sizeBound_of_isFullyDressed i Q
    (D.isEnsembleFullyDressedAt_oldForm i).isFullyDressed hi hs hsize hΛ hQ
    r r₁ ϖ old ρ ca K J A Cβ hr hc hϖ hca hρ he hK hJ hA hβ hsmall hocc htot hτ V V₀ h₀ hU hH

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
