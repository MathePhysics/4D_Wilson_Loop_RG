module

public import CoreLean.WilsonLoop.Core.LevelAverageJet
public import CoreLean.WilsonLoop.Core.StepSiteStencil

/-!
# The averages of the gauge parameters to the first order in the field of the top lattice

The composites `P̃_{j-1}(U(B)) ⋯ P̃_0(U(B))` of the averages of the gauge parameters at the
background `U(B)` have at `B = 0` the value and the derivative of a vertex family with one-loop
bounds, uniformly in the levels (Supplement `S-prop:current-terms`(d)).  The argument is that of
`Core/LevelAverageJet.lean` for the averages of the bond fields: the step of the level `i` is a
stencil in the logarithm of the averaged configuration (`Core/StepSiteStencil.lean`), whose changes
are summable over the levels.

## Main statements

* `ZeroCouplingSetting.isOneLoopVertexFamily_seqCompFrom_chainLevelGaugeAverage`: the averages
  between two levels at `U = 1`.
* `ZeroCouplingSetting.isOneLoopJet_chainLevelGaugeStepAt_sub`: one step in the field of its level.
* `ZeroCouplingSetting.exists_eventually_isOneLoopJet_chainLevelGaugeAverage_sub`: one step in the
  field of the top lattice.
* `ZeroCouplingSetting.exists_eventually_isOneLoopJet_seqComp_chainLevelGaugeAverage`: the averages.

## References

* Supplement `S-prop:current-terms`(d), `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
* Core `eq:block-average`, `def:operators`(i).
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n i j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **The averages of the gauge parameters between two levels at `U = 1` have one-loop bounds**, as
constant families, with a numerical constant (`isOneLoopVertexFamily_seqCompFrom`). -/
theorem isOneLoopVertexFamily_seqCompFrom_chainLevelGaugeAverage (hij : i ≤ j) (hj : j ≤ n + 1)
    (κ : ℝ) :
    IsOneLoopVertexFamily (E := LieSpace h𝔤) atTop (fun m ↦ P.towerChart n m i (hij.trans hj))
      (fun m ↦ P.towerChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelSiteRep n m (.id _) i)
      (fun m ↦ P.levelSiteRep n m (.id _) j) (fun m _ _ ↦ LinearMap.toContinuousLinearMap
        (seqCompFrom (P.chainLevelGaugeAverage n m 1) hij)) 0 κ 30 := by
  have hs (i : ℕ) := P.neZero_pow (n + 1 - i)
  exact isOneLoopVertexFamily_seqCompFrom (c := fun m i hi ↦ P.towerChart n m i hi)
    (T := fun m ↦ P.chainLevelGaugeAverage n m 1) (σ := P.levelGaugeStepSymbol n)
    (x := fun i b ↦ boxPosition (L ^ (n + 1 - i)) b) P.three_le_L
    (fun _ _ hi ↦ P.isIntertwiningMap_chainLevelGaugeAverage_one hi)
    (fun i hi ↦ P.hasFibreSymbol_chainLevelGaugeAverage_one n i hi)
    (fun _ ↦ momentumPeriodic_boxGaugeStepSymbol _ _)
    (fun _ ↦ continuous_boxGaugeStepSymbol _ _) (fun _ b ↦ norm_boxPosition_le_two b)
    (fun _ hi p ↦ P.norm_cellL_levelGaugeStepSymbol_le p hi)
    (fun _ _ ↦ differentiable_phaseTwist_boxGaugeStepSymbol 𝔤ᵣ)
    (fun _ hi ↦ norm_fderiv_phaseTwist_boxGaugeStepSymbol_le 𝔤ᵣ (P.pow_sub_eq_mul hi)) hij hj κ

/-- **The step of the gauge parameters at a configuration of the level `j` of the chain**
(`levelGaugeStepAt`). -/
abbrev chainLevelGaugeStepAt (n m j : ℕ) (V : Config N (P.levelSize n m j)) :
    LieSpace.L2 h𝔤 (Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 h𝔤 (Site (P.levelSize n m (j + 1))) :=
  levelGaugeStepAt h𝔤 (P.chainScales n m).blockRadius (P.chainScales n m).mT
    (P.chainScales n m).k j V

variable (G L) in
/-- The constant of one step of the averages of the gauge parameters to the first order. -/
def levelGaugeStepJetConst : ℝ :=
  stencilJetConst 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ (gaugeStepCoeff h𝔤 ((L - 1) / 2)) (2 * L)

omit [NeZero N] in
theorem levelGaugeStepJetConst_nonneg : 0 ≤ levelGaugeStepJetConst G L :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- **One step of the averages of the gauge parameters to the first order in the field of its
level** (Supplement `S-prop:current-terms`(d); Core `eq:block-average`): the constant depends on `L`
and `G` only. -/
theorem isOneLoopJet_chainLevelGaugeStepAt_sub (hj : j ≤ n)
    {T : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      (Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤)}
    {S : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤} {M : ℝ} {r : ℕ → ℝ}
    (hT : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ T M)
    (hS0 : ∀ m, S m 0 = 0) (hS : ∀ᶠ m in atTop, ∃ S', HasFDerivAt (S m) S' 0 ∧ r m • S' = T m) :
    IsOneLoopJet atTop (fun m ↦ P.towerChart n m j (hj.trans n.le_succ))
      (fun m ↦ P.towerChart n m (j + 1) (Nat.succ_le_succ hj)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelSiteRep n m (.id _) j) (fun m ↦ P.levelSiteRep n m (.id _) (j + 1))
      (fun m _ B ↦ r m • (bareMapFamily h𝔤 (P.chainLevelGaugeStepAt n m j) (S m B) -
        bareMapFamily h𝔤 (P.chainLevelGaugeStepAt n m j) 0)) 0 0
          (levelGaugeStepJetConst G L * M) := by
  have hs : L * L ^ (n + 1 - (j + 1)) = L ^ (n + 1 - j) := by
    rw [P.pow_sub_eq_mul hj, P.two_mul_half_add_one]
  have hC (x u u') : ContDiffAt ℝ 1 (gaugeStepCoeff h𝔤 ((L - 1) / 2) x u u') 0 :=
    (analyticAt_gaugeStepCoeff _ _ x u u').contDiffAt
  have h₀ := hj.trans n.le_succ
  have h₁ := Nat.succ_le_succ hj
  have hup (m : ℕ) := P.levelUp_intCast m hj
  exact IsDecimatedBondLocalStencil.isOneLoopJet_smul_sub (ρ₀ := L) (ρ := L) (R := 2 * L)
    (v := stepBoxOffset ((L - 1) / 2)) (κ := Prod.fst)
    (w := fun b ↦ stepBoxOffset ((L - 1) / 2) b.2) (e := 𝔤ᵣ) (e₁ := 𝔤ᵣ) (e₀ := 𝔤ᵣ) (e₀' := 𝔤ᵣ)
    (A := fun m ↦ bareMapFamily h𝔤 (P.chainLevelGaugeStepAt n m j)) (T := T) (S := S) (r := r)
    (C := gaugeStepCoeff h𝔤 ((L - 1) / 2)) (isCellDivision_towerSiteOffset P.odd_L n j)
    (isCellDivision_towerSiteOffset P.odd_L n (j + 1)) (isCellDivision_towerBondOffset P.odd_L n j)
    hs hs (fun m ↦ P.towerChart_isAffineIntOver n m j h₀)
    (fun m ↦ P.towerChart_isAffineIntOver n m (j + 1) h₁)
    (fun m ↦ P.towerBondChart_isAffineIntOver n m j h₀)
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j h₀)
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j h₀) hup hup
    P.abs_stepBoxOffset_le (fun b ↦ P.abs_stepBoxOffset_le b.2)
    (fun m ↦ isDecimatedBondLocalStencil_bareMapFamily_levelGaugeStepAt h𝔤
      (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j) hC hT hS0 hS

/-- **The change of the step `P̃_j(U(B))` to the first order in the field of the top lattice**
(Supplement `S-prop:current-terms`(d)): it decays geometrically in the number `n + 1 - j` of the
levels above, with a constant which depends on `L` and `G` only. -/
theorem exists_eventually_isOneLoopJet_chainLevelGaugeAverage_sub [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      IsOneLoopJet atTop (fun m ↦ P.towerChart n m j (hj.trans n.le_succ))
        (fun m ↦ P.towerChart n m (j + 1) (Nat.succ_le_succ hj)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelSiteRep n m (.id _) j) (fun m ↦ P.levelSiteRep n m (.id _) (j + 1))
        (fun m _ B ↦
          configFamily (P.chainLandauConfig n m) (fun U ↦ P.chainLevelGaugeAverage n m U j) B -
          configFamily (P.chainLandauConfig n m) (fun U ↦ P.chainLevelGaugeAverage n m U j) 0) 0 0
          (((L : ℝ) ^ (n + 1 - j))⁻¹ * M) := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_eventually_isBoundedFieldMap_fderiv_chainLevelLogField (G := G) (L := L)
  refine ⟨levelGaugeStepJetConst G L * M, mul_nonneg levelGaugeStepJetConst_nonneg hM0, ?_⟩
  filter_upwards [hM, eventually_analyticAt_chainLandauConfig] with P hP han n j hj
  have h1 (m) := (han n m).1
  refine P.isOneLoopJet_chainLevelConfig_sub (A := fun m ↦ P.chainLevelGaugeStepAt n m j)
    (hj.trans n.le_succ) h1
    (.of_forall fun m ↦ P.eventually_chainLevelConfig_eq_expField n m j (hj.trans n.le_succ))
    (P.isOneLoopJet_chainLevelGaugeStepAt_sub hj (hP n j (hj.trans n.le_succ))
      (fun m ↦ P.chainLevelLogField_zero (hj.trans n.le_succ)) (.of_forall fun m ↦ ⟨_,
        (P.analyticAt_chainLevelLogField (hj.trans n.le_succ) (h1 m)
          (han n m).2).differentiableAt.hasFDerivAt, rfl⟩))

/-- **The averages of the gauge parameters at `U(B)` to the first order in the field of the top
lattice** (Supplement `S-prop:current-terms`(d)): the constant depends on `L` and `G` only, not on
the number of the steps. -/
theorem exists_eventually_isOneLoopJet_seqComp_chainLevelGaugeAverage [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n + 1),
      IsOneLoopJet atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) j) (fun m _ ↦ configFamily (P.chainLandauConfig n m)
          fun U ↦ seqComp (P.chainLevelGaugeAverage n m U) j) 0 0 M := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_eventually_isOneLoopJet_chainLevelGaugeAverage_sub (G := G) (L := L)
  refine ⟨30 + 36 * 30 ^ 2 * (6 * M), by positivity, ?_⟩
  filter_upwards [hM, eventually_analyticAt_chainLandauConfig] with P hP han n j hj
  have h := IsOneLoopJet.seqComp (E := LieSpace h𝔤) (E₀ := LieSpace h𝔤) (l := atTop) (j := j)
    (K := fun m ↦ (P.chainScales n m).cellNum (n + 1))
    (D := fun i ↦ Fin 4 → Fin (L ^ (n + 1 - i))) (Y := fun m i ↦ Site (P.levelSize n m i))
    (c := fun m i hi ↦ P.towerChart n m i (hi.trans hj)) (e₀ := 𝔤ᵣ)
    (ρ := fun m i ↦ P.levelSiteRep n m (.id _) i)
    (f := fun m _ B i ↦ P.chainLevelGaugeAverage n m (P.chainLandauConfig n m B) i) (R := 30)
    (M := fun i ↦ ((L : ℝ) ^ (n + 1 - i))⁻¹ * M) (fun i hi ↦ hP n i (by omega))
    fun i k hik hk ↦ (P.isOneLoopVertexFamily_seqCompFrom_chainLevelGaugeAverage hik
      (hk.trans hj) 0).congr fun m _ _ ↦ by rw [(han n m).1]
  refine h.mono ?_
  gcongr
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_inv_pow_le P.three_le_L hj) hM0

end CoreLean.WilsonLoop.ZeroCouplingSetting
