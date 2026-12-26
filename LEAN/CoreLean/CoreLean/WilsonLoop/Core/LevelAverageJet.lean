module

public import CoreLean.WilsonLoop.Core.LevelAverageColumn
public import CoreLean.WilsonLoop.Core.LevelLogFieldSymbol
public import CoreLean.WilsonLoop.Core.LevelStepOperatorBounds
public import CoreLean.WilsonLoop.Core.OneLoopJetSeq
public import CoreLean.WilsonLoop.Core.SeqCompFromSymbol
public import CoreLean.WilsonLoop.Core.StencilOneLoopJet

/-!
# The averages of the levels to the first order in the field of the top lattice

The averages `Q_j(U(B)) = Q̃_{j-1}(U(B)) ⋯ Q̃_0(U(B))` at the background `U(B)` have at `B = 0` the
value and the derivative of a vertex family with one-loop bounds, uniformly in the levels
(Supplement `S-prop:current-terms`(d)).  The step of the level `i` is a local operator of the
averaged configuration `M^i(U(B)) = e^{iΦ_i(B)}`, with the same coefficients on all the levels, and
`Φ_i` is to the first order `L^{-(n+1-i)}` times a bounded map of the fields.  So the changes of the
steps are summable, and the averages between two levels at `U = 1` have one-loop bounds with a
numerical constant.

## Main statements

* `ZeroCouplingSetting.isOneLoopLevelBond_seqCompFrom_chainLevelStep`: the averages `Q_{i→j}(1)`.
* `ZeroCouplingSetting.isOneLoopJet_smul_sub_of_isDecimatedBondLocalStencil`: a local operator from
  a level to the next one in the field of its level.
* `ZeroCouplingSetting.isOneLoopJet_chainLevelStepAt_sub`: one step in the field of its level.
* `ZeroCouplingSetting.isOneLoopJet_chainLevelConfig_sub`: an operator of a level along the
  background, from that in the field of its level.
* `ZeroCouplingSetting.exists_eventually_isOneLoopJet_levelStepFamily_sub`: one step in the field
  of the top lattice.
* `ZeroCouplingSetting.exists_eventually_isOneLoopJet_levelAverageFamily`: the averages.

## References

* Supplement `S-prop:current-terms`(d), `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
* Core `eq:composite-linear-part`, `prop:relative-average`(viii).
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n i j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤

/-- **The averages `Q_{i→j}(1)` between two levels have one-loop bounds**, as constant families,
with a numerical constant (`isOneLoopVertexFamily_seqCompFrom`). -/
theorem isOneLoopLevelBond_seqCompFrom_chainLevelStep (hij : i ≤ j) (hj : j ≤ n + 1) (κ : ℝ) :
    P.IsOneLoopLevelBond n (hij.trans hj) hj (fun m _ ↦ LinearMap.toContinuousLinearMap
      (seqCompFrom (P.chainLevelStep n m 1) hij)) 0 κ 30 := by
  have hs (i : ℕ) := P.neZero_pow (n + 1 - i)
  exact isOneLoopVertexFamily_seqCompFrom (c := fun m i hi ↦ P.towerBondChart n m i hi)
    (T := fun m ↦ P.chainLevelStep n m 1) (σ := P.levelStepSymbol n)
    (x := fun i b ↦ boxPosition (L ^ (n + 1 - i)) b.2) P.three_le_L
    (fun _ _ hi ↦ P.isIntertwiningMap_chainLevelStep_one (.id _) hi)
    (fun i hi ↦ P.hasFibreSymbol_chainLevelStep_one n i hi)
    (fun _ ↦ momentumPeriodic_boxStepSymbol _ _) (fun _ ↦ continuous_boxStepSymbol _ _)
    (fun _ b ↦ norm_boxPosition_le_two b.2) (fun _ hi p ↦ P.norm_cellL_levelStepSymbol_le p hi)
    (fun _ _ ↦ differentiable_phaseTwist_boxStepSymbol 𝔤ᵣ)
    (fun _ hi ↦ norm_fderiv_phaseTwist_boxStepSymbol_le 𝔤ᵣ (P.pow_sub_eq_mul hi)) hij hj κ

variable (G L) in
/-- The constant of one step of the averages to the first order. -/
def levelStepJetConst : ℝ :=
  stencilJetConst 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ (bareStepCoeff h𝔤 ((L - 1) / 2)) (2 * L)

omit [NeZero N] in
theorem levelStepJetConst_nonneg : 0 ≤ levelStepJetConst G L :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

include P in
/-- The offsets which a step of the averages reads. -/
theorem abs_stepBoxOffset_le (x : Site (4 * ((L - 1) / 2) + 2)) (μ : Fin 4) :
    |stepBoxOffset ((L - 1) / 2) x μ| ≤ (2 * L : ℕ) := by
  have hL := P.two_mul_half_add_one
  have h := AxialReference.rep_range 0 ((L - 1) / 2) x μ
  rw [stepBoxOffset, abs_le]
  push_cast at h ⊢
  constructor <;> omega

/-- The centres `L y` of the blocks at the integer points. -/
theorem levelUp_intCast (m : ℕ) (hj : j ≤ n) (z : Fin 4 → ℤ) :
    MultiscaleAverages.up (P.chainScales n m).blockRadius (P.chainScales n m).mT
      (P.chainScales n m).k j (fun μ ↦ (z μ : ZMod (P.levelSize n m (j + 1)))) =
        fun μ ↦ ((L * z μ : ℤ) : ZMod (P.levelSize n m j)) := by
  refine (MultiscaleAverages.up_intCast (Nat.lt_succ_of_le hj) z).trans (funext fun μ ↦ ?_)
  have h : ((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℤ) = L :=
    congrArg Nat.cast P.two_mul_half_add_one
  rw [h]
  rfl

/-- The step of the averages at `e^{iz}` as a decimated stencil, on the chain
(`isDecimatedBondLocalStencil_bareMapFamily_levelStepAt`). -/
theorem isDecimatedBondLocalStencil_bareChainLevelStep (m : ℕ) (hj : j ≤ n) :
    IsDecimatedBondLocalStencil
      ((FundamentalChart.self (Site (P.levelSize n m j))).prodSnd (Fin 4))
      ((FundamentalChart.self (Site (P.levelSize n m (j + 1)))).prodSnd (Fin 4))
      (MultiscaleAverages.up (P.chainScales n m).blockRadius (P.chainScales n m).mT
        (P.chainScales n m).k j)
      (MultiscaleAverages.up (P.chainScales n m).blockRadius (P.chainScales n m).mT
        (P.chainScales n m).k j) (stepBoxOffset ((L - 1) / 2)) Prod.fst
      (fun b ↦ stepBoxOffset ((L - 1) / 2) b.2) (bareStepCoeff h𝔤 ((L - 1) / 2))
      (bareMapFamily h𝔤 (P.chainLevelStepAt n m j)) :=
  isDecimatedBondLocalStencil_bareMapFamily_levelStepAt h𝔤 (Nat.lt_succ_of_le hj)

/-- **A local operator between two levels to the first order in the field of its level** (Supplement
`S-prop:current-terms`(d), `S-sec:symbols`, "Symbols"): on all the tori of the chain the operator is
the decimated stencil from the level `j` to the level `j + 1` with the same coefficients `C`, which
reads the points at a distance of at most two blocks.  The constant depends on `L` and `C` only. -/
theorem isOneLoopJet_smul_sub_of_isDecimatedBondLocalStencil (hj : j ≤ n) {Q J : Type*}
    [Fintype Q] [Fintype J] [DecidableEq J] [Nonempty Q] [Nonempty J] {v : Q → Fin 4 → ℤ}
    {κ : J → Fin 4} {w : J → Fin 4 → ℤ} (hv : ∀ x μ, |v x μ| ≤ (2 * L : ℕ))
    (hw : ∀ x μ, |w x μ| ≤ (2 * L : ℕ))
    {C : Q → Fin 4 × Unit → Fin 4 × Unit → (J → LieSpace h𝔤) → LieSpace h𝔤 →L[ℝ] LieSpace h𝔤}
    (hC : ∀ x μ ν, ContDiffAt ℝ 1 (C x μ ν) 0)
    {A : ∀ m, (Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m (j + 1)))}
    (hA : ∀ m, IsDecimatedBondLocalStencil
      ((FundamentalChart.self (Site (P.levelSize n m j))).prodSnd (Fin 4))
      ((FundamentalChart.self (Site (P.levelSize n m (j + 1)))).prodSnd (Fin 4))
      (MultiscaleAverages.up (P.chainScales n m).blockRadius (P.chainScales n m).mT
        (P.chainScales n m).k j)
      (MultiscaleAverages.up (P.chainScales n m).blockRadius (P.chainScales n m).mT
        (P.chainScales n m).k j) v κ w C (A m))
    {T : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      (Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤)}
    {S : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤} {M : ℝ} {r : ℕ → ℝ}
    (hT : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ T M)
    (hS0 : ∀ m, S m 0 = 0) (hS : ∀ᶠ m in atTop, ∃ S', HasFDerivAt (S m) S' 0 ∧ r m • S' = T m) :
    IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
      (fun m ↦ P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelBondRep n m (.id _) j) (fun m ↦ P.levelBondRep n m (.id _) (j + 1))
      (fun m _ B ↦ r m • (A m (S m B) - A m 0)) 0 0 (stencilJetConst 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ C (2 * L) * M) := by
  have hb (i : ℕ) := isCellDivision_towerBondOffset P.odd_L n i
  have hs : L * L ^ (n + 1 - (j + 1)) = L ^ (n + 1 - j) := by
    rw [P.pow_sub_eq_mul hj, P.two_mul_half_add_one]
  have h₀ := hj.trans n.le_succ
  have h₁ := Nat.succ_le_succ hj
  have hup (m : ℕ) := P.levelUp_intCast m hj
  exact IsDecimatedBondLocalStencil.isOneLoopJet_smul_sub (ρ₀ := L) (ρ := L) (R := 2 * L)
    (e := 𝔤ᵣ) (e₁ := 𝔤ᵣ) (e₀ := 𝔤ᵣ) (e₀' := 𝔤ᵣ) (A := A) (T := T) (S := S) (r := r)
    (hb j) (hb (j + 1)) (hb j) hs hs
    (fun m ↦ P.towerBondChart_isAffineIntOver n m j h₀)
    (fun m ↦ P.towerBondChart_isAffineIntOver n m (j + 1) h₁)
    (fun m ↦ P.towerBondChart_isAffineIntOver n m j h₀)
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j h₀)
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j h₀) hup hup hv hw hA hC hT hS0 hS

/-- **One step of the averages to the first order in the field of its level** (Supplement
`S-prop:current-terms`(d); Core `prop:relative-average`(viii)): the constant depends on `L` and `G`
only. -/
theorem isOneLoopJet_chainLevelStepAt_sub (hj : j ≤ n)
    {T : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      (Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤)}
    {S : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤} {M : ℝ} {r : ℕ → ℝ}
    (hT : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ T M)
    (hS0 : ∀ m, S m 0 = 0) (hS : ∀ᶠ m in atTop, ∃ S', HasFDerivAt (S m) S' 0 ∧ r m • S' = T m) :
    IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
      (fun m ↦ P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelBondRep n m (.id _) j) (fun m ↦ P.levelBondRep n m (.id _) (j + 1))
      (fun m _ B ↦ r m • (bareMapFamily h𝔤 (P.chainLevelStepAt n m j) (S m B) -
        bareMapFamily h𝔤 (P.chainLevelStepAt n m j) 0)) 0 0 (levelStepJetConst G L * M) :=
  P.isOneLoopJet_smul_sub_of_isDecimatedBondLocalStencil hj
    (v := stepBoxOffset ((L - 1) / 2)) (κ := Prod.fst)
    (w := fun b ↦ stepBoxOffset ((L - 1) / 2) b.2)
    (C := bareStepCoeff h𝔤 ((L - 1) / 2)) (A := fun m ↦ bareMapFamily h𝔤 (P.chainLevelStepAt n m j))
    P.abs_stepBoxOffset_le (fun b ↦ P.abs_stepBoxOffset_le b.2)
    (fun x μ ν ↦ (analyticAt_bareStepCoeff h𝔤 _ x μ ν).contDiffAt)
    (fun m ↦ P.isDecimatedBondLocalStencil_bareChainLevelStep m hj) hT hS0 hS

/-- **The change of an operator of a level along the background, from that in the field of the
level** (Supplement `S-prop:current-terms`(d)): the averaged configuration of the level `j` is
`M^j(U(B)) = e^{iΦ_j(B)}` near `B = 0`, and the change in `Φ_j`, in the units in which `Φ_j` is
bounded to the first order, has the constant `M`; then the change along `B` has the constant
`L^{-(n+1-j)} M`. -/
theorem isOneLoopJet_chainLevelConfig_sub {D D' : Type*} [Fintype D] [Fintype D'] {Y Y' : ℕ → Type*}
    [∀ m, Fintype (Y m)] [∀ m, Fintype (Y' m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
    {c : ∀ m, FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    {c' : ∀ m, FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}
    {ρ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))))
      (PiLp 2 fun _ : Y m ↦ LieSpace h𝔤)}
    {σ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))))
      (PiLp 2 fun _ : Y' m ↦ LieSpace h𝔤)}
    {A : ∀ m, Config N (P.levelSize n m j) →
      (PiLp 2 fun _ : Y m ↦ LieSpace h𝔤) →ₗ[ℝ] PiLp 2 fun _ : Y' m ↦ LieSpace h𝔤} {M : ℝ}
    (hj : j ≤ n + 1) (h1 : ∀ m, P.chainLandauConfig n m 0 = 1)
    (hid : ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0, P.chainLevelConfig n m (P.chainLandauConfig n m B) j =
      (expField h𝔤 1 (P.chainLevelLogField n m j B)).toConfig)
    (h : IsOneLoopJet atTop c c' 𝔤ᵣ 𝔤ᵣ ρ σ (fun m _ B ↦ (L : ℝ) ^ (n + 1 - j) •
      (bareMapFamily h𝔤 (A m) (P.chainLevelLogField n m j B) - bareMapFamily h𝔤 (A m) 0)) 0 0 M) :
    IsOneLoopJet atTop c c' 𝔤ᵣ 𝔤ᵣ ρ σ (fun m _ B ↦ LinearMap.toContinuousLinearMap
        (A m (P.chainLevelConfig n m (P.chainLandauConfig n m B) j)) -
      LinearMap.toContinuousLinearMap (A m (P.chainLevelConfig n m (P.chainLandauConfig n m 0) j)))
      0 0 (((L : ℝ) ^ (n + 1 - j))⁻¹ * M) := by
  have hL : (L : ℝ) ^ (n + 1 - j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 P.odd_L.pos.ne')
  have h' := h.const_smul ((L : ℝ) ^ (n + 1 - j))⁻¹
  rw [abs_of_nonneg (by positivity)] at h'
  have he (m) : P.chainLevelConfig n m (P.chainLandauConfig n m 0) j =
      (expField h𝔤 1 (0 : Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤)).toConfig := by
    rw [h1, P.chainLevelConfig_one hj, expField_zero]
    rfl
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [hid] with m hm _
  filter_upwards [hm] with B hB
  rw [smul_smul, inv_mul_cancel₀ hL, one_smul]
  exact congrArg₂ (· - ·) (congrArg (fun V ↦ LinearMap.toContinuousLinearMap (A m V)) hB)
    (congrArg (fun V ↦ LinearMap.toContinuousLinearMap (A m V)) (he m))

/-- **The change of the step `Q̃_j(U(B))` to the first order in the field of the top lattice**
(Supplement `S-prop:current-terms`(d)): it decays geometrically in the number `n + 1 - j` of the
levels above, with a constant which depends on `L` and `G` only. -/
theorem exists_eventually_isOneLoopJet_levelStepFamily_sub [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
        (fun m ↦ P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelBondRep n m (.id _) j) (fun m ↦ P.levelBondRep n m (.id _) (j + 1))
        (fun m _ B ↦ P.levelStepFamily n m j B - P.levelStepFamily n m j 0) 0 0
          (((L : ℝ) ^ (n + 1 - j))⁻¹ * M) := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_eventually_isBoundedFieldMap_fderiv_chainLevelLogField (G := G) (L := L)
  refine ⟨levelStepJetConst G L * M, mul_nonneg levelStepJetConst_nonneg hM0, ?_⟩
  filter_upwards [hM, eventually_analyticAt_chainLandauConfig] with P hP han n j hj
  have h1 (m) := (han n m).1
  refine P.isOneLoopJet_chainLevelConfig_sub (A := fun m ↦ P.chainLevelStepAt n m j)
    (hj.trans n.le_succ) h1
    (.of_forall fun m ↦ P.eventually_chainLevelConfig_eq_expField n m j (hj.trans n.le_succ))
    (P.isOneLoopJet_chainLevelStepAt_sub hj (hP n j (hj.trans n.le_succ))
      (fun m ↦ P.chainLevelLogField_zero (hj.trans n.le_succ)) (.of_forall fun m ↦ ⟨_,
        (P.analyticAt_chainLevelLogField (hj.trans n.le_succ) (h1 m)
          (han n m).2).differentiableAt.hasFDerivAt, rfl⟩))

/-- **The averages `Q_j(U(B))` of the levels to the first order in the field of the top lattice**
(Supplement `S-prop:current-terms`(d)): the constant depends on `L` and `G` only, not on the number
of the steps, the changes of the steps being summable (`IsOneLoopJet.seqComp`). -/
theorem exists_eventually_isOneLoopJet_levelAverageFamily [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n + 1),
      IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelBondRep n m (.id _) j) (fun m _ B ↦ P.levelAverageFamily n m j B) 0 0
          M := by
  obtain ⟨M, hM0, hM⟩ := exists_eventually_isOneLoopJet_levelStepFamily_sub (G := G) (L := L)
  refine ⟨30 + 36 * 30 ^ 2 * (6 * M), by positivity, ?_⟩
  filter_upwards [hM, eventually_analyticAt_chainLandauConfig] with P hP han n j hj
  have h := IsOneLoopJet.seqComp (E := LieSpace h𝔤) (E₀ := LieSpace h𝔤) (l := atTop) (j := j)
    (K := fun m ↦ (P.chainScales n m).cellNum (n + 1))
    (D := fun i ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))))
    (Y := fun m i ↦ Fin 4 × Site (P.levelSize n m i))
    (c := fun m i hi ↦ P.towerBondChart n m i (hi.trans hj)) (e₀ := 𝔤ᵣ)
    (ρ := fun m i ↦ P.levelBondRep n m (.id _) i)
    (f := fun m _ B i ↦ P.chainLevelStep n m (P.chainLandauConfig n m B) i) (R := 30)
    (M := fun i ↦ ((L : ℝ) ^ (n + 1 - i))⁻¹ * M) (fun i hi ↦ hP n i (by omega))
    fun i k hik hk ↦ (P.isOneLoopLevelBond_seqCompFrom_chainLevelStep hik (hk.trans hj) 0).congr
      fun m _ _ ↦ by rw [(han n m).1]
  refine h.mono ?_
  gcongr
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_inv_pow_le P.three_le_L hj) hM0

end ZeroCouplingSetting

end CoreLean.WilsonLoop
