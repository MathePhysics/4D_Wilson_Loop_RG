module

public import CoreLean.WilsonLoop.Core.DeltaPiCurrent
public import CoreLean.WilsonLoop.Core.LevelLandauVertices
public import CoreLean.WilsonLoop.Core.LevelLayerCovariance
public import CoreLean.WilsonLoop.Core.StepLandauOperators

/-!
# The vertices of `𝒫 = 1 - DG'RD^*` and of the correction `Δ'_π` of a level

Supplement `S-sec:symbols` ("The operators", "Symbols"), `S-prop:current-terms`(d).  Core
`def:landau-operators`(i) defines `Δ'_π` by the gauge defect (`eq:gauge-defect`) with the parameter
`λ = G'RD^*`.  On the old sequence of a level `j`, at the pair `(V, J(V))` with the current of the
same configuration, Core `thm:landau-operators`(iv) gives `Δ'_π = Δ(V) - 𝒫^T Δ(V) 𝒫`
(`PairConcrete.Data.AgreesWithHolomorphic.compressForm1L2_deltaPi`).  The Hessian `𝐇` and the
operators `D`, `G'`, `R` in `𝒫` are Bloch vertex families (`Core/LevelLandauVertices.lean`), so `𝒫`
and `Δ'_π` are, by the rules for composites, transposes and differences.

## Main definitions

* `ZeroCouplingSetting.levelPcalAt`: the real compression of `𝒫` at the pair `(V, J(V))`.

## Main statements

* `ZeroCouplingSetting.levelPcalAt_eq`: it is `1 - a₀⁻² D G' R Dᵀ`, with the real compressions of
  `G'` and `R` of the level.
* `ZeroCouplingSetting.hasFineBondBlochFibres_bareLevelPcal`: **the vertices of `𝒫`**, for every
  setting.
* `ZeroCouplingSetting.compressForm1L2_deltaPi_levelUnitDataAt`: `Δ'_π` of the level is
  `a₀⁻² (𝐇 - 𝒫ᵀ 𝐇 𝒫)`.
* `ZeroCouplingSetting.eventually_hasFineBondBlochFibres_bareLevelDeltaPi`: **the vertices of
  `Δ'_π`**, in the regime.

## References

* Core `def:operators`(ii), (iii), `def:landau-operators`(i), `thm:landau-operators`(iv);
  Supplement `S-sec:symbols`, `S-eq:vertex-symbols`, `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter
open scoped LinearMap.ModuleTopology Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages PairConcrete SequenceAverages
  SequenceOperators
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace

/-! ### The map `𝒫` -/

/-- **The real compression of `𝒫 = 1 - DG'RD^*`** (Core `def:landau-operators`) to the fine
`1`-forms, at the pair `(V, J(V))` of the old sequence of the level `j`. -/
def levelPcalAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) :=
  compressForm1L2 h𝔤 ((Pcal (P.levelSeq n m j hj) h𝔤
    (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ)

/-- The configuration of the pair of the level at `V` is `V`. -/
theorem levelUnitDataAt_pair_U (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    (P.levelUnitDataAt n m j hj V).pair.U = V :=
  (Config.cast_cast _ _ V).trans (Config.cast_rfl V)

section Level

variable {n m j : ℕ} (hj : j ≤ n) {V : Config N (P.levelSize n m 0)}
  (hV : LatticeKappa.IsGField G V)
  (hT : HasTransportsIn G (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU V)

include hV hT

/-- **`𝒫 = 1 - a₀⁻² D G' R Dᵀ`** of the real compressions for the old sequence of the level `j`
(Core `def:landau-operators`; `PairConcrete.compressForm1L2_Pcal`). -/
theorem levelPcalAt_eq :
    P.levelPcalAt n m j hj V =
      LinearMap.id - ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • (covariantDerivative h𝔤 1 V ∘ₗ
        compressL2 h𝔤 ((Gp (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU V 1
          Set.univ).restrictScalars ℝ) ∘ₗ
        compressL2 h𝔤 ((Rs (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU V 1
          Set.univ).restrictScalars ℝ) ∘ₗ (covariantDerivative h𝔤 1 V).adjoint) := by
  let d : PairConcrete.Data (P.levelSeq n m j hj) N := (P.levelUnitDataAt n m j hj V).pair
  have hU : d.U = V := P.levelUnitDataAt_pair_U n m j hj V
  have h := PairConcrete.compressForm1L2_Pcal (d := d) h𝔤 rfl (hU ▸ hV) (by rw [hU]; exact hT)
  rw [hU, a0_levelSeq] at h
  exact h

/-- **The real compression of `Δ'_π` of the level `j` at the pair `(V, J(V))` is
`a₀⁻² (𝐇 - 𝒫ᵀ 𝐇 𝒫)`** (Core `def:landau-operators`(i), `thm:landau-operators`(iv)). -/
theorem compressForm1L2_deltaPi_levelUnitDataAt [ConnectedSpace G.carrier]
    (ha : (P.levelUnitDataAt n m j hj V).pair.AgreesWithHolomorphic) :
    compressForm1L2 h𝔤 ((DeltaPi (P.levelSeq n m j hj) h𝔤
        (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • (levelHessian h𝔤 V -
        (P.levelPcalAt n m j hj V).adjoint ∘ₗ levelHessian h𝔤 V ∘ₗ P.levelPcalAt n m j hj V) := by
  let d : PairConcrete.Data (P.levelSeq n m j hj) N := (P.levelUnitDataAt n m j hj V).pair
  have hU : d.U = V := P.levelUnitDataAt_pair_U n m j hj V
  have hJ : d.J = current (aC _) h𝔤 d.U := DomainSeq.stepData_J_current h𝔤
    (P.levelTorus n m j hj) P.r (Nat.succ_le_succ hj) _
  have h := PairConcrete.Data.AgreesWithHolomorphic.compressForm1L2_deltaPi (d := d) h𝔤 rfl
    (hU ▸ hV) (by rw [hU]; exact hT) ha rfl hJ
    fun μ x ↦ G.carrier_le_complexified ((hU ▸ hV : LatticeKappa.IsGField G d.U) μ x)
  rw [hU, a0_levelSeq] at h
  exact h

end Level

/-! ### The families -/

/-- **The vertices of `𝒫 = 1 - DG'RD^*`** of the old sequence of the level `j` (Core
`def:landau-operators`, Supplement `S-eq:vertex-symbols`). -/
theorem hasFineBondBlochFibres_bareLevelPcal (n j : ℕ) (hj : j ≤ n) :
    P.HasFineBondBlochFibres n fun m ↦ bareMapFamily h𝔤 (P.levelPcalAt n m j hj) := by
  obtain ⟨_, -, fD⟩ := P.exists_isBlochFibreFamilyAlong_bareCovariantDerivative n
  obtain ⟨_, fG⟩ := P.exists_isBlochFibreFamilyAlong_bareLevelGp n j hj
  obtain ⟨_, fR⟩ := P.exists_isBlochFibreFamilyAlong_bareLevelRs n j hj
  refine HasFineBondBlochFamilyOn.congr ⟨_, ((fD.comp (fG.comp (fR.comp fD.adjoint))).const_smul
    ((P.chainScales n 0).spacing 0 ^ 2)⁻¹).one_sub⟩ (.of_forall fun m ↦ ?_)
  rw [P.chainScales_spacing_eq n 0 m 0]
  refine ((P.bareMapFamily_eventuallyEq_of_hasTransportsIn hj
    (B := fun V ↦ .id - ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • (covariantDerivative h𝔤 1 V ∘ₗ
      compressL2 h𝔤 ((Gp (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU V 1
        Set.univ).restrictScalars ℝ) ∘ₗ
      compressL2 h𝔤 ((Rs (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU V 1
        Set.univ).restrictScalars ℝ) ∘ₗ (covariantDerivative h𝔤 1 V).adjoint))
    (.of_forall fun _ ↦ P.levelPcalAt_eq hj)).trans (.of_eq (funext fun z ↦ ?_))).symm
  rw [bareMapFamily, map_sub, map_smul]
  rfl

/-- **The vertices of `Δ'_π`** of the old sequence of the level `j` at the pair `(V, J(V))` (Core
`def:landau-operators`(i), `eq:gauge-defect`; Supplement `S-prop:current-terms`(d), "Regular
factors"), in the regime, where the averages are the holomorphic ones near the trivial field: at the
current of the same configuration it is `a₀⁻² (𝐇 - 𝒫ᵀ 𝐇 𝒫)` (`thm:landau-operators`(iv)). -/
theorem eventually_hasFineBondBlochFibres_bareLevelDeltaPi [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      P.HasFineBondBlochFibres n fun m ↦ bareMapFamily h𝔤 fun V ↦
        compressForm1L2 h𝔤 ((DeltaPi (P.levelSeq n m j hj) h𝔤
          (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ) := by
  filter_upwards [eventually_retainedLandauRealAt_levelUnitDataAt_expField] with P h n j hj
  obtain ⟨_, _, _, _, hs⟩ := P.exists_landauVertexFamilies n j hj
  obtain ⟨_, fP⟩ := P.hasFineBondBlochFibres_bareLevelPcal n j hj
  have hR := isShiftReading_univ (ι := Fin 4) fun m ↦ (P.chainScales n m).cellNum (n + 1)
  refine HasFineBondBlochFamilyOn.congr ⟨_, (hs.hessian.sub ((fP.adjoint hR).comp hR
    (hs.hessian.comp fP))).const_smul ((P.chainScales n 0).spacing 0 ^ 2)⁻¹⟩
      (.of_forall fun m ↦ ?_)
  rw [P.chainScales_spacing_eq n 0 m 0]
  refine ((P.bareMapFamily_eventuallyEq_of_hasTransportsIn hj
    (B := fun V ↦ ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • (levelHessian h𝔤 V -
      (P.levelPcalAt n m j hj V).adjoint ∘ₗ levelHessian h𝔤 V ∘ₗ P.levelPcalAt n m j hj V))
    ((h n m j hj).mono fun _ hz hV hT ↦
      P.compressForm1L2_deltaPi_levelUnitDataAt hj hV hT hz.1)).trans
        (.of_eq (funext fun z ↦ ?_))).symm
  rw [bareMapFamily, map_smul, map_sub]
  rfl

end CoreLean.WilsonLoop.ZeroCouplingSetting
