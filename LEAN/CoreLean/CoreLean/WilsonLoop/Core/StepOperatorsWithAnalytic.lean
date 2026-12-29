module

public import CoreLean.WilsonLoop.Core.LevelLandauAnalytic
public import CoreLean.WilsonLoop.Core.StepForm
public import CoreLean.WilsonLoop.Core.RegularGaugeParameter
public import CoreLean.WilsonLoop.Core.UnitMapsAnalytic

/-!
# The operators of a step with the regular gauge parameter are analytic near `(1, 0)`

Supplement `S-prop:current-terms`(b), (c), `S-sec:symbols` ("Cosets"): the operators of a step
`G₁(U, c)` and `(Q G₁(U, c) Q^*)ᴰ - 𝖺` built with the regular gauge parameter
`φ̃ = (D^*D + Σ)⁻¹ D^*` (`PairConcrete.Data.gaugeParameterReg`) are real analytic in the
configuration and the current near `(U, c) = (1, 0)`, on the whole space and not only on the
blocks of the cosets `𝒪 ≠ ℤp`.

Every ingredient is analytic in the pair: `φ̃` is upstream's compressed inverse of `D^*D + Σ`, which
is invertible at `U = 1` (`SequenceOperators.isUnit_ckern_lap_add_sumConst_one`); the operators
`h_φ̃`, `K_φ̃(U, c)`, `Δ'_π(U, c)` and `Δ^{(2)}_π(U, c)` are built from it and from the analytic
operators of the pair (`PairConcrete.Data.InputsAnalyticAt`); and at `(1, 0)` the compressed
`G₁(1, 0)⁻¹` built with `φ̃` is `G(1)⁻¹`, invertible (`Data.ckern_stepG1InvWith_current`, which
holds for every gauge parameter with values in `𝔤^c`), so that the compressed Drazin inverses
are the compressed inverses near `(1, 0)`, which are analytic.

## Main statements

* `CoreLean.PairConcrete.Data.InputsAnalyticAt.analyticAt_gaugeParameterReg_apply`,
  `analyticAt_stepG1InvWith_apply`, `analyticAt_stepG1With_apply`,
  `analyticAt_blockOperatorOf_apply`: `φ̃`, `G₁(U, c)⁻¹`, `G₁(U, c)` and `(Q G₁ Q^*)ᴰ - 𝖺` along an
  analytic family of pairs and currents.
* `CoreLean.WilsonLoop.isUnit_ckern_stepG1InvWith_gaugeParameterReg_pairData_one`,
  `isUnit_ckern_qseq_stepG1With_gaugeParameterReg_qseqStar_pairData_one`: at the pair `(1, 0)` the
  compressed `G₁(1, 0)⁻¹` and `Q G₁(1, 0) Q^*` built with `φ̃` are invertible.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_isUnit_ckern_lap_add_sumConst_levelUnitData`,
  `eventually_isUnit_ckern_stepG1InvReg_levelUnitData`,
  `eventually_isUnit_ckern_qseq_stepG1Reg_qseqStar_levelUnitData`,
  `eventually_regInvertible_levelUnitData`: near `(1, 0)` the compressed `D^*D + Σ`, `G₁(U, c)⁻¹`
  and `Q G₁(U, c) Q^*` of a level, built with `φ̃`, are invertible (`Data.RegInvertible`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_embed_levelUnitData`,
  `analyticAt_proj_levelUnitData`: the fixed layer embedding preserves analyticity and the
  projection `C` is analytic on every form.
* `analyticAt_unitFormBlockWith_levelUnitData`: the block term is analytic in the block operator
  and both input forms.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_unitFormBlockWith_stepG1Reg_levelUnitData`:
  the first term `⟨C B, ((Q G₁(U, c) Q^*)ᴰ - 𝖺) C B'⟩` of the form of a level, built with `φ̃`, is
  real analytic along the analytic families of configurations through `1` and of currents
  through `0`, for all forms `B`, `B'`.

## References

* Supplement `S-prop:current-terms`, `S-eq:g-one-inverse`, `S-sec:symbols`.
* Core `def:landau-operators`, `thm:landau-operators`(i).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The operators of a step along an analytic family of pairs and currents -/

namespace PairConcrete.Data.InputsAnalyticAt

open CompressedInverse SequenceIndex SequenceAverages SequenceOperators ConcretePairing

variable {S : SeqDom} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {d₀ : Data S N}
  {V : E → Config N (SequenceAverages.N0 S)} {j : E → Form1 N (SequenceAverages.N0 S)}
  (h : InputsAnalyticAt d₀ V j p₀)

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

include h

omit [NeZero N] in
/-- **`D^*D + Σ` is analytic in the pair.** -/
theorem analyticAt_lap_add_sumConst_apply (l : F0) :
    AnalyticAt ℝ (fun t ↦ (Ds1L (aC S) (V t) ∘ₗ D0L (aC S) (V t) + sumConst :
      Module.End ℂ F0) l) p₀ := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  exact (AnalyticAt.linearMap_apply_apply (analyticAt_ds1L_apply h.analyticAt_config _)
    (analyticAt_d0L_apply h.analyticAt_config _ l)).add analyticAt_const

omit [NeZero N] in
/-- **The regular gauge parameter `φ̃ = (D^*D + Σ)⁻¹ D^*` is analytic in the pair**, where the
compressed `D^*D + Σ` is invertible at the base point, as at `U = 1`
(`isUnit_ckern_lap_add_sumConst_one`). -/
theorem analyticAt_gaugeParameterReg_apply
    (hreg : IsUnit (ckern (piF0 hG d₀.ΩD)
      (Ds1L (aC S) (V p₀) ∘ₗ D0L (aC S) (V p₀) + sumConst))) (A : F1) :
    AnalyticAt ℝ (fun t ↦ (d₀.withPair (V t) (j t)).gaugeParameterReg hG A) p₀ := by
  simp only [gaugeParameterReg, LinearMap.comp_apply, withPair_U, withPair_ΩD]
  exact .linearMap_apply_apply (analyticAt_cinv_apply _ h.analyticAt_lap_add_sumConst_apply hreg)
    (analyticAt_ds1L_apply h.analyticAt_config _ A)

omit [NeZero N] in
/-- **The form `T(c, λ, A) = ½ ⟨X_λ(A), c⟩` is analytic** in the pair, the current `c`, the
`0`-form `λ` and the `1`-form `A`. -/
theorem analyticAt_hessianDefectForm_apply {c : E → F1} (hc : AnalyticAt ℝ c p₀) {l : E → F0}
    {A : E → F1} (hl : AnalyticAt ℝ l p₀) (hA : AnalyticAt ℝ A p₀) :
    AnalyticAt ℝ (fun t ↦ (d₀.withPair (V t) (j t)).hessianDefectForm (c t) (l t) (A t)) p₀ := by
  simp only [hessianDefectForm_apply, withPair_U]
  exact analyticAt_const.fun_mul (.linearMap_apply_apply₂ (β := fun _ ↦ pairForm1 (aC S))
    (fun _ _ ↦ analyticAt_const) (.linearMap_apply_apply₂ (β := fun t ↦ defect1 (V t))
      (fun l B ↦ analyticAt_defect1_apply h.analyticAt_config l B) hl hA) hc)

section Parameter

variable {φ : E → Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
  (hφ : ∀ A, AnalyticAt ℝ (fun t ↦ φ t A) p₀)
include hφ

/-- **`h_φ` is analytic** in the pair and an analytic gauge parameter `φ`. -/
theorem analyticAt_gaugeInvariantHessianWith_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ (d₀.withPair (V t) (j t)).gaugeInvariantHessianWith hG (φ t) A) p₀ := by
  have hP (X : F1) : AnalyticAt ℝ (fun t ↦ X - D0L (aC S) (V t) (φ t X)) p₀ :=
    analyticAt_const.sub (.linearMap_apply_apply (analyticAt_d0L_apply h.analyticAt_config _)
      (hφ X))
  simp only [gaugeInvariantHessianWith]
  refine analyticAt_symOp_apply _ _ (fun A B ↦ ?_) A
  simp only [gaugeInvariantHessianFormWith_apply, withPair_U]
  exact .linearMap_apply_apply₂ (β := fun _ ↦ pairForm1 (aC S)) (fun _ _ ↦ analyticAt_const)
    (hP A) (.linearMap_apply_apply (analyticAt_hessLin_apply h.analyticAt_config hG _) (hP B))

omit [NeZero N] in
/-- **`K_φ(U, c)` is analytic** in the pair, an analytic gauge parameter `φ` and the current. -/
theorem analyticAt_hessianDifferenceWith_apply {c : E → F1} (hc : AnalyticAt ℝ c p₀) (A : F1) :
    AnalyticAt ℝ (fun t ↦ (d₀.withPair (V t) (j t)).hessianDifferenceWith (φ t) (c t) A) p₀ := by
  simp only [hessianDifferenceWith, LinearMap.comp_apply, symOpLinear_apply]
  refine analyticAt_symOp_apply _ _ (fun A' B ↦ ?_) A
  simp only [WilsonLoop.hessianDifferenceForm_apply, withPair_U]
  have hT {l : E → F0} {X : E → F1} (hl : AnalyticAt ℝ l p₀) (hX : AnalyticAt ℝ X p₀) :=
    h.analyticAt_hessianDefectForm_apply hc hl hX
  exact ((hT (hφ A') analyticAt_const).add (hT (hφ B) analyticAt_const)).sub (hT (hφ B)
    (.linearMap_apply_apply (analyticAt_d0L_apply h.analyticAt_config _) (hφ A')))

end Parameter

variable (hin : (d₀.withPair (V p₀) (j p₀)).InnerLandauInvertible hG)
include hin

/-- **`Δ'_π(U, c)` is analytic** in the pair and a current `c` equal to that of the pair at the
base point: it is upstream's `Δ'_π` at the pair `(U, c)` (`Data.deltaPiAt_eq_DeltaPi`). -/
theorem analyticAt_deltaPiAt_apply {c : E → F1} (hc : AnalyticAt ℝ c p₀) (hc₀ : c p₀ = j p₀)
    (A : F1) :
    AnalyticAt ℝ (fun t ↦ (d₀.withPair (V t) (j t)).deltaPiAt hG (c t) A) p₀ := by
  have h' : InputsAnalyticAt d₀ V c p₀ :=
    ⟨h.analyticAt_config, hc, h.analyticAt_qseq, h.analyticAt_qpseq, h.analyticAt_c2⟩
  exact h'.analyticAt_deltaPi_apply hG (by rwa [hc₀]) A

/-- **`Δ^{(2)}(U, c)` is analytic** in the pair and the current `c`, the operator `H` being that of
the pair (`Data.delta2At`). -/
theorem analyticAt_delta2At_apply {c : E → F1} (hc : AnalyticAt ℝ c p₀) (A : F1) :
    AnalyticAt ℝ (fun t ↦ (d₀.withPair (V t) (j t)).delta2At hG (c t) A) p₀ := by
  simp only [delta2At, LinearMap.comp_apply, symOpLinear_apply]
  refine analyticAt_symOp_apply _ _ (fun A B ↦ ?_) A
  simp only [currentPairing_apply, LinearMap.compr₂_apply, LinearMap.smul_apply, withPair_inN,
    withPair_log, withPair_U]
  exact AnalyticAt.linearMap_apply_apply₂ (β := fun _ ↦ pairForm1 (aC S))
    (fun _ _ ↦ analyticAt_const) ((AnalyticAt.linearMap_apply_apply
      (f := fun t ↦ Hpi S hG (d₀.withPair (V t) (j t))) (h.analyticAt_hpi_apply hG hin)
        (h.analyticAt_c2 A B)).fun_const_smul (c := (2 : ℂ))) hc

/-- **`Δ^{(2)}_π(U, c) = 𝒫^T Δ^{(2)}(U, c) 𝒫` is analytic** in the pair and the current. -/
theorem analyticAt_delta2piAt_apply {c : E → F1} (hc : AnalyticAt ℝ c p₀) (A : F1) :
    AnalyticAt ℝ (fun t ↦ (d₀.withPair (V t) (j t)).delta2piAt hG (c t) A) p₀ := by
  simp only [delta2piAt_apply, LinearMap.comp_apply]
  exact .linearMap_apply_apply (h.analyticAt_pcalT_apply hG hin) <|
    .linearMap_apply_apply (h.analyticAt_delta2At_apply hG hin hc)
      (h.analyticAt_pcal_apply hG hin A)

/-- **`G₁(U, c)⁻¹ = h_φ + DRD^* + 𝖺Q^*Q + X_φ(U, c)` is analytic** in the pair, an analytic gauge
parameter `φ` and a current `c` equal to that of the pair at the base point. -/
theorem analyticAt_stepG1InvWith_apply
    {φ : E → Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
    (hφ : ∀ A, AnalyticAt ℝ (fun t ↦ φ t A) p₀) {c : E → F1} (hc : AnalyticAt ℝ c p₀)
    (hc₀ : c p₀ = j p₀) (A : F1) :
    AnalyticAt ℝ (fun t ↦ (d₀.withPair (V t) (j t)).stepG1InvWith hG (φ t) (c t) A) p₀ := by
  have hDRD : AnalyticAt ℝ (fun t ↦ DRD S hG (d₀.withPair (V t) (j t)) A) p₀ :=
    .linearMap_apply_apply (analyticAt_d0L_apply h.analyticAt_config _) <|
      .linearMap_apply_apply (h.analyticAt_rs_apply hG hin)
        (analyticAt_ds1L_apply h.analyticAt_config _ A)
  have hQ : AnalyticAt ℝ (fun t ↦ constraintOp S d₀.inN d₀.log (V t) (d₀.aa : ℂ) A) p₀ := by
    simp only [constraintOp, LinearMap.comp_apply]
    exact .linearMap_apply_apply h.analyticAt_qseqStar_apply <|
      .linearMap_apply_apply (fun _ ↦ analyticAt_const) (h.analyticAt_qseq A)
  have hsum := (((h.analyticAt_gaugeInvariantHessianWith_apply hG hφ A).add hDRD).add hQ).add
    (((h.analyticAt_hessianDifferenceWith_apply hφ hc A).sub
      (h.analyticAt_deltaPiAt_apply hG hin hc hc₀ A)).sub
        (h.analyticAt_delta2piAt_apply hG hin hc A))
  refine hsum.congr (Eventually.of_forall fun t ↦ ?_)
  simp only [stepG1InvWith, stepDefectWith, LinearMap.add_apply, LinearMap.sub_apply]
  rfl

/-- **`G₁(U, c)` is analytic** in the pair, an analytic gauge parameter and the current, where the
compressed `G₁(U, c)⁻¹` is invertible at the base point (`analyticAt_cdrazin_apply`). -/
theorem analyticAt_stepG1With_apply
    {φ : E → Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
    (hφ : ∀ A, AnalyticAt ℝ (fun t ↦ φ t A) p₀) {c : E → F1} (hc : AnalyticAt ℝ c p₀)
    (hc₀ : c p₀ = j p₀)
    (hK : IsUnit (ckern (piF1 hG d₀.ΩD)
      ((d₀.withPair (V p₀) (j p₀)).stepG1InvWith hG (φ p₀) (c p₀)))) (A : F1) :
    AnalyticAt ℝ (fun t ↦ (d₀.withPair (V t) (j t)).stepG1With hG (φ t) (c t) A) p₀ := by
  simp only [stepG1With, withPair_ΩD]
  have hT (v : F1) := h.analyticAt_stepG1InvWith_apply hG hin hφ hc hc₀ v
  -- `exact` hits the maximum recursion depth: the defeq check unfolds `withPair` and
  -- `stepG1With` on both sides; `convert` closes the goal by congruence instead
  convert analyticAt_cdrazin_apply (piF1 hG d₀.ΩD) hT hK A using 2

omit [NeZero N] hin in
/-- **`(Q G₁ Q^*)ᴰ - 𝖺` is analytic** in the pair and an analytic family of operators `G₁`, where
the compressed `Q G₁ Q^*` is invertible at the base point. -/
theorem analyticAt_blockOperatorOf_apply {G₁ : E → Module.End ℂ F1}
    (hG₁ : ∀ A, AnalyticAt ℝ (fun t ↦ G₁ t A) p₀)
    (hK : IsUnit (ckern (piFun hG (LBond S))
      (Qseq S d₀.inN d₀.log (V p₀) ∘ₗ G₁ p₀ ∘ₗ QseqStar S d₀.inN d₀.log (V p₀))))
    (μ : LBond S → Mat) :
    AnalyticAt ℝ (fun t ↦ blockOperatorOf hG S (d₀.withPair (V t) (j t)) (G₁ t) μ) p₀ := by
  have hT (ν : LBond S → Mat) : AnalyticAt ℝ (fun t ↦
      (Qseq S d₀.inN d₀.log (V t) ∘ₗ G₁ t ∘ₗ QseqStar S d₀.inN d₀.log (V t)) ν) p₀ :=
    .linearMap_apply_apply (f := fun t ↦ Qseq S d₀.inN d₀.log (V t)) h.analyticAt_qseq
      (.linearMap_apply_apply (f := G₁) hG₁ (h.analyticAt_qseqStar_apply ν))
  exact (analyticAt_cdrazin_apply _ hT hK μ).sub
    (show AnalyticAt ℝ (fun _ ↦ constraintMul S d₀ μ) p₀ from analyticAt_const)

end PairConcrete.Data.InputsAnalyticAt

/-! ### At the pair `(1, 0)` -/

namespace WilsonLoop

open PairConcrete CompressedInverse SequenceIndex SequenceAverages SequenceOperators

variable [NeZero N] (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) (r : ℝ)

/-- The pair `(1, 0)` with `𝖺 = 1`. -/
local notation "d₁" => pairData (N := N) S r 1 0 1

/-- **At the pair `(1, 0)` the compressed `G₁(1, 0)⁻¹` built with the regular gauge parameter is
invertible**: it is the compressed `G(1)⁻¹ = Δ_𝖺(1)` (`Data.ckern_stepG1InvWith_current`, the
current of `1` vanishing), which is invertible (`landauInvertible_pairData_one`). -/
theorem isUnit_ckern_stepG1InvWith_gaugeParameterReg_pairData_one :
    IsUnit (ckern (piF1 hG (d₁).ΩD) ((d₁).stepG1InvWith hG
      ((d₁).gaugeParameterReg hG) 0)) := by
  have h := (d₁).ckern_stepG1InvWith_gaugeParameterReg_current (hG := hG)
    (fun _ _ ↦ G.complexified.one_mem) (current_one _ hG).symm
  exact h ▸ (landauInvertible_pairData_one S hG r).isUnit_G1

/-- **At the pair `(1, 0)` the compressed `Q G₁(1, 0) Q^*` built with the regular gauge parameter is
invertible**: `G₁(1, 0)` is `G(1)` (`Data.stepG1With_current`), and `Q G(1) Q^*` is invertible
(`landauInvertible_pairData_one`). -/
theorem isUnit_ckern_qseq_stepG1With_gaugeParameterReg_qseqStar_pairData_one :
    IsUnit (ckern (piFun hG (LBond S)) (Qseq S (d₁).inN (d₁).log 1 ∘ₗ
      (d₁).stepG1With hG ((d₁).gaugeParameterReg hG) 0 ∘ₗ
        QseqStar S (d₁).inN (d₁).log 1)) := by
  have hL := landauInvertible_pairData_one S hG r
  have e : (d₁).stepG1With hG
      ((d₁).gaugeParameterReg hG) 0 =
        cdrazin (piF1 hG (d₁).ΩD)
          (DA S hG (d₁) - DeltaPi S hG (d₁) -
            Delta2pi S hG (d₁)) :=
    Data.stepG1With_current (fun _ _ ↦ G.complexified.one_mem) Data.gaugeParameterReg_mem_lieC
      (current_one _ hG).symm
  rw [e, cdrazin_eq_cinv_of_isUnit hL.isUnit_G1]
  exact hL.isUnit_QG1Q

/-! ### The first term of the form of a level, with the regular gauge parameter -/

namespace ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup

variable {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ} {P : ZeroCouplingSetting G L}
  {n m j : ℕ} (hj : j ≤ n) {U : E → Config N (P.chainScales n m).size}
  (hU : Config.AnalyticFamilyAt U p₀) (h1 : U p₀ = 1)

/-- **The layer embedding preserves analyticity** (Core `eq:unit-form`). It is the same linear
map at every configuration of the level (`levelUnitData_embed`). -/
theorem analyticAt_embed_levelUnitData
    {B : E → Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))}
    (hB : AnalyticAt ℝ B p₀) :
    AnalyticAt ℝ (F := LBond (P.levelSeq n m j hj) → Mat)
      (fun p ↦ (P.levelUnitData n m j hj (U p)).embed (B p)) p₀ := by
  simp only [levelUnitData_embed]
  exact (((layerEmbed (P.levelSeq n m j hj) j
    ((DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ hj)).nn_toSeqDom_eq_L_mul_cellNum
        (Nat.succ_le_succ hj))).toContinuousLinearMap).restrictScalars ℝ).analyticAt _ |>.comp hB

/-- **The block term is analytic with its operator and its two arguments** (Core
`eq:unit-form`, `thm:unit-lattice`(iii)). This applies both to fixed forms and to the images
of forms under the varying projection `C` (Supplement `S-prop:current-terms`(c)). -/
theorem analyticAt_unitFormBlockWith_levelUnitData
    {A : E → Module.End ℂ (LBond (P.levelSeq n m j hj) → Mat)}
    (hA : ∀ μ, AnalyticAt ℝ (fun p ↦ A p μ) p₀)
    {B B' : E → Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))}
    (hB : AnalyticAt ℝ B p₀) (hB' : AnalyticAt ℝ B' p₀) :
    AnalyticAt ℝ (fun p ↦ unitFormBlockWith (P.levelUnitData n m j hj (U p))
      (A p) (B p) (B' p)) p₀ := by
  have h := AnalyticAt.linearMap_apply_apply₂
    (β := fun _ ↦ pairLB (P.levelSeq n m j hj) N) (fun _ _ ↦ analyticAt_const)
    (analyticAt_embed_levelUnitData hj (U := U) hB)
    (AnalyticAt.linearMap_apply_apply hA (analyticAt_embed_levelUnitData hj (U := U) hB'))
  simp only [unitFormBlockWith, levelUnitData_embed] at h ⊢
  dsimp only [levelUnitData_S, LinearMap.compl₁₂_apply, LinearMap.comp_apply]
  exact h

include hU h1

/-- **The map `C` of a level is analytic on each form** (Core `def:unit-average`(iii),
`lem:unit-average-bond`(i)). The configuration enters through its average at level `j`. -/
theorem analyticAt_proj_levelUnitData
    (B : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    AnalyticAt ℝ (fun p ↦ (P.levelUnitData n m j hj (U p)).proj B) p₀ := by
  simp only [UnitFormData.proj_apply, levelUnitData_config_eq_unitConfig, levelUnitData_r,
    levelUnitData_sets]
  exact analyticAt_unitProj_unitConfig (P.chainScales n m).odd_L
    (Nat.le_of_succ_le ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj)))
    P.isLogRadius.pos P.isLogRadius.lt_one.le (Nat.le_succ_of_le hj)
    (U := fun p ↦ (U p).cast (P.size_eq_N0_levelSeq n m j hj))
    (hU.cast _) (by rw [h1, Config.cast_one]) _ B

variable {c : E → Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))} (hc : AnalyticAt ℝ c p₀)
  (hc0 : c p₀ = 0)
include hc hc0

/-- **`G₁(U, c)` of a level, with the regular gauge parameter, is real analytic near `(1, 0)`**
(Supplement `S-prop:current-terms`(c)), for every setting, on every torus of the chain, at every
level `j ≤ n`: along a real analytic family `U(p)` of configurations through `1` and a real
analytic family `c(p)` of currents through `0`, `G₁(U(p), c(p))` built with `φ̃` is analytic on
the whole space.  At `p₀` the compressed `D^*D + Σ` and `G₁(1, 0)⁻¹` are invertible
(`isUnit_ckern_lap_add_sumConst_one`,
`isUnit_ckern_stepG1InvWith_gaugeParameterReg_pairData_one`). -/
theorem analyticAt_stepG1Reg_levelUnitData
    (A : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))) :
    AnalyticAt ℝ (F := Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))) (fun p ↦
      (P.levelUnitData n m j hj (U p)).pair.stepG1With G.lieInput_of_compactSpace
        ((P.levelUnitData n m j hj (U p)).pair.gaugeParameterReg G.lieInput_of_compactSpace)
        (c p) A) p₀ := by
  simp only [levelUnitData_pair_eq_withPair, levelUnitData_S]
  have h := inputsAnalyticAt_levelUnitData_pair hj hU h1
  have hin := P.innerLandauInvertible_levelUnitData_one n m j hj
  rw [← h1] at hin
  refine h.analyticAt_stepG1With_apply _ hin (fun A ↦ h.analyticAt_gaugeParameterReg_apply _ ?_ A)
    hc ?_ ?_ A
  · rw [h1, Config.cast_one]
    exact SequenceOperators.isUnit_ckern_lap_add_sumConst_one _ (SequenceAverages.a0_pos _) _
  · rw [hc0, h1, current_one, ← Form1.castₗ_apply, map_zero]
  · rw [hc0, h1, Config.cast_one, current_one, ← Form1.castₗ_apply, map_zero]
    exact isUnit_ckern_stepG1InvWith_gaugeParameterReg_pairData_one _ _ _

/-- **`(Q G₁(U, c) Q^*)ᴰ - 𝖺` of a level, with the regular gauge parameter, is real analytic near
`(1, 0)`** (Supplement `S-prop:current-terms`(c)), on the whole space: `G₁(U, c)` is
(`analyticAt_stepG1Reg_levelUnitData`), and at `p₀` the compressed `Q G₁(1, 0) Q^*` is invertible
(`isUnit_ckern_qseq_stepG1With_gaugeParameterReg_qseqStar_pairData_one`). -/
theorem analyticAt_blockOperatorOf_stepG1Reg_levelUnitData
    (μ : SequenceIndex.LBond (P.levelSeq n m j hj) → Mat) :
    AnalyticAt ℝ (F := SequenceIndex.LBond (P.levelSeq n m j hj) → Mat) (fun p ↦
      PairConcrete.blockOperatorOf G.lieInput_of_compactSpace
      (P.levelSeq n m j hj) (P.levelUnitData n m j hj (U p)).pair
      ((P.levelUnitData n m j hj (U p)).pair.stepG1With G.lieInput_of_compactSpace
        ((P.levelUnitData n m j hj (U p)).pair.gaugeParameterReg G.lieInput_of_compactSpace)
        (c p)) μ) p₀ := by
  have hG₁ := analyticAt_stepG1Reg_levelUnitData hj hU h1 hc hc0
  simp only [levelUnitData_pair_eq_withPair, levelUnitData_S] at hG₁ ⊢
  refine (inputsAnalyticAt_levelUnitData_pair hj hU h1).analyticAt_blockOperatorOf_apply _ hG₁ ?_ μ
  rw [hc0, h1, Config.cast_one, current_one, ← Form1.castₗ_apply, map_zero]
  exact isUnit_ckern_qseq_stepG1With_gaugeParameterReg_qseqStar_pairData_one _ _ _

omit hc hc0 in
/-- **Near `1` the compressed `D^*D + Σ` of a level is invertible**, along a real analytic family
of configurations through `1` (`isUnit_ckern_lap_add_sumConst_one`, by analyticity). -/
theorem eventually_isUnit_ckern_lap_add_sumConst_levelUnitData :
    ∀ᶠ p in 𝓝 p₀, IsUnit (ckern (piF0 G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj (U p)).pair.ΩD)
        (Ds1L (aC (P.levelUnitData n m j hj (U p)).S) (P.levelUnitData n m j hj (U p)).pair.U ∘ₗ
          D0L (aC (P.levelUnitData n m j hj (U p)).S) (P.levelUnitData n m j hj (U p)).pair.U +
            SequenceOperators.sumConst)) := by
  dsimp only [levelUnitData_S]
  simp only [levelUnitData_pair_eq_withPair, Data.withPair_ΩD, Data.withPair_U]
  refine eventually_isUnit_ckern_of_analyticAt _
    (inputsAnalyticAt_levelUnitData_pair hj hU h1).analyticAt_lap_add_sumConst_apply ?_
  rw [h1, Config.cast_one]
  exact SequenceOperators.isUnit_ckern_lap_add_sumConst_one _ (SequenceAverages.a0_pos _) _

/-- **Near `(1, 0)` the compressed `G₁(U, c)⁻¹` of a level built with the regular gauge parameter
is invertible** (`isUnit_ckern_stepG1InvWith_gaugeParameterReg_pairData_one`, by analyticity). -/
theorem eventually_isUnit_ckern_stepG1InvReg_levelUnitData :
    ∀ᶠ p in 𝓝 p₀, IsUnit (ckern (piF1 G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj (U p)).pair.ΩD)
        ((P.levelUnitData n m j hj (U p)).pair.stepG1InvWith G.lieInput_of_compactSpace
          ((P.levelUnitData n m j hj (U p)).pair.gaugeParameterReg G.lieInput_of_compactSpace)
          (c p))) := by
  dsimp only [levelUnitData_S]
  simp only [levelUnitData_pair_eq_withPair, Data.withPair_ΩD]
  have h := inputsAnalyticAt_levelUnitData_pair hj hU h1
  have hin := P.innerLandauInvertible_levelUnitData_one n m j hj
  rw [← h1] at hin
  have hreg : IsUnit (ckern (piF0 G.lieInput_of_compactSpace
      (pairData (N := N) (P.levelSeq n m j hj) P.r 1 0 1).ΩD)
        (Ds1L (aC (P.levelSeq n m j hj)) ((U p₀).cast (P.size_eq_N0_levelSeq n m j hj)) ∘ₗ
          D0L (aC (P.levelSeq n m j hj)) ((U p₀).cast (P.size_eq_N0_levelSeq n m j hj)) +
            SequenceOperators.sumConst)) := by
    rw [h1, Config.cast_one]
    exact SequenceOperators.isUnit_ckern_lap_add_sumConst_one _ (SequenceAverages.a0_pos _) _
  refine eventually_isUnit_ckern_of_analyticAt _ (h.analyticAt_stepG1InvWith_apply _ hin
    (fun A ↦ h.analyticAt_gaugeParameterReg_apply _ hreg A) hc ?_) ?_
  · rw [hc0, h1, current_one, ← Form1.castₗ_apply, map_zero]
  · rw [hc0, h1, Config.cast_one, current_one, ← Form1.castₗ_apply, map_zero]
    exact isUnit_ckern_stepG1InvWith_gaugeParameterReg_pairData_one _ _ _

/-- **Near `(1, 0)` the compressed `Q G₁(U, c) Q^*` of a level built with the regular gauge
parameter is invertible**
(`isUnit_ckern_qseq_stepG1With_gaugeParameterReg_qseqStar_pairData_one`, by analyticity). -/
theorem eventually_isUnit_ckern_qseq_stepG1Reg_qseqStar_levelUnitData :
    ∀ᶠ p in 𝓝 p₀, IsUnit (ckern (piFun G.lieInput_of_compactSpace
      (SequenceIndex.LBond (P.levelUnitData n m j hj (U p)).S))
        (Qseq (P.levelUnitData n m j hj (U p)).S (P.levelUnitData n m j hj (U p)).pair.inN
            (P.levelUnitData n m j hj (U p)).pair.log (P.levelUnitData n m j hj (U p)).pair.U ∘ₗ
          (P.levelUnitData n m j hj (U p)).pair.stepG1With G.lieInput_of_compactSpace
            ((P.levelUnitData n m j hj (U p)).pair.gaugeParameterReg G.lieInput_of_compactSpace)
            (c p) ∘ₗ
          QseqStar (P.levelUnitData n m j hj (U p)).S (P.levelUnitData n m j hj (U p)).pair.inN
            (P.levelUnitData n m j hj (U p)).pair.log
            (P.levelUnitData n m j hj (U p)).pair.U)) := by
  have hG₁ := analyticAt_stepG1Reg_levelUnitData hj hU h1 hc hc0
  dsimp only [levelUnitData_S]
  simp only [levelUnitData_pair_eq_withPair, levelUnitData_S] at hG₁ ⊢
  have h := inputsAnalyticAt_levelUnitData_pair hj hU h1
  simp only [Data.withPair_inN, Data.withPair_log, Data.withPair_U]
  refine eventually_isUnit_ckern_of_analyticAt _ (fun ν ↦ .linearMap_apply_apply
    (f := fun p ↦ Qseq _ _ _ _) h.analyticAt_qseq (.linearMap_apply_apply hG₁
      (h.analyticAt_qseqStar_apply ν))) ?_
  rw [hc0, h1, Config.cast_one, current_one, ← Form1.castₗ_apply, map_zero]
  exact isUnit_ckern_qseq_stepG1With_gaugeParameterReg_qseqStar_pairData_one _ _ _

/-- **Near `(1, 0)` the compressed operators of the step of a level built with the regular gauge
parameter are invertible** (`Data.RegInvertible`): `D^*D + Σ`
(`eventually_isUnit_ckern_lap_add_sumConst_levelUnitData`), `G₁(U, c)⁻¹`
(`eventually_isUnit_ckern_stepG1InvReg_levelUnitData`) and `Q G₁(U, c) Q^*`
(`eventually_isUnit_ckern_qseq_stepG1Reg_qseqStar_levelUnitData`). -/
theorem eventually_regInvertible_levelUnitData :
    ∀ᶠ p in 𝓝 p₀, (P.levelUnitData n m j hj (U p)).pair.RegInvertible G.lieInput_of_compactSpace
      (c p) := by
  filter_upwards [eventually_isUnit_ckern_lap_add_sumConst_levelUnitData hj hU h1,
    eventually_isUnit_ckern_stepG1InvReg_levelUnitData hj hU h1 hc hc0,
    eventually_isUnit_ckern_qseq_stepG1Reg_qseqStar_levelUnitData hj hU h1 hc hc0]
    with p h0 hK hL using ⟨h0, hK, hL⟩

/-- **The first term of the form of a level, with the regular gauge parameter, is real analytic
near `(1, 0)`** (Supplement `S-prop:current-terms`(c)): for every setting, on every torus of the
chain and at every level `j ≤ n`, along a real analytic family `U(p)` of configurations through
`1` and a real analytic family `c(p)` of currents through `0`,
`⟨C B, ((Q G₁(U, c) Q^*)ᴰ - 𝖺) C B'⟩` (`unitFormBlockWith`, `G₁` built with `φ̃`) of the data of
the level at `U(p)` is real analytic at `p₀`, for any two forms `B`, `B'` of the unit lattice.
Apply `analyticAt_unitFormBlockWith_levelUnitData` to the analytic block operator
(`analyticAt_blockOperatorOf_stepG1Reg_levelUnitData`) and the images of the two forms under `C`
(`analyticAt_proj_levelUnitData`). -/
theorem analyticAt_unitFormBlockWith_stepG1Reg_levelUnitData
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    AnalyticAt ℝ (fun p ↦ unitFormBlockWith (P.levelUnitData n m j hj (U p))
      (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace
        (P.levelUnitData n m j hj (U p)).S (P.levelUnitData n m j hj (U p)).pair
        ((P.levelUnitData n m j hj (U p)).pair.stepG1With G.lieInput_of_compactSpace
          ((P.levelUnitData n m j hj (U p)).pair.gaugeParameterReg G.lieInput_of_compactSpace)
          (c p)))
      ((P.levelUnitData n m j hj (U p)).proj B) ((P.levelUnitData n m j hj (U p)).proj B')) p₀ := by
  dsimp only [levelUnitData_S]
  exact analyticAt_unitFormBlockWith_levelUnitData hj (U := U)
    (analyticAt_blockOperatorOf_stepG1Reg_levelUnitData hj hU h1 hc hc0)
    (analyticAt_proj_levelUnitData hj hU h1 B) (analyticAt_proj_levelUnitData hj hU h1 B')

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
