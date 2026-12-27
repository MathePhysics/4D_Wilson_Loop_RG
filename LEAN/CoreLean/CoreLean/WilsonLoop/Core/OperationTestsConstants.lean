module

public import CoreLean.WilsonLoop.Core.BoxDensityThreshold
public import CoreLean.WilsonLoop.Core.ChainBoxAtTermSmall
public import CoreLean.WilsonLoop.Core.LabelDataLastStage
public import CoreLean.WilsonLoop.Core.LabelDataRealExists
public import CoreLean.WilsonLoop.Core.LastTestsSmall
public import CoreLean.WilsonLoop.Core.OperationTests
public import CoreLean.WilsonLoop.Core.OperationTestsBox
public import CoreLean.WilsonLoop.Core.OperationTestsSmall

/-!
# `lem:operation-tests` at small couplings

The statement and the proof of `lem:operation-tests` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`): for small couplings the hypotheses
`Label.IsSmallOld.OperationTestsHold` on the fields of a small and old component imply the
conclusions `Label.IsSmallOld.OperationFactorsEqOne`.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsOperationTestsConstants`: the lemma, as a condition on
  its constants.
* `CoreLean.WilsonLoop.MinimiserConstants.HasOperationTestsThresholds`: it holds for small `a_⋆`,
  then large `M`, and then small couplings, with a threshold of `M` which does not depend on `a_⋆`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isOperationTestsConstants`: the lemma holds,
  for numbers at which `prop:preparatory-tests` and `prop:last-tests` do.

## Implementation notes

* **The proof.**  The box is defined and has a centre (`HasSupportMovedMinimiser.exists_isBoxAt`),
  so that `φ_Λ` does not vanish.  In a gauge of the box the fields `F`, `B'` and `B_j` satisfy the
  hypotheses of `lem:label-data-real`(i)
  (`HasSupportMovedMinimiser.exists_isRegularData_realLabelData`), which gives the regularity of the
  data of all stages with `2a_⋆`.  Its proof has `lem:two-minimisers`(ii) as a hypothesis, which is
  one here too.  Then `prop:last-tests` gives `χ^{(N)}_X = 1`, and
  `prop:preparatory-tests` the induction from `m + 1` to `m`.
* **The order of the constants** is that of `sec:constants`: `a_⋆` is small in terms of the numbers
  of the minimisers and of `M_c`, then come the constants of `def:admissible`, the block size `M`,
  and last the bound `γ₀` of the couplings, which may depend on all the others.

## References

* Core, `lem:operation-tests`, `lem:label-data-real`, `prop:last-tests`, `prop:preparatory-tests`,
  `eq:a-star`, `sec:constants`.
-/

@[expose] public section

open Finset Filter

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N] {r : ℝ} {L : ℕ}

/-- **`lem:operation-tests` holds for couplings of at most `γ₀`** (Core), at the numbers `K` of
`thm:minimiser`, the block size `M_c = L^{eMc}`, the number `c₉` of `prop:free-data`, the constants
`a_⋆` and `β` of the operation, the constants `a` of `def:admissible` and the block size `M`.  Let
`S` be an admissible system with `κ_s ≤ ¼ β`, let the tests use the mean transports, let the
operation have the thresholds `δ'_i` and the depth of `def:admissible`, and let `X` be small and
old.  At all data `V` of the label, coordinates `B` of its stages and outer variables `A'` at which
the tests of `OperationTestsHold` do not vanish, the conclusions `OperationFactorsEqOne` hold. -/
def MinimiserConstants.IsOperationTestsConstants (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (c₉ aStar : ℝ) (a : AdmissibleConstants)
    (β : ℝ) (M : ℕ) (γ₀ : ℝ) : Prop :=
  ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
  ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G),
    𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
  ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
    (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
    𝔫.HasSystemNumbers n → P.β = β → S.κs ≤ P.β / 4 → P.aStar = aStar →
    P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
  ∀ (R : SignedPerm (Fin 4)) (V : Data G S.toScales)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG)
    (A' : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace 𝔫.cubeTest.hG),
    hX.OperationTestsHold hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V B (fun j μ y ↦ val (A' j (μ, y))) →
    hX.OperationFactorsEqOne hL 𝔫 (a.cascadeThreshold S.L ĝ) R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V A'

/-- **The lemma for some bound `γ` of the couplings gives it for every smaller one**: `γ` enters
`def:admissible` only as a bound of the couplings (`ParameterSystem.IsAdmissible.withGamma`), and
the depth and the thresholds `δ'_i` do not read it. -/
theorem MinimiserConstants.IsOperationTestsConstants.withGamma {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ aStar : ℝ} {a : AdmissibleConstants}
    {β : ℝ} {M : ℕ} {γ₀ : ℝ} (h : K.IsOperationTestsConstants hr hG eMc c₉ aStar a β M γ₀) {γ : ℝ}
    (hγ : 0 < γ) (hle : γ ≤ a.γ) :
    K.IsOperationTestsConstants hr hG eMc c₉ aStar (a.withGamma γ hγ) β M γ₀ :=
  fun S ĝ hadm ↦ h S ĝ (hadm.withGamma a.γ_pos (hadm.ref_k_le_gamma.trans hle))

/-- **There are numbers with which `lem:operation-tests` holds** (Core, `eq:a-star`,
`sec:constants`), at the numbers `K` of `thm:minimiser`, the block size `M_c = L^{eMc}` and the
number `c₉` of `prop:free-data`: there are `a₀ > 0` and a bound from below of the block size `M`,
such that for every larger `M`, every `a_⋆ ≤ a₀`, all constants `a` of `def:admissible` with
`p₀ ≥ 0` and every `β > 0` the lemma holds for the couplings of at most some `γ₀ > 0`
(`IsOperationTestsConstants`).  The bound of `M` does not depend on `a_⋆`, `a` and `β`, as the
construction chooses `M` before them. -/
def MinimiserConstants.HasOperationTestsThresholds (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (c₉ : ℝ) : Prop :=
  ∃ a₀ > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∀ a : AdmissibleConstants, 0 ≤ a.p₀ → ∀ β : ℝ, 0 < β → ∃ γ₀ > (0 : ℝ),
      K.IsOperationTestsConstants hr hG eMc c₉ aStar a β M γ₀

/-- **The factors of the stages in the coordinates** (Core, `lem:operation-tests`), at given
numbers: for numbers `K` and `Kd` of `thm:minimiser` and `lem:support-moved-minimiser` and numbers
of `prop:free-data`, `prop:box-general` and `lem:two-minimisers`(ii) there is `a₀ > 0` such that for
every `a_⋆ ≤ a₀` at which `prop:preparatory-tests` and `prop:last-tests` hold, constants `a` of
`def:admissible` with `p₀ ≥ 0`, `β > 0` and block size `M` with `A₂M⁶e^{-δ₂M} ≤ 1`, the lemma holds
for the couplings of at most some `γ₀ > 0`. -/
theorem HasSupportMovedMinimiser.exists_isOperationTestsConstants
    {hr : G.IsLogRadius r} {hG : G.LieInput} (hL : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ > (0 : ℝ), ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∀ {A₁ δ₁ c₁ A₂ δ₂ c₂ : ℝ},
      0 ≤ A₁ → 0 < δ₁ → 0 < c₁ → K.IsPreparatoryConstants hr hG eMc aStar A₁ δ₁ c₁ →
      0 ≤ A₂ → 0 < δ₂ → 0 < c₂ → K.IsLastTestsConstants hr hG eMc c₉ aStar A₂ δ₂ c₂ →
      ∀ a : AdmissibleConstants, 0 ≤ a.p₀ → ∀ β : ℝ, 0 < β → ∀ M : ℕ,
        A₂ * (M : ℝ) ^ 6 * Real.exp (-(δ₂ * M)) ≤ 1 →
          ∃ γ₀ > (0 : ℝ), K.IsOperationTestsConstants hr hG eMc c₉ aStar a β M γ₀ := by
  obtain ⟨cb, C₂₄, hcb, hC₂₄, Hbox⟩ := hS.exists_isBoxAt hL hK hMc hc hb
  obtain ⟨a₀, δ, ha₀, hδ, Hleaf⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  have ha₁ := K.a₁v_pos
  refine ⟨min a₀ (K.a₁v / 2), by positivity, fun aStar ha haa A₁ δ₁ c₁ A₂ δ₂ c₂ hA₁ hδ₁ hc₁ hpr hA₂
    hδ₂ hc₂ hlast a hp₀ β hβ M hM ↦ ?_⟩
  obtain ⟨haa₀, haa₁⟩ := le_min_iff.1 haa
  obtain ⟨c₁₀', cX, hc₁₀', -, hcX, Hleaf⟩ := Hleaf aStar ha haa₀
  have hrpos := hr.pos
  have hlog := Real.log_pos one_lt_two
  obtain ⟨γ₁, hγ₁, G₁⟩ := hpr.exists_earlierTestsPass hδ₁ hc₁ (by positivity) a hp₀ hβ
  obtain ⟨γ₂, hγ₂, G₂⟩ := hlast.exists_cascadeFunction_eq_one (by omega) hA₂ hδ₂ hc₂ ha a hp₀ hM
  obtain ⟨γ₃, hγ₃, G₃⟩ := a.exists_isBoxSmall_and_mul_le L M (c := min cb c₁₀') (by positivity)
    (5 * C₂₄ * (M : ℝ) ^ 7) hcb
  obtain ⟨γ₄, hγ₄, G₄⟩ := a.exists_labelDataSize_le (L := L) (by omega) M hδ
    (c := min cX (min r (Real.log 2))) (by positivity) aStar 5
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, ?_⟩
  rintro S ĝ hadm rfl hγ hL28 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum rfl hκ rfl hN hδ' R V B A' h
  simp only [le_min_iff] at hγ
  obtain ⟨⟨hg₁, hg₂⟩, hg₃, hg₄⟩ := hγ
  have hSL := h𝔫.L_eq
  have hn := ℓ.ord_le
  have hεn := S.ε_pos n hn
  have hκ' : S.κs ≤ 1 / 4 := by linarith [P.β_le, P.β_pos]
  have hκ₀ : 0 < 𝔫.κs := hnum.κs_eq ▸ S.κs_pos
  obtain ⟨hsm, hϑ⟩ := G₃ hadm hSL rfl hg₃ n hn
  obtain ⟨hδc, hsize⟩ := G₄ hadm hSL rfl hg₄ P rfl n hn hX.oldOrder_lt hN hδ'
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  set Vt := ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth with hVt
  -- the box
  have hden : ℓ.DenominatorHyp K hr hG eMc a (ĝ S.k) S ĝ 𝔫 P X (Vt n) :=
    { h.isBoxTested with
      isAdmissible := hadm
      ref_le := le_rfl
      κs_le := hκ'
      minimiserSetting := h𝔫
      κs_eq := hnum.κs_eq
      g_eq := hnum.g_eq n le_rfl
      ε_eq := hnum.ε_eq n le_rfl
      isSmallOld := hX }
  obtain ⟨Ve, hVe, hz⟩ := Hbox hden hL28 ht.symm (hsm.mono (min_le_left _ _)) hϑ
  specialize hz R
  set z := ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ (5 * S.ε n) Ve with hzdef
  have hdef : ℓ.IsBoxDefinedAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (Vt n) := by
    have hbg := hz.boxBackgroundProperty.hasBoxBackground_of_isFreeDataRegion hX.isFreeDataRegion
      (LatticeSymm.ofSignedPerm R)
    exact ⟨hbg, CubeTestParams.boxBackground_eq_of_mem_extensions hbg hz.outer_mem ▸
      hz.isBoxPairCentreAt.isFreeDefined⟩
  have hφ := h.boxFactor_ne_zero hdef
  have hout : ∀ b ∈ S.outerBonds n hn ((S.pi n hn).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 = Vt n b.1 b.2 :=
    fun b hb ↦ hz.outer_eq hb
  -- the gauge
  obtain ⟨v, hv, hvΛ, hDh, hB'⟩ := hX.exists_blockGauge_boxFields h𝔫 hL28
    (by rw [hnum.ε_eq _ (P.oldOrder_le n)]; exact ENNReal.ofReal_ne_top) hz.isBoxPairCentreAt
    hz.isBoxGaugeAt hz.isMoveGaugeReal
    ((hδc n le_rfl).trans ((min_le_right _ _).trans (min_le_left _ _))) hout hφ
  have hvX : ∀ x ∉ (S.pi n hn).unionSites X, v x = 1 := fun x hx ↦
    hvΛ x fun h ↦ hx (hX.treatedBox_subset_unionSites h)
  have hout' : ∀ b ∈ S.outerBonds n hn ((S.pi n hn).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), (Ve.toConfig b.1 b.2 : GLN) = Vt.gauge v n b.1 b.2 :=
    fun b hb ↦ congrArg Subtype.val ((hout b hb).trans
      (Data.gauge_apply_of_notMem_bondsMeeting hvΛ _ (Scales.mem_outerBonds.1 hb).2).symm)
  have hF : IsRealFields hX hL28 𝔫 (5 * S.ε n) Ve (Vt.gauge v)
      ((Vt.gauge v).toComplex.bondRows (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) z
        z.outer.toConfig)) (B.gauge v) :=
    { plaqSmallOn := hVe
      box := fun i hi b hb ↦ ⟨(hB' i hi b hb).2.1, (hB' i hi b hb).2.2.le⟩
      norm_coord_le := fun m hm ↦ by
        have h3 : 3 ≤ S.cellNum (P.oldOrder n + m + 1) := S.three_le_cellNum_succ (hm.trans_le hn)
        have : NeZero (S.L * S.cellNum (P.oldOrder n + m + 1)) :=
          ⟨mul_ne_zero S.L_pos.ne' (by omega)⟩
        refine (norm_lieForm_le_iff (P.δ'_pos _).le).2 fun b ↦ ?_
        rw [Label.StageCoordinates.norm_val_gauge]
        exact (h.norm_val_lt m hm b).le
      isRegularData := hDh }
  have h16 : (S.M : ℝ) ^ 16 * (5 * S.ε n) ≤ 5 * c₁₀' := by
    linarith [(hsm.mono (min_le_right _ _)).pow_sixteen_mul_ε_le]
  have h5 : (S.M : ℝ) ^ 5 * S.R n * (5 * S.ε n) ≤ 5 * c₁₀' := by
    linarith [(hsm.mono (min_le_right _ _)).pow_five_mul_R_mul_ε_le]
  obtain ⟨W, hW, hWreg⟩ := Hleaf S.toCubeSystem hL28 𝔫 h𝔫 h𝔱 n ℓ P X hX rfl (5 * S.ε n)
    (by positivity) h16 h5 (hsize.trans (min_le_left _ _)) R Ve
    (Vt.gauge v) _ (B.gauge v) hF
  -- the data of the last stage are those of the lemma
  have hWV : W = hX.supportStageData hL28 𝔫 P.depth (Vt.gauge v) :=
    Data.toComplex_injective <| hW.trans <| hX.lastStageData_bondRows_eq_toComplex hL28 𝔫 hout'
      (fun i hi b hb ↦ (hB' i hi b hb).1) fun _ _ _ _ _ _ ↦ rfl
  have hWE : W.EqOnLayers (hX.stageLocalSeq hL28 𝔫 P.depth) ((S.pi n hn).unionSites X)
      (hX.stageLocalData hL28 𝔫 P.depth
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth)) := by
    rw [hWV, Label.stageData_gauge]
    exact hX.supportStageData_eqOnLayers hL28 𝔫 _ _
  have ha₁' : 2 * P.aStar ≤ 𝔫.cubeTest.a₁v := by
    rw [h𝔫.cubeTest_eq]
    change _ ≤ K.a₁v
    linarith
  refine h.operationFactorsEqOne hκ₀ ha₁'
    (fun m hm ↦ (hδc _ hm.le).trans ((min_le_right _ _).trans (min_le_right _ _))) hdef
    (fun m hm ↦ isRegularData_stageLocalData_of_realLabelData h𝔫 ha₁' h.isStageCoordinate hv hvX
      hWE hWreg hm) ?_ fun m hm ↦ ?_
  · exact (G₂ S ĝ hadm rfl hg₂ hL28 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ' rfl hN (hδ' n le_rfl) R Vt hφ
      h.isBoxTested).2
  · exact G₁ S ĝ hadm hg₁ hL28 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum rfl hκ rfl hN hδ' m hm _ _

end CoreLean.WilsonLoop
