module

public import CoreLean.WilsonLoop.Core.LabelDataBackground
public import CoreLean.WilsonLoop.Core.LabelDataRegular
public import CoreLean.WilsonLoop.Core.LinkRestriction
public import CoreLean.WilsonLoop.Core.SupportRestrictAverages

/-!
# The new background of a stage and the data of the stage — `eq:preparatory-b`

At the stage `m` of the operation on `X`, `j = h + m`, the integral over the fields on `𝖻(D_j)` is
taken with the configuration `Û = U^{(m+1)}_{n,X}` fixed.  Where the factors `φ_m` and `χ'_j` do not
vanish, `Û` is defined, critical, and small, and the data `𝖣` of `U^{(m)}_{n,X}` are near its
averages `V'`: `𝖣 = e^{iB} V'` with a function `B` which vanishes off `𝖻(D_j)` and is at most a
multiple of `δ'_j` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of
`prop:preparatory-tests`, "The new background" and "The function `B`", `eq:preparatory-b`).  The
comparisons of the proof, with `U^{(m)}_{n,X}` and with the minimal configurations of the cubes, all
start from these properties of `Û`.

## Main definitions

* `Label.IsSmallOld.stageNewField`: `Û` as a gauge field.
* `Label.IsSmallOld.StageNewBackground`: the properties of `Û`, with the bounds `α` of its
  plaquettes and `ν` of the deviation of the data `𝖣`.
* `MinimiserConstants.IsStageSettingAt`: the hypotheses on the numbers at one stage.

## Main statements

* `MinimiserConstants.exists_stageNewBackground`: these properties hold with
  `α = 2 B₃ a_⋆` and `ν = A δ'_j`, for small `a_⋆` and `δ'_j`.
* `Label.IsSmallOld.StageNewBackground.exists_eqOnLayers_expMul`: `𝖣 = e^{iB} V'`
  (`eq:preparatory-b`).

## Implementation notes

* **The central bonds.**  The Core bounds `B` at the central bonds of `𝖼(D_j)` by
  `lem:central-bond`, from the bound of the test `χ'_j` on `D*_j`.  Here `𝖣` is the field
  `eq:label-data` at the coordinates `g_jB_j` (`eq:preparatory-field`,
  `MinimiserConstants.IsStageFieldConstant.realStageStep_eqOnLayers`), whose deviation from `V'`
  `Label.IsSmallOld.exists_deviationOnLayersLe_realStageStep` bounds on all of `𝖻(D_j)`.
* **`U^{(m)}_{n,X}` is defined** (`prop:preparatory-tests`(i), first part) is a field of the
  structure, as `𝖣` is near the regular data `V'`.

## References

* Core, `prop:preparatory-tests`, `eq:preparatory-b`, `eq:preparatory-field`,
  `def:successive-sequences`(iii), `lem:two-minimisers`(i), `prop:comparison`(i), `thm:minimiser`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **The configuration `Û = U^{(m+1)}_{n,X}` of the next stage as a gauge field** (Core, the proof
of `prop:preparatory-tests`), at the data `V^{(m+1)}` formed from `W = V^{(m)}`: continued off `X`
by the datum `V₀` of its data. -/
def stageNewField (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) : GField G C.size :=
  (hX.stageMinimiser hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)).extend
    (hX.stageLocalData hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)).background

/-- The reference field `V^{(j)}_X` of the stage is the average `M^j(Û)`. -/
theorem stageReferenceField_eq_fieldAverage_stageNewField (m : ℕ) (hm : P.oldOrder n + m < n)
    (W : Data G C.toScales) :
    hX.stageReferenceField hL 𝔫 m hm W = fieldAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le (hX.stageNewField hL 𝔫 m hm W) :=
  rfl

/-- **The new background of the stage `m`** (Core, the proof of `prop:preparatory-tests`, "The new
background" and "The function `B`") at the data `W = V^{(m)}`: the properties of the configuration
`Û = U^{(m+1)}_{n,X}` (`stageNewField`) and of the data `𝖣` of `U^{(m)}_{n,X}`, with bounds `α` and
`ν`.  The sequences are the `m`-th and the `(m+1)`-st one, localised to `X`; `V' = M^•(Û)` are the
averages of `Û`. -/
structure StageNewBackground (α ν : ℝ) (m : ℕ) (hm : P.oldOrder n + m < n)
    (W : Data G C.toScales) : Prop where
  /-- `Û` is critical on `X` for its sequence, in `𝔘_X(a^v_0)`. -/
  isCritical : IsCritical 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
    ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v
    (hX.stageLocalData hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W))
    (SupportField.restrict _ (hX.stageNewField hL 𝔫 m hm W))
  /-- `Û` is in the axial gauge of its sequence. -/
  isAxialGaugeOn : (hX.stageLocalSeq hL 𝔫 (m + 1)).IsAxialGaugeOn
    ((C.pi n ℓ.ord_le).unionSites X) 𝔫.𝔱 𝔫.cubeTest.hr
    (hX.stageLocalData hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W))
    (SupportField.restrict _ (hX.stageNewField hL 𝔫 m hm W))
  /-- `|Û(∂p) - 1| ≤ α (a₀/a_l)²` for the plaquettes `p` in the domain of the index `l` of the
  sequence of `Û` in `X`. -/
  plaqDev_le : ∀ l ≤ C.k, ∀ x μ ρ, plaqCorners x μ ρ ⊆ (C.pi n ℓ.ord_le).unionSites X ∩
      (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω l →
    (plaqDev (hX.stageNewField hL 𝔫 m hm W) (x, μ, ρ) : ℝ) ≤
      α * (C.spacing 0 / C.spacing l) ^ 2
  /-- `Û` is critical on `X` for the `m`-th sequence and the data `V'`. -/
  isCritical_averages : IsCritical 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
    ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v
    (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W))
    (SupportField.restrict _ (hX.stageNewField hL 𝔫 m hm W))
  /-- The data `V'` are regular for the `m`-th sequence, with the constant `2 L² α`. -/
  isRegularData_averages : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
    ((C.pi n ℓ.ord_le).unionSites X)
    (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W)) (2 * ((C.L : ℝ) ^ 2 * α))
  /-- `U^{(m)}_{n,X}` is defined: its data `𝖣` are regular with the constant `a^v_1`. -/
  isStageRegular : hX.IsStageRegular hL 𝔫 m W
  /-- The data `𝖣` are within `ν` of `V'` on the layers of the `m`-th sequence in `X`. -/
  deviationOnLayersLe : (hX.stageLocalData hL 𝔫 m W).DeviationOnLayersLe
    (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
    (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W)) ν
  /-- The data `𝖣` are `V'` on the bonds of these layers off `𝖻(D_j)`. -/
  apply_eq_averages : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
    b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
    (⟨i, b⟩ : C.toScales.Bond) ∉
      ℓ.stageVariableBonds P.toOperationParams X (P.oldOrder n + m) hm →
    hX.stageLocalData hL 𝔫 m W i b.1 b.2 =
      Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W) i b.1 b.2

variable {hX hL 𝔫}

/-- **The function `B` of `eq:preparatory-b`** (Core): the data `𝖣` of `U^{(m)}_{n,X}` are
`e^{iB} V'` on the layers of the `m`-th sequence in `X`, with a function `B` with values in `𝔤`,
`‖B‖_∞ ≤ (π/2) ν`, which vanishes off `𝖻(D_j)`; for `0 ≤ ν ≤ r_G`. -/
theorem StageNewBackground.exists_eqOnLayers_expMul {α ν : ℝ} {m : ℕ} {hm : P.oldOrder n + m < n}
    {W : Data G C.toScales} (h : hX.StageNewBackground hL 𝔫 α ν m hm W) (hν : 0 ≤ ν)
    (hνr : ν ≤ 𝔫.cubeTest.r) :
    ∃ B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG,
      (hX.stageLocalData hL 𝔫 m W).EqOnLayers (hX.stageLocalSeq hL 𝔫 m)
        ((C.pi n ℓ.ord_le).unionSites X)
        (Data.expMul 𝔫.cubeTest.hG B
          (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W))) ∧
      (∀ i b, ‖LieSpace.val (B i b)‖ ≤ Real.pi / 2 * ν) ∧
      ∀ i b, (⟨i, b⟩ : C.toScales.Bond) ∉
        ℓ.stageVariableBonds P.toOperationParams X (P.oldOrder n + m) hm → B i b = 0 := by
  classical
  obtain ⟨B, hB, hn⟩ := h.deviationOnLayersLe.exists_eqOnLayers_expMul 𝔫.cubeTest.hr
    𝔫.cubeTest.hG hν hνr
  refine ⟨_, hB.expMul_mask (fun i b ↦ (⟨i, b⟩ : C.toScales.Bond) ∈
    ℓ.stageVariableBonds P.toOperationParams X (P.oldOrder n + m) hm)
      fun i hi b hb h₁ h₂ hbD ↦ h.apply_eq_averages i hi b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)
        hbD, fun i b ↦ ?_, fun i b hb ↦ ite_eq_right hb⟩
  split_ifs
  · exact hn i b
  · simpa using by positivity

end Label.IsSmallOld

/-! ### The new background exists -/

variable [NeZero N] {r : ℝ} {L : ℕ}

/-- The hypotheses of `MinimiserConstants.IsStageSetting` at the single scale `j = h + m`
(Core, proof of `prop:preparatory-tests`, `eq:preparatory-b`). Only the threshold at this
scale is used to construct the new background. -/
structure MinimiserConstants.IsStageSettingAt (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (c : ℝ) {C : CubeSystem} (𝔫 : StageNumbers C G)
    (P : ROperationParams) (j : ℕ) : Prop where
  /-- The setting of `thm:minimiser`. -/
  minimiserSetting : 𝔫.MinimiserSetting K hr hG eMc
  /-- The transport rule of `prop:preparatory-tests`. -/
  usesMeanTransports : 𝔫.UsesMeanTransports
  /-- The softness is positive. -/
  κs_pos : 0 < 𝔫.κs
  /-- The upper bound on the softness. -/
  κs_le : 𝔫.κs ≤ 1 / 4
  /-- The operation constant is small. -/
  two_mul_aStar_le : 2 * P.aStar ≤ c
  /-- The threshold of this stage is small. -/
  δ'_le : P.δ' j ≤ c

/-- **The new background of a stage** (Core, the proof of `prop:preparatory-tests`, "The new
background", "The function `B`", `eq:preparatory-b`).  For a compact connected group and numbers `K`
of `thm:minimiser` there are `c > 0` and `A ≥ 1`, which depend on `K` only, with the following
property.  Let the tests have the setting of `thm:minimiser` and use the mean transports,
`0 < κ_s ≤ ¼`, let `2 a_⋆ ≤ c` and `δ'_j ≤ c`, `j = h + m`, and let `φ_m = χ^{(m+1)}_X 𝟏^{(m+1)}_X`
and `χ'_j` not vanish at the data `W = V^{(m)}`.  Then `Û = U^{(m+1)}_{n,X}` has the properties of
`Label.IsSmallOld.StageNewBackground` with `α = 2 B₃ a_⋆` and `ν = A δ'_j`. -/
theorem MinimiserConstants.exists_stageNewBackground [ConnectedSpace G.carrier]
    (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}
        {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ}
        (hm : P.oldOrder n + m < n) (W : Data G C.toScales),
        K.IsStageSettingAt hr hG eMc c 𝔫 P (P.oldOrder n + m) →
        hX.stageFactor hL 𝔫 m hm W ≠ 0 → hX.stageDeviationTest hL 𝔫 m hm W ≠ 0 →
        hX.StageNewBackground hL 𝔫 (K.B₃ * (2 * P.aStar)) (A * P.δ' (P.oldOrder n + m)) m hm W := by
  obtain ⟨c₀, hc₀, hfield⟩ := K.exists_isStageFieldConstant hr hG
  obtain ⟨c₁, A₁, hc₁, hA₁, hdev⟩ :=
    Label.IsSmallOld.exists_deviationOnLayersLe_realStageStep hr hG L
  obtain ⟨c₂, A₂, hc₂, hA₂, hreg⟩ :=
    Label.IsSmallOld.exists_isRegularData_realStageStep hr hG L
  have hB₃ := K.B₃_nonneg
  have hs := regAvgSmallConst_pos G hr.pos K.L_pos
  have hf := fluctCoordRadius_pos hr.pos K.L_pos
  -- `c x ≤ m` for the coefficients `c ≤ T`, with `m` the least right side
  obtain ⟨T, hT₁, hT₂, hT₃⟩ : ∃ T : ℝ, 1 ≤ T ∧ A₂ * (K.B₃ + 4) ≤ T ∧ (L : ℝ) ^ 2 * K.B₃ ≤ T :=
    ⟨1 + A₂ * (K.B₃ + 4) + (L : ℝ) ^ 2 * K.B₃, by nlinarith [sq_nonneg (L : ℝ)],
      by nlinarith [sq_nonneg (L : ℝ)], by nlinarith⟩
  refine ⟨min (min c₀ (min K.a₁v (min c₁ (min c₂ (regAvgSmallConst G r L))) / T))
      (fluctCoordRadius r L / (5 * Real.pi)), 5 * Real.pi / 4 * A₁,
    lt_min (lt_min hc₀ (div_pos (lt_min K.a₁v_pos (lt_min hc₁ (lt_min hc₂ hs)))
      (one_pos.trans_le hT₁))) (by positivity), by nlinarith [Real.pi_gt_three], ?_⟩
  intro eMc C 𝔫 n ℓ P X hX hL m hm W h h₁ h₂
  have hS := h.minimiserSetting
  have hP := h.two_mul_aStar_le
  have hδ := h.δ'_le
  have ha := P.aStar_pos
  have hδ₀ := P.δ'_pos (P.oldOrder n + m)
  have hTpos : 0 < T := one_pos.trans_le hT₁
  simp only [le_min_iff, le_div_iff₀ hTpos] at hP hδ
  obtain ⟨⟨hP₀, hPa, hP₁, hP₂, hPs⟩, -⟩ := hP
  obtain ⟨⟨hδc₀, hδa, hδ₁, hδ₂, -⟩, hδf⟩ := hδ
  have hδ' : 5 * Real.pi / 4 * P.δ' (P.oldOrder n + m) ≤ 4 * P.δ' (P.oldOrder n + m) := by
    nlinarith [Real.pi_lt_d2]
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  set V := ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W
  -- the coordinates of the stage, and the data of `Û`
  have hB := hX.norm_lieForm_stageScaledCoordinate_le_δ' (hL := hL) h.κs_pos h.κs_le hδf h₂
  have hV : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
      ((C.pi n ℓ.ord_le).unionSites X) (hX.stageLocalData hL 𝔫 (m + 1) V) (2 * P.aStar) := by
    by_contra h
    exact h₁ (by rw [Label.IsSmallOld.stageFactor, Label.IsSmallOld.stageRegularIndicator,
      ite_eq_right h, mul_zero])
  have hstep := hfield.realStageStep_eqOnLayers hS h.usesMeanTransports h.κs_pos h.κs_le
    hX hL hm W hP₀ hδc₀ h₁ h₂
    (W := hX.stageLocalData hL 𝔫 (m + 1) V) ⟨fun _ _ _ _ _ _ ↦ rfl⟩
  -- the numbers
  have hBT : K.B₃ ≤ T := (by nlinarith : K.B₃ ≤ A₂ * (K.B₃ + 4)).trans hT₂
  have h4T : 4 ≤ T := (by nlinarith : 4 ≤ A₂ * (K.B₃ + 4)).trans hT₂
  have haB {x : ℝ} (h : 2 * P.aStar * T ≤ x) : K.B₃ * (2 * P.aStar) ≤ x := by nlinarith
  have hδB {x : ℝ} (h : P.δ' (P.oldOrder n + m) * T ≤ x) :
      5 * Real.pi / 4 * P.δ' (P.oldOrder n + m) ≤ x := by nlinarith
  have haK : 2 * P.aStar ≤ K.a₁v := by nlinarith
  have hα : 0 ≤ K.B₃ * (2 * P.aStar) := by positivity
  have hαs : (C.L : ℝ) ^ 2 * (K.B₃ * (2 * P.aStar)) ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L := by
    nlinarith
  have hsum : A₂ * (K.B₃ * (2 * P.aStar) + 5 * Real.pi / 4 * P.δ' (P.oldOrder n + m)) ≤
      𝔫.cubeTest.a₁v := by
    rw [hS.a₁v_eq]
    obtain ⟨x, hx₁, hx₂, hx⟩ : ∃ x : ℝ, 2 * P.aStar ≤ x ∧ P.δ' (P.oldOrder n + m) ≤ x ∧
        x * T ≤ K.a₁v :=
      ⟨max (2 * P.aStar) (P.δ' (P.oldOrder n + m)), le_max_left _ _, le_max_right _ _, by
        rw [max_mul_of_nonneg _ _ hTpos.le]; exact max_le hPa hδa⟩
    calc _ ≤ A₂ * (K.B₃ * x + 4 * x) :=
        mul_le_mul_of_nonneg_left (add_le_add (by gcongr) (hδ'.trans (by gcongr))) (by linarith)
      _ = A₂ * (K.B₃ + 4) * x := by ring
      _ ≤ T * x := by gcongr; linarith
      _ ≤ _ := by rwa [mul_comm]
  -- `Û` is the minimal configuration of its data
  have H₀ := hS.minimiserHyp_stageLocalSeq hX hL m
  have H := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have hV' := hV.mono (haK.trans hS.a₁v_eq.ge)
  have hmin := hX.stageMinimiser_eq hL 𝔫 H.toMinimiserUniquenessHyp V
  have hres : SupportField.restrict _ (hX.stageNewField hL 𝔫 m hm W) =
      hX.stageMinimiser hL 𝔫 (m + 1) V := SupportField.restrict_extend _ _
  have hU := (Label.IsSmallOld.localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL
    (by positivity) haK hV).1
  have hcrit := H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl hV'
    (H.isMinimal_axialMinimiser 𝔫.𝔱 hV')
  have hax := H.isAxialGaugeOn_axialMinimiser 𝔫.𝔱 hV'
  rw [← hmin, ← hres] at hcrit hax
  have hΩ := hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m
  exact
    { isCritical := hcrit
      isAxialGaugeOn := hax
      plaqDev_le := fun l hl x μ ρ hx ↦
        plaqDev_extend_le_of_mem_regularFields _ 𝔫.cubeTest.hG hα hU _ hl hx
      isCritical_averages := hcrit.restrict_averages_of_Ω_subset hΩ H.two_mul_L_le H₀.two_mul_L_le
        H.hasCollar H₀.hasCollar subset_rfl
      isRegularData_averages := isRegularData_averages_extend_of_mem_regularFields _ _
        H₀.two_mul_L_le H₀.hasCollar _ hΩ subset_rfl 𝔫.cubeTest.hG hα hαs hU _
      isStageRegular := (hstep.isRegularData_iff H₀.two_mul_L_le H₀.hasCollar).1
        ((hreg hS hX hL hm (by positivity) haK (haB hP₂) (hδB hδ₂) hV hB).mono hsum)
      deviationOnLayersLe := fun i hi b hb hb₁ hb₂ ↦ by
        rw [← bondDeviation_congr (hstep.layer i hi b hb hb₁ hb₂) rfl]
        refine (hdev hS hX hL hm (by positivity) haK (haB hP₁) (hδB hδ₁) hV hB i hi b hb hb₁
          hb₂).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
      apply_eq_averages := fun i hi b hb hbX hbD ↦ by
        obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbX
        rw [← hstep.layer i hi b hb hb₁ hb₂]
        exact Label.IsSmallOld.realStageStep_apply_eq_averages hS hX hL hm (by positivity) haK hV _
          hi hb hbX hbD }

end CoreLean.WilsonLoop
