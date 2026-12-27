module

public import CoreLean.WilsonLoop.Core.OperationTestsConstants
public import CoreLean.WilsonLoop.Core.StepFactorsComponent

/-!
# The factors of the steps in a treated component — `lem:step-factors-component`

At the fields where the factors of `lem:operation-tests` do not vanish, every factor of the steps
`j + 1`, `h ≤ j < n`, in a small and old component `X` which reads a field of `X` outside `W_h^{∼1}`
equals one or is a function of the outer variable `A'_j` alone, up to the factors which
`prop:preparatory` excepts (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:step-factors-component`).  The conclusions are collected in `Label.StepFactorsReduce`:
one equation for `ζ χ_j`, one for `χ'^{loc}_j`, and the equivalence for `𝟏_reg`.

## Main definitions

* `CoreLean.WilsonLoop.Label.StepFactorsReduce`: the conclusions.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStepFactorsConstants`: the lemma holds for couplings of
  at most `γ₀`.

## Main results

* `CoreLean.WilsonLoop.Label.IsSmallOld.OperationFactorsEqOne.stepFactorsReduce`: the conclusions
  follow from those of `lem:operation-tests`, for explicit conditions on the numbers.
* `CoreLean.WilsonLoop.MinimiserConstants.IsOperationTestsConstants.exists_isStepFactorsConstants`:
  the conditions hold for small couplings.

## Implementation notes

* **The exception.**  The lemma as printed leaves out an exception which its own source,
  `prop:preparatory` and the remark before the proof of `prop:preparatory-tests`, states: the
  factors of `χ_h` for the cubes `□` of `𝗌_h` with `□^{∼4} ∩ W_h^{∼1} ≠ ∅` stay in the integrand
  (`Label.exceptedTest`).  With it the statement follows the source more closely; it is not weaker.
  The non-vanishing of these factors is used in one place, for the plaquettes of the layer `h` in
  `𝟏_reg` next to `W_h^{∼1}`.
* **`𝟏_reg`.**  The plaquettes with all corners in `W_h^{∼1}` are conditions on the field `F` only.
  The others are bounded by `prop:preparatory-tests`(ii) and (vi).  The proof of the source takes
  them from `lem:label-data-real`(ii) and from Step 0 of `prop:wilson-local-complex` instead; they
  are not needed here.
* **The factors of the outer variable** `𝟏_{Λ_{j+1}}` and `χ^{(j)}` and the weight of `A'_j` are
  functions of `A'_j` by their type (`outerVariableWeight`), and have no equation here.
* **The fields of the step** are related to the data of the stages by `Label.IsStepFieldIn`.

## References

* Core, `lem:step-factors-component`, `lem:operation-tests`, `prop:preparatory`,
  `prop:preparatory-tests`, `def:step-operation`, `def:component-measure`, `lem:cascade-factor`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **The conclusions of `lem:step-factors-component`** (Core, with the exception of
`prop:preparatory`) at the data `V` of the label and the outer variables `A'`, for all steps
`j + 1`, `j = h + m < n`.  `T j` is the number `δ̄_j` of the cascade.  The label `ℓ'` before the
step and the choice `σ` of the step are any for which `ℓ` extends the label after the step in
`X`. -/
structure StepFactorsReduce (T : ℕ → ℝ) (V : Data G C.toScales)
    (A' : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG) : Prop where
  /-- `ζ(Ω^c_{j+1}) χ_j(Ω_j \ Ω^∼_{j+1})` is the product of its factors outside `X` and of
  `stepRemainder`: in `X` the tests, the deviations and `χ_Ax` equal one, but for the excepted cubes
  and, if `j + 1 = n`, the tests of the new field. -/
  stepZeta_mul_regionTest_eq : ∀ (m : ℕ) (hm : P.oldOrder n + m < n) (hk : P.oldOrder n + m < C.k)
    (ℓ' : Label C (P.oldOrder n + m)) (σ : ℓ'.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (P.oldOrder n + m + 1)),
    ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X) →
    ∀ (Vj : GField G (C.cellNum (P.oldOrder n + m)))
      (W : GField G (C.cellNum (P.oldOrder n + m + 1))),
      ℓ.IsStepFieldIn P.toOperationParams X 𝔫 hm
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A' (P.oldOrder n + m)) Vj W →
    ∀ g : ℝ, 𝔫.stepZeta ℓ' hk g σ.region Vj W * 𝔫.regionTest _ hk.le
        (ℓ'.densityTestRegion \
          (C.r (P.oldOrder n + m + 1) hk).unionSites (enlarge σ.region.1)) Vj =
      (∏ 𝒞 ∈ (touchComponents σ.region.1ᶜ).erase (enlargeIter 8 (ℓ.oldCubes X hm)),
          ∑ p ∈ ℓ'.piecePairs hk 𝒞, 𝔫.zetaPiece ℓ' hk g 𝒞 p.1 p.2 Vj W) *
        𝔫.regionTest _ hk.le ((ℓ'.densityTestRegion \
          (C.r (P.oldOrder n + m + 1) hk).unionSites (enlarge σ.region.1)) \
            (C.pi n ℓ.ord_le).unionSites X) Vj *
        ℓ.stepRemainder P.toOperationParams X 𝔫 hm g
          ((ℓ'.densityTestRegion \
            (C.r (P.oldOrder n + m + 1) hk).unionSites (enlarge σ.region.1)) ∩
              (C.pi n ℓ.ord_le).unionSites X)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)
  /-- The factors of `χ'^{loc}_j(S_{j+1})` in `X` equal one. -/
  softProduct_cubeDeviation_S_eq_one : ∀ (m : ℕ) (hm : P.oldOrder n + m < n),
    softProduct 𝔫.κs (2 * 𝔫.ϑ (P.oldOrder n + m))
      (fun c ↦ cubeDeviation _ (hm.trans_le ℓ.ord_le) c
        (ℓ.stageStepField X 𝔫 (P.oldOrder n + m) hm (A' (P.oldOrder n + m))
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m))
        (𝔫.cubeTest.cubeReferenceField 𝔫.𝔱 _ (hm.trans_le ℓ.ord_le) c
          (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr _ hm
            (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (P.oldOrder n + m + 1))))
      ((C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
        (ℓ.S (P.oldOrder n + m + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)) = 1
  /-- Where the factors of the excepted cubes do not vanish, `𝟏_reg` of the step `j + 1` in `X`,
  with the constant `ε'_j = 2L²(1 + κ_s)δ̄_j`, is the condition on the field `F` that the data be
  regular on `W_h^{∼1}`. -/
  isRegularDataUpTo_iff : ∀ (hk : P.oldOrder n < C.k) (ℓ' : Label C (P.oldOrder n))
    (σ : ℓ'.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (P.oldOrder n + 1)),
    ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X) →
    ℓ.exceptedTest P.toOperationParams X 𝔫 (m := 0) (P.oldOrder_le n)
      ((ℓ'.densityTestRegion \ (C.r (P.oldOrder n + 1) hk).unionSites (enlarge σ.region.1)) ∩
        (C.pi n ℓ.ord_le).unionSites X) (V (P.oldOrder n)) ≠ 0 →
    ∀ m, P.oldOrder n + m < n →
      (IsRegularDataUpTo 𝔫.cubeTest.hr ℓ.toDomainSeq (P.oldOrder n + m)
          ((C.pi n ℓ.ord_le).unionSites X) V (𝔫.newDataConstant (T (P.oldOrder n + m))) ↔
        IsRegularDataUpTo 𝔫.cubeTest.hr ℓ.toDomainSeq (P.oldOrder n + m)
          (ℓ.oldNbhd X (P.oldOrder n) 1) V (𝔫.newDataConstant (T (P.oldOrder n + m))))

variable {ℓ P X 𝔫} [NeZero N]

/-- **`lem:step-factors-component`, given `lem:operation-tests`** (Core): where the conclusions of
`lem:operation-tests` hold, those of the lemma do, if `R_i ≥ 7`, the thresholds `ε_i` are positive
and finite, `δ̄_i ≤ δ̄_j` and `ε_i ≤ δ̄_j` for `h ≤ i ≤ j < n`. -/
theorem IsSmallOld.OperationFactorsEqOne.stepFactorsReduce
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {T : ℕ → ℝ}
    {R : SignedPerm (Fin 4)} {s : ℝ} {V : Data G C.toScales}
    {A' : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG}
    (h : hX.OperationFactorsEqOne hL 𝔫 T R s V A') (hP : 𝔫.cubeTest.ParameterBounds)
    (hκ : 0 < 𝔫.κs) (hε₀ : 𝔫.ε (P.oldOrder n) ≠ 0) (hε : ∀ i < n, 𝔫.ε i ≠ ⊤)
    (hR : ∀ i < n, 7 ≤ C.R i) (hT : ∀ i j, i ≤ j → j < n → T i ≤ T j)
    (hεT : ∀ i j, i ≤ j → j < n → (𝔫.ε i).toReal ≤ T j) :
    ℓ.StepFactorsReduce P X 𝔫 T V A' where
  stepZeta_mul_regionTest_eq m hm _ _ _ _ hE _ _ hf g :=
    (h.earlierTestsPass m hm).stepZeta_mul_regionTest_eq hE hκ hf g
  softProduct_cubeDeviation_S_eq_one m hm :=
    (h.earlierTestsPass m hm).softProduct_cubeDeviation_S_eq_one hκ
  isRegularDataUpTo_iff _ _ _ _ hE hV m hm :=
    isRegularDataUpTo_unionSites_iff hP hκ.le hm (fun _ _ ↦ hε _ (by omega))
      (fun _ _ ↦ hR _ (by omega)) (fun _ _ ↦ hT _ _ (by omega) hm)
      (fun _ _ ↦ hεT _ _ (by omega) hm) (fun m' _ hm' ↦ h.earlierTestsPass m' hm')
      (hX.oldCubeTestsPass_of_exceptedTest_ne_zero hE hκ hε₀ (hε _ (by omega)) hV)

end Label

/-! ### Small couplings -/

open Label.IsSmallOld

variable [NeZero N] {r : ℝ} {L : ℕ}

/-- **`lem:step-factors-component` holds for couplings of at most `γ₀`** (Core), at the numbers and
in the setting of `lem:operation-tests` (`MinimiserConstants.IsOperationTestsConstants`): at all
data `V` of the label, coordinates `B` of its stages and outer variables `A'` at which the tests of
`OperationTestsHold` do not vanish, the conclusions `StepFactorsReduce` hold. -/
def MinimiserConstants.IsStepFactorsConstants (K : MinimiserConstants G r L)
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
    ℓ.StepFactorsReduce P X 𝔫 (a.cascadeThreshold S.L ĝ) V A'

/-- **`lem:operation-tests` gives `lem:step-factors-component` for small couplings** (Core): the
conditions `R_i ≥ 7`, `δ̄_i ≤ δ̄_j` and `ε_i ≤ δ̄_j` hold for couplings of at most
`min {e⁻¹, e^{-(p₀ + r_F)}}` (`lem:cascade-factor`(i)). -/
theorem MinimiserConstants.IsOperationTestsConstants.exists_isStepFactorsConstants
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {c₉ aStar : ℝ} {a : AdmissibleConstants} {β : ℝ} {M : ℕ} {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (h : K.IsOperationTestsConstants hr hG eMc c₉ aStar a β M γ₀) :
    ∃ γ₁ > (0 : ℝ), K.IsStepFactorsConstants hr hG eMc c₉ aStar a β M γ₁ := by
  refine ⟨min γ₀ (min (Real.exp (-1)) (Real.exp (-(a.p₀ + a.cascadeExponent L)))),
    by positivity, ?_⟩
  intro S ĝ hadm hM hγ hL28 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hβ hκ haS hN hδ' R V B A' hhold
  simp only [le_min_iff] at hγ
  obtain ⟨hγ, hγ₁, hγ₂⟩ := hγ
  have hSL := h𝔫.L_eq
  have hn := ℓ.ord_le
  have hL₁ : 1 ≤ S.L := by omega
  have hlog (i : ℕ) (hi : i < n) : 1 < Real.log (ĝ i ^ (-2 : ℤ)) := by
    have hi' : i ≤ S.k := by omega
    have hg := (Real.log_le_iff_le_exp (hadm.ref_pos hi')).2 ((hadm.ref_mono hi' le_rfl).trans hγ₁)
    rw [Real.log_zpow]
    push_cast
    linarith
  have hT (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
      a.cascadeThreshold S.L ĝ i ≤ a.cascadeThreshold S.L ĝ j := by
    have hj' : j ≤ S.k := by omega
    have hγj := (hadm.ref_mono hj' le_rfl)
    exact AdmissibleConstants.cascadeThreshold_le_cascadeThreshold hL₁ (hadm.ref_pos (by omega))
      (hadm.ref_mono hij hj') ((hγj.trans hγ₁).trans_lt (by simp)) (hSL ▸ hγj.trans hγ₂)
  refine (h S ĝ hadm hM hγ hL28 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hβ hκ haS hN hδ' R V B A'
    hhold).stepFactorsReduce ?_ (hnum.κs_eq ▸ S.κs_pos) ?_ (fun i hi ↦ ?_) (fun i hi ↦ ?_) hT
      fun i j hij hj ↦ ?_
  · have hcube := h𝔫.cubeTest_eq
    exact hcube ▸ K.parameterBounds_cubeTestParams hr hG hSL (hSL ▸ h𝔫.R₂_mul_M₁_le)
      h𝔫.eMc_le_eM₂
  · rw [hnum.ε_eq _ (P.oldOrder_le n)]
    simpa using S.ε_pos _ ((P.oldOrder_le n).trans hn)
  · rw [hnum.ε_eq _ hi.le]
    exact ENNReal.ofReal_ne_top
  · exact le_trans (by omega) (hadm.L_le_R_of_one_lt_log (by omega) (hlog i hi))
  · rw [hnum.ε_eq _ (by omega), ENNReal.toReal_ofReal (S.ε_pos _ (by omega)).le,
      hadm.ε_eq _ (by omega)]
    exact (AdmissibleConstants.couplingThreshold_le_cascadeThreshold hL₁ (hadm.ref_pos (by omega))
      (hlog i (by omega)).le).trans (hT i j hij hj)

end CoreLean.WilsonLoop
