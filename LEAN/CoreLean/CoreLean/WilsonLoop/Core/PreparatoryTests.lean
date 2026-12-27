module

public import CoreLean.WilsonLoop.Core.LabelBoundaryField
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.LocalDeviationTest
public import CoreLean.WilsonLoop.Core.MeanTransportTests
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.StageTests

/-!
# The tests of a stage imply the earlier ones — `prop:preparatory-tests`, `prop:preparatory`

The stage `m` of the operation of the order `n` on a small and old component `X` inserts the tests
`χ^{(m+1)}_X 𝟏^{(m+1)}_X` of the new data, `χ'_j` of the deviation and `χ^{(j)}_cpl` of the outer
variable, `j = h + m`.  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) proves in
`prop:preparatory-tests` that, where they do not vanish, the configuration `U^{(m)}_{n,X}` of the
stage before is defined and passes its test `χ^{(m)}_X`, and so do the tests of the label at the
scales `j` and `j + 1` in the part of `X` which the stage treats.  Its conditions on the numbers,
`eq:preparatory-conditions`, hold at small couplings, and `prop:preparatory` is the proposition for
such couplings.

This file states the first and proves the second from it.

## Main definitions

* `StageNumbers.HasSystemNumbers`: the numbers of the stages are those of a system of parameters.
* `Label.stageBoundaryRegion`, `Label.stageStepField`: the region `𝖸_X` and the field `𝖵_j` of
  `prop:preparatory-tests`(v).
* `Label.IsSmallOld.EarlierTestsPass`: the conclusions (i)–(vi) of `prop:preparatory-tests`.
* `AdmissibleConstants.IsPreparatorySmall`: `R_i ≥ 8` and `eq:preparatory-conditions`.
* `MinimiserConstants.IsPreparatoryConstants`: `prop:preparatory-tests` holds with given constants.

## Main statements

* `MinimiserConstants.eventually_exists_isPreparatoryConstants`: `prop:preparatory-tests`, without
  proof.
* `AdmissibleConstants.exists_isPreparatorySmall`: `eq:preparatory-conditions` at small couplings.
* `MinimiserConstants.IsPreparatoryConstants.exists_earlierTestsPass`: `prop:preparatory`.

## Implementation notes

* **The fields.**  The proposition is about data `V^{(m)}` of the `m`-th sequence, and it is stated
  for all data `W`, as the functions of a stage are (`Core/StageTests.lean`).
* **The constants.**  The Core has a rate `½ δ₂` in `eq:preparatory-conditions` and constants
  `K_pr`, which depends on `L` and `G`, and `c_pr`, which depends on `a_⋆` also.  Here the rate `δ`
  and the constants `A = K_pr` and `c = c_pr` are claimed to exist, in this order.  The rate is
  chosen before the block size `M_c`, which is large in terms of it (Core,
  `def:minimal-sequence`: `e^{-½ δ₂ 27 M_c} ≤ L^{-16}`).
* **The sets.**  `Ω_j^{∼4}` and `Ω_{j+1}^∼` are formed with the operations of `𝗋_j` and `𝗋_{j+1}`,
  as in the tests of the label.  The closure of a difference of two unions of cubes is the
  difference of their sets of sites.

## References

* Core, `prop:preparatory-tests`, `eq:preparatory-conditions`, `eq:preparatory-deviation`,
  `prop:preparatory`, `def:preparatory-tests`, `lem:cascade-factor`, `eq:a-star`.
-/

@[expose] public section

open Finset Filter

open scoped ENNReal Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N}

/-- **The numbers of the stages up to the order `n` are those of the system of parameters `S`**
(Core, `def:parameters`): the softness `κ_s`, the couplings `g_i` and the thresholds `ε_i` and
`ϑ_i`, `i ≤ n`. -/
structure StageNumbers.HasSystemNumbers {S : ParameterSystem}
    (𝔫 : StageNumbers S.toCubeSystem G) (n : ℕ) : Prop where
  κs_eq : 𝔫.κs = S.κs
  g_eq : ∀ i ≤ n, 𝔫.g i = S.coupling i
  ε_eq : ∀ i ≤ n, 𝔫.ε i = ENNReal.ofReal (S.ε i)
  ϑ_eq : ∀ i ≤ n, 𝔫.ϑ i = ENNReal.ofReal (S.ϑ i)

variable [CompactSpace G.carrier]

/-! ### The conclusions -/

namespace Label

section Boundary

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The region `𝖸_X`** (Core, `prop:preparatory-tests`(v)): `W_j^{∼10} \ (Z_j ∩ X)`, with the
operations of `𝗋_{j+1}`. -/
def stageBoundaryRegion (j : ℕ) : Finset (Site C.size) :=
  ℓ.oldNbhd X j 10 \ (ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)

open Classical in
/-- **The field `𝖵_j`** at which the step `j + 1` reads its tests of the deviation in `X` (Core,
`prop:preparatory-tests`(v)): the field `V_j` on the bonds with no end in `Ω_{j+1}`, and
`e^{i g_j A'_j} M^j(U_{𝖸_X})` on the others, with the minimiser `U_{𝖸_X}` of the sequence of the
label localised to `𝖸_X`, of the order `j + 1`, for the fields `V_{j+1}` in `Ω_{j+1}` and `V_j`
elsewhere (`DomainSeq.localisedField`). -/
def stageStepField (𝔫 : StageNumbers C G) (j : ℕ) (hj : j < n)
    (A : Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG) (V : Data G C.toScales) :
    GField G (C.cellNum j) :=
  fun μ y ↦ if (μ, y) ∈ C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1)) then
    fluctuatedField (𝔫.g j) A (ℓ.toDomainSeq.localisedField 𝔫.toBoundaryNumbers
      (ℓ.stageBoundaryRegion X j) j (hj.trans_le ℓ.ord_le) (V (j + 1)) (V j)) μ y
  else V j μ y

end Boundary

namespace IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **The conclusions of `prop:preparatory-tests`** (Core) for the stage `m`, `j = h + m`, at the
data `W = V^{(m)}` and the outer variable `A = A'_j`, with `W' = V^{(m+1)}` and the number
`δbar = δ̄_j`. -/
structure EarlierTestsPass (δbar : ℝ) (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales)
    (A : Fin 4 × Site (C.cellNum (P.oldOrder n + m)) → LieSpace 𝔫.cubeTest.hG) : Prop where
  /-- (i) `U^{(m)}_{n,X}` is defined. -/
  isStageRegular : hX.IsStageRegular hL 𝔫 m W
  /-- (i) `χ^{(m)}_X = 1`. -/
  cascadeFunction_eq_one : hX.cascadeFunction hL 𝔫 m W = 1
  /-- (ii) `f_□(V^{(m)}_j) ≤ ε_j` for the cubes `□` of `𝗌_j` in `X ∩ (Ω_j^{∼4} \ Ω_{j+1}^∼)`, for
  `j = h` for those with `□^{∼4} ∩ W_h^{∼1} = ∅`. -/
  test_le : ∀ c ∈ (C.s (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).inner
      ((C.pi n ℓ.ord_le).unionSites X ∩
        ((C.r (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).enlargeSites 4
          (ℓ.Ω (P.oldOrder n + m)) \
          (C.r (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).enlargeSites 1
            (ℓ.Ω (P.oldOrder n + m + 1)))),
    (m = 0 → Disjoint (cubeSupport C (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le c 4)
      (ℓ.oldNbhd X (P.oldOrder n) 1)) →
    𝔫.cubeTest.test (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le c (W (P.oldOrder n + m)) ≤
      𝔫.ε (P.oldOrder n + m)
  /-- (iii) `f_□(V^{(m+1)}_{j+1}) ≤ ε_{j+1}` for the cubes `□` of `𝗌_{j+1}` in
  `X ∩ (Ω_{j+1}^{∼4} \ Ω_{j+2}^∼)`, if `j + 1 < n`. -/
  test_succ_le : ∀ hm' : P.oldOrder n + m + 1 < n,
    ∀ c ∈ (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
      ((C.pi n ℓ.ord_le).unionSites X ∩
        ((C.r (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).enlargeSites 4
          (ℓ.Ω (P.oldOrder n + m + 1)) \
          (C.r (P.oldOrder n + m + 2) (hm'.trans_le ℓ.ord_le)).enlargeSites 1
            (ℓ.Ω (P.oldOrder n + m + 2)))),
    𝔫.cubeTest.test (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le) c
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W
          (P.oldOrder n + m + 1)) ≤
      𝔫.ε (P.oldOrder n + m + 1)
  /-- (iv) `‖V^{(m)}_j(y, x) - 1‖ < ε_j` for the points `y` of `T^{(j+1)}` in `D_j` and
  `x ∈ B¹(y)`, that is `χ_Ax(D_j^{(j+1)}, V^{(m)}_j) = 1`. -/
  axialCutoff_eq_one : 𝔫.𝔱.axialCutoff (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
    (𝔫.ε (P.oldOrder n + m)).toReal
    ((C.cells (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).pointsIn
      (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m))) (W (P.oldOrder n + m)) = 1
  /-- (v) `U_{𝖸_X}` is defined. -/
  isRegularData_boundaryData : IsRegularData 𝔫.cubeTest.hr
    (ℓ.toDomainSeq.boundarySeq 𝔫.toBoundaryNumbers (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
      (P.oldOrder n + m) (hm.trans_le ℓ.ord_le))
    (ℓ.stageBoundaryRegion X (P.oldOrder n + m))
    (ℓ.toDomainSeq.boundaryData 𝔫.toBoundaryNumbers (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
      (W (P.oldOrder n + m + 1)) (W (P.oldOrder n + m))) 𝔫.cubeTest.a₁v
  /-- (v), `eq:preparatory-deviation`: `‖𝖵_j(b) V^{(j)}_□(b)⁻¹ - 1‖ ≤ 2ϑ_j` for the cubes `□` of
  `𝗌_{j+1}` in `W_j^{∼9} \ W_j^{∼6}` and the bonds `b ∈ (□^{∼2})^*`, with the reference field
  `V^{(j)}_□ = M^j(U_{j+1,□}(V^{(m+1)}_{j+1}))`. -/
  cubeDeviation_le : ∀ c ∈ (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
      (ℓ.oldNbhd X (P.oldOrder n + m) 9 \ ℓ.oldNbhd X (P.oldOrder n + m) 6),
    cubeDeviation (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) c
        (ℓ.stageStepField X 𝔫 (P.oldOrder n + m) hm A W)
        (𝔫.cubeTest.cubeReferenceField 𝔫.𝔱 (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) c
          (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W
            (P.oldOrder n + m + 1))) ≤
      2 * 𝔫.ϑ (P.oldOrder n + m)
  /-- (vi) The plaquettes of the data `V^{(m)}` which contain a bond of `𝖻(D_j)` are at most
  `2δ̄_j`. -/
  plaqDev_le : ∀ p ∈ (hX.stageSeq hL m).layerPlaquettes (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le,
    (∃ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2),
      b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) →
    (plaqDev (dataPlaqField 𝔫.cubeTest.hr (hX.stageSeq hL m) W (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le) p : ℝ) ≤ 2 * δbar

end IsSmallOld

end Label

/-! ### The conditions on the numbers -/

/-- **The conditions of `prop:preparatory-tests` on the numbers** (Core): `R_i ≥ 8` and
`eq:preparatory-conditions`,
`A δ'_i ≤ β min(ε_i, ϑ_i)`, `A e^{-δ M₂ R_i} a_⋆ ≤ β min(ε_i, ϑ_i)` for `h ≤ i ≤ n`, and
`ε̄_n ≤ c`.  The Core has `A = K_pr`, `δ = ½ δ₂` and `c = c_pr`. -/
structure AdmissibleConstants.IsPreparatorySmall (a : AdmissibleConstants) (S : ParameterSystem)
    (ĝ : ℕ → ℝ) (P : ROperationParams) (A δ c : ℝ) (n : ℕ) : Prop where
  eight_le_R : ∀ i, P.oldOrder n ≤ i → i ≤ n → 8 ≤ S.R i
  δ'_le : ∀ i, P.oldOrder n ≤ i → i ≤ n → A * P.δ' i ≤ P.β * min (S.ε i) (S.ϑ i)
  exp_le : ∀ i, P.oldOrder n ≤ i → i ≤ n →
    A * Real.exp (-(δ * S.M₂ * S.R i)) * P.aStar ≤ P.β * min (S.ε i) (S.ϑ i)
  cascadeBackgroundThreshold_le : a.cascadeBackgroundThreshold S.L ĝ n ≤ c

/-! ### The propositions -/

variable [NeZero N] {r : ℝ} {L : ℕ}

/-- **`prop:preparatory-tests` holds with the constants `A = K_pr`, `δ` and `c = c_pr`** (Core), at
the numbers `K` of `thm:minimiser`, the block size `M_c = L^{eMc}` and the constant `a_⋆`.  For all
constants `a` of `def:admissible` with `p₀ ≥ 0` there is a bound `γΦ` of the couplings
(`lem:cascade-factor`) with the following property.  Let `S` be an admissible system with
`κ_s ≤ ¼ β` and the depth and the thresholds `δ'_i` of `def:admissible`, let its numbers satisfy
`IsPreparatorySmall`, and let the tests use the mean transports.  Let `X` be small and old and
`0 ≤ m < N`, `j = h + m`.  At all data `W = V^{(m)}` and outer variables `A'_j` at which
`χ^{(m+1)}_X 𝟏^{(m+1)}_X`, `χ'_j` and `χ^{(j)}_cpl` do not vanish, the conclusions
`EarlierTestsPass` hold.

The numbers `28 ≤ L`, `M ≥ L² M_c` and `β ≤ ¼` are those of `Label.IsSmallOld.stageSeq`,
`StageNumbers` and `ROperationParams`, and `L₀ = 2` is built into the cascade. -/
def MinimiserConstants.IsPreparatoryConstants (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (aStar A δ c : ℝ) : Prop :=
  ∀ a : AdmissibleConstants, 0 ≤ a.p₀ → ∃ γΦ > (0 : ℝ),
    ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → ĝ S.k ≤ γΦ →
    ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
    ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
      (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
      𝔫.HasSystemNumbers n → S.κs ≤ P.β / 4 → P.aStar = aStar →
      P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      a.IsPreparatorySmall S ĝ P A δ c n →
    ∀ (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G S.toScales)
      (A' : Fin 4 × Site (S.cellNum (P.oldOrder n + m)) → LieSpace 𝔫.cubeTest.hG),
      hX.stageFactor hL 𝔫 m hm W ≠ 0 → hX.stageDeviationTest hL 𝔫 m hm W ≠ 0 →
      ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm (fun μ y ↦ val (A' (μ, y))) ≠ 0 →
      hX.EarlierTestsPass hL 𝔫 (a.cascadeThreshold S.L ĝ (P.oldOrder n + m)) m hm W A'

/-- **The tests of a stage imply the earlier ones** (Core, `prop:preparatory-tests`): for a compact
connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds have a rate
`δ > 0` such that for every large block size `M_c = L^{eMc}` there are a bound `a₀ > 0` of `a_⋆`
(the Core's `a_∘`) and a constant `A ≥ 1`, and for every `a_⋆ ≤ a₀` a number `c > 0`, with which the
proposition holds (`IsPreparatoryConstants`).

`sorry`: statement only.  The Core's proof compares `U^{(m)}_{n,X}` and the minimisers of the cubes
with `U^{(m+1)}_{n,X}` by `lem:two-minimisers`, `lem:cube-comparison` and `lem:two-averages`; the
data differ by the field of the stage, which the test `χ'_j` bounds. -/
theorem MinimiserConstants.eventually_exists_isPreparatoryConstants [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ δ > (0 : ℝ), ∀ᶠ eMc in atTop, ∃ a₀ > (0 : ℝ), ∃ A ≥ (1 : ℝ),
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∃ c > (0 : ℝ),
        K.IsPreparatoryConstants hr hG eMc aStar A δ c := by
  sorry

/-! ### Small couplings -/

/-- **`eq:preparatory-conditions` holds at small couplings** (Core, the remark after
`prop:preparatory-tests`): with `x_i = log ĝ_i⁻²`, `δ'_i/ε_i = (A₁/A₀) x_i^{p₁-p₀}` and
`δ'_i/ϑ_i = x_i^{p₁-p₀}` tend to zero, as `p₁ < p₀`; the exponential is at most `e^{-δ x_i²}`,
which is small against the thresholds; and `ε̄_n` tends to zero.  The bound of the couplings does
not depend on the block size `M`. -/
theorem AdmissibleConstants.exists_isPreparatorySmall (a : AdmissibleConstants) (L : ℕ)
    (A : ℝ) {δ c β aStar : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hβ : 0 < β) (hA : 0 ≤ A * aStar) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.β = β → P.aStar = aStar → ∀ n ≤ S.k,
        (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) → a.IsPreparatorySmall S ĝ P A δ c n := by
  have hR := ((tendsto_rpow_atTop (two_pos.trans_le a.two_le_r)).comp
    (Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num))).eventually_ge_atTop 8
  have hr : 1 < a.r := one_lt_two.trans_le a.two_le_r
  obtain ⟨γ₀, hγ₀, h⟩ := (eventually_mem_nhdsWithin.and (a.eventually_forall_ref
    (((hR.and (eventually_couplingThreshold_lt (A * a.A₁) (mul_pos hβ a.A₀_pos) a.p₁_lt_p₀)).and
      (eventually_couplingThreshold_lt (A * a.A₁) (mul_pos hβ a.A₁_pos) a.p₁_lt_p₀)).and
    (((eventually_mul_exp_le_couplingThreshold (A * aStar) a.p₀ (mul_pos hβ a.A₀_pos) hδ hr).and
      (eventually_mul_exp_le_couplingThreshold (A * aStar) a.p₀ (mul_pos hβ a.A₁_pos) hδ hr)).and
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)).and
      ((tendsto_couplingThreshold (a.cascadeCoeff L * a.A₀)
        (a.p₀ + a.cascadeExponent L + 1)).eventually (ge_mem_nhds hc))))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hL hg P hPβ hPa n hn hδ' ↦ ?_⟩
  have hϑ (i) (hi : i ≤ S.k) : S.ϑ i = couplingThreshold a.A₁ a.p₀ (ĝ i) := by
    rw [hS.ϑ_eq i hi, hS.ε_eq i hi, mul_couplingThreshold, div_mul_cancel₀ _ a.A₀_pos.ne']
  refine ⟨fun i _ hi ↦ ?_, fun i _ hi ↦ ?_, fun i _ hi ↦ ?_, ?_⟩
  · exact_mod_cast (h hS hg i (hi.trans hn)).1.1.1.trans (hS.log_rpow_le_R (hi.trans hn))
  · obtain ⟨⟨⟨-, h₀⟩, h₁⟩, -⟩ := h hS hg i (hi.trans hn)
    rw [hδ' i hi, hPβ, mul_min_of_nonneg _ _ hβ.le, hϑ i (hi.trans hn), hS.ε_eq i (hi.trans hn),
      AdmissibleConstants.opThreshold]
    simp only [mul_couplingThreshold]
    exact le_min h₀.le h₁.le
  · obtain ⟨-, ⟨h₀, h₁⟩, -⟩ := h hS hg i (hi.trans hn)
    have hRi := hS.log_rpow_le_R (hi.trans hn)
    have hM₂ : (1 : ℝ) ≤ S.M₂ := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
    have he : Real.exp (-(δ * S.M₂ * S.R i)) ≤ Real.exp (-(δ * S.R i)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) hM₂) hδ.le
    rw [hPβ, hPa, mul_min_of_nonneg _ _ hβ.le, hϑ i (hi.trans hn), hS.ε_eq i (hi.trans hn),
      mul_right_comm]
    simp only [mul_couplingThreshold]
    exact (mul_le_mul_of_nonneg_left he hA).trans (le_min (h₀ _ hRi) (h₁ _ hRi))
  · obtain ⟨-, -, hg₁, h₀⟩ := h hS hg n hn
    rw [AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold hg₁.1 hg₁.2, hL]
    exact h₀

/-- **The factors which a stage removes** (Core, `prop:preparatory`): `prop:preparatory-tests` with
the conditions on the numbers replaced by the smallness of the couplings.  For numbers at which that
proposition holds (`IsPreparatoryConstants`), constants `a` of `def:admissible` with `p₀ ≥ 0` and
`β > 0` there is `γ₀ > 0`, which does not depend on the block size `M`, such that for `ĝ_k ≤ γ₀`,
an admissible system with `κ_s ≤ ¼ β`, and the operation with the thresholds `δ'_i` and the depth of
`def:admissible`, the conclusions `EarlierTestsPass` hold at all data and outer variables at which
`χ^{(m+1)}_X 𝟏^{(m+1)}_X`, `χ'_j` and `χ^{(j)}_cpl` do not vanish. -/
theorem MinimiserConstants.IsPreparatoryConstants.exists_earlierTestsPass
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {aStar A δ c : ℝ} (h : K.IsPreparatoryConstants hr hG eMc aStar A δ c) (hδ : 0 < δ) (hc : 0 < c)
    (hA : 0 ≤ A * aStar) (a : AdmissibleConstants) (ha : 0 ≤ a.p₀) {β : ℝ} (hβ : 0 < β) :
    ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → ĝ S.k ≤ γ₀ →
    ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
    ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
      (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
      𝔫.HasSystemNumbers n → P.β = β → S.κs ≤ P.β / 4 → P.aStar = aStar →
      P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    ∀ (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G S.toScales)
      (A' : Fin 4 × Site (S.cellNum (P.oldOrder n + m)) → LieSpace 𝔫.cubeTest.hG),
      hX.stageFactor hL 𝔫 m hm W ≠ 0 → hX.stageDeviationTest hL 𝔫 m hm W ≠ 0 →
      ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm (fun μ y ↦ val (A' (μ, y))) ≠ 0 →
      hX.EarlierTestsPass hL 𝔫 (a.cascadeThreshold S.L ĝ (P.oldOrder n + m)) m hm W A' := by
  obtain ⟨γΦ, hγΦ, hpr⟩ := h a ha
  obtain ⟨γ₀, hγ₀, hsmall⟩ := a.exists_isPreparatorySmall L A hδ hc hβ hA
  refine ⟨min γΦ γ₀, lt_min hγΦ hγ₀, fun S ĝ hS hg hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hPβ hκ hPa hN hδ' ↦
    hpr S ĝ hS (hg.trans (min_le_left _ _)) hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ hPa hN hδ' ?_⟩
  exact hsmall hS h𝔫.L_eq (hg.trans (min_le_right _ _)) P hPβ hPa n ℓ.ord_le hδ'

end CoreLean.WilsonLoop
