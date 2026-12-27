module

public import CoreLean.WilsonLoop.Core.StepFactorsTreated

/-!
# The product of the factors of a step in a treated component

Let `X` be a small and old component of a label of the order `n`, `h = n - N` and `j = h + m < n`.
The step `j + 1` has the factors `ζ(Ω^c_{j+1})` and `χ_j(Ω_j \ Ω^∼_{j+1})` (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:step-operation`; `HistoryTests.stepZeta`, `HistoryTests.regionTest`).
By the equations of `Core/StepFactorsTreated.lean` their product is that of their factors outside
`X` and of what remains in `X` (`lem:step-factors-component`):

* the exponential of the gauge fixing, with its normalisation, and
* the factors of the excepted cubes of `prop:preparatory` (`m = 0`), and for `j + 1 = n` the
  plaquette tests of the new field.

The label `ℓ'` before the step and the choice `σ` of the step are any for which the label `ℓ`
extends the label after the step in `X` (`Label.ExtendsIn`).  This holds along a history, where the
later steps extend the label and the operations which act off `X` do not change it in `X`
(`Label.extendsIn_step`, `Label.extendsIn_rLabel`, `Label.ExtendsIn.trans`).

## Main definitions

* `CoreLean.WilsonLoop.Label.stepRemainder`: what remains of the factors of the step in `X`.

## Main results

* `CoreLean.WilsonLoop.Label.IsSmallOld.sum_zetaPiece_eq_mul`: the factor of `ζ` of the component
  `W_j^{∼8}` of the complement of `Ω_{j+1}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.EarlierTestsPass.stepZeta_mul_regionTest_eq`: the product
  identity.
* `CoreLean.WilsonLoop.Label.IsSmallOld.oldCubeTestsPass_of_exceptedTest_ne_zero`: the excepted
  cubes pass their tests where their factors do not vanish.

## References

* Core, `lem:step-factors-component`, `lem:step-weight-components`, `lem:preparatory-geometry`,
  `prop:preparatory`, `def:step-operation`, `def:density`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

/-- **The set of the test function `χ_j` of the step `j + 1`** (Core, `def:step-operation`,
`thm:step-identity`): `Ω_j \ Ω^∼_{j+1}`, without the sets `Y^{∼-6}` of the relic regions of the
order `j`, whose cubes `χ_j` leaves out (`Label.densityTestRegion`). -/
def Label.StepChoice.testRegion {C : CubeSystem} {j : ℕ} {ℓ : Label C j} {hk : j < C.k}
    (σ : ℓ.StepChoice hk) : Finset (Site C.size) :=
  ℓ.densityTestRegion \ (C.r (j + 1) hk).unionSites (enlarge σ.region.1)

namespace Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The region of the test function of the step -/

section Region

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  {j : ℕ} {ℓ' : Label C j} {hk : j < C.k} {σ : ℓ'.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (j + 1)}
include hX

/-- **`Ω_{j+1}^∼` in `X`** for the region of the step and for the label (Core, `eq:old-component`):
both are the complement of `W_j^{∼7}`. -/
theorem mem_unionSites_enlarge_region_iff
    (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X))
    (hhj : P.oldOrder n ≤ j) {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
    x ∈ (C.r (j + 1) hk).unionSites (enlarge σ.region.1) ↔
      x ∈ (C.r (j + 1) hk).enlargeSites 1 (ℓ.Ω (j + 1)) := by
  rw [← not_iff_not]
  refine ⟨fun h' ↦ (hX.mem_oldNbhd_seven_iff hhj h.ord_le hx).1 ?_, fun h' h₁ ↦ ?_⟩
  · have hxΩ : x ∈ ℓ.oldNbhd X j 8 := by
      rw [← hX.sdiff_Ω j hhj h.ord_le, mem_sdiff, h.mem_Ω_iff le_rfl hx, step_Ω_succ]
      exact ⟨hx, fun h₁ ↦ h' (unionSites_mono (subset_enlarge _) h₁)⟩
    by_contra h₇
    rw [mem_oldNbhd_iff h.ord_le] at hxΩ h₇
    obtain ⟨q, hq, hq', hxq⟩ := hX.exists_near_mem_layer hhj h.ord_le (s := 7) (d := 1) rfl hxΩ h₇
    obtain ⟨hqX, hqΩ⟩ := mem_inter.1 (hX.sites_subset_inter_Ω hhj h.ord_le hq hq'
      (centre_mem_sites q))
    rw [h.mem_Ω_iff le_rfl hqX, step_Ω_succ, mem_unionSites, cubeOf_centre] at hqΩ
    exact h' (mem_unionSites.2 (mem_enlarge.2 ⟨q, hqΩ, hxq.symm⟩))
  · obtain ⟨q, hq, hxq⟩ := mem_enlarge.1 (mem_unionSites.1 h₁)
    have h₇ := (hX.mem_oldNbhd_seven_iff hhj h.ord_le hx).2 h'
    have h₈ : (C.r (j + 1) hk).centre q ∈ ℓ.oldNbhd X j 8 := by
      rw [mem_oldNbhd_iff h.ord_le] at h₇ ⊢
      rw [cubeOf_centre, enlargeIter_succ]
      exact mem_enlarge.2 ⟨_, h₇, hxq.symm⟩
    rw [← hX.sdiff_Ω j hhj h.ord_le, mem_sdiff] at h₈
    refine h₈.2 ((h.mem_Ω_iff le_rfl h₈.1).2 ?_)
    rwa [step_Ω_succ, mem_unionSites, cubeOf_centre]

/-- The set of the test function `χ_j` of the step in `X` lies in `Ω_j \ Ω_{j+1}^∼` (Core,
`def:step-operation`). -/
theorem testRegion_inter_subset
    (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X))
    (hhj : P.oldOrder n ≤ j) :
    σ.testRegion ∩ (C.pi n ℓ.ord_le).unionSites X ⊆
      (C.pi n ℓ.ord_le).unionSites X ∩
        (ℓ.Ω j \ (C.r (j + 1) hk).enlargeSites 1 (ℓ.Ω (j + 1))) := by
  intro x hx
  obtain ⟨hx, hxX⟩ := mem_inter.1 hx
  obtain ⟨hxΩ, hx⟩ := mem_sdiff.1 hx
  refine mem_inter.2 ⟨hxX, mem_sdiff.2 ⟨?_, ?_⟩⟩
  · exact ((h.trans (extendsIn_step σ hLR)).mem_Ω_iff le_rfl hxX).2
      (ℓ'.densityTestRegion_subset_Ω hxΩ)
  · rwa [← hX.mem_unionSites_enlarge_region_iff h hhj hxX]

/-- **Outside `W_h^{∼1}` the test function `χ_h` of the step `h + 1` has all the cubes of
`Ω_h \ Ω_{h+1}^∼`** (Core, `def:density`): the sets `Y^{∼-6}` of the relic regions of the order `h`,
whose cubes it leaves out, lie in `Z_h ∩ X ⊆ W_h`. -/
theorem subset_testRegion_inter {ℓ' : Label C (P.oldOrder n)} {hk : P.oldOrder n < C.k}
    {σ : ℓ'.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (P.oldOrder n + 1)}
    (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X)) :
    ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.Ω (P.oldOrder n) \
        (C.r (P.oldOrder n + 1) hk).enlargeSites 1 (ℓ.Ω (P.oldOrder n + 1)))) \
          ℓ.oldNbhd X (P.oldOrder n) 1 ⊆
      σ.testRegion ∩ (C.pi n ℓ.ord_le).unionSites X := by
  have h' := h.trans (extendsIn_step σ hLR)
  intro x hx
  obtain ⟨hx, hxW⟩ := mem_sdiff.1 hx
  obtain ⟨hxX, hx⟩ := mem_inter.1 hx
  obtain ⟨hxΩ, hx⟩ := mem_sdiff.1 hx
  refine mem_inter.2 ⟨mem_sdiff.2
    ⟨mem_sdiff.2 ⟨(h'.mem_Ω_iff le_rfl hxX).1 hxΩ, fun hrel ↦ ?_⟩, ?_⟩, hxX⟩
  · refine hxW (inter_Z_subset_oldNbhd hX.oldOrder_lt 1 (mem_inter.2 ⟨?_, hxX⟩))
    have hZ := ℓ'.relicCores_subset_Z hrel
    rw [Z, mem_compl] at hZ ⊢
    have hΛ := congrArg (x ∈ ·) (h'.sets _ le_rfl).2.1
    simp only [mem_inter, hxX, and_true, eq_iff_iff] at hΛ
    rwa [hΛ]
  · rwa [hX.mem_unionSites_enlarge_region_iff h le_rfl hxX]

end Region

/-! ### The factor of `ζ` of the component -/

section Zeta

variable [CompactSpace G.carrier]

/-- **The factor of `ζ(Ω^c_{j+1})` of the component `W_j^{∼8}`** (Core, `def:step-weights`,
`lem:step-weight-components`, `lem:preparatory-geometry`(i), (ii)): the sets `𝖯` and `𝖰` of the step
have no cube in `X`, so that it is the product of the plaquette tests of the cubes in
`W_j^{∼8} \ W_j^{∼4}`, of the deviations of the cubes in `W_j^{∼8} \ W_j^{∼6}`, and of the weight of
the gauge fixing of the points in `W_j^{∼8} \ W_j^{∼5}`. -/
theorem sum_zetaPiece_eq_mul {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) {j : ℕ} {ℓ' : Label C j} {hk : j < C.k} {σ : ℓ'.StepChoice hk}
    {hLR : 27 < 8 * C.L * C.R (j + 1)}
    (h : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X))
    (hhj : P.oldOrder n ≤ j) (H : HistoryTests C G) (g : ℝ) (V : GField G (C.cellNum j))
    (W : GField G (C.cellNum (j + 1))) :
    ∑ p ∈ ℓ'.piecePairs hk (enlargeIter 8 (ℓ.oldCubes X h.ord_le)),
        H.zetaPiece ℓ' hk g (enlargeIter 8 (ℓ.oldCubes X h.ord_le)) p.1 p.2 V W =
      softProduct H.κs (H.ε (j + 1)) (fun c ↦ H.cubeTest.test (j + 1) hk c W)
          ((C.s (j + 1) hk).inner (ℓ.oldNbhd X j 8 \ ℓ.oldNbhd X j 4)) *
        softProduct H.κs (2 * H.ϑ j) (fun c ↦ H.deviation j hk c V)
          ((C.s (j + 1) hk).inner (ℓ.oldNbhd X j 8 \ ℓ.oldNbhd X j 6)) *
        H.𝔱.gaugeFixingWeight j hk g (H.ε j).toReal (ℓ.stepGaugePoints X h.ord_le) V := by
  rw [hX.piecePairs_eq h hhj, sum_singleton, HistoryTests.zetaPiece, softTerm_empty, softTerm_empty,
    hX.D₁_inter h hhj, hX.D₂_inter h hhj, hX.D₃_inter h hhj,
    refine_enlargeIter_sdiff (Nat.lt_of_succ_le h.ord_le),
    refine_enlargeIter_sdiff (Nat.lt_of_succ_le h.ord_le), stepGaugePoints,
    oldNbhd_of_lt (Nat.lt_of_succ_le h.ord_le) (k := 8),
    oldNbhd_of_lt (Nat.lt_of_succ_le h.ord_le) (k := 5), unionSites_sdiff]

end Zeta

end Label.IsSmallOld

/-! ### What remains of the factors of the step -/

section Remainder

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  [CompactSpace G.carrier]

namespace Label

/-- **What remains of the factors `ζ(Ω^c_{j+1}) χ_j(T)` of the step `j + 1` in a treated component**
(Core, `lem:step-factors-component`, with the exception of `prop:preparatory`), `j = h + m`, at the
data `U = V^{(m)}` of the stage: the product of

* the weight `z^{-(L⁴-1)#𝖯} e^{-g⁻² 𝐆(𝖯, V^{(m)}_j)}` of the gauge fixing at the points `𝖯` of
  `W_j^{∼8} \ W_j^{∼5}`, without its characteristic function `χ_Ax`;
* for `j + 1 = n` the plaquette tests of the new field `V_n` at the cubes of `𝗌_n` in
  `W_j^{∼8} \ W_j^{∼4}`, which are factors of the new label;
* for `m = 0` the tests of the excepted cubes (`exceptedTest`). -/
def stepRemainder (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝔫 : StageNumbers C G) {m : ℕ} (hm : P.oldOrder n + m < n) (g : ℝ) (T : Finset (Site C.size))
    (U : Data G C.toScales) : ℝ :=
  (if P.oldOrder n + m + 1 < n then 1 else
    softProduct 𝔫.κs (𝔫.ε (P.oldOrder n + m + 1))
      (fun c ↦ 𝔫.cubeTest.test _ (hm.trans_le ℓ.ord_le) c
        (ℓ.stageNext P X 𝔫.cubeTest.hr _ hm U (P.oldOrder n + m + 1)))
      ((C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
        (ℓ.oldNbhd X (P.oldOrder n + m) 8 \ ℓ.oldNbhd X (P.oldOrder n + m) 4))) *
    ((gaugeNormalisation G g (𝔫.ε (P.oldOrder n + m)).toReal ^
        ((C.L ^ 4 - 1) * #(ℓ.stepGaugePoints X hm)))⁻¹ *
      Real.exp (-(1 / g ^ 2) * 𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le)
        (ℓ.stepGaugePoints X hm) (U (P.oldOrder n + m)))) *
    ℓ.exceptedTest P X 𝔫 hm.le T (U (P.oldOrder n + m))

/-- For `j + 1 < n` the weight of the gauge fixing and the tests of the excepted cubes remain. -/
theorem stepRemainder_of_lt {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {𝔫 : StageNumbers C G} {m : ℕ} (hm : P.oldOrder n + m + 1 < n) (g : ℝ)
    (T : Finset (Site C.size)) (U : Data G C.toScales) :
    ℓ.stepRemainder P X 𝔫 (Nat.lt_of_succ_lt hm) g T U =
      (gaugeNormalisation G g (𝔫.ε (P.oldOrder n + m)).toReal ^
          ((C.L ^ 4 - 1) * #(ℓ.stepGaugePoints X (Nat.lt_of_succ_lt hm))))⁻¹ *
        Real.exp (-(1 / g ^ 2) *
          𝔫.𝔱.gaugeFixingFunction _ ((Nat.lt_of_succ_lt hm).trans_le ℓ.ord_le)
            (ℓ.stepGaugePoints X (Nat.lt_of_succ_lt hm)) (U (P.oldOrder n + m))) *
      ℓ.exceptedTest P X 𝔫 (Nat.lt_of_succ_lt hm).le T (U (P.oldOrder n + m)) := by
  rw [stepRemainder, ite_eq_left hm, one_mul]

/-- What remains is nonnegative, as the factors of the step are. -/
theorem stepRemainder_nonneg {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {𝔫 : StageNumbers C G} {m : ℕ} (hm : P.oldOrder n + m < n) (g : ℝ) (T : Finset (Site C.size))
    (U : Data G C.toScales) : 0 ≤ ℓ.stepRemainder P X 𝔫 hm g T U := by
  refine mul_nonneg (mul_nonneg ?_ (mul_nonneg
    (inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg _ g _) _)) (Real.exp_nonneg _)))
      (exceptedTest_mem_Icc ..).1
  split_ifs
  exacts [zero_le_one, (softProduct_mem_Icc ..).1]

/-- For `0 < m` and `j + 1 < n` the weight of the gauge fixing alone remains. -/
theorem stepRemainder_eq_of_ne_zero_of_lt {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {m : ℕ} (hm₀ : m ≠ 0)
    (hm : P.oldOrder n + m + 1 < n) (g : ℝ) (T : Finset (Site C.size)) (U : Data G C.toScales) :
    ℓ.stepRemainder P X 𝔫 (Nat.lt_of_succ_lt hm) g T U =
      (gaugeNormalisation G g (𝔫.ε (P.oldOrder n + m)).toReal ^
          ((C.L ^ 4 - 1) * #(ℓ.stepGaugePoints X (Nat.lt_of_succ_lt hm))))⁻¹ *
        Real.exp (-(1 / g ^ 2) *
          𝔫.𝔱.gaugeFixingFunction _ ((Nat.lt_of_succ_lt hm).trans_le ℓ.ord_le)
            (ℓ.stepGaugePoints X (Nat.lt_of_succ_lt hm)) (U (P.oldOrder n + m))) := by
  rw [stepRemainder_of_lt hm, exceptedTest_of_ne_zero hm₀, mul_one]

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}
  {hk : P.oldOrder n + m < C.k} {ℓ' : Label C (P.oldOrder n + m)} {σ : ℓ'.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (P.oldOrder n + m + 1)} {δbar : ℝ} {U : Data G C.toScales}
  {A : Fin 4 × Site (C.cellNum (P.oldOrder n + m)) → LieSpace 𝔫.cubeTest.hG}
  {V : GField G (C.cellNum (P.oldOrder n + m))} {W : GField G (C.cellNum (P.oldOrder n + m + 1))}

/-- **The factors `ζ(Ω^c_{j+1})` and `χ_j(Ω_j \ Ω^∼_{j+1})` of the step `j + 1` in a treated
component** (Core, `lem:step-factors-component`, with the exception of `prop:preparatory`),
`j = h + m`: at the fields where the conclusions of `prop:preparatory-tests` hold at the stage `m`,
as they do where the factors of `lem:operation-tests` do not vanish, the two functions are the
product of their factors outside `X` and of `stepRemainder`. -/
theorem EarlierTestsPass.stepZeta_mul_regionTest_eq
    {hm : P.oldOrder n + m < n} (h : hX.EarlierTestsPass hL 𝔫 δbar m hm U A)
    (hE : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X)) (hκ : 0 < 𝔫.κs)
    (hf : ℓ.IsStepFieldIn P.toOperationParams X 𝔫 hm U V W)
    (hd : ℓ.DeviationFactorsEq P.toOperationParams X 𝔫 hm U A V) (g : ℝ) :
    𝔫.stepZeta ℓ' hk g σ.region V W * 𝔫.regionTest _ hk.le σ.testRegion V =
      (∏ 𝒞 ∈ (touchComponents σ.region.1ᶜ).erase (enlargeIter 8 (ℓ.oldCubes X hm)),
          ∑ p ∈ ℓ'.piecePairs hk 𝒞, 𝔫.zetaPiece ℓ' hk g 𝒞 p.1 p.2 V W) *
        𝔫.regionTest _ hk.le (σ.testRegion \ (C.pi n ℓ.ord_le).unionSites X) V *
        ℓ.stepRemainder P.toOperationParams X 𝔫 hm g
          (σ.testRegion ∩ (C.pi n ℓ.ord_le).unionSites X) U := by
  have hj := Nat.le_add_right (P.oldOrder n) m
  have hXs : (C.s (P.oldOrder n + m) hk.le).IsUnion ((C.pi n ℓ.ord_le).unionSites X) := by
    rw [hX.unionSites_eq_oldNbhd]
    exact (isUnion_oldNbhd (by omega) 10).of_dvd
      (C.s_side_dvd_r_of_le (by omega) (by have := ℓ.ord_le; omega))
  have hζ : ∑ p ∈ ℓ'.piecePairs hk (enlargeIter 8 (ℓ.oldCubes X hm)),
      𝔫.zetaPiece ℓ' hk g (enlargeIter 8 (ℓ.oldCubes X hm)) p.1 p.2 V W =
        (if P.oldOrder n + m + 1 < n then 1 else
          softProduct 𝔫.κs (𝔫.ε (P.oldOrder n + m + 1))
            (fun c ↦ 𝔫.cubeTest.test _ (hm.trans_le ℓ.ord_le) c
              (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr _ hm U (P.oldOrder n + m + 1)))
            ((C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
              (ℓ.oldNbhd X (P.oldOrder n + m) 8 \ ℓ.oldNbhd X (P.oldOrder n + m) 4))) *
          ((gaugeNormalisation G g (𝔫.ε (P.oldOrder n + m)).toReal ^
              ((C.L ^ 4 - 1) * #(ℓ.stepGaugePoints X hm)))⁻¹ *
            Real.exp (-(1 / g ^ 2) * 𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le)
              (ℓ.stepGaugePoints X hm) (U (P.oldOrder n + m)))) := by
    rw [hX.sum_zetaPiece_eq_mul hE hj, h.softProduct_deviation_eq_one hκ hd, mul_one,
      h.gaugeFixingWeight_eq hf]
    congr 1
    split_ifs with hm'
    · exact h.softProduct_test_eq_one hκ hf hm'
    · exact prod_congr rfl fun c hc ↦
        congrArg (fun x ↦ softChi _ (x / _)) (hX.test_newField_eq hf hc)
  rw [𝔫.stepZeta_eq_prod_touchComponents g σ.region.2,
    ← mul_prod_erase _ _ (hX.enlargeIter_oldCubes_mem_touchComponents hE hj), hζ,
    ← 𝔫.regionTest_inter_mul_regionTest_sdiff hXs,
    h.regionTest_eq hκ hf (hX.testRegion_inter_subset hE hj), stepRemainder]
  ring

/-- **The excepted cubes pass their tests where their factors do not vanish** (Core, the remark
after `prop:preparatory-tests`), `h = n - N`: this is where the non-vanishing of the factors of
`χ_h` which the operation does not remove is used.  It is the hypothesis `OldCubeTestsPass` of the
bounds of the plaquettes in `𝟏_reg` (`isRegularDataUpTo_unionSites_iff`). -/
theorem oldCubeTestsPass_of_exceptedTest_ne_zero {ℓ' : Label C (P.oldOrder n)}
    {hk : P.oldOrder n < C.k} {σ : ℓ'.StepChoice hk}
    {hLR : 27 < 8 * C.L * C.R (P.oldOrder n + 1)}
    (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hE : ℓ.ExtendsIn (ℓ'.step σ hLR) ((C.pi n ℓ.ord_le).unionSites X)) (hκ : 0 < 𝔫.κs)
    (hε₀ : 𝔫.ε (P.oldOrder n) ≠ 0) (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤)
    {V : GField G (C.cellNum (P.oldOrder n))}
    (hV : ℓ.exceptedTest P.toOperationParams X 𝔫 (m := 0) (P.oldOrder_le n)
      (σ.testRegion ∩ (C.pi n ℓ.ord_le).unionSites X) V ≠ 0) :
    hX.OldCubeTestsPass 𝔫 V := fun c hc hd ↦
  ((softProduct_ne_zero_iff hκ hε₀ hε).1 hV c (mem_filter.2
    ⟨inner_mono (hX.subset_testRegion_inter hE) hc, rfl, hd⟩)).le

end IsSmallOld

end Label

end Remainder

end CoreLean.WilsonLoop
