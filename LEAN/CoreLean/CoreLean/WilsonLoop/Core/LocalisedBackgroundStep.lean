module

public import CoreLean.WilsonLoop.Core.StepBlockField
public import CoreLean.WilsonLoop.Core.LabelBoundaryRegion
public import CoreLean.WilsonLoop.Core.NewDataConstantBounds
public import CoreLean.WilsonLoop.Core.MinimiserSettingLocalised
public import CoreLean.WilsonLoop.Core.StepRegionDistance
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.CubeSystemSides
public import CoreLean.WilsonLoop.Core.LocalisedBoundaryBackground
public import CoreLean.WilsonLoop.Core.LocalisedSequenceCollar

/-!
# `lem:localised-background` at the steps

Core `prop:boundary-change`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the boundary
field of a step by `lem:localised-background`(iii) "with `Y = 𝖸` and the localised sequence
`{Ω_i ∩ Ω_i(𝖸)}_{i ≤ n+1}`, whose minimiser is `U_𝖸`".  This file reads a step as a setting of the
lemma (`MinimiserConstants.IsLocalisedBackgroundSetting`, `Core/SmallerSupport.lean`) and derives
the bound `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ C₀ ε̂ e^{-δ M₂ R_{n+1}}` at the bonds `b ∈ 𝖲`
(`OldTestsConstants.LocalisedFieldDeviationLe`, `Core/LocalisedBackgroundBounds.lean`).

## Main statements

* `Label.distGE_compl_boundaryRegion_of_mem_stepBoundaryBonds`,
  `Label.isDeep_of_mem_stepBoundaryBonds`: the ends of the bonds of `𝖲` lie deep in `𝖸`, and are
  points of `lem:localised-background`(ii) with `d'(y, S) ≥ 2 M₂ R_{n+1}`.
* `Label.mem_step_Ω_succ_or_le_dinf`: the second property of the lemma for `𝖸`.
* `HistoryTests.MinimiserSetting.bondDeviation_fieldAverage_le`: `lem:localised-background`(iii) at
  the numbers of the tests.
* `HistoryTests.BoundaryChangeStep.isLocalisedBackgroundSetting`: a step is a setting of the
  lemma.
* `HistoryTests.BoundaryChangeStep.exists_isLocalisedBackgroundConstants`: numbers of the lemma
  at a step, with `ε' ≤ a_∘`.
* `HistoryTests.BoundaryChangeStep.bondDeviation_evaluationField_localisedField_le`: the bound of
  (iii) at the bonds of `𝖲`.
* `HistoryTests.BoundaryChangeStep.isRegularData_mixedData`: the localised data of a step are
  regular with `a^v_1`, by `3 L² c₈ ≤ a_∘`.
* `HistoryTests.BoundaryChangeStep.localisedField_apply_eq_evaluationField`,
  `HistoryTests.MinimiserSetting.localisedFieldEqOfNotMem`: `V^{(n)}_𝖸 = V^{(n)} = V_n` on the
  layer `Γ_n` of the localised sequence off `Ω_{n+1}`.
* `MinimiserConstants.IsOldTestsChoice.exists_localisedFieldDeviationLe`: the bound with a
  constant `C₀` and a rate `δ ≤ δ₂` which depend on `L`, `G`, `K` and `M_c` only.

## Implementation notes

* **The numbers.**  The numbers `Q` of the lemma are those of the choice of `c₈`
  (`MinimiserConstants.IsC₈Choice.exists_three_mul_le_aCirc`), for which `ε' ≤ 3 L² c₈ ≤ a_∘`
  (`HistoryTests.BoundaryChangeStep.exists_isLocalisedBackgroundConstants`).
  The rate is the smaller of the rate of the lemma and the rate `δ₂` of `lem:old-tests`
  (`IsLocalisedBackgroundConstants.withδ₂`).
* **The transport rule** of the tests is the rule `m` of the mean transports
  (`HistoryTests.OldTestsParams.usesMeanTransports`), for which parts (i) and (ii) of the lemma
  are stated.
* **The distance.**  The Core takes the ends of the bonds of `𝖲` at the weighted distance
  `(L² - 2) M₂ R_{n+1} - 20 M_c - 3 ≥ 2 M₂ R_{n+1}` from the set `S` of the lemma.  Here the ends
  are at the `ℓ^∞`-distance `M R_{n+1} a_{n+1} - (s - 1)/2 - 2 m - a_n` from the complement of `𝖸`
  (`Label.distGE_enlargedS_step_Λ_succ`, `Core/StepInnerOuter.lean`), which is at least
  `(2 M₂ R_{n+1} + 20 M_c + 2) a_{n+1}` as `M ≥ L² M₂`, `L ≥ 3`, `M_c ≤ M₂` and `R_{n+1} ≥ 50`
  (`CubeSystem.margin_add_s_side_add_m_side_le_r_side`, `Core/CubeSystemSides.lean`); the weighted
  distance to `S` is then at least `2 M₂ R_{n+1}`
  (`DomainSeq.IsDeep.of_distGE`).

## References

* Core, `lem:localised-background`, `prop:boundary-change` and the proof of its part (i),
  `def:boundary-field`, `def:step-regions` and the remark after it, `def:parameters`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The bonds of `𝖲` in the boundary region -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)}

/-- **The ends of the bonds of `𝖲` lie deep in `𝖸`** (Core, the proof of
`prop:boundary-change`(i)): for the label formed by a step, the ends of a bond of `𝖲` are at the
distance `D` from the complement of `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}`, if
`D + a_n + (s - 1)/2 + 2 m ≤ M R_{n+1} a_{n+1}`.  The bond has an end in `Ω_{n+1}`, at the distance
`M R_{n+1} a_{n+1}` from the complement of `Λ_n ∩ Ω₁^∼` (`distGE_compl_boundaryRegion_step`), and an
end in `S^{∼2}_{n+1}` (`distGE_enlargedS_step_Λ_succ`). -/
theorem distGE_compl_boundaryRegion_of_mem_stepBoundaryBonds {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ (ℓ.step σ hLR).stepBoundaryBonds n hk) {y : Site (C.cellNum n)}
    (hy : y ∈ bondEnds b) {D : ℕ}
    (hD : D + C.L ^ n + ((C.s (n + 1) hk).side - 1) / 2 + 2 * (C.m (n + 1) hk).side ≤
      (C.r (n + 1) hk).side) :
    DistGE D ((ℓ.step σ hLR).boundaryRegion n)ᶜ {(C.cells n hk.le).centre y} := by
  have hΩ : b ∈ C.bondsMeeting n hk.le ((ℓ.step σ hLR).Ω (n + 1)) :=
    (Scales.mem_stepStarBonds.1
      ((ℓ.step σ hLR).stepBoundaryBonds_subset_stepStarBonds hk hb)).1
  have hS : b ∈ C.bondsMeeting n hk.le ((ℓ.step σ hLR).enlargedS (n + 1) hk) := by
    have h := hb
    rw [stepBoundaryBonds, Set.mem_preimage,
      (ℓ.step σ hLR).boundaryBonds_of_one_le (Nat.succ_pos n) hk] at h
    obtain ⟨b', hb', he⟩ := h.2
    rwa [C.fineBond_injective _ _ he] at hb'
  exact distGE_compl_boundaryRegion_step (by omega)
    (singleton_subset_iff.2 (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hΩ hy))
    (((distGE_enlargedS_step_Λ_succ σ hLR).mono (by omega) Subset.rfl Subset.rfl).siteNbhd.mono
      le_rfl (singleton_subset_iff.2 (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hS hy))
      Subset.rfl)

/-- **The second property of `lem:localised-background` for `𝖸`** (Core, the proof of
`prop:boundary-change`(i): "the second because `Λ_{n+1} ⊂ Ω^{∼-2}_{n+1}` and `Ω_{n+1}` lies eight
cubes of `𝗋_{n+1}` from `Z_n`"): for the label formed by a step, a site within `d` of the
complement of `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}` lies in `Ω_{n+1}` or at a distance of at least `D` from
it, if `D + d ≤ M R_{n+1} a_{n+1}`.  Near `Λ_{n+1}` it lies in `Ω_{n+1}`
(`notMem_step_Λ_succ_of_dinf_le`); near the rest of the complement it is far from `Ω_{n+1}`
(`distGE_step_Ω_succ_compl_boundaryRegion_sdiff`: a cube of `𝗋_{n+1}`, not eight, since for `n = 0`
the rest is the complement of `Ω₁^∼`). -/
theorem mem_step_Ω_succ_or_le_dinf {x : Site C.size} {d D : ℕ}
    (hx : x ∈ siteNbhd ((ℓ.step σ hLR).boundaryRegion n)ᶜ d)
    (hD : D + d ≤ (C.r (n + 1) hk).side) :
    x ∈ (ℓ.step σ hLR).Ω (n + 1) ∨ ∀ z ∈ (ℓ.step σ hLR).Ω (n + 1), D ≤ dinf x z := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  by_cases hyΛ : y ∈ (ℓ.step σ hLR).Λ (n + 1)
  · refine .inl ?_
    by_contra hxΩ
    exact notMem_step_Λ_succ_of_dinf_le hxΩ (by rw [dinf_comm]; omega) hyΛ
  · refine .inr fun z hz ↦ ?_
    have h := distGE_step_Ω_succ_compl_boundaryRegion_sdiff z hz y (mem_sdiff.2 ⟨hy, hyΛ⟩)
    have htri := dinf_triangle z x y
    rw [dinf_comm z x] at htri
    omega

variable {G : GaugeGroup N}

/-- **The ends of the bonds of `𝖲` are points of `lem:localised-background`(ii) with
`d'(y, S) ≥ 2 M₂ R_{n+1}`** (Core, the proof of `prop:boundary-change`(i): "the ends of the bonds
of `𝖲` [...] are at the weighted distance `(L² - 2) M₂ R_{n+1} - 20 M_c - 3 ≥ 2 M₂ R_{n+1}` from
the set `S` of the lemma"): for the label formed by a step, `M_c ≤ M₂` and `R_{n+1} ≥ 50`, the
ends of a bond of `𝖲` lie in `𝖸`, in the domain of the order `n` of the sequence localised to `𝖸`,
and at the weighted distance `2 M₂ R_{n+1}` from the bonds of its layers within `20 M_c a_{n+1}`
of the complement of `𝖸` (`DomainSeq.IsDeep`).  They are at the `ℓ^∞`-distance
`(2 M₂ R_{n+1} + 20 M_c + 2) a_{n+1}` from the complement of `𝖸`
(`distGE_compl_boundaryRegion_of_mem_stepBoundaryBonds`,
`CubeSystem.margin_add_s_side_add_m_side_le_r_side`), which
exceeds the depth `t_n ≤ 20 M_c a_n` of `Ω_n(𝖸)` (`minimalDepth_le_twenty_mul`). -/
theorem isDeep_of_mem_stepBoundaryBonds (P : BoundaryParams C G) (hP : P.eMc ≤ C.eM₂)
    (hR : 50 ≤ C.R (n + 1)) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ (ℓ.step σ hLR).stepBoundaryBonds n hk) {y : Site (C.cellNum n)}
    (hy : y ∈ bondEnds b) :
    ((ℓ.step σ hLR).boundarySeq P n hk).IsDeep ((ℓ.step σ hLR).boundaryRegion n)
      (20 * C.L ^ P.eMc * C.L ^ (n + 1)) n ((2 * C.M₂ * C.R (n + 1) : ℕ) : ℝ)
      ((C.cells n hk.le).centre y) := by
  have hmar := C.margin_add_s_side_add_m_side_le_r_side (j := n + 1) hk hP hR
  have h20 : 20 * C.L ^ P.eMc * C.L ^ (n + 1) ≤ 21 * C.L ^ P.eMc * C.L ^ (n + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  have hn : C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
  have hpos : 0 < C.L ^ (n + 1) := pow_pos C.L_pos _
  have hdist := distGE_compl_boundaryRegion_of_mem_stepBoundaryBonds (σ := σ) (hLR := hLR) hb hy
    (D := 2 * C.M₂ * C.R (n + 1) * C.L ^ (n + 1) + 20 * C.L ^ P.eMc * C.L ^ (n + 1) +
      2 * C.L ^ (n + 1)) (by omega)
  have hmem : (C.cells n hk.le).centre y ∈ (ℓ.step σ hLR).boundaryRegion n := by
    by_contra hxY
    exact disjoint_left.1 (hdist.disjoint (by omega)) (mem_compl.2 hxY) (mem_singleton_self _)
  refine DomainSeq.IsDeep.of_distGE (boundarySeq_Ω_of_lt (by omega)) hmem ?_ hdist
  rw [boundarySeq_Ω, minimalΩ_of_le n.le_succ]
  refine mem_inter.2 ⟨(ℓ.step σ hLR).Λ_subset_Ω n (boundaryRegion_subset _ n hmem),
    mem_minimalDomain_of_distGE (by have := P.heMc; omega)
      (hdist.mono ?_ Subset.rfl Subset.rfl)⟩
  have hdepth := minimalDepth_le_twenty_mul (S := C.toScales) (eMc := P.eMc) P.M₁_le n
  have hle : 20 * C.L ^ P.eMc * C.L ^ n ≤ 20 * C.L ^ P.eMc * C.L ^ (n + 1) :=
    Nat.mul_le_mul_left _ hn
  exact hdepth.trans (hle.trans (by omega))

end Label

/-! ### `lem:localised-background`(iii) at the numbers of the tests -/

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **`lem:localised-background`(iii) at the numbers of the tests** (Core,
`eq:localised-background`): in the setting of `thm:minimiser` for the tests, the bound of (iii)
(`MinimiserConstants.IsLocalisedBackgroundConstants.bondDeviation_fieldAverage_le`) for the
minimisers at the numbers of the tests, which are those of `K`
(`UsesMinimiserConstants.cubeTest_eq`). -/
theorem bondDeviation_fieldAverage_le (hS : H.MinimiserSetting K hr hG eMc) {e' : ℕ}
    {Q : LocalisedBackgroundConstants} (hQ : K.IsLocalisedBackgroundConstants hr hG e' Q)
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R}
    {he' : e' ≤ C.mT} {D' : DomainSeq C.toScales e' he' 27} {heM₁ : K.eM₁ ≤ C.mT + C.k}
    {W : D.Support K.eM₁ heM₁ K.R₂} {Y : D'.Support K.eM₁ heM₁ K.R₂} {n : ℕ}
    {hn : n + 1 ≤ C.k} {V : Data G C.toScales} {V' : GField G (C.cellNum (n + 1))}
    {Vn : GField G (C.cellNum n)} {ε : ℝ} {𝔱 : TransportRule G C.toScales}
    (h𝔱 : 𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (hX : K.IsLocalisedBackgroundSetting hr e' D D' W Y hn V V' Vn ε) (hε : ε ≤ Q.aCirc)
    {F : GField G C.size}
    (hF : SupportField.restrict Y.sites F =
      axialMinimiser H.cubeTest.hr D' Y.sites H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v
        (mixedData C.toScales H.cubeTest.hr (D.Ω (n + 1)) n hn V' Vn))
    {b : Fin 4 × Site (C.cellNum n)} {d : ℝ}
    (hb : ∀ z ∈ bondEnds b, D'.IsDeep Y.sites (20 * C.L ^ e' * C.L ^ (n + 1)) n d
      ((C.cells n (Nat.le_of_succ_le hn)).centre z)) :
    bondDeviation (fieldAverage C.toScales H.cubeTest.hr n (Nat.le_of_succ_le hn) F)
        (fieldAverage C.toScales H.cubeTest.hr n (Nat.le_of_succ_le hn)
          (stepBackgroundField H.cubeTest.hr D W.sites H.cubeTest.hG 𝔱 H.cubeTest.a₀v
            H.cubeTest.a₁v V)) b ≤
      ENNReal.ofReal (Q.K₃ * Q.ρ (K.B₃ * ε) d) := by
  subst h𝔱
  -- the radius of the tests is in the type of `hF`, which is rewritten together with the goal
  revert hF
  rw [hS.cubeTest_eq]
  exact fun hF ↦ hQ.bondDeviation_fieldAverage_le rfl hX hε hF hb

end HistoryTests.MinimiserSetting

/-! ### A step as a setting of the lemma -/

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {O : OldTestsConstants} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)

/-- The block size of the numbers of the boundary field of a step is that of the tests. -/
theorem P_eMc_eq_cubeTest_eMc : S.P.eMc = H.cubeTest.eMc :=
  congrArg CubeTestParams.eMc S.toCubeTestParams_eq

/-- `M_c ≤ M₂` for the block size of the numbers of the boundary field of a step, under the
hypotheses of `lem:old-tests` on the numbers. -/
theorem P_eMc_le_eM₂ (hnum : H.OldTestsNumbers O n) : S.P.eMc ≤ C.eM₂ :=
  S.P_eMc_eq_cubeTest_eMc.trans_le hnum.eMc_le_eM₂

/-- In the setting of `thm:minimiser` for the tests, the block size of the numbers of the boundary
field of a step is that of the setting. -/
theorem P_eMc_eq (hS : H.MinimiserSetting K hr hG eMc) : S.P.eMc = eMc :=
  S.P_eMc_eq_cubeTest_eMc.trans hS.eMc_eq

/-- **A step is a setting of `lem:localised-background`** (Core, the proof of
`prop:boundary-change`(i): "`lem:localised-background` with `Y = 𝖸` and the localised sequence
`{Ω_i ∩ Ω_i(𝖸)}_{i ≤ n+1}`"): in the setting of `thm:minimiser` for the tests, for numbers `O` of
`lem:old-tests` and under the hypotheses `LocalisedBackgroundHyp`, the new sequence of the step
with its support `W` and the data of the step, regular with `ε' = 2 L² (1 + κ_s) ε̂`, the
sequence localised to `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}` with the support `𝖸`, and the averages
`M^{n+1}(U_{n+1})` and `M^n(U_{n+1})` of the background form a setting of the lemma.

* `4 B₃ ε' ≤ a^v_1` by the choice of `c₈`
  (`MinimiserConstants.IsC₈Choice.four_mul_B₃_mul_newDataConstant_le`).
* `𝖸 ⊆ W` by the hypothesis on the support (`LocalisedBackgroundHyp.boundaryRegion_subset`), and
  `𝖸 ⊆ Λ_n ⊆ Ω_n`.
* The first property is that of a localised sequence
  (`DomainSeq.layerBonds_localisedSeq_sdiff_subset`), the second holds "because
  `Λ_{n+1} ⊂ Ω^{∼-2}_{n+1}` and `Ω_{n+1}` lies eight cubes of `𝗋_{n+1}` from `Z_n`", here one cube
  (`Label.mem_step_Ω_succ_or_le_dinf`, with `CubeSystem.margin_add_s_side_add_m_side_le_r_side`
  for `M_c ≤ M₂` and `R_{n+1} ≥ 50`).
* The background `U_{n+1}` has the data of the new sequence as averages on the bonds of the
  layers with ends in `W` (`thm:minimiser`(i), `MinimiserSetting.axialMinimiser_mem`). -/
theorem isLocalisedBackgroundSetting (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsChoice hr hG eMc O) (hB : S.LocalisedBackgroundHyp O) :
    K.IsLocalisedBackgroundSetting hr S.P.eMc (ℓ.step σ S.hLR).toDomainSeq
      ((ℓ.step σ S.hLR).boundarySeq S.P n hk) S.W
      (hS.boundarySupport (ℓ.step σ S.hLR) le_rfl S.toCubeTestParams_eq) hk
      (Data.afterStep H.cubeTest.hr n hk S.V S.Vn)
      (fieldAverage C.toScales H.cubeTest.hr (n + 1) hk S.background)
      (fieldAverage C.toScales H.cubeTest.hr n hk.le S.background) (H.newDataConstant S.ε) := by
  -- the background has the data as averages
  have hdata := mem_fieldsWithData_iff.1
    (hS.axialMinimiser_mem _ S.W H.𝔱 (hS.newDataConstant_le_a₁v hO hB) hB.isRegularData).2
  have hmar := C.margin_add_s_side_add_m_side_le_r_side (j := n + 1) hk (e := S.P.eMc)
    (S.P_eMc_le_eM₂ hB.numbers) hB.numbers.fifty_le_R
  exact
    { fits := hS.fits hS.eMc_le_eM (by norm_num) _
      fits' := hS.fits (S.P_eMc_eq hS).ge (by norm_num) _
      eMc_le := S.P.eMc_le_eM
      twentySeven_le := le_rfl
      Ω_eq_empty := (ℓ.step σ S.hLR).Ω_of_lt _ (by omega)
      Y_subset := fun x hx ↦ mem_inter.2
        ⟨hB.boundaryRegion_subset hx,
          (ℓ.step σ S.hLR).Λ_subset_Ω n (Label.boundaryRegion_subset _ n hx)⟩
      Ω_subset := Label.boundarySeq_Ω_subset
      layerBonds_sdiff_subset := DomainSeq.layerBonds_localisedSeq_sdiff_subset _ _ _ _
        (heMc_le := S.P.eMc_le_eM) (hR := le_rfl) S.P.M₁_le
        ((ℓ.step σ S.hLR).Ω_of_lt _ (by omega))
      mem_or_le_dinf := fun x _ hx ↦
        Label.mem_step_Ω_succ_or_le_dinf hx (by omega)
      isRegularData := (hS.isRegularData_iff _ _ _ _).1 hB.isRegularData
      ε_nonneg := H.newDataConstant_nonneg (by linarith only [hB.numbers.κs_pos])
        (hB.toOldTestsParams.pos hB.numbers).le
      four_mul_B₃_mul_le := hO.isC₈Choice.four_mul_B₃_mul_newDataConstant_le hS.L_eq hB.numbers
        hB.toOldTestsParams
      eqOnLayer_succ := (hdata (n + 1) hk).symm
      eqOnLayer := (hdata n hk.le).symm }

/-- **`ε' ≤ a_∘` at a step** (Core, the proof of `prop:boundary-change`(i):
`ε' = 2 L² (1 + κ_s) ε̂ ≤ 3 L² c₈ ≤ a_∘`), for a number `a_∘ ≥ 3 L² c₈`. -/
theorem newDataConstant_le_of_three_mul_le (hL : C.L = L) (hB : S.LocalisedBackgroundHyp O)
    {a : ℝ} (ha : 3 * (L : ℝ) ^ 2 * O.c₈ ≤ a) : H.newDataConstant S.ε ≤ a := by
  have hL : (C.L : ℝ) = L := by exact_mod_cast hL
  exact (hB.toOldTestsParams.newDataConstant_le hB.numbers).trans (hL ▸ ha)

/-- **The numbers of `lem:localised-background` at a step** (Core, the proof of
`prop:boundary-change`(i)): in the setting of `thm:minimiser` for the tests, for numbers `O` of
`lem:old-tests` and under the hypotheses `LocalisedBackgroundHyp`, there are numbers `Q` of the
lemma for the block size of the boundary field with `ε' ≤ a_∘`: those of the choice of `c₈`
(`MinimiserConstants.IsC₈Choice.exists_three_mul_le_aCirc`), with
`ε' ≤ 3 L² c₈ ≤ a_∘` (`newDataConstant_le_of_three_mul_le`). -/
theorem exists_isLocalisedBackgroundConstants (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsChoice hr hG eMc O) (hB : S.LocalisedBackgroundHyp O) :
    ∃ Q : LocalisedBackgroundConstants, K.IsLocalisedBackgroundConstants hr hG S.P.eMc Q ∧
      H.newDataConstant S.ε ≤ Q.aCirc := by
  obtain ⟨Q, hQ, hQc⟩ := hO.isC₈Choice.exists_three_mul_le_aCirc
  exact ⟨Q, S.P_eMc_eq hS ▸ hQ, S.newDataConstant_le_of_three_mul_le hS.L_eq hB hQc⟩

/-- **The localised data of a step are regular** (Core, the proof of `lem:localised-background`(i)
with `Y = 𝖸`, as in the proof of `prop:boundary-change`(i), (iii)): in the setting of
`thm:minimiser` for the tests, for numbers `O` of `lem:old-tests` and under the hypotheses
`LocalisedBackgroundHyp`, the data of the localised minimiser `U_𝖸` at the background (the mixed
data of `M^{n+1}(U_{n+1})` and `M^n(U_{n+1})`) are regular on `𝖸` with the constant `a^v_1`, for
the localised sequence, at the numbers of the tests.  The step is a setting of the lemma
(`isLocalisedBackgroundSetting`) with `ε' ≤ 3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of the numbers
of the lemma of the choice of `c₈` (`exists_isLocalisedBackgroundConstants`), below which the data
of `U_Y` are regular
(`MinimiserConstants.IsLocalisedBackgroundConstants.mixedDataRegular`). -/
theorem isRegularData_mixedData (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsChoice hr hG eMc O) (hB : S.LocalisedBackgroundHyp O) :
    IsRegularData H.cubeTest.hr ((ℓ.step σ S.hLR).boundarySeq S.P n hk)
      ((ℓ.step σ S.hLR).boundaryRegion n)
      (mixedData C.toScales H.cubeTest.hr ((ℓ.step σ S.hLR).Ω (n + 1)) n hk
        (fieldAverage C.toScales H.cubeTest.hr (n + 1) hk S.background)
        (fieldAverage C.toScales H.cubeTest.hr n hk.le S.background)) H.cubeTest.a₁v := by
  obtain ⟨Q, hQ, hQc⟩ := S.exists_isLocalisedBackgroundConstants hS hO hB
  have h := hQ.mixedDataRegular (S.isLocalisedBackgroundSetting hS hO hB) hQc
  rw [hS.cubeTest_eq] at h ⊢
  exact h

/-- **`V^{(n)}_𝖸 = M^n(U_𝖸)` at the numbers of the tests** (Core, `def:boundary-field`(i)): in the
setting of `thm:minimiser` for the tests, the field `V^{(n)}_𝖸` of a step is the average of the
order `n` of the axial minimiser `U_𝖸` of the sequence localised to `𝖸` on the support `𝖸`, at the
numbers and the transport rule of the tests, for the data formed with the averages
`M^{n+1}(U_{n+1})` and `M^n(U_{n+1})` of the background (`mixedData`), continued off `𝖸` by the
datum `V₀`. -/
theorem localisedField_eq (hS : H.MinimiserSetting K hr hG eMc) :
    S.localisedField = fieldAverage C.toScales H.cubeTest.hr n hk.le
      ((axialMinimiser H.cubeTest.hr ((ℓ.step σ S.hLR).boundarySeq S.P n hk)
        ((ℓ.step σ S.hLR).boundaryRegion n) H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v
        (mixedData C.toScales H.cubeTest.hr ((ℓ.step σ S.hLR).Ω (n + 1)) n hk
          (fieldAverage C.toScales H.cubeTest.hr (n + 1) hk S.background)
          (fieldAverage C.toScales H.cubeTest.hr n hk.le S.background))).extend
        (mixedData C.toScales H.cubeTest.hr ((ℓ.step σ S.hLR).Ω (n + 1)) n hk
          (fieldAverage C.toScales H.cubeTest.hr (n + 1) hk S.background)
          (fieldAverage C.toScales H.cubeTest.hr n hk.le S.background)).background) := by
  have hM :=
    hS.minimiserHyp_boundarySeq (ℓ.step σ S.hLR) le_rfl (hnk := hk) S.toCubeTestParams_eq
  rw [BoundaryChangeStep.localisedField, stepLocalisedField, DomainSeq.localisedField,
    hM.localisedMinimiser_eq_axialMinimiser]
  -- the numbers and the rule of the boundary field are those of the tests
  exact congrArg₂ (fun (T : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) ↦
    fieldAverage C.toScales T.hr n hk.le
      ((axialMinimiser T.hr ((ℓ.step σ S.hLR).boundarySeq S.P n hk)
        ((ℓ.step σ S.hLR).boundaryRegion n) T.hG 𝔱 T.a₀v T.a₁v
        (mixedData C.toScales T.hr ((ℓ.step σ S.hLR).Ω (n + 1)) n hk
          (fieldAverage C.toScales T.hr (n + 1) hk S.background)
          (fieldAverage C.toScales T.hr n hk.le S.background))).extend
        (mixedData C.toScales T.hr ((ℓ.step σ S.hLR).Ω (n + 1)) n hk
          (fieldAverage C.toScales T.hr (n + 1) hk S.background)
          (fieldAverage C.toScales T.hr n hk.le S.background)).background))
    S.toCubeTestParams_eq S.𝔱_eq

/-- **`lem:localised-background`(iii) at the bonds `𝖲` of a step** (Core, the proof of
`prop:boundary-change`(i), `eq:localised-background` with `d = 2 M₂ R_{n+1}`): in the setting of
`thm:minimiser` for the tests, for numbers `O` of `lem:old-tests`, numbers `Q` of
`lem:localised-background` and under the hypotheses `LocalisedBackgroundHyp` with `ε' ≤ a_∘`,
`‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ K₃ ρ(2 M₂ R_{n+1})` at the bonds `b ∈ 𝖲`,
`ρ(d) = 4 C_c C_s B₃ ε' e^{-δ₂ d/2}`.  The step is a setting of the lemma
(`isLocalisedBackgroundSetting`), the rule of the tests is the rule `m`
(`OldTestsParams.usesMeanTransports`), `V^{(n)}_𝖸 = M^n(U_𝖸)` (`localisedField_eq`),
`V^{(n)} = M^n(U_{n+1})`, and the ends of the bonds of `𝖲` are points of (ii) with
`d'(y, S) ≥ 2 M₂ R_{n+1}` (`Label.isDeep_of_mem_stepBoundaryBonds`). -/
theorem bondDeviation_evaluationField_localisedField_le (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsChoice hr hG eMc O) (hB : S.LocalisedBackgroundHyp O)
    {Q : LocalisedBackgroundConstants} (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q)
    (hε : H.newDataConstant S.ε ≤ Q.aCirc) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ S.boundaryBonds) :
    bondDeviation S.evaluationField S.localisedField b ≤
      ENNReal.ofReal (Q.K₃ * Q.ρ (K.B₃ * H.newDataConstant S.ε)
        ((2 * C.M₂ * C.R (n + 1) : ℕ) : ℝ)) := by
  rw [bondDeviation_comm, S.localisedField_eq hS, S.evaluationField_eq]
  exact hS.bondDeviation_fieldAverage_le (S.P_eMc_eq hS ▸ hQ) hB.usesMeanTransports
    (S.isLocalisedBackgroundSetting hS hO hB) hε (SupportField.restrict_extend _ _)
    fun z hz ↦ Label.isDeep_of_mem_stepBoundaryBonds S.P
      (S.P_eMc_le_eM₂ hB.numbers) hB.numbers.fifty_le_R hb hz

/-- **`V^{(n)}_𝖸 = V^{(n)}` on the layer `Γ_n` of the localised sequence off `Ω_{n+1}`** (Core,
`def:boundary-field`(i), `thm:minimiser`(ii), `lem:chain-transport`(iii)): in the setting of
`thm:minimiser` for the tests, for numbers `O` of `lem:old-tests` and under the hypotheses
`LocalisedBackgroundHyp`, at a bond of the layer `Γ_n` of the sequence localised to `𝖸` with both
ends in `𝖸` and no end in `Ω_{n+1}`, `V^{(n)}_𝖸(b) = M^n(U_𝖸)(b)` (`localisedField_eq`) is the
datum `M^n(Q^{s*}_n M^n(U_{n+1}))(b) = M^n(U_{n+1})(b) = V^{(n)}(b)` of the localised problem:
`U_𝖸` is the minimiser, its data being regular with `a^v_1` (`isRegularData_mixedData`), and has
its data as averages. -/
theorem localisedField_apply_eq_evaluationField (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsChoice hr hG eMc O) (hB : S.LocalisedBackgroundHyp O)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ((ℓ.step σ S.hLR).boundarySeq S.P n hk).layerBonds n hk.le)
    (h₁ : (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ S.hLR).boundaryRegion n)
    (h₂ : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ S.hLR).boundaryRegion n)
    (hbΩ : b ∉ C.stepBonds hk σ.region) :
    S.localisedField b.1 b.2 = S.evaluationField b.1 b.2 := by
  have hdata := mem_fieldsWithData_iff.1 ((hS.minimiserHyp (S.P_eMc_eq hS).ge _
    (hS.boundarySupport (ℓ.step σ S.hLR) le_rfl S.toCubeTestParams_eq)).axialMinimiser_mem H.𝔱
      le_rfl (S.isRegularData_mixedData hS hO hB)).2 n hk.le b hb h₁ h₂
  have hΩ : b ∉ C.bondsMeeting n hk.le ((ℓ.step σ S.hLR).Ω (n + 1)) := by
    rw [Label.step_Ω_succ]
    exact hbΩ
  rw [S.localisedField_eq hS, S.evaluationField_eq]
  refine hdata.trans ?_
  rw [mixedData_of_notMem hk.le hΩ, fieldAverage_straightExt_self]

end HistoryTests.BoundaryChangeStep

/-! ### The field `V^{(n)}_𝖸` off `Ω_{n+1}` -/

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {O : OldTestsConstants}

/-- **`V^{(n)}_𝖸 = V_n` at the bonds of the tests of the deviation with no end in `Ω_{n+1}`**
(Core, the proof of `prop:boundary-change`(iii)), at every step, in the setting of `thm:minimiser`
for the tests and for numbers `O` of `lem:old-tests`.  Such a bond has its ends in `□''^{∼2}`,
which lies within `(L + 4) M₂ R_{n+1} a_{n+1}` of `S_{n+1}`, hence in `Ω_n \ Ω_{n+1}`, in `W` and
away from the boundary of `𝖸` (`S_{n+1}` is a cube of `𝗋_{n+1}` from `Λ_{n+1}` and from the
complement of `Λ_n ∩ Ω₁^∼`): it is a bond of the layer `n` of the localised sequence and of the new
sequence.  The minimisers `U_𝖸` and `U_{n+1}` have their data as averages there
(`thm:minimiser`(ii)), and the data are `M^n(Q^{s*}_n M^n(U_{n+1}))(b) = V^{(n)}(b)` and `V_n(b)`
(`lem:chain-transport`(iii)).  `U_𝖸` is the minimiser, not the value `1` of `axialMinimiser`,
because its data are regular with `a^v_1` by the choice of `c₈`
(`BoundaryChangeStep.isRegularData_mixedData`, the consequence of `3 L² c₈ ≤ a_∘`). -/
theorem localisedFieldEqOfNotMem (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsChoice hr hG eMc O) : O.LocalisedFieldEqOfNotMem H K.eM₁ K.R₂ := by
  intro n ℓ hk σ S hB c hc b hb hbΩ
  have hx := fun x hx ↦ mem_inter.1
    (S.mem_boundaryRegion_inter_minimalDomain_of_mem_deviationBonds
      (S.P_eMc_le_eM₂ hB.numbers) hB.numbers.fifty_le_R hc hb hbΩ (x := x) hx)
  obtain ⟨h₁, h₁'⟩ := hx _ (mem_insert_self _ _)
  obtain ⟨h₂, -⟩ := hx _ (mem_insert_of_mem (mem_singleton_self _))
  -- the ends are in `𝖸 ⊆ W`, in `Ω_n` and not in `Ω_{n+1}`
  have hΩ : ∀ {x}, x ∈ (ℓ.step σ S.hLR).boundaryRegion n → x ∈ (ℓ.step σ S.hLR).Ω n :=
    fun hx ↦ (ℓ.step σ S.hLR).Λ_subset_Ω n (Label.boundaryRegion_subset _ n hx)
  rw [CubeSystem.mem_stepBonds, not_or] at hbΩ
  have hΩ' : (ℓ.step σ S.hLR).Ω (n + 1) = (C.r (n + 1) hk).unionSites σ.region :=
    Label.step_Ω_succ σ S.hLR
  rw [← hΩ'] at hbΩ
  have hlayer : b ∈ (ℓ.step σ S.hLR).toDomainSeq.layerBonds n hk.le :=
    (DomainSeq.mem_layerBonds _).2 ⟨Or.inl (hΩ h₁), hbΩ.1, hbΩ.2⟩
  have hlayer' : b ∈ ((ℓ.step σ S.hLR).boundarySeq S.P n hk).layerBonds n hk.le := by
    rw [DomainSeq.mem_layerBonds, Label.boundarySeq_Ω, Label.boundarySeq_Ω,
      minimalΩ_of_le n.le_succ]
    exact ⟨Or.inl (mem_inter.2 ⟨hΩ h₁, h₁'⟩), fun h ↦ hbΩ.1 (mem_inter.1 h).1,
      fun h ↦ hbΩ.2 (mem_inter.1 h).1⟩
  rw [S.localisedField_apply_eq_evaluationField hS hO hB hlayer' h₁ h₂
    (by rw [CubeSystem.mem_stepBonds, not_or, ← hΩ']; exact hbΩ)]
  exact hS.stepEvaluationField_apply_of_mem_layerBonds S.W (hS.newDataConstant_le_a₁v hO hB)
    hB.isRegularData hlayer (hB.boundaryRegion_subset h₁)
    (hB.boundaryRegion_subset h₂)

end HistoryTests.MinimiserSetting

/-! ### The bound at the steps -/

namespace MinimiserConstants.IsOldTestsChoice

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- **`lem:localised-background`(iii) at the bonds `𝖲`** (Core, the proof of
`prop:boundary-change`(i)): for numbers `O` of `lem:old-tests` for the numbers `K` and the block
size `M_c = L^{eMc}`, there are a constant `C₀` and a rate `0 < δ ≤ δ₂`, depending on `L`, `G`,
`K` and `M_c` only, such that `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ C₀ ε̂ e^{-δ M₂ R_{n+1}}` at the
bonds `b ∈ 𝖲` of every step of the tests of every cube system in the setting of `thm:minimiser`
(`HistoryTests.MinimiserSetting`).

The Core's proof: `lem:localised-background` with `Y = 𝖸` and the localised sequence
`{Ω_i ∩ Ω_i(𝖸)}_{i ≤ n+1}`, whose minimiser is `U_𝖸`
(`HistoryTests.BoundaryChangeStep.bondDeviation_evaluationField_localisedField_le`).  The data of
the new sequence are regular with `ε' = 2 L² (1 + κ_s) ε̂ ≤ 3 L² c₈` on `W ⊇ 𝖸`, so that
`4 B₃ ε' ≤ a^v_1` and `ε' ≤ a_∘` by the choice of `c₈` (`MinimiserConstants.IsC₈Choice`, whose
numbers `Q` of the lemma are taken here).  `eq:localised-background` with `d = 2 M₂ R_{n+1}` and
`ε' ≤ 3 L² ε̂` gives the bound with `C₀ = 4 K₃ C_c C_s B₃ · 3 L²` and the smaller of the rate of
the lemma and the rate `δ₂` of `lem:old-tests`
(`IsLocalisedBackgroundConstants.withδ₂`). -/
theorem exists_localisedFieldDeviationLe (hO : K.IsOldTestsChoice hr hG eMc O) :
    ∃ C₀ δ : ℝ, 0 ≤ C₀ ∧ 0 < δ ∧ δ ≤ O.δ₂ ∧
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.MinimiserSetting K hr hG eMc →
        O.LocalisedFieldDeviationLe H K.eM₁ K.R₂ C₀ δ := by
  obtain ⟨Q, hQ, hQc⟩ := hO.isC₈Choice.exists_three_mul_le_aCirc
  have hδ : 0 < min Q.δ₂ O.δ₂ := lt_min Q.δ₂_pos O.δ₂_pos
  have hCB : 0 ≤ 4 * Q.Cc * Q.Cs * K.B₃ := mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg K.B₃_nonneg
  refine ⟨Q.K₃ * (4 * Q.Cc * Q.Cs * K.B₃ * (3 * (L : ℝ) ^ 2)), min Q.δ₂ O.δ₂,
    mul_nonneg Q.K₃_nonneg (mul_nonneg hCB (by positivity)), hδ, min_le_right _ _,
    fun C H hS n ℓ hk σ S hB b hb ↦ ?_⟩
  have hL : (C.L : ℝ) = L := by exact_mod_cast hS.L_eq
  -- `ε' ≤ 3 L² ε̂` and `ε' ≤ 3 L² c₈ ≤ a_∘`
  have hε₀ : 0 ≤ S.ε := (hB.toOldTestsParams.pos hB.numbers).le
  have hε' : H.newDataConstant S.ε ≤ 3 * (L : ℝ) ^ 2 * S.ε := by
    have hκ := hB.numbers.κs_le
    have h0 : 0 ≤ (L : ℝ) ^ 2 * S.ε := by positivity
    rw [HistoryTests.newDataConstant, hL]
    nlinarith [mul_le_mul_of_nonneg_left hκ h0]
  have hεc : H.newDataConstant S.ε ≤ Q.aCirc := S.newDataConstant_le_of_three_mul_le hS.L_eq hB hQc
  refine (S.bondDeviation_evaluationField_localisedField_le hS hO hB
    (hQ.withδ₂ hδ (min_le_left _ _)) hεc hb).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : -(min Q.δ₂ O.δ₂ / 2 * ((2 * C.M₂ * C.R (n + 1) : ℕ) : ℝ)) =
      -(min Q.δ₂ O.δ₂ * C.M₂ * C.R (n + 1)) := by push_cast; ring
  rw [LocalisedBackgroundConstants.withδ₂_ρ, hexp]
  calc Q.K₃ * (4 * Q.Cc * Q.Cs * (K.B₃ * H.newDataConstant S.ε) *
        Real.exp (-(min Q.δ₂ O.δ₂ * C.M₂ * C.R (n + 1))))
      = Q.K₃ * (4 * Q.Cc * Q.Cs * K.B₃ * H.newDataConstant S.ε) *
        Real.exp (-(min Q.δ₂ O.δ₂ * C.M₂ * C.R (n + 1))) := by ring
    _ ≤ Q.K₃ * (4 * Q.Cc * Q.Cs * K.B₃ * (3 * (L : ℝ) ^ 2 * S.ε)) *
        Real.exp (-(min Q.δ₂ O.δ₂ * C.M₂ * C.R (n + 1))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε' hCB) Q.K₃_nonneg)
        (Real.exp_pos _).le
    _ = Q.K₃ * (4 * Q.Cc * Q.Cs * K.B₃ * (3 * (L : ℝ) ^ 2)) * S.ε *
        Real.exp (-(min Q.δ₂ O.δ₂ * C.M₂ * C.R (n + 1))) := by ring

end MinimiserConstants.IsOldTestsChoice

end WilsonLoop

end CoreLean

end
