module

public import CoreLean.WilsonLoop.Core.BoundaryChangeProp
public import CoreLean.WilsonLoop.Core.LocalisedBackgroundStep
public import CoreLean.WilsonLoop.Core.StepInnerOuter

/-!
# The numbers of the change of variables near the boundary — `prop:boundary-change`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:boundary-change`) gives numbers
`c_bc > 0` and `C₁₃` such that, at every step under the hypotheses of the proposition, (i) the
boundary field is small on `𝖲`, (ii) `Ψ_{n+1}` is a diffeomorphism of `𝒜'` onto `𝒜`, and (iii) the
tested quantities of the deviation at `Ψ_{n+1}(A')` and at `A'` are equal or both at most `2 ϑ_n`
(`Core/BoundaryChangeProp.lean`).  This file proves the existence of the numbers from the facts on
the background of `Core/LocalisedBackground.lean` (`lem:localised-background`,
`lem:boundary-covariance`(ii)), the diffeomorphism of `Core/BoundaryChangeDomain.lean` and
`lem:old-tests`(iii).

## Main definitions

* `CoreLean.WilsonLoop.BoundaryChangeConstants.ExpBoundaryFieldEq`: `eq:boundary-field` read through
  the exponential, `e^{i 𝐇^{(n)}(b)} V^{(n)}_𝖸(b) = V^{(n)}(b)` on `𝖲`, at the steps.

## Main statements

* `HistoryTests.BoundaryChangeStep.mem_boundaryBonds_of_mem_deviationBonds`: a bond of the tests
  of the deviation with an end in `Ω_{n+1}` is a bond of `𝖲` (`def:boundary-field`(ii)).
* `CubeSystem.cubeSupport_four_subset_unionSites_of_mem_deviationBonds`: a cube of `𝗌_{n+1}` whose
  bonds `(□''^{∼2})^*` meet `𝖳` has `□''^{∼4} ⊂ Ω_{n+1}` (`(L + 9) M₂ ≤ M`).
* `BoundaryChangeConstants.normBoundaryFieldLe_of_localisedFieldDeviationLe`: (i) and
  `eq:boundary-field` from the facts on the background.
* `HistoryTests.BoundaryChangeStep.stepField_apply_eq_fluctuatedField_of_notMem`: off `Ω_{n+1}`
  the field of `eq:step-field` is `e^{i g A'} V^{(n)}_𝖸` where `V^{(n)}_𝖸 = V_n`.
* `BoundaryChangeConstants.deviationEqOrLe_of_normBoundaryFieldLe`: (iii) from (i),
  `eq:boundary-field` and `lem:old-tests`(iii).
* `MinimiserConstants.IsOldTestsConstants.exists_normBoundaryFieldLe`,
  `MinimiserConstants.IsOldTestsConstants.exists_isBoundaryChangeConstants`: the numbers, for the
  steps in the setting of `thm:minimiser` for the tests (`HistoryTests.MinimiserSetting`).

## References

* Core, `prop:boundary-change` and its proof, `def:boundary-field`, `lem:localised-background`,
  `lem:old-tests`(iii), `lem:logarithm`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The geometry of the bonds of the tests -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k}

/-- **A cube of `𝗌_{n+1}` whose tests of the deviation share a bond with those of a cube of
`Ω^{∼-1}` has `□''^{∼4}` in `Ω`** (Core, the proof of `prop:boundary-change`(iii)), for
`(L + 9) M₂ ≤ M`: the bond has its ends within `a_n` of each other, in `□''^{∼2}` and in
`□'^{∼2}`, which lies within `2 M₂ R_{n+1} a_{n+1}` of the cube `P` of `𝗋_{n+1}` containing `□'`;
so `□''^{∼4}` lies within `(L + 8) M₂ R_{n+1} a_{n+1} + a_n ≤ M R_{n+1} a_{n+1}` of `P`, in the
cubes of `𝗋_{n+1}` touching `P`, which lie in `Ω` as `P` is a cube of `Ω^{∼-1}`. -/
theorem cubeSupport_four_subset_unionSites_of_mem_deviationBonds
    {Ω : Finset (C.r (n + 1) hk).Idx} (hM : (C.L + 9) * C.M₂ ≤ C.M) {c c' : (C.s (n + 1) hk).Idx}
    (hc' : c' ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (shrink 1 Ω))
    {b : Fin 4 × Site (C.cellNum n)} (hb' : b ∈ deviationBonds n hk c')
    (hb : b ∈ deviationBonds n hk c) :
    cubeSupport C (n + 1) hk c 4 ⊆ (C.r (n + 1) hk).unionSites Ω := by
  set P := parent (C.s (n + 1) hk) (C.r (n + 1) hk) c'
  have hms := C.m_side_dvd_s hk
  have hsr := C.s_side_dvd_r hk
  -- the ends of `b`, in `□''^{∼2}` and in `□'^{∼2} ⊆ P^{∼2}`
  have hend : ∀ {c₀ : (C.s (n + 1) hk).Idx}, b ∈ deviationBonds n hk c₀ →
      ∃ x ∈ cubeSupport C (n + 1) hk c₀ 2, Blocks.dinf x ((C.cells n hk.le).centre b.2) ≤
        C.L ^ n := by
    intro c₀ hb₀
    obtain ⟨x, hx, hxb⟩ := mem_siteNbhd.1 (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting
      (Scales.stepStarBonds_subset n hk _ hb₀) (Sym2.mem_mk_left _ _))
    exact ⟨x, hx, by rwa [Blocks.dinf_comm]⟩
  obtain ⟨x, hx, hxb⟩ := hend hb
  obtain ⟨x', hx', hx'b⟩ := hend hb'
  have hrefine : refine (C.m (n + 1) hk) (C.s (n + 1) hk) {c'} ⊆
      refine (C.m (n + 1) hk) (C.r (n + 1) hk) {P} := fun d hd ↦ by
    rw [mem_refine, mem_singleton] at hd ⊢
    rw [← cubeOf_centre_eq_parent (hms.trans hsr), ← parent_cubeOf hsr,
      cubeOf_centre_eq_parent hms, hd]
  have hx'P : Blocks.dinf x' ((C.r (n + 1) hk).centre P) ≤
      ((C.r (n + 1) hk).side - 1) / 2 + 2 * (C.m (n + 1) hk).side := by
    have := unionSites_mono (enlargeIter_mono hrefine 2) hx'
    rwa [unionSites_enlargeIter_refine (hms.trans hsr), singleton_biUnion, mem_siteBox] at this
  have hx := CubeSystem.mem_cubeSupport_iff.1 hx
  have hLn : 2 * C.L ^ n ≤ (C.m (n + 1) hk).side := by
    rw [C.m_side]
    calc 2 * C.L ^ n ≤ C.L * C.L ^ n := Nat.mul_le_mul_right _ (by linarith [C.three_le_L])
      _ = C.L ^ (n + 1) := (pow_succ' _ _).symm
      _ ≤ C.M₂ * C.R (n + 1) * C.L ^ (n + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  have hside : (C.s (n + 1) hk).side + 9 * (C.m (n + 1) hk).side ≤ (C.r (n + 1) hk).side := by
    rw [C.s_side, C.m_side, C.r_side]
    calc C.L * C.M₂ * C.R (n + 1) * C.L ^ (n + 1) + 9 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1))
        = (C.L + 9) * C.M₂ * (C.R (n + 1) * C.L ^ (n + 1)) := by ring
      _ ≤ C.M * (C.R (n + 1) * C.L ^ (n + 1)) := Nat.mul_le_mul_right _ hM
      _ = C.M * C.R (n + 1) * C.L ^ (n + 1) := by ring
  -- the centre of `□''` is within `D` of that of `P`, and `□''^{∼4}` lies in the cubes touching `P`
  have h1 := Blocks.dinf_triangle ((C.s (n + 1) hk).centre c) x ((C.r (n + 1) hk).centre P)
  have h2 := Blocks.dinf_triangle x ((C.cells n hk.le).centre b.2) ((C.r (n + 1) hk).centre P)
  have h3 := Blocks.dinf_triangle ((C.cells n hk.le).centre b.2) x' ((C.r (n + 1) hk).centre P)
  rw [Blocks.dinf_comm _ x] at h1
  rw [Blocks.dinf_comm _ x'] at h3
  refine (C.cubeSupport_subset_unionSites_enlarge_of_dinf_le c P (le_refl _) ?_).trans
    (unionSites_mono fun Q hQ ↦ (mem_shrink.1 (mem_refine.1 hc')) Q ?_)
  · have : ((C.s (n + 1) hk).side - 1) / 2 ≤ (C.s (n + 1) hk).side / 2 :=
      Nat.div_le_div_right (Nat.sub_le _ _)
    omega
  · obtain ⟨d, hd, hdQ⟩ := mem_enlarge.1 hQ
    rwa [mem_singleton.1 hd] at hdQ

end CubeSystem

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}

namespace BoundaryChangeStep

variable {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ)

omit [CompactSpace G.carrier] in
/-- **A bond of the tests of the deviation with an end in `Ω_{n+1}` is a bond of `𝖲`** (Core,
`def:boundary-field`(ii)): a bond of `(□''^{∼2})^*`, for a cube `□''` of `𝗌_{n+1}` in `S_{n+1}`,
with an end in `Ω_{n+1}` is not the central bond of a bond of `𝖼(Ω_{n+1})`
(`Scales.mem_stepStarBonds_of_mem_bondsMeeting`), so it lies in `𝖻^*(Ω_{n+1})`, and it has an end
in `□''^{∼2} ⊂ S^{∼2}_{n+1}`. -/
theorem mem_boundaryBonds_of_mem_deviationBonds {c : (C.s (n + 1) hk).Idx} (hc : c ∈ S.testCubes)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c)
    (hbΩ : b ∈ C.stepBonds hk σ.region) : b ∈ S.boundaryBonds := by
  change C.fineBond n hk.le b ∈ (ℓ.step σ S.hLR).boundaryBonds (n + 1)
  rw [Label.boundaryBonds_of_one_le _ (Nat.le_add_left 1 n) hk, Scales.starBonds_succ,
    Label.step_Ω_succ]
  refine ⟨Set.mem_image_of_mem _ (Scales.mem_stepStarBonds_of_mem_bondsMeeting
    (isUnion_cubeSupport C (n + 1) hk c 2) hb hbΩ), Set.mem_image_of_mem _ ?_⟩
  refine Scales.bondsMeeting_mono ?_ (Scales.stepStarBonds_subset n hk _ hb)
  have hc' : c ∈ (C.s (n + 1) hk).inner σ.newS := hc
  exact (ℓ.step σ S.hLR).cubeSupport_subset_enlargedS ((ℓ.step_S_succ σ S.hLR).symm ▸ hc')

/-- **The field of `eq:step-field` off `Ω_{n+1}`** (Core, the proof of `prop:boundary-change`(iii)),
at a bond `b` with no end in `Ω_{n+1}` where `V^{(n)}_𝖸(b) = V_n(b)`: a field `V'` of
`eq:step-field` at a fluctuation `A` and the field `e^{i g A'} V^{(n)}_𝖸` agree at `b`, for every
fluctuation `A'`, which vanishes there (`fluct_of_notMem`), as `V'(b) = V_n(b)`. -/
theorem stepField_apply_eq_fluctuatedField_of_notMem {A A' : S.unitBonds → LieSpace S.P.hG}
    {V' : GField G (C.cellNum n)} (hV' : S.IsStepField (S.fluct A) V')
    {b : Fin 4 × Site (C.cellNum n)} (hbΩ : b ∉ C.stepBonds hk σ.region)
    (hY : S.localisedField b.1 b.2 = S.Vn b.1 b.2) :
    V' b.1 b.2 = fluctuatedField S.g (S.fluct A') S.localisedField b.1 b.2 := by
  have ht : C.unitBond n hk b ∉ S.unitBonds := fun h ↦
    hbΩ (Scales.stepStarBonds_subset n hk _ (Scales.mem_unitStarBonds.1 h))
  rw [hV'.apply_of_notMem b hbΩ, fluctuatedField_apply, S.fluct_of_notMem A' ht, smul_zero,
    expChart_zero, one_mul, hY]

end BoundaryChangeStep

end HistoryTests

/-! ### The boundary field from the background -/

namespace BoundaryChangeConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

variable (B : BoundaryChangeConstants) (O : OldTestsConstants) (H : HistoryTests C G) (eM₁ R₂ : ℕ)

/-- **`eq:boundary-field` through the exponential** at the numbers `B`, `O` (Core,
`def:boundary-field`(ii), the proof of `prop:boundary-change`(iii)): at every step under the
hypotheses of the proposition, `e^{i 𝐇^{(n)}(b)} V^{(n)}_𝖸(b) = V^{(n)}(b)` at the bonds `b ∈ 𝖲`. -/
def ExpBoundaryFieldEq : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄
    (S : H.BoundaryChangeStep eM₁ R₂ σ), S.Hyp B O → ∀ b ∈ S.boundaryBonds,
    expChart (S.boundaryField b) * S.localisedField b.1 b.2 = S.evaluationField b.1 b.2

variable {B O H eM₁ R₂}

/-- **`prop:boundary-change`(i) and `eq:boundary-field` from the background** (Core, the proof of
(i)), for `C₁₃ ≥ (π/2) C₀` and `C₁₃ r_G ≥ C₀`: if the transports of the background are trivial and
`‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ C₀ ε̂ e^{-δ₂ M₂ R_{n+1}}` on `𝖲`, then for `C₁₃ ≥ (π/2) C₀` and
`C₁₃ r_G ≥ C₀` the deviation is within `r_G` of `1` (by `C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}} ≤ 1/32`),
`‖𝐇^{(n)}(b)‖ ≤ (π/2) ‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}`
(`lem:logarithm`(ii), (iii)), and `e^{i 𝐇^{(n)}(b)} V^{(n)}_𝖸(b) = V^{(n)}(b)`. -/
theorem normBoundaryFieldLe_of_localisedFieldDeviationLe
    (hτ : O.BackgroundTransportsTrivial H eM₁ R₂) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hd : O.LocalisedFieldDeviationLe H eM₁ R₂ C₀ O.δ₂) (hC : Real.pi / 2 * C₀ ≤ B.C₁₃)
    (hCr : C₀ ≤ B.C₁₃ * H.cubeTest.r) :
    B.NormBoundaryFieldLe O H eM₁ R₂ ∧ B.ExpBoundaryFieldEq O H eM₁ R₂ := by
  have hdev : ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄
      (S : H.BoundaryChangeStep eM₁ R₂ σ), S.Hyp B O → ∀ b ∈ S.boundaryBonds,
      ‖(((S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖
        ≤ C₀ * S.ε * Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1))) ∧
      C₀ * S.ε * Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1))) ≤ S.P.r := by
    intro n ℓ hk σ S hS b hb
    have he := (Real.exp_pos (-(O.δ₂ * C.M₂ * C.R (n + 1)))).le
    refine ⟨(bondDeviation_le_ofReal_iff (mul_nonneg (mul_nonneg hC₀ hS.ε_pos.le) he)).1
      (hd S hS.toLocalisedBackgroundHyp b hb), ?_⟩
    have h32 := hS.fieldBound_le
    have hr := S.P.hr.pos
    rw [S.P_r_eq_cubeTest_r] at hr ⊢
    calc C₀ * S.ε * Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)))
        ≤ B.C₁₃ * H.cubeTest.r * S.ε * Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCr hS.ε_pos.le) he
      _ = H.cubeTest.r * B.fieldBound O C (n + 1) S.ε := by rw [fieldBound]; ring
      _ ≤ H.cubeTest.r := mul_le_of_le_one_right hr.le (by linarith)
  refine ⟨fun n ℓ hk σ S hS b hb ↦ ?_, fun n ℓ hk σ S hS b hb ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hdev S hS b hb
    have he := (Real.exp_pos (-(O.δ₂ * C.M₂ * C.R (n + 1)))).le
    calc ‖val (S.boundaryField b)‖
        ≤ Real.pi / 2 * ‖(((S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ :
            G.carrier) : GLN) : Mat) - 1‖ :=
          S.norm_val_boundaryField_le (hτ S hS.toLocalisedBackgroundHyp _)
            (hτ S hS.toLocalisedBackgroundHyp _) hb (h1.trans h2)
      _ ≤ Real.pi / 2 * (C₀ * S.ε * Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)))) :=
          mul_le_mul_of_nonneg_left h1 Real.pi_div_two_pos.le
      _ = Real.pi / 2 * C₀ * S.ε * Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1))) := by ring
      _ ≤ B.fieldBound O C (n + 1) S.ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hS.ε_pos.le) he
  · obtain ⟨h1, h2⟩ := hdev S hS b hb
    exact S.expChart_boundaryField_mul (hτ S hS.toLocalisedBackgroundHyp _)
            (hτ S hS.toLocalisedBackgroundHyp _) hb (h1.trans h2)

end BoundaryChangeConstants

/-! ### The tests of the deviation -/

namespace BoundaryChangeConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ}

/-- **`prop:boundary-change`(iii), the tests of the deviation, from (i)** (Core): if the
conclusion of `lem:old-tests` holds at `O`, the bound (i) and `eq:boundary-field` at `B`, `O`, and
`V^{(n)}_𝖸 = V_n` at the bonds of the tests of the deviation with no end in `Ω_{n+1}`, then the
tested quantities of the deviation are equal or both at most `2 ϑ_n`.

The Core's proof, at a bond `b` of `(□''^{∼2})^*` for a cube `□''` of `𝗌_{n+1}` in `S_{n+1}`,
with `h = C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}`, `24 h ≤ ϑ_n`:
* if `b` has no end in `Ω_{n+1}`, the fluctuation `A'(b)` is `0` (`Scales.fluctOnBonds`), and
  `V'(b) = V_n(b) = V^{(n)}_𝖸(b)` (`stepField_apply_eq_fluctuatedField_of_notMem`);
* otherwise `b ∈ 𝖲` (`mem_boundaryBonds_of_mem_deviationBonds`); if `ω_b(A'(b)) = 1`,
  `e^{i g A(b)} = e^{i g A'(b)} e^{-i 𝐇(b)}` and `e^{-i 𝐇(b)} V^{(n)}(b) = V^{(n)}_𝖸(b)`
  (`eq:boundary-field`), so that `V'(b) = e^{i g A'(b)} V^{(n)}_𝖸(b)`
  (`boundaryChange_apply_expChart_eq_or`);
* if `ω_b(A'(b)) < 1`, `b ∈ 𝖳` and `g ‖A'(b)‖ < (5/3) ϑ_n`; `□''^{∼4} ⊂ Ω_{n+1}` by
  `(L + 9) M₂ ≤ M` (`CubeSystem.cubeSupport_four_subset_unionSites_of_mem_deviationBonds`), so
  that `lem:old-tests`(iii) and `12 C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n` give
  `‖V^{(n)}(b) V^{(n)}_{□''}(b)⁻¹ - 1‖ ≤ ϑ_n/12`, and `‖e^{iX} - 1‖ ≤ ‖X‖`
  (`GaugeGroup.LieSpace.norm_expChart_sub_one_le`) with `g ‖A(b) - A'(b)‖ ≤ 5h` and
  `‖𝐇(b)‖ ≤ h` bounds the two quantities by `(5/3 + 5/24 + 1/12) ϑ_n` and
  `(5/3 + 1/24 + 1/12) ϑ_n`, both below `2 ϑ_n`. -/
theorem deviationEqOrLe_of_normBoundaryFieldLe (hO : O.Holds H eM₁ R₂ B₃)
    (hB : B.NormBoundaryFieldLe O H eM₁ R₂) (hE : B.ExpBoundaryFieldEq O H eM₁ R₂)
    (hY : O.LocalisedFieldEqOfNotMem H eM₁ R₂) : B.DeviationEqOrLe O H eM₁ R₂ := by
  intro n ℓ hk σ S hS A' hA' V' hV' c hc b hb
  by_cases hbΩ : b ∈ C.stepBonds hk σ.region
  swap
  · -- no end in `Ω_{n+1}`: `A'(b) = 0` and `V'(b) = V_n(b) = V^{(n)}_𝖸(b)`
    exact Or.inl (bondDeviation_congr (S.stepField_apply_eq_fluctuatedField_of_notMem hV' hbΩ
      (hY S hS.toLocalisedBackgroundHyp c hc b hb hbΩ)) rfl)
  have hbS := S.mem_boundaryBonds_of_mem_deviationBonds hc hb hbΩ
  have ht := Label.unitBond_mem_stepUnitBonds ℓ σ S.hLR hbS
  have hX := S.mul_norm_fluct_le hA' b
  have hψ := S.fluct_change_apply A' ht
  have hV'b : V' b.1 b.2 = expChart (S.g • boundaryChange S.g (H.ϑ n).toReal S.boundaryBonds
      ↑(C.fluctTestBonds hk σ.region) S.boundaryField (S.fluct A') b) *
        S.evaluationField b.1 b.2 := hψ ▸ hV'.apply_of_mem b hbS
  have hEb : expChart (S.boundaryField b) * S.localisedField b.1 b.2 = S.evaluationField b.1 b.2 :=
    hE S hS b hbS
  rcases boundaryChange_apply_expChart_eq_or hS.g_pos hS.toReal_ϑ_pos hbS hX (hB S hS b hbS)
    hS.fieldBound_le with hw | ⟨hT, hXϑ, hmove⟩
  · -- `ω_b = 1`: `V'(b) = e^{i g A'(b)} e^{-i 𝐇(b)} V^{(n)}(b) = e^{i g A'(b)} V^{(n)}_𝖸(b)`
    refine Or.inl (bondDeviation_congr ?_ rfl)
    rw [hV'b, hw, ← hEb, mul_assoc, inv_mul_cancel_left]
    rfl
  -- `ω_b < 1`: both quantities are at most `2 ϑ_n`
  right
  obtain ⟨c', hc', hbc'⟩ := mem_biUnion.1 hT
  have hc4 := C.cubeSupport_four_subset_unionSites_of_mem_deviationBonds hS.M_le hc' hbc' hb
  have htail : O.tailBound C (n + 1) * S.ε ≤ (H.ϑ n).toReal / 12 := by
    have := (ENNReal.ofReal_le_iff_le_toReal hS.ϑ_ne_top).1 hS.twelve_mul_tailBound_le
    linarith
  have href : bondDeviation S.evaluationField (S.referenceField c) b ≤
      ENNReal.ofReal ((H.ϑ n).toReal / 12) :=
    (hO.bondDeviation_cubeReferenceField_le n hk ℓ σ S.hLR S.Vn S.V S.heM₁ S.W S.ε hS.numbers
      hS.plaquetteTestProduct_ne_zero hS.toOldTestsNewRegular c hc4 b hb).trans
      (ENNReal.ofReal_le_ofReal htail)
  have hϑ0 := hS.toReal_ϑ_pos
  have key : ∀ {V₁ : GField G (C.cellNum n)} {a : ℝ}, 0 ≤ a →
      a + (H.ϑ n).toReal / 12 ≤ 2 * (H.ϑ n).toReal →
      bondDeviation V₁ S.evaluationField b ≤ ENNReal.ofReal a →
      bondDeviation V₁ (S.referenceField c) b ≤ 2 * H.ϑ n := fun {V₁ a} ha hle h ↦
    calc bondDeviation V₁ (S.referenceField c) b
        ≤ bondDeviation V₁ S.evaluationField b +
            bondDeviation S.evaluationField (S.referenceField c) b :=
          bondDeviation_le_add _ _ _ _
      _ ≤ ENNReal.ofReal a + ENNReal.ofReal ((H.ϑ n).toReal / 12) := add_le_add h href
      _ = ENNReal.ofReal (a + (H.ϑ n).toReal / 12) :=
          (ENNReal.ofReal_add ha (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * (H.ϑ n).toReal) := ENNReal.ofReal_le_ofReal hle
      _ = 2 * H.ϑ n := by
          rw [ENNReal.ofReal_mul zero_le_two, hS.ofReal_toReal_ϑ, ENNReal.ofReal_ofNat]
  have hη := hS.twentyFour_mul_fieldBound_le
  have hH := hB S hS b hbS
  have hH0 := norm_nonneg (val (S.boundaryField b))
  have hX0 := mul_nonneg hS.g_pos.le (norm_nonneg (val (S.fluct A' b)))
  constructor
  · -- `V'(b) = e^{i g A(b)} V^{(n)}(b)` with `g ‖A(b)‖ ≤ g ‖A'(b)‖ + 5 h`
    set ψ := boundaryChange S.g (H.ϑ n).toReal S.boundaryBonds ↑(C.fluctTestBonds hk σ.region)
      S.boundaryField (S.fluct A') b
    have hψ' := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' (val ψ) (val (S.fluct A' b)))
      hS.g_pos.le
    rw [mul_add] at hψ'
    refine key (a := S.g * ‖val ψ‖) (mul_nonneg hS.g_pos.le (norm_nonneg _)) (by linarith)
      ((bondDeviation_le_of_apply_eq_expChart_mul hV'b).trans_eq (by rw [abs_of_pos hS.g_pos]))
  · -- `e^{i g A'(b)} V^{(n)}_𝖸(b)`, with `V^{(n)}_𝖸(b) = e^{-i 𝐇(b)} V^{(n)}(b)`
    have h1 := bondDeviation_fluctuatedField_le S.g (S.fluct A') S.localisedField b
    have h2 : bondDeviation S.localisedField S.evaluationField b ≤
        ENNReal.ofReal (|(-1 : ℝ)| * ‖val (S.boundaryField b)‖) :=
      bondDeviation_le_of_apply_eq_expChart_mul
        (by rw [neg_one_smul, expChart_neg, ← hEb, inv_mul_cancel_left])
    rw [abs_of_pos hS.g_pos] at h1
    rw [abs_neg, abs_one, one_mul] at h2
    refine key (add_nonneg hX0 hH0) (by linarith)
      ((bondDeviation_le_add _ S.localisedField _ _).trans
        ((add_le_add h1 h2).trans_eq (ENNReal.ofReal_add hX0 hH0).symm))

end BoundaryChangeConstants

/-! ### The existence of the numbers -/

namespace MinimiserConstants.IsOldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- **`prop:boundary-change`(i) and `eq:boundary-field`** (Core): for numbers `O` of
`lem:old-tests` for the numbers `K` of `thm:minimiser` and the block size `M_c = L^{eMc}`, there
are a number `C₀` and a rate `0 < δ ≤ δ₂` such that the bound (i) and
`e^{i 𝐇^{(n)}(b)} V^{(n)}_𝖸(b) = V^{(n)}(b)` on `𝖲` hold for all numbers `B` with `C₁₃ ≥ C₀`, at
the numbers `O` with the rate `δ`, in the setting of `thm:minimiser` for the tests
(`HistoryTests.MinimiserSetting`).  `C₀` depends on `L`, `G`, `K` and `M_c` only.  The setting
includes that `thm:minimiser` holds at `K`: the facts on the background (its axial gauge and
`lem:localised-background`) are consequences of that theorem.

The Core's proof: `lem:localised-background` bounds `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖` on `𝖲`
(`MinimiserConstants.IsOldTestsConstants.exists_localisedFieldDeviationLe`), the transports of
the background are trivial (`lem:boundary-covariance`(ii),
`HistoryTests.MinimiserSetting.backgroundTransportsTrivial`), and
`‖(1/i) log X‖ ≤ (π/2) ‖X - 1‖` (`lem:logarithm`(ii), (iii)) gives (i)
(`BoundaryChangeConstants.normBoundaryFieldLe_of_localisedFieldDeviationLe`).  The rate of
`lem:localised-background` need not be the rate `δ₂` of `lem:old-tests` (ledger #513). -/
theorem exists_normBoundaryFieldLe (hO : K.IsOldTestsConstants hr hG eMc O) :
    ∃ C₀ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ O.δ₂ ∧ ∀ B : BoundaryChangeConstants, C₀ ≤ B.C₁₃ →
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.MinimiserSetting K hr hG eMc →
        B.NormBoundaryFieldLe (O.withδ₂ δ hδ) H K.eM₁ K.R₂ ∧
          B.ExpBoundaryFieldEq (O.withδ₂ δ hδ) H K.eM₁ K.R₂ := by
  obtain ⟨C₀, δ, hC₀, hδ, hle, hd⟩ := hO.exists_localisedFieldDeviationLe
  refine ⟨max (Real.pi / 2 * C₀) (C₀ / r), δ, hδ, hle, fun B hB C H hS ↦ ?_⟩
  refine BoundaryChangeConstants.normBoundaryFieldLe_of_localisedFieldDeviationLe
    ((hS.backgroundTransportsTrivial hO).mono (OldTestsConstants.withδ₂_le hle)) hC₀
    ((hd C H hS).mono (OldTestsConstants.withδ₂_le hle)) ((le_max_left _ _).trans hB) ?_
  rw [hS.r_eq, ← div_le_iff₀ hr.pos]
  exact (le_max_right _ _).trans hB

/-- **`prop:boundary-change`** (Core): for numbers `O` of `lem:old-tests` for the numbers `K` of
`thm:minimiser` and the block size `M_c = L^{eMc}`, there are a rate `0 < δ ≤ δ₂` and numbers
`c_bc > 0`, `C₁₃` of the proposition at the numbers `O` with the rate `δ`
(`MinimiserConstants.IsBoundaryChangeConstants`): `c_bc = 1/64` and `C₁₃` the largest of the
constant of (i) (`exists_normBoundaryFieldLe`), the constant of (ii)
(`exists_isDiffeomorphOn_boundaryChange`) and `24`; (iii) is
`BoundaryChangeConstants.deviationEqOrLe_of_normBoundaryFieldLe`.  The numbers depend on `G`,
`r_G`, `L`, `K` and `M_c` only.  The proposition is stated in the setting of `thm:minimiser`
(`HistoryTests.MinimiserSetting`), which includes that the theorem holds at `K`: the facts on the
background of (i) and (iii) use its conclusion. -/
theorem exists_isBoundaryChangeConstants (hO : K.IsOldTestsConstants hr hG eMc O) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ O.δ₂ ∧
      ∃ B : BoundaryChangeConstants, K.IsBoundaryChangeConstants hr hG eMc (O.withδ₂ δ hδ) B := by
  obtain ⟨C₀, δ, hδ, hle, hC₀⟩ := hO.exists_normBoundaryFieldLe
  obtain ⟨K', -, hK'⟩ := exists_isDiffeomorphOn_boundaryChange.{0}
  let B : BoundaryChangeConstants := ⟨1 / 64, max C₀ (max K' 24), by norm_num, le_rfl,
    (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨δ, hδ, hle, B, fun C H hS ↦ ?_⟩
  obtain ⟨hi, hE⟩ := hC₀ B (le_max_left _ _) C H hS
  -- (iii) at a step, where the rule of the tests is `m`
  refine ⟨hi, fun n _ _ _ S hS' ↦ ?_, fun _ _ _ _ S hS' ↦
    BoundaryChangeConstants.deviationEqOrLe_of_normBoundaryFieldLe
      ((hS.holds hO hS'.usesMeanTransports.usesAxialOrMeanTransports).mono
        (OldTestsConstants.withδ₂_le hle)) hi hE
      ((hS.localisedFieldEqOfNotMem hO).mono (OldTestsConstants.withδ₂_le hle)) S hS'⟩
  -- (ii) from (i) and `exists_isDiffeomorphOn_boundaryChange`
  have hη := B.fieldBound_nonneg (O.withδ₂ δ hδ) C (n + 1) hS'.ε_pos.le
  refine hK' hS'.g_pos hS'.toReal_ϑ_pos hS'.toReal_ϑ_le (fun t ht ↦ hi S hS' _ ht) ?_
  exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hη).trans
    hS'.C₁₃_mul_fieldBound_le_toReal

end MinimiserConstants.IsOldTestsConstants

end WilsonLoop

end CoreLean
