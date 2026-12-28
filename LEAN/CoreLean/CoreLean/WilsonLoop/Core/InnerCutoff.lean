module

public import CoreLean.WilsonLoop.Core.StepOuterFactors

@[expose] public section

/-!
# The cut-offs of the inner fluctuation

The last part of `lem:inner-mean` (Core, `BALABAN_CORE.tex`), and the step "The cut-offs" in the proof of `prop:inner-background`.

* `CubeSystem.mem_bondsAtBoundary_of_mem_deviationBonds`: a bond of the set `(□''^{∼2})^*` of a cube `□''` of `𝗌_{n+1}` in `Λ` which lies in
  `𝖻^*(Ω_{n+1})` and not in `𝖻^*(Λ)` lies in `𝖻^∂(Λ)`.
* `CubeSystem.fluctPassProduct_inner_eq`: if the outer field is below the threshold at the bonds of `𝖻^∂(Λ)`, then `χ^{(n)}(Λ)` at `A^{in} + A^{out}` is
  the product over the inner bonds of the characteristic functions of `{g‖A^{in}(b)‖ < t}`.
* `CubeSystem.fluctuationTest_lt_of_mean`, `CubeSystem.le_fluctuationTest_of_mean`: a factor of `χ^{(n)}(Λ)` equals one if `g‖A^{in} + a‖ < ¾ϑ` at
  the inner bonds of its set, and vanishes if `g‖A^{in} + a‖ ≥ 5/4 ϑ` at one of them, for `g‖a‖ ≤ ¼ϑ`.
-/

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

namespace CubeSystem

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {hk : n < C.k} {Ω Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The bonds of the tests of `Λ` which are not inner bonds lie in `𝖻^∂(Λ)`** (`lem:inner-mean`). -/
theorem mem_bondsAtBoundary_of_mem_deviationBonds {c : (C.s (n + 1) hk).Idx} (hc : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c)
    (hΩ : b ∈ C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω))
    (hΛ : b ∉ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites Λ)) : b ∈ C.bondsAtBoundary hk Ω Λ :=
  mem_bondsAtBoundary.2 ⟨hΩ, C.bondsMeeting_mono ((cubeSupport_two_subset_unionSites_enlarge C (n + 1) hk c).trans
    (unionSites_mono (enlarge_mono (singleton_subset_iff.2 (mem_refine.1 hc))))) (C.stepStarBonds_subset _ _ _ hb), hΛ⟩

variable {G : GaugeGroup N} {hG : G.LieInput}
  (Ain : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) → LieSpace hG)
  (Aout : C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) → LieSpace hG) {g : ℝ} {t : ℝ≥0∞}

/-- At an inner bond the magnitude of `A^{in} + A^{out}` is that of `A^{in}`. -/
theorem fluctMagnitude_innerOuterFluct_of_mem {b : Fin 4 × Site (C.cellNum n)}
    (hb : C.unitBond n hk b ∈ C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ)) :
    fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout)) b = fluctMagnitude g Ain ⟨_, hb⟩ := by
  unfold fluctMagnitude Scales.fluctOnBonds
  rw [dite_eq_left (C.unitStarBondsIn_subset n hk _ _ hb)]
  exact congrArg (fun X => ENNReal.ofReal (g * ‖LieSpace.val X‖)) (Scales.innerOuterFluct_apply_of_mem_in Ain Aout hb)

/-- **A test of a cube of `Λ` reads the inner bonds only**, if the outer field is below the threshold at the bonds of `𝖻^∂(Λ)`. -/
theorem fluctuationTest_inner_lt_iff (ht : 0 < t) (hout : ∀ b ∈ C.bondsAtBoundary hk Ω Λ, fluctMagnitude g (C.fluctOnBonds n hk _ Aout) b < t)
    {c : (C.s (n + 1) hk).Idx} (hc : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) :
    fluctuationTest hk (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout))) c < t ↔
      ∀ b ∈ deviationBonds n hk c, ∀ hb : C.unitBond n hk b ∈
        C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ), fluctMagnitude g Ain ⟨_, hb⟩ < t := by
  rw [fluctuationTest_lt_iff ht]
  refine forall₂_congr fun b hbc => ⟨fun h hb => ?_, fun h => ?_⟩
  · rwa [fluctMagnitude_innerOuterFluct_of_mem Ain Aout hb] at h
  · by_cases hb : C.unitBond n hk b ∈ C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ)
    · rw [fluctMagnitude_innerOuterFluct_of_mem Ain Aout hb]; exact h hb
    · have e : fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout)) b =
          fluctMagnitude g (C.fluctOnBonds n hk _ Aout) b := by
        by_contra hne
        exact hb (Scales.unitBond_mem_unitStarBondsIn_of_fluctMagnitude_ne Ain Aout (Ne.symm hne))
      rw [e]
      by_cases hΩ : b ∈ C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)
      · exact hout b (mem_bondsAtBoundary_of_mem_deviationBonds hc hbc hΩ fun hΛ => hb (Scales.mem_unitStarBondsIn.2 ⟨hΩ, hΛ⟩))
      · unfold fluctMagnitude
        rw [Scales.fluctOnBonds_of_notMem _ fun h' => hΩ (Scales.mem_unitStarBondsOut.1 h').1]
        simpa using ht

/-- **The cut-offs at `A^{in} + A^{out}`** (the proof of `prop:inner-background`): `χ^{(n)}(Λ)` is the product over the inner bonds of the
characteristic functions of `{g‖A^{in}(b)‖ < t}`. -/
theorem fluctPassProduct_inner_eq (ht : 0 < t) (hout : ∀ b ∈ C.bondsAtBoundary hk Ω Λ, fluctMagnitude g (C.fluctOnBonds n hk _ Aout) b < t) :
    fluctPassProduct hk t (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) = ∏ b, if fluctMagnitude g Ain b < t then (1 : ℝ) else 0 := by
  have key : (∀ c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ, fluctuationTest hk (fluctMagnitude g
      (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout))) c < t) ↔ ∀ b ∈ univ, fluctMagnitude g Ain b < t := by
    refine ⟨fun h b _ => ?_, fun h c hc => ?_⟩
    · obtain ⟨b', hb'⟩ : ∃ b', C.unitBond n hk b' = b.1 := (C.unitBond n hk).surjective b.1
      have hin : C.unitBond n hk b' ∈ C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) := hb' ▸ b.2
      obtain ⟨c, hc, hbc⟩ := exists_mem_refine_mem_deviationBonds (Scales.mem_unitStarBondsIn.1 hin).1 (Scales.mem_unitStarBondsIn.1 hin).2
      have h1 := (fluctuationTest_inner_lt_iff Ain Aout ht hout hc).1 (h c hc) b' hbc hin
      rwa [show (⟨_, hin⟩ : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ)) = b from Subtype.ext hb'] at h1
    · exact (fluctuationTest_inner_lt_iff Ain Aout ht hout hc).2 fun b _ hb => h _ (mem_univ _)
  unfold fluctPassProduct sharpProduct
  rw [prod_boole, prod_boole]
  by_cases h : ∀ b ∈ univ, fluctMagnitude g Ain b < t
  · rw [ite_eq_left (key.2 h), ite_eq_left h]
  · rw [ite_eq_right fun h' => h (key.1 h'), ite_eq_right h]

section Mean

variable (a : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) → LieSpace hG) {ϑ : ℝ}
  (hg : 0 ≤ g) (hϑ : 0 < ϑ) (ha : ∀ b, g * ‖LieSpace.val (a b)‖ ≤ 1 / 4 * ϑ)
  (hout : ∀ b ∈ C.bondsAtBoundary hk Ω Λ, fluctMagnitude g (C.fluctOnBonds n hk _ Aout) b < ENNReal.ofReal ϑ)
  {c : (C.s (n + 1) hk).Idx} (hc : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ)

include hg hϑ ha hout hc

/-- **A factor of `χ^{(n)}(Λ)` equals one** if `g‖A^{in}(b) + a(b)‖ < ¾ϑ` at the inner bonds of its set (`lem:inner-mean`). -/
theorem fluctuationTest_lt_of_mean (h : ∀ b ∈ deviationBonds n hk c, ∀ hb : C.unitBond n hk b ∈
      C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ),
      g * ‖LieSpace.val (Ain ⟨_, hb⟩) + LieSpace.val (a ⟨_, hb⟩)‖ < 3 / 4 * ϑ) :
    fluctuationTest hk (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout))) c < ENNReal.ofReal ϑ := by
  refine (fluctuationTest_inner_lt_iff Ain Aout (ENNReal.ofReal_pos.2 hϑ) hout hc).2 fun b hbc hb => ?_
  refine (ENNReal.ofReal_lt_ofReal_iff hϑ).2 ?_
  have h1 := norm_sub_le (LieSpace.val (Ain ⟨_, hb⟩) + LieSpace.val (a ⟨_, hb⟩)) (LieSpace.val (a ⟨_, hb⟩))
  rw [add_sub_cancel_right] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hg
  linarith only [h2, h b hbc hb, ha ⟨_, hb⟩]

/-- **A factor of `χ^{(n)}(Λ)` vanishes** if `g‖A^{in}(b) + a(b)‖ ≥ 5/4 ϑ` at an inner bond of its set (`lem:inner-mean`). -/
theorem le_fluctuationTest_of_mean (h : ∃ b ∈ deviationBonds n hk c, ∃ hb : C.unitBond n hk b ∈
      C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ),
      5 / 4 * ϑ ≤ g * ‖LieSpace.val (Ain ⟨_, hb⟩) + LieSpace.val (a ⟨_, hb⟩)‖) :
    ENNReal.ofReal ϑ ≤ fluctuationTest hk (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout))) c := by
  obtain ⟨b, hbc, hb, h3⟩ := h
  refine not_lt.1 fun hlt => ?_
  have h4 := (ENNReal.ofReal_lt_ofReal_iff hϑ).1 ((fluctuationTest_inner_lt_iff Ain Aout (ENNReal.ofReal_pos.2 hϑ) hout hc).1 hlt b hbc hb)
  have h2 := mul_le_mul_of_nonneg_left (norm_add_le (LieSpace.val (Ain ⟨_, hb⟩)) (LieSpace.val (a ⟨_, hb⟩))) hg
  linarith only [h2, h3, h4, ha ⟨_, hb⟩]

end Mean

end CubeSystem

end WilsonLoop

end CoreLean

end
