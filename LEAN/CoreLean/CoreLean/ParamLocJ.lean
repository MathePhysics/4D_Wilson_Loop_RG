module

public import CoreLean.ParamLocI
public import CoreLean.PairCurrentVertex

@[expose] public section

/-!
# `prop:parameter-field`(iv): the action and `𝖵₀` on forms with separated supports

For two forms supported on sets of sites at a distance greater than `4` from each other: no plaquette meets both
supports, so the action of the configuration moved by their sum splits (`action_split`); the pairing of one with the
Hessian applied to the other vanishes (`pair_hess_cross_zero`, `hessOp_congr_UA`); and `𝖵₀` is additive
(`V0_split`). The pairing of a form with the Hessian reads the configuration and the argument within distance `2` of
its support (`pair_hess_congr`).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths BlockFormDirichlet.LayerBump ConcretePairing PairConcrete

variable {S : SeqDom} {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- A term of the action reads the four links of its plaquette. -/
theorem actionTerm_congr (U U' : Cfg) (μ ν : Fin 4) (y : Fine) (h1 : U μ y = U' μ y)
    (h2 : U ν (y + unit _ μ) = U' ν (y + unit _ μ)) (h3 : U μ (y + unit _ ν) = U' μ (y + unit _ ν))
    (h4 : U ν y = U' ν y) : actionTerm U μ ν y = actionTerm U' μ ν y := by
  unfold actionTerm
  rw [plaq_eq, plaq_eq, h1, h2, h3, h4]

omit [NeZero N] in
theorem expMul_of_zero (A : Forms) (U : Cfg) {μ : Fin 4} {x : Fine} (h : A μ x = 0) :
    expMul (aC S) A U μ x = U μ x := by
  simp [expMul, h]

omit [NeZero N] in
theorem expMul_add_left (A B : Forms) (U : Cfg) {μ : Fin 4} {x : Fine} (h : B μ x = 0) :
    expMul (aC S) (A + B) U μ x = expMul (aC S) A U μ x := by
  simp [expMul, h]

omit [NeZero N] in
theorem expMul_add_right (A B : Forms) (U : Cfg) {μ : Fin 4} {x : Fine} (h : A μ x = 0) :
    expMul (aC S) (A + B) U μ x = expMul (aC S) B U μ x := by
  simp [expMul, h]

omit [NeZero N] in
/-- The starts of the bonds of a plaquette are within distance `2` of each other. -/
theorem plaq_starts_near (y : Fine) (μ ν : Fin 4) :
    ∀ v ∈ ({y, y + unit _ μ, y + unit _ ν} : Set Fine), ∀ w ∈ ({y, y + unit _ μ, y + unit _ ν} : Set Fine),
      Blocks.dinf w v ≤ 2 := by
  have hμ := dinf_add_unit y μ
  have hν := dinf_add_unit y ν
  have hμ' : Blocks.dinf y (y + unit _ μ) ≤ 1 := by rw [Blocks.dinf_comm]; exact hμ
  have hν' : Blocks.dinf y (y + unit _ ν) ≤ 1 := by rw [Blocks.dinf_comm]; exact hν
  have h0 : ∀ z : Fine, Blocks.dinf z z = 0 := fun z => by rw [dinf_self'']
  have t1 := Blocks.dinf_triangle (y + unit _ μ) y (y + unit _ ν)
  have t2 := Blocks.dinf_triangle (y + unit _ ν) y (y + unit _ μ)
  have e0 := h0 y
  have e1 := h0 (y + unit _ μ)
  have e2 := h0 (y + unit _ ν)
  intro v hv w hw
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> omega

omit [NeZero N] in
/-- **The action of the configuration moved by the sum of two separated forms splits.** -/
theorem action_split (U : Cfg) (A B : Forms) {R₁ R₂ : Set Fine} (hA : ∀ μ x, A μ x ≠ 0 → x ∈ R₁)
    (hB : ∀ μ x, B μ x ≠ 0 → x ∈ R₂) (hsep : ∀ x w, x ∈ R₁ → w ∈ R₂ → 4 < Blocks.dinf w x) :
    action (expMul (aC S) (A + B) U) + action U = action (expMul (aC S) A U) + action (expMul (aC S) B U) := by
  have key : ∀ (y : Fine) (μ ν : Fin 4), actionTerm (expMul (aC S) (A + B) U) μ ν y + actionTerm U μ ν y =
      actionTerm (expMul (aC S) A U) μ ν y + actionTerm (expMul (aC S) B U) μ ν y := by
    intro y μ ν
    have hS := plaq_starts_near y μ ν
    by_cases hAz : A μ y = 0 ∧ A ν (y + unit _ μ) = 0 ∧ A μ (y + unit _ ν) = 0 ∧ A ν y = 0
    · obtain ⟨a1, a2, a3, a4⟩ := hAz
      rw [actionTerm_congr _ (expMul (aC S) B U) μ ν y (expMul_add_right A B U a1) (expMul_add_right A B U a2)
        (expMul_add_right A B U a3) (expMul_add_right A B U a4),
        actionTerm_congr (expMul (aC S) A U) U μ ν y (expMul_of_zero A U a1) (expMul_of_zero A U a2)
        (expMul_of_zero A U a3) (expMul_of_zero A U a4)]
      ring
    · -- `A` is not zero at a bond of the plaquette, so `B` vanishes on all of them
      obtain ⟨v, hv, hvR⟩ : ∃ v ∈ ({y, y + unit _ μ, y + unit _ ν} : Set Fine), v ∈ R₁ := by
        by_contra hno
        push Not at hno
        apply hAz
        refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra h
        · exact hno y (by simp) (hA _ _ h)
        · exact hno _ (by simp) (hA _ _ h)
        · exact hno _ (by simp) (hA _ _ h)
        · exact hno y (by simp) (hA _ _ h)
      have hBz : ∀ κ w, w ∈ ({y, y + unit _ μ, y + unit _ ν} : Set Fine) → B κ w = 0 := fun κ w hw => by
        by_contra h
        have := hsep v w hvR (hB κ w h)
        have := hS v hv w hw
        omega
      rw [actionTerm_congr _ (expMul (aC S) A U) μ ν y
        (expMul_add_left A B U (hBz μ y (by simp))) (expMul_add_left A B U (hBz ν _ (by simp)))
        (expMul_add_left A B U (hBz μ _ (by simp))) (expMul_add_left A B U (hBz ν y (by simp))),
        actionTerm_congr (expMul (aC S) B U) U μ ν y (expMul_of_zero B U (hBz μ y (by simp)))
        (expMul_of_zero B U (hBz ν _ (by simp))) (expMul_of_zero B U (hBz μ _ (by simp)))
        (expMul_of_zero B U (hBz ν y (by simp)))]
  unfold action
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · exact key y μ ν
  · simp

/-- **The pairing of a form with the Hessian of a separated form vanishes.** -/
theorem pair_hess_cross_zero {G : GaugeGroup N} (hG : G.LieInput) (U : Cfg) (A B : Forms) {R₁ R₂ : Set Fine}
    (hA : ∀ μ x, A μ x ≠ 0 → x ∈ R₁) (hB : ∀ μ x, B μ x ≠ 0 → x ∈ R₂)
    (hsep : ∀ x w, x ∈ R₁ → w ∈ R₂ → 4 < Blocks.dinf w x) :
    pairForm1 (aC S) A (hessOp (aC S) hG U B) = 0 := by
  rw [pairForm1_apply']
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [wpair_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : A μ x = 0
  · simp [hx, ntr]
  · have h0 : hessOp (aC S) hG U B μ x = hessOp (aC S) hG U 0 μ x :=
      hessOp_congr_UA hG U U B 0 μ x (fun _ _ _ => rfl) fun κ z hz => by
        by_contra h
        have := hsep x z (hA μ x hx) (hB κ z h)
        omega
    have hz : hessOp (aC S) hG U (0 : Forms) = 0 :=
      (hessLin (aC S) hG (aC_ne S) U).map_zero
    rw [h0, hz]
    simp [ntr]

/-- **The pairing of a form with the Hessian reads the configuration and the argument near its support.** -/
theorem pair_hess_congr {G : GaugeGroup N} (hG : G.LieInput) (U U' : Cfg) (A B B' : Forms) {R₁ : Set Fine}
    (hA : ∀ μ x, A μ x ≠ 0 → x ∈ R₁)
    (hU : ∀ x ∈ R₁, ∀ κ z, Blocks.dinf z x ≤ 2 → U κ z = U' κ z)
    (hBB : ∀ x ∈ R₁, ∀ κ z, Blocks.dinf z x ≤ 2 → B κ z = B' κ z) :
    pairForm1 (aC S) A (hessOp (aC S) hG U B) = pairForm1 (aC S) A (hessOp (aC S) hG U' B') := by
  rw [pairForm1_apply', pairForm1_apply']
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [wpair_apply, wpair_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : A μ x = 0
  · simp [hx, ntr]
  · rw [hessOp_congr_UA hG U U' B B' μ x (hU x (hA μ x hx)) (hBB x (hA μ x hx))]

/-- **`𝖵₀` is additive on separated forms.** -/
theorem V0_split {G : GaugeGroup N} (hG : G.LieInput) (U : Cfg) (A B : Forms) {R₁ R₂ : Set Fine}
    (hA : ∀ μ x, A μ x ≠ 0 → x ∈ R₁) (hB : ∀ μ x, B μ x ≠ 0 → x ∈ R₂)
    (hsep : ∀ x w, x ∈ R₁ → w ∈ R₂ → 4 < Blocks.dinf w x) :
    V0 (aC S) hG U (A + B) = V0 (aC S) hG U A + V0 (aC S) hG U B := by
  have hsep' : ∀ x w, x ∈ R₂ → w ∈ R₁ → 4 < Blocks.dinf w x := fun x w hx hw => by
    rw [Blocks.dinf_comm]; exact hsep w x hw hx
  have hact := action_split U A B hA hB hsep
  have hc1 := pair_hess_cross_zero hG U A B hA hB hsep
  have hc2 := pair_hess_cross_zero hG U B A hB hA hsep'
  have hlin : hessOp (aC S) hG U (A + B) = hessOp (aC S) hG U A + hessOp (aC S) hG U B :=
    (hessLin (aC S) hG (aC_ne S) U).map_add A B
  unfold V0
  rw [hlin]
  simp only [← pairForm1_apply, map_add, LinearMap.add_apply]
  rw [hc1, hc2]
  linear_combination hact

end WalkFamilies
end CoreLean
