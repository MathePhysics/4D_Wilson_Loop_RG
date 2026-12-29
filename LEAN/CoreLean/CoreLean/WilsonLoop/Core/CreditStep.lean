module

public import CoreLean.WilsonLoop.Core.CascadeCount
public import CoreLean.WilsonLoop.Core.ComponentStep
public import CoreLean.WilsonLoop.Core.ConstructionCredit
public import CoreLean.WilsonLoop.Core.CubeBoxCard

/-!
# The credits of the components at a step

Core (`BALABAN_CORE.tex`), the proof of `prop:large-field-factors`, steps (1) and (3): the credits of the old components in a component of the new region pay for the costs of the step and for the credit of the new component.

* `Cubes.IsTouchConn.arcLen_proj_le_mul_boxCount`: the extent of a connected set which is covered by `D` boxes is at most `52 D`.
* `CreditData.one_le_rareFactor`, `rareFactor_le`, `rareFactor_of_rare`, `le_rareFactor_of_ordinary`, `rareFactor_succ_of_rare`: the numbers `ρ_j`.
* `CreditData.maxClock_succ_le`: the numbers `N*_j` do not increase.
* `CreditData.IsStepBounded`: the conditions on the numbers at a step, with `eq:credit-condition`.
* `CreditData.IsStepBounded.credit_step_le`: the count of a step.
-/

@[expose] public section

open Finset

open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Connected sets and boxes -/

namespace Cubes

variable {m : ℕ} [NeZero m] {Z : Finset (Fin 4 → ZMod m)}

/-- **The extent of a connected set** (Core, the proof of `prop:large-field-factors`, step (3), the case of a big component): it is at most `52` times the number of the boxes which cover the set. -/
theorem IsTouchConn.arcLen_proj_le_mul_boxCount (hZ : IsTouchConn Z) (μ : Fin 4) : arcLen (proj Z μ) ≤ 52 * boxCount Z := by
  obtain ⟨A, hA, h⟩ := exists_boxCover Z
  have h1 : proj (enlarge Z) μ ⊆ A.biUnion fun a ↦ arc (a μ - 1) 52 := fun v hv ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    obtain ⟨z, hz, hzx⟩ := mem_enlarge.1 hx
    obtain ⟨a, ha, hza⟩ := h z hz
    obtain ⟨k, hk0, hk, he⟩ := mem_arc_iff_exists_int.1 (mem_box.1 hza μ)
    obtain ⟨e, he1, hxe⟩ := cd_sub_le_iff.1 (near_iff'.1 hzx μ)
    refine mem_biUnion.2 ⟨a, ha, mem_arc_iff_exists_int.2 ⟨k + e + 1, by omega, by omega, ?_⟩⟩
    change x μ = _
    rw [hxe, he]
    push_cast
    ring
  have h2 : arcLen (proj Z μ) ≤ arcLen (proj (enlarge Z) μ) := arcLen_le ((image_subset_image (subset_enlarge Z)).trans (subset_arc_arcStart (proj (enlarge Z) μ)))
  have h3 : arcLen (proj (enlarge Z) μ) ≤ m := arcLen_le (a := 0) (by rw [arc_full]; exact subset_univ _)
  calc arcLen (proj Z μ) ≤ #(arc (arcStart (proj (enlarge Z) μ)) (arcLen (proj (enlarge Z) μ))) := by rwa [card_arc, min_eq_left h3]
    _ ≤ #(A.biUnion fun a ↦ arc (a μ - 1) 52) := card_le_card ((hZ.isConn_enlarge.arc_subset_proj μ).trans h1)
    _ ≤ ∑ a ∈ A, #(arc (a μ - 1) 52) := card_biUnion_le
    _ ≤ ∑ _ ∈ A, 52 := sum_le_sum fun a _ ↦ by
      rw [card_arc]
      exact min_le_left _ _
    _ = _ := by rw [sum_const, smul_eq_mul, hA, mul_comm]

/-- A set in a cube of side `100` has at most `100⁴` cubes. -/
theorem IsSmall.card_le {w : ℕ} (hZ : IsSmall w Z) : #Z ≤ w ^ 4 := by
  obtain ⟨c, hc⟩ := isSmall_iff_exists_subset_box.1 hZ
  refine (card_le_card hc).trans ((card_box_le c _).trans ?_)
  simp

end Cubes

open Cubes CubeGrid

namespace CreditData

variable {C : CubeSystem} {j : ℕ}

/-! ### The numbers `ρ_j` and `N*_j` -/

theorem rareFactorFrom_mem (m : ℕ) : 1 ≤ rareFactorFrom C m ∧ rareFactorFrom C m ≤ 24 := by
  induction m with
  | zero => exact ⟨le_rfl, by norm_num [rareFactorFrom]⟩
  | succ m ih =>
    rw [rareFactorFrom]
    split_ifs
    · norm_num
    · exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith only [ih.2])⟩

theorem one_le_rareFactor (j : ℕ) : 1 ≤ rareFactor C j := (rareFactorFrom_mem _).1

theorem rareFactor_le (j : ℕ) : rareFactor C j ≤ 24 := (rareFactorFrom_mem _).2

/-- The recursion of the numbers `ρ_j` (Core, `prop:large-field-factors`). -/
theorem rareFactor_eq (hj : j < C.k) : rareFactor C j = if C.IsRareStep j then 24 else max 1 (7 / 12 * rareFactor C (j + 1) + 7 / 24) := by
  obtain ⟨m, hm⟩ : ∃ m, C.k - j = m + 1 := ⟨C.k - j - 1, by omega⟩
  rw [rareFactor, rareFactor, hm, rareFactorFrom, show C.k - (m + 1) = j by omega, show C.k - (j + 1) = m by omega]

theorem rareFactor_of_rare (hj : j < C.k) (h : C.IsRareStep j) : rareFactor C j = 24 := by
  rw [rareFactor_eq hj, ite_eq_left h]

theorem le_rareFactor_of_ordinary (hj : j < C.k) (h : ¬ C.IsRareStep j) : 7 / 12 * rareFactor C (j + 1) + 7 / 24 ≤ rareFactor C j := by
  rw [rareFactor_eq hj, ite_eq_right h]
  exact le_max_right _ _

/-- **After a rare step `ρ = 1`** (Core, the proof of `prop:large-field-factors`, step (1)), as the next rare step is at least ten orders later. -/
theorem rareFactor_succ_of_rare (hj : j + 1 ≤ C.k) (hgap : ∀ i, j < i → i < C.k → C.IsRareStep i → 10 ≤ i - j) : rareFactor C (j + 1) = 1 := by
  have key : ∀ i ≤ 9, ∀ l, l + i = j + 10 → l ≤ C.k → rareFactor C l ≤ max 1 (7 / 10 + (7 / 12) ^ i * (233 / 10)) := by
    intro i
    induction i with
    | zero => exact fun _ l _ _ ↦ (rareFactor_le l).trans (by norm_num)
    | succ i ih =>
      intro hi l hl hlk
      rcases hlk.eq_or_lt with rfl | hlk
      · refine le_trans (le_of_eq ?_) (le_max_left _ _)
        rw [rareFactor, Nat.sub_self, rareFactorFrom]
      · have hr : ¬ C.IsRareStep l := fun h ↦ by
          have := hgap l (by omega) hlk h
          omega
        rw [rareFactor_eq hlk, ite_eq_right hr]
        refine max_le (le_max_left _ _) ?_
        have h := ih (by omega) (l + 1) (by omega) hlk
        rcases le_max_iff.1 h with h | h
        · exact le_trans (by linarith only [h]) (le_max_left _ _)
        · refine le_trans ?_ (le_max_right _ _)
          rw [pow_succ]
          linarith only [h]
  refine le_antisymm ((key 9 le_rfl (j + 1) (by omega) hj).trans (max_le le_rfl (by norm_num))) (one_le_rareFactor _)

/-- The numbers `N*_j` do not increase with the order (Core, the proof of `prop:large-field-factors`, step (1)). -/
theorem maxClock_succ_le (op : ℕ → ROperationParams) (j : ℕ) : maxClock C op (j + 1) ≤ maxClock C op j :=
  Nat.add_le_add_left (sup_mono (Icc_subset_Icc (max_le_max (by omega) le_rfl) le_rfl)) 3

/-! ### The count of a step -/

/-- **The conditions on the numbers at the step from the order `n`** (Core, the proof of `prop:large-field-factors`, step (1), with `eq:credit-condition`). -/
structure IsStepBounded (𝔠 : CreditData) (C : CubeSystem) (s : StepNumbers) (op : ℕ → ROperationParams) (n : ℕ) : Prop where
  cubeCost_nonneg : 0 ≤ 𝔠.cubeCost s (n + 1)
  cubeCost_le : 𝔠.cubeCost s (n + 1) ≤ 𝔠.cubeCost s n
  reserve_le : 𝔠.reserve s (n + 1) ≤ 𝔠.reserve s n
  credit_condition : 8 * (49 * (13889 + 272) * 𝔠.cubeCost s n + 𝔠.stepCredit s n * (maxClock C op n + 1)) ≤ 𝔠.gain s n
  /-- The next rare step is at least ten orders later. -/
  rare_gap : C.IsRareStep n → ∀ i, n < i → i < C.k → C.IsRareStep i → 10 ≤ i - n

variable {𝔠 : CreditData} {s : StepNumbers} {op : ℕ → ROperationParams} {n : ℕ}

theorem stepCredit_eq (𝔠 : CreditData) (s : StepNumbers) (j : ℕ) : 𝔠.stepCredit s j = 100 ^ 4 / 52 ^ 4 * 𝔠.cubeCost s j := by
  rw [stepCredit, cubeCost]
  ring

/-- **The count of a step** (Core, the proof of `prop:large-field-factors`, step (3)). Let `𝒳` be a component of the new region with `𝖿` failures, and `Z i` the old components in it, with the clocks `b i`. The credits of the old components
with the gain of the failures pay for the credit of `𝒳`, with the clock `b'` of `def:component-sizes`(iv), and for the cost `C_𝖲 ℓ_n^𝖾` of every cube of `𝒳`. The hypotheses on `𝒳` are the statements of `lem:step-components`. -/
theorem IsStepBounded.credit_step_le (h : 𝔠.IsStepBounded C s op n) (hk : n < C.k) (hL : 28 ≤ C.L) {ι : Type*} [Fintype ι] (Z : ι → Finset (C.r n hk.le).Idx) (hZ : ∀ i, IsTouchConn (Z i)) (b : ι → ℕ)
    (hb : ∀ i, 0 < b i → C.IsSmallComponent hk.le (Z i)) (hbN : ∀ i, b i + 1 ≤ maxClock C op n) (X : Finset (C.r (n + 1) hk).Idx) (f b' : ℕ)
    (hX : boxCount X ≤ ∑ i, (boxCount (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) + 16) + 13889 * f)
    (h0 : f = 0 → Nonempty ι ∧ ∀ i, (∀ i', i' = i) → (¬ IsSmall 100 (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) → X = componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) ∧
      (IsSmall 100 (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) → X = hull (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i))))
    (hb' : if f = 0 ∧ C.IsSmallComponent hk X ∧ Fintype.card ι = 1 then ∃ i, b' = b i + 1 else b' = 0) :
    C.componentCredit hk (𝔠.reserve s (n + 1)) (𝔠.boxCredit C s (n + 1)) X + 𝔠.stepCredit s (n + 1) * (maxClock C op (n + 1) - b' : ℕ) + 𝔠.CS * logInv (s.ĝ n) ^ 𝔠.e * #X ≤
      ∑ i, (C.componentCredit hk.le (𝔠.reserve s n) (𝔠.boxCredit C s n) (Z i) + 𝔠.stepCredit s n * (maxClock C op n - b i : ℕ)) + 𝔠.gain s n * f := by
  obtain ⟨hκ0', hκκ, hιι, hcond, hgap⟩ := h
  have hωκ := stepCredit_eq 𝔠 s n
  have hωκ' := stepCredit_eq 𝔠 s (n + 1)
  have hTκ : 𝔠.cubeCost s n = 52 ^ 4 * (𝔠.CS * logInv (s.ĝ n) ^ 𝔠.e) := by rw [cubeCost, mul_assoc]
  have hc4 : 𝔠.gain s n = 4 * 𝔠.reserve s n := by rw [reserve]; ring
  have hNN : ((maxClock C op (n + 1) : ℕ) : ℝ) ≤ maxClock C op n := Nat.cast_le.2 (maxClock_succ_le op n)
  have hρ1 := one_le_rareFactor (C := C) n
  have hρ1' := one_le_rareFactor (C := C) (n + 1)
  have hρ24' := rareFactor_le (C := C) (n + 1)
  have hμ : 𝔠.boxCredit C s n = 2 * rareFactor C n * 𝔠.cubeCost s n := rfl
  have hμ' : 𝔠.boxCredit C s (n + 1) = 2 * rareFactor C (n + 1) * 𝔠.cubeCost s (n + 1) := rfl
  generalize 𝔠.CS * logInv (s.ĝ n) ^ 𝔠.e = T at hTκ ⊢
  generalize 𝔠.cubeCost s n = κ at *
  generalize 𝔠.cubeCost s (n + 1) = κ' at *
  generalize 𝔠.stepCredit s n = ω at *
  generalize 𝔠.stepCredit s (n + 1) = ω' at *
  generalize 𝔠.reserve s n = r₀ at *
  generalize 𝔠.reserve s (n + 1) = r₁ at *
  generalize 𝔠.gain s n = c₀ at *
  generalize 𝔠.boxCredit C s n = μ at *
  generalize 𝔠.boxCredit C s (n + 1) = μ' at *
  have hκ0 : 0 ≤ κ := hκ0'.trans hκκ
  have hT0 : 0 ≤ T := by linarith only [hTκ, hκ0]
  have hω0 : 0 ≤ ω := by linarith only [hωκ, hκ0]
  have hω0' : 0 ≤ ω' := by linarith only [hωκ', hκ0']
  have hωω : ω' ≤ ω := by linarith only [hωκ, hωκ', hκκ]
  have hωT : ω = 100 ^ 4 * T := by linarith only [hωκ, hTκ]
  have hμ0 : 0 ≤ μ := hμ ▸ mul_nonneg (by linarith only [hρ1]) hκ0
  have hμ0' : 0 ≤ μ' := hμ' ▸ mul_nonneg (by linarith only [hρ1']) hκ0'
  have hμκ : μ' ≤ 2 * rareFactor C (n + 1) * κ := hμ' ▸ mul_le_mul_of_nonneg_left hκκ (by linarith only [hρ1'])
  have hμ49 : μ' + κ ≤ 49 * κ := by
    have := mul_le_mul_of_nonneg_right hρ24' hκ0
    linarith only [this, hμκ]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (maxClock C op n : ℕ) := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = (maxClock C op (n + 1) : ℕ) := ⟨_, rfl⟩
  rw [← hM] at hcond hNN
  rw [← hM'] at hNN
  have hM0' : 0 ≤ M' := hM' ▸ Nat.cast_nonneg _
  -- the sides of the cubes
  have hdvd := C.r_side_dvd_r_of_le n.le_succ hk
  have hord : ¬ C.IsRareStep n → (C.r (n + 1) hk).side / (C.r n hk.le).side = C.L := fun ho ↦ by
    have hs := C.rSide_succ_of_not_isRareStep hk ho
    rw [C.rSide_eq hk, C.rSide_eq hk.le, ← mul_assoc, mul_comm (C.L : ℝ)] at hs
    have he : (C.r (n + 1) hk).side = (C.r n hk.le).side * C.L := by exact_mod_cast mul_right_cancel₀ (C.spacing_pos 0).ne' hs
    rw [he, Nat.mul_div_cancel_left _ (C.r n hk.le).side_pos]
  have hrar : C.IsRareStep n → (C.r (n + 1) hk).side / (C.r n hk.le).side = 1 := fun hr ↦ by
    have hs := C.rSide_succ_of_isRareStep hk hr
    rw [C.rSide_eq hk, C.rSide_eq hk.le] at hs
    have he : (C.r (n + 1) hk).side = (C.r n hk.le).side := by exact_mod_cast mul_right_cancel₀ (C.spacing_pos 0).ne' hs
    rw [he, Nat.div_self (C.r n hk.le).side_pos]
  have hσ : C.componentSigma n ≤ 100 := by unfold CubeSystem.componentSigma; split_ifs <;> norm_num
  have hσ' : 78 ≤ C.componentSigma (n + 1) ∧ C.componentSigma (n + 1) ≤ 100 := by unfold CubeSystem.componentSigma; split_ifs <;> norm_num
  have hmono : ∀ {m w w' : ℕ} {Y : Finset (Fin 4 → ZMod m)} [NeZero m], w ≤ w' → IsSmall w Y → IsSmall w' Y := fun h h' μ ↦ (h' μ).trans h
  -- the cubes of the new component
  have hcard : T * #X ≤ κ * boxCount X := by
    have h1 : ((#X : ℕ) : ℝ) ≤ 52 ^ 4 * boxCount X := by exact_mod_cast card_le_mul_boxCount X
    have h2 := mul_le_mul_of_nonneg_left h1 hT0
    rw [hTκ]
    linarith only [h2]
  have hbig : C.componentCredit hk r₁ μ' X ≤ r₁ + μ' * boxCount X := by
    unfold CubeSystem.componentCredit
    split_ifs
    · exact le_rfl
    · have := mul_nonneg hμ0' (Nat.cast_nonneg (α := ℝ) (boxCount X))
      linarith only [this]
  -- the credit of the boxes of a big component
  have hbox : ∀ i, C.IsBigComponent hk.le (Z i) → (μ' + κ) * boxCount (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) ≤ μ * boxCount (Z i) := fun i hi ↦ by
    have hD0 : (0 : ℝ) ≤ boxCount (Z i) := Nat.cast_nonneg _
    by_cases hr : C.IsRareStep n
    · have h1 := rareFactor_of_rare hk hr
      have h2 := rareFactor_succ_of_rare (C := C) hk (hgap hr)
      have h3 : (boxCount (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) : ℝ) ≤ 16 * boxCount (Z i) := by exact_mod_cast C.boxCount_componentStep_le_of_rare hk hr (Z i)
      have h4 := mul_le_mul (show μ' + κ ≤ 3 * κ by rw [h2] at hμκ; linarith only [hμκ]) h3 (Nat.cast_nonneg _) (by linarith only [hκ0])
      rw [hμ, h1]
      linarith only [h4]
    · have h1 : 3 ≤ boxCount (Z i) := by
        by_contra! h1
        refine hi ?_
        rw [CubeSystem.IsSmallComponent, C.componentSigma_of_not_isRareStep hr]
        exact (hZ i).isSmall_of_boxCount_le_two (by omega)
      have h2 := C.four_mul_boxCount_componentStep_le_of_ordinary hk hL hr (hZ i)
      have h3 : (boxCount (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) : ℝ) ≤ 7 / 12 * boxCount (Z i) := by
        have h4 : (4 : ℝ) * boxCount (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) ≤ boxCount (Z i) + 4 := by exact_mod_cast h2
        have h5 : (3 : ℝ) ≤ boxCount (Z i) := by exact_mod_cast h1
        linarith only [h4, h5]
      have h4 := le_rareFactor_of_ordinary hk hr
      have h5 := mul_le_mul (show μ' + κ ≤ (2 * rareFactor C (n + 1) + 1) * κ by linarith only [hμκ]) h3 (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hρ1']) hκ0)
      have h6 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hκ0 hD0)
      rw [hμ]
      linarith only [h5, h6]
  have hcr : ∀ i, r₀ + (if C.IsBigComponent hk.le (Z i) then μ * boxCount (Z i) else 0) + ω * (maxClock C op n - b i : ℕ) = C.componentCredit hk.le r₀ μ (Z i) + ω * (maxClock C op n - b i : ℕ) := fun i ↦ rfl
  simp only [← hcr]
  by_cases hcase : f = 0 ∧ C.IsSmallComponent hk X ∧ Fintype.card ι = 1
  · -- a small component without failures which contains one old component
    rw [ite_eq_left hcase] at hb'
    obtain ⟨hf, hsm, hcd⟩ := hcase
    obtain ⟨i, rfl⟩ := hb'
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 hcd
    have : Unique ι := ⟨⟨i⟩, fun i' ↦ (hi₀ i').trans (hi₀ i).symm⟩
    rw [Fintype.sum_unique, show (default : ι) = i from (hi₀ _).trans (hi₀ i).symm, hf]
    have h1 : T * #X ≤ ω := by
      have h2 : ((#X : ℕ) : ℝ) ≤ 100 ^ 4 := by exact_mod_cast (hmono hσ'.2 hsm).card_le
      have := mul_le_mul_of_nonneg_left h2 hT0
      linarith only [this, hωT]
    have h2 : C.componentCredit hk r₁ μ' X = r₁ := by
      unfold CubeSystem.componentCredit
      rw [ite_eq_right (show ¬ C.IsBigComponent hk X from not_not_intro hsm), add_zero]
    have h3 : ((maxClock C op (n + 1) - (b i + 1) : ℕ) : ℝ) + 1 ≤ (maxClock C op n - b i : ℕ) := by
      have h4 := maxClock_succ_le (C := C) op n
      have h5 := hbN i
      exact_mod_cast (show maxClock C op (n + 1) - (b i + 1) + 1 ≤ maxClock C op n - b i by omega)
    have h4 := mul_le_mul_of_nonneg_right hωω (Nat.cast_nonneg (α := ℝ) (maxClock C op (n + 1) - (b i + 1)))
    have h5 := mul_le_mul_of_nonneg_left h3 hω0
    have h6 : (0 : ℝ) ≤ if C.IsBigComponent hk.le (Z i) then μ * boxCount (Z i) else 0 := by
      split_ifs
      exacts [mul_nonneg hμ0 (Nat.cast_nonneg _), le_rfl]
    rw [h2, Nat.cast_zero, mul_zero]
    linarith only [h1, h4, h5, h6, hιι]
  rw [ite_eq_right hcase] at hb'
  subst hb'
  rw [Nat.sub_zero, ← hM']
  have hωM : ω' * M' ≤ ω * M := mul_le_mul hωω hNN hM0' hω0
  have hωb : ∀ i, 0 ≤ ω * ((maxClock C op n - b i : ℕ) : ℝ) := fun i ↦ mul_nonneg hω0 (Nat.cast_nonneg _)
  by_cases hbig1 : f = 0 ∧ Fintype.card ι = 1
  · -- a big component without failures which contains one old component
    obtain ⟨hf, hcd⟩ := hbig1
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hcd
    have : Unique ι := ⟨⟨i⟩, hi⟩
    rw [Fintype.sum_unique, show (default : ι) = i from hi _, hf]
    have hXb : ¬ C.IsSmallComponent hk X := fun h ↦ hcase ⟨hf, h, hcd⟩
    obtain ⟨h1, h2⟩ := (h0 hf).2 i hi
    -- the new component is small if the set `S(Z)` is
    have hXS : ∀ w ≤ 100, IsSmall w (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) → IsSmall w X := fun w hw h3 ↦ by
      rw [h2 (hmono hw h3)]
      exact h3.hull
    have hZb : C.IsBigComponent hk.le (Z i) := fun hsm ↦ hXb (by
      have h3 := isSmall_componentStep hdvd hsm
      by_cases hr : C.IsRareStep n
      · rw [hrar hr, C.componentSigma_of_isRareStep hk hr] at h3
        have hr' : ¬ C.IsRareStep (n + 1) ∨ n + 1 = C.k := by
          rcases Nat.lt_or_ge (n + 1) C.k with h4 | h4
          · exact Or.inl fun h5 ↦ by
              have := hgap hr (n + 1) (Nat.lt_succ_self n) h4 h5
              omega
          · exact Or.inr (le_antisymm hk h4)
        have hσ1 : C.componentSigma (n + 1) = 100 := by
          rcases hr' with h4 | h4
          · exact C.componentSigma_of_not_isRareStep h4
          · unfold CubeSystem.componentSigma
            rw [ite_eq_right]
            omega
        rw [CubeSystem.IsSmallComponent, hσ1]
        exact hXS 100 le_rfl (hmono (by norm_num) h3)
      · rw [hord hr] at h3
        have h4 : C.componentSigma n / C.L ≤ 100 / 28 := Nat.div_le_div hσ hL (by norm_num)
        exact hmono hσ'.1 (hXS 78 (by norm_num) (hmono (by omega) h3)))
    have hb0 : b i = 0 := by
      by_contra h3
      exact hZb (hb i (Nat.pos_of_ne_zero h3))
    have h3 : (μ' + κ) * boxCount X ≤ μ * boxCount (Z i) := by
      by_cases h4 : IsSmall 100 (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i))
      · have h5 : ¬ IsSmall 78 (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) := fun h5 ↦ hXb (hmono hσ'.1 (hXS 78 (by norm_num) h5))
        -- the step from `n + 1` is rare
        have h6 : n + 1 < C.k ∧ C.IsRareStep (n + 1) := by
          by_contra h6
          refine hXb ?_
          rw [CubeSystem.IsSmallComponent, CubeSystem.componentSigma, ite_eq_right h6]
          exact hXS 100 le_rfl h4
        have h7 : ¬ C.IsRareStep n := fun hr ↦ by
          have := hgap hr (n + 1) (Nat.lt_succ_self n) h6.1 h6.2
          omega
        have h8 := le_rareFactor_of_ordinary hk h7
        rw [rareFactor_of_rare h6.1 h6.2] at h8
        have h9 : 31 ≤ boxCount (Z i) := by
          by_contra! h9
          refine h5 ?_
          have h10 : IsSmall (56 * C.L) (Z i) := fun ν ↦ ((hZ i).arcLen_proj_le_mul_boxCount ν).trans (by omega)
          have h11 := isSmall_componentStep hdvd h10
          rw [hord h7, Nat.mul_div_cancel _ (by omega : 0 < C.L)] at h11
          exact h11
        have h10 : (boxCount X : ℝ) ≤ 16 := by exact_mod_cast (hXS 100 le_rfl h4).boxCount_le
        have h11 : (31 : ℝ) ≤ boxCount (Z i) := by exact_mod_cast h9
        have h12 := mul_le_mul hμ49 h10 (Nat.cast_nonneg _) (by linarith only [hκ0])
        have h13 := mul_le_mul (show 28 * κ ≤ μ by
          have := mul_le_mul_of_nonneg_right h8 hκ0
          rw [hμ]
          linarith only [this, hκ0]) h11 (by norm_num) hμ0
        linarith only [h12, h13, hκ0]
      · rw [h1 h4]
        exact hbox i hZb
    rw [ite_eq_left hZb, hb0, Nat.sub_zero, ← hM, Nat.cast_zero, mul_zero]
    linarith only [h3, hcard, hbig, hιι, hωM]
  -- several old components, or a failure
  have hsum : (μ' + κ) * boxCount X ≤ ∑ i, ((if C.IsBigComponent hk.le (Z i) then μ * boxCount (Z i) else 0) + 49 * 272 * κ) + 49 * 13889 * κ * f := by
    have h1 : (boxCount X : ℝ) ≤ ∑ i, ((boxCount (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) : ℝ) + 16) + 13889 * f := by exact_mod_cast hX
    have hμκ0 : 0 ≤ μ' + κ := add_nonneg hμ0' hκ0
    refine (mul_le_mul_of_nonneg_left h1 hμκ0).trans ?_
    rw [mul_add, mul_sum]
    refine add_le_add (sum_le_sum fun i _ ↦ ?_) ?_
    · have h2 := mul_le_mul_of_nonneg_right hμ49 (by norm_num : (0 : ℝ) ≤ 16)
      split_ifs with hi
      · have h3 := hbox i hi
        linarith only [h2, h3, hκ0]
      · have h3 : boxCount (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) ≤ 256 :=
          (boxCount_componentStep_le hdvd (Z i)).trans (by have := (hmono hσ (not_not.1 hi)).boxCount_le; omega)
        have h4 : (boxCount (componentStep (C.r n hk.le) (C.r (n + 1) hk) (Z i)) : ℝ) ≤ 256 := by exact_mod_cast h3
        have h5 := mul_le_mul hμ49 h4 (Nat.cast_nonneg _) (by linarith only [hκ0])
        linarith only [h2, h5]
    · have h2 := mul_le_mul_of_nonneg_right hμ49 (by positivity : (0 : ℝ) ≤ 13889 * f)
      linarith only [h2]
  have hq : (0 : ℝ) ≤ ω * M := mul_nonneg hω0 (hM ▸ Nat.cast_nonneg _)
  have hmain : r₀ + ω * M + (Fintype.card ι : ℝ) * (49 * 272 * κ) + 49 * 13889 * κ * f ≤ (Fintype.card ι : ℝ) * r₀ + c₀ * f := by
    have hr₀ : 2 * (49 * 13889 * κ + 49 * 272 * κ + ω * M + ω) ≤ r₀ := by linarith only [hcond, hc4]
    rcases Nat.lt_or_ge (Fintype.card ι) 2 with hm | hm
    · have hf1 : 1 ≤ f := by
        by_contra! hf
        have hf0 : f = 0 := by omega
        have hpos := Fintype.card_pos_iff.2 (h0 hf0).1
        exact hbig1 ⟨hf0, by omega⟩
      have hf2 : (1 : ℝ) ≤ f := by exact_mod_cast hf1
      have hm0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      have hm1 : (Fintype.card ι : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hm
      have h1 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 49 * 272) hκ0)
      have hr00 : 0 ≤ r₀ := by linarith only [hr₀, hκ0, hω0, hq]
      have h2 := mul_nonneg hm0 hr00
      have h3 := mul_nonneg (show 0 ≤ c₀ - 49 * 13889 * κ by linarith only [hr₀, hc4, hκ0, hω0, hq]) (sub_nonneg.2 hf2)
      linarith only [h1, h2, h3, hr₀, hc4, hκ0, hω0, hq]
    · have hm2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
      have h1 := mul_nonneg (sub_nonneg.2 hm2) (show 0 ≤ r₀ - 49 * 272 * κ by linarith only [hr₀, hκ0, hω0, hq])
      have h2 := mul_nonneg (show 0 ≤ c₀ - 49 * 13889 * κ by linarith only [hr₀, hc4, hκ0, hω0, hq]) (Nat.cast_nonneg (α := ℝ) f)
      linarith only [h1, h2, hr₀, hκ0, hω0, hq]
  have hs1 : ∑ i, (r₀ + (if C.IsBigComponent hk.le (Z i) then μ * boxCount (Z i) else 0) + ω * ((maxClock C op n - b i : ℕ) : ℝ)) =
      (Fintype.card ι : ℝ) * r₀ + ∑ i, (if C.IsBigComponent hk.le (Z i) then μ * boxCount (Z i) else 0) + ∑ i, ω * ((maxClock C op n - b i : ℕ) : ℝ) := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hs2 := sum_nonneg fun i (_ : i ∈ (univ : Finset ι)) ↦ hωb i
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  rw [hs1]
  linarith only [hsum, hmain, hs2, hcard, hbig, hιι, hωM]

end CreditData

end CoreLean.WilsonLoop

end
