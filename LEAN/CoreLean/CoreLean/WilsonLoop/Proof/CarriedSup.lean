module

public import CoreLean.RegularAverages
public import CoreLean.WilsonLoop.Proof.CrossWrapping
public import CoreLean.WilsonLoop.Proof.DressedLoopTail
public import CoreLean.WilsonLoop.Proof.GenerationConstant
public import CoreLean.WilsonLoop.Proof.InsertionTotal

/-!
# Carried groups in the supremum clause — [WL] `prop:carried-sup`

The sums are proved for arbitrary nonnegative sizes: Y at the present step and Z at production
(`DressedLoopForm.tsum_excess_le_of_sizes`, `DressedLoopForm.tsum_carried_le_of_sizes`,
`DressedLoopForm.tsum_sup_clause_le_of_sizes`). The theorems of `FullDressedLoopForm` are the case
of the step norm and the recorded size of one form. The general forms are meant to be used for two
tori with the pair norms of `eq:pair-norm` as sizes, as in the third step of
`prop:torus-consistency`(iii).

`tsum_excess_le` sums over the steps of production. The production input includes θ,
which `FullDressedLoopForm.madeWeight` alone omits. The set P is arbitrary. P may be the whole
deviation species: by the proof of [WL] `lem:cross-wrapping`(i), `eq:production-clause`
includes the groups made by the operation.

`tsum_carried_sup_le` adds the contribution of the real backgrounds, bounded by summation
by parts against the supremum at each level. `tsum_sup_clause_le` includes the new groups.
-/

@[expose] public section

open Finset Real
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {κ : Type*} [DecidableEq κ]
  {γ : κ → List (Bond C.size)} {d : κ → ℕ} {Λ : ℝ} {c : DressedLoopConstants Λ}
  {n k : ℕ} {hk : n ≤ C.k}

/-- Groups of P at the given traversal made strictly before order n ([WL] `eq:carried-sup`). -/
def carriedGroups (P : Set (TermGroup C γ hk)) (𝔫 : κ × ℕ) : Set (TermGroup C γ hk) :=
  {W | W ∈ P ∧ (W.1 : ℕ) + 1 < n ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ n)}

/-- The multiplier of the step norm in [WL] `eq:sup-clause`. -/
def DressedLoopForm.supMultiplier {t : CoreTerm C G n} (F : DressedLoopForm t γ (d := d))
    (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (F.θ W + supSizeRate * c.ν * W.2.size + extentRate c.ν Λ * W.extent))

/-- The weight of [WL] `eq:production-clause` with an arbitrary size Z in place of `S_W`.
For `Z = H.madeSize` it is `FullDressedLoopForm.productionMadeWeight`. -/
def DressedLoopForm.sizedProductionWeight {t : CoreTerm C G n} (H : DressedLoopForm t γ (d := d))
    (c : DressedLoopConstants Λ) (Z : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (H.θ W)) *
    (ENNReal.ofReal (exp (W.sizeWeight c.ν Λ) * W.2.domain.card) * Z W)

/-- For the recorded sizes `S_W`, `DressedLoopForm.sizedProductionWeight` is the weight of
[WL] `eq:production-clause`. -/
theorem FullDressedLoopForm.sizedProductionWeight_madeSize {t : CoreTerm C G n}
    (H : FullDressedLoopForm t γ (d := d)) (c : DressedLoopConstants Λ) :
    H.sizedProductionWeight c H.madeSize = H.productionMadeWeight c := rfl

/-- For the sizes at the production, `DressedLoopForm.sizedProductionWeight` is the weight of
[WL] `eq:production-clause` in the definition of a dressed loop. -/
theorem DressedLoopForm.sizedProductionWeight_productionSize {t : CoreTerm C G n}
    (H : DressedLoopForm t γ (d := d)) (c : DressedLoopConstants Λ) :
    H.sizedProductionWeight c H.productionSize = H.productionWeight c := by
  funext W
  rw [sizedProductionWeight, productionWeight, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← mul_assoc (exp _), ← exp_add]

/-- The summand of [WL] `eq:sup-clause` for a size Y is at most that of `eq:production-clause` for
a size Z which bounds it. This turns the production clause for Z at the present step into the
bound of the new groups in `DressedLoopForm.tsum_sup_clause_le_of_sizes`. -/
theorem DressedLoopForm.supMultiplier_mul_le_sizedProductionWeight {t : CoreTerm C G n}
    (H : DressedLoopForm t γ (d := d)) (c : DressedLoopConstants Λ)
    {Y Z : TermGroup C γ t.label.ord_le → ℝ≥0∞} {W : TermGroup C γ t.label.ord_le}
    (h : Y W ≤ Z W) : H.supMultiplier c W * Y W ≤ H.sizedProductionWeight c Z W := by
  have hℓ : (1 : ℝ) ≤ W.2.domain.card := by exact_mod_cast W.2.domain_nonempty.card_pos
  have hσ := exp_le_exp.mp (GenerationParams.exp_supSizeRate_le c.ν_pos W.2.size_nonneg)
  rw [sizedProductionWeight, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc,
    ← exp_add]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) h
  refine le_trans ?_ (le_mul_of_one_le_right (exp_pos _).le hℓ)
  rw [TermGroup.sizeWeight]
  exact exp_le_exp.mpr (by linarith)

/-- For the step norms, the weighted size is the summand of [WL] `eq:sup-clause`. -/
theorem DressedLoopForm.supMultiplier_mul_stepNorm {t : CoreTerm C G n}
    (H : DressedLoopForm t γ (d := d)) (c : DressedLoopConstants Λ) :
    (fun W ↦ H.supMultiplier c W * H.stepNorm W) = H.supWeight c := rfl

/-- The excess of [WL] `eq:carried-pointwise` for the group made at `W.1 + 1`. -/
def FullDressedLoopForm.excess {h : k + 1 ≤ C.k} (p : GenerationParams)
    (c : DressedLoopConstants Λ) (δ : TermGroup C γ h → ℝ) (y : TermGroup C γ h → ℝ≥0∞)
    (W : TermGroup C γ h) : ℝ≥0∞ :=
  ENNReal.ofReal (p.excessFactor C.L c.ν (k - W.1.val) W.2.size (δ W)) * y W

namespace DressedLoopForm

variable {t : CoreTerm C G (k + 1)} {H : DressedLoopForm t γ (d := d)}
  {P : Set (TermGroup C γ t.label.ord_le)} {𝔫 : κ × ℕ}
  {δ : TermGroup C γ t.label.ord_le → ℝ} {Y Z y y' : TermGroup C γ t.label.ord_le → ℝ≥0∞}
  {p : GenerationParams} {ρ : ℕ → ℝ} {CS : ℝ}

/-- [WL] `eq:generation-production` for a nonnegative size Z at production which bounds y.
The production clause at step j is assumed here for Z (expected from `eq:production-clause`). -/
theorem tsum_generation_production_le_of_sizes {j : ℕ} (hj : j ≤ k + 1) {B : ℝ}
    (hprod : ∀ 𝔪 : κ × ℕ, ∑' W,
      {W | W ∈ P ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) (.inl 𝔪)}.indicator
        (H.sizedProductionWeight c Z) W ≤ ENNReal.ofReal B)
    (hy : ∀ W ∈ P, W.1.val + 1 = j → 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1)) →
      y W ≤ Z W) :
    ∑' W, {W | W ∈ P ∧ W.1.val + 1 = j ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1))}.indicator
      (fun W ↦ ENNReal.ofReal (exp (H.θ W + W.sizeWeight c.ν Λ)) * y W) W ≤
        (C.L : ℝ≥0∞) ^ (k + 1 - j) * ENNReal.ofReal B := by
  refine TermGroup.tsum_generation_le hj hprod 𝔫 fun W hP he hn ↦ ?_
  have hℓ : (1 : ℝ) ≤ W.2.domain.card := by exact_mod_cast W.2.domain_nonempty.card_pos
  rw [sizedProductionWeight, exp_add, ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (le_mul_of_one_le_right (exp_pos _).le hℓ)) (hy W hP he hn))

variable (hy : ∀ W ∈ carriedGroups P 𝔫, y W ≤ Z W)
  (hδ : ∀ W ∈ carriedGroups P 𝔫,
    δ W ≤ 2 * p.U * ((C.L : ℝ) ^ (k - W.1.val))⁻¹ * W.2.size)

include hy hδ in
/-- The excess of one generation for the sizes y and Z, before changing ρ
([WL] `prop:carried-sup`). Assumed here are `hprod`, the production clause for Z at step j
(expected from `eq:production-clause`), `hy`, that Z bounds y, and `hδ`, the bound of the relative
sizes δ (expected from `eq:carried-sizes`). -/
theorem tsum_generation_excess_le_of_sizes {j : ℕ} (hj : j ≤ k) {B : ℝ}
    (hprod : ∀ 𝔪 : κ × ℕ, ∑' W,
      {W | W ∈ P ∧ W.IsMadeAtStep j
        ((Nat.le_succ_of_le hj).trans t.label.ord_le) (.inl 𝔪)}.indicator
        (H.sizedProductionWeight c Z) W ≤ ENNReal.ofReal B) :
    ∑' W, {W | W ∈ P ∧ W.1.val + 1 = j ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1))}.indicator
      (fun W ↦ H.supMultiplier c W * FullDressedLoopForm.excess p c δ y W) W ≤
        ENNReal.ofReal (p.generationFactor C.L c.ν (k + 1 - j) * B) := by
  let m := k + 1 - j
  let a := p.generationFactor C.L c.ν m / (C.L : ℝ) ^ m
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  have ha : 0 ≤ a := div_nonneg (p.generationFactor_nonneg c.ν_pos _) (by positivity)
  have hp := tsum_generation_production_le_of_sizes (H := H) (𝔫 := 𝔫) (y := y)
    (Nat.le_succ_of_le hj) hprod (fun W hP he hn ↦ hy W ⟨hP, by omega, hn⟩)
  refine le_trans ?_ ((mul_le_mul' (le_refl (ENNReal.ofReal a)) hp).trans ?_)
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun W ↦ ?_
    rw [← Set.indicator_mul_right _ (fun _ ↦ ENNReal.ofReal a)]
    refine Set.indicator_le_indicator' fun hW ↦ ?_
    obtain ⟨hP, he, hn⟩ := hW
    have hm : k - W.1.val = m := by dsimp [m]; omega
    have hd := hδ W ⟨hP, by omega, hn⟩
    rw [hm] at hd
    have h := p.exp_mul_excessFactor_le c.ν_pos hL m W.2.size_nonneg hd
    rw [supMultiplier, FullDressedLoopForm.excess, hm, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul ha]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [exp_add, exp_add, TermGroup.sizeWeight, exp_add, exp_add]
    have hv := mul_le_mul_of_nonneg_left h
      (mul_nonneg (exp_pos (H.θ W)).le (exp_pos (extentRate c.ν Λ * W.extent)).le)
    unfold a
    exact le_trans (le_of_eq (by ring)) (hv.trans_eq (by ring))
  · rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha (by positivity))]
    exact le_of_eq (by unfold a m; rw [div_mul_cancel₀ _ (by positivity)])

variable (hL : (1 + p.β₀) ^ 6 < C.L) (hCS : 0 ≤ CS) (hρ : 0 ≤ ρ (k + 1))
  (hratio : ∀ j ∈ Icc 1 k, ρ j ≤ (1 + p.β₀) ^ (6 * (k + 1 - j)) * ρ (k + 1))
  (hprod : ∀ j (hj : j ∈ Icc 1 k) (𝔪 : κ × ℕ), ∑' W,
    {W | W ∈ P ∧ W.IsMadeAtStep j
      ((Nat.le_succ_of_le (mem_Icc.mp hj).2).trans t.label.ord_le) (.inl 𝔪)}.indicator
      (H.sizedProductionWeight c Z) W ≤ ENNReal.ofReal (2 * CS * ρ j))

include hy hδ hL hCS hρ hratio hprod in
/-- Sum the excess over the generations in [WL] `eq:carried-sup`, for any size Z at production
which bounds y. Assumed here are `hprod`, the weighted clause for Z at earlier steps (expected from
`eq:production-clause`), `hy`, that Z bounds y, `hδ`, the bound of the relative sizes δ (expected
from `eq:carried-sizes`), and `hratio`, the ratio of the ρ of two steps (expected from
`eq:rho-ratio`). There is no recursive supremum bound among the hypotheses. -/
theorem tsum_excess_le_of_sizes :
    ∑' W, (carriedGroups P 𝔫).indicator
        (fun W ↦ H.supMultiplier c W * FullDressedLoopForm.excess p c δ y W) W ≤
      ENNReal.ofReal (2 * p.generationConstant C.L c.ν * CS * ρ (k + 1)) := by
  let A (j : ℕ) : Set (TermGroup C γ t.label.ord_le) :=
    {W | W ∈ P ∧ W.1.val + 1 = j ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1))}
  let f (i : ℕ) := p.generationTerm C.L c.ν (i + 1)
  have hf (i) : 0 ≤ f i := p.generationTerm_nonneg c.ν_pos _
  have hs : Summable f := (summable_nat_add_iff 1).2 (p.summable_generationTerm c.ν_pos hL)
  have hinj : Set.InjOn (fun j ↦ k - j) ↑(Icc 1 k) := by
    intro i hi j hj h
    have := (mem_Icc.mp hi).2
    have := (mem_Icc.mp hj).2
    dsimp only at h
    omega
  have hsum : ∑ j ∈ Icc 1 k, f (k - j) ≤ p.generationConstant C.L c.ν := by
    rw [← sum_image hinj]
    exact hs.sum_le_tsum _ (fun _ _ ↦ hf _)
  refine le_trans (ENNReal.tsum_indicator_le_sum_tsum_indicator (u := A)
    (g := fun _ W ↦ H.supMultiplier c W * FullDressedLoopForm.excess p c δ y W)
    (s := Icc 1 k) ?_) ?_
  · rintro W ⟨hP, hj, hn⟩
    exact ⟨_, mem_Icc.mpr ⟨Nat.le_add_left 1 W.1.val, Nat.le_of_lt_succ hj⟩,
      ⟨hP, rfl, hn⟩, le_rfl⟩
  calc
    _ ≤ ∑ j ∈ Icc 1 k, ENNReal.ofReal (f (k - j) * (2 * CS * ρ (k + 1))) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hjk := (mem_Icc.mp hj).2
      refine (tsum_generation_excess_le_of_sizes hy hδ hjk (hprod j hj)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hg := p.generationFactor_nonneg (L := C.L) c.ν_pos (k + 1 - j)
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hratio j hj) (by positivity : 0 ≤ 2 * CS)) hg).trans_eq ?_
      unfold f GenerationParams.generationTerm
      rw [show k - j + 1 = k + 1 - j by omega]
      ring
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (hf _) (by positivity)),
        ← sum_mul]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hsum
        (by positivity : 0 ≤ 2 * CS * ρ (k + 1))).trans_eq (by ring))

include hy hδ hL hCS hρ hratio hprod in
/-- [WL] `eq:carried-sup` for arbitrary sizes: Y at the present step and Z at production, with
`D = C_χ ρ̃_{k+1} δ̄*`. Assumed here are:
* `hstep`, the bound of one carried group (expected from `prop:one-carried`);
* `hprod`, the production clause for Z (expected from `eq:production-clause`), and `hy`, that Z
  bounds y;
* `hdev`, the bound of the real part y' (expected from `eq:tail-clause`);
* `hδ`, the bound of the relative sizes δ (expected from `eq:carried-sizes`);
* `hratio`, the ratio of the ρ of two steps (expected from `eq:rho-ratio`).

The sizes may be the pair norms of `eq:pair-norm`, as in the third step of [WL]
`prop:torus-consistency`(iii). -/
theorem tsum_carried_le_of_sizes {D : ℝ} (hD : 0 ≤ D)
    (hstep : ∀ W ∈ carriedGroups P 𝔫, Y W ≤ 2 * y' W + FullDressedLoopForm.excess p c δ y W)
    (hdev : ∑' W, (carriedGroups P 𝔫).indicator (fun W ↦ H.supMultiplier c W * y' W) W ≤
      ENNReal.ofReal D) :
    ∑' W, (carriedGroups P 𝔫).indicator (fun W ↦ H.supMultiplier c W * Y W) W ≤
      ENNReal.ofReal (2 * D + 2 * p.generationConstant C.L c.ν * CS * ρ (k + 1)) := by
  have hexc := tsum_excess_le_of_sizes hy hδ hL hCS hρ hratio hprod
  have := p.generationConstant_nonneg (L := C.L) c.ν_pos
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  refine le_trans ?_ (add_le_add (mul_le_mul' le_rfl hdev) hexc)
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun W ↦ ?_
  by_cases hW : W ∈ carriedGroups P 𝔫
  · simp only [Set.indicator_of_mem hW]
    exact (mul_le_mul' (le_refl (H.supMultiplier c W)) (hstep W hW)).trans_eq
      (by rw [mul_add, mul_left_comm])
  · rw [Set.indicator_of_notMem hW]
    exact zero_le

/-- The last step of [WL] `eq:sup-clause` for an arbitrary size Y: the carried groups and the groups
made at the current step together. This does not prove the clause outright. Assumed here are `hold`,
the sum over the carried groups (the conclusion of `DressedLoopForm.tsum_carried_le_of_sizes`),
`hnew`, the sum over the new groups (expected from `eq:production-clause` at the present step, by
`DressedLoopForm.supMultiplier_mul_le_sizedProductionWeight`), and `hsmall`, the smallness
`2 D ≤ ρ_{k+1}` of the deviation contribution (expected from `eq:deviation-scaling`). -/
theorem tsum_sup_clause_le_of_sizes {D : ℝ} (hCS : 0 ≤ CS) (hρ : 0 ≤ ρ (k + 1))
    (hsmall : 2 * D ≤ ρ (k + 1))
    (hold : ∑' W, (carriedGroups P 𝔫).indicator (fun W ↦ H.supMultiplier c W * Y W) W ≤
      ENNReal.ofReal (2 * D + 2 * p.generationConstant C.L c.ν * CS * ρ (k + 1)))
    (hnew : ∑' W, {W | W ∈ P ∧ W.IsMadeAt (.inl 𝔫)}.indicator
      (fun W ↦ H.supMultiplier c W * Y W) W ≤ ENNReal.ofReal (2 * CS * ρ (k + 1))) :
    ∑' W, {W | W ∈ P ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1))}.indicator
        (fun W ↦ H.supMultiplier c W * Y W) W ≤
      ENNReal.ofReal (p.supConstant C.L c.ν CS * ρ (k + 1)) := by
  have := p.generationConstant_nonneg (L := C.L) c.ν_pos
  have h := hold.trans (ENNReal.ofReal_le_ofReal (add_le_add_left hsmall _))
  refine le_trans ?_ ((add_le_add h hnew).trans ?_)
  · rw [← tsum_add]
    refine tsum_le_tsum fun W ↦ ?_
    by_cases hW : W ∈ {W | W ∈ P ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1))}
    · rw [Set.indicator_of_mem hW]
      rcases lt_or_eq_of_le (show W.1.val + 1 ≤ k + 1 from W.1.isLt) with hj | hj
      · rw [Set.indicator_of_mem (show W ∈ carriedGroups P 𝔫 from ⟨hW.1, hj, hW.2⟩)]
        exact le_self_add
      · rw [Set.indicator_of_mem (show W ∈ {W | W ∈ P ∧ W.IsMadeAt (.inl 𝔫)} from
          ⟨hW.1, hj, hW.2⟩)]
        exact le_add_self
    · rw [Set.indicator_of_notMem hW]
      exact zero_le
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by unfold GenerationParams.supConstant; ring))

end DressedLoopForm

namespace FullDressedLoopForm

variable {t : CoreTerm C G (k + 1)} {H : FullDressedLoopForm t γ (d := d)}
  {P : Set (TermGroup C γ t.label.ord_le)} {𝔫 : κ × ℕ}
  {δ : TermGroup C γ t.label.ord_le → ℝ} {y y' : TermGroup C γ t.label.ord_le → ℝ≥0∞}
  {p : GenerationParams} {ρ : ℕ → ℝ} {CS : ℝ}

/-- [WL] `eq:generation-production`. Remove the factor ℓ_W and use the production size. -/
theorem tsum_generation_production_le {j : ℕ} (hj : j ≤ k + 1) {B : ℝ}
    (hprod : ∀ 𝔪 : κ × ℕ, ∑' W,
      {W | W ∈ P ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) (.inl 𝔪)}.indicator
        (fun W ↦ ENNReal.ofReal (exp (H.θ W)) * H.madeWeight c W) W ≤ ENNReal.ofReal B)
    (hy : ∀ W ∈ P, W.1.val + 1 = j → 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1)) →
      y W ≤ H.madeSize W) :
    ∑' W, {W | W ∈ P ∧ W.1.val + 1 = j ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1))}.indicator
      (fun W ↦ ENNReal.ofReal (exp (H.θ W + W.sizeWeight c.ν Λ)) * y W) W ≤
        (C.L : ℝ≥0∞) ^ (k + 1 - j) * ENNReal.ofReal B :=
  DressedLoopForm.tsum_generation_production_le_of_sizes hj hprod hy

variable (hy : ∀ W ∈ carriedGroups P 𝔫, y W ≤ H.madeSize W)
  (hδ : ∀ W ∈ carriedGroups P 𝔫,
    δ W ≤ 2 * p.U * ((C.L : ℝ) ^ (k - W.1.val))⁻¹ * W.2.size)

include hy hδ in
/-- The excess of one generation, before changing ρ ([WL] `prop:carried-sup`). -/
theorem tsum_generation_excess_le {j : ℕ} (hj : j ≤ k) {B : ℝ}
    (hprod : ∀ 𝔪 : κ × ℕ, ∑' W,
      {W | W ∈ P ∧ W.IsMadeAtStep j
        ((Nat.le_succ_of_le hj).trans t.label.ord_le) (.inl 𝔪)}.indicator
        (fun W ↦ ENNReal.ofReal (exp (H.θ W)) * H.madeWeight c W) W ≤ ENNReal.ofReal B) :
    ∑' W, {W | W ∈ P ∧ W.1.val + 1 = j ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1))}.indicator
      (fun W ↦ H.supMultiplier c W * excess p c δ y W) W ≤
        ENNReal.ofReal (p.generationFactor C.L c.ν (k + 1 - j) * B) :=
  DressedLoopForm.tsum_generation_excess_le_of_sizes hy hδ hj hprod

variable (hL : (1 + p.β₀) ^ 6 < C.L) (hCS : 0 ≤ CS) (hρ : 0 ≤ ρ (k + 1))
  (hratio : ∀ j ∈ Icc 1 k, ρ j ≤ (1 + p.β₀) ^ (6 * (k + 1 - j)) * ρ (k + 1))
  (hprod : ∀ j (hj : j ∈ Icc 1 k) (𝔪 : κ × ℕ), ∑' W,
    {W | W ∈ P ∧ W.IsMadeAtStep j
      ((Nat.le_succ_of_le (mem_Icc.mp hj).2).trans t.label.ord_le) (.inl 𝔪)}.indicator
      (fun W ↦ ENNReal.ofReal (exp (H.θ W)) * H.madeWeight c W) W ≤
        ENNReal.ofReal (2 * CS * ρ j))

include hy hδ hL hCS hρ hratio hprod in
/-- Sum the excess over the generations in [WL] `eq:carried-sup`. The only production
hypothesis is the weighted clause at earlier steps, without any recursive supremum bound. -/
theorem tsum_excess_le :
    ∑' W, (carriedGroups P 𝔫).indicator (fun W ↦ H.supMultiplier c W * excess p c δ y W) W ≤
      ENNReal.ofReal (2 * p.generationConstant C.L c.ν * CS * ρ (k + 1)) :=
  DressedLoopForm.tsum_excess_le_of_sizes hy hδ hL hCS hρ hratio hprod

include hy hδ hL hCS hρ hratio hprod in
/-- [WL] `eq:carried-sup`, with `D = C_χ ρ̃_{k+1} δ̄*`. The three cases of `prop:one-carried`
supply the pointwise input. At the trivial reference point the real part vanishes. -/
theorem tsum_carried_sup_le {D : ℝ} (hD : 0 ≤ D)
    (hstep : ∀ W ∈ carriedGroups P 𝔫, H.stepNorm W ≤ 2 * y' W + excess p c δ y W)
    (hdev : ∑' W, (carriedGroups P 𝔫).indicator (fun W ↦ H.supMultiplier c W * y' W) W ≤
      ENNReal.ofReal D) :
    ∑' W, (carriedGroups P 𝔫).indicator (H.supWeight c) W ≤
      ENNReal.ofReal (2 * D + 2 * p.generationConstant C.L c.ν * CS * ρ (k + 1)) := by
  rw [← H.supMultiplier_mul_stepNorm]
  exact DressedLoopForm.tsum_carried_le_of_sizes hy hδ hL hCS hρ hratio hprod hD hstep hdev

/-- The whole [WL] `eq:sup-clause`, adding the groups made at the current step and
using the smallness of the deviation contribution. -/
theorem tsum_sup_clause_le {D : ℝ} (hCS : 0 ≤ CS) (hρ : 0 ≤ ρ (k + 1)) (hsmall : 2 * D ≤ ρ (k + 1))
    (hold : ∑' W, (carriedGroups P 𝔫).indicator (H.supWeight c) W ≤
      ENNReal.ofReal (2 * D + 2 * p.generationConstant C.L c.ν * CS * ρ (k + 1)))
    (hnew : ∑' W, {W | W ∈ P ∧ W.IsMadeAt (.inl 𝔫)}.indicator (H.supWeight c) W ≤
      ENNReal.ofReal (2 * CS * ρ (k + 1))) :
    ∑' W, {W | W ∈ P ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1))}.indicator (H.supWeight c) W ≤
      ENNReal.ofReal (p.supConstant C.L c.ν CS * ρ (k + 1)) := by
  rw [← H.supMultiplier_mul_stepNorm] at hold hnew ⊢
  exact DressedLoopForm.tsum_sup_clause_le_of_sizes hCS hρ hsmall hold hnew

end FullDressedLoopForm

/-- Take the supremum of each maximum separately in [WL] `eq:carried-sup`. -/
def supDeviationLevel [NeZero n] (Ω S : Finset (Site n)) (s R₀ : ℕ)
    (𝒰 : Set (GField G n)) (r : ℕ) : ℝ :=
  ⨆ U : 𝒰, deviationLevel Ω S s R₀ U.val r

/-- The levels of [WL] `eq:carried-pointwise` are bounded by unitarity, monotone
and zero at zero, also for an empty family of backgrounds. -/
theorem supDeviationLevel_spec [NeZero n] (Ω S : Finset (Site n)) (s R₀ : ℕ)
    (𝒰 : Set (GField G n)) :
    Monotone (supDeviationLevel Ω S s R₀ 𝒰) ∧ supDeviationLevel Ω S s R₀ 𝒰 0 = 0 ∧
    BddAbove (Set.range (supDeviationLevel Ω S s R₀ 𝒰)) ∧
    ∀ (U : 𝒰) r, deviationLevel Ω S s R₀ U.val r ≤ supDeviationLevel Ω S s R₀ 𝒰 r := by
  let I : Matrix (Fin N) (Fin N) ℂ := 1
  have hI : 0 ≤ hs I + hs I := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hbound (U : 𝒰) (r) : deviationLevel Ω S s R₀ U.val r ≤ hs I + hs I := by
    refine (deviationLevel_le ..).trans (maxPlaqDev_le hI fun p _ ↦ ?_)
    rw [coe_plaqDev]
    refine (RegularAverages.hs_sub_le' _ _).trans (add_le_add ?_ le_rfl)
    have h := hs_unitary_mul _ 1 1
      (G.unitary _ (U.val.hol_mem (plaqPath p.2.1 p.2.2 p.1))) (one_mem _)
    rw [mul_one, mul_one] at h
    exact h.le
  have hle (U : 𝒰) r : deviationLevel Ω S s R₀ U.val r ≤ supDeviationLevel Ω S s R₀ 𝒰 r :=
    le_ciSup (f := fun V : 𝒰 ↦ deviationLevel Ω S s R₀ V.val r)
      ⟨_, Set.forall_mem_range.mpr (fun V ↦ hbound V r)⟩ U
  have hn (r) : 0 ≤ supDeviationLevel Ω S s R₀ 𝒰 r :=
    Real.iSup_nonneg fun _ ↦ deviationLevel_nonneg ..
  refine ⟨fun i j hij ↦ Real.iSup_le (fun U ↦
    (monotone_deviationLevel _ _ _ _ _ hij).trans (hle U _)) (hn _), ?_, ?_, hle⟩
  · exact le_antisymm (Real.iSup_le (fun _ ↦ (deviationLevel_zero ..).le) le_rfl) (hn _)
  · exact ⟨_, Set.forall_mem_range.mpr fun r ↦ Real.iSup_le (fun U ↦ hbound U r) hI⟩

/-- The deviation quantity of [WL] `eq:carried-sup` for a family of level bounds m. -/
def levelDeviation (η : ℝ) (s : ℕ) (m : ℕ → ℝ) : ℝ :=
  (s : ℝ) ^ 2 * ∑' r, tailWeight η r * m r

namespace DressedLoopForm

variable {t : CoreTerm C G n} {F : DressedLoopForm t γ (d := d)} {𝔫 : κ × ℕ}
  {A : Set (TermGroup C γ t.label.ord_le)} {b : DressedLoopBounds}
  (hΛ : 0 < Λ) (hb : 0 ≤ b.devCoeff)
  (hc : ∀ W ∈ A, 0 ≤ F.perInsertionCoeff W)
  (hs : Summable (A.indicator (F.tailCoeff c)))
  (htail : ∀ r : ℕ, 1 ≤ r →
    ∑' W, {W | W ∈ A ∧ r ≤ W.stepReachIndex (C.L ^ n) 𝔫}.indicator (F.tailCoeff c) W ≤
      b.devCoeff * ((C.L ^ n : ℕ) : ℝ) ^ 2 * tailSum c.tailRate r)

include hΛ hb hc hs htail in
/-- Summation by parts for [WL] `eq:carried-pointwise`. The per-insertion comparison
is written with the common size and extent weights on both sides. -/
theorem tsum_supMultiplier_le_of_tail {m : ℕ → ℝ} (hm : Monotone m) (hm0 : m 0 = 0)
    (hB : BddAbove (Set.range m)) {y : TermGroup C γ t.label.ord_le → ℝ≥0∞}
    (hy : ∀ W ∈ A, ENNReal.ofReal (exp (F.θ W + W.sizeWeight c.ν Λ)) * y W ≤
      ENNReal.ofReal (F.tailCoeff c W * m (W.stepReachIndex (C.L ^ n) 𝔫))) :
    ∑' W, A.indicator (fun W ↦ F.supMultiplier c W * y W) W ≤
      ENNReal.ofReal (b.devCoeff * levelDeviation c.tailRate (C.L ^ n) m) := by
  let τ := fun W : TermGroup C γ t.label.ord_le ↦ W.stepReachIndex (C.L ^ n) 𝔫
  let β := A.indicator (F.tailCoeff c)
  have hβ : 0 ≤ β := fun W ↦ Set.indicator_nonneg (fun W hW ↦ tailCoeff_nonneg (hc W hW)) W
  obtain ⟨B, hB⟩ := hB
  have hmb (r) : m r ≤ B := hB (Set.mem_range_self _)
  have hm' (r) : 0 ≤ m r := hm0 ▸ hm (Nat.zero_le r)
  have hη := c.tailRate_pos hΛ
  have hw := summable_tailWeight hη
  have hwm : Summable fun r ↦ tailWeight c.tailRate r * m r :=
    Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (tailWeight_nonneg _ _) (hm' _))
      (fun r ↦ mul_le_mul_of_nonneg_left (hmb _) (tailWeight_nonneg _ _)) (hw.mul_right B)
  have hn (W) : 0 ≤ β W * m (τ W) := mul_nonneg (hβ W) (hm' _)
  have hs' : Summable fun W ↦ β W * m (τ W) :=
    Summable.of_nonneg_of_le hn (fun W ↦ mul_le_mul_of_nonneg_left (hmb _) (hβ W))
      (hs.mul_right B)
  rw [levelDeviation, ← mul_assoc]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (tsum_mul_le_of_tail_le (τ := τ) hβ hs (tailWeight_nonneg _) hw hm hm0 hwm
      (by positivity) ?_))
  · rw [ENNReal.ofReal_tsum_of_nonneg hn hs']
    refine tsum_le_tsum fun W ↦ ?_
    by_cases hW : W ∈ A
    · rw [Set.indicator_of_mem hW, show β W = F.tailCoeff c W from Set.indicator_of_mem hW _]
      refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) (hy W hW)
      rw [TermGroup.sizeWeight, ← add_assoc]
      exact exp_le_exp.mpr (add_le_add_left (add_le_add_right
        (exp_le_exp.mp (GenerationParams.exp_supSizeRate_le c.ν_pos W.2.size_nonneg)) _) _)
    · rw [Set.indicator_of_notMem hW]
      exact zero_le
  · intro r hr
    refine le_of_eq_of_le (tsum_congr fun W ↦ ?_) (htail r hr)
    simp only [β, Set.indicator_indicator]
    congr 1
    ext W
    simp [τ, and_comm]

include hΛ hb hc hs htail in
/-- Real-background contribution in [WL] `prop:carried-sup`, before the factor two.
The trivial reference contributes zero and need not belong to 𝒰. -/
theorem tsum_supMultiplier_le_of_perInsertion (hA : A ⊆ F.deviationGroups 𝔫)
    (hΩ : ∀ W ∈ A, ∀ q ∈ W.2.traversals C.M, W.comparisonRegion q ⊆ t.label.Ω n)
    {𝒰 : Set (GField G C.size)} {y : 𝒰 → TermGroup C γ t.label.ord_le → ℝ}
    (hy : ∀ U W, W ∈ A → ∀ q ∈ W.2.traversals C.M,
      exp (F.θ W) * y U W ≤ F.perInsertionCoeff W * W.insertionDeviation q U.val) :
    ∑' W, A.indicator (fun W ↦ F.supMultiplier c W * ⨆ U, ENNReal.ofReal (y U W)) W ≤
      ENNReal.ofReal (b.devCoeff * levelDeviation c.tailRate (C.L ^ n)
        (supDeviationLevel (t.label.Ω n) (traversalSites γ (C.L ^ n) 𝔫)
          (C.L ^ n) (boxConstant * C.M) 𝒰)) := by
  obtain ⟨hm, hz, hB, hle⟩ := supDeviationLevel_spec (t.label.Ω n)
    (traversalSites γ (C.L ^ n) 𝔫) (C.L ^ n) (boxConstant * C.M) 𝒰
  refine tsum_supMultiplier_le_of_tail hΛ hb hc hs htail hm hz hB fun W hW ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun U ↦ ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal ((weight_mul_le_tailCoeff_mul_deviationLevel
    (hA hW) (hc W hW) (hΩ W hW) (hy U W hW)).trans
      (mul_le_mul_of_nonneg_left (hle U _) (tailCoeff_nonneg (hc W hW))))

end DressedLoopForm

end CoreLean.WilsonLoop
