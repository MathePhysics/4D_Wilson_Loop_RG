module

public import CoreLean.WilsonLoop.Proof.AmplitudeRatio
public import CoreLean.WilsonLoop.Proof.RegionAttachment
import CoreLean.WilsonLoop.Proof.DressedLoopTail

/-!
# Contraction of the carried deviation tails

## Main statements

* `DressedLoopForm.IsDressed.tsum_carriedTail_le` transfers the tail clause to a traversal
  of the next step. It gives summability and the estimate for every subset of the tail.
* `ParameterConstants.TubeSetting.tsum_carriedTail_runBounds_le` measures this sum in
  the units of the next step, with contraction factor `L⁻¹ (1 + β₀)⁸`.
* `tsum_carriedTail_add_made_le` preserves `Cχ` when the new groups, including any operation
  contribution, satisfy the bound with constant `Cχ / 2`. `Cχ_mul_tailUnit` rewrites the
  result in the form of the tail clause of `runBounds`.
* `deviation_recursion_le` gives the uniform constant starting from the empty family of groups.

## Implementation notes

The finite cover only needs one suitable subtraversal for each group. We sum in `ℝ≥0∞`
before returning to real coefficients. The carried and made groups retain their own
index types in the disjoint sum.

## References

[WL] `prop:carried-real`(ii), `eq:contraction-first`, `eq:rho-ratio`, `eq:new-tail`,
`eq:deviation-recursion`, `eq:recursion-fixed-point`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N k : ℕ} {G : GaugeGroup N} {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  {π : ∀ i, UnitaryRep G (d i)} {Λ : ℝ} {a : ℂ} {hG : G.LieInput}

section Cover

variable {C : CubeSystem} {γ : κ → List (Bond C.size)} {t : CoreTerm C G k}
  {F : DressedLoopForm t γ (d := d)} {c : DressedLoopConstants Λ} {b : DressedLoopBounds}

/-- Every traversal of a group at scale `L ^ m` has reach at least one, the first
threshold of [WL] `eq:tail-clause`. -/
theorem TermGroup.one_le_stepReachIndex {hk : k ≤ C.k} (W : TermGroup C γ hk)
    {m : ℕ} {𝔫 : κ × ℕ} (h : 𝔫 ∈ W.2.traversalsAt (C.L ^ m)) :
    1 ≤ W.stepReachIndex (C.L ^ m) 𝔫 := by
  have hR : 0 < boxConstant * C.M * C.L ^ m := by
    have := C.L_pos
    unfold boxConstant CubeSystem.M
    positivity
  exact (W.2.stepReachIndex_spec
    (InsertionGroup.traversalSites_nonempty_of_mem_traversalsAt h) hR).1

namespace DressedLoopForm

/-- The old deviation groups counted in [WL] `eq:contraction-first`, before restricting
to the ones left alone by the step. -/
def carriedTail (F : DressedLoopForm t γ (d := d)) (𝔫 : κ × ℕ) (r : ℕ) :
    Set (TermGroup C γ t.label.ord_le) :=
  {W | F.IsDeviationSpecies W ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1)) ∧
    r ≤ W.stepReachIndex (C.L ^ (k + 1)) 𝔫}

@[simp]
theorem mem_carriedTail {𝔫 : κ × ℕ} {r : ℕ} {W : TermGroup C γ t.label.ord_le} :
    W ∈ F.carriedTail 𝔫 r ↔ F.IsDeviationSpecies W ∧
      𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1)) ∧ r ≤ W.stepReachIndex (C.L ^ (k + 1)) 𝔫 := by
  rfl

/-- At threshold one the carried tail includes every old deviation group meeting
the traversal, as in [WL] `eq:tail-clause`. -/
theorem carriedTail_one (F : DressedLoopForm t γ (d := d)) (𝔫 : κ × ℕ) :
    F.carriedTail 𝔫 1 =
      {W | F.IsDeviationSpecies W ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ (k + 1))} := by
  ext W
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, W.one_le_stepReachIndex h.2⟩⟩

/-- [WL] `eq:contraction-first` in the units of the preceding step. Take `A` to be
the full tail or any subfamily, for example the groups untouched by the step. -/
theorem IsDressed.tsum_carriedTail_le [Fintype κ] (h : F.IsDressed π c b a hG)
    (𝔫 : κ × ℕ) {r : ℕ} (hr : 1 ≤ r) {A : Set (TermGroup C γ t.label.ord_le)}
    (hA : A ⊆ F.carriedTail 𝔫 r) :
    Summable (A.indicator (F.tailCoeff c)) ∧
      ∑' W, A.indicator (F.tailCoeff c) W ≤
        C.L * b.devCoeff * ((C.L ^ k : ℕ) : ℝ) ^ 2 * tailSum c.tailRate r := by
  let I := Ico (𝔫.2 * C.L) (𝔫.2 * C.L + C.L)
  let U (i : ℕ) := {W | W ∈ F.deviationGroups (𝔫.1, i) ∧
    r ≤ W.stepReachIndex (C.L ^ k) (𝔫.1, i)}
  let B := b.devCoeff * ((C.L ^ k : ℕ) : ℝ) ^ 2 * tailSum c.tailRate r
  have hU (i : ℕ) : ∀ W, 0 ≤ (U i).indicator (F.tailCoeff c) W :=
    Set.indicator_nonneg fun W hW ↦ tailCoeff_nonneg (h.perInsertionCoeff_nonneg W hW.1.1)
  have hs (i : ℕ) : Summable ((U i).indicator (F.tailCoeff c)) := by
    have hsub : U i ⊆ F.deviationGroups (𝔫.1, i) := fun _ hW ↦ hW.1
    simpa only [Set.indicator_indicator, Set.inter_eq_self_of_subset_left hsub] using
      (h.summable_tailCoeff (𝔫.1, i)).indicator (U i)
  have hB : 0 ≤ B := (tsum_nonneg (hU 0)).trans (h.tsum_tailCoeff_le _ r hr)
  have hsum : ∑' W, ENNReal.ofReal (A.indicator (F.tailCoeff c) W) ≤
      ENNReal.ofReal (C.L * B) := by
    let w := ENNReal.ofReal ∘ F.tailCoeff c
    calc
      _ = ∑' W, A.indicator w W := by
        rw [show A.indicator w = _ from Set.indicator_comp_of_zero ENNReal.ofReal_zero]
        rfl
      _ ≤ ∑ i ∈ I, ∑' W, (U i).indicator w W := by
        refine ENNReal.tsum_indicator_le_sum_tsum_indicator fun W hW ↦ ?_
        obtain ⟨hdev, hp, ht⟩ := hA hW
        obtain ⟨i, hi, hm, hle⟩ := W.exists_mem_Ico_stepReachIndex_le hp
        exact ⟨i, hi, ⟨⟨hdev, hm⟩, ht.trans hle⟩, le_rfl⟩
      _ ≤ ∑ _i ∈ I, ENNReal.ofReal B := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [show (U i).indicator w = _ from Set.indicator_comp_of_zero ENNReal.ofReal_zero,
          Function.comp_def, ← ENNReal.ofReal_tsum_of_nonneg (hU i) (hs i)]
        exact ENNReal.ofReal_le_ofReal (h.tsum_tailCoeff_le _ r hr)
      _ = _ := by simp [I, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have h0 : ∀ W, 0 ≤ A.indicator (F.tailCoeff c) W :=
    Set.indicator_nonneg fun W hW ↦ tailCoeff_nonneg (h.perInsertionCoeff_nonneg W (hA hW).1)
  refine ⟨ENNReal.summable_of_tsum_ofReal_ne_top h0 (hsum.trans_lt ENNReal.ofReal_lt_top).ne,
    (ENNReal.tsum_le_of_tsum_ofReal_le h0 (by positivity) hsum).trans_eq ?_⟩
  simp only [B, mul_assoc]

end DressedLoopForm

end Cover

/-! ### The scalar recursion -/

/-- One step of [WL] `eq:recursion-fixed-point`. The sign of the multiplier allows
substitution of the upper bound for the previous constant. -/
theorem deviation_recursion_step {u v B a : ℝ} (h : v ≤ B + a * u)
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hu : u ≤ 2 * B) (hB : 0 ≤ B) :
    v ≤ 2 * B := by
  have hmul := mul_le_mul hu ha.2 ha.1 (by positivity)
  linarith

/-- [WL] `eq:deviation-recursion` from step zero, allowing a varying multiplier. -/
theorem deviation_recursion_le {u a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h₀ : u 0 = 0)
    (ha : ∀ n < k, a n ∈ Set.Icc (0 : ℝ) (1 / 2))
    (h : ∀ n < k, u (n + 1) ≤ B + a n * u n) : u k ≤ 2 * B := by
  induction k with
  | zero => rw [h₀]; positivity
  | succ k ih =>
    exact deviation_recursion_step (h k (Nat.lt_succ_self k)) (ha k (Nat.lt_succ_self k))
      (ih (fun n hn ↦ ha n (by omega)) (fun n hn ↦ h n (by omega))) hB

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {x : ℕ → ℝ}
  {c : DressedRunConstants Λ PC.A₁ PC.p₀} {j₀ : ℕ} {E : Ensemble (S.cubeSystem.cellNum j₀) G}
  {t : CoreTerm S.cubeSystem G k} {γ : κ → List (Bond S.cubeSystem.size)}
  {F : DressedLoopForm t γ (d := d)}

/-- The multiplier in [WL] `eq:deviation-recursion`. The bound of three at stage zero
gives the appendix estimate `(1 + β₀)⁸ ≤ L/4` when `12 ≤ L`. -/
theorem deviation_factor_mem_Icc (hPC : PC.toConstructionExponents.IsStageZero) (hL : 12 ≤ L) :
    (L : ℝ)⁻¹ * (1 + PC.β₀) ^ 8 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hL' : (12 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨by positivity, (inv_mul_le_iff₀ (by linarith : (0 : ℝ) < L)).2 ?_⟩
  exact hPC.one_add_β₀_pow_le.trans (by linarith)

/-- The factor multiplying the deviation constant in [WL] `eq:tail-clause` at step `k`. -/
def tailUnit (S : PC.TubeSetting) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
    (x : ℕ → ℝ) (k r : ℕ) : ℝ :=
  S.rhoTilde c.params x k * ((L : ℝ) ^ k) ^ 2 * tailSum c.tailRate r

/-- The scale factor in [WL] `eq:tail-clause` is nonnegative at all thresholds. -/
theorem tailUnit_nonneg (S : PC.TubeSetting) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
    (x : ℕ → ℝ) (hk : k ≤ S.k) (r : ℕ) : 0 ≤ S.tailUnit c x k r := by
  exact mul_nonneg (mul_nonneg (S.rhoTilde_nonneg c.params x hk) (sq_nonneg _))
    (tailSum_nonneg _ _)

variable (E) in
/-- [WL] `eq:tail-clause` with constant `Cχ`, in the form used by
`DressedLoopForm.IsDressed.tsum_tailCoeff_le` for the bounds of a run. -/
theorem Cχ_mul_tailUnit {r : ℕ} :
    c.Cχ * S.tailUnit c x k r =
      (S.runBounds c x E k).devCoeff * ((S.cubeSystem.L ^ k : ℕ) : ℝ) ^ 2 *
        tailSum c.tailRate r := by
  rw [cubeSystem_L, Nat.cast_pow, runBounds_devCoeff, mul_div_assoc, tailUnit, rhoTilde]
  ring

/-- [WL] `eq:contraction-first` and `eq:rho-ratio` in the units of step `k + 1`.
The factor `L` counting subtraversals cancels one of the two powers of the scale. -/
theorem tsum_carriedTail_runBounds_le
    [Fintype κ] (h : F.IsDressed π c.toDressedLoopConstants (S.runBounds c x E k) a hG)
    (hx : S.tube.IsHistory S.K (k + 1) x) (hq : 0 ≤ PC.q₀) (hk : k + 1 ≤ S.k)
    (𝔫 : κ × ℕ) {r : ℕ} (hr : 1 ≤ r) {A : Set (TermGroup S.cubeSystem γ t.label.ord_le)}
    (hA : A ⊆ F.carriedTail 𝔫 r) :
    Summable (A.indicator (F.tailCoeff c.toDressedLoopConstants)) ∧
      ∑' W, A.indicator (F.tailCoeff c.toDressedLoopConstants) W ≤
        (L : ℝ)⁻¹ * (1 + PC.β₀) ^ 8 * c.Cχ * S.tailUnit c x (k + 1) r := by
  obtain ⟨hs, hsum⟩ := h.tsum_carriedTail_le 𝔫 hr hA
  refine ⟨hs, hsum.trans ?_⟩
  rw [cubeSystem_L, Nat.cast_pow, runBounds_devCoeff, mul_div_assoc]
  have hρ := rhoTilde_le_mul_succ c.params hx hq le_rfl hk
  have ht := tailSum_nonneg c.tailRate r
  have hχ := c.Cχ_nonneg
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ hχ)
      (Nat.cast_nonneg L)) (sq_nonneg _)) ht).trans_eq ?_
  have hL : 0 < (L : ℝ) := by exact_mod_cast (by have := PC.three_le_L; omega : 0 < L)
  rw [tailUnit, pow_succ]
  field_simp
  ring

/-- [WL] `eq:deviation-recursion`, `eq:recursion-fixed-point`. The disjoint sum of the
carried and made groups at a traversal and threshold satisfies the tail bound with the
same constant `Cχ`. Summability and the bound with constant `Cχ / 2` are assumed here for
all made groups together (expected from `eq:new-tail` and `sec:large-field-step`, including
any groups made by the operation). -/
theorem tsum_carriedTail_add_made_le
    [Fintype κ] (h : F.IsDressed π c.toDressedLoopConstants (S.runBounds c x E k) a hG)
    (hx : S.tube.IsHistory S.K (k + 1) x) (hPC : PC.toConstructionExponents.IsStageZero)
    (hk : k + 1 ≤ S.k) (hL : 12 ≤ L) (𝔫 : κ × ℕ) {r : ℕ} (hr : 1 ≤ r)
    {A : Set (TermGroup S.cubeSystem γ t.label.ord_le)} (hA : A ⊆ F.carriedTail 𝔫 r)
    {ι : Type*} {made : Set ι} {w : ι → ℝ} (hs : Summable (made.indicator w))
    (hm : ∑' i, made.indicator w i ≤ c.Cχ / 2 * S.tailUnit c x (k + 1) r) :
    Summable (Sum.elim (A.indicator (F.tailCoeff c.toDressedLoopConstants)) (made.indicator w)) ∧
    ∑' i, Sum.elim (A.indicator (F.tailCoeff c.toDressedLoopConstants)) (made.indicator w) i ≤
      c.Cχ * S.tailUnit c x (k + 1) r := by
  obtain ⟨hsc, hc⟩ := tsum_carriedTail_runBounds_le h hx hPC.q₀_pos.le hk 𝔫 hr hA
  have hsum := HasSum.sum (f := Sum.elim
    (A.indicator (F.tailCoeff c.toDressedLoopConstants)) (made.indicator w)) hsc.hasSum hs.hasSum
  refine ⟨hsum.summable, hsum.tsum_eq.le.trans ((add_le_add hc hm).trans ?_)⟩
  rw [add_comm, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (S.tailUnit_nonneg c x hk r)
  have htwo := mul_div_cancel₀ c.Cχ (two_ne_zero : (2 : ℝ) ≠ 0)
  exact (deviation_recursion_step le_rfl (deviation_factor_mem_Icc hPC hL) htwo.ge
    (div_nonneg c.Cχ_nonneg zero_le_two)).trans_eq htwo

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
