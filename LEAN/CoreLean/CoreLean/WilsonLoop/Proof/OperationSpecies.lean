module

public import CoreLean.WilsonLoop.Proof.CrossWrapping
public import CoreLean.WilsonLoop.Proof.StepRemainder

/-!
# Production of the cross and wrapping species by the R-operation

## Main statements

* `DressedLoopForm.operationSpecies_le` spends the reserve of the operation on separation
  and period, for the family of new regular groups at a given traversal or cube.
* `DressedLoopForm.speciesProduction_le_of_productionSize` adds the ordinary estimates to
  the operation contribution after subtraction.
* `DressedLoopForm.speciesProduction_le_of_operation` applies this to a sum before subtraction.

## Implementation notes

The operation counts the domain with a factor `u` and leaves half the size exponent.
The ordinary step has its own reserve in `DressedLoopForm.HasEnhancedProduction`.
The sums below use indicators so that the two families can be counted separately.

## References

Supplement `prop:operation-groups`(iv), `eq:operation-production`.
[WL] `cor:production-bound`, `lem:cross-wrapping`(i), `eq:cross-bound`, `thm:inductive-step`.
-/

@[expose] public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {Λ : ℝ}

namespace TermGroup

variable {hk : k ≤ C.k}

/-- The summand of Supplement `eq:operation-production`, with size majorant `S` and
the number of cubes counted once. -/
def operationWeight (c : DressedLoopConstants Λ) (S : TermGroup C γ hk → ℝ≥0∞)
    (W : TermGroup C γ hk) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (25 / 16 * c.ν * W.2.size +
    13 / 8 * extentRate c.ν Λ * W.extent) * #W.2.domain) * S W

/-- The output weight in the proof of Supplement `prop:operation-groups`(iv).
The domain count costs `ν σ / 64`. Even a further `ν σ / 64` for flat transport fits
under `7 ν σ / 4`, since `25/16 + 1/64 + 416/2916 + 1/64 < 7/4`. -/
theorem operationWeight_le (c : DressedLoopConstants Λ) (hΛ : 0 < Λ)
    (S : TermGroup C γ hk → ℝ≥0∞) (W : TermGroup C γ hk) {u : ℝ} (hu : 0 ≤ u)
    (hcard : (#W.2.domain : ℝ) ≤ u * W.2.size)
    (hext : W.extent ≤ 512 * Λ * W.2.size + 3 * boxConstant + 1) :
    ENNReal.ofReal (Real.exp (c.ν * W.2.size / 64)) * W.operationWeight c S ≤
      ENNReal.ofReal (64 * u / c.ν *
        Real.exp (13 / 8 * extentRate c.ν Λ * (3 * boxConstant + 1)) *
        Real.exp (7 / 4 * c.ν * W.2.size)) * S W := by
  have hν := c.ν_pos
  have hs := W.2.size_nonneg
  have hcount : (#W.2.domain : ℝ) ≤ 64 * u / c.ν * Real.exp (c.ν * W.2.size / 64) := by
    refine hcard.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    have h := Real.add_one_le_exp (c.ν * W.2.size / 64)
    linarith only [mul_le_mul_of_nonneg_left h hu, hu]
  have hrate : 13 / 8 * extentRate c.ν Λ * (512 * Λ) = 416 / 2916 * c.ν := by
    rw [extentRate, boxConstant]
    push_cast
    field_simp
    ring
  have hcost : c.ν * W.2.size / 64 + (25 / 16 * c.ν * W.2.size +
      13 / 8 * extentRate c.ν Λ * W.extent) + c.ν * W.2.size / 64 ≤
      13 / 8 * extentRate c.ν Λ * (3 * boxConstant + 1) + 7 / 4 * c.ν * W.2.size := by
    have he := mul_le_mul_of_nonneg_left hext
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 8) c.extentRate_pos.le)
    linarith only [he, congrArg (· * W.2.size) hrate, mul_nonneg hν.le hs]
  rw [operationWeight, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [← mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left hcount (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, mul_assoc (64 * u / c.ν), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) (by positivity)

end TermGroup

namespace DressedLoopForm

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {c : DressedLoopConstants Λ} {F : DressedLoopForm t γ (d := d)}
  {p : (κ × ℕ) ⊕ (C.pi k t.label.ord_le).Idx} {P : Set (TermGroup C γ t.label.ord_le)}
  {u νx B : ℝ} {D : ℕ∞}

/-- Triangle inequality at reference subtraction ([WL] `lem:cross-wrapping`(i)).
`A` bounds the original insertion and `R` bounds the reference value. The transported
term may use the full majorant `A + R`, including any transport allowance in the proof
of Supplement `eq:operation-production`. For an unsplit insertion take the term zero. -/
theorem productionSize_le_twice_of_sub {W : TermGroup C γ t.label.ord_le} {A R : ℝ≥0∞}
    (href : ‖F.subtracted W‖ₑ ≤ R)
    (hsub : ∀ x ∈ F.stepSpace, ∃ Y T,
      F.insertion W (x.1.restrict (subset_univ _)) x.2 = Y - T ∧
      ‖Y‖ₑ ≤ A ∧ ‖T‖ₑ ≤ A + R) :
    F.productionSize W ≤ 2 * (A + R) := by
  have hstep : F.stepNorm W ≤ A + (A + R) := by
    apply F.insertionSup_le
    intro x hx
    obtain ⟨Y, T, heq, hY, hT⟩ := hsub x hx
    rw [heq]
    exact eNorm_sub_le.trans (add_le_add hY hT)
  rw [productionSize_eq, two_mul]
  exact (add_le_add hstep href).trans_eq (by ac_rfl)

/-- Pass from the sum for `S_g` in Supplement `eq:operation-production` to the size
after subtraction in [WL] `lem:cross-wrapping`(i), allowing a factor two. -/
theorem tsum_operationWeight_le {S : TermGroup C γ t.label.ord_le → ℝ≥0∞}
    (hS : ∀ W ∈ P, F.productionSize W ≤ 2 * S W)
    (hsum : ∑' W, P.indicator (TermGroup.operationWeight c S) W ≤ ENNReal.ofReal B) :
    ∑' W, P.indicator (TermGroup.operationWeight c F.productionSize) W ≤
      ENNReal.ofReal (2 * B) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  refine le_trans ?_ (mul_le_mul' (le_refl 2) hsum)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun W ↦ ?_
  by_cases hW : W ∈ P
  · rw [Set.indicator_of_mem hW, Set.indicator_of_mem hW, TermGroup.operationWeight,
      TermGroup.operationWeight, mul_left_comm (2 : ℝ≥0∞)]
    exact mul_le_mul' le_rfl (hS W hW)
  · rw [Set.indicator_of_notMem hW]
    exact zero_le

/-- Spend the half-size reserve from Supplement `eq:operation-production` on any
subfamily of the new groups ([WL] `lem:cross-wrapping`(i)). The proof compares the
exponentials before multiplying by the possibly zero insertion size. -/
theorem operationProduction_le (hΛ : 0 ≤ Λ)
    (hθ : ∀ W ∈ P, F.θ W ≤ c.ν * W.2.size / 16)
    (hsum : ∑' W, P.indicator (TermGroup.operationWeight c F.productionSize) W ≤
      ENNReal.ofReal B)
    {Q : TermGroup C γ t.label.ord_le → Prop} {r : ℝ} (hr : 0 ≤ r)
    (hcost : ∀ W ∈ P, Q W → 1 ≤ r * Real.exp (c.ν * W.2.size / 2)) :
    ∑' W, {W | W ∈ P ∧ Q W}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (B * r) := by
  rw [mul_comm B, ENNReal.ofReal_mul hr]
  refine le_trans ?_ (mul_le_mul' (le_refl (ENNReal.ofReal r)) hsum)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun W ↦ ?_
  by_cases hW : W ∈ P ∧ Q W
  · have he : 0 ≤ extentRate c.ν Λ * W.extent := by
      have := c.ν_pos
      exact mul_nonneg (by unfold extentRate; positivity)
        (W.2.extent_nonneg C.M (boxConstant * C.M))
    have hbudget : c.ν * W.2.size / 2 + (F.θ W + W.sizeWeight c.ν Λ) ≤
        25 / 16 * c.ν * W.2.size + 13 / 8 * extentRate c.ν Λ * W.extent := by
      rw [TermGroup.sizeWeight]
      linarith only [hθ W hW.1, he]
    rw [Set.indicator_of_mem hW, Set.indicator_of_mem hW.1, productionWeight,
      TermGroup.operationWeight, ← mul_assoc, ← ENNReal.ofReal_mul hr, ← mul_assoc r]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (Nat.cast_nonneg _))) le_rfl
    refine (le_mul_of_one_le_left (Real.exp_pos _).le (hcost W hW.1 hW.2)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbudget) hr
  · rw [Set.indicator_of_notMem hW]
    exact zero_le

section Species

variable (hu : 0 < u) (hΛ : 0 ≤ Λ)
  (hP : ∀ W ∈ P, W ∈ F.groups ∧ W.IsMadeAt p ∧ IsTouchConn W.2.domain ∧
    (#W.2.domain : ℝ) ≤ u * W.2.size ∧ F.θ W ≤ c.ν * W.2.size / 16)
  (hsum : ∑' W, P.indicator (TermGroup.operationWeight c F.productionSize) W ≤
    ENNReal.ofReal B)

include hu hΛ hP hsum

/-- The cross contribution of the operation at a place, with distance in fine bonds
([WL] `lem:cross-wrapping`(i), `eq:cross-bound`). The endpoint rate is allowed. -/
theorem operationCross_le (hν : νx ≤ c.ν / (2 * u))
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site) :
    ∑' W, {W | W ∈ P ∧ F.IsCrossSpecies W}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (B * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D) := by
  refine operationProduction_le hΛ (fun W hW ↦ (hP W hW).2.2.2.2) hsum
    (expDecay_nonneg _ _) fun W hW hx ↦ ?_
  obtain ⟨-, hp, hX, hcard, -⟩ := hP W hW
  have hν' := c.ν_pos
  rw [mul_div_right_comm c.ν]
  exact W.one_le_expDecay_mul_exp_of_isCross hp hX hx.2.2 hD (by positivity) hu hcard
    (by rwa [div_div])

/-- The wrapping contribution of the operation at a place ([WL] `lem:cross-wrapping`(i)).
The geometric factor `7 C_box` enters the rate through the smallest period. -/
theorem operationWrapping_le (hc : c.catt ≤ c.ν / (14 * boxConstant * u)) :
    ∑' W, {W | W ∈ P ∧ F.IsWrappingSpecies W}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (B * Real.exp (-(c.catt * C.cellNum k / C.M))) := by
  refine operationProduction_le hΛ (fun W hW ↦ (hP W hW).2.2.2.2) hsum
    (Real.exp_pos _).le fun W hW hw ↦ ?_
  obtain ⟨-, hp, hX, hcard, -⟩ := hP W hW
  have hν := c.ν_pos
  rw [mul_div_right_comm c.ν]
  refine W.one_le_exp_mul_exp_of_not_embeds hp hX hw.2.2.1 hw.2.2.2 (by positivity) hu hcard ?_
  exact hc.trans_eq (by rw [div_div]; ring)

end Species

/-- Both species bounds of [WL] `lem:cross-wrapping`(i) for the new regular groups
`P` at `p`, from the weight of Supplement `eq:operation-production` after subtraction. -/
theorem operationSpecies_le (c : DressedLoopConstants Λ) (F : DressedLoopForm t γ (d := d))
    (p : (κ × ℕ) ⊕ (C.pi k t.label.ord_le).Idx) (P : Set (TermGroup C γ t.label.ord_le))
    (u νx B : ℝ) (D : ℕ∞) (hu : 0 < u) (hΛ : 0 ≤ Λ) (hν : νx ≤ c.ν / (2 * u))
    (hc : c.catt ≤ c.ν / (14 * boxConstant * u))
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    (hP : ∀ W ∈ P, W ∈ F.groups ∧ W.IsMadeAt p ∧ IsTouchConn W.2.domain ∧
      (#W.2.domain : ℝ) ≤ u * W.2.size ∧ F.θ W ≤ c.ν * W.2.size / 16)
    (hsum : ∑' W, P.indicator (fun W ↦
      ENNReal.ofReal (Real.exp (25 / 16 * c.ν * W.2.size + 13 / 8 * extentRate c.ν Λ * W.extent) *
        #W.2.domain) * F.productionSize W) W ≤ ENNReal.ofReal B) :
    (∑' W, {W | W ∈ P ∧ F.IsCrossSpecies W}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (B * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D) ∧
    (∑' W, {W | W ∈ P ∧ F.IsWrappingSpecies W}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (B * Real.exp (-(c.catt * C.cellNum k / C.M))) := by
  exact ⟨operationCross_le hu hΛ hP hsum hν hD, operationWrapping_le hu hΛ hP hsum hc⟩

/-- [WL] `eq:cross-bound` at one place. The operation constant `CR` is fixed first.
A larger amplitude `ē` and any `CRcr ≥ 2 CR` pay for subtraction at the full cross rate. -/
theorem operationCross_le_of_amplitude {CR CRcr ε ē : ℝ} (hΛ : 0 < Λ)
    (hCR : 0 ≤ CR) (hcr : 2 * CR ≤ CRcr) (hε : 0 ≤ ε) (he : ε ≤ ē)
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    (hP : ∀ W ∈ P, W ∈ F.groups ∧ W.IsMadeAt p ∧ IsTouchConn W.2.domain ∧
      (#W.2.domain : ℝ) ≤ unitConstant Λ * W.2.size ∧ F.θ W ≤ c.ν * W.2.size / 16)
    (hsum : ∑' W, P.indicator (TermGroup.operationWeight c F.productionSize) W ≤
      ENNReal.ofReal (2 * CR * ε)) :
    ∑' W, {W | W ∈ P ∧ F.IsCrossSpecies W}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (CRcr * ē *
        expDecay (c.ν / (2 * unitConstant Λ) / (C.M * (C.L : ℝ) ^ k)) D) := by
  refine (operationCross_le (unitConstant_pos hΛ) hΛ.le hP hsum le_rfl hD).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul hcr he hε ((by positivity : 0 ≤ 2 * CR).trans hcr)) (expDecay_nonneg _ _))

/-- Add the ordinary and operation contributions of one species in [WL]
`lem:cross-wrapping`(i). Here `b` denotes `C_{S'} ρ_j` and both parts have decay `r`. -/
theorem speciesProduction_add_le {Q : TermGroup C γ t.label.ord_le → Prop} {b r : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hB : B ≤ b / 2)
    (hold : ∑' W, {W | Q W ∧ W.IsMadeAt p ∧ W ∉ P}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (3 / 2 * b * r))
    (hnew : ∑' W, {W | W ∈ P ∧ Q W}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (B * r)) :
    ∑' W, {W | Q W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (2 * b * r) := by
  have hhalf := hnew.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB hr))
  refine le_trans ?_ ((add_le_add hold hhalf).trans ?_)
  · rw [← tsum_add]
    refine tsum_le_tsum fun W ↦ ?_
    by_cases hW : Q W ∧ W.IsMadeAt p
    · rw [Set.indicator_of_mem hW]
      by_cases hp : W ∈ P
      · rw [Set.indicator_of_mem (s := {W | W ∈ P ∧ Q W}) ⟨hp, hW.1⟩]
        exact le_add_self
      · rw [Set.indicator_of_mem (show Q W ∧ W.IsMadeAt p ∧ W ∉ P from ⟨hW.1, hW.2, hp⟩)]
        exact le_self_add
    · rw [Set.indicator_of_notMem hW]
      exact zero_le
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- Add the two ordinary species estimates to the operation contribution after subtraction
at a traversal or cube ([WL] `lem:cross-wrapping`(i), `eq:species-production`). We assume
the estimates outside `P` (expected from `cor:production-bound` and the ordinary geometry),
the geometry and weighted sum on `P` (Supplement `prop:operation-groups`(iv),
`eq:operation-production`), the interaction bound of `def:dressed-loop` and the smallness
`B ≤ b / 2` of `lem:cross-wrapping`(i). Here `b = C_{S'} ρ_k`. -/
theorem speciesProduction_le_of_productionSize
    (c : DressedLoopConstants Λ) (F : DressedLoopForm t γ (d := d))
    (p : (κ × ℕ) ⊕ (C.pi k t.label.ord_le).Idx) (P : Set (TermGroup C γ t.label.ord_le))
    (b νx : ℝ) (D : ℕ∞) (B : ℝ)
    (hΛ : 0 < Λ) (hb : 0 ≤ b) (hB : B ≤ b / 2)
    (hν : νx ≤ min (extentRate c.ν Λ) (c.ν / (2 * unitConstant Λ)))
    (hc : c.catt ≤ min (extentRate c.ν Λ / 8) (c.ν / (14 * boxConstant * unitConstant Λ)))
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    (hP : ∀ W ∈ P, W ∈ F.groups ∧ W.IsMadeAt p ∧ IsTouchConn W.2.domain ∧
      (#W.2.domain : ℝ) ≤ unitConstant Λ * W.2.size ∧ F.θ W ≤ c.ν * W.2.size / 16)
    (hsum : ∑' W, P.indicator (TermGroup.operationWeight c F.productionSize) W ≤
      ENNReal.ofReal B)
    (hx : ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p ∧ W ∉ P}.indicator
      (F.productionWeight c) W ≤
        ENNReal.ofReal (3 / 2 * b * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D))
    (hw : ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p ∧ W ∉ P}.indicator
      (F.productionWeight c) W ≤
        ENNReal.ofReal (3 / 2 * b * Real.exp (-(c.catt * C.cellNum k / C.M)))) :
    (∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (2 * b * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D) ∧
    (∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (2 * b * Real.exp (-(c.catt * C.cellNum k / C.M))) := by
  obtain ⟨hcross, hwrap⟩ := operationSpecies_le c F p P (unitConstant Λ) νx B D
    (unitConstant_pos hΛ) hΛ.le (le_min_iff.mp hν).2 (le_min_iff.mp hc).2 hD hP hsum
  exact ⟨speciesProduction_add_le hb (expDecay_nonneg _ _) hB hx hcross,
    speciesProduction_add_le hb (Real.exp_pos _).le hB hw hwrap⟩

/-- [WL] `eq:species-production` in `thm:inductive-step`, using both rate minima of
`lem:cross-wrapping`(i). The ordinary estimates are for the groups outside `P`.
The operation sum is Supplement `eq:operation-production` before the factor two,
with `S_g = A g + R g`, `ε = 𝔢_j` and `b = C_{S'} ρ_j`. -/
theorem speciesProduction_le_of_operation {A R : TermGroup C γ t.label.ord_le → ℝ≥0∞}
    {CR ε b : ℝ} (hΛ : 0 < Λ) (hb : 0 ≤ b) (hB : 2 * CR * ε ≤ b / 2)
    (hν : νx ≤ min (extentRate c.ν Λ) (c.ν / (2 * unitConstant Λ)))
    (hc : c.catt ≤ min (extentRate c.ν Λ / 8) (c.ν / (14 * boxConstant * unitConstant Λ)))
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    (hP : ∀ W ∈ P, W ∈ F.groups ∧ W.IsMadeAt p ∧ IsTouchConn W.2.domain ∧
      (#W.2.domain : ℝ) ≤ unitConstant Λ * W.2.size ∧ F.θ W ≤ c.ν * W.2.size / 16)
    (href : ∀ W ∈ P, ‖F.subtracted W‖ₑ ≤ R W)
    (hsub : ∀ W ∈ P, ∀ x ∈ F.stepSpace, ∃ Y T,
      F.insertion W (x.1.restrict (subset_univ _)) x.2 = Y - T ∧
      ‖Y‖ₑ ≤ A W ∧ ‖T‖ₑ ≤ A W + R W)
    (hsum : ∑' W, P.indicator (TermGroup.operationWeight c (A + R)) W ≤ ENNReal.ofReal (CR * ε))
    (hx : ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p ∧ W ∉ P}.indicator
      (F.productionWeight c) W ≤
        ENNReal.ofReal (3 / 2 * b * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D))
    (hw : ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p ∧ W ∉ P}.indicator
      (F.productionWeight c) W ≤
        ENNReal.ofReal (3 / 2 * b * Real.exp (-(c.catt * C.cellNum k / C.M)))) :
    (∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (2 * b * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D) ∧
    (∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (2 * b * Real.exp (-(c.catt * C.cellNum k / C.M))) := by
  have hprod := tsum_operationWeight_le (F := F)
    (fun W hW ↦ productionSize_le_twice_of_sub (href W hW) (hsub W hW)) hsum
  rw [← mul_assoc] at hprod
  exact speciesProduction_le_of_productionSize c F p P b νx D _ hΛ hb hB hν hc hD hP hprod hx hw

end DressedLoopForm

end CoreLean.WilsonLoop
