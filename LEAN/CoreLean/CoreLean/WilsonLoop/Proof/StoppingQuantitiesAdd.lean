module

public import CoreLean.WilsonLoop.Proof.StoppingEstimates
public import CoreLean.WilsonLoop.Proof.StoppingTerms

/-!
# Joining bounds of the terms at the stopping step

The bounds of the terms at the stopping step ([WL] `lem:term-bound`, `eq:nonvanishing-quantities`)
are proved separately for the term `ℓ₀` without large fields and for the other terms, each part with
quantities of its own.  This file joins them:

* a factor `F` and a rate `h` of `eq:nonvanishing-quantities` (`F ≥ 0` nondecreasing, `h ≥ 0` with
  `h(ḡ) → 0` as `ḡ → 0⁺`) are the predicate `IsStoppingRate F h`, and two bounds `F₁(c) h₁(ḡ)`,
  `F₂(c) h₂(ḡ)` are together at most `(F₁ + F₂)(c) (h₁ + h₂)(ḡ)`;
* the quantities of the stopping step can be added (`RGConstruction.StoppingQuantities.add`): the
  sum has the bounds `eq:nonvanishing-quantities`, and dominates both;
* the bounds `StoppingTerms.TermBound` and `StoppingTerms.LeadingWordBound` are monotone.

## Main definitions

* `IsStoppingRate F h`.
* `RGConstruction.StoppingQuantities.add`.

## Main statements

* `IsStoppingRate.add`, `IsStoppingRate.add_mul_le`: the sum of two bounds.
* `StoppingTerms.TermBound.mono`, `StoppingTerms.LeadingWordBound.mono`.

## References

* [WL] `eq:nonvanishing-quantities`, `lem:term-bound`, `prop:nonvanishing`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace CoreLean

namespace WilsonLoop

/-! ### Factors and rates -/

/-- **A factor and a rate of [WL] `eq:nonvanishing-quantities`**: `F(c) ≥ 0` is nondecreasing in
`c = c_𝒞 ≥ 0`, and `h(ḡ) ≥ 0` tends to zero as `ḡ → 0⁺`.  At a fixed torus size `m_T` and level `q`
the quantities of the stopping step are bounded by `F(c_𝒞) h(ḡ)` times a sum over the loops of the
ensemble, uniformly in the cutoff `K`. -/
structure IsStoppingRate (F h : ℝ → ℝ) : Prop where
  factor_nonneg : ∀ c, 0 ≤ c → 0 ≤ F c
  monotoneOn_factor : MonotoneOn F (Ici 0)
  rate_nonneg : ∀ g, 0 ≤ h g
  tendsto_rate : Tendsto h (𝓝[>] 0) (𝓝 0)

namespace IsStoppingRate

variable {F₁ F₂ h₁ h₂ : ℝ → ℝ}

/-- The sums of the factors and of the rates are a factor and a rate. -/
theorem add (H₁ : IsStoppingRate F₁ h₁) (H₂ : IsStoppingRate F₂ h₂) :
    IsStoppingRate (F₁ + F₂) (h₁ + h₂) where
  factor_nonneg c hc := add_nonneg (H₁.factor_nonneg c hc) (H₂.factor_nonneg c hc)
  monotoneOn_factor := H₁.monotoneOn_factor.add H₂.monotoneOn_factor
  rate_nonneg g := add_nonneg (H₁.rate_nonneg g) (H₂.rate_nonneg g)
  tendsto_rate := (H₁.tendsto_rate.add H₂.tendsto_rate).trans_eq (by rw [add_zero])

/-- **Two bounds with factors and rates add up**: `F₁(c) h₁(ḡ) s + F₂(c) h₂(ḡ) s ≤
(F₁ + F₂)(c) (h₁ + h₂)(ḡ) s` for `c, s ≥ 0`. -/
theorem add_mul_le (H₁ : IsStoppingRate F₁ h₁) (H₂ : IsStoppingRate F₂ h₂) {c s : ℝ} (hc : 0 ≤ c)
    (g : ℝ) (hs : 0 ≤ s) :
    F₁ c * h₁ g * s + F₂ c * h₂ g * s ≤ (F₁ + F₂) c * (h₁ + h₂) g * s := by
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hs
  have h₃ := mul_nonneg (H₁.factor_nonneg c hc) (H₂.rate_nonneg g)
  have h₄ := mul_nonneg (H₂.factor_nonneg c hc) (H₁.rate_nonneg g)
  simp only [Pi.add_apply]
  linarith

end IsStoppingRate

/-! ### The sum of two families of quantities -/

namespace RGConstruction.StoppingQuantities

variable {N : ℕ} {G : GaugeGroup N} {L : ℕ} {rg : RGConstruction G L} {Λstar : ℝ} {mT q : ℕ}

/-- The factor and the rate of `B_E(𝒞)`. -/
theorem isStoppingRate_remainder (Q : rg.StoppingQuantities Λstar mT q) :
    IsStoppingRate Q.remainderFactor Q.remainderRate :=
  ⟨Q.remainderFactor_nonneg, Q.monotoneOn_remainderFactor, Q.remainderRate_nonneg,
    Q.tendsto_remainderRate⟩

/-- The factor and the rate of `I_*(𝒞)`. -/
theorem isStoppingRate_insertion (Q : rg.StoppingQuantities Λstar mT q) :
    IsStoppingRate Q.insertionFactor Q.insertionRate :=
  ⟨Q.insertionFactor_nonneg, Q.monotoneOn_insertionFactor, Q.insertionRate_nonneg,
    Q.tendsto_insertionRate⟩

/-- **The sum of two families of quantities of the stopping step** ([WL]
`eq:nonvanishing-quantities`): the quantities `B_E(𝒞)`, `I_*(𝒞)`, `δ̄_LF`, the factors and the
rates are added, and the threshold `m_G` is the smaller one, so that the conditions
`h_y(ḡ) P_q(Cᵢ)² ≤ m_G` of both families follow from those of the sum. -/
def add (Q₁ Q₂ : rg.StoppingQuantities Λstar mT q) : rg.StoppingQuantities Λstar mT q where
  remainderSum g d := Q₁.remainderSum g d + Q₂.remainderSum g d
  insertionTotal g d := Q₁.insertionTotal g d + Q₂.insertionTotal g d
  largeFieldWeight g := Q₁.largeFieldWeight g + Q₂.largeFieldWeight g
  remainderFactor := Q₁.remainderFactor + Q₂.remainderFactor
  insertionFactor := Q₁.insertionFactor + Q₂.insertionFactor
  remainderRate := Q₁.remainderRate + Q₂.remainderRate
  insertionRate := Q₁.insertionRate + Q₂.insertionRate
  flatRate g := Q₁.flatRate g + Q₂.flatRate g
  flatThreshold := min Q₁.flatThreshold Q₂.flatThreshold
  remainderSum_nonneg g d := add_nonneg (Q₁.remainderSum_nonneg g d) (Q₂.remainderSum_nonneg g d)
  insertionTotal_nonneg g d :=
    add_nonneg (Q₁.insertionTotal_nonneg g d) (Q₂.insertionTotal_nonneg g d)
  largeFieldWeight_nonneg g :=
    add_nonneg (Q₁.largeFieldWeight_nonneg g) (Q₂.largeFieldWeight_nonneg g)
  remainderFactor_nonneg :=
    (Q₁.isStoppingRate_remainder.add Q₂.isStoppingRate_remainder).factor_nonneg
  insertionFactor_nonneg :=
    (Q₁.isStoppingRate_insertion.add Q₂.isStoppingRate_insertion).factor_nonneg
  monotoneOn_remainderFactor := Q₁.monotoneOn_remainderFactor.add Q₂.monotoneOn_remainderFactor
  monotoneOn_insertionFactor := Q₁.monotoneOn_insertionFactor.add Q₂.monotoneOn_insertionFactor
  remainderRate_nonneg g := add_nonneg (Q₁.remainderRate_nonneg g) (Q₂.remainderRate_nonneg g)
  insertionRate_nonneg g := add_nonneg (Q₁.insertionRate_nonneg g) (Q₂.insertionRate_nonneg g)
  flatRate_nonneg g := add_nonneg (Q₁.flatRate_nonneg g) (Q₂.flatRate_nonneg g)
  tendsto_largeFieldWeight := by
    simpa using Q₁.tendsto_largeFieldWeight.add Q₂.tendsto_largeFieldWeight
  tendsto_remainderRate :=
    (Q₁.isStoppingRate_remainder.add Q₂.isStoppingRate_remainder).tendsto_rate
  tendsto_insertionRate :=
    (Q₁.isStoppingRate_insertion.add Q₂.isStoppingRate_insertion).tendsto_rate
  tendsto_flatRate := by simpa using Q₁.tendsto_flatRate.add Q₂.tendsto_flatRate
  flatThreshold_pos := lt_min Q₁.flatThreshold_pos Q₂.flatThreshold_pos
  remainderSum_le g hg hle E hE hq :=
    (add_le_add (Q₁.remainderSum_le g hg hle E hE hq) (Q₂.remainderSum_le g hg hle E hE hq)).trans
      (Q₁.isStoppingRate_remainder.add_mul_le Q₂.isStoppingRate_remainder E.repConst_nonneg g
        (List.sum_nonneg fun _ h ↦ by
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
          exact add_nonneg p.1.isolationRatio_nonneg (Nat.cast_nonneg _)))
  insertionTotal_le g hg hle E hE hq :=
    (add_le_add (Q₁.insertionTotal_le g hg hle E hE hq)
      (Q₂.insertionTotal_le g hg hle E hE hq)).trans
      (Q₁.isStoppingRate_insertion.add_mul_le Q₂.isStoppingRate_insertion E.repConst_nonneg g
        (List.sum_nonneg fun _ h ↦ by
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
          exact Nat.cast_nonneg _))

end RGConstruction.StoppingQuantities

/-! ### Monotonicity of the bounds of the terms -/

namespace StoppingTerms

variable {W : ℂ} {L K' : ℕ} {T : StoppingTerms W L K'}

/-- **The bounds of [WL] `lem:term-bound` are monotone** in `B_E(𝒞)`, `I_*(𝒞)` and `C_w`. -/
theorem TermBound.mono {B B' I I' Cw Cw' : ℝ} (h : T.TermBound B I Cw) (hB : B ≤ B') (hI : I ≤ I')
    (hC : Cw ≤ Cw') : T.TermBound B' I' Cw' where
  norm_loopConstant_le := h.norm_loopConstant_le.trans hB
  norm_dressedLoop_le ℓ x hx := (h.norm_dressedLoop_le ℓ x hx).trans <|
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (add_le_add hB hI)) <|
      zero_le_one.trans (Finset.one_le_prod₀ fun X _ ↦ T.one_le_attachedWeight ℓ X)
  norm_familySum_le x hx := (h.norm_familySum_le x hx).trans
    (sub_le_sub_right (Real.exp_le_exp.2 hI) 1)
  attachedConst_le n hn := (h.attachedConst_le n hn).trans
    (mul_le_mul_of_nonneg_right hC (by positivity))

theorem LeadingWordBound.mono {y y' : ℝ} (h : T.LeadingWordBound y) (hy : y ≤ y') :
    T.LeadingWordBound y' :=
  fun x hx ↦ (h x hx).trans hy

end StoppingTerms

end WilsonLoop

end CoreLean
