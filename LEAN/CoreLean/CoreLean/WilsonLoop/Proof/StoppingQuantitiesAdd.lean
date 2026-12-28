module

public import CoreLean.WilsonLoop.Proof.StoppingEstimates
public import CoreLean.WilsonLoop.Proof.StoppingTerms

/-!
# Joining bounds of the terms at the stopping step

The bounds of the terms at the stopping step ([WL] `lem:term-bound`, `eq:nonvanishing-quantities`)
have two parts, for the term `ℓ₀` without large fields and for the other terms, each with quantities
of its own.  This file joins them:

* the quantities of the stopping step can be added (`RGConstruction.StoppingQuantities.add`): the
  sum has the bounds `eq:nonvanishing-quantities`, by `IsStoppingRate.add`, and its quantities
  dominate those of both (`remainderSum_le_add_right`, `remainderSum_le_add_left`, …);
* the bounds `StoppingTerms.TermBound` and `StoppingTerms.LeadingWordBound` are monotone.

## Main definitions

* `RGConstruction.StoppingQuantities.add`.

## Main statements

* `StoppingTerms.TermBound.mono`, `StoppingTerms.LeadingWordBound.mono`.

## References

* [WL] `eq:nonvanishing-quantities`, `lem:term-bound`, `prop:nonvanishing`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace CoreLean

namespace WilsonLoop

/-! ### The sum of two families of quantities -/

namespace RGConstruction.StoppingQuantities

variable {N : ℕ} {G : GaugeGroup N} {L : ℕ} {rg : RGConstruction G L} {Λstar : ℝ} {mT q : ℕ}

/-- **The sum of two families of quantities of the stopping step** ([WL]
`eq:nonvanishing-quantities`): the quantities `B_E(𝒞)`, `I_*(𝒞)`, `δ̄_LF`, the factors and the
rates are added, and the threshold `m_G` is the smaller one, so that the conditions
`h_y(ḡ) P_q(Cᵢ)² ≤ m_G` of both families follow from those of the sum. -/
@[simps]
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
  isStoppingRate_remainder := Q₁.isStoppingRate_remainder.add Q₂.isStoppingRate_remainder
  isStoppingRate_insertion := Q₁.isStoppingRate_insertion.add Q₂.isStoppingRate_insertion
  flatRate_nonneg g := add_nonneg (Q₁.flatRate_nonneg g) (Q₂.flatRate_nonneg g)
  tendsto_largeFieldWeight := by
    simpa using Q₁.tendsto_largeFieldWeight.add Q₂.tendsto_largeFieldWeight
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

variable (Q₁ Q₂ : rg.StoppingQuantities Λstar mT q)

theorem remainderSum_le_add_right (g : ℝ) (d : EnsembleData G) :
    Q₁.remainderSum g d ≤ (Q₁.add Q₂).remainderSum g d :=
  le_add_of_nonneg_right (Q₂.remainderSum_nonneg g d)

theorem remainderSum_le_add_left (g : ℝ) (d : EnsembleData G) :
    Q₂.remainderSum g d ≤ (Q₁.add Q₂).remainderSum g d :=
  le_add_of_nonneg_left (Q₁.remainderSum_nonneg g d)

theorem insertionTotal_le_add_right (g : ℝ) (d : EnsembleData G) :
    Q₁.insertionTotal g d ≤ (Q₁.add Q₂).insertionTotal g d :=
  le_add_of_nonneg_right (Q₂.insertionTotal_nonneg g d)

theorem insertionTotal_le_add_left (g : ℝ) (d : EnsembleData G) :
    Q₂.insertionTotal g d ≤ (Q₁.add Q₂).insertionTotal g d :=
  le_add_of_nonneg_left (Q₁.insertionTotal_nonneg g d)

theorem largeFieldWeight_le_add_right (g : ℝ) :
    Q₁.largeFieldWeight g ≤ (Q₁.add Q₂).largeFieldWeight g :=
  le_add_of_nonneg_right (Q₂.largeFieldWeight_nonneg g)

theorem largeFieldWeight_le_add_left (g : ℝ) :
    Q₂.largeFieldWeight g ≤ (Q₁.add Q₂).largeFieldWeight g :=
  le_add_of_nonneg_left (Q₁.largeFieldWeight_nonneg g)

theorem flatRate_le_add_right (g : ℝ) :
    Q₁.flatRate g ≤ (Q₁.add Q₂).flatRate g :=
  le_add_of_nonneg_right (Q₂.flatRate_nonneg g)

theorem flatRate_le_add_left (g : ℝ) :
    Q₂.flatRate g ≤ (Q₁.add Q₂).flatRate g :=
  le_add_of_nonneg_left (Q₁.flatRate_nonneg g)

end RGConstruction.StoppingQuantities

/-! ### Monotonicity of the bounds of the terms -/

namespace StoppingTerms

variable {W : ℂ} {L K' : ℕ} {T : StoppingTerms W L K'}

/-- **The bounds of [WL] `lem:term-bound` are monotone** in `B_E(𝒞)`, `I_*(𝒞)` and `C_w`. -/
theorem TermBound.mono {B B' I I' Cw Cw' : ℝ} (h : T.TermBound B I Cw) (hB : B ≤ B') (hI : I ≤ I')
    (hC : Cw ≤ Cw') : T.TermBound B' I' Cw' where
  norm_loopConstant_le := h.norm_loopConstant_le.trans hB
  norm_dressedLoop_le ℓ x hx := (h.norm_dressedLoop_le ℓ x hx).trans <|
    mul_le_mul (Real.exp_le_exp.2 (add_le_add hB hI))
      (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun X _ ↦
        T.attachedWeight_le_exp_mul hC ℓ X)
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
  norm_familySum_le x hx := (h.norm_familySum_le x hx).trans
    (sub_le_sub_right (Real.exp_le_exp.2 hI) 1)
  weightConstant_nonneg := h.weightConstant_nonneg.trans hC

theorem LeadingWordBound.mono {y y' : ℝ} (h : T.LeadingWordBound y) (hy : y ≤ y') :
    T.LeadingWordBound y' :=
  fun x hx ↦ (h x hx).trans hy

end StoppingTerms

end WilsonLoop

end CoreLean
