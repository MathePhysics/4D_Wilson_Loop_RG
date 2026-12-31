module

public import CoreLean.WilsonLoop.Proof.StoppingTerms

/-!
# The history factor of a term at the stopping step

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) carries the history of the
large fields of a labelled term at the stopping step by the factor
`∏_{X ∈ Z(ℓ)} e^{b P(X)} = e^{b P}`, `P = ∑_X P(X)`: with `b = C_w` in `lem:term-bound`
(`eq:term-bound`), with `b = B_h` in `prop:large-field-weight`, and with `b = C_w + 1` in
`sec:cauchy-proof`.  This file defines the factor, proves that `P` is the history volume of the
region of large fields of the term, and sums the masses with their history factors by
`prop:large-field-weight`.

## Main definitions

* `StoppingTerms.historyWeight b ℓ = ∏_{X ∈ Z(ℓ)} e^{b P(X)}`: the history factor of a term.

## Main statements

* `Label.sum_historyVolume_largeComponents`: summed over the components of `Z_n`, the history
  volume is that of `Z_n` (by `Label.historyVolume_biUnion`, `Proof/HistoryVolume.lean`).
* `StoppingTerms.historyWeight_eq_exp`: `∏_X e^{b P(X)} = e^{b P}`, with
  `StoppingTerms.sum_historyVolume`: `P` is the history volume of the region of large fields, and
  `StoppingTerms.historyWeight_eq_exp_historyVolume_univ`: that of the whole torus.
* `StoppingTerms.LargeFieldWeight.summable_and_tsum_indicator_mass_mul_historyWeight_le`: the sum of
  the masses with their history factors, by `prop:large-field-weight`.

## References

* [WL] `eq:history-quantities`, `eq:attached-weight`, `lem:term-bound`, `prop:large-field-weight`,
  `sec:cauchy-proof`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

namespace WilsonLoop

/-! ### The history volume over the components -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- **The history volumes of the components add up to that of the region of large fields**:
`∑_X P(X) = P(Z_ord)` (the history volume `P` of a term in [WL] `sec:cauchy-proof`). -/
theorem sum_historyVolume_largeComponents :
    ∑ X ∈ ℓ.largeComponents, ℓ.historyVolume ((C.pi ord ℓ.ord_le).unionSites X) =
      ℓ.historyVolume (ℓ.Z ord) := by
  rw [← ℓ.historyVolume_biUnion ℓ.pairwiseDisjoint_unionSites_largeComponents,
    biUnion_largeComponents]

end Label

/-! ### The history factor of a term -/

namespace StoppingTerms

variable {W : ℂ} {L K' : ℕ} (T : StoppingTerms W L K')

/-- **The history factor** `∏_{X ∈ Z(ℓ)} e^{b P(X)} = e^{b P}` of a term, `P = ∑_X P(X)`: the
product of the weights `e^{b P(X)}` of its components (`attachedWeight`).  [WL] uses it with
`b = C_w` in `lem:term-bound` (`eq:term-bound`, `eq:attached-weight`), with `b = C_w + 1` in
`sec:cauchy-proof` ("the history factor is at most `C (1 + P) e^{C_w P}`", and
`prop:large-field-weight` with the weights `e^{(C_w + 1) P(X)}`), and with `b = B_h` in
`prop:large-field-weight`. -/
def historyWeight (b : ℝ) (ℓ : T.expansion.Index) : ℝ :=
  ∏ X, T.attachedWeight b ℓ X

variable {T}

/-- **The history volume of a term**: the history volumes of its components add up to that of its
region of large fields, `P = ∑_X P(X) = P(Z_{K'})`. -/
theorem sum_historyVolume (ℓ : T.expansion.Index) :
    ∑ X, T.historyVolume ℓ X = (T.label ℓ).historyVolume ((T.label ℓ).Z K') := by
  rw [← (T.label ℓ).sum_historyVolume_largeComponents, Nat.cast_sum]
  exact sum_coe_sort (T.label ℓ).largeComponents fun X ↦
    ((T.label ℓ).historyVolume ((T.cubeSystem.pi K' (T.label ℓ).ord_le).unionSites X) : ℝ)

/-- `∏_X e^{b P(X)} = e^{b P}`. -/
theorem historyWeight_eq_exp (b : ℝ) (ℓ : T.expansion.Index) :
    T.historyWeight b ℓ = Real.exp (b * ∑ X, T.historyVolume ℓ X) := by
  rw [historyWeight, mul_sum, Real.exp_sum]
  rfl

/-- `∏_X e^{b P(X)} = e^{b V}`, with the total history volume `V = P(𝕋)` of the label: the
history volume of the region of large fields is that of the whole torus
(`Label.historyVolume_Z`). -/
theorem historyWeight_eq_exp_historyVolume_univ (b : ℝ) (ℓ : T.expansion.Index) :
    T.historyWeight b ℓ = Real.exp (b * (T.label ℓ).historyVolume univ) := by
  rw [historyWeight_eq_exp, sum_historyVolume, Label.historyVolume_Z]

theorem historyWeight_pos (b : ℝ) (ℓ : T.expansion.Index) : 0 < T.historyWeight b ℓ := by
  rw [historyWeight_eq_exp]
  exact Real.exp_pos _

/-- The history factor of `ℓ₀` is `1`: it has no components. -/
@[simp]
theorem historyWeight_trivialTerm (b : ℝ) : T.historyWeight b T.trivialTerm = 1 := by
  simp [historyWeight, univ_eq_empty]

theorem one_le_historyWeight {b : ℝ} (hb : 0 ≤ b) (ℓ : T.expansion.Index) :
    1 ≤ T.historyWeight b ℓ := by
  rw [historyWeight_eq_exp]
  exact Real.one_le_exp (mul_nonneg hb (sum_nonneg fun X _ ↦ T.historyVolume_nonneg ℓ X))

/-- The history factor increases with the coefficient `b`. -/
theorem historyWeight_mono {b b' : ℝ} (hb : b ≤ b') (ℓ : T.expansion.Index) :
    T.historyWeight b ℓ ≤ T.historyWeight b' ℓ := by
  rw [historyWeight_eq_exp, historyWeight_eq_exp]
  exact Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right hb (sum_nonneg fun X _ ↦ T.historyVolume_nonneg ℓ X))

/-- **The masses with their history factors** ([WL] `prop:large-field-weight` with the weights
`ω(X) = e^{b P(X)}`, `0 ≤ b ≤ B_h`): `∑_{ℓ ≠ ℓ₀} Z_ℓ e^{b P} ≤ δ_LF Z_{ℓ₀}`. -/
theorem LargeFieldWeight.summable_and_tsum_indicator_mass_mul_historyWeight_le {Bh δ b : ℝ}
    (h : T.LargeFieldWeight Bh δ) (hb : 0 ≤ b) (hbh : b ≤ Bh) :
    Summable (fun ℓ ↦ T.mass ℓ * T.historyWeight b ℓ) ∧
      ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
        (fun ℓ ↦ T.mass ℓ * T.historyWeight b ℓ) ℓ ≤ δ * T.mass T.trivialTerm :=
  h.summable_and_tsum_le _ (fun ℓ X ↦ T.one_le_attachedWeight hb ℓ X)
    fun ℓ X ↦ T.attachedWeight_le_exp_mul hbh ℓ X

end StoppingTerms

end WilsonLoop

end CoreLean
