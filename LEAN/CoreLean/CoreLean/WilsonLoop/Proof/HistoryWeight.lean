module

public import CoreLean.WilsonLoop.Core.LabelShift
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

* `Scales.pointCount_biUnion`, `Label.historyVolume_biUnion`: the point counts and the history
  volume are additive over disjoint sets.
* `Label.sum_historyVolume_largeComponents`: summed over the components of `Z_n`, the history
  volume is that of `Z_n`.
* `StoppingTerms.historyWeight_eq_exp`: `∏_X e^{b P(X)} = e^{b P}`, with
  `StoppingTerms.sum_historyVolume`: `P` is the history volume of the region of large fields.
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

/-! ### The point counts over disjoint unions -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] {ι : Type*}

/-- The points of a lattice in a union of sets are those in one of them. -/
theorem pointsIn_biUnion (c : CubeGrid n) (s : Finset ι) (f : ι → Finset (Site n)) :
    c.pointsIn (s.biUnion f) = s.biUnion fun i ↦ c.pointsIn (f i) := by
  ext z
  simp

end CubeGrid

namespace Scales

variable (S : Scales) {ι : Type*}

/-- **`|Y|_n` is additive over disjoint sets.** -/
theorem pointCount_biUnion (n : ℕ) {s : Finset ι} {f : ι → Finset (Site S.size)}
    (hf : (s : Set ι).PairwiseDisjoint f) :
    S.pointCount n (s.biUnion f) = ∑ i ∈ s, S.pointCount n (f i) := by
  unfold pointCount
  split_ifs with hn
  · rw [CubeGrid.pointsIn_biUnion, card_biUnion]
    exact fun i hi j hj hij ↦ disjoint_left.2 fun z hz hz' ↦
      disjoint_left.1 (hf hi hj hij) (CubeGrid.mem_pointsIn.1 hz) (CubeGrid.mem_pointsIn.1 hz')
  · simp

end Scales

/-! ### The history volume over the components -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- **The history volume is additive over disjoint sets.** -/
theorem historyVolume_biUnion {ι : Type*} {s : Finset ι}
    {f : ι → Finset (Site C.size)} (hf : (s : Set ι).PairwiseDisjoint f) :
    ℓ.historyVolume (s.biUnion f) = ∑ i ∈ s, ℓ.historyVolume (f i) := by
  unfold historyVolume
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_sum, inter_biUnion, Scales.pointCount_biUnion]
  exact hf.mono_on fun i _ ↦ inter_subset_right

/-- The components of the region of large fields at the order of the label cover it. -/
theorem biUnion_largeComponents :
    ℓ.largeComponents.biUnion (C.pi ord ℓ.ord_le).unionSites = ℓ.Z ord := by
  ext x
  simp only [mem_biUnion]
  exact ⟨fun ⟨_, hY, hx⟩ ↦ unionSites_subset_Z_of_mem_largeComponents hY hx,
    ℓ.exists_mem_largeComponents_of_mem_Z⟩

/-- **The history volumes of the components add up to that of the region of large fields**:
`∑_X P(X) = P(Z_ord)` (the history volume `P` of a term in [WL] `sec:cauchy-proof`). -/
theorem sum_historyVolume_largeComponents :
    ∑ X ∈ ℓ.largeComponents, ℓ.historyVolume ((C.pi ord ℓ.ord_le).unionSites X) =
      ℓ.historyVolume (ℓ.Z ord) := by
  rw [← ℓ.historyVolume_biUnion fun X hX Y hY hXY ↦
    disjoint_unionSites_of_mem_largeComponents hX hY hXY, biUnion_largeComponents]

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
