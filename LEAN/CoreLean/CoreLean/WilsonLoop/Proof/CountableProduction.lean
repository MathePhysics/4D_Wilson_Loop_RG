module

public import CoreLean.WilsonLoop.Proof.FullyDressed
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.FiniteDimensional

/-!
# The groups of positive recorded size are countable

On the term without large-field regions, [WL] `eq:production-clause` bounds, for each step `j ≤ k`
and each cube `q` of `π_j`, the sum of `e^{θ(W) + ν σ(W) + ν_e ext(W)} S_W ℓ_W` over the groups
made at the step `j` with `q ⊂ X_W`. The prefactor is positive, every group has a cube in its
domain, and there are finitely many steps and cubes. Hence every size `S_W` is finite, and only
countably many groups of the form have `S_W ≠ 0`.

## Main statements

* `TermGroup.exists_isMadeAtStep_inr`: a group is at some cube of the step at which it was made.
* `FullDressedLoopForm.IsFullyDressed.madeSize_ne_top`: the recorded sizes are finite.
* `FullDressedLoopForm.IsFullyDressed.countable_nonzero_madeSize`: the groups with a nonzero
  recorded size are countable.
* `FullDressedLoopForm.IsFullyDressed.countable_nonzero_insertion`: so are the groups with a
  nonzero insertion on the domain of their production, or a nonzero subtracted number.

## Implementation notes

The sums say nothing about the groups with `S_W = 0`: the set `F.groups` itself may be uncountable,
since the recorded sizes `σ(W)` are real numbers.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:dressed-loop`(vii),
  `eq:production-clause`.
-/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {κ : Type*} [DecidableEq κ]
  {γ : κ → List (Bond C.size)}

/-- **A group is at some cube of the step at which it was made** ([WL] `def:dressed-loop`(vii)),
since its domain `X_W` is not empty. -/
theorem TermGroup.exists_isMadeAtStep_inr {hk : k ≤ C.k} (W : TermGroup C γ hk) :
    ∃ q, W.IsMadeAtStep (W.1 + 1) (W.1.2.trans_le hk) (.inr q) := by
  obtain ⟨q, hq⟩ := W.2.domain_nonempty
  refine ⟨q, rfl, fun x hx ↦ CubeGrid.mem_unionSites.2 ?_⟩
  exact (CubeGrid.mem_sites.1 hx).symm ▸ hq

namespace FullDressedLoopForm

variable {Λ : ℝ} {d : κ → ℕ} {t : CoreTerm C G k} (F : FullDressedLoopForm t γ (d := d))

/-- The prefactor `e^{θ(W) + ν σ(W) + ν_e ext(W)} ℓ_W` of [WL] `eq:production-clause` is positive,
so the weight of a group vanishes only with its recorded size `S_W`. -/
theorem productionMadeWeight_eq_zero_iff (c : DressedLoopConstants Λ)
    {W : TermGroup C γ t.label.ord_le} : F.productionMadeWeight c W = 0 ↔ F.madeSize W = 0 := by
  have := W.2.domain_nonempty.card_pos
  rw [productionMadeWeight_eq, mul_eq_zero, or_iff_right]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- A finite weight in [WL] `eq:production-clause` has a finite recorded size `S_W`. -/
theorem madeSize_ne_top_of_productionMadeWeight (c : DressedLoopConstants Λ)
    {W : TermGroup C γ t.label.ord_le} (h : F.productionMadeWeight c W ≠ ⊤) :
    F.madeSize W ≠ ⊤ := by
  have := W.2.domain_nonempty.card_pos
  refine fun hS ↦ h ?_
  rw [productionMadeWeight_eq, hS, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

namespace IsFullyDressed

variable [Fintype κ] {F} {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **The recorded sizes are finite**: on the term without large-field regions, every group of the
form has `S_W < ∞`, as one term of a sum of [WL] `eq:production-clause` at the step at which it was
made. -/
theorem madeSize_ne_top (hF : F.IsFullyDressed π c bs a hG) (hℓ : t.label.NoLargeFields)
    {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups) : F.madeSize W ≠ ⊤ := by
  obtain ⟨q, hq⟩ := W.exists_isMadeAtStep_inr
  have h := ne_top_of_tsum_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hF.tsum_madeWeight_le hℓ _ W.1.2 (.inr q))) W
  rw [Set.indicator_of_mem (Set.mem_ofPred.2 ⟨hW, hq⟩)] at h
  exact F.madeSize_ne_top_of_productionMadeWeight c h

/-- **The groups of positive recorded size are countable**: on the term without large-field
regions, `S_W ≠ 0` for at most countably many groups of the form, by [WL] `eq:production-clause` at
the finitely many cubes of the steps `j ≤ k`. Nothing is said about the groups with `S_W = 0`. -/
theorem countable_nonzero_madeSize (hF : F.IsFullyDressed π c bs a hG)
    (hℓ : t.label.NoLargeFields) : {W | W ∈ F.groups ∧ F.madeSize W ≠ 0}.Countable := by
  have hsupp (j : Fin k) (q : (C.pi (j + 1) (j.2.trans_le t.label.ord_le)).Idx) :=
    Summable.countable_support_ennreal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hF.tsum_madeWeight_le hℓ _ j.2 (.inr q)))
  refine (Set.countable_iUnion fun j ↦ Set.countable_iUnion (hsupp j)).mono ?_
  rintro W ⟨hW, hS⟩
  obtain ⟨q, hq⟩ := W.exists_isMadeAtStep_inr
  refine Set.mem_iUnion₂.2 ⟨W.1, q, ?_⟩
  rw [Function.mem_support, Set.indicator_of_mem (Set.mem_ofPred.2 ⟨hW, hq⟩)]
  exact (F.productionMadeWeight_eq_zero_iff c).not.2 hS

/-- On the term without large-field regions, the groups of positive recorded size `S_W` are
countable, and every group of the form has a finite one ([WL] `eq:production-clause`). -/
theorem countable_nonzero_madeSize_and_finite (hF : F.IsFullyDressed π c bs a hG)
    (hℓ : t.label.NoLargeFields) :
    {W | W ∈ F.groups ∧ F.madeSize W ≠ 0}.Countable ∧ ∀ W ∈ F.groups, F.madeSize W ≠ ⊤ :=
  ⟨hF.countable_nonzero_madeSize hℓ, fun _ ↦ hF.madeSize_ne_top hℓ⟩

/-- On the term without large-field regions, at most countably many groups of the form have an
insertion `Y_W` which is not zero on the whole domain `𝒟_W` of its production, or a subtracted
number `c_W ≠ 0`: both are bounded by `S_W` ([WL] `def:dressed-loop`(vii)). -/
theorem countable_nonzero_insertion (hF : F.IsFullyDressed π c bs a hG)
    (hℓ : t.label.NoLargeFields) :
    {W | W ∈ F.groups ∧ ((∃ p ∈ F.productionSpace c bs W, F.insertion W p.1 p.2 ≠ 0) ∨
      F.subtracted W ≠ 0)}.Countable := by
  refine (hF.countable_nonzero_madeSize hℓ).mono ?_
  rintro W ⟨hW, h⟩
  refine ⟨hW, fun hS ↦ ?_⟩
  obtain ⟨p, hp, hY⟩ | hc := h
  · exact hY (eNorm_eq_zero.1 (le_zero_iff.1 (hS ▸ hF.enorm_insertion_le_madeSize hW hp)))
  · exact hc (eNorm_eq_zero.1 (le_zero_iff.1 (hS ▸ hF.enorm_subtracted_le_madeSize hW)))

end IsFullyDressed

end FullDressedLoopForm

end CoreLean.WilsonLoop
