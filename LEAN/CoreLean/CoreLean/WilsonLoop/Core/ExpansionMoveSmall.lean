module

public import CoreLean.WilsonLoop.Core.CriticalExpansion
public import CoreLean.WilsonLoop.Core.MoveGaugeUnique

/-!
# The numbers of the expansion for which its transformation is that of the gauged move

`lem:critical-expansion` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) gives an admissible
transformation `u`, and by `lem:admissible-explicit`(iv) it is the explicit one, that of the gauged
move, where the averages, the transports and the logarithms in it are in their charts.  They are if
`α₀` and the bound `B₂(C_pf α₀ + α₁)` of the field are small against a number which depends on `G`
and `L` only (`DomainSeq.moveGaugeConst`).  The field is one of the family of the lemma if its rows
`(1/i) log(V V₀⁻¹)` lie in `𝔤`, for which `α₁` is at most a radius of `lem:logarithm`.  This is a
condition on the numbers `c'₄` and `c₅` of `eq:critical-expansion-smallness`, which the Core has
from its choice of the constants (`eq:a-star`, `lem:admissible-explicit`).

## Main definitions

* `CoreLean.WilsonLoop.CriticalExpansionNumbers.IsMoveSmall`: the condition on the numbers.
* `CoreLean.WilsonLoop.MinimiserConstants.IsExpansionNumbers`: `lem:critical-expansion` holds at the
  numbers, and they have this property and `c'₄ ≤ c₂`.

## Main statements

* `CoreLean.WilsonLoop.exists_hasCriticalExpansion_isMoveSmall`: `lem:critical-expansion` holds at
  numbers with this property; `exists_hasCriticalExpansion` is the same without it.

## References

* Core, `lem:critical-expansion`, `eq:critical-expansion-smallness`, `lem:admissible-explicit`(iv).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The numbers of the expansion are small enough for the gauged move**: `c'₄` and `B₂c₅` are at
most the number `DomainSeq.moveGaugeConst G L` of `lem:admissible-explicit`(iv), and `c₅` is at most
`1/2` and a radius `r_G` of `lem:logarithm`.  Then so are `α₀`
and the bound `B₂(C_pf α₀ + α₁)` of the field of `lem:critical-expansion`, for all `α₀`, `α₁` with
`eq:critical-expansion-smallness` (`IsSmall.le_moveGaugeConst`, `IsSmall.bound_le_moveGaugeConst`).
A condition on the numbers only.  The Core has it from the choice of its constants (`eq:a-star`,
`lem:admissible-explicit`), and such numbers exist (`exists_hasCriticalExpansion_isMoveSmall`). -/
structure CriticalExpansionNumbers.IsMoveSmall (K : CriticalExpansionNumbers) (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) : Prop where
  /-- `C_pf ≥ 0`; the Core has `C_pf ≥ 1`. -/
  Cpf_nonneg : 0 ≤ K.Cpf
  /-- `B₂ ≥ 0`. -/
  B₂_nonneg : 0 ≤ K.B₂
  /-- `c'₄` is at most the number of `lem:admissible-explicit`(iv). -/
  c₄'_le : K.c₄' ≤ DomainSeq.moveGaugeConst G L
  /-- `B₂c₅`, a bound of the field, is at most this number. -/
  B₂_mul_c₅_le : K.B₂ * K.c₅ ≤ DomainSeq.moveGaugeConst G L
  /-- `c₅` is at most a radius `r_G` of `lem:logarithm`(ii), so that the rows `(1/i) log(V V₀⁻¹)` of
  data at the distance `α₁` lie in `𝔤`. -/
  c₅_le_logRadius : K.c₅ ≤ G.logRadius
  /-- `c₅ ≤ 1/2`, so that these rows are at most `2α₁` (`lem:logarithm`(iii)). -/
  c₅_le_half : K.c₅ ≤ 1 / 2

namespace CriticalExpansionNumbers

variable {K : CriticalExpansionNumbers} {L Mc M₁ : ℕ} {α₀ α₁ : ℝ}

/-- `α₀` is at most the bound of `lem:admissible-explicit`(iv), as `α₀ ≤ L⁻²c'₄`
(`eq:critical-expansion-smallness`). -/
theorem IsSmall.le_moveGaugeConst (hs : K.IsSmall L Mc M₁ α₀ α₁) (hK : K.IsMoveSmall G L)
    (hL : 0 < L) : α₀ ≤ DomainSeq.moveGaugeConst G L := by
  have hL' : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL)
  refine hs.2.1.trans <| (mul_le_mul_of_nonneg_left hK.c₄'_le (by positivity)).trans ?_
  exact mul_le_of_le_one_left (DomainSeq.moveGaugeConst_pos G L).le (inv_le_one_of_one_le₀ hL')

/-- The bound `B₂(C_pf α₀ + α₁)` of the field of `lem:critical-expansion` is at most the bound of
`lem:admissible-explicit`(iv), as `C_pf α₀ + α₁ ≤ c₅`. -/
theorem IsSmall.bound_le_moveGaugeConst (hs : K.IsSmall L Mc M₁ α₀ α₁) (hK : K.IsMoveSmall G L)
    (hα₀ : 0 ≤ α₀) : K.B₂ * (K.Cpf * α₀ + α₁) ≤ DomainSeq.moveGaugeConst G L := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ hs.2.2.1) hK.B₂_nonneg).trans hK.B₂_mul_c₅_le
  have : 0 ≤ (M₁ : ℝ) * (K.Cpf * α₀) := by have := hK.Cpf_nonneg; positivity
  linarith

/-- `α₁ ≤ c₅`, a part of `eq:critical-expansion-smallness`. -/
theorem IsSmall.α₁_le_c₅ (hs : K.IsSmall L Mc M₁ α₀ α₁) (hK : K.IsMoveSmall G L) (hα₀ : 0 ≤ α₀) :
    α₁ ≤ K.c₅ := by
  have : 0 ≤ ((M₁ : ℝ) + 1) * K.Cpf * α₀ := by have := hK.Cpf_nonneg; positivity
  linarith [hs.2.2.1]

/-- The numbers with `c'₄` and `c₅` replaced by smaller ones satisfy fewer smallness conditions. -/
theorem IsSmall.mono {c₄' c₅ : ℝ} (h₄ : c₄' ≤ K.c₄') (h₅ : c₅ ≤ K.c₅)
    (hs : { K with c₄' := c₄', c₅ := c₅ }.IsSmall L Mc M₁ α₀ α₁) : K.IsSmall L Mc M₁ α₀ α₁ :=
  ⟨hs.1, hs.2.1.trans (mul_le_mul_of_nonneg_left h₄ (by positivity)), hs.2.2.1.trans h₅, hs.2.2.2⟩

end CriticalExpansionNumbers

/-- **`lem:critical-expansion` holds at smaller numbers `c'₄` and `c₅`**: the two numbers enter the
smallness conditions only, the field does not depend on them. -/
theorem HasCriticalExpansion.mono {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {P : PropagatorNumbers L K.R₂} {Kc : CriticalExpansionNumbers}
    (h : HasCriticalExpansion K hr hG P Kc) {c₄' c₅ : ℝ} (h₄ : c₄' ≤ Kc.c₄') (h₅ : c₅ ≤ Kc.c₅) :
    HasCriticalExpansion K hr hG P { Kc with c₄' := c₄', c₅ := c₅ } := by
  intro S e he R _ D hD heM₁ W Mc α₀ α₁ hα₀ hα₁ hs
  exact h D hD heM₁ W Mc α₀ α₁ hα₀ hα₁ (hs.mono h₄ h₅)

/-- **The numbers of the critical expansion** (Core, `lem:critical-expansion`): at the numbers
`K` of `thm:minimiser`, `P` of `thm:propagators` and `Kc` the lemma holds, the averages of its
fields are in their chart, and its transformation is that of the gauged move
(`CriticalExpansionNumbers.IsMoveSmall`).  The numbers `a₅`, `c'₄`, `c₅` are positive, without which
the lemma could be empty.  Such numbers exist (`exists_hasCriticalExpansion_isMoveSmall`). -/
structure MinimiserConstants.IsExpansionNumbers {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (P : PropagatorNumbers L K.R₂)
    (Kc : CriticalExpansionNumbers) : Prop where
  /-- `a₅ > 0`. -/
  a₅_pos : 0 < Kc.a₅
  /-- `c'₄ > 0`. -/
  c₄'_pos : 0 < Kc.c₄'
  /-- `c₅ > 0`. -/
  c₅_pos : 0 < Kc.c₅
  /-- `lem:critical-expansion` holds. -/
  hasCriticalExpansion : HasCriticalExpansion K hr hG P Kc
  /-- `c'₄ ≤ c₂` (`prop:relative-average-order`). -/
  c₄'_le : Kc.c₄' ≤ regAvgSmallConst G r L
  /-- The numbers are small enough for the gauged move. -/
  isMoveSmall : Kc.IsMoveSmall G L

/-- **`eq:critical-expansion-smallness` can be met at the numbers of the expansion** (Core), at all
block sizes `M_c` and `M₁`, for all `α₀` and `α₁` up to a positive number, which depends on the
numbers `Kc` only (`CriticalExpansionNumbers.exists_isSmall`). -/
theorem MinimiserConstants.IsExpansionNumbers.exists_isSmall {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {P : PropagatorNumbers L K.R₂}
    {Kc : CriticalExpansionNumbers} (h : K.IsExpansionNumbers hr hG P Kc) (Mc M₁ : ℕ) :
    ∃ α > 0, ∀ α₀ α₁ : ℝ, α₀ ≤ α → α₁ ≤ α → Kc.IsSmall L Mc M₁ α₀ α₁ :=
  CriticalExpansionNumbers.exists_isSmall h.a₅_pos h.c₄'_pos h.c₅_pos h.isMoveSmall.Cpf_nonneg
    h.isMoveSmall.B₂_nonneg K.L_pos Mc M₁

/-- **A critical configuration about a field of a set `𝔘(α₀)`, at numbers for which its
transformation is that of the gauged move** (Core, `lem:critical-expansion` with
`lem:admissible-explicit`(iv)): `exists_hasCriticalExpansion` with numbers which have the property
`CriticalExpansionNumbers.IsMoveSmall`.  They are those of that theorem with smaller `c'₄` and
`c₅`. -/
theorem exists_hasCriticalExpansion_isMoveSmall [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ (T : MinimiserThresholds) (R₁ : ℕ) (Kc : CriticalExpansionNumbers),
      0 < Kc.a₅ ∧ 0 < Kc.c₄' ∧ Kc.c₄' ≤ regAvgSmallConst G r L ∧ 0 < Kc.c₅ ∧
        1 ≤ Kc.Cpf ∧ 0 ≤ Kc.B₂ ∧ Kc.IsMoveSmall G L ∧ ∀ K : MinimiserConstants G r L, T.Holds K →
          (∃ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁) ∧
            ∀ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁ → HasCriticalExpansion K hr hG P Kc := by
  obtain ⟨T, R₁, Kc, ha₅, hc₄, hc₄', hc₅, hCpf, hB₂, h⟩ := exists_hasCriticalExpansion hr hG hL
  have hc := DomainSeq.moveGaugeConst_pos G L
  refine ⟨T, R₁, { Kc with
      c₄' := min Kc.c₄' (DomainSeq.moveGaugeConst G L)
      c₅ := min (min Kc.c₅ (DomainSeq.moveGaugeConst G L / (Kc.B₂ + 1)))
        (min G.logRadius (1 / 2)) },
    ha₅, lt_min hc₄ hc, (min_le_left _ _).trans hc₄',
    lt_min (lt_min hc₅ (by positivity)) (lt_min G.isLogRadius_logRadius.pos (by norm_num)), hCpf,
    hB₂, ⟨zero_le_one.trans hCpf, hB₂, min_le_right _ _, ?_,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩,
    fun K hK ↦ ⟨(h K hK).1, fun P hP ↦ ((h K hK).2 P hP).mono (min_le_left _ _)
      ((min_le_left _ _).trans (min_le_left _ _))⟩⟩
  calc Kc.B₂ * min (min Kc.c₅ (DomainSeq.moveGaugeConst G L / (Kc.B₂ + 1)))
        (min G.logRadius (1 / 2))
      ≤ Kc.B₂ * (DomainSeq.moveGaugeConst G L / (Kc.B₂ + 1)) :=
        mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hB₂
    _ ≤ (Kc.B₂ + 1) * (DomainSeq.moveGaugeConst G L / (Kc.B₂ + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = DomainSeq.moveGaugeConst G L := by field_simp

end CoreLean.WilsonLoop
