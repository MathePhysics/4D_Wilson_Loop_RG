module

public import CoreLean.UnitInverseIV10
public import CoreLean.WilsonLoop.Core.LayerSchur
public import CoreLean.WilsonLoop.Core.StepWalks
public import CoreLean.WilsonLoop.Core.WalkTermFamilyProduct

/-!
# The norm `‖·‖₂` of an operator expanded by a family of walk terms from data to data

A family of walk terms from data to data with the constants `(B, 0, δ)` bounds the operator `X`
which it expands in the norm `‖μ‖₂² = Σ_c |μ(c)|²` of the data (`dataNorm₂`), if its terms read and
write the data on the bonds of one layer only.  This is the end of the proof of
`lem:unit-second-entry`(ii): the entries of `X` are at most `N_𝒟Be^{-δd(c₋, c'₋)}`
(upstream's `WalkFamilies.expansion_entry_le`), and the test of Schur for one layer
(`LayerSchur.sum_hs2_apply_le`) gives `‖X‖₂ ≤ 4√N N_𝒟 B c₁(½, 2δ)`.

The norm in which (W1) bounds the terms is a supremum over blocks, so the bound of the operator
norm on `LBond T → M_N(ℂ)` which upstream states with `lem:unit-second-entry`(ii)
(`WalkFamilies.USEBody`) is one for the supremum norm and does not give the bound here.

## Main statements

* `WalkTermFamily.IsFamily.dataNorm₂_le`: the norm `‖·‖₂` of an operator expanded by a family on
  the bonds of one layer.
* `IsDataFamilyOn.dataNorm₂_le`: the case of the families of a step on a set `S` of bonds.

## References

* Core, `def:walk-expansion`, `lem:unit-form-walks`(ii), `lem:unit-second-entry`(ii),
  `lem:summation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

namespace WalkTermFamily.IsFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM}
  {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} {RW : ℕ}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {F : DataFamily hD RW N}
  {Φ : Quad T N}
  {X : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}

/-- **The norm `‖·‖₂` of an operator expanded by a family on the bonds of one layer** (Core, the
end of the proof of `lem:unit-second-entry`(ii)): a family from data to data with the constants
`(B, 0, δ)`, whose terms read and write the data on a set `A` of bonds of the layer `n`, bounds the
operator `X` which it expands at a quadruple admissible on the torus by
`‖X μ‖₂ ≤ 4√N N_𝒟 B c₁(½, 2δ) ‖μ‖₂`, if `RM ≥ r₁(½, 2δ)`. -/
theorem dataNorm₂_le {B δ : ℝ} (h : F.IsFamily G (dataKind T) (dataKind T) 𝔔 B 0 δ) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hsep : 27 * ((20 + 2 * RW) * T.L) ≤ T.R)
    (hr : summationR1 T.L (1 / 2) (2 * δ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    {A : Set (LBond T)} {n : ℕ} (hA : ∀ c ∈ A, c.1.1 = n)
    (hc : F.IsCompressedBy (restrBonds A) (restrBonds A))
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ) (hX : F.IsExpansion Φ X)
    (μ : LBond T → Matrix (Fin N) (Fin N) ℂ) :
    dataNorm₂ (X μ) ≤
      4 * √N * countND RW * B * summationC1 T.L (1 / 2) (2 * δ) * dataNorm₂ μ := by
  classical
  obtain ⟨hl, hr'⟩ := hX.comp_eq_of_isCompressedBy hc
  have hND : 0 ≤ countND RW := by unfold countND; positivity
  have hc1 := summationC1_nonneg T.L (1 / 2) (2 * δ)
  have hXμ : X (restrBonds A μ) = X μ := by rw [← ContinuousLinearMap.comp_apply, hr']
  have key := LayerSchur.sum_hs2_apply_le (μ := restrBonds A μ) hA hA (L_le_RM hR) hδ hr
    (mul_nonneg hND hB) (fun c _ c' _ Z ↦ by
      have := expansion_entry_le hsep hδ.le hB h Φ hΦ X hX c c' Z
      rwa [zpow_zero, mul_one] at this)
    fun c hc ↦ by rw [restr_apply, ite_eq_right hc]
  rw [hXμ, ← sum_hs2_filter A (X μ) fun c hc ↦ by
    rw [← hl, ContinuousLinearMap.comp_apply, restr_apply, ite_eq_right hc]] at key
  have hin : ∑ c, hs2 (restrBonds A μ c) ≤ ∑ c, hs2 (μ c) := Finset.sum_le_sum fun c _ ↦ by
    rw [restr_apply]
    split_ifs
    · exact le_rfl
    · rw [hs2_zero0]
      exact hs2_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by have := dataNorm₂_nonneg μ; positivity, ?_⟩
  calc ∑ c, hs2 (X μ c)
      ≤ N * (4 * (countND RW * B) * summationC1 T.L (1 / 2) (2 * δ)) ^ 2 * ∑ c, hs2 (μ c) :=
        key.trans (by gcongr)
    _ = √N ^ 2 * (4 * (countND RW * B) * summationC1 T.L (1 / 2) (2 * δ)) ^ 2 *
          dataNorm₂ μ ^ 2 := by
        rw [dataNorm₂_sq, Real.sq_sqrt (Nat.cast_nonneg N)]
    _ = _ := by ring

end WalkTermFamily.IsFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}

/-- **The norm `‖·‖₂` of an operator expanded by a family on the data on `S`** (Core, the end of
the proof of `lem:unit-second-entry`(ii)): `‖X μ‖₂ ≤ 4√N N_𝒟 B c₁(½, 2δ) ‖μ‖₂` for the constants
`(B, 0, δ)` of the family, at a quadruple admissible on the torus. -/
theorem IsDataFamilyOn.dataNorm₂_le {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
    {𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
      (N := N)} {B δ : ℝ} {F : DataFamily hD RW N} (h : IsDataFamilyOn hG Sb 𝔔 B δ F) (hB : 0 ≤ B)
    (hδ : 0 < δ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R)
    (hr : summationR1 S.L (1 / 2) (2 * δ) ≤
      (((retainedBaseReblock (oldSeq S n) mw hmw hC).R * S.L ^ mw : ℕ) : ℝ))
    {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ)
    {X : (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ)} (hX : F.IsExpansion Φ X)
    (μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) :
    dataNorm₂ (X μ) ≤ 4 * √N * countND RW * B * summationC1 S.L (1 / 2) (2 * δ) * dataNorm₂ μ := by
  refine h.isFamily.dataNorm₂_le hB hδ hsep hr (A := sBondSet S n Sb) (n := n) ?_ ?_ hΦ hX μ
  · rintro c ⟨b, -, hb⟩
    exact congrArg Prod.fst hb.symm
  · have := h.isCompressedBy
    rwa [restrS_eq] at this

end CoreLean.WilsonLoop
