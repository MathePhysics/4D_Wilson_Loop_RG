import CoreLean.RetainedUnitForm
import CoreLean.WilsonLoop.Core.SeqDomDilation
import CoreLean.WilsonLoop.Core.SequenceTruncate
import CoreLean.WilsonLoop.Core.TorusChain

/-!
# The torus sequences of two readings of a torus are dilations of each other

The torus `𝕋_m` of the chain `𝔗_∞` for the step `n + 1` ([WL] Section 4.1,
`Scales.torusChain L hL h3 n e m`, with `k = n + 1`) is the torus `𝕋_{m+n-j}` of the chain for the
step `j + 1` (`k' = j + 1`), read in the units `a_{j+1} = 1` instead of `a_{n+1} = 1`
(`Scales.cellNum_torusChain_add_sub`).  The objects of the level `j + 1` live on the torus
sequence `𝕋 = Ω_1 = ⋯ = Ω_{j+1}` (`DomainSeq.torus`, Core `thm:small-field-step`, the torus
setting) and on its old sequence (upstream's `RetainedUnit.oldSeq`, Core `def:unit-form`).  This
file shows that the upstream sequences of the two readings are dilations of each other, by the
factor `L^{n-j}` (`Lattices.SeqDom.IsDilation`), and that taking the old sequence commutes with
the dilation.

## Main statements

* `CoreLean.RetainedUnit.oldSeq_eq_truncate`: upstream's old sequence of a step is its truncation
  `SeqDom.truncate`.
* `CoreLean.Lattices.SeqDom.IsDilation.oldSeq`: the old sequences of two dilated sequences are
  dilated.
* `CoreLean.WilsonLoop.DomainSeq.isDilation_torus_toSeqDom`: on two scales with the same `L` and the
  same fine lattice (`m_𝕋' + k' = m_𝕋 + k`), the torus sequences of an order `p ≤ k, k'` are
  dilations of each other.
* `CoreLean.WilsonLoop.DomainSeq.isDilation_torus_toSeqDom_torusChain`: the torus sequences of the
  order `p ≤ j + 1` on the torus `𝕋_m` of the step `n + 1` and on the torus `𝕋_{m+n-j}` of the step
  `j + 1`, the two readings of `ZeroCouplingSetting.levelMoment_eq_zeroCouplingMoment`;
  `dilationFactor_torus_toSeqDom_torusChain`: the factor is `L^{n-j}`.

## References

* [WL] Section 4.1, the proof of `lem:infinite-volume` (the change of units); ledger row 430.
* Core `thm:small-field-step` (the torus setting), `def:unit-form` (the old sequence).
-/

noncomputable section

namespace CoreLean

open Lattices

/-- **Upstream's old sequence of a step is the truncation** `SeqDom.truncate` after the order of
the step. -/
theorem RetainedUnit.oldSeq_eq_truncate (S : SeqDom) (n : ℕ) :
    RetainedUnit.oldSeq S n = S.truncate n :=
  rfl

/-- **The old sequences of a step of two dilated sequences are dilated** (Core `def:unit-form`:
the operators `G₁`, `H₁` of the form of the unit lattice are those of the old sequence). -/
protected theorem Lattices.SeqDom.IsDilation.oldSeq {S S' : SeqDom} (h : S.IsDilation S')
    (n : ℕ) : (RetainedUnit.oldSeq S n).IsDilation (RetainedUnit.oldSeq S' n) :=
  h.truncate n

namespace WilsonLoop.DomainSeq

/-- **The torus sequences of two readings of a torus are dilations of each other**: on two scales
with the same `L` and the same fine lattice (`m_𝕋' + k' = m_𝕋 + k`), the upstream sequences of the
torus sequences `𝕋 = Ω_1 = ⋯ = Ω_p`, `p ≤ k, k'`, with the same block size `L^e` and separation
`R`, are dilations of each other (`Lattices.SeqDom.IsDilation`). -/
theorem isDilation_torus_toSeqDom {S S' : Scales} (hL : S'.L = S.L)
    (hmk : S'.mT + S'.k = S.mT + S.k) {e : ℕ} (he : e ≤ S.mT) (he' : e ≤ S'.mT) (R : ℕ)
    [NeZero R] {p : ℕ} (hp : p ≤ S.k) (hp' : p ≤ S'.k) :
    (torus S e he R p hp).toSeqDom.IsDilation (torus S' e he' R p hp').toSeqDom where
  L_eq := hL
  mT_add_k := hmk
  mM_eq := rfl
  R_eq := rfl
  Ω_eq j := by
    rw [toSeqDom_Ω, toSeqDom_Ω]
    by_cases hj : j ≤ p
    · rw [torus_Ω_of_le hj, torus_Ω_of_le hj, Scales.toTorus_univ, Scales.toTorus_univ]
      exact (Set.image_univ_of_surjective (EquivLike.surjective _)).symm
    · rw [torus_Ω_of_lt (Nat.lt_of_not_ge hj), torus_Ω_of_lt (Nat.lt_of_not_ge hj),
        Scales.toTorus_empty, Scales.toTorus_empty]
      exact (Set.image_empty _).symm

variable {L : ℕ} {hL : Odd L} {h3 : 3 ≤ L} {n e m j : ℕ}

/-- **The two readings of the level `j + 1` of the torus `𝕋_m` of the step `n + 1`**: the torus
sequence of an order `p ≤ j + 1` on `𝕋_m` of the step `n + 1` (`k = n + 1`) and on `𝕋_{m+n-j}` of
the step `j + 1` (`k' = j + 1`) are dilations of each other, by the factor `L^{n-j}`
(`dilationFactor_torus_toSeqDom_torusChain`).  These are the sequences of the two sides of
`ZeroCouplingSetting.levelMoment_eq_zeroCouplingMoment` (ledger row 430). -/
theorem isDilation_torus_toSeqDom_torusChain (hj : j ≤ n) (R : ℕ) [NeZero R] {p : ℕ}
    (hp : p ≤ j + 1) :
    (torus (Scales.torusChain L hL h3 n e m) e Scales.le_mT_torusChain R p
        (hp.trans (by simp; omega))).toSeqDom.IsDilation
      (torus (Scales.torusChain L hL h3 j e (m + (n - j))) e Scales.le_mT_torusChain R p
        (by simpa using hp)).toSeqDom := by
  refine isDilation_torus_toSeqDom ?_ ?_ _ _ R _ _
  · rfl
  · simp only [Scales.torusChain_mT, Scales.torusChain_k]
    omega

/-- The factor of the dilation of the two readings of the level `j + 1` is `L^{n-j}`. -/
theorem dilationFactor_torus_toSeqDom_torusChain (hj : j ≤ n) (R : ℕ) [NeZero R] {p : ℕ}
    (hp : p ≤ j + 1) :
    (torus (Scales.torusChain L hL h3 n e m) e Scales.le_mT_torusChain R p
        (hp.trans (by simp; omega))).toSeqDom.dilationFactor
      (torus (Scales.torusChain L hL h3 j e (m + (n - j))) e Scales.le_mT_torusChain R p
        (by simpa using hp)).toSeqDom = (L : ℝ) ^ (n - j) := by
  rw [(isDilation_torus_toSeqDom_torusChain hj R hp).factor_eq]
  simp only [toSeqDom_k, Scales.torusChain_k, toSeqDom_L, Scales.torusChain_L]
  rw [← zpow_natCast]
  congr 1
  omega

end WilsonLoop.DomainSeq

end CoreLean
