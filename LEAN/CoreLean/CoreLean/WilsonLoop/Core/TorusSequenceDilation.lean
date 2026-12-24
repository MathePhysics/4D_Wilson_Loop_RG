module

public import CoreLean.RetainedUnitForm
public import CoreLean.WilsonLoop.Core.ScalesDilation
public import CoreLean.WilsonLoop.Core.SeqDomDilation
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Core.TorusChain

@[expose] public section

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
* `CoreLean.WilsonLoop.DomainSeq.isDilation_torus`: on two readings of the same lattices
  (`Scales.IsDilation`), the torus sequences of an order `p ≤ k, k'` have the transported domains.
* `CoreLean.WilsonLoop.DomainSeq.isDilation_torus_toSeqDom`: on two readings of the same lattices
  (the same `L` and `m_𝕋' + k' = m_𝕋 + k`), the upstream torus sequences of an order `p ≤ k, k'`
  are dilations of each other, with the factor of the readings (`dilationFactor_toSeqDom`).
* `CoreLean.WilsonLoop.DomainSeq.isDilation_torus_toSeqDom_torusChain`: the torus sequences of the
  order `p ≤ j + 1` on the torus `𝕋_m` of the step `n + 1` and on the torus `𝕋_{m+n-j}` of the step
  `j + 1`, the two readings of `ZeroCouplingSetting.levelMoment_eq_zeroCouplingMoment`;
  `dilationFactor_torus_toSeqDom_torusChain`: the factor is `L^{n-j}`.

## References

* [WL] Section 4.1, the proof of `lem:infinite-volume` (the change of units).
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

/-- **The torus sequences of two readings of a torus are related** (`DomainSeq.IsDilation`): on two
readings `S`, `S'` of the same lattices, the torus sequences `𝕋 = Ω_1 = ⋯ = Ω_p`, `p ≤ k, k'`,
have the transported domains, `𝕋` up to `p` and `∅` beyond. -/
theorem isDilation_torus {S S' : Scales} (h : S.IsDilation S') {e e' : ℕ} (he : e ≤ S.mT)
    (he' : e' ≤ S'.mT) (R R' : ℕ) {p : ℕ} (hp : p ≤ S.k) (hp' : p ≤ S'.k) :
    (torus S e he R p hp).IsDilation h (torus S' e' he' R' p hp') := by
  refine ⟨fun j ↦ ?_⟩
  by_cases hj : j ≤ p
  · rw [torus_Ω_of_le hj, torus_Ω_of_le hj, Site.map_castEquiv_univ]
  · rw [torus_Ω_of_lt (Nat.lt_of_not_ge hj), torus_Ω_of_lt (Nat.lt_of_not_ge hj), Finset.map_empty]

/-- **The factor of two dilated upstream sequences is the factor of the readings**: if the upstream
sequences of two sequences of domains on `S`, `S'` are dilations of each other, their factor is
`S.dilationFactor S' = L^{k-k'}`. -/
theorem dilationFactor_toSeqDom {S S' : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S'.mT}
    {R R' : ℕ} [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'}
    (hD : D.toSeqDom.IsDilation D'.toSeqDom) :
    D.toSeqDom.dilationFactor D'.toSeqDom = S.dilationFactor S' := by
  rw [hD.factor_eq, toSeqDom_k, toSeqDom_k, toSeqDom_L, Scales.dilationFactor]

/-- **The torus sequences of two readings of a torus are dilations of each other**: on two readings
`S`, `S'` of the same lattices (`Scales.IsDilation`: the same `L` and `m_𝕋' + k' = m_𝕋 + k`), the
upstream sequences of the torus sequences `𝕋 = Ω_1 = ⋯ = Ω_p`, `p ≤ k, k'`, with the same block
size `L^e` and separation `R`, are dilations of each other (`Lattices.SeqDom.IsDilation`), with
the factor `S.dilationFactor S'` (`dilationFactor_toSeqDom`). -/
theorem isDilation_torus_toSeqDom {S S' : Scales} (h : S.IsDilation S') {e : ℕ} (he : e ≤ S.mT)
    (he' : e ≤ S'.mT) (R : ℕ) [NeZero R] {p : ℕ} (hp : p ≤ S.k) (hp' : p ≤ S'.k) :
    (torus S e he R p hp).toSeqDom.IsDilation (torus S' e he' R p hp').toSeqDom where
  L_eq := h.L_eq
  mT_add_k := h.mT_add_k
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
(`dilationFactor_torus_toSeqDom_torusChain`); the two scales are two readings of the same
lattices (`Scales.isDilation_torusChain`).  These are the sequences of the two sides of
`ZeroCouplingSetting.levelMoment_eq_zeroCouplingMoment`. -/
theorem isDilation_torus_toSeqDom_torusChain (hj : j ≤ n) (R : ℕ) [NeZero R] {p : ℕ}
    (hp : p ≤ j + 1) :
    (torus (Scales.torusChain L hL h3 n e m) e Scales.le_mT_torusChain R p
        (hp.trans (by simp; omega))).toSeqDom.IsDilation
      (torus (Scales.torusChain L hL h3 j e (m + (n - j))) e Scales.le_mT_torusChain R p
        (by simpa using hp)).toSeqDom :=
  isDilation_torus_toSeqDom (Scales.isDilation_torusChain hj) _ _ R _ _

/-- The factor of the dilation of the two readings of the level `j + 1` is `L^{n-j}`. -/
theorem dilationFactor_torus_toSeqDom_torusChain (hj : j ≤ n) (R : ℕ) [NeZero R] {p : ℕ}
    (hp : p ≤ j + 1) :
    (torus (Scales.torusChain L hL h3 n e m) e Scales.le_mT_torusChain R p
        (hp.trans (by simp; omega))).toSeqDom.dilationFactor
      (torus (Scales.torusChain L hL h3 j e (m + (n - j))) e Scales.le_mT_torusChain R p
        (by simpa using hp)).toSeqDom = (L : ℝ) ^ (n - j) := by
  rw [dilationFactor_toSeqDom (isDilation_torus_toSeqDom_torusChain hj R hp),
    Scales.dilationFactor_torusChain hj]

end WilsonLoop.DomainSeq

end CoreLean
