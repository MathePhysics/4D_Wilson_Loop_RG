module

public import CoreLean.CurrentRemainder
public import CoreLean.NearDerivBase
public import CoreLean.SS4e
public import CoreLean.WilsonLoop.Core.BackgroundField
public import CoreLean.WilsonLoop.Core.MovedPairs

/-!
# The pairs of the minimisers are gauge transforms of moved pairs

The pairs of the kind (i) of Core `def:evaluation-pairs` (`Continuum Limit Drafts/BALABAN_CORE.tex`)
are the restrictions of the pairs `(U(B), J(U(B)))` of the configurations
`U(B) = (e^{ia₀ℋ(𝔟_B)}U₀)^{w_B}` of `thm:background-field`(iii), for complex data `B` with values
in `𝔤^c`.  This file shows that these pairs are the gauge transforms by `w_B` of the moved pairs of
the pair of `U₀` by `ℋ(𝔟_B)` with `ψ' = 0` (`eq:moved-pair`), the second entries at the interior
bonds of the domain (Core, the proofs of `prop:near-derivatives`(v) and `prop:polarisation`(i):
"the moved pair over the trivial pair is `(e^{ia₀𝐀}, J(e^{ia₀𝐀}))`"); so the bounds of
`eq:shift-domain` of `ℋ(𝔟_B)` place them among the pairs of the constructions.  Two families of
such configurations are read:

* the background fields at a base `(V₀, U₀)` (`RetainedVariational.IsBackgroundFieldOn`), at every
  base, in particular at the trivial base on the tori of the chains, where for real `B` the
  configuration `U(B)` is the moved minimiser of the torus;
* upstream's charts at the trivial pair (`RetainedSmallField.ZoneChart`, with the field
  `zoneH c B = ℋ(B)` and the configuration `zoneE c B = e^{ia₀ℋ(B)}`), on which upstream proves
  `prop:near-derivatives`.

## Main statements

* `CoreLean.RetainedVariational.IsBackgroundFieldOn.ofCurrent_J`: the pair of `U(B)` on `X` is
  the gauge transform by `w_B` of the moved pair of the pair of `U₀` by `ℋ(𝔟_B)` with `ψ' = 0`, for
  complex `B` in the polydisc.
* `CoreLean.WilsonLoop.zoneE_eq_expMul`: `zoneE c B = e^{ia₀ ℋ(B)}`, the trivial configuration
  moved by `zoneH c B`.
* `CoreLean.WilsonLoop.ofCurrent_zoneE_U`, `CoreLean.WilsonLoop.ofCurrent_zoneE_J`: the pair of
  `zoneE c B` on `X` is the moved pair of the trivial pair by `ℋ(B)` with `ψ' = 0`.
* `CoreLean.RetainedSmallField.Fcur_eq_currentRemainder`, `RetainedSmallField.movedSecond_eq`:
  upstream's remainder and second entry of the moved pair (in its encoding on `SeqDom`) are
  `currentRemainder` and the formula of `PairOn.move`.

## Implementation notes

* Upstream's `AverageHolo.moveC U (a • A)` is `e^{iaA}U` (`CoreLean.expMul`) by
  `RetainedSmallField.SignedPerm.expMul_eq_moveC` (also `WalkLocal.expMul_eq_moveC` at the
  spacing `a₀`).

## References

* Core `def:evaluation-pairs`(i), `thm:background-field`(iii), `eq:moved-minimiser`,
  `eq:current-covariance`, `prop:near-derivatives`(v), `prop:polarisation`(i), `eq:moved-pair`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages SequenceIndex PairConcrete
  RetainedVariational

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))}
  {j : ℕ} {hj : j ≤ S.k}

/-- **The base configuration of a chart is trivial**: upstream's supported trivial configuration
`zoneOne`, continued by `1` off its support, is the configuration `1`. -/
@[simp]
theorem supportedConfigValue_zoneOne :
    supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (zoneOne S Q Z j hj) = 1 := by
  funext μ x
  simp only [supportedConfigValue, zoneOne, restrictSupport]
  split_ifs <;> rfl

/-- **The configuration of a chart is the trivial configuration moved by its field**:
`zoneE c B = e^{ia₀ℋ(B)}`, `ℋ(B) = zoneH c B` (Core `thm:background-field`(iii) at the trivial
pair). -/
theorem zoneE_eq_expMul (c : ZoneChart S Q Z j hj) (B : LBond (zoneT S Q Z j hj) → Mat) :
    zoneE c B = expMul (aC (zoneT S Q Z j hj)) (zoneH c B) 1 := by
  refine (SignedPerm.expMul_eq_moveC (n := SequenceAverages.N0 S) _ _ _).symm.trans
    (congrArg _ ?_)
  exact supportedConfigValue_zoneOne

/-- **The first entry of the pair of a chart is that of the moved trivial pair** (Core
`def:evaluation-pairs`(i) over the trivial gauge field). -/
theorem ofCurrent_zoneE_U (c : ZoneChart S Q Z j hj) (B : LBond (zoneT S Q Z j hj) → Mat)
    (a : ℂ) (X : Finset (Site (SequenceAverages.N0 S))) (b : bondsIn X) :
    (PairOn.ofCurrent a hG X (zoneE c B)).U b =
      ((PairOn.trivial : PairOn N X).move (aC (zoneT S Q Z j hj)) hG (zoneH c B) 0).U b := by
  rw [zoneE_eq_expMul]
  rfl

/-- **The second entry of the pair of a chart is that of the moved trivial pair** at the interior
bonds of `X` (Core `def:evaluation-pairs`(i) over the trivial gauge field; the proof of
`prop:near-derivatives`(v)): `J(e^{ia₀ℋ(B)})` is the second entry of the move of the trivial pair by
`ℋ(B)` with `ψ' = 0`, at the spacing `a₀` of the chart. -/
theorem ofCurrent_zoneE_J (c : ZoneChart S Q Z j hj) (B : LBond (zoneT S Q Z j hj) → Mat)
    (X : Finset (Site (SequenceAverages.N0 S))) (b : bondsIn X) (hb : b.1 ∈ innerBondsIn X) :
    (PairOn.ofCurrent (aC (zoneT S Q Z j hj)) hG X (zoneE c B)).J b =
      ((PairOn.trivial : PairOn N X).move (aC (zoneT S Q Z j hj)) hG (zoneH c B) 0).J b := by
  refine Eq.trans ?_ (PairOn.trivial_move_J (n := SequenceAverages.N0 S) (A := zoneH c B) b hb).symm
  rw [zoneE_eq_expMul]
  rfl

end WilsonLoop

namespace RetainedVariational

open Lattices SequenceIndex PairConcrete WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {aV0 r ε' B₃ B₆ B₆' δ₂ βb : ℝ}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₀ : Config N (SequenceAverages.N0 S)}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {w : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 S) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The pair of the configuration of a background field**, second entry (Core
`def:evaluation-pairs`(i), `thm:background-field`(iii), `eq:current-covariance`): for complex `B`
in the polydisc, at an interior bond of `X` the second entry of the pair of
`U(B) = (e^{ia₀φ(B)}U₀)^{w(B)}` is that of the gauge transform by `w(B)` of the moved pair of the
pair of `U₀` by `φ(B)` with `ψ' = 0`, since `w(B)` takes its values in `G^c`.  The first entries
agree at every bond and every `B` (`PairOn.ofCurrent_gauge_expMul_U`, with upstream's
`RetainedSmallField.SignedPerm.expMul_eq_moveC`). -/
theorem IsBackgroundFieldOn.ofCurrent_J
    (h : IsBackgroundFieldOn S hG aV0 V₀ U₀ r ε' B₃ B₆ B₆' δ₂ βb φ w)
    {B : LBond S → Matrix (Fin N) (Fin N) ℂ} (hB : B ∈ rowPolydiscC G (LBond S) r)
    (X : Finset (Site (SequenceAverages.N0 S))) (b : bondsIn X) (hb : b.1 ∈ innerBondsIn X) :
    (PairOn.ofCurrent (aC S) hG X ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B))).J b =
      (((PairOn.ofCurrent (aC S) hG X U₀).move (aC S) hG (φ B) 0).gauge (w B)).J b := by
  rw [← RetainedSmallField.SignedPerm.expMul_eq_moveC]
  exact PairOn.ofCurrent_gauge_expMul_J _ _ (h.gauge_mem_complexified B hB) b hb

end RetainedVariational

namespace RetainedSmallField

open PairConcrete WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (S : Lattices.SeqDom) (hG : G.LieInput)

/-- Upstream's remainder `𝐅(𝐔, 𝐀)` of `eq:current-expansion` is `currentRemainder` at the spacing
`a₀` of the sequence. -/
theorem Fcur_eq_currentRemainder (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    Fcur S hG U A = currentRemainder (aC S) hG U A :=
  rfl

/-- Upstream's second entry `eq:moved-pair` of the moved pair,
`𝐉' = 𝐉 + D^*_𝐔(D_𝐔𝐀) + D_𝐔ψ' + 𝐅(𝐔, 𝐀)`, is the formula of `PairOn.move` at the spacing `a₀`
of the sequence. -/
theorem movedSecond_eq (U : Config N (SequenceAverages.N0 S))
    (J A : Form1 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) :
    movedSecond S hG U J A ψ =
      J + (Ds2 (aC S) U (D1 (aC S) U A) + D0 (aC S) U ψ + currentRemainder (aC S) hG U A) := by
  funext μ x
  simp only [movedSecond, Fcur_eq_currentRemainder, Pi.add_apply]
  abel

end RetainedSmallField

end CoreLean
