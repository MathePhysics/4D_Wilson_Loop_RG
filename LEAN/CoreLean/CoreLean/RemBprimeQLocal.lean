module

public import CoreLean.RemBprimeLocal
public import CoreLean.UnitFormLocal
public import CoreLean.US8e

@[expose] public section

/-! # The locality of `B'` in the fine configuration and in `B̃`

`lem:remainder-local`(ii), "they depend on these on `Y` only": `B'(b₀(c))` at `V^{(n)} = Mⁿ(U)` reads `U` on the blocks
of the boxes of `c` and of the bonds `c' ∈ c'` whose central bonds lie in `B¹(c)` (`Vq_local_blocks`,
`BprimeW_local_central`), and `B̃` at the bonds of these boxes. So `B'(b₀(c))` agrees at `(U₁, B̃₁)` and `(U₂, B̃₂)` if
`U₁ = U₂` on a set `Q` containing these boxes and `B̃₁ = B̃₂` at the bonds whose two blocks lie in `Q`
(`Bprime_central_local_Q`); off the central bonds `B' = B̃` on `𝖻'^*` (`Bprime_not_central_local`).
* `Bprime_central_local_Q`, `Bprime_not_central_local`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

variable {N : ℕ} [NeZero N]

/-- **`B'(b₀(c₀))` is local**: it agrees at `(U₁, B̃₁)` and `(U₂, B̃₂)` if `U₁ = U₂` on `Q`, which contains the boxes of
`c₀` and of its neighbours, and `B̃₁ = B̃₂` at the bonds whose two blocks lie in `Q`. -/
theorem Bprime_central_local_Q (S : SeqDom) {n : ℕ} (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM : ℝ)
    {c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n} (hc₀ : c₀ ∈ cset) {Q : Set (Site (SequenceAverages.N0 S))}
    (hbox : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
        (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆ Q)
    {U₁ U₂ : Config N (SequenceAverages.N0 S)} (hU : ∀ κ x, x ∈ Q → x + unit _ κ ∈ Q → U₁ κ x = U₂ κ x)
    {B₁ B₂ : Form1 N (nn (hS S) S.mT S.k n)}
    (hB : ∀ μ z, blockN S n z ⊆ Q → blockN S n (z + unit _ μ) ⊆ Q → B₁ μ z = B₂ μ z) :
    BprimeW cset bset rM (Vq (hS S) S.mT S.k U₁ n) B₁ (cb (hS S) S.mT S.k n c₀).1 (cb (hS S) S.mT S.k n c₀).2 =
      BprimeW cset bset rM (Vq (hS S) S.mT S.k U₂ n) B₂ (cb (hS S) S.mT S.k n c₀).1
        (cb (hS S) S.mT S.k n c₀).2 := by
  classical
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := le_trans (by omega) (hlev n)
  -- the bonds of `B¹(c')` have their two blocks in `Q`
  have hbl : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
        (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∀ ν z, BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z →
        blockN S n z ⊆ Q ∧ blockN S n (z + unit _ ν) ⊆ Q := fun c' hc' hr ν z hz =>
    ⟨fun x hx => hbox c' hc' hr (Set.mem_biUnion (inBc_deltaP hz.1) hx),
      fun x hx => hbox c' hc' hr (Set.mem_biUnion (inBc_deltaP hz.2) hx)⟩
  have hW : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
        (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∀ ν z, BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z →
        Vq (hS S) S.mT S.k U₁ n ν z = Vq (hS S) S.mT S.k U₂ n ν z := fun c' hc' hr ν z hz =>
    Vq_local_blocks S hn.le hlev hU (hbl c' hc' hr ν z hz).1 (hbl c' hc' hr ν z hz).2
  have hR : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
        (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∀ ν z, BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z →
        restrictStarW cset bset B₁ ν z = restrictStarW cset bset B₂ ν z := fun c' hc' hr ν z hz => by
    unfold restrictStarW
    rw [hB ν z (hbl c' hc' hr ν z hz).1 (hbl c' hc' hr ν z hz).2]
  have hz0 : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1 (cb (hS S) S.mT S.k n c₀).1
      (cb (hS S) S.mT S.k n c₀).2 := bondBc_bZero (by have := hlev n; omega) _ c₀.1
  exact BprimeW_local_central hroom hn cset bset rM hc₀ (hW c₀ hc₀ (Or.inl rfl)) (hR c₀ hc₀ (Or.inl rfl))
    (hR c₀ hc₀ (Or.inl rfl) _ _ hz0)
    (fun c' hc' hb => ⟨hW c' hc' (Or.inr hb), hR c' hc' (Or.inr hb)⟩)

/-- **Off the central bonds `B'` is `B̃` on `𝖻'^*`**, local in `B̃` at the bond. -/
theorem Bprime_not_central_local (S : SeqDom) {n : ℕ} (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM : ℝ) (W₁ W₂ : Config N (nn (hS S) S.mT S.k n))
    {B₁ B₂ : Form1 N (nn (hS S) S.mT S.k n)} {ν : Fin 4} {z : FineL (hS S) S.mT S.k n}
    (hz : (ν, z) ∉ cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n)))
    (hB : B₁ ν z = B₂ ν z) :
    BprimeW cset bset rM W₁ B₁ ν z = BprimeW cset bset rM W₂ B₂ ν z := by
  classical
  rw [BprimeW_apply_not_central cset bset rM W₁ B₁ hz, BprimeW_apply_not_central cset bset rM W₂ B₂ hz]
  unfold restrictStarW
  rw [hB]

end WalkFamilies
end CoreLean
