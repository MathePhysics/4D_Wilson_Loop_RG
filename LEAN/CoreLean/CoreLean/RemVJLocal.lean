module

public import CoreLean.WalkZone
public import CoreLean.RemTermLocal
public import CoreLean.RemUnionCube
public import CoreLean.RemRowsLocal

@[expose] public section

/-! # `𝐕_J(Y)` depends on the quadruple and on `A` on `Y` only

`lem:remainder-local`(ii): every term of `𝐕_J(Y)` has its union `Y` (F599) containing the sites within `½Ma_n` of its
point; the cube of `cube_of_ball` has `□̃⁹` in `Y` and the box of the term in `□̃¹` (`box_of_lbc_enl`,
`box_sub_enl_succ`), so the term is local on `□̃⁹ ⊂ Y` (`jacC_local`, `jacB_local`), and so is the sum (`VJQ_local`).
The bonds whose two blocks lie in `□̃⁹` have both ends in `Y` (`levelPoint_mem_of_block`).
* `VJQ_local`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {n : ℕ}
variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC

/-- **`𝐕_J(Y)` depends on the configuration and on `A` on the bonds of `Y` only.** -/
theorem VJQ_local (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ} (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (h22 : 22 * S.L ^ mw < S.L ^ S.mM) (hG : G.LieInput)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n) (rM g : ℝ)
    (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) →
      Finset (Tor (ellT (T).L (T).mT)))
    (Y : Finset (Tor (ellT (T).L (T).mT)))
    (hballC : ∀ c ∈ cset, Yr (Sum.inl c) = Y → ∀ z : Site (SequenceAverages.N0 T),
      dist ((T).ef z) (levelPoint S n (cb (hS S) S.mT S.k n c).2) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 →
      z ∈ (T).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (T).L (T).mT))), cell (piSide (S := T) S.mM n) c))
    (hballB : ∀ b ∈ bset, Yr (Sum.inr b) = Y → ∀ z : Site (SequenceAverages.N0 T),
      dist ((T).ef z) (levelPoint S n b.2) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 →
      z ∈ (T).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (T).L (T).mT))), cell (piSide (S := T) S.mM n) c))
    (Φ₁ Φ₂ : Quad T _)
    (hU : ∀ κ x, x ∈ (T).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (T).L (T).mT))), cell (piSide (S := T) S.mM n) c) ∩
        walkZone hD RW →
      x + unit _ κ ∈ (T).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (T).L (T).mT))), cell (piSide (S := T) S.mM n) c) ∩
        walkZone hD RW →
      Φ₁.U κ x = Φ₂.U κ x)
    (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n))
    (hA : ∀ μ z, levelPoint S n z ∈ (⋃ c ∈ (Y : Set (Tor (ellT (T).L (T).mT))), cell (piSide (S := T) S.mM n) c) →
      levelPoint S n (z + unit _ μ) ∈ (⋃ c ∈ (Y : Set (Tor (ellT (T).L (T).mT))), cell (piSide (S := T) S.mM n) c) →
      A₁ μ z = A₂ μ z) :
    VJQ S n mw hmw hC hG cset bset rM g Yr Φ₁ Y A₁ = VJQ S n mw hmw hC hG cset bset rM g Yr Φ₂ Y A₂ := by
  classical
  set Ys := (T).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (T).L (T).mT))), cell (piSide (S := T) S.mM n) c) with hYsd
  -- on a cube with `□̃⁹ ⊂ Y_s`
  have hloc : ∀ q : Cube T hM hR, (toDomainsDirichlet _ hM hR hD).InD q → enl (S := T) q 9 ⊆ Ys →
      (∀ κ x, x ∈ enl (S := T) q 9 → x + unit _ κ ∈ enl (S := T) q 9 → Φ₁.U κ x = Φ₂.U κ x) ∧
      (∀ μ z, blockN S n z ⊆ enl (S := T) q 9 → blockN S n (z + unit _ μ) ⊆ enl (S := T) q 9 →
        A₁ μ z = A₂ μ z) := fun q hq h9 =>
    ⟨fun κ x h1 h2 => hU κ x ⟨h9 h1, enl_subset_walkZone hq (Nat.zero_le RW) h1⟩
      ⟨h9 h2, enl_subset_walkZone hq (Nat.zero_le RW) h2⟩, fun μ z hz hz' => by
      obtain ⟨x, hx, hxe⟩ := levelPoint_mem_of_block (T) hn.le z (hz.trans h9)
      obtain ⟨x', hx', hxe'⟩ := levelPoint_mem_of_block (T) hn.le (z + unit _ μ) (hz'.trans h9)
      exact hA μ z (hxe ▸ hx) (hxe' ▸ hx')⟩
  unfold VJQ VJ
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hrR, hrY⟩ := Finset.mem_filter.1 hr
  rcases r with c | b
  · have hc : c ∈ cset := Finset.inl_mem_disjSum.1 hrR
    have hYs : ∀ z : Site (SequenceAverages.N0 T), dist ((T).ef z)
        ((T).ef (LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c, hcO c hc⟩))) <
        ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys := by
      intro z hz
      have e : (T).ef (LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c, hcO c hc⟩)) =
          levelPoint S n (cb (hS S) S.mT S.k n c).2 := LayerBump.ef_initialFine (oldSeq S n) (lbc hn ⟨c, hcO c hc⟩)
      rw [e] at hz
      exact hballC c hc hrY z hz
    obtain ⟨q, hq, -, hx0, h9⟩ := cube_of_ball mw hmw hC hn hD (by omega) h22 (lbc hn ⟨c, hcO c hc⟩)
      (fromBO_lbOf hn _) Ys hYs
    have hbox := box_of_lbc_enl mw hmw hC hn hlev hD h3L (r := 0) (by omega) hq ⟨c, hcO c hc⟩ hx0
    obtain ⟨hU', hA'⟩ := hloc q hq h9
    exact jacC_local mw hmw hC hG hn hlev hD h3L hR8 cset bset hcO rM g hq hc hbox hU' hA'
  · have hb : b ∈ bset := Finset.inr_mem_disjSum.1 hrR
    have hYs : ∀ z : Site (SequenceAverages.N0 T), dist ((T).ef z)
        ((T).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn b (hbO b hb)))) <
        ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys := by
      intro z hz
      have e : (T).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn b (hbO b hb))) = levelPoint S n b.2 :=
        LayerBump.ef_initialFine (oldSeq S n) (lbOf hn b (hbO b hb))
      rw [e] at hz
      exact hballB b hb hrY z hz
    obtain ⟨q, hq, hqn, hx0, h9⟩ := cube_of_ball mw hmw hC hn hD (by omega) h22 (lbOf hn b (hbO b hb))
      (fromBO_lbOf hn (hbO b hb)) Ys hYs
    have hself : b.2 ∈ DeltaP b.2 (hS S) := by
      show Blocks.dinf b.2 b.2 ≤ 3 * hS S + 1
      rw [RetainedUnit.dinf_self_zero]
      omega
    have hbox := box_sub_enl_succ (T) hn.le hqn h3L b.2 hself (cm_lbOf_mem hn (hbO b hb)) hx0
    obtain ⟨hU', hA'⟩ := hloc q hq h9
    exact jacB_local mw hmw hC hG hn hlev hD h3L hR8 cset bset hcO rM g hq hqn b.2 hbox hU' hA' b hself

end WalkFamilies
end CoreLean
