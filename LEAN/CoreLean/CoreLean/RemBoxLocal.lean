module

public import CoreLean.RemBprimeQLocal
public import CoreLean.RemBoxEnl
public import CoreLean.RemTransFrame

@[expose] public section

/-! # The locality of `B'` on the box of a site, and of the gauge-fixing term

`lem:remainder-local`(ii): at a cube `□` of the index `n` whose `□̃¹` contains the box of a site `y`:
* every central bond `b₀(c₀)` with a block in the box has its first end in `□̃¹`, the box of `c₀` in `□̃²` and the boxes
  of its neighbours in `□̃³` (`box_of_lbc_enl`), so `B'` at the bonds of the box agrees at `(U₁, B̃₁)` and `(U₂, B̃₂)` if
  `U₁ = U₂` on `□̃⁹` and `B̃₁ = B̃₂` at the bonds whose first block lies in `□̃⁹` (`Bprime_box_local`);
* `G_y` at `(V, B)` reads `V` and `B` on the bonds of `B(y)` only (`trans_local`; `gaugeTerm_local`).
* `Bprime_box_local`, `gaugeTerm_local`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RelativeAverage

open Lattices LatticePaths

variable {N n : ℕ} [NeZero n]

/-- **`G_y` at `(V, B)` reads `V` and `B` on the bonds of `B(y)` only.** -/
lemma gaugeTerm_local [NeZero N] {h : ℕ} (hn : 4 * h + 2 ≤ n) {V V' : Config N n} {B B' : Form1 N n} {y : Site n}
    (hV : ∀ μ z, AxialReference.Bm y h z → AxialReference.Bm y h (z + unit n μ) → V μ z = V' μ z)
    (hB : ∀ μ z, AxialReference.Bm y h z → AxialReference.Bm y h (z + unit n μ) → B μ z = B' μ z) :
    gaugeTerm V B y h = gaugeTerm V' B' y h := by
  unfold gaugeTerm
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trans_local hn (V := AverageHolo.moveC V B) (V' := AverageHolo.moveC V' B')
    (fun μ z h1 h2 => by simp only [AverageHolo.moveC, hV μ z h1 h2, hB μ z h1 h2]) x,
    trans_local hn (V := V) (V' := V') hV x]

end RelativeAverage

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

variable {N : ℕ} [NeZero N] {S : SeqDom} {n : ℕ}
variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC

/-- **`B'` at the bonds of the box of a site is local** on `□̃⁹`, for a cube `□` whose `□̃¹` contains the box. -/
theorem Bprime_box_local (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM : ℝ)
    {q : Cube T hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) (hqn : (q.1 : ℕ) = n) (yl : Site (nn (hS S) S.mT S.k n))
    (hbox : (⋃ z ∈ DeltaP yl (hS S), blockN S n z) ⊆ enl (S := T) q 1)
    {U₁ U₂ : Config N (SequenceAverages.N0 T)}
    (hU : ∀ κ x, x ∈ enl (S := T) q 9 → x + unit _ κ ∈ enl (S := T) q 9 → U₁ κ x = U₂ κ x)
    {B₁ B₂ : Form1 N (nn (hS S) S.mT S.k n)}
    (hB : ∀ μ z, blockN S n z ⊆ enl (S := T) q 9 → blockN S n (z + unit _ μ) ⊆ enl (S := T) q 9 → B₁ μ z = B₂ μ z)
    (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k n)) (hz : z ∈ DeltaP yl (hS S)) :
    BprimeW cset bset rM (Vq (hS S) S.mT S.k U₁ n) B₁ ν z = BprimeW cset bset rM (Vq (hS S) S.mT S.k U₂ n) B₂ ν z := by
  by_cases hc : (ν, z) ∈ cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n))
  · obtain ⟨c₀, hc₀m, e⟩ := hc
    have hc₀ : c₀ ∈ cset := Finset.mem_coe.1 hc₀m
    have hν : (cb (hS S) S.mT S.k n c₀).1 = ν := congrArg Prod.fst e
    have hz' : (cb (hS S) S.mT S.k n c₀).2 = z := congrArg Prod.snd e
    subst hν hz'
    have hx1 : LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c₀, hcO c₀ hc₀⟩) ∈ enl (S := T) q 1 :=
      hbox (Set.mem_biUnion hz (cm_lbOf_mem hn (central_mem_bO S hn c₀ (hcO c₀ hc₀))))
    have hb2 := box_of_lbc_enl mw hmw hC hn hlev hD h3L (r := 1) (by omega) hq ⟨c₀, hcO c₀ hc₀⟩ hx1
    refine Bprime_central_local_Q (T) hn hlev cset bset rM hc₀ (Q := enl (S := T) q 9) (fun c' hc' hr => ?_) hU
      hB
    rcases hr with e' | hb
    · subst e'
      exact hb2.trans (CoreLean.WalkFamilies.enl_mono q (by norm_num))
    · have hx2 : LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hcO c' hc'⟩) ∈ enl (S := T) q 2 :=
        hb2 (bond_mem_boxR hn hb (central_mem_bO S hn c' (hcO c' hc')))
      exact (box_of_lbc_enl mw hmw hC hn hlev hD h3L (r := 2) (by omega) hq ⟨c', hcO c' hc'⟩ hx2).trans
        (CoreLean.WalkFamilies.enl_mono q (by norm_num))
  · exact Bprime_not_central_local S cset bset rM _ _ hc
      (hB ν z (fun x hx => CoreLean.WalkFamilies.enl_mono q (by norm_num) (hbox (Set.mem_biUnion hz hx))) (by
        have hx : SFCov.ups (hS S) S.mT S.k n z ∈ blockN S n z := by
          show dist (S.ef (SFCov.ups (hS S) S.mT S.k n z)) (levelPoint S n z) ≤ sp S.L S.k n / 2
          have e : S.ef (SFCov.ups (hS S) S.mT S.k n z) = levelPoint S n z := levelPoint_ups S hn.le z
          rw [e, dist_self]
          exact div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos n).le (by norm_num)
        exact (block_step_sub_enl (T) hn.le hqn h3L z ν hx (hbox (Set.mem_biUnion hz hx))).trans
          (CoreLean.WalkFamilies.enl_mono q (by norm_num))))

end WalkFamilies
end CoreLean
