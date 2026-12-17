import CoreLean.RemBprimeQLocal
import CoreLean.RemRowGeom
import CoreLean.RemVQuadDef

/-! # The data on the rows of `Z(σ)` are local

`lem:remainder-local`(ii): the data `𝔟(Φ; A) = PΛB'(gA)` read on the rows of `Z(σ)` depend on the quadruple on `Y(σ)`
and on `A` at the bonds whose points lie in `Y(σ)`. At a row of the layer `n` whose bond is `b₀(c₀)`, the cube of
`central_row_cube` has `□̃⁹ ⊂ Y(σ)` and the first ends of `c₀` and of its neighbours in `□̃⁵`, so their boxes lie in
`□̃⁶` (`box_of_lbc_enl`) and `Bprime_central_local_Q` applies with `Q = □̃⁹`; at the other rows `B' = B̃` at the bond,
whose point is the point of the row, in `Z(σ) ⊂ Y(σ)` (`rowsQ_local`). A bond whose block lies in a set of fine
sites has its point there (`levelPoint_mem_of_block`).
* `levelPoint_mem_of_block`, `rowsQ_local`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The point of a block lies in every set of fine sites containing the block.** -/
lemma levelPoint_mem_of_block (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (z : Site (nn (hS S) S.mT S.k n))
    {Q : Set (Site (SequenceAverages.N0 S))} (hQ : blockN S n z ⊆ Q) :
    ∃ x ∈ Q, S.ef x = levelPoint S n z := by
  refine ⟨SFCov.ups (hS S) S.mT S.k n z, hQ ?_, ?_⟩
  · show dist (S.ef (SFCov.ups (hS S) S.mT S.k n z)) (levelPoint S n z) ≤ sp S.L S.k n / 2
    have e : S.ef (SFCov.ups (hS S) S.mT S.k n z) = levelPoint S n z := levelPoint_ups S hn z
    rw [e, dist_self]
    exact div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos n).le (by norm_num)
  · exact levelPoint_ups S hn z

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The data on the rows of `Z(σ)` are local** on `Y(σ)`. -/
theorem rowsQ_local (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ)
    {m : ℕ} {Yc σ : Set (Tor (ellT (TT).L (TT).mT))} (U₁ U₂ : Config N (SequenceAverages.N0 (TT)))
    (hU : ∀ κ x, x ∈ YSigma (S := TT) m n Yc σ → x + unit _ κ ∈ YSigma (S := TT) m n Yc σ → U₁ κ x = U₂ κ x)
    (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n))
    (hA : ∀ μ z, levelPoint S n z ∈ Yc ∪ ⋃ c ∈ σ, cell (piSide (S := TT) m n) c → A₁ μ z = A₂ μ z)
    (Φ₁ Φ₂ : Quad (TT) N) (h₁ : Φ₁.U = U₁) (h₂ : Φ₂.U = U₂) :
    rowsOf (ZSigma hD m n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g Φ₁ A₁) =
      rowsOf (ZSigma hD m n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g Φ₂ A₂) := by
  classical
  have hYC : YSigma (S := TT) m n Yc σ = (TT).ef ⁻¹' (Yc ∪ ⋃ c ∈ σ, cell (piSide (S := TT) m n) c) := rfl
  -- the bonds whose block lies in `Y(σ)`
  have hAb : ∀ μ z, blockN S n z ⊆ YSigma (S := TT) m n Yc σ → A₁ μ z = A₂ μ z := fun μ z hz => by
    obtain ⟨x, hx, hxe⟩ := levelPoint_mem_of_block (TT) hn.le z hz
    rw [hYC] at hx
    exact hA μ z (hxe ▸ hx)
  funext c
  simp only [rowsOf, rowsQ, rowsAll]
  set B₁ := BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ₁.U n) ((g : ℂ) • A₁) with hB₁
  set B₂ := BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ₂.U n) ((g : ℂ) • A₂) with hB₂
  suffices key : ∀ i : retainedLayerBonds (oldSeq S n) Set.univ, i.val = c.val →
      constraintRowL S n B₁ i = constraintRowL S n B₂ i by
    exact congrArg (fun M => ((RetainedSmallField.lieCProj hG M : G.lieCSubmodule hG) : Mat)) (key _ rfl)
  rintro ⟨iv, hiv⟩ hi
  dsimp only at hi
  subst hi
  rw [constraintRowL_apply, constraintRowL_apply]
  split_ifs with hsc
  swap
  · rfl
  refine congrArg (fun M => (((c.val.ac : ℝ) : ℂ))⁻¹ • M) ?_
  rw [hB₁, hB₂]
  -- the bond of the row
  have hcZ : c.val.val.2.1 ∈ ZSigma hD m n Yc σ := c.prop
  by_cases hz : (c.val.val.2.2, crd S n c.val.val.2.1) ∈
      cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n))
  · obtain ⟨c₀, hc₀m, e⟩ := hz
    have hc₀ : c₀ ∈ cset := Finset.mem_coe.1 hc₀m
    have hlb := lbc_eq_of_row hn ⟨c₀, hcO c₀ hc₀⟩ c.val hsc e
    have hZ : (lbc hn ⟨c₀, hcO c₀ hc₀⟩).val.2.1 ∈ ZSigma (S := TT) hD m n Yc σ := by rw [hlb]; exact hcZ
    obtain ⟨q, hq, h9, hfe⟩ := central_row_cube mw hmw' hC hn hlev h3L (by omega) ⟨c₀, hcO c₀ hc₀⟩ hZ
    have he1 : (cb (hS S) S.mT S.k n c₀).1 = c.val.val.2.2 := congrArg Prod.fst e
    have he2 : (cb (hS S) S.mT S.k n c₀).2 = crd S n c.val.val.2.1 := congrArg Prod.snd e
    rw [← he1, ← he2, h₁, h₂]
    refine Bprime_central_local_Q (TT) hn hlev cset bset rM hc₀ (Q := enl (S := TT) q 9)
      (fun c' hc' hr => ?_) (fun κ x hx1 hx2 => hU κ x (h9 hx1) (h9 hx2))
      (fun μ z hz1 _ => by
        show (g : ℂ) • A₁ μ z = (g : ℂ) • A₂ μ z
        rw [hAb μ z (hz1.trans h9)])
    exact (box_of_lbc_enl mw hmw' hC hn hlev hD h3L (r := 5) (by omega) hq ⟨c', hcO c' hc'⟩
      (hfe c' (hcO c' hc') hr)).trans (enl_mono' q (by norm_num))
  · rw [h₁, h₂]
    refine Bprime_not_central_local S cset bset rM _ _ hz ?_
    simp only [Pi.smul_apply]
    congr 1
    refine hA _ _ ?_
    have hT : c.val.val.2.1 ∈ S.TL n := by
      have h := c.val.prop.2.1
      have e : c.val.val.1 = n := hsc
      rw [e] at h
      exact h
    rw [levelPoint_crd S hn.le hT]
    obtain ⟨q, hq, h9, x, hx4, hxe⟩ := hcZ
    have hx9 : x ∈ YSigma (S := TT) m n Yc σ := h9 (enl_mono' q (by norm_num) hx4)
    rw [hYC] at hx9
    exact hxe ▸ hx9

end Quad

end RetainedUnit
end CoreLean
