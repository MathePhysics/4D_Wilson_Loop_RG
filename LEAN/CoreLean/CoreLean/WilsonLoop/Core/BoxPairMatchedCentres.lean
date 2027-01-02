module

public import CoreLean.WilsonLoop.Core.BoxPairMatched

/-!
# The matched field of a box is a function of its background

The field `F^d` of the box of a pair and the background `V^r_Λ` are representatives of one orbit: the first agrees with the averages of the pair on `𝗀_Λ`, and the second is `1` on the tree `G_r`. The transformation between them is determined by its values, and so `F^d` is the same about two centres if `V^r_Λ` is.

* `CubeTestParams.boxPairMatchedField_congr_background`: two centres with the same background.

Core, `def:chain-fields`, `def:box-pair`(i), and the comparison of two formations after `prop:membership-operation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.CubeTestParams

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The field `F^d` is the match of the background `V^r_Λ` to the averages** (Core, `def:chain-fields`): the transformation `d` is the only one of the points of the box after which a representative of the orbit agrees with the averages on `𝗀_Λ`. -/
theorem boxPairMatchedField_eq_match_background {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)} {z : BoxPairCentre C n G} {W : Config N (C.cellNum n)}
    (hR : C.IsFreeDataRegion n hn Z Λ) :
    P.boxPairMatchedField 𝔱 n hn Z Λ s h z W =
      forestMatch (K := GLN) (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx) (entryLines h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))) (P.boxPairBackground 𝔱 n hn Z Λ s h z W) W • P.boxPairBackground 𝔱 n hn Z Λ s h z W := by
  obtain ⟨g, hg⟩ : ∃ g : GaugeTransform GLN (C.cellNum n), g = forestGauge (K := GLN) (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx) (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))) (P.boxPairField 𝔱 n hn Z Λ s z W) := ⟨_, rfl⟩
  have hV : P.boxPairBackground 𝔱 n hn Z Λ s h z W = g • P.boxPairField 𝔱 n hn Z Λ s z W := by rw [hg]; rfl
  obtain ⟨e, he⟩ : ∃ e : GaugeTransform GLN (C.cellNum n), e = forestMatch (K := GLN) (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx) (entryLines h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))) (P.boxPairBackground 𝔱 n hn Z Λ s h z W) W := ⟨_, rfl⟩
  have hd : e * g = P.boxPairMatch 𝔱 n hn Z Λ s h z W := by
    refine eq_boxPairMatch hR (fun x hx ↦ ?_) fun b hb ↦ ?_
    · have h₁ : e x = 1 := by
        rw [he]
        exact GaugeTransform.mem_trivialOff.1 forestMatch_mem_trivialOff x (mt mem_coe.1 hx)
      have h₂ : g x = 1 := by
        rw [hg]
        exact GaugeTransform.mem_trivialOff.1 (forestGauge_mem_trivialOff (P.boxPairField 𝔱 n hn Z Λ s z W)) x (mt mem_coe.1 hx)
      change e x * g x = 1
      rw [h₁, h₂, one_mul]
    · rw [mul_smul, ← hV, he]
      exact forestMatch_smul_apply (hR.nonempty_entryLinesForest h).some (mem_coe.2 hb)
  rw [← he, hV, ← mul_smul, hd]
  rfl

/-- **The field `F^d` is the same about two centres with the same background** (Core, `def:chain-fields`, the comparison of two formations after `prop:membership-operation`), on the bonds with an end in the box, for averages which agree on `𝗀_Λ`. -/
theorem boxPairMatchedField_congr_background {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)} {z z' : BoxPairCentre C n G} {W W' : Config N (C.cellNum n)}
    (hR : C.IsFreeDataRegion n hn Z Λ)
    (hV : ∀ b ∈ C.bondsMeeting n hn Λ, P.boxPairBackground 𝔱 n hn Z Λ s h z W b.1 b.2 = P.boxPairBackground 𝔱 n hn Z Λ s h z' W' b.1 b.2)
    (hW : ∀ b ∈ entryLines h ((C.cells n hn).pointsIn Λ), W b.1 b.2 = W' b.1 b.2)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsMeeting n hn Λ) :
    P.boxPairMatchedField 𝔱 n hn Z Λ s h z W b.1 b.2 = P.boxPairMatchedField 𝔱 n hn Z Λ s h z' W' b.1 b.2 := by
  have hm : forestMatch (K := GLN) (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx) (entryLines h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))) (P.boxPairBackground 𝔱 n hn Z Λ s h z W) W =
      forestMatch (K := GLN) (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx) (entryLines h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))) (P.boxPairBackground 𝔱 n hn Z Λ s h z' W') W' :=
    forestMatch_congr (hR.nonempty_entryLinesForest h).some
      (fun c hc ↦ hV c (Scales.entryLines_pointsIn_subset_bondsMeeting _ _ (mem_coe.1 hc))) fun c hc ↦ hW c (mem_coe.1 hc)
  rw [boxPairMatchedField_eq_match_background hR, boxPairMatchedField_eq_match_background hR, hm, GaugeTransform.smul_apply, GaugeTransform.smul_apply, hV b hb]

end CoreLean.WilsonLoop.CubeTestParams
