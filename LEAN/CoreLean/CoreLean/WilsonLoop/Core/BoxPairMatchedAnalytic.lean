module

public import CoreLean.WilsonLoop.Core.BoxPairFormNear
public import CoreLean.WilsonLoop.Core.BoxPairTransform
public import CoreLean.WilsonLoop.Core.LayerRowsFamily

/-!
# The representatives of the field of the box are holomorphic, and real at real averages

The field `F = e^{iB(B')}V` of `def:box-pair`(i), its representatives `V^r_Λ[𝐔]` and `F^d`
(`def:chain-fields`) and the transformations `d`, `hd⁻¹` between them are functions of the averages
`W = M^n(𝐔)` at the bonds in `X`.  They are holomorphic where the field of the box is defined, and
they have values in `G` if `W` has.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.IsBoxFieldDefined.analyticAt_boxPairMatch`,
  `analyticAt_boxPairMatchedField`, `analyticAt_boxPairTransform`: `d`, `F^d` and `hd⁻¹` are
  holomorphic (`analyticAt_boxPairField`, `analyticAt_boxPairBackground` are the statements for `F`
  and `V^r_Λ[𝐔]`).
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxFieldDefined.boxPairField_mem`,
  `boxPairBackground_mem`, `boxPairMatch_mem`, `boxPairMatchedField_mem`, `boxPairTransform_mem`:
  the five objects have values in `G` if the averages have.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:box-pair`(i) and the remark after it,
  `def:chain-fields`, `prop:free-data`(iii), `prop:first-configuration`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.CubeTestParams.IsBoxFieldDefined

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)} {z : BoxPairCentre C n G}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Holomorphy -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e₀ : E}
  {W : E → Config N (C.cellNum n)}

/-- **`d` is holomorphic** (Core `def:chain-fields`). -/
theorem analyticAt_boxPairMatch (H : P.IsBoxFieldDefined 𝔱 n hn Z Λ s z (W e₀))
    (hW : ∀ b ∈ C.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀)
    (x : Site (C.cellNum n)) :
    AnalyticAt ℂ (fun e ↦ (P.boxPairMatch 𝔱 n hn Z Λ s h z (W e) x : Mat)) e₀ := by
  have hR := H.isFreeDataRegion
  have hsub {b : Fin 4 × Site (C.cellNum n)}
      (hb : b ∈ (entryLines h ((C.cells n hn).pointsIn Λ) : Set _)) : b ∈ C.bondsWithin n hn Z :=
    hR.bondsMeeting_subset_bondsWithin
      (Scales.entryLines_pointsIn_subset_bondsMeeting _ _ (mem_coe.1 hb))
  exact analyticAt_forestMatch (hR.nonempty_entryLinesForest h).some
    (V := fun e ↦ P.boxPairField 𝔱 n hn Z Λ s z (W e))
    (fun b hb ↦ H.analyticAt_boxPairField hW (hsub hb)) (fun b hb ↦ hW b (hsub hb)) x

/-- **`F^d` is holomorphic** at the bonds of `T^{(n)}` in `X` (Core `def:chain-fields`). -/
theorem analyticAt_boxPairMatchedField (H : P.IsBoxFieldDefined 𝔱 n hn Z Λ s z (W e₀))
    (hW : ∀ b ∈ C.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsWithin n hn Z) :
    AnalyticAt ℂ (fun e ↦ (P.boxPairMatchedField 𝔱 n hn Z Λ s h z (W e) b.1 b.2 : Mat)) e₀ :=
  GaugeTransform.analyticAt_smul_apply (V := fun e ↦ P.boxPairField 𝔱 n hn Z Λ s z (W e))
    (H.analyticAt_boxPairMatch hW) (H.analyticAt_boxPairField hW hb)

/-- **`hd⁻¹` is holomorphic** (Core, the proof of `prop:first-configuration`). -/
theorem analyticAt_boxPairTransform (H : P.IsBoxFieldDefined 𝔱 n hn Z Λ s z (W e₀))
    (hW : ∀ b ∈ C.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀)
    (x : Site (C.cellNum n)) :
    AnalyticAt ℂ (fun e ↦ (P.boxPairTransform 𝔱 n hn Z Λ s h z (W e) x : Mat)) e₀ :=
  analyticAt_forestGauge (H.isFreeDataRegion.nonempty_gaugeTreeForest h).some
    (V := fun e ↦ P.boxPairMatchedField 𝔱 n hn Z Λ s h z (W e))
    (fun _ hb ↦ H.analyticAt_boxPairMatchedField hW
      (H.isFreeDataRegion.bondsMeeting_subset_bondsWithin
        (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb))) x

end Analytic

/-! ### Real averages -/

section Real

variable {W : Config N (C.cellNum n)}

/-- **`F = e^{iB(B')}V` has values in `G`** at averages with values in `G` (Core
`prop:free-data`(iii): `B(B') ∈ 𝔤` for `B' ∈ 𝔤`). -/
theorem boxPairField_mem (H : P.IsBoxFieldDefined 𝔱 n hn Z Λ s z W)
    (hW : ∀ b ∈ C.bondsWithin n hn Z, W b.1 b.2 ∈ G.carrier) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n hn Z) : P.boxPairField 𝔱 n hn Z Λ s z W b.1 b.2 ∈ G.carrier := by
  by_cases hbΛ : b ∈ C.bondsMeeting n hn Λ
  · have hlie (c : C.outerBonds n hn Z Λ) : bondRows W z.outer.toConfig c ∈ G.lie :=
      bondRows_mem_lie (H.bondRows_mem c) (H.norm_sub_one_lt c)
        (G.unitary _ (hW _ (mem_sdiff.1 c.2).1)) (G.unitary _ (z.outer c.1.1 c.1.2).2)
    have hrows : P.boxPairRows n hn Z Λ z W =
        fun c ↦ ⟨bondRows W z.outer.toConfig c, lie_subset_lieC (hlie c)⟩ :=
      funext fun c ↦ Subtype.ext (RetainedSmallField.lieCProj_coe P.hG (H.bondRows_mem c))
    obtain ⟨B, hB, -⟩ :=
      (isFreeDataFamily_freeDataFamily H.exists_isFreeDataFamily).mem_freeCriticalSet
        (fun c ↦ ⟨bondRows W z.outer.toConfig c, hlie c⟩) fun c ↦ by
          have h₁ := (norm_le_pi_norm (P.boxPairRows n hn Z Λ z W) c).trans H.norm_rows_lt.le
          rw [hrows] at h₁
          exact h₁
    rw [boxPairField, dite_eq_left hbΛ, hrows, ← hB]
    exact mul_mem (expU_I_smul_mem (B _).2) (z.outer b.1 b.2).2
  · rw [boxPairField, dite_eq_right hbΛ]
    exact hW b hb

/-- **`V^r_Λ[𝐔]` has values in `G`** at averages with values in `G` (Core `def:box-pair`(i)). -/
theorem boxPairBackground_mem (H : P.IsBoxFieldDefined 𝔱 n hn Z Λ s z W)
    (hW : ∀ b ∈ C.bondsWithin n hn Z, W b.1 b.2 ∈ G.carrier) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n hn Z) :
    P.boxPairBackground 𝔱 n hn Z Λ s h z W b.1 b.2 ∈ G.carrier := by
  have hg (x) := forestGauge_mem (n := C.cellNum n)
    (A := (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx))
    (T := (↑(gaugeTree h ((C.cells n hn).pointsIn Λ)) : Set (Fin 4 × Site (C.cellNum n))))
    (V := P.boxPairField 𝔱 n hn Z Λ s z W)
    (fun c hc ↦ H.boxPairField_mem hW (H.isFreeDataRegion.bondsMeeting_subset_bondsWithin
      (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ hc))) x
  exact mul_mem (mul_mem (hg _) (H.boxPairField_mem hW hb)) (inv_mem (hg _))

/-- **`d` has values in `G`** at averages with values in `G` (Core `def:chain-fields`). -/
theorem boxPairMatch_mem (H : P.IsBoxFieldDefined 𝔱 n hn Z Λ s z W)
    (hW : ∀ b ∈ C.bondsWithin n hn Z, W b.1 b.2 ∈ G.carrier) (x : Site (C.cellNum n)) :
    P.boxPairMatch 𝔱 n hn Z Λ s h z W x ∈ G.carrier := by
  have hsub {b : Fin 4 × Site (C.cellNum n)}
      (hb : b ∈ (entryLines h ((C.cells n hn).pointsIn Λ) : Set _)) : b ∈ C.bondsWithin n hn Z :=
    H.isFreeDataRegion.bondsMeeting_subset_bondsWithin
      (Scales.entryLines_pointsIn_subset_bondsMeeting _ _ (mem_coe.1 hb))
  exact forestMatch_mem (fun b hb ↦ H.boxPairField_mem hW (hsub hb)) (fun b hb ↦ hW b (hsub hb)) x

/-- **`F^d` has values in `G`** at averages with values in `G` (Core `def:chain-fields`). -/
theorem boxPairMatchedField_mem (H : P.IsBoxFieldDefined 𝔱 n hn Z Λ s z W)
    (hW : ∀ b ∈ C.bondsWithin n hn Z, W b.1 b.2 ∈ G.carrier) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n hn Z) :
    P.boxPairMatchedField 𝔱 n hn Z Λ s h z W b.1 b.2 ∈ G.carrier :=
  mul_mem (mul_mem (H.boxPairMatch_mem hW _) (H.boxPairField_mem hW hb))
    (inv_mem (H.boxPairMatch_mem hW _))

/-- **`hd⁻¹` has values in `G`** at averages with values in `G` (Core, the proof of
`prop:first-configuration`). -/
theorem boxPairTransform_mem (H : P.IsBoxFieldDefined 𝔱 n hn Z Λ s z W)
    (hW : ∀ b ∈ C.bondsWithin n hn Z, W b.1 b.2 ∈ G.carrier) (x : Site (C.cellNum n)) :
    P.boxPairTransform 𝔱 n hn Z Λ s h z W x ∈ G.carrier :=
  forestGauge_mem (fun _ hb ↦ H.boxPairMatchedField_mem hW
    (H.isFreeDataRegion.bondsMeeting_subset_bondsWithin
      (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb))) x

end Real

end CoreLean.WilsonLoop.CubeTestParams.IsBoxFieldDefined
