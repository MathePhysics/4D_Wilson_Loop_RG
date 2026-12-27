module

public import CoreLean.WilsonLoop.Core.BoxPairReal

/-!
# The box at a pair reads the averages on the bonds in `X` with no end in `Λ_X`

The objects of the box at a pair (`def:box-pair` of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) are functions of the averages `M^n(𝐔)` on the bonds of
`T^{(n)}` in `X` with no end in `Λ_X`, the bonds `C.outerBonds n hn Z Λ` of the pair of regions
`Z ⊃ Λ`.  Here they are functions of a configuration on all bonds of `T^{(n)}`, and this file shows
that on the bonds in `X` they read it on these bonds only.  It is used at the new background, whose
averages are the field `V_n` of the term on these bonds and not on the others.

## Main statements

* `CoreLean.WilsonLoop.forestGauge_congr`: the transformation into the gauge of a forest reads the
  field on the forest only.
* `CoreLean.WilsonLoop.CubeTestParams.boxPairBackground_apply_congr`, `boxPairConfig_congr`,
  `boxPairReference_apply_congr`: the statement for `V^r_Λ[𝐔]`, `U^r_0[𝐔]` and `V_0[𝐔]`.

## References

* Core, `def:box-pair`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The transformation into the gauge of a forest reads the field on the bonds of the forest
only** (`RootedForest.transform_congr`). -/
theorem forestGauge_congr {n : ℕ} {K : Type*} [Group K] {A : Set (Site n)}
    {T : Set (Fin 4 × Site n)} {V V' : Fin 4 → Site n → K}
    (h : ∀ b ∈ T, V b.1 b.2 = V' b.1 b.2) : forestGauge A T V = forestGauge A T V' := by
  unfold forestGauge
  split_ifs with hF
  · exact hF.some.transform_congr h
  · rfl

/-- **The field in the gauge of a forest reads the field on the forest and at the bond.** -/
theorem forestGauge_smul_apply_congr {n : ℕ} {K : Type*} [Group K] {A : Set (Site n)}
    {T : Set (Fin 4 × Site n)} {V V' : Fin 4 → Site n → K}
    (h : ∀ b ∈ T, V b.1 b.2 = V' b.1 b.2) {b : Fin 4 × Site n} (hb : V b.1 b.2 = V' b.1 b.2) :
    (forestGauge A T V • V) b.1 b.2 = (forestGauge A T V' • V') b.1 b.2 := by
  rw [GaugeTransform.smul_apply, GaugeTransform.smul_apply, forestGauge_congr h, hb]

/-- **`M^n(Q^{s*}_n V) = V`** (Core, the remark after `def:cube-minimiser`), for a configuration. -/
theorem Scales.complexStraightData_self {N : ℕ} {S : Scales} {n : ℕ} (hn : n ≤ S.k)
    (V : Config N (S.cellNum n)) : S.complexStraightData n hn V n = V := by
  have h (y : Site (S.cellNum n)) : (S.cells n hn).cubeOf ((S.cells n hn).centre y) = y :=
    (S.cells n hn).cubeOf_centre y
  have hn₁ := S.two_mul_L_add_two_le hn
  funext μ y
  refine (Scales.complexStraightData_apply hn le_rfl V μ y).trans
    ((ite_eq_right fun e ↦ ?_).trans (congrArg (V μ) (h y)))
  have e' : unit (S.cellNum n) μ = 0 := left_eq_add.1 ((h y).symm.trans (e.trans (h _)))
  have : Fact (1 < S.cellNum n) := ⟨by nlinarith [S.three_le_L]⟩
  exact one_ne_zero ((congrFun e' μ).symm.trans (Pi.single_eq_same μ 1)).symm

/-- **The data `M^i(Q^{s*}_n V)` on a union `Z` of cells of `T^{(n)}`** read `V` on the bonds of
`T^{(n)}` in `Z` only (Core, `lem:chain-transport`(iii)), at the bonds of the scales `i ≤ n` with
both ends in `Z`. -/
theorem Scales.complexStraightData_congr {N : ℕ} {S : Scales} {n : ℕ} {hn : n ≤ S.k}
    {Z : Finset (Site S.size)} (hZ : (S.cells n hn).IsUnion Z) {V V' : Config N (S.cellNum n)}
    (h : ∀ b ∈ S.bondsWithin n hn Z, V b.1 b.2 = V' b.1 b.2) {i : ℕ} (hin : i ≤ n) {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsWithin i hi Z) :
    S.complexStraightData n hn V i b.1 b.2 = S.complexStraightData n hn V' i b.1 b.2 := by
  rw [Scales.complexStraightData_apply hn hin, Scales.complexStraightData_apply hn hin]
  split_ifs with hc
  · rfl
  · exact h _ (Scales.mem_bondsWithin_of_cubeOf_ne hn hZ hin hb hc)

namespace CubeTestParams

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)} {z : BoxPairCentre C n G}
  {W W' : Config N (C.cellNum n)}

/-- **The field `e^{iB(B')}V` of the box at a pair** (Core, `def:box-pair`(i)) reads `M^n(𝐔)`
on the bonds in `X` with no end in `Λ_X` only, at the bonds in `X` and those with an end in `Λ_X`:
at the latter it reads `M^n(𝐔)` through `B'`. -/
theorem boxPairField_apply_congr (hW : ∀ b ∈ C.outerBonds n hn Z Λ, W b.1 b.2 = W' b.1 b.2)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ C.bondsMeeting n hn Λ → b ∈ C.bondsWithin n hn Z) :
    P.boxPairField 𝔱 n hn Z Λ s z W b.1 b.2 = P.boxPairField 𝔱 n hn Z Λ s z W' b.1 b.2 := by
  have hrows : P.boxPairRows n hn Z Λ z W = P.boxPairRows n hn Z Λ z W' := by
    funext c
    rw [boxPairRows, boxPairRows, bondRows_congr (hW c.1 c.2) rfl]
  unfold boxPairField
  split_ifs with hbΛ
  · rw [hrows]
  · exact hW b (mem_sdiff.2 ⟨hb hbΛ, hbΛ⟩)

/-- **The background `V^r_Λ[𝐔]` on the bonds in `X`** (Core, `def:box-pair`(i)) reads `M^n(𝐔)` on
those with no end in `Λ_X` only: `G_r` is a set of bonds with an end in `Λ_X`. -/
theorem boxPairBackground_apply_congr (hW : ∀ b ∈ C.outerBonds n hn Z Λ, W b.1 b.2 = W' b.1 b.2)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsWithin n hn Z) :
    P.boxPairBackground 𝔱 n hn Z Λ s h z W b.1 b.2 =
      P.boxPairBackground 𝔱 n hn Z Λ s h z W' b.1 b.2 :=
  forestGauge_smul_apply_congr (n := C.cellNum n) (fun _ hc ↦ boxPairField_apply_congr hW
    fun h' ↦ (h' (C.gaugeTree_pointsIn_subset_bondsMeeting h Λ (mem_coe.1 hc))).elim)
      (boxPairField_apply_congr hW fun _ ↦ hb)

variable [NeZero N]

/-- **The configuration `U^r_0[𝐔]`** (Core, `def:box-pair`(ii)) reads `M^n(𝐔)` on the bonds in `X`
with no end in `Λ_X` only. -/
theorem boxPairConfig_congr (hZ : (C.cells n hn).IsUnion Z)
    (hW : ∀ b ∈ C.outerBonds n hn Z Λ, W b.1 b.2 = W' b.1 b.2) :
    P.boxPairConfig 𝔱 n hn Z Λ s h z W = P.boxPairConfig 𝔱 n hn Z Λ s h z W' := by
  rw [boxPairConfig, boxPairConfig]
  refine congrArg _ ?_
  rw [ComplexData.toLayer_eq_toLayer_iff]
  intro i hi b hb
  by_cases hbZ : b ∈ C.bondsWithin i hi Z
  swap
  · rw [ComplexData.piecewise_apply_of_notMem hi hbZ, ComplexData.piecewise_apply_of_notMem hi hbZ]
  have hin := le_of_mem_layerBonds_freeSeq hb
  rw [ComplexData.piecewise_apply_of_mem hi hbZ, ComplexData.piecewise_apply_of_mem hi hbZ]
  exact Scales.complexStraightData_congr hZ
    (fun c hc ↦ boxPairBackground_apply_congr hW hc) hin hbZ

/-- **The reference field `V_0[𝐔]` of the box at a pair** (Core, `def:box-pair`(iv)) reads
`M^n(𝐔)` on the bonds in `X` with no end in `Λ_X` only, at the bonds in `X`. -/
theorem boxPairReference_apply_congr (hZ : (C.cells n hn).IsUnion Z)
    (hW : ∀ b ∈ C.outerBonds n hn Z Λ, W b.1 b.2 = W' b.1 b.2) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsWithin i hi Z) :
    P.boxPairReference 𝔱 n hn Z Λ s h z W i b.1 b.2 =
      P.boxPairReference 𝔱 n hn Z Λ s h z W' i b.1 b.2 := by
  have hform : P.boxPairForm 𝔱 n hn Z Λ s h z W = P.boxPairForm 𝔱 n hn Z Λ s h z W' := by
    rw [boxPairForm, boxPairForm, boxPairConfig_congr hZ hW]
  rcases eq_or_ne i n with rfl | hin
  · rw [boxPairReference, boxPairReference, Function.update_self, Function.update_self,
      GaugeTransform.smul_apply, GaugeTransform.smul_apply, boxPairBackground_apply_congr hW hb,
      boxPairGauge, boxPairGauge, hform]
  · rw [boxPairReference, boxPairReference, Function.update_of_ne hin, Function.update_of_ne hin,
      hform]

end CubeTestParams

end CoreLean.WilsonLoop
