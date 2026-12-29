module

public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.HistoryBlockLayers
public import CoreLean.WilsonLoop.Core.MinimiserSupport

/-!
# The background of regular data in the layers — `thm:minimiser`(i), `prop:history-regular`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds, in the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background", the plaquettes of the
background after an operation by `thm:minimiser`(i): the new data are regular with the constant
`δ̄_n` (the part (i) and `lem:cascade-factor`(i)), so the background `U`, the minimal
configuration on `W⁺` in the axial gauge, lies in `𝔘_{W⁺}(B₃ δ̄_n)`, and a plaquette for which `l`
is the lowest index of a layer of the label satisfies `(a_l/a_0)² |U(∂p) - 1| ≤ B₃ δ̄_n`.

The argument does not read the operation: it holds for the background of every label of an order
`m ≥ 1` at data regular on `W⁺` with a constant `ε ≤ a^v_1`, and so, under the part (i) of the
proposition, after every formation.  This file states it in that generality.

## Main statements

* `Label.layerPlaquettesLE_extend_of_mem_regularFields`: a field of `𝔘_{W⁺}(α)` of the sequence of
  a label has `A_j ≤ α` in every layer (`Label.LayerPlaquettesLE`), whatever its continuation.
* `HistoryTests.MinimiserSetting.background_mem_regularFields`: in the setting of `thm:minimiser`,
  the background of a label of an order `m ≥ 1` at data regular on `W⁺` with `ε ≤ a^v_1` lies in
  `𝔘_{W⁺}(B₃ ε)` and has the data (`thm:minimiser`(i)).
* `HistoryTests.MinimiserSetting.layerPlaquettesLE_backgroundField`: so it has `A_j ≤ B₃ ε` in
  every layer.
* `HistoryNumbers.HistoryRegular.formationLayerPlaquettes`: under `prop:history-regular`(i), the
  backgrounds of the data with a history along a formation of a label of the order `m` have
  `A_j ≤ B₃ δ̄_m` (`HistoryNumbers.FormationLayerPlaquettes`).
* `HistoryNumbers.HistoryRegular.operationLayerBound`: so do those after an operation of the order
  `n`, with `b_n = B₃ δ̄_n` (`HistoryNumbers.OperationLayerBound`).

## References

* Core, `thm:minimiser`(i), `def:regular-fields`(i), `prop:history-regular` and its proof ("an
  operation of an order `n`: the background"), `lem:cascade-factor`(i), `def:density`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-! ### The fields of `𝔘_{W⁺}(α)` in the layers -/

/-- **A field of `𝔘_{W⁺}(α)` has `A_j ≤ α` in every layer** (Core, `def:regular-fields`(i), the
proof of `prop:history-regular`(ii)): a plaquette of `W⁺` whose corners lie in the layers of
indices at least `j` lies in `W⁺ ∩ Ω_j`, so `|U(∂p) - 1| ≤ α (a₀/a_j)²`, that is
`(a_j/a_0)² |U(∂p) - 1| ≤ α`, whatever the continuation `B` of the field off `W⁺`. -/
theorem Label.layerPlaquettesLE_extend_of_mem_regularFields {m : ℕ} {ℓ : Label C m}
    {hG : G.LieInput} {α : ℝ} (hα : 0 ≤ α) {U : SupportField G ℓ.supportPlus}
    (hU : U ∈ regularFields ℓ.toDomainSeq ℓ.supportPlus hG α) (B : GField G C.size) :
    ℓ.LayerPlaquettesLE (U.extend B) fun _ ↦ α := by
  intro j hj x μ ν _ hW hsc _
  have hxΩ : plaqCorners x μ ν ⊆ ℓ.supportPlus ∩ ℓ.toDomainSeq.Ω j := fun z hz ↦
    Finset.mem_inter.2 ⟨hW hz,
      (DomainSeq.mem_toDomSeq_Ω _).1 ((Blocks.DomSeq.mem_iff _ z j).2 (hsc z hz))⟩
  have hb := plaqDev_extend_le_of_mem_regularFields ℓ.toDomainSeq hG hα hU B
    (hj.trans ℓ.ord_le) hxΩ
  calc ((C.L : ℝ) ^ j) ^ 2 * plaqDev (U.extend B) (x, μ, ν)
      ≤ ((C.L : ℝ) ^ j) ^ 2 * (α * (C.toScales.spacing 0 / C.toScales.spacing j) ^ 2) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = α * ((C.toScales.spacing 0 / C.toScales.spacing j) ^ 2 * ((C.L : ℝ) ^ 2) ^ j) := by ring
    _ = α := by rw [C.toScales.spacing_zero_div_sq_mul_pow j, mul_one]

/-! ### The background of a label in the setting of `thm:minimiser` -/

namespace HistoryTests.MinimiserSetting

variable [NeZero N] [CompactSpace G.carrier] {H : HistoryTests C G} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-- At positive order the background of regular data belongs to the constraint set
with bound `B₃ ε` (Core, `thm:minimiser`(i), `def:density`(i)). -/
theorem background_mem_constraintSet {m : ℕ} (hm : m ≠ 0) (ℓ : Label C m)
    {V : Data G C.toScales} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V ε) :
    ℓ.background H.cubeTest H.𝔱 V ∈
      constraintSet H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus H.cubeTest.hG (K.B₃ * ε) V := by
  have hM := (hS.minimiserHyp_supportPlus ℓ).toMinimiserUniquenessHyp
  rw [Label.background_of_ord_ne_zero _ _ hm, hM.measurableAxialMinimiser_eq]
  exact hM.axialMinimiser_mem_constraintSet H.𝔱 hε₀ hε hV

/-- The background of regular data is in the axial gauge (Core, `def:axial-gauge`,
`thm:minimiser`(i)). -/
theorem isAxialGaugeOn_background {m : ℕ} (hm : m ≠ 0) (ℓ : Label C m)
    {V : Data G C.toScales} {ε : ℝ} (hε : ε ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V ε) :
    ℓ.toDomainSeq.IsAxialGaugeOn ℓ.supportPlus H.𝔱 H.cubeTest.hr V
      (ℓ.background H.cubeTest H.𝔱 V) := by
  have hM := (hS.minimiserHyp_supportPlus ℓ).toMinimiserUniquenessHyp
  rw [Label.background_of_ord_ne_zero _ _ hm, hM.measurableAxialMinimiser_eq]
  exact hM.isAxialGaugeOn_axialMinimiser H.𝔱 (hV.mono hε)

/-- **The background of a label at regular data lies in `𝔘_{W⁺}(B₃ ε)` and has the data** (Core,
`thm:minimiser`(i), `def:density`(i)), in the setting of `thm:minimiser`: at the orders `m ≥ 1`,
for data regular on `W⁺` with a constant `ε ≤ a^v_1` (`ε` replaced by `0` if negative).  `W⁺` is a
support of the sequence of the label (`exists_support_toDomainSeq_eq_supportPlus`), on which the
hypotheses of the theorem hold (`minimiserHyp`), and the background is the minimiser there. -/
theorem background_mem_regularFields {m : ℕ} (hm : m ≠ 0) (ℓ : Label C m)
    {V : Data G C.toScales} {ε : ℝ} (hε : ε ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V ε) :
    ℓ.background H.cubeTest H.𝔱 V ∈
      regularFields ℓ.toDomainSeq ℓ.supportPlus H.cubeTest.hG (K.B₃ * max ε 0) ∩
        fieldsWithData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V := by
  exact hS.background_mem_constraintSet hm ℓ (le_max_right ε 0)
    (max_le hε (hS.minimiserHyp_supportPlus ℓ).a₁v_nonneg) (hV.mono (le_max_left _ _))

/-- **The background of a label at regular data has `A_j ≤ B₃ ε` in every layer** (Core,
`thm:minimiser`(i); the proof of `prop:history-regular`(ii), "an operation of an order `n`: the
background"), in the setting of `thm:minimiser`: at the orders `m ≥ 1`, for data regular on `W⁺`
with a constant `0 ≤ ε ≤ a^v_1` (`background_mem_regularFields`,
`Label.layerPlaquettesLE_extend_of_mem_regularFields`). -/
theorem layerPlaquettesLE_backgroundField {m : ℕ} (hm : m ≠ 0) (ℓ : Label C m)
    {V : Data G C.toScales} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V ε) :
    ℓ.LayerPlaquettesLE (ℓ.backgroundField H.cubeTest H.𝔱 V) fun _ ↦ K.B₃ * ε := by
  have h := (hS.background_mem_constraintSet hm ℓ hε₀ hε hV).1
  exact Label.layerPlaquettesLE_extend_of_mem_regularFields (mul_nonneg K.B₃_nonneg hε₀) h _

end HistoryTests.MinimiserSetting

/-! ### The backgrounds of the data with a history -/

namespace HistoryNumbers

variable [NeZero N] [CompactSpace G.carrier] {H : HistoryNumbers C G} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {δ : ℕ → ℝ}

/-- **The backgrounds of the data with a history have `A_j ≤ B₃ δ̄_m`** (Core,
`prop:history-regular`(i) with `thm:minimiser`(i)), in the setting of `thm:minimiser`: if the data
with a history are regular in the layers with the constants `δ̄_j` (`HistoryRegular`, the part (i)),
with `δ̄_j ≤ δ̄_m` for `j ≤ m` and `0 ≤ δ̄_m ≤ a^v_1`, then along every formation of a label of the
order `m` the backgrounds have `A_j ≤ B₃ δ̄_m` in every layer. -/
theorem HistoryRegular.formationLayerPlaquettes (hS : H.MinimiserSetting K hr hG eMc)
    (h : H.HistoryRegular δ) {m : ℕ} (hδ : ∀ j ≤ m, δ j ≤ δ m) (hδ₀ : 0 ≤ δ m)
    (ha : δ m ≤ H.cubeTest.a₁v) {ℓ : Label C m} (F : ℓ.Formation) :
    H.FormationLayerPlaquettes F fun _ ↦ K.B₃ * δ m := fun hm _ hV hχ ↦
  hS.layerPlaquettesLE_backgroundField (by omega) ℓ hδ₀ ha (h.isRegularData hm hδ F hV hχ)

/-- **The background after an operation, from `thm:minimiser`(i)** (Core, the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background"), in the setting of
`thm:minimiser`: if the data with a history are regular in the layers with the constants `δ̄_j`
(`HistoryRegular`), with `δ̄_j ≤ δ̄_n` for `j ≤ n` and `0 ≤ δ̄_n ≤ a^v_1` at the orders `n ≤ k`,
the background after an operation of the order `n` has `A_l ≤ B₃ δ̄_n` in every layer
(`OperationLayerBound` with `b_n = B₃ δ̄_n`).  The Core asks it in the layers `h(n) ≤ l ≤ n`; the
bound holds in all of them. -/
theorem HistoryRegular.operationLayerBound (hS : H.MinimiserSetting K hr hG eMc)
    (h : H.HistoryRegular δ) (hδ : ∀ n ≤ C.k, ∀ j ≤ n, δ j ≤ δ n)
    (hδ₀ : ∀ n ≤ C.k, 0 ≤ δ n) (ha : ∀ n ≤ C.k, δ n ≤ H.cubeTest.a₁v) :
    H.OperationLayerBound fun n ↦ K.B₃ * δ n := fun n ℓ f ρ hLR ↦
  h.formationLayerPlaquettes hS (hδ n ℓ.ord_le) (hδ₀ n ℓ.ord_le) (ha n ℓ.ord_le)
    (f.operation ρ hLR)

end HistoryNumbers

end CoreLean.WilsonLoop
