module

public import CoreLean.WilsonLoop.Core.BoxExpansionFamily
public import CoreLean.WilsonLoop.Core.ComplexExponentIntegral
public import CoreLean.WilsonLoop.Lattice.ChartExtension

/-!
# The function `I^r_X` in the chart of an outer field

Core `prop:box-denominator`, "The extension": at a real outer field `e^{iB'} V` the integral `𝒥` of
the box is that of the exponent `Φ(B') - Ψ(B')` of the family of `Label.IsBoxExponentFamily`.  So
the logarithm `exponentNegLog` of the integral at complex `B'` is a holomorphic extension of `I^r_X`
in the chart `B' ↦ e^{iB'} V` of the outer fields.

## Main definitions

* `CoreLean.WilsonLoop.Label.remainderOn`: `I^r_X` as a function of the field on the bonds in `X`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.remainderOn_restrict`: at the restriction of a field it is
  `I^r_X`.
* `CoreLean.WilsonLoop.Label.IsBoxExponentFamily.ofReal_boxChartIntegral`: the integral at a real
  outer field near `V`.
* `CoreLean.WilsonLoop.Label.IsBoxExponentFamily.isChartExtension_remainderOn`: the extension of
  `I^r_X` in the chart at `V`.

## Implementation notes

The fields of the chart live on all the bonds in `X`, so that the values at the real fields are
`I^r_X` whether the background is defined or not (`Label.IsSmallOld.boxRemainder_congr`).  The
extension reads their outer part only.

## References

* Core, `prop:box-denominator` ("The integral", "The extension"), `def:box-background`(iii).
-/

@[expose] public section

open Finset MeasureTheory Module Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} {C : CubeSystem}

/-- **`I^r_X` as a function of the field on the bonds in `X`** (Core `prop:box-denominator`): its
value at the field which equals `v` there and `1` elsewhere. -/
def remainderOn (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ) (hG : G.LieInput)
    (v : C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) → G.carrier) : ℝ :=
  ℓ.boxRemainder P X 𝔫 R s hG (GField.glue _ v 1)

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {hG : G.LieInput}
  {V : GField G (C.cellNum n)}

/-- `I^r_X` reads the field on the bonds in `X` only. -/
theorem IsSmallOld.remainderOn_restrict (hX : ℓ.IsSmallOld P.toOperationParams X) :
    ℓ.remainderOn P X 𝔫 R s hG (GField.restrict _ V) = ℓ.boxRemainder P X 𝔫 R s hG V :=
  hX.boxRemainder_congr hG fun b hb ↦
    GField.glue_of_mem (μ := b.1) (x := b.2) (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb)

/-- **Where the background is defined, `I^r_X` reads the outer field only** (Core
`prop:box-denominator`, the remark after the proposition). -/
theorem IsSmallOld.remainderOn_eq (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    {v : C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) → G.carrier}
    (hv : ∀ b, b.1 ∉ ℓ.treatedBoxBonds P X → v b = V b.1.1 b.1.2) :
    ℓ.remainderOn P X 𝔫 R s hG v = ℓ.boxRemainder P X 𝔫 R s hG V := by
  rw [← boxRemainder_glue hG hV (GField.restrict (ℓ.treatedBoxBonds P X) (GField.glue _ v 1)),
    remainderOn]
  refine hX.boxRemainder_congr hG fun b hb ↦ ?_
  by_cases hbΛ : b ∈ ℓ.treatedBoxBonds P X
  · rw [GField.glue_of_mem (B := ℓ.treatedBoxBonds P X) hbΛ, GField.restrict_apply]
  · have hbX := Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb
    rw [GField.glue_of_notMem (B := ℓ.treatedBoxBonds P X) hbΛ, GField.glue_of_mem hbX, hv _ hbΛ]

/-- The part of a field on the bonds in `X` on the outer bonds. -/
def outerPart {E : Type*} (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx)
    (B : C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) → E) :
    C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → E :=
  fun b ↦ B ⟨b.1, (Scales.mem_outerBonds.1 b.2).1⟩

theorem norm_outerPart_le {E : Type*} [SeminormedAddCommGroup E]
    (B : C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) → E) :
    ‖ℓ.outerPart P X B‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ ↦ norm_le_pi_norm B _

variable [NeZero N] {ε₁ r α C_G C₀ κ c g ε B₈ r₀ κ₂ C_H τ η : ℝ}
  {Φ Ψ : (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule hG) →
      (↥(ℓ.boxFreeBonds P X R) → lieCSubmodule hG) → ℂ}

namespace IsBoxExponentFamily

variable (h : ℓ.IsBoxExponentFamily P X 𝔫 R s hG V ε₁ r α C_G C₀ κ Φ Ψ)
  (hc : c = P.M₀ * (𝔫.ε n).toReal) (hg : g = 𝔫.g n)
  (hcut : ∀ B', ‖B'‖ < ε₁ → IsExponentCutoff hG (Φ B') (Ψ B') r α C_G C₀ κ 𝔫.κs g c η)
  (hF : ∀ B' : C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → G.lie,
    (∀ b, ‖(B' b : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ε₁) → ∃ Ve,
      𝔫.cubeTest.FreeDataProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) (GField.vary _ B' 1 V) Ve ε s B₈)
  (hsmall : B₈ * (C.M : ℝ) ^ 6 * ε + 4 * ((1 + 𝔫.κs) * c) ≤ s)
include h hc hg hcut hF hsmall

/-- **The integral `𝒥` at a real outer field near `V`** (Core `prop:box-denominator`, "The
extension") is that of the exponent of the family. -/
theorem ofReal_boxChartIntegral {B' : C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → G.lie}
    (hB' : ‖(fun b ↦ ⟨B' b, lie_subset_lieC (B' b).2⟩ : _ → lieCSubmodule hG)‖ < ε₁) :
    (ℓ.boxChartIntegral P X 𝔫 R s hG (GField.vary _ B' 1 V) : ℂ) =
      exponentIntegral hG (fun B ↦ Φ (fun b ↦ ⟨B' b, lie_subset_lieC (B' b).2⟩) B -
        Ψ (fun b ↦ ⟨B' b, lie_subset_lieC (B' b).2⟩) B) 𝔫.κs g c := by
  subst hc hg
  have hB (b) : ‖(B' b : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ε₁ :=
    (norm_le_pi_norm (fun b ↦ ⟨B' b, lie_subset_lieC (B' b).2⟩ : _ → lieCSubmodule hG) b).trans
      hB'.le
  have H := hcut _ hB'
  obtain ⟨Ve, hVe⟩ := hF B' hB
  rw [boxChartIntegral_eq_integral (h.hasBoxBackground B' hB) hVe H.softness_pos
    (pos_of_mul_pos_right H.cutoff_pos P.M₀_pos.le) hsmall, exponentIntegral,
    ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change ((exponentCutoff 𝔫.κs (𝔫.g n) (P.M₀ * (𝔫.ε n).toReal) x * _ * _ : ℝ) : ℂ) = _
  by_cases hx : exponentCutoff 𝔫.κs (𝔫.g n) (P.M₀ * (𝔫.ε n).toReal) x = 0
  · simp only [hx, zero_mul, Complex.ofReal_zero]
  have hxr (b) := (H.norm_val_smul_le hx b).trans
    (by linarith [H.cutoff_pos, H.cutoff_le_radius] : _ ≤ r)
  have hA := h.ofReal_boxWeightAction_sub B' hB (𝔫.g n • x) hxr
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
    Complex.ofReal_neg, hA, Complex.ofReal_pow]
  rfl

variable {rG : ℝ} {L : ℕ} {K : MinimiserConstants G rG L} {hr : G.IsLogRadius rG} {eMc : ℕ}
  (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P.toOperationParams X)
  (hcov : CoversLogBall G.lieInput_of_compactSpace ((1 + 𝔫.κs) * c)) (hr₀ : r₀ ≤ ε₁)
  (hQ : ∀ B', ‖B'‖ < r₀ → IsSmallPhaseForm
    (complexSecondOrderForm (fun B ↦ Φ B' B - Ψ B' B) (LieSpace.toLieC hG)) κ₂ C_H τ)
  (hκ₂ : 0 < κ₂) (hτ₀ : 0 ≤ τ)
  (hτ : finrank ℝ (↥(ℓ.boxFreeBonds P X R) → LieSpace hG) * (τ / 2) ≤ 1 / 8)
  (htail : 2 * (finrank ℝ (LieSpace hG) : ℝ) * Fintype.card ↥(ℓ.boxFreeBonds P X R) *
    Real.exp (-(κ₂ * (c / g) ^ 2 / (2 * N * finrank ℝ (LieSpace hG)))) ≤ 1 / 16)
include hS hX hcov hr₀ hQ hκ₂ hτ₀ hτ htail

/-- **The holomorphic extension of `I^r_X` in the chart at `V`** (Core `prop:box-denominator`, "The
extension"): on `‖B'‖_∞ < r₀` it is `-log 𝒢 - log(𝒥/𝒢)` for the exponent at `B'`. -/
theorem isChartExtension_remainderOn :
    IsChartExtension (fun v ↦ (ℓ.remainderOn P X 𝔫 R s hG v : ℂ)) (GField.restrict _ V) r₀
      fun B ↦ exponentNegLog hG
        (fun Y ↦ Φ (ℓ.outerPart P X B) Y - Ψ (ℓ.outerPart P X B) Y) 𝔫.κs g c where
  differentiableOn := by
    have hd : DifferentiableOn ℂ (Function.uncurry fun B' B ↦ Φ B' B - Ψ B' B)
        (ball 0 ε₁ ×ˢ ball 0 r) := h.differentiableOn_left.sub h.differentiableOn_right
    have hp : Differentiable ℂ (ℓ.outerPart (E := lieCSubmodule hG) P X) :=
      differentiable_pi.2 fun _ ↦ differentiable_apply _
    exact (differentiableOn_exponentNegLog hd hr₀ (fun B' hB' ↦ hcut B' (hB'.trans_le hr₀)) hQ hκ₂
      hτ₀ hτ htail).comp hp.differentiableOn fun B hB ↦
        mem_ball_zero_iff.2 ((norm_outerPart_le B).trans_lt (mem_ball_zero_iff.1 hB))
  eq_of_mem_lie B hB hBl V' hV' := by
    let B' : C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → G.lie := fun b ↦
        ⟨((ℓ.outerPart P X B b : lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ), hBl _⟩
    have hB₀ := (norm_outerPart_le (ℓ := ℓ) (P := P) B).trans_lt hB
    have hBε := hB₀.trans_le hr₀
    have H := hcut _ hBε
    have hbg := h.hasBoxBackground B' fun b ↦ (norm_le_pi_norm (ℓ.outerPart P X B) b).trans hBε.le
    have hv (b : C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (hb : b.1 ∉ ℓ.treatedBoxBonds P X) : V' b = GField.vary _ B' 1 V b.1.1 b.1.2 := by
      refine Subtype.ext ((hV' b).trans ?_)
      rw [GField.vary_of_mem _ _ _ (Scales.mem_outerBonds.2 ⟨b.2, hb⟩), Subgroup.coe_mul,
        coe_oneParam, Complex.ofReal_one, mul_one]
      rfl
    obtain ⟨hJ, hlog⟩ := H.exponentNegLog_eq_neg_log (hQ _ hB₀) hκ₂ hτ₀ hτ htail
      (h.ofReal_boxChartIntegral hc hg hcut hF hsmall (B' := B') hBε)
    subst hc hg
    rw [hlog, hX.remainderOn_eq hbg hv, boxRemainder_eq_neg_log_boxChartIntegral hS
      ⟨hbg, H.softness_pos, pos_of_mul_pos_right H.cutoff_pos P.M₀_pos.le, hcov⟩ H.coupling_pos hJ]

end IsBoxExponentFamily

end CoreLean.WilsonLoop.Label
