module

public import CoreLean.WilsonLoop.Core.LabelDataComplexAnalytic

/-!
# Holomorphic families of the data of a label at a complex pair

## Main statement

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_labelData_complex_analytic` gives the
  conclusion of Core `lem:label-data-complex` along analytic families, for use in
  `cor:label-data-orders`.

## Implementation notes

We choose the uniform smallness constant `c₀` at most `c₁₄`.  Then `prop:box-pair` at `ε` gives
the box property at each parameter value in `IsNearRealFields`, including at the boundary.
The family need only be analytic on the bonds used to form the data.

## References

* Core, `lem:label-data-complex`, `def:label-data`, `prop:box-pair`, `cor:label-data-orders`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}

/-- **The data and configurations of every stage are defined and holomorphic on `𝒫`** (Core,
`lem:label-data-complex`).  Under the hypotheses of `exists_labelData_complex`, including
regularity at the real centre, the same bounds hold along any family of the averages, the box
field and the stage coordinates analytic at `e₀` in a complex normed space.  Only its value at
`e₀` needs to lie in the closed set `IsNearRealFields`.  As in `IsMovedStage`, the field and
its gradient are bounded separately. -/
theorem HasSupportMovedMinimiser.exists_labelData_complex_analytic
    (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄)
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) :
    ∃ Kc Cgm c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cgm ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ → ∀ t : RetainedGauge.TransportRule,
      𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X) (ε rc : ℝ), 0 < rc → rc ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₀ → ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (F : ComplexData N C.toScales)
        (Br : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ),
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, Br i b ∈ G.lie ∧ ‖Br i b‖ ≤ c₀) →
      ∀ Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG,
      Z.data.toComplex = hX.lastStageData hL 𝔫 V.toConfig
        (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig) Br F →
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ c₀) →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤ c →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Vn : E → Config N (C.cellNum n))
        (B : E → ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (A : E → Label.StageForms N C n P.toOperationParams) (e₀ : E),
      hX.IsNearRealFields hL V Br Z.coord rc (Vn e₀) (B e₀) (A e₀) →
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), AnalyticAt ℂ (fun e ↦ (Vn e b.1 b.2 : Mat)) e₀) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, AnalyticAt ℂ (fun e ↦ B e i b) e₀) →
      (∀ m hm, AnalyticAt ℂ (fun e ↦ A e m hm) e₀) →
        hX.IsLabelDataDefined hL 𝔫 Z (hX.lastStageData hL 𝔫 (Vn e₀)
          (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) (Vn e₀))
          (B e₀) F) (A e₀) ∧
        ∀ m ≤ P.depth, hX.IsMovedStage hL 𝔫 Z (hX.lastStageData hL 𝔫 (Vn e₀)
          (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) (Vn e₀))
          (B e₀) F) (A e₀) Kd.B₆ Cgm m (Kc ^ (P.depth + 1 - m) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)) ∧
        (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
          AnalyticAt ℂ (fun e ↦ (hX.pairLabelData hL 𝔫 Z (hX.lastStageData hL 𝔫 (Vn e)
            (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
              (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) (Vn e))
            (B e) F) (A e) m i b.1 b.2 : Mat)) e₀) ∧
        ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
          AnalyticAt ℂ (fun e ↦ (hX.pairLabelConfig hL 𝔫 Z (hX.lastStageData hL 𝔫 (Vn e)
            (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
              (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) (Vn e))
            (B e) F) (A e) m b.1 b.2 : Mat)) e₀ := by
  obtain ⟨Kc, Cgm, c₀, hKc, hCgm, hc₀, hdata⟩ :=
    hS.exists_labelData_complex hK hMc hc₁₄ hC₂₄ hbox
  refine ⟨Kc, Cgm, min c₀ c₁₄, hKc, hCgm, lt_min hc₀ hc₁₄, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c, hc, hstage⟩ := hdata a ha (le_min_iff.mp ha₀).1
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε rc hrc hrcε h16 h5 hsm V hV R F Br hBr Z hZdata hZ hZc hb₀
    E _ _ Vn B A e₀ hnear hVn hB hA
  obtain ⟨hsm₀, hsm₁₄⟩ := le_min_iff.mp hsm
  obtain ⟨hdef, hmove⟩ := hstage C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε rc hrc hrcε h16 h5 hsm₀ V hV R F
    Br (fun i hi b hb ↦ (hBr i hi b hb).imp_right fun h ↦ (le_min_iff.mp h).1)
    Z hZdata hZ (fun m hm ↦ (le_min_iff.mp (hZc m hm)).1) hb₀ (Vn e₀) (B e₀) (A e₀) hnear
  have hpair := hbox C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε (hrc.trans_le hrcε) h16 h5 hsm₁₄ V hV R
    (Vn e₀) (hnear.isMoveOn.mono subset_rfl hrcε)
  exact ⟨hdef, fun m hm ↦ ⟨hmove m hm, hdef.analyticAt hpair hVn hB hA hm⟩⟩

end CoreLean.WilsonLoop
