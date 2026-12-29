module

public import CoreLean.WilsonLoop.Core.StageActionSupport

/-!
# The action of a stage on a component and on its support

The configurations `c^{(m)}_X` of a stage are formed on the support `X ∩ W⁺` and continued by the
prescribed data of the layer zero (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:label`).
For a weight whose plaquettes of nonzero weight lie in a set `Y ⊆ X` on whose bonds of the layer
zero two complex data of the stage agree, the difference of the actions on `X` at the two data is
that on the support: the plaquettes off `W⁺` cancel.

## Main statements

* `HasSupportMovedMinimiser.plaquetteActionOn_pairMinimiser_sub_eq_componentSupport`.

## References

* Core, `def:label`, the convention after `def:successive-sequences`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **The difference of the actions of a stage on `X` is that on the support `X ∩ W⁺`** (Core, the
convention after `def:successive-sequences`) for a weight `ζ` whose plaquettes of nonzero weight lie
in a set `Y ⊆ X` on whose bonds of the layer zero the two complex data agree: the plaquettes off
`W⁺` cancel (`HasSupportMovedMinimiser.plaquetteActionOn_pairMinimiser_sub_eq`). -/
theorem HasSupportMovedMinimiser.plaquetteActionOn_pairMinimiser_sub_eq_componentSupport
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {C : CubeSystem} {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ}
    {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {a : ℝ} (ha : 0 ≤ a) (haK : Kd.Cd' * a ≤ K.a₁v)
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) {m : ℕ}
    (hm : P.oldOrder n + m ≤ n) {W₁ W₂ : ComplexData N C.toScales} {s : ℝ}
    (hsa : s ≤ Kd.Cd * a) (hs : s < Real.log 2)
    (hW₁ : ∃ b ∈ rowPolydiscC G (LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) s,
      retainedBackgroundMovedData ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toLayer
        (hX.stageLocalSeq hL 𝔫 m)) b = W₁.toLayer (hX.stageLocalSeq hL 𝔫 m))
    (hW₂ : ∃ b ∈ rowPolydiscC G (LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) s,
      retainedBackgroundMovedData ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toLayer
        (hX.stageLocalSeq hL 𝔫 m)) b = W₂.toLayer (hX.stageLocalSeq hL 𝔫 m))
    {Y : Finset (Site C.size)} (hYX : Y ⊆ (C.pi n ℓ.ord_le).unionSites X)
    (h₀ : ∀ b ∈ bondsIn Y, b.2 ∉ (hX.stageSeq hL m).Ω 1 →
      (b.1, b.2.cast C.cellNum_zero.symm) ∈
        (hX.stageLocalSeq hL 𝔫 m).layerBonds 0 (Nat.zero_le _) →
      W₂ 0 b.1 (b.2.cast C.cellNum_zero.symm) = W₁ 0 b.1 (b.2.cast C.cellNum_zero.symm))
    {ζ : Site C.size × Fin 4 × Fin 4 → ℝ}
    (hζ : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 → p ∈ plaquettesIn Y) :
    plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (hX.pairMinimiser hL 𝔫 Z m W₂) -
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (hX.pairMinimiser hL 𝔫 Z m W₁) =
      plaquetteActionOn (ℓ.componentSupport X) ζ (hX.pairMinimiser hL 𝔫 Z m W₂) -
        plaquetteActionOn (ℓ.componentSupport X) ζ (hX.pairMinimiser hL 𝔫 Z m W₁) := by
  have hzY (p) (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
      (hpY : p ∉ plaquettesIn Y) : ζ p = 0 :=
    by_contra fun h0 ↦ hpY (hζ p hp h0)
  have hzS (p) (hp : p ∈ plaquettesIn (ℓ.componentSupport X))
      (hpY : p ∉ plaquettesIn (Y ∩ ℓ.supportPlus)) : ζ p = 0 := by_contra fun h0 ↦ hpY <| by
    obtain ⟨hlt, hpS⟩ := mem_plaquettesIn.1 hp
    exact mem_plaquettesIn.2 ⟨hlt, fun z hz ↦ mem_inter.2
      ⟨(mem_plaquettesIn.1 (hζ p (plaquettesIn_mono (ℓ.componentSupport_subset X) hp) h0)).2 hz,
        (Label.mem_componentSupport.1 (hpS hz)).2⟩⟩
  have hYs : Y ∩ ℓ.supportPlus ⊆ ℓ.componentSupport X := inter_subset_inter hYX subset_rfl
  rw [plaquetteActionOn_eq_of_subset hYX hzY, plaquetteActionOn_eq_of_subset hYX hzY,
    hS.plaquetteActionOn_pairMinimiser_sub_eq hMc h𝔫 ha haK hZ hm hsa hs hW₁ hW₂ h₀ ζ,
    ← plaquetteActionOn_eq_of_subset hYs hzS, ← plaquetteActionOn_eq_of_subset hYs hzS]

end CoreLean.WilsonLoop

end

end
