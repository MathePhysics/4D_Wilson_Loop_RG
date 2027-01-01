module

public import CoreLean.WilsonLoop.Core.StageOuterBox

/-!
# The bonds of the comparison of the last stage with the second configuration

Core, the proof of `prop:third-configuration`, `eq:cut-sequence`, `def:localised-sequence`: a bond of a layer of the outer part of the cut sequence, localised to a component `X`, keeps its layer in the last stage, or it is next to `𝒲₂`, where the sequence is cut, or it is next to the complement of `X`,
where it is localised.  On a bond at whose ends the comparison is made after a small transformation, the difference of the averages changes by the size of the transformation.

* `Label.AreSmallOld.layerBonds_outerSeqOn_cases`: **the three kinds of bonds**.
* `GaugeGroup.exists_expU_eq_of_gauge`: the difference of two values after a small transformation.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ} {G : GaugeGroup N}

/-- **The three kinds of bonds** (Core, the proof of `prop:third-configuration`): for a part `X₀` of the component `X`, a bond in `X₀ ∖ 𝒲₂` of the layer `i` of the outer part of the cut sequence localised to `X₀` is a bond of the layer `i` of the last stage; or `i < h` and it has an end within `4M_c a_h` of `𝒲₂`; or it has an end within half a cube
of `π_n` of the complement of `X₀`. -/
theorem Label.AreSmallOld.layerBonds_outerSeqOn_cases [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L} {X X₀ : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hX₀ : X₀ ⊆ X)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X₀ ∩ ℓ.chainOuterRegion P 𝒳)) :
    b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi ∨
      (i < P.oldOrder n ∧ b ∈ C.bondsMeeting i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (4 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)))) ∨
      ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X₀, 2 * dinf ((C.cells i hi).centre b.2) y < C.M * C.R n * C.L ^ n ∨ 2 * dinf ((C.cells i hi).centre (b.2 + unit _ b.1)) y < C.M * C.R n * C.L ^ n := by
  obtain ⟨h₀, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
  -- an end in the next domain of the last stage
  have key {z : Site C.size} (hz : z ∈ (C.pi n ℓ.ord_le).unionSites X₀ ∩ ℓ.chainOuterRegion P 𝒳) (hz' : z ∉ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).Ω (i + 1)) (hzN : z ∈ ((h𝒳 X hX).stageSeq hL P.depth).Ω (i + 1)) :
      (i < P.oldOrder n ∧ z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (4 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) ∨ ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X₀, 2 * dinf z y < C.M * C.R n * C.L ^ n := by
    obtain ⟨hzX, hzO⟩ := mem_inter.1 hz
    have hzX' : z ∈ (C.pi n ℓ.ord_le).unionSites X := CubeGrid.unionSites_mono hX₀ hzX
    have hold : z ∈ ℓ.chainOldΩ P 𝒳 (i + 1) := (h𝒳.mem_stageSeq_Ω_iff hX hL hzX').1 hzN
    have hin : i + 1 ≤ n := by
      by_contra h
      have h' := (h𝒳.mem_chainOldΩ_iff hX hzX').1 hold
      rw [reducedΩ_of_gt (not_le.1 h)] at h'
      exact notMem_empty z h'
    by_cases hd : ∀ y ∈ ((C.pi n ℓ.ord_le).unionSites X₀)ᶜ, C.M * C.R n * C.L ^ n ≤ 2 * dinf z y
    · refine .inl ?_
      have hm : z ∈ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X₀) n (i + 1) := by
        rw [minimalΩ_of_le hin]
        exact C.mem_minimalDomain_of_le_two_mul_dinf hL 𝔫.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le hd hin
      have hcut : z ∉ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (i + 1) := fun h ↦ hz' (mem_inter.2 ⟨h, hm⟩)
      refine ⟨?_, ?_⟩
      · by_contra h
        refine hcut ((h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL _ _ hzO _).2 ?_)
        rw [chainCutSeq_Ω, chainCutΩ_of_gt (by omega)]
        exact hold
      · by_contra h
        exact hcut ((h𝒳.mem_chainOuterSeq_Ω_iff_of_notMem_siteNbhd hL _ _ h _).2 hold)
    · push Not at hd
      obtain ⟨y, hy, hd⟩ := hd
      exact .inr ⟨y, mem_compl.1 hy, hd⟩
  have hst {z : Site C.size} (h : z ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).Ω i) : z ∈ ((h𝒳 X hX).stageSeq hL P.depth).Ω i := DomainSeq.localisedSeq_Ω_subset i (h𝒳.outerSeqOn_Ω_subset_stageLocalSeq hX hX₀ hL 𝔫 i h)
  by_cases hz₁ : (C.cells i hi).centre b.2 ∈ ((h𝒳 X hX).stageSeq hL P.depth).Ω (i + 1)
  · rcases key hw₁ h₁ hz₁ with ⟨h, h'⟩ | ⟨y, hy, h⟩
    exacts [.inr (.inl ⟨h, Scales.mem_bondsMeeting.2 (.inl h')⟩), .inr (.inr ⟨y, hy, .inl h⟩)]
  by_cases hz₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ((h𝒳 X hX).stageSeq hL P.depth).Ω (i + 1)
  · rcases key hw₂ h₂ hz₂ with ⟨h, h'⟩ | ⟨y, hy, h⟩
    exacts [.inr (.inl ⟨h, Scales.mem_bondsMeeting.2 (.inr h')⟩), .inr (.inr ⟨y, hy, .inr h⟩)]
  exact .inl ((DomainSeq.mem_layerBonds _).2 ⟨h₀.imp hst hst, hz₁, hz₂⟩)

/-- **The difference of two values after a small transformation** (Core, the proof of `prop:third-configuration`, case (2) next to `𝒲₂`): if `u₁ = e^{iY₀}` and `g₁ = e^{iλ₁}`, `g₂ = e^{iλ₂}` with `Y₀`, `λ₁`, `λ₂` in `𝔤^c` and `‖Y₀‖ + 2(‖λ₁‖ + ‖λ₂‖) ≤ 1/16`, then `u₁ = e^{iY}·(g₁·1·g₂⁻¹)` with `Y` in `𝔤^c`
and `‖Y‖ ≤ 3(‖Y₀‖ + ‖λ₁‖ + ‖λ₂‖)`. -/
theorem _root_.CoreLean.GaugeGroup.exists_expU_eq_of_gauge (hG : G.LieInput) {Y₀ l₁ l₂ : Matrix (Fin N) (Fin N) ℂ} (hY₀ : Y₀ ∈ G.lieC) (hl₁ : l₁ ∈ G.lieC) (hl₂ : l₂ ∈ G.lieC) (hs : ‖Y₀‖ + 2 * (‖l₁‖ + ‖l₂‖) ≤ 1 / 16) :
    ∃ Y ∈ G.lieC, ‖Y‖ ≤ 3 * (‖Y₀‖ + ‖l₁‖ + ‖l₂‖) ∧ expU (Complex.I • Y₀) = expU (Complex.I • Y) * (expU (Complex.I • l₁) * 1 * (expU (Complex.I • l₂))⁻¹) := by
  have hneg {l : Matrix (Fin N) (Fin N) ℂ} : expU (Complex.I • (-l)) = (expU (Complex.I • l))⁻¹ := by rw [expU_inv, smul_neg]
  have hn₀ := norm_nonneg Y₀
  have hn₁ := norm_nonneg l₁
  have hn₂ := norm_nonneg l₂
  -- `e^{iY₀} g₂ g₁⁻¹` in two steps
  have m₁ : G.IsMoveOn (univ : Finset (Fin 4 × Site 1)) (fun _ _ ↦ (expU (Complex.I • l₁))⁻¹) ‖l₂‖ fun _ _ ↦ expU (Complex.I • l₂) * (expU (Complex.I • l₁))⁻¹ := fun _ _ ↦ ⟨l₂, hl₂, le_rfl, rfl⟩
  have m₀ : G.IsMoveOn (univ : Finset (Fin 4 × Site 1)) (fun _ _ ↦ 1) ‖l₁‖ fun _ _ ↦ (expU (Complex.I • l₁))⁻¹ := fun _ _ ↦ ⟨-l₁, (G.lieCSubmodule hG).neg_mem hl₁, (norm_neg _).le, by rw [hneg, mul_one]⟩
  have m₂ : G.IsMoveOn (univ : Finset (Fin 4 × Site 1)) (fun _ _ ↦ expU (Complex.I • l₂) * (expU (Complex.I • l₁))⁻¹) ‖Y₀‖ fun _ _ ↦ expU (Complex.I • Y₀) * (expU (Complex.I • l₂) * (expU (Complex.I • l₁))⁻¹) := fun _ _ ↦ ⟨Y₀, hY₀, le_rfl, rfl⟩
  obtain ⟨Y, hY, hYn, e⟩ := (m₀.trans hG m₁ (by linarith)).trans hG m₂ (by linarith) (0, 0) (mem_univ _)
  refine ⟨Y, hY, hYn.trans (by linarith), ?_⟩
  rw [mul_one] at e
  rw [← e]
  group

end CoreLean.WilsonLoop

end
