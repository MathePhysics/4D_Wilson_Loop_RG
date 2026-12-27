module

public import CoreLean.WilsonLoop.Core.ChainSecondMove

/-!
# The data of the second configuration satisfy the hypotheses of a link

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, "The
hypotheses of Lemma `lem:chain-link`": the base `W₀`, the field `𝔄 = 𝔶₃` of the first configuration,
the form `𝒜°`, the form `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` and the function `E°` satisfy the hypotheses of
`lem:chain-link` in the setting of the refinement on `Y₂ ∖ 𝒲₂`.

## Main statements

* `Label.AreSmallOld.IsSecondFrame.innerForm_mem_lieC`: `𝒜°` has its values in `𝔤^c`.
* `Label.AreSmallOld.innerForm_eq_zero_of_mem_boundarySites`: `𝒜°` vanishes on the
  bonds with an end in `S_∂`.
* `Label.AreSmallOld.IsSecondFrame.isLinkArgument`: the hypotheses of `lem:chain-link`.

## References

* Core, `prop:second-configuration` and its proof, `lem:chain-link`, `eq:second-objects`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid SmallFieldBlocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.AreSmallOld

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
  {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {Y₃ : Finset (Site C.size)} {W c₃ U : Config N C.size} {VΛ : Config N (C.cellNum n)}
  {V₀ : ComplexData N C.toScales} {θ : Site C.size → ℝ}
  {u₀ k₃ v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔞 : Form1 N C.size} {t δ : ℝ}
  (F : h𝒳.IsSecondFrame 𝔟 hL Y Y₃ W c₃ U VΛ V₀ θ u₀ k₃ v 𝔞 t δ)

/-- The setting of the second link. -/
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- **`𝒜°` vanishes on the bonds with an end in `S_∂`** (Core, the proof of
`prop:second-configuration`: "The boxes lie at a distance of at least `6Ma_n` from the complement of
`Y₂`"). -/
theorem innerForm_eq_zero_of_mem_boundarySites (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (h𝔞 : ∀ x, (∀ X ∈ 𝒳, X ⊆ Y → x ∉ ℓ.treatedBox P X) → ∀ μ, 𝔞 μ x = 0) {μ : Fin 4}
    {x : Site C.size}
    (hx : x ∈ (𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y) ∨
      x + unit _ μ ∈ (𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) :
    innerForm θ v 𝔞 μ x = 0 := by
  rw [innerForm, h𝔞 x fun X hX hXY hxX ↦ ?_]
  · simp [Ad]
  have hxΛ := mem_treatedBoxRegion.2 ⟨X, hX, hxX⟩
  have hxY := unionSites_mono hXY ((h𝒳 X hX).treatedBox_subset_unionSites hxX)
  have h₀ : 0 < C.L ^ n := pow_pos C.L_pos _
  rcases hx with hx | hx
  · exact notMem_boundarySites_of_dinf_le hY hxΛ hxY (by simp) hx
  · refine notMem_boundarySites_of_dinf_le hY hxΛ hxY ?_ hx
    have := dinf_add_unit x μ
    rw [dinf_comm]
    omega

include F

/-- **`𝒜°` has its values in `𝔤^c`** (Core, `eq:second-objects`), for a form `𝔞` which vanishes off
the boxes. -/
theorem IsSecondFrame.innerForm_mem_lieC (hG : G.LieInput)
    (h𝔞 : ∀ x, (∀ X ∈ 𝒳, X ⊆ Y → x ∉ ℓ.treatedBox P X) → ∀ μ, 𝔞 μ x = 0) (μ : Fin 4)
    (x : Site C.size) : innerForm θ v 𝔞 μ x ∈ G.lieC := by
  have hzero := (G.lieCSubmodule hG).zero_mem
  by_cases hx : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (8 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)
  swap
  · rw [innerForm_eq_zero F.isHoleCutoff hx]
    exact hzero
  by_cases hbox : ∃ X ∈ 𝒳, X ⊆ Y ∧ x ∈ ℓ.treatedBox P X
  · obtain ⟨X, hX, hXY, hxX⟩ := hbox
    refine innerForm_mem hG (F.gauge_mem X hX hXY x hxX) (F.form_le X hX hXY (μ, x)
      (mem_bondsIn.2 ⟨hxX, (h𝒳.mem_treatedBox_of_dinf_le hL 𝔟.eMc_add_two_le hX hxX hx ?_).1⟩)).1
    have h₀ : 0 < C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
      mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    have := dinf_add_unit x μ
    rw [dinf_comm] at this
    exact this.trans (by rw [mul_assoc]; omega)
  · push Not at hbox
    have h : innerForm θ v 𝔞 μ x = 0 := by simp [innerForm, h𝔞 x hbox, Ad]
    exact h ▸ hzero

variable [NeZero N]

/-- **The data of the second configuration satisfy the hypotheses of `lem:chain-link`** (Core, the
proof of `prop:second-configuration`), in the setting of the refinement on `Y₂ ∖ 𝒲₂`, for a base of
this setting with the configuration `W₀`: with the bound `s₁` of `n_{𝔶₃} + n_{𝒜°} + n^∂_{𝐇'₂}` and
the bound `s₂` of `E°`, which is `0` off the layers of the old sequence. -/
theorem IsSecondFrame.isLinkArgument (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    {hG : G.LieInput} {ν : FlowNumbers}
    (h𝔞 : ∀ x, (∀ X ∈ 𝒳, X ⊆ Y → x ∉ ℓ.treatedBox P X) → ∀ μ, 𝔞 μ x = 0)
    {U₂ : SupportField G (𝔖₂).X} {Zr : MinimiserCentre G C.toScales} {τ₀ s₁ s₂ : ℝ}
    {B : FlowBase N C.toScales} {y₃ H₂ : Form1 N C.size}
    (hB : (𝔖₂).IsFlowBase hG ν U₂ Zr τ₀ B)
    (hW : W = expMul (C.spacing 0 : ℂ) y₃ B.config) (hy : ∀ b ∈ bondsIn (𝔖₂).X, y₃ b.1 b.2 ∈ G.lieC)
    (hH : ∀ b ∈ bondsIn (𝔖₂).X, H₂ b.1 b.2 ∈ G.lieC)
    (hk : ∀ x ∈ (𝔖₂).X, k₃ x ∈ G.carrier ⊔ G.complexified)
    (hs₁ : ∀ x ∈ (𝔖₂).Y, (𝔖₂).weightedUnitNorm ν.rate (U₂.extend 1).toConfig y₃ x +
      (𝔖₂).weightedUnitNorm ν.rate (U₂.extend 1).toConfig (innerForm θ v 𝔞) x +
        (𝔖₂).unitNormOn ((𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) ν.rate
          (U₂.extend 1).toConfig (AdF1 (fun x ↦ (k₃ x)⁻¹) H₂) x ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hE : ∀ {i : ℕ} {hi : i ≤ C.k},
      ∀ b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi,
        b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P 𝒳 2) →
      ∀ E, E = ℓ.secondExponent P 𝒳 (ℓ.secondTransform P 𝒳 u₀ k₃ v) V₀ U
        (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) i b.1 b.2 →
      E ∈ G.lieC ∧ (b ∉ (h𝒳.chainOldSeq hL).layerBonds i hi → E = 0) ∧ ‖E‖ ≤ s₂) :
    (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y) hG ν U₂ Zr τ₀ (s₁ + s₂)
      (ℓ.secondLinkArgument P 𝒳 B y₃ H₂ 𝔞 θ u₀ k₃ v V₀ U) := by
  subst hW
  refine
    { isFlowBase := hB
      fluctuation_mem := hy
      inner_mem := fun b _ ↦ F.innerForm_mem_lieC hG h𝔞 b.1 b.2
      outer_mem := fun b hb ↦ ?_
      exponent_mem := fun i hi b hb hbY ↦ (hE b hb hbY _ rfl).1
      inner_eq_zero := fun b _ hbS ↦ innerForm_eq_zero_of_mem_boundarySites hY h𝔞 hbS
      exponent_eq_zero := fun i hi b hb hbY ↦ (hE b hb hbY _ rfl).2.1
      exists_le := ⟨s₁, s₂, le_rfl, hs₁, hs₂, fun i hi b hb hbY ↦ (hE b hb hbY _ rfl).2.2⟩ }
  have hle : G.carrier ⊔ G.complexified ≤ G.lieCStabilizer :=
    sup_le G.carrier_le_lieCStabilizer (GaugeGroup.complexified_le_lieCStabilizer hG)
  exact G.Ad_mem_lieC_of_mem_lieCStabilizer (inv_mem (hle (hk _ (mem_bondsIn.1 hb).1))) (hH b hb)

end Label.AreSmallOld

end CoreLean.WilsonLoop
