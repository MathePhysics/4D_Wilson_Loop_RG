module

public import CoreLean.WilsonLoop.Core.LinkHolomorphy
public import CoreLean.WilsonLoop.Core.LinkMinimiser
public import CoreLean.WilsonLoop.Core.LinkRealValues

/-!
# A link of a chain in a setting with the geometry of the boundary bonds

The form `𝒜`, the function `E`, and the function `υ` of `lem:chain-link` have all the properties of the lemma in every localised setting in which the boundary bonds have the geometry `IsLinkGeometry`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_hasChainLink`.

## References

* Core `lem:chain-link`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open AverageHolo Blocks SmallFieldBlocks SequenceIndex LatticeKappa Transports RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L}

/-- **`lem:chain-link` in a setting with the geometry of the boundary bonds** (Core): for the numbers `K` of `thm:minimiser`, the numbers `ν`, and the number `ϑ_col` of `lem:collar-flow` there are `ϑ_f > 0`, `ϑ_l > 0`, and `C_l ≥ 0` with the conclusions of the lemma. -/
theorem exists_hasChainLink (hL : 3 ≤ L) (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) (hδ : 0 ≤ ν.rate) {ϑcol : ℝ}
    (hϑcol : 0 < ϑcol) :
    ∃ ϑf ϑ Cl : ℝ, 0 < ϑf ∧ 0 < ϑ ∧ 0 ≤ Cl ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}, 11 ≤ S.L → 2 ≤ S.mT → 2 * S.L ≤ R * S.L ^ e → (2 * S.L + 1) * S.L ≤ R' * S.L ^ e' →
        K.Fits 𝔖.D' → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {M₁ n : ℕ} {Y₀ : Finset (Site S.size)}, 𝔖.IsLinkGeometry M₁ n Y₀ → 𝔖.D.Ω (n + 1) = ∅ → (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
        𝔖.HasChainLink M₁ n Y₀ hr hG ν ϑcol ϑf ϑ Cl := by
  obtain ⟨ϑf, ϑ₁, Cl, hϑf, hϑ₁, hCl, hlink⟩ := exists_isChainLink (hr := hr) (hG := hG) hL hK hν₀ hν₁ hνr hνb hδ hϑcol
  obtain ⟨ρ₁, hρ₁, hhol⟩ := exists_analyticAt_link (N := N) (G := G) hr hG L
  obtain ⟨ρ₂, hρ₂, hreal⟩ := exists_link_mem_lie (N := N) (G := G) hr hG L
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp (ν.rate * (8 * (L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := hκ ▸ Real.exp_pos _
  obtain ⟨ϑ, hϑ, t₀, t₁, t₂, t₃, t₄⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑ₁ ∧ κ * ϑ ≤ ρ₁ ∧ κ * ϑ ≤ ρ₂ ∧ (2 + Cl) * ϑ ≤ ρ₁ ∧ (2 + Cl) * ϑ ≤ ρ₂ := by
    obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min ϑ₁ (min (min (ρ₁ / κ) (ρ₂ / κ)) (min (ρ₁ / (2 + Cl)) (ρ₂ / (2 + Cl)))) := ⟨_, rfl⟩
    have h := hϑ.le
    simp only [le_min_iff] at h
    obtain ⟨h₀, ⟨h₁, h₂⟩, h₃, h₄⟩ := h
    rw [le_div_iff₀' (by positivity)] at h₁ h₂ h₃ h₄
    exact ⟨ϑ, by rw [hϑ]; positivity, h₀, h₁, h₂, h₃, h₄⟩
  refine ⟨ϑf, ϑ, Cl, hϑf, hϑ, hCl, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 h11 hmT hRM hRM' hfit heM₁ hsupp M₁ n Y₀ hgeo hΩ hX t₀' ht₀' U hU₀ _ Z hZ χ hχ
  have hSL : S.L = L := hfit.L_eq
  obtain ⟨t, ht, htϑ, hU⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ ϑ ∧ IsReferenceField 𝔖 hG t U := ⟨max t₀' 0, le_max_right _ _, max_le ht₀' hϑ.le, hU₀.mono (le_max_left _ _)⟩
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hbc (x : Site S.size) (hx : x ∈ 𝔖.Y) : bc 𝔖.D'.toDomSeq x ∈ 𝔖.Y := H.hasCollar.bc_mem hx
  have hRM₁ : 2 * S.L ≤ R' * S.L ^ e' := (Nat.mul_le_mul_right S.L (by have := S.L_pos; omega : 2 ≤ 2 * S.L + 1)).trans hRM'
  have hlink' (τ₀ : ℝ) (hτ : τ₀ ≤ ϑ) (s : ℝ) (hs : s ≤ ϑ) (J : LinkArgument N S) (hJ : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J) :
      𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ₁ Cl U Z χ τ₀ s J (linkMove χ J) (𝔖.linkExponent n Y₀ χ J) (𝔖.linkDataFactor n Y₀ J) :=
    hlink h11 hmT hRM hRM' hfit hsupp hgeo hχ hΩ hX hU ht (htϑ.trans t₀) (hτ.trans t₀) (hs.trans t₀) hZ hJ
  have h𝒜 (τ₀ : ℝ) (hτ : τ₀ ≤ ϑ) (J : LinkArgument N S) (hJ : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ ϑ J) (z : Site S.size) (hz : z ∈ 𝔖.Y) :
      𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig (linkMove χ J) z ≤ (2 + Cl) * ϑ := by
    obtain ⟨s₁, s₂, hs₁₂, h₁, hs₂, -⟩ := hJ.exists_le
    have k₀ := h₁ z hz
    have k₁ := (hlink' τ₀ hτ ϑ le_rfl J hJ).weightedUnitNorm_le z hz
    have k₃ : 0 ≤ 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer z := unitNormOn_nonneg
    have k₄ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation z := weightedUnitNorm_nonneg
    have k₅ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner z := weightedUnitNorm_nonneg
    have k₆ := mul_le_mul_of_nonneg_left (by linarith only [k₀, k₄, k₅, hs₁₂, hs₂] : 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer z ≤ ϑ) hCl
    linarith only [k₀, k₁, k₃, k₆, hs₁₂, hs₂]
  refine ⟨linkMove χ, 𝔖.linkExponent n Y₀ χ, 𝔖.linkDataFactor n Y₀, ?_, ?_, ?_⟩
  · intro τ₀ hτ s hs J hJ
    have h := hlink' τ₀ hτ s hs J hJ
    exact { h with link := fun h₀ w Z' V s₃ h₁ h₂ h₃ h₄ ↦ h.link h₀ w Z' V s₃ h₁ h₂ (h₃.trans t₀) h₄ }
  · intro 𝓔 _ _ J p hJ han
    refine hhol hSL h11 hmT hRM hRM₁ hgeo hχ hΩ hX hbc hδ hU ht htϑ (by rw [← hκ]; exact t₁) hJ ?_ han
    filter_upwards [hJ] with q hq z hz
    obtain ⟨τ₀, hτ, hq⟩ := hq
    exact (h𝒜 τ₀ hτ (J q) hq z hz).trans t₃
  · intro τ₀ hτ s hs J hJ hconf hforms hexp
    have hJ' : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ ϑ J := by
      obtain ⟨s₁, s₂, hs₁₂, h⟩ := hJ.exists_le
      exact { hJ with exists_le := ⟨s₁, s₂, hs₁₂.trans hs, h⟩, norm_le := fun b hb ↦ (hJ.norm_le b hb).trans hs }
    exact hreal hSL h11 hmT hRM hRM₁ hgeo hχ hΩ hX hbc hδ hU ht htϑ hτ (by rw [← hκ]; exact t₂) hJ' (fun z hz ↦ (h𝒜 τ₀ hτ J hJ' z hz).trans t₄) hconf hforms hexp

end CoreLean.WilsonLoop.LocalisedSetting

end

end
