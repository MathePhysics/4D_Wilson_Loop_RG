module

public import CoreLean.WilsonLoop.Proof.FluctLevelFamilies
import CoreLean.WilsonLoop.Proof.FluctDifferenceTerms
import CoreLean.WilsonLoop.Proof.FluctThreshold

/-!
# A common threshold for the fluctuation steps

## Main statement

`exists_fluct_steps` chooses the numbers of Core `thm:small-field-step` for all levels
of the chain, keeping the bound on the fluctuation part of `eq:step-family`.

## Implementation notes

The order-zero identity and the transport of old families require two upper bounds
on the walk parameter. Once the same step gives both families, their difference
satisfies the local bound of Core `thm:fluctuation-integral`(iii) directly.
The constant in that bound is uniform in the level and in the torus.

## References

* [WL] `lem:zero-coupling-family`, `lem:infinite-volume`, `eq:beta-split`,
  `prop:coefficients`(i).
* Core `thm:small-field-step`, `eq:step-family`, `thm:fluctuation-integral`(iii).
-/

public section

open Filter

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open Lattices RetainedSmallField RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- Choose the level numbers with any prescribed `Br ≥ 1`. For each `c > 0`,
eventually the radii satisfy `M (α₀ + α₁) ≤ c` and a single `γ` works at all levels.
For each `0 < ϑ j ≤ γ`, the same potentials work on every torus. At trivial data
the step also gives the difference in [WL] `eq:beta-split` with local bound
`C₇ C ϑ j`, as needed in `prop:coefficients`(i). -/
theorem exists_fluct_steps [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L)
    (hsimple : G.IsSimple) {Br : ℝ} (hBr : 1 ≤ Br) :
    ∃ 𝔰 : LevelStepNumbers G L, 𝔰.K.A.Br = Br ∧ ∀ c > (0 : ℝ),
      ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∃ (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e)
        (α : RegularFamilyConstants) (cloc γ C : ℝ),
        (L : ℝ) ^ P.e * (α.α₀ + α.α₁) ≤ c ∧ 0 < cloc ∧ 0 < γ ∧ 0 < C ∧
        ∀ {ϑ : ℕ → ℝ} {n j : ℕ} (hj : j ≤ n), 0 < ϑ j → ϑ j ≤ γ →
          ∃ (𝔫 : FluctNums) (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace
            (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν 𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF
            cloc (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀),
            𝔫.εf = ϑ j ∧ 𝔫.rM = 𝔰.rM ∧ P.HasFluctSteps 𝔰 hM α cloc γ C ϑ hj 𝔫 𝒱 := by
  -- Fix the grid and the two walk bounds before choosing the numbers for the levels.
  have h3 : 3 ≤ L := by omega
  obtain ⟨P₀, hβ, hP₀, hgrid⟩ := exists_good_gridGood (G := G) (refSeqDom L hL h3)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨c₀, hc₀, γ₀, hγ₀, hzero⟩ := zero_order_step G.lieInput_of_compactSpace G.isClosed_mats
    G.isConnected_carrier (hsimple.simpleLie _) NeZero.one_le (refSeqDom L hL h3)
    (show 28 ≤ L by omega) P₀ hP₀ (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) hgrid
  obtain ⟨γ₁, hγ₁, hold⟩ := old_space_region G.lieInput_of_compactSpace G.isClosed_mats
    G.isConnected_carrier (refSeqDom L hL h3) P₀ hP₀
    (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) hgrid
  obtain ⟨𝔰, rfl, -, hBr', H⟩ := exists_levelStepNumbers hL h49 hsimple hP₀
    (by rw [hβ]; norm_num) hgrid le_rfl hBr hc₀ (lt_min hγ₀ hγ₁)
  refine ⟨𝔰, hBr', fun c hc ↦ ?_⟩
  filter_upwards [H c hc] with P ⟨hM, α, cloc, γ, C, hα, hP, _⟩
  refine ⟨hM, α, cloc, γ, C, hα, hP.cloc_pos, hP.γ_pos, hP.C_pos, ?_⟩
  intro ϑ n j hj hϑ hϑγ
  obtain ⟨𝔫, 𝒱, hε, hr, hF, hγ, hX⟩ := hP.exists_fluctStep_le hj hϑ hϑγ
  refine ⟨𝔫, 𝒱, hε, hr, ?_⟩
  intro m D hD 𝒞 g hg hgj hfull
  obtain ⟨X, hχ, hC, hR, hE, hstep⟩ := hX m D hD 𝒞 hg hgj hfull
  have hϱ := 𝔰.hasNumbers.layer_eq ▸ 𝔰.K.isAdmissible.ϱ_le
  have hmc := 𝔰.hasNumbers.mc_eq ▸ 𝔰.K.A.two_mul_pow_mc_le_blockThreshold.trans hM
  obtain ⟨hγzero, hγold⟩ := le_min_iff.mp hγ
  have hz := hzero X 𝒱 𝔰.Ct_pos.le (zero_le_one.trans 𝔰.one_le_Cs) hF hγzero hϱ hmc
    rfl hR (half_le_self α.α₀_pos.le)
  refine ⟨X, hχ, hE, hz, hold X hγold hϱ hmc rfl hR, fun h₀ ↦ ⟨hstep h₀, ?_⟩⟩
  -- Cancel the order-zero terms before replacing the step constant by its uniform bound.
  obtain ⟨F, hF⟩ := exists_fluct_difference_terms X 𝒱 rfl hz (hstep h₀)
  refine ⟨F.mono le_rfl le_rfl ?_, hF⟩
  rw [hε]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hϑ.le) PolymerGrid.C7_pos.le

end CoreLean.WilsonLoop.ZeroCouplingSetting
