module

public import CoreLean.WilsonLoop.Core.PlaquetteComparison
public import CoreLean.WilsonLoop.Core.SmallerSupportExistence

/-!
# The plaquettes of two minimal configurations in the axial gauge

The comparison of `prop:comparison` with `cor:moved-plaquette`, as the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) uses it twice in the proof of `lem:old-tests`: in (i)
for the minimal configurations of a cube of `𝗌_n` and of the cube of `𝗌_{n+1}` which contains it,
and in (ii) for the minimal configuration of a step and that of a cube of `𝗌_{n+1}`.  Two sequences
of domains `D₁`, `D₂`, with supports and regular data, have a common smaller sequence `D'` with a
support `Y`; the restrictions of the two minimal configurations to `Y` are minimal configurations of
`D'` for their averages.  If these averages are close on the layers of `D'`, the plaquettes of the
second configuration are bounded by those of the first one.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_plaqDev_stepBackgroundField_le`:
  the bound, for the minimal configurations in the axial gauge continued off their supports by any
  data, at the numbers `K` of `thm:minimiser` and the numbers `Q` of `prop:comparison`, below one
  threshold for the constants of the data, the deviations and the plaquettes, with the rate of `Q`.

## Implementation notes

* **The rate.**  The rate of the bound is the field `Q.δ₂` of numbers `Q` at which
  `prop:comparison` holds (`ComparisonConstants.ComparesAt`).  The Core's rate is the `δ₂` of
  `thm:background-field`; numbers `Q` with that rate exist, for all `K` at once
  (`exists_isTorusBackgroundField_comparesAt`,
  `BackgroundFieldNumbers.IsTorusBackgroundField.exists_comparesAt`).

## References

* Core, `prop:comparison`, `eq:comparison`, `cor:moved-plaquette`, `lem:two-minimisers`(i), the
  proof of `lem:old-tests`.
-/

@[expose] public section

open Finset

open scoped ENNReal NNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace MinimiserConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The plaquettes of two minimal configurations with close averages** (Core, the proof of
`lem:old-tests`(i), (ii), "The comparison" and "The plaquettes"): for numbers `Q` at which
`prop:comparison` holds at the block size and the width of `K` (`ComparisonConstants.ComparesAt`),
there are numbers `C ≥ 0` and `a > 0`, which depend on the numbers `K` of `thm:minimiser` and `Q`
only, with the following property for every sequence of domains `D'` of a large block side
`R' L^{e'}` with a support `Y`.  Let `D₁`, `D₂` be sequences with supports `W₁`, `W₂ ⊇ Y` and
`Ω'_j ⊆ Ω_{1,j}, Ω_{2,j}`, `V₁`, `V₂` data regular with the constant `a` on them, and `U₁`, `U₂` the
minimal configurations in the axial gauge (`stepBackgroundField`).  If, with `β, β', α ≤ a`,

* `‖M^j(U₂)(b) M^j(U₁)(b)⁻¹ - 1‖ ≤ β'` on the bonds of the layers of `D'` in `Y`,
* a plaquette `p` in `Y` has the points where `D'` has at least the scale `n`, and the deviation is
  at most `β` at the bonds of the layers in `Y` with a weighted distance less than `d` from them,
* `|U₁(∂p) - 1| ≤ α (a₀/a_n)²`,

then `|U₂(∂p) - 1| ≤ (α + C (β + e^{-½δ₂d} β'))(a₀/a_n)²`, with the rate `δ₂` of `Q`. -/
theorem IsMinimalOrbit.exists_plaqDev_stepBackgroundField_le (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ C ≥ (0 : ℝ), ∃ a > (0 : ℝ), ∃ m : ℕ,
      ∀ ⦃S : Scales⦄ ⦃e' : ℕ⦄ ⦃he' : e' ≤ S.mT⦄ ⦃R' : ℕ⦄ [NeZero R'] ⦃D' : DomainSeq S e' he' R'⦄,
        K.Fits D' → m ≤ R' * S.L ^ e' →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (Y : D'.Support K.eM₁ heM₁ K.R₂) (𝔱 : TransportRule G S)
        ⦃e₁ : ℕ⦄ ⦃he₁ : e₁ ≤ S.mT⦄ ⦃R₁ : ℕ⦄ [NeZero R₁] ⦃D₁ : DomainSeq S e₁ he₁ R₁⦄, K.Fits D₁ →
        (∀ j, D'.Ω j ⊆ D₁.Ω j) → ∀ (W₁ : D₁.Support K.eM₁ heM₁ K.R₂), Y.sites ⊆ W₁.sites →
        ∀ ⦃V₁ : Data G S⦄, IsRegularData hr D₁ W₁.sites V₁ a →
      ∀ ⦃e₂ : ℕ⦄ ⦃he₂ : e₂ ≤ S.mT⦄ ⦃R₂ : ℕ⦄ [NeZero R₂] ⦃D₂ : DomainSeq S e₂ he₂ R₂⦄, K.Fits D₂ →
        (∀ j, D'.Ω j ⊆ D₂.Ω j) → ∀ (W₂ : D₂.Support K.eM₁ heM₁ K.R₂), Y.sites ⊆ W₂.sites →
        ∀ ⦃V₂ : Data G S⦄, IsRegularData hr D₂ W₂.sites V₂ a →
      ∀ ⦃α β β' d : ℝ⦄, 0 ≤ α → α ≤ a → 0 ≤ β → β ≤ a → 0 ≤ β' → β' ≤ a → 0 ≤ d →
        Data.DeviationOnLayersLe D' Y.sites
          (Data.averages hr (stepBackgroundField hr D₂ W₂.sites hG 𝔱 K.a₀v K.a₁v V₂))
          (Data.averages hr (stepBackgroundField hr D₁ W₁.sites hG 𝔱 K.a₀v K.a₁v V₁)) β' →
      ∀ ⦃n : ℕ⦄ ⦃x : Site S.size⦄ ⦃μ ν : Fin 4⦄, plaqCorners x μ ν ⊆ Y.sites →
        (∀ z ∈ plaqCorners x μ ν, n ≤ D'.toDomSeq.sc z ∧
          ∀ j (hj : j ≤ S.k), ∀ b ∈ D'.layerBonds j hj, b ∈ S.bondsWithin j hj Y.sites →
            bondDeviation
                (Data.averages hr (stepBackgroundField hr D₂ W₂.sites hG 𝔱 K.a₀v K.a₁v V₂) j)
                (Data.averages hr (stepBackgroundField hr D₁ W₁.sites hG 𝔱 K.a₀v K.a₁v V₁) j) b ≤
              ENNReal.ofReal β ∨
            d ≤ D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq z) ((S.cells j hj).centre b.2)) →
        (plaqDev (stepBackgroundField hr D₁ W₁.sites hG 𝔱 K.a₀v K.a₁v V₁) (x, μ, ν) : ℝ) ≤
          α * (S.spacing 0 / S.spacing n) ^ 2 →
        (plaqDev (stepBackgroundField hr D₂ W₂.sites hG 𝔱 K.a₀v K.a₁v V₂) (x, μ, ν) : ℝ) ≤
          (α + C * (β + Real.exp (-(1 / 2) * Q.δ₂ * d) * β')) *
            (S.spacing 0 / S.spacing n) ^ 2 := by
  have hL := K.one_lt_L
  have hR₂ := K.twentyOne_mul_le_R₂
  obtain ⟨ϱ, C, hC, hcomp⟩ := hQ.exists_plaqDev_le (by omega)
  -- the threshold `a`
  have hsmall (c : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ a in 𝓝[>] (0 : ℝ), c * a ≤ b :=
    (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left
      nhdsWithin_le_nhds).eventually_le_const hb
  obtain ⟨a, ha, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := (eventually_mem_nhdsWithin.and <|
    (hsmall 1 K.a₁v_pos).and <| (hsmall K.B₃ Q.a₀_pos).and <|
    (hsmall (L ^ 2 * K.B₃) (regAvgSmallConst_pos G hr.pos K.L_pos)).and <|
    (hsmall (2 * L ^ 2 * K.B₃) Q.εMax_pos).and <| (hsmall 1 hr.pos).and <|
    (hsmall (Real.pi / 2) Q.ρ_pos).and <|
    (hsmall (√N) (by norm_num : (0 : ℝ) < 1 / 512)).and
    (hsmall (Real.pi * C) (by norm_num : (0 : ℝ) < 1 / 512))).exists
  rw [one_mul] at h₁ h₅
  have ha0 : 0 ≤ a := (Set.mem_Ioi.1 ha).le
  obtain ⟨m, hm⟩ := exists_nat_ge ϱ
  refine ⟨5 * Real.pi * C, by positivity, a, ha, m, ?_⟩
  intro S e' he' R' _ D' hD' hmR heM₁ Y 𝔱 e₁ he₁ R₁ _ D₁ hD₁ hΩ₁ W₁ hY₁ V₁ hV₁ e₂ he₂ R₂ _ D₂ hD₂
    hΩ₂ W₂ hY₂ V₂ hV₂ α β β' d hα hαa hβ hβa hβ' hβ'a hd hdev n x μ ν hx hnear hp
  rw [show -(1 / 2) * Q.δ₂ * d = -(Q.δ₂ / 2 * d) by ring]
  obtain rfl : S.L = L := hD'.L_eq
  -- the two settings of `prop:comparison`
  have hX₁ := hK.isComparisonSetting_axialMinimiser hD₁ hD' W₁ Y hΩ₁ hY₁ 𝔱 (Q := Q) ha0 h₁ h₂
    (by linarith) (by linarith) hV₁
  have hX₂ := hK.isComparisonSetting_axialMinimiser hD₂ hD' W₂ Y hΩ₂ hY₂ 𝔱 (Q := Q) ha0 h₁ h₂
    (by linarith) (by linarith) hV₂
  -- the averages on the layers and the plaquettes in `Y` do not see the continuations
  have hlay : D'.ContainsLayerBlocks Y.sites := (hK.minimiserHyp hD' Y).containsLayerBlocks
  have hE₁ := hlay.averages_extend_eqOnLayers hr hY₁
    (axialMinimiser hr D₁ W₁.sites hG 𝔱 K.a₀v K.a₁v V₁) 1 V₁.background
  have hE₂ := hlay.averages_extend_eqOnLayers hr hY₂
    (axialMinimiser hr D₂ W₂.sites hG 𝔱 K.a₀v K.a₁v V₂) 1 V₂.background
  have hcont {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D'.layerBonds j hj)
      (hb₁ : (S.cells j hj).centre b.2 ∈ Y.sites)
      (hb₂ : (S.cells j hj).centre (b.2 + unit _ b.1) ∈ Y.sites) :=
    bondDeviation_congr (hE₂.layer j hj b hb hb₁ hb₂) (hE₁.layer j hj b hb hb₁ hb₂)
  have hp₁ : plaqDev (stepBackgroundField hr D₁ W₁.sites hG 𝔱 K.a₀v K.a₁v V₁) (x, μ, ν) =
      plaqDev ((axialMinimiser hr D₁ W₁.sites hG 𝔱 K.a₀v K.a₁v V₁).extend 1) (x, μ, ν) :=
    plaqDev_congr ((SupportField.eqOnBondsIn_extend V₁.background 1 _).mono (hx.trans hY₁))
  have hp₂ : plaqDev (stepBackgroundField hr D₂ W₂.sites hG 𝔱 K.a₀v K.a₁v V₂) (x, μ, ν) =
      plaqDev ((axialMinimiser hr D₂ W₂.sites hG 𝔱 K.a₀v K.a₁v V₂).extend 1) (x, μ, ν) :=
    plaqDev_congr ((SupportField.eqOnBondsIn_extend V₂.background 1 _).mono (hx.trans hY₂))
  have hexp1 : Real.exp (-(Q.δ₂ / 2 * d)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (half_pos Q.δ₂_pos).le hd))
  have key := hcomp D' hD' heM₁ Y (hm.trans (by exact_mod_cast hmR)) hX₁ hX₂ hα hβ hβ'
    (hβ'a.trans h₅) ((mul_le_mul_of_nonneg_left hβ'a (by positivity)).trans h₆) (n := n) (x := x)
    (μ := μ) (ν := ν) (d := d)
    (fun j hj b hb hb₁ hb₂ ↦ (hcont hb hb₁ hb₂).trans_le (hdev j hj b hb hb₁ hb₂)) hx
    (fun z hz ↦ ?_) ?_ ((mul_le_mul_of_nonneg_left hαa (Real.sqrt_nonneg _)).trans h₇) ?_
  · exact (congrArg ((↑) : ℝ≥0 → ℝ) hp₂).trans_le key
  · have hz' : z ∈ plaqCorners x μ ν := by
      simp only [plaqCorners, mem_insert, mem_singleton] at hz ⊢; tauto
    refine ⟨(hnear z hz').1, fun j hj b hb hbY ↦ ?_⟩
    refine ((hnear z hz').2 j hj b hb hbY).imp_left fun h ↦ ?_
    have hbY' := Scales.mem_bondsWithin.1 hbY
    exact ENNReal.toReal_le_of_le_ofReal hβ ((hcont hb hbY'.1 hbY'.2).trans_le h)
  · exact (congrArg ((↑) : ℝ≥0 → ℝ) hp₁).symm.trans_le hp
  · have hsum : β + Real.exp (-(Q.δ₂ / 2 * d)) * β' ≤ 2 * a := by
      have := mul_le_mul hexp1 hβ'a hβ' zero_le_one
      linarith
    calc Real.pi / 2 * C * (β + Real.exp (-(Q.δ₂ / 2 * d)) * β')
        ≤ Real.pi / 2 * C * (2 * a) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Real.pi * C * a := by ring
      _ ≤ 1 / 512 := h₈

end MinimiserConstants

end WilsonLoop

end CoreLean
