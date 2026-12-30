module

public import CoreLean.WilsonLoop.Core.CentreComparison
public import CoreLean.WilsonLoop.Core.ThirdInsideRows

/-!
# The minimiser at complex data inside a treated component

Core (`BALABAN_CORE.tex`), `prop:third-inside`, the first two identities of `eq:third-inside` with the
first two lines of `eq:third-inside-bounds`.  Let the minimiser of a sequence, at regular data and in
the axial gauge, be compared with the one at complex data, which agree with the regular data on the
bonds with an end in `W_h^{∼1}`, are within `b°` of them in `Y_h = W_h^{∼3}`, and within `β` elsewhere.
Then the second one is a move `(e^{ia₀H}c^r)^w` of the first one, and at the sites of `Y_h^-` in the
layer `j` the field and `w - 1` are at most a constant times `(b° + e^{-κLMR_{h+1}}β) λ_j`.

The sequence is any one with the layers of the label around the component (`Label.HasOldLayers`).  For
the third configuration it is the sequence of the label localised to `Y₁`, with the centre `c₁^r`.

## Main statements

* `HasSupportMovedMinimiser.exists_move_thirdInside`: the move and its bounds.

## References

* Core `prop:third-inside`, `eq:third-inside`, `eq:third-inside-bounds`, `prop:comparison`(ii),
  `lem:gauged-bound`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **The minimiser at complex data inside a treated component** (Core, `prop:third-inside`, the first
two identities of `eq:third-inside`): there are `κ > 0`, `A ≥ 0`, `ϱ` and `c₀ > 0`, depending on the
numbers `K` of `thm:minimiser` and `Kd` of `thm:background-field` only, with the following property.

Let `D` be a sequence which fits `K`, with `RM ≥ ϱ`, and with the layers of the label around the old
region of `X`.  Let the data of the centre `Z` be regular with a constant `ε ≤ c₀` on a support `W`, let
its field continue their minimal configuration `c^r` in the axial gauge, and let its radius be `C_d ε`.
Let the minimiser be defined at the data `V`, and let the rows `(1/i) log(V (𝖣^r)⁻¹)` vanish at the
bonds with the first end in `W_h^{∼1}`, be at most `β₀` at those with the first end in `W_h^{∼3}` at the
distance `σ/16` from the complement, and at most `β` elsewhere.  Then the minimiser at `V` is `(e^{ia₀H}c^r)^w` on `W`, and at every site
`x ∈ Y_h^-` of the layer `j` the left side of `eq:comparison` and `‖w(x) - 1‖` are at most
`A (β₀ + e^{-κLMR_{h+1}}β) λ_j`. -/
theorem HasSupportMovedMinimiser.exists_move_thirdInside [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ κ A ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A ∧ 0 < c₀ ∧ ∀ ⦃C : CubeSystem⦄, C.L = L →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄,
      P.oldOrder n < n → ∀ ⦃e : ℕ⦄ ⦃he : e ≤ C.mT⦄ ⦃R : ℕ⦄ [NeZero R]
        ⦃D : DomainSeq C.toScales e he R⦄, ℓ.HasOldLayers P X D → K.Fits D →
      ϱ ≤ ((R * C.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ C.L ^ e → 27 ≤ R →
      ∀ ⦃heM₁ : K.eM₁ ≤ C.mT + C.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ →
      ∀ ⦃Z : MinimiserCentre G C.toScales⦄, IsRegularData hr D W.sites Z.data ε →
      SupportField.restrict W.sites Z.field =
        axialMinimiser hr D W.sites hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v Z.data →
      Z.radius = Kd.Cd * ε →
      ∀ ⦃V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄,
      D.IsComplexAxialMinimiserDefined hG W.sites K.a₀v Z.data Z.field Z.radius Z.bound V →
      ∀ ⦃β₀ β : ℝ⦄, 0 ≤ β₀ → 0 ≤ β →
      (∀ c, D.lbondCentre c ∈ ℓ.oldNbhd X (P.oldOrder n) 1 → layerRows V (Z.data.toLayer D) c = 0) →
      (∀ c, D.lbondCentre c ∈ ℓ.thirdInsideSites P X 16 →
        ‖layerRows V (Z.data.toLayer D) c‖ ≤ β₀) →
      (∀ c, ‖layerRows V (Z.data.toLayer D) c‖ ≤ β) →
      ∃ H w, IsFormMove G W.sites (C.spacing 0)
          ((SupportField.restrict W.sites Z.field).extend 1).toConfig H w
          (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound V) ∧
        ∀ x ∈ ℓ.thirdInsideSites P X 8,
          comparisonFieldSize ((SupportField.restrict W.sites Z.field).extend 1) H
              (C.spacing (D.toDomSeq.sc x)) x ≤
            A * ((β₀ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * β) *
              oldLayerDecay C.L (P.oldOrder n) (D.toDomSeq.sc x)) ∧
          ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            A * ((β₀ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * β) *
              oldLayerDecay C.L (P.oldOrder n) (D.toDomSeq.sc x)) := by
  obtain ⟨δ, C₁, C', ϱ, c₀, hδ, hC₁, hC', hc₀, hcomp⟩ := hS.exists_isComplexComparisonMove_centre hK
  obtain ⟨q, hq⟩ : ∃ q, q = 8 * C₁ * summationC1 L (1 / 2) (δ / 2) := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := hq ▸ mul_nonneg (by positivity) (summationC1_nonneg _ _ _)
  refine ⟨δ / 64, (1 + C') * (q * Real.exp (5 * (δ / 4))),
    max ϱ (max (Real.log L * (64 / δ)) (max L (summationR1 L (1 / 2) (δ / 2)))), c₀,
    by positivity, by positivity, hc₀, ?_⟩
  rintro C rfl n ℓ P X hh e he R _ D hD hfit hϱ hM hR heM₁ W ε hε hεc Z hZ hfield hrad V hV β₀ β hβ₀ hβ
    h₀ h₁ h₂
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₁, hϱ₂, hϱ₃, hr1⟩ := hϱ
  obtain ⟨H, w, hHw⟩ := hcomp hfit hϱ₁ hM hR W hε hεc hZ hfield hrad hV
  refine ⟨H, w, hHw.toIsFormMove, fun x hx ↦ ?_⟩
  have hlog : 16 * Real.log C.L ≤ δ / 4 * ((R * C.L ^ e : ℕ) : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hδ] at hϱ₂
    linarith only [hϱ₂]
  have hgrow := hD.rowGrowthLE hh (by positivity : 0 ≤ δ / 4) hlog hβ₀ hβ h₀ h₁ h₂ hx
  rw [show 2 * (δ / 4) = δ / 2 by ring, show δ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1) / 16 : ℝ) =
    δ / 64 * (C.L * C.M * C.R (P.oldOrder n + 1)) by ring] at hgrow
  obtain ⟨s, hs⟩ : ∃ s, s = (β₀ + Real.exp (-(δ / 64 * (C.L * C.M * C.R (P.oldOrder n + 1)))) * β) *
    oldLayerDecay C.L (P.oldOrder n) (D.toDomSeq.sc x) := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := hs ▸ mul_nonneg (add_nonneg hβ₀ (mul_nonneg (Real.exp_nonneg _) hβ))
    (oldLayerDecay_nonneg _ _ _)
  rw [mul_assoc, ← hs] at hgrow
  rw [← hs]
  have hRM : C.L ≤ R * C.L ^ e := by exact_mod_cast hϱ₃
  have hu := mul_nonneg (Real.exp_nonneg (5 * (δ / 4))) hs₀
  have hsize := hHw.size_le_of_rowGrowthLE hδ hC₁ hRM hr1 hu hgrow
  rw [← hq] at hsize
  have hmom : C₁ * retainedComparisonMoment D.toSeqDom δ univ (layerRows V (Z.data.toLayer D))
      (blockPoint (x.cast D.size_eq_N0)) ≤ q * (Real.exp (5 * (δ / 4)) * s) :=
    (mul_le_mul_of_nonneg_left (DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE hδ hRM hr1 hu
      hgrow) hC₁).trans_eq (by rw [hq]; ring)
  have hQ : 0 ≤ q * (Real.exp (5 * (δ / 4)) * s) := mul_nonneg hq₀ hu
  have hCQ := mul_nonneg hC' hQ
  constructor
  · refine hsize.trans ?_
    linarith only [hCQ]
  · refine (hHw.norm_gauge_sub_one_le x).trans ((mul_le_mul_of_nonneg_left hmom hC').trans ?_)
    linarith only [hQ]

end CoreLean.WilsonLoop

end
