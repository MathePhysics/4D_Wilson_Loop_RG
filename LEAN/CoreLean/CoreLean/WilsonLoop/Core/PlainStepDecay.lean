module

public import CoreLean.WilsonLoop.Core.PlainChainRecursion
public import CoreLean.WilsonLoop.Core.PlainEvaluation

/-!
# One link of the comparison of a chain with its plain chain

Core, `lem:chain-far`, "The differences of the data" and "The recursion": two configurations are values of the minimiser function of one link in one chart. Their data are equal at the bonds outside of the treated set, or they are averages of two configurations before the link which are close to each other. Then the two configurations differ by a move which decays in the weighted distance from the treated set.

## Main statements

* `exists_plainStep_decay`: **one link of the recursion** between two evaluations in the same chart.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **One link of the recursion** (Core, `lem:chain-far`, `eq:link-difference`, `eq:gauged-difference`, "The recursion"): let `M₁` and `M₂` be the values of the minimiser function of one link at the data `V₁` and `V₂` in the chart about `Z`. At a bond with its first end outside of `T` let the data be equal, or let them be the averages of a configuration `P` and of a gauged move over a configuration `U` which satisfy the conditions of an outer patch with a number `t ≤ A e^{-γr}`, for every lower bound `r` of the distance from `T`. Then `M₂` is a move of `M₁` by a form and a transformation which decay with the rate `γ/2` in the distance from `T`. -/
theorem exists_plainStep_decay [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ₁ ρ₂ K : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' e₀ R R' R₀ : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R] [NeZero R'] [NeZero R₀] (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R') (D₀ : DomainSeq S e₀ he₀ R₀), (∀ i, D'.Ω i ⊆ D₀.Ω i) →
      ∀ {W T : Finset (Site S.size)} {Z : MinimiserCentre G S} {V : GField G S.size} {δ C C' s γ A : ℝ} {F : (LBond D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size} {w : (LBond D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      IsComparisonMap D' W V δ C C' s (fun b ↦ D'.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D') b)) F w →
      0 < δ → 0 ≤ C → 0 ≤ C' → S.L ≤ R' * S.L ^ e' → summationR1 S.L (1 / 2) (δ / 2) ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → 0 ≤ s → s ≤ 1 / 4 → (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s)) ≤ 1 / 256 → 0 ≤ γ → γ ≤ δ → 0 ≤ A →
      ∀ {V₁ V₂ : ComplexData N S} {M₁ M₂ : Config N S.size}, D'.IsPlainEvaluation hG W Z s V₁ M₁ → D'.IsPlainEvaluation hG W Z s V₂ M₂ →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W, (S.cells i hi).centre b.2 ∉ T → V₂ i b.1 b.2 = V₁ i b.1 b.2 ∨ ∀ r : ℝ, (∀ v ∈ T, r ≤ D₀.siteDist ((S.cells i hi).centre b.2) v) →
        ∃ (t : ℝ) (P U : Config N S.size) (H : Form1 N S.size), 0 ≤ t ∧ t ≤ ρ₁ ∧ t ≤ ρ₂ ∧ t ≤ 1 / 16 ∧ t ≤ A * Real.exp (-(γ * r)) ∧
          V₁ i b.1 b.2 = S.complexAverage i hi P b.1 b.2 ∧ V₂ i b.1 b.2 = S.complexAverage i hi (D.gaugedMove H U) b.1 b.2 ∧ D.PlainOuterPatch G P U H hi b ρ₁ ρ₂ t) →
      ∀ {d : Site S.size → ℝ}, (∀ x ∈ W, ∀ v ∈ T, d x ≤ D₀.siteDist x v) →
      D'.IsSmoothLayerMove G W M₁ (fun x ↦ 20 * ((1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * ((2 * s + K * A) * Real.exp γ * Real.exp (-(γ / 2 * d x)))))))
        (DomainSeq.relativeForm S W (F (D'.centredRows W Z V₁)) (F (D'.centredRows W Z V₂)) (w (D'.centredRows W Z V₁))) (fun x ↦ w (D'.centredRows W Z V₂) x * (w (D'.centredRows W Z V₁) x)⁻¹) M₂ := by
  obtain ⟨ρ₁, ρ₂, K, hρ₁, hρ₂, hK, houter⟩ := exists_norm_outerRow_sub (N := N) hG L
  refine ⟨ρ₁, ρ₂, K, hρ₁, hρ₂, hK, ?_⟩
  intro S hL hm e e' e₀ R R' R₀ he he' he₀ _ _ _ D D' D₀ hD W T Z V δ C C' s γ A F w hmap hδ hC hC' hRM hsum hs hs' hsmall hγ hγδ hA V₁ V₂ M₁ M₂ ⟨h₁, hm₁, e₁⟩ ⟨h₂, hm₂, e₂⟩ hout d hd
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, b₁ = D'.centredRows W Z V₁ := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b₂, b₂ = D'.centredRows W Z V₂ := ⟨_, rfl⟩
  rw [← hb₁] at hm₁ e₁ ⊢
  rw [← hb₂] at hm₂ e₂ ⊢
  refine DomainSeq.IsSmoothLayerMove.congr (hmap.relative_of_row_decay hG hδ hC hC' hRM hsum hs hsmall hm₁ hm₂ hD hγ hγδ (by positivity : 0 ≤ 2 * s + K * A) ?_ hd) e₁.symm e₂.symm
  intro c r hr
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 × Site (S.cellNum c.scale), b = (c.1.2.2, D'.lbondSite c) := ⟨_, rfl⟩
  have hbs : D'.lbondSite c = b.2 := by rw [hb]
  have hbl : b ∈ D'.layerBonds c.scale c.2.1 := hb ▸ D'.mem_layerBonds_lbondSite c
  rw [hbs] at hr
  by_cases hx : (S.cells c.scale c.2.1).centre b.2 ∈ T
  · -- the exceptional bonds: both rows are in the polydisc
    have hr₀ : r ≤ 0 := (hr _ hx).trans_eq (D₀.siteDist_self _)
    have hwt : 1 ≤ Real.exp (-(γ * r)) := Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hγ hr₀))
    have h₃ : ‖b₁ c‖ ≤ s := (norm_le_pi_norm b₁ c).trans hm₁.2
    have h₄ : ‖b₂ c‖ ≤ s := (norm_le_pi_norm b₂ c).trans hm₂.2
    have h₅ : 0 ≤ K * A := mul_nonneg hK.le hA
    exact (norm_sub_le _ _).trans ((by linarith only [h₃, h₄, h₅] : ‖b₂ c‖ + ‖b₁ c‖ ≤ 2 * s + K * A).trans (le_mul_of_one_le_right (by positivity) hwt))
  obtain ⟨data, hdata⟩ : ∃ data : ComplexData N S → LBond D'.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ, data = fun V ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D' := ⟨_, rfl⟩
  have hrow₁ : b₁ c = layerRows (data V₁) (Z.data.toLayer D') c := by rw [hb₁, hdata]; rfl
  have hrow₂ : b₂ c = layerRows (data V₂) (Z.data.toLayer D') c := by rw [hb₂, hdata]; rfl
  have hzero (h : data V₂ c = data V₁ c) : ‖b₂ c - b₁ c‖ ≤ (2 * s + K * A) * Real.exp (-(γ * r)) := by
    rw [hrow₁, hrow₂, layerRows, layerRows, h, sub_self, norm_zero]
    positivity
  by_cases hbW : b ∈ S.bondsWithin c.scale c.2.1 W
  swap
  · have hp (V : ComplexData N S) : data V c = Z.data.toComplex c.scale b.1 b.2 := by
      rw [hdata, hb]
      rw [hb] at hbW
      exact ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hbW
    exact hzero ((hp V₂).trans (hp V₁).symm)
  have hp (V : ComplexData N S) : data V c = V c.scale b.1 b.2 := by
    rw [hdata, hb]
    rw [hb] at hbW
    exact ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hbW
  have hc : b ∈ D'.layerBonds c.scale c.2.1 ∩ S.bondsWithin c.scale c.2.1 W := mem_inter.2 ⟨hbl, hbW⟩
  rcases hout c.scale c.2.1 b hc hx with heq | hpatch
  · exact hzero ((hp V₂).trans (heq.trans (hp V₁).symm))
  obtain ⟨t, P, U, H, ht, ht₁, ht₂, ht₃, htr, hv₁, hv₂, U₁, U₂, A₁, A₂, F', k₁, k₂, k, hP, heq, hU, hg, hn⟩ := hpatch r hr
  have hbound (V : ComplexData N S) (hV : G.IsMoveOn (D'.layerBonds c.scale c.2.1 ∩ S.bondsWithin c.scale c.2.1 W) (Z.data.toComplex c.scale) s (V c.scale)) : ‖((data V c * (Z.data.toLayer D' c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 2 := by
    have h := (hV.norm_mul_inv_sub_one_le (by linarith only [hs']) hc).trans (by linarith only [hs'] : 2 * s ≤ 1 / 2)
    rw [hp]
    rw [hb] at h ⊢
    exact h
  have hn' : ‖((data V₁ c : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ * ‖(((data V₁ c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 := by
    rw [hp, hv₁]
    exact hn
  rw [hrow₁, hrow₂]
  refine (houter hL hm D ht ht₁ ht₂ ht₃ hP heq hU hg ((hp V₁).trans hv₁) ((hp V₂).trans hv₂) hn' (hbound V₁ (h₁ c.scale c.2.1)) (hbound V₂ (h₂ c.scale c.2.1))).trans ?_
  refine (mul_le_mul_of_nonneg_left htr hK.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le

end CoreLean.WilsonLoop

end
