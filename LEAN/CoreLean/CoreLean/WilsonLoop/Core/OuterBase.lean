module

public import CoreLean.WilsonLoop.Core.BaseOfMinimiser
public import CoreLean.WilsonLoop.Core.SecondGaugeReal
public import CoreLean.WilsonLoop.Core.ThirdOuterMove

/-!
# The third configuration outside `𝒲₂` as a base of a pair

Core, `def:chain-base`(iii), `prop:chain-membership`(iii): on a set outside `𝒲₂` the third configuration `c₁` of a chain, after its gauge transformation `w = pk₂`, is the minimiser of the common sequence at data near the averages of the gauge field `U` of the argument.

## Main statements

* `HasSupportMovedMinimiser.exists_isMinimiserBase_thirdConfig`: **the third configuration is a base over the gauge field of the argument**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo RetainedVariational SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The third configuration is a base over the gauge field of the argument** (Core, `def:chain-base`(iii), `lem:frame-base`(ii)): there are `c > 0`, `A ≥ 1` and `ϱ`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let `U` be on `X` the transform by `u` of the
minimal configuration of the common sequence at the data `V₀`, such that the averages of the field of the third link are a move of `V₀^h` by at most `η'`, and let the data of the third link over the argument be a move of the data of its centre by at most `η`.  If `c₁ = W^w` on `X` with `w = pk₂`, `p` in `G^c` within `a` of `1`,
`k₂ = e^{iλ}q`, `‖λ‖ ≤ b`, `4(a + 4b) ≤ η`, and `q(x)u(x) = h(c(x))` for the point `c(x)` of the block of `x`, then `W` is a base over `U` on `X` with the distance `A(η + η')`. -/
theorem HasSupportMovedMinimiser.exists_isMinimiserBase_thirdConfig [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A ϱ : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄, (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃Z₀ : MinimiserCentre G C'.toScales⦄ ⦃V₀ : Data G C'.toScales⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V₀ ε →
      (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε V₀ Z₀ →
      ∀ ⦃η η' : ℝ⦄, 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ ε → ∀ ⦃h : Site C'.size → G.carrier⦄,
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)))
        ((V₀.gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge h)).toComplex i) η' (C'.complexAverages Z.field₁.toConfig i)) →
      ∀ ⦃A' : ℓ.ChainArguments N⦄, (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A' Y₁) A'.form₁ (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A') i)) →
      -- the gauge field, the configuration and its transformation
      ∀ ⦃j : ℕ⦄ ⦃Λ : ℕ → Finset (Site C'.size)⦄ ⦃X : Finset (Site C'.size)⦄ ⦃U W : Config N C'.size⦄ ⦃u q : Site C'.size → G.carrier⦄ ⦃w k₂ : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄ ⦃a b : ℝ⦄, (∀ l ≤ j, Λ l ⊆ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).Ω l) →
      X ⊆ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) → EqOnBondsIn X U (Z₀.field.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) → EqOnBondsIn X (h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z A') (W.gauge w) →
      (∀ x ∈ X, q x * u x = h (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x)) →
      (∀ x ∈ X, ∃ p ∈ G.complexified, ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a ∧ w x = p * k₂ x) → (∀ x ∈ X, ∃ l ∈ G.lieC, ‖l‖ ≤ b ∧ k₂ x = expU (Complex.I • l) * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) → 0 ≤ a → 0 ≤ b → 4 * (a + 4 * b) ≤ η →
      ∀ ⦃ϱ' : ℝ⦄, ϱ' ≤ 27 * (C'.L : ℝ) ^ eMc → K.IsMinimiserBase hr hG Kd C'.toScales ϱ' ε (A * (η + η')) j Λ X U W := by
  obtain ⟨c, A, ϱ, hc, hA, H⟩ := hS.exists_isMinimiserBase_of_gauge hK
  obtain ⟨r₀, hr₀, Hr⟩ := G.exists_expU_mul_of_near
  refine ⟨min c (min r₀ 1), A, ϱ, lt_min hc (lt_min hr₀ one_pos), hA, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ Z Z₀ V₀ ε hε hεc hV₁ hZ₁ hV₀ hZ₀ η η' hη hη' hAη h hmove A' hm j Λ X U W u q w k₂ a b hΛ hX hU hW hq hw hk₂ ha hb hab ϱ' hϱ'
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  obtain ⟨W', hW'⟩ := h𝔟.exists_support_commonSeqOn h𝒳 hL hY₁.choose_spec
  have hpow : ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) = 27 * (C'.L : ℝ) ^ 𝔫.cubeTest.eMc := by push_cast; rfl
  have hpow₁ : ϱ ≤ ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    have h₁ : (0 : ℝ) ≤ (C'.L : ℝ) ^ 𝔫.cubeTest.eMc := by positivity
    rw [hpow]
    linarith only [h₁, hϱ]
  have hfit (D : DomainSeq C'.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  rw [← hW₁, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₁
  rw [← hW', h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₀
  rw [← hW₁] at hV₁ hm
  rw [← hW'] at hV₀ hmove hX
  -- the numbers
  have hηε : η ≤ ε := by
    have h₁ := le_mul_of_one_le_left (add_nonneg hη hη') hA
    linarith only [h₁, hη', hAη]
  have hη₁ : η ≤ 1 := hηε.trans (hεc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hηr : η ≤ r₀ := hηε.trans (hεc.trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine H (w := w) C'.two_le_mT (hfit _) hpow₁ hMc le_rfl (hfit _) hpow₁ hMc le_rfl W₁ W' (by rw [hW', hW₁]; exact inter_subset_inter_left inter_subset_right) (h𝒳.commonSeqOn_Ω_subset_labelSeqOn _ hL) hε (hεc.trans (min_le_left _ _)) hV₁ hZ₁ hV₀ hZ₀ hη hη' hAη hmove hm hΛ hX hU ?_ hq
    (fun x hx ↦ ?_) (hϱ'.trans_eq hpow.symm)
  · rw [hW₁]
    exact hW
  · -- the product of the two factors near one
    obtain ⟨p, hp, hpa, hpw⟩ := hw x hx
    obtain ⟨l, hl, hlb, hlk⟩ := hk₂ x hx
    have hb₁ : ‖l‖ ≤ 1 := hlb.trans (by linarith only [ha, hb, hab, hη₁])
    have he : ‖(expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * b := (norm_expU_I_smul_sub_one_le_two_mul hb₁).trans (by linarith only [hlb])
    have hec : expU (Complex.I • l) ∈ G.complexified := by
      have h₁ := expU_I_mul_smul_mem_complexified hG 1 hl
      rwa [mul_one] at h₁
    have hpe : ‖((p * expU (Complex.I • l) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a + 4 * b := by
      have h₁ : ((p * expU (Complex.I • l) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 =
          ((p : Matrix (Fin N) (Fin N) ℂ) - 1) * ((expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1) + ((p : Matrix (Fin N) (Fin N) ℂ) - 1) + ((expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
        rw [Units.val_mul]
        noncomm_ring
      have h₂ : ‖((p : Matrix (Fin N) (Fin N) ℂ) - 1) * ((expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1)‖ ≤ 1 * (2 * b) :=
        (norm_mul_le _ _).trans (mul_le_mul (hpa.trans (by linarith only [hb, hab, hη₁, ha])) he (norm_nonneg _) zero_le_one)
      rw [h₁]
      refine (norm_add₃_le).trans ?_
      linarith only [h₂, hpa, he]
    obtain ⟨l', hl', hln, hlw⟩ := Hr (g := 1) (b := 0) (mul_mem hp hec) (one_mem _) (q x).2 hpe (by rw [Units.val_one, sub_self, norm_zero]) (by linarith only [hab, hηr, ha, hb])
    refine ⟨l', hl', hln.trans (by linarith only [hab]), ?_⟩
    rw [hpw, hlk, ← hlw, inv_one, mul_one, mul_assoc]

end CoreLean.WilsonLoop

end
