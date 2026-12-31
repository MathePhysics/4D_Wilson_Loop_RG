module

public import CoreLean.WilsonLoop.Core.ChainSecondHolomorphic
public import CoreLean.WilsonLoop.Core.FlowBaseFamily
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily

/-!
# The arguments of the first two configurations over a family of pairs

Core, `prop:first-configuration`, `prop:second-configuration`, `prop:chain-membership`(iii), `def:evaluation-pairs`(ii): the members of a family of pairs satisfy the hypotheses of the two propositions on the segment from `-i` to `i`, and the maps of the propositions are holomorphic where the hypotheses hold near the parameter.  The hypotheses are extended from the segment to a
neighbourhood of each of its points: bounds by continuity, with slightly larger constants; values in `𝔤^c`, and the identities, because they hold for a holomorphic function on the segment.

## Main statements

* `Label.AreSmallOld.eventually_isFirstArgument`: **the hypotheses of the first configuration near the segment**.
* `Label.AreSmallOld.eventually_isSecondArgument`: **the hypotheses of the second configuration near the segment**.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex RetainedVariational Transports Blocks LatticePaths LatticeKappa SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N}

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {U : Config N S.size}

/-- The unit norm at a site of a family of forms which is holomorphic at the site and at its neighbours is continuous. -/
theorem continuousAt_unitNorm_of_near {A : ℂ → Form1 N S.size} {z₀ : ℂ} {x : Site S.size} (hA : ∀ μ y, (y = x ∨ ∃ ν, y = x + unit _ ν) → AnalyticAt ℂ (fun z ↦ A z μ y) z₀) (a : ℝ) : ContinuousAt (fun z ↦ unitNorm U (A z) a x) z₀ := by
  have hg : ContinuousAt (fun z ↦ fun i ↦ gradU ((S.spacing 0 : ℝ) : ℂ) U (A z) i x) z₀ := by
    refine continuousAt_pi.2 fun i ↦ ?_
    simp only [gradU, Dfw, Ad]
    exact (((continuousAt_const.mul (hA _ _ (.inr ⟨_, rfl⟩)).continuousAt).mul continuousAt_const).sub (hA _ _ (.inl rfl)).continuousAt).const_smul ((S.spacing 0 : ℂ)⁻¹)
  unfold unitNorm
  exact ((continuousAt_pi.2 fun μ ↦ (hA μ x (.inl rfl)).continuousAt).norm.const_mul _).add (hg.norm.const_mul _)

/-- **The function `sup_{y ∈ T} e^{-δd'(x, y)}N(c; y)` near a parameter** is at most `q` larger than at the parameter, for every `q > 0`. -/
theorem eventually_unitNormOn_le_add [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {T : Finset (Site S.size)} {δ q : ℝ} (hq : 0 < q) {A : ℂ → Form1 N S.size} {z₀ : ℂ} (hA : ∀ y ∈ T, ∀ μ w, (w = y ∨ ∃ ν, w = y + unit _ ν) → AnalyticAt ℂ (fun z ↦ A z μ w) z₀) :
    ∀ᶠ z in 𝓝 z₀, ∀ x, 𝔖.unitNormOn T δ U (A z) x ≤ 𝔖.unitNormOn T δ U (A z₀) x + q := by
  refine Filter.eventually_all.2 fun x ↦ ?_
  have hm₀ : 0 ≤ 𝔖.unitNormOn T δ U (A z₀) x := unitNormOn_nonneg
  refine ((Filter.eventually_all_finset T).2 fun y hy ↦ ?_).mono fun z hz ↦ (unitNormOn_le_iff (add_nonneg hm₀ hq.le)).2 hz
  have h₁ := (unitNormOn_le_iff hm₀).1 le_rfl y hy
  exact (((continuousAt_unitNorm_of_near (U := U) (hA y hy) (𝔖.D.spacingAt y)).const_mul _).eventually_lt continuousAt_const (h₁.trans_lt (lt_add_of_pos_right _ hq))).mono fun _ ↦ le_of_lt

/-- The function `n_c(x)` near a parameter is at most `q` larger than at the parameter, for every `q > 0`. -/
theorem eventually_weightedUnitNorm_le_add [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {δ q : ℝ} (hq : 0 < q) {A : ℂ → Form1 N S.size} {z₀ : ℂ} (hA : ∀ μ x, AnalyticAt ℂ (fun z ↦ A z μ x) z₀) : ∀ᶠ z in 𝓝 z₀, ∀ x, 𝔖.weightedUnitNorm δ U (A z) x ≤ 𝔖.weightedUnitNorm δ U (A z₀) x + q :=
  𝔖.eventually_unitNormOn_le_add (T := 𝔖.plusSites) hq fun _ _ μ w _ ↦ hA μ w

end LocalisedSetting

namespace Label.AreSmallOld

open Blocks

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
  {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G}

/-- The setting of the first link. -/
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The setting of the second link. -/
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- **The hypotheses of the first configuration near the segment** (Core, `prop:first-configuration`, `prop:chain-membership`(iii)): let the members of a family have on the segment from `-i` to `i` the hypotheses with the constants `τ₀` and `ϑ₀`, and `2C'₃a_n‖A'‖ ≤ ε₀ < ε`, let the forms be holomorphic, and let the base be a base for the flow with the constant `τ₁`
near the segment.  Then the members have the hypotheses with the constants `τ₁` and `ϑ₁` near every point of the segment, if `ϑ₀ + (τ₁ - τ₀) < ϑ₁`. -/
theorem eventually_isFirstArgument (hG : G.LieInput) {r : ℝ} {hr : G.IsLogRadius r} {c₉ B₈ ρ B₆ C₃ t τ₀ τ₁ ε₀ ε ϑ₀ ϑ₁ : ℝ} (hε : ε₀ < ε) (hτ : τ₀ ≤ τ₁) (hϑ : ϑ₀ + (τ₁ - τ₀) < ϑ₁) {B : ℂ → FlowBase N C.toScales} {𝔄 A' : ℂ → Form1 N C.size} {A : ℂ → ℓ.ChainArguments N}
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₀ (B (y * Complex.I)) (𝔄 (y * Complex.I)) (A' (y * Complex.I)) (A (y * Complex.I)))
    (hA' : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), 2 * C₃ * (C.spacing n * ‖A' (y * Complex.I) b.1 b.2‖) ≤ ε₀)
    -- the definitions of the configuration and of the fields of the boxes
    (hconf : ∀ z, (A z).config = expMul (C.spacing 0 : ℂ) (𝔄 z) (B z).config) (hbox : ∀ w, ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, (A w).boxField b.1 b.2 = ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (C.complexAverages (A w).config n) b.1 b.2)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hB : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), (𝔖₃).IsFlowBase 𝔫.cubeTest.hG ν (SupportField.restrict (𝔖₃).X Z.base) Zr τ₁ (B z)) (hBa : ∀ μ x, AnalyticAt ℂ (fun z ↦ ((B z).config μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hBf : ∀ μ x, AnalyticAt ℂ (fun z ↦ (B z).form μ x) (y * Complex.I)) (h𝔄 : ∀ μ x, AnalyticAt ℂ (fun z ↦ 𝔄 z μ x) (y * Complex.I)) (hA'a : ∀ μ x, AnalyticAt ℂ (fun z ↦ A' z μ x) (y * Complex.I)) (h₃ : ∀ μ x, AnalyticAt ℂ (fun z ↦ (A z).form₃ μ x) (y * Complex.I)) :
    ∀ᶠ z' in 𝓝 ((y : ℂ) * Complex.I), h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₁ ε ϑ₁ (B z') (𝔄 z') (A' z') (A z') := by
  have h0 := h y hy
  -- the values of the forms
  have mem {f : ℂ → Form1 N C.size} {T : Finset (Site C.size)} (hf : ∀ μ x, AnalyticAt ℂ (fun z ↦ f z μ x) (y * Complex.I)) (hm : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn T, f (t * Complex.I) b.1 b.2 ∈ G.lieC) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b ∈ bondsIn T, f z b.1 b.2 ∈ G.lieC :=
    (Filter.eventually_all_finset _).2 fun b hb ↦ eventually_mem_lieC hG hy (hf b.1 b.2) fun t ht ↦ hm t ht b hb
  have e₁ := mem h𝔄 fun t ht ↦ (h t ht).fluctuation_mem
  have e₂ := mem h₃ fun t ht ↦ (h t ht).form_mem
  have e₃ := mem hA'a fun t ht ↦ (h t ht).move_mem
  -- the identity of the two moves
  have expA {f : ℂ → Form1 N C.size} (hf : ∀ μ x, AnalyticAt ℂ (fun z ↦ f z μ x) (y * Complex.I)) (μ x) : AnalyticAt ℂ (fun z ↦ (expU ((Complex.I * (C.spacing 0 : ℂ)) • f z μ x) : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) :=
    analyticAt_expU (hf μ x) (Complex.I * (C.spacing 0 : ℂ))
  have e₄ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), EqOnBondsIn (𝔖₃).Y (A z).config (expMul (C.spacing 0 : ℂ) (A' z) Z.base.toConfig) := by
    refine ((Filter.eventually_all_finset (bondsIn (𝔖₃).Y)).2 fun b hb ↦ ?_).mono fun z hz b hb ↦ hz b hb
    refine (eventually_eq_of_segment (f := fun z ↦ (expU ((Complex.I * (C.spacing 0 : ℂ)) • 𝔄 z b.1 b.2) : Matrix (Fin N) (Fin N) ℂ) * ((B z).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ))
      (g := fun z ↦ (expU ((Complex.I * (C.spacing 0 : ℂ)) • A' z b.1 b.2) : Matrix (Fin N) (Fin N) ℂ) * (Z.base.toConfig b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) hy ((expA h𝔄 _ _).fun_mul (hBa _ _)) ((expA hA'a _ _).fun_mul analyticAt_const) fun t ht ↦ ?_).mono fun z hz ↦ ?_
    · have h₁ := (h t ht).config_eq_move b hb
      rw [hconf] at h₁
      exact congrArg Units.val h₁
    · rw [hconf]
      exact Units.ext hz
  -- the size of the second form
  have e₅ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b : Fin 4 × Site C.size, 2 * C₃ * (C.spacing n * ‖A' (y * Complex.I) b.1 b.2‖) ≤ ε₀ → 2 * C₃ * (C.spacing n * ‖A' z b.1 b.2‖) ≤ ε :=
    Filter.eventually_all.2 fun b ↦ by
      by_cases hb : 2 * C₃ * (C.spacing n * ‖A' (y * Complex.I) b.1 b.2‖) ≤ ε₀
      · exact (((((hA'a b.1 b.2).continuousAt.norm.const_mul _).const_mul _).eventually_lt continuousAt_const (hb.trans_lt hε))).mono fun _ h _ ↦ h.le
      · exact .of_forall fun _ h ↦ absurd h hb
  -- the sources
  obtain ⟨m, hm₀, hm, hle⟩ := h0.exists_le
  obtain ⟨q, hq⟩ : ∃ q, q = (ϑ₁ - (ϑ₀ + (τ₁ - τ₀))) / 2 := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; linarith only [hϑ]
  have e₆ := (𝔖₃).eventually_weightedUnitNorm_le_add (U := ((SupportField.restrict (𝔖₃).X Z.base).extend 1).toConfig) (δ := ν.rate) hq₀ h𝔄
  have e₇ := (𝔖₃).eventually_unitNormOn_le_add (T := (𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) (U := ((SupportField.restrict (𝔖₃).X Z.base).extend 1).toConfig) (δ := ν.rate) hq₀ fun _ _ μ w _ ↦ h₃ μ w
  -- the fields on the bonds
  have e₈ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b ∈ bondsIn (𝔖₃).X, C.spacing 0 * (‖(B z).form b.1 b.2‖ + ‖𝔄 z b.1 b.2‖ + ‖(A z).form₃ b.1 b.2‖) ≤ ϑ₁ := (Filter.eventually_all_finset _).2 fun b hb ↦
    ((continuousAt_const.mul (((hBf b.1 b.2).continuousAt.norm.add (h𝔄 b.1 b.2).continuousAt.norm).add (h₃ b.1 b.2).continuousAt.norm)).eventually_lt continuousAt_const ((h0.norm_le b hb).trans_lt (by linarith only [hτ, hϑ]))).mono fun _ ↦ le_of_lt
  filter_upwards [hB, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈] with z' h₁ h₂ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  exact {
    nonneg := h0.nonneg.trans hτ
    isFlowBase := h₁
    fluctuation_mem := h₂
    form_mem := h₄
    move_mem := h₅
    config_eq := hconf z'
    config_eq_move := h₆
    isBoxArgument := ⟨h0.isBoxArgument.plaq, fun X hX hXY b hb ↦ h₇ b (hA' y hy X hX hXY b hb), h0.isBoxArgument.centre_eq⟩
    boxField_eq := hbox z'
    norm_le := h₁₀
    exists_le := ⟨m + (q + q), add_nonneg hm₀ (add_nonneg hq₀.le hq₀.le), fun x hx ↦ (add_le_add (h₈ x) (h₉ x)).trans (by linarith only [hm x hx]), by linarith only [hle, hq]⟩ }

/-- **The hypotheses of the second configuration near the segment** (Core, `prop:second-configuration`, `prop:chain-membership`(iii)): let the members of a family have on the segment from `-i` to `i` the hypotheses with the constants `τ₀` and `ς₀`, let the forms be holomorphic, and the transformation `k₃` of the first configuration at the boundary sites and their neighbours,
and let the base be a base for the flow with the constant `τ₁` near the segment.  Then the members have the hypotheses with the constants `τ₁` and `ς₁` near every point of the segment, if `ς₀ + (τ₁ - τ₀) < ς₁`. -/
theorem eventually_isSecondArgument (hG : G.LieInput) {t τ₀ τ₁ tΛ ϑ e₃ ς₀ ς₁ : ℝ} (hτ : τ₀ < τ₁) (hς : ς₀ + (τ₁ - τ₀) < ς₁) {B : ℂ → FlowBase N C.toScales} {g₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 : ℂ → Form1 N C.size} {A : ℂ → ℓ.ChainArguments N} {k₃ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ e₃ ς₀ (B (y * Complex.I)) (g₂ (y * Complex.I)) (𝔄 (y * Complex.I)) (A (y * Complex.I)) (k₃ (y * Complex.I)))
    -- the definition of the reference data of the boxes
    (hcut : ∀ w, ∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X, (A w).cutReference n b.1 b.2 = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages (A w).config n) n b.1 b.2)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hB : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), (𝔖₂).IsFlowBase 𝔫.cubeTest.hG ν (SupportField.restrict (𝔖₂).X Z.base) Zr₂ τ₁ ⟨(B z).config, (B z).form, g₂ z⟩) (hBf : ∀ μ x, AnalyticAt ℂ (fun z ↦ (B z).form μ x) (y * Complex.I))
    (h𝔄 : ∀ μ x, AnalyticAt ℂ (fun z ↦ 𝔄 z μ x) (y * Complex.I)) (h₃ : ∀ μ x, AnalyticAt ℂ (fun z ↦ (A z).form₃ μ x) (y * Complex.I)) (h₂ : ∀ μ x, AnalyticAt ℂ (fun z ↦ (A z).form₂ μ x) (y * Complex.I))
    (hk : ∀ w, AnalyticAt ℂ (fun z ↦ (k₃ z w : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) :
    ∀ᶠ z' in 𝓝 ((y : ℂ) * Complex.I), h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₁ tΛ ϑ e₃ ς₁ (B z') (g₂ z') (𝔄 z') (A z') (k₃ z') := by
  have h0 := h y hy
  have e₁ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b ∈ bondsIn (𝔖₂).X, (A z).form₂ b.1 b.2 ∈ G.lieC := (Filter.eventually_all_finset _).2 fun b hb ↦ eventually_mem_lieC hG hy (h₂ b.1 b.2) fun t ht ↦ (h t ht).form_mem b hb
  -- the size of the form of the base
  have e₂ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x ∈ (𝔖₃).plusSites, unitNorm ((SupportField.restrict (𝔖₃).X Z.base).extend 1).toConfig (B z).form ((𝔖₃).D.spacingAt x) x ≤ τ₁ := (Filter.eventually_all_finset _).2 fun x hx ↦
    ((LocalisedSetting.continuousAt_unitNorm hBf _ x).eventually_lt continuousAt_const ((h0.unitNorm_form_le x hx).trans_lt hτ)).mono fun _ ↦ le_of_lt
  -- the sources
  obtain ⟨m₃, m₂, hm₃, hm₃₀, hm₂₀, hm₂, hle⟩ := h0.exists_le
  obtain ⟨q, hq⟩ : ∃ q, q = (ς₁ - (ς₀ + (τ₁ - τ₀))) / 3 := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; linarith only [hς]
  have e₃ := (𝔖₃).eventually_weightedUnitNorm_le_add (U := ((SupportField.restrict (𝔖₃).X Z.base).extend 1).toConfig) (δ := ν.rate) hq₀ h𝔄
  have e₄ := (𝔖₃).eventually_unitNormOn_le_add (T := (𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y)) (U := ((SupportField.restrict (𝔖₃).X Z.base).extend 1).toConfig) (δ := ν.rate) hq₀ fun _ _ μ w _ ↦ h₃ μ w
  have e₅ := (𝔖₂).eventually_unitNormOn_le_add (T := (𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂)) (U := ((SupportField.restrict (𝔖₂).X Z.base).extend 1).toConfig) (δ := ν.rate) hq₀ (A := fun z ↦ AdF1 (fun x ↦ (k₃ z x)⁻¹) (A z).form₂) fun x hx μ w hw ↦ analyticAt_Ad_inv (hk w) (h₂ μ w)
  -- the fields on the bonds
  have e₆ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b ∈ bondsIn (𝔖₂).X, C.spacing 0 * (‖(B z).form b.1 b.2‖ + ‖𝔄 z b.1 b.2‖ + ‖(A z).form₃ b.1 b.2‖ + ‖AdF1 (fun x ↦ (k₃ z x)⁻¹) (A z).form₂ b.1 b.2‖) ≤ ς₁ := (Filter.eventually_all_finset _).2 fun b hb ↦
    ((continuousAt_const.mul ((((hBf b.1 b.2).continuousAt.norm.add (h𝔄 b.1 b.2).continuousAt.norm).add (h₃ b.1 b.2).continuousAt.norm).add (analyticAt_Ad_inv (hk b.2) (h₂ b.1 b.2)).continuousAt.norm)).eventually_lt continuousAt_const ((h0.norm_le b hb).trans_lt (by linarith only [hτ, hς]))).mono fun _ ↦ le_of_lt
  filter_upwards [hB, e₁, e₂, e₃, e₄, e₅, e₆] with z' h₁ h₄ h₅ h₆ h₇ h₈ h₉
  exact {
    isFlowBase := h₁
    unitNorm_form_le := h₅
    form_mem := h₄
    cutReference_eq := hcut z'
    exists_le := ⟨m₃ + (q + q), m₂ + q, fun x hx ↦ (add_le_add (h₆ x) (h₇ x)).trans (by linarith only [hm₃ x hx]), add_nonneg hm₃₀ (add_nonneg hq₀.le hq₀.le), add_nonneg hm₂₀ hq₀.le, fun x hx ↦ (h₈ x).trans (by linarith only [hm₂ x hx]), by linarith only [hle, hq]⟩
    norm_le := h₉ }

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
