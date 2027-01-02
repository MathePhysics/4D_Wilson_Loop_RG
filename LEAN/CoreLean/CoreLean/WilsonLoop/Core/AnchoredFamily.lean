module

public import CoreLean.WilsonLoop.Core.AnchorFieldFamily
public import CoreLean.WilsonLoop.Core.ChainJoined
public import CoreLean.WilsonLoop.Core.OperationLinkData
public import CoreLean.WilsonLoop.Core.OperationReadField
public import CoreLean.WilsonLoop.Core.OperationReadRotation
public import CoreLean.WilsonLoop.Core.RealCentreRegular
public import CoreLean.WilsonLoop.Core.SiteNear

/-!
# The third configuration in a gauge which is trivial at the anchors

Let the third configuration of an operation be given as one family over a gauge field `U`, in a gauge `w` which is close to that of the argument in the radius of each site. Near each anchor `y` of a relic region of the label the gauge is multiplied by `e^{iλ}`, where `λ` interpolates between
the logarithm of `w(y)⁻¹` and zero (`IsAnchorTwist`). The new gauge equals `1` at the anchors, and the family satisfies the same conditions with a larger part of the room.

## Main statements

* `forSmall_anchoredFamily`.

## References

* Core, `lem:anchor-reaction`, has the bound of the transformation at the anchors by the anchor condition of the argument. Here the argument has no such condition and the gauge is changed instead; own derivation.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
private theorem anchorBound_expU {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : ‖Z‖ ≤ 1) : AnchorBound (expU (Complex.I • Z)) (2 * ‖Z‖) := by
  refine ⟨norm_expU_I_smul_sub_one_le_two_mul hZ, ?_⟩
  have h := norm_expU_I_smul_sub_one_le_two_mul (B := -Z) (by rwa [norm_neg])
  rwa [norm_neg, smul_neg, ← expU_inv] at h

omit [ConnectedSpace G.carrier] in
/-- **The condition on a base reads the configuration on the bonds of the domain only.** -/
theorem StepFrame.bases_holds_congr {C : CubeSystem} (Φ : StepFrame C G) {j : ℕ} {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} {Y : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} {O : Finset (Site C.size)} (hY : Y = C.toScales.toTorus O)
    {U W W' : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)} (h : Φ.bases.holds j Ω Y U W) (hW : EqOnBondsIn O (W'.cast Φ.D₀.size_eq_N0.symm) (W.cast Φ.D₀.size_eq_N0.symm)) : Φ.bases.holds j Ω Y U W' := by
  obtain ⟨Λ, X, h₁, h₂, h₃⟩ := h
  have hO : O ⊆ X := fun x hx ↦ by
    have h₄ : Φ.D₀.toSeqDom.ef (x.cast Φ.D₀.size_eq_N0) ∈ Y := by
      rw [hY]
      exact Φ.D₀.ef_cast_mem_toTorus_iff.2 hx
    exact Φ.D₀.ef_cast_mem_toTorus_iff.1 (h₂ h₄)
  exact ⟨Λ, O, h₁, hY.subset, (h₃.mono (η' := Φ.nb.η) (j' := j) (Λ' := Λ) (X' := O) le_rfl le_rfl (fun _ _ ↦ Finset.Subset.refl _) hO).congr (U' := U.cast Φ.D₀.size_eq_N0.symm) (W' := W'.cast Φ.D₀.size_eq_N0.symm) (fun _ _ ↦ rfl) hW⟩

/-- **The family in a gauge which is trivial at the anchors**: the explicit conditions and the Hölder bound hold with three quarters of the room if they hold with half of it, and the condition on a base holds if it holds with a margin for the transformation. -/
theorem forSmall_anchoredFamily (B : OperationBase G) {κr : OperationConstants G B → ℝ} (hκr : ∀ K, 0 < κr K) (hκrb : OperationConstants.IsBoundaryFree κr) : ∃ κs : OperationConstants G B → ℝ, (∀ K, 0 < κs K) ∧ OperationConstants.IsBoundaryFree κs ∧
    ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasThirdField →
    ∀ (Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))) (Y : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))), (∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i)) → Y = C.toScales.toTorus (S.A.readSites ∩ S.ℓ.support) →
    ∀ (U : Config N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) (W : ℂ → Config N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) (F : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (w : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      IsLayerRegular S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.ρ.Kreg (fun i ↦ S.Φ.ρ.factor .large S.n i * S.Φ.ρ.reg i) (selfRoot S.Φ.c.hG S.Φ.D₀.toSeqDom S.n Ω Y U).P →
      -- the given family
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ FormsAnalyticAt (S := S.Φ.D₀.toSeqDom) Y F (y * Complex.I) ∧
        ∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, (∀ μ b, W x μ b ∈ G.carrier) ∧ FormsReal (S := S.Φ.D₀.toSeqDom) G Y (F x) ∧ ∀ b, w x b ∈ G.carrier) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn (S.A.readSites ∩ S.ℓ.support) ((W (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm) ((S.config (y * Complex.I)).gauge (w (y * Complex.I))) ∧
        ExplicitConditions S.Φ.D₀.toSeqDom G S.Φ.Q₀.βd Ω S.n Y ((S.Φ.ρ.narrow (1 / 2)).factor .large S.n) (S.Φ.ρ.narrow (1 / 2)).ρ₀ (S.Φ.ρ.narrow (1 / 2)).ρ₁ S.Φ.ρ.CJ (W (y * Complex.I)) (current (aC S.Φ.D₀.toSeqDom) S.Φ.c.hG (W (y * Complex.I)))
          U (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p ∧
        HasHolderBound S.Φ.D₀.toSeqDom S.βm Ω S.n Y (fun i ↦ (S.Φ.ρ.narrow (1 / 2)).factor .large S.n i * (S.Φ.ρ.narrow (1 / 2)).ρ₁ i) U (F (y * Complex.I)).A ∧
        -- the condition on a base, with a margin for the gauge
        ∀ᶠ q : (Fin 3 → (C.pi S.n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (S.s, (y : ℂ) * Complex.I),
          ∀ t : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x ∈ S.A.readSites ∩ S.ℓ.support, ∃ e ∈ G.lieC, ‖e‖ ≤ min (K.nb.η / 8) (1 / 512) ∧ t x = expU (Complex.I • e) * w q.2 x) →
            S.Φ.bases.holds S.n Ω Y U ((((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)).gauge t).cast S.Φ.D₀.size_eq_N0)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.readSites ∩ S.ℓ.support, S.IsNearSite (κs K) (y * Complex.I) x (w (y * Complex.I) x)) →
      -- the new family
      ∃ (W' : ℂ → Config N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) (F' : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (w' : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ (W' z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ FormsAnalyticAt (S := S.Φ.D₀.toSeqDom) Y F' (y * Complex.I) ∧
          ∀ x, AnalyticAt ℂ (fun z ↦ (w' z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
        (∀ᶠ x : ℝ in 𝓝 0, (∀ μ b, W' x μ b ∈ G.carrier) ∧ FormsReal (S := S.Φ.D₀.toSeqDom) G Y (F' x) ∧ ∀ b, w' x b ∈ G.carrier) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn (S.A.readSites ∩ S.ℓ.support) ((W' (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm) ((S.config (y * Complex.I)).gauge (w' (y * Complex.I))) ∧
          ExplicitConditions S.Φ.D₀.toSeqDom G S.Φ.Q₀.βd Ω S.n Y ((S.Φ.ρ.narrow (3 / 4)).factor .large S.n) (S.Φ.ρ.narrow (3 / 4)).ρ₀ (S.Φ.ρ.narrow (3 / 4)).ρ₁ S.Φ.ρ.CJ (W' (y * Complex.I)) (current (aC S.Φ.D₀.toSeqDom) S.Φ.c.hG (W' (y * Complex.I)))
            U (F' (y * Complex.I)).A (F' (y * Complex.I)).K (F' (y * Complex.I)).ψ (F' (y * Complex.I)).p ∧
          HasHolderBound S.Φ.D₀.toSeqDom S.βm Ω S.n Y (fun i ↦ (S.Φ.ρ.narrow (3 / 4)).factor .large S.n i * (S.Φ.ρ.narrow (3 / 4)).ρ₁ i) U (F' (y * Complex.I)).A ∧
          S.Φ.bases.holds S.n Ω Y U (W' (y * Complex.I)) ∧
          ∀ᶠ q : (Fin 3 → (C.pi S.n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (S.s, (y : ℂ) * Complex.I),
            ∀ t : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x ∈ S.A.readSites ∩ S.ℓ.support, t x = w' q.2 x) → S.Φ.bases.holds S.n Ω Y U ((((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)).gauge t).cast S.Φ.D₀.size_eq_N0)) ∧
        -- the gauge is close to that of the argument, and trivial at the anchors
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.readSites ∩ S.ℓ.support, S.IsNearArgument (κr K) (y * Complex.I) x (w' (y * Complex.I) x) := by
  classical
  obtain ⟨re, hre⟩ := G.exists_isExponentRadius
  have hre₀ : 0 < re := hre.pos
  obtain ⟨C₀, r₀, m₀, hC₀, hr₀, Hl⟩ := Label.Formation.exists_isAnchorField (N := N) (G := G) B.hG (L := B.L) B.hL
  have hβK (K : OperationConstants G B) : 0 < (1 + K.ν.βd) / 2 ∧ (1 + K.ν.βd) / 2 < 1 := by
    have h₁ := B.hβd
    rw [K.hν.2.2.2.2]
    exact ⟨by linarith only [h₁.1], by linarith only [h₁.2]⟩
  choose c hc Hc using fun K : OperationConstants G B ↦ Hl ((1 + K.ν.βd) / 2) (hβK K).1 (hβK K).2
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = max 1 C₀ := ⟨_, rfl⟩
  have hΛ₁ : 1 ≤ Λ := hΛ ▸ le_max_left 1 C₀
  obtain ⟨Cm, hCm⟩ : ∃ Cm : OperationConstants G B → ℝ, ∀ K, Cm K = Λ * max 1 K.Cα := ⟨_, fun _ ↦ rfl⟩
  have hCm₁ (K : OperationConstants G B) : 1 ≤ Cm K := by rw [hCm]; exact one_le_mul_of_one_le_of_one_le hΛ₁ (le_max_left _ _)
  obtain ⟨κs, hκs⟩ : ∃ κs : OperationConstants G B → ℝ, ∀ K, κs K = min (min (r₀ / 2) (re / 2)) (min (1 / (2 ^ 23 * Cm K)) (min (K.nb.η / 32) (κr K / 16))) := ⟨_, fun _ ↦ rfl⟩
  have hκs₀ (K : OperationConstants G B) : 0 < κs K := by
    rw [hκs]
    exact lt_min (lt_min (half_pos hr₀) (half_pos hre₀)) (lt_min (by have := hCm₁ K; positivity) (lt_min (div_pos K.hη (by norm_num)) (div_pos (hκr K) (by norm_num))))
  refine ⟨κs, hκs₀, fun K ↦ by rw [hκs, hκs, hκrb K, hCm, hCm]; rfl, ?_⟩
  refine (((OperationFamily.forSmall_constants B ((B.L : ℝ) ^ m₀) one_pos).and (forSmall_regNumber B (δ := fun K ↦ c K / max 1 K.Kreg) fun K ↦ div_pos (hc K) (zero_lt_one.trans_le (le_max_left _ _)))).and
    ((forSmall_operationCouplings B (τ := fun _ ↦ 1) fun _ ↦ one_pos).and (OperationFamily.forSmall_room B))).mono ?_
  intro K T f c' ϖ a C n S ⟨⟨⟨_, hm₀, _⟩, hregn⟩, ⟨_, hcoup, _⟩, hroom⟩ _ Ω Y hΩ hY U W F w hUl hWa hWr hW hnear
  -- the numbers
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ : κs K ≤ r₀ / 2 ∧ κs K ≤ re / 2 ∧ κs K ≤ 1 / (2 ^ 23 * Cm K) ∧ κs K ≤ K.nb.η / 32 ∧ κs K ≤ κr K / 16 := by
    have h := (hκs K).le
    exact ⟨h.trans ((min_le_left _ _).trans (min_le_left _ _)), h.trans ((min_le_left _ _).trans (min_le_right _ _)), h.trans ((min_le_right _ _).trans (min_le_left _ _)),
      h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))), h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hκ₀ : 0 < κs K := hκs₀ K
  have hβ₀ : 0 < S.Φ.ρ.β := by
    rw [S.hρ]
    change (0 : ℝ) < 1 / 8
    norm_num
  have hroomρ : S.Φ.ρ.room = 1 / 32 := by
    rw [S.hρ]
    change min ((1 : ℝ) / 8 * (1 / 2) / 2) ((1 - 1 / 2) * (1 - 1 / 8)) = 1 / 32
    norm_num
  have hCαρ : S.Φ.ρ.Cα = K.Cα := by rw [S.hρ]; rfl
  have hKρ : S.Φ.ρ.Kreg = K.Kreg := by rw [S.hρ]; rfl
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hCJ : 0 < S.Φ.ρ.CJ := zero_lt_one.trans_le hv.one_le_CJ
  have hL : 28 ≤ C.L := S.A.hL
  have hkC : κs K * (2 ^ 23 * Cm K) ≤ 1 := (le_div_iff₀ (by have := hCm₁ K; positivity)).1 k₃
  have hκΛ : κs K * Λ * 2 ^ 23 ≤ 1 := by
    have h₁ : Λ ≤ Cm K := by rw [hCm]; exact le_mul_of_one_le_right (zero_le_one.trans hΛ₁) (le_max_left _ _)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hκ₀.le
    linarith only [h₂, hkC]
  have hκ₁ : κs K * 2 ^ 23 ≤ 1 := by
    have h₂ := mul_le_mul_of_nonneg_left hΛ₁ hκ₀.le
    linarith only [h₂, hκΛ]
  have hsmall (i : ℕ) : 0 ≤ S.Φ.ρ.ρ₀ i ∧ 0 ≤ S.Φ.ρ.ρ₁ i ∧ S.Φ.ρ.ρ₀ i ≤ 1 / 512 ∧ (C.L : ℝ) ^ 2 * S.Φ.ρ.ρ₁ i ≤ 1 / 512 ∧ S.Φ.ρ.ρ₁ i ≤ 1 / 64 := by
    have h₂ : 0 ≤ S.Φ.ρ.ρ₀ i := hv.ρ₀_nonneg i
    have h₃ : 0 ≤ S.Φ.ρ.ρ₁ i := hv.ρ₁_nonneg i
    have h₄ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ C.L))
    have h₅ : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
    have h₆ : (C.L : ℝ) ^ 2 * (S.Φ.ρ.ρ₀ i + S.Φ.ρ.ρ₁ i) ≤ 1 / 512 := (hv.small i).trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [h₅]))
    have h₇ : S.Φ.ρ.ρ₀ i ≤ (C.L : ℝ) ^ 2 * S.Φ.ρ.ρ₀ i := le_mul_of_one_le_left h₂ h₄
    have h₈ : S.Φ.ρ.ρ₁ i ≤ (C.L : ℝ) ^ 2 * S.Φ.ρ.ρ₁ i := le_mul_of_one_le_left h₃ h₄
    rw [mul_add] at h₆
    exact ⟨h₂, h₃, by linarith only [h₃, h₆, h₇, h₈], by linarith only [h₂, h₆, h₇], by linarith only [h₂, h₆, h₇, h₈]⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ i, t i = 2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₀ i := ⟨_, fun _ ↦ rfl⟩
  have hpw (i : ℕ) : (0 : ℝ) < 2⁻¹ ^ (S.n - i) ∧ (2⁻¹ : ℝ) ^ (S.n - i) ≤ 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have ht₀ (i : ℕ) : 0 ≤ t i ∧ t i ≤ 1 := by
    rw [ht]
    exact ⟨mul_nonneg (hpw i).1.le (hsmall i).1, (mul_le_of_le_one_left (hsmall i).1 (hpw i).2).trans ((hsmall i).2.2.1.trans (by norm_num))⟩
  have hκt (i : ℕ) : 0 ≤ κs K * t i ∧ κs K * t i ≤ κs K := ⟨mul_nonneg hκ₀.le (ht₀ i).1, mul_le_of_le_one_right hκ₀.le (ht₀ i).2⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ i, u i = 2 * (κs K * t i) := ⟨_, fun _ ↦ rfl⟩
  have hu₀ (i : ℕ) : 0 ≤ u i ∧ u i ≤ 2 * κs K := by
    rw [hu]
    exact ⟨by linarith only [(hκt i).1], by linarith only [(hκt i).2]⟩
  have hΛu (i : ℕ) : Λ * u i * 2 ^ 22 ≤ t i := by
    have h := mul_le_mul_of_nonneg_right hκΛ (ht₀ i).1
    rw [hu]
    linarith only [h]
  have hΛu' (i : ℕ) : Λ * u i * 2 ^ 22 ≤ 2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₁ i := by
    have h₁ : S.Φ.ρ.ρ₀ i ≤ max 1 K.Cα * S.Φ.ρ.ρ₁ i := (hv.ρ₀_le i).trans (mul_le_mul_of_nonneg_right (hCαρ.le.trans (le_max_right _ _)) (hsmall i).2.1)
    have h₂ : t i ≤ max 1 K.Cα * (2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₁ i) := by
      rw [ht]
      have h := mul_le_mul_of_nonneg_left h₁ (hpw i).1.le
      linarith only [h]
    have h₃ : 0 ≤ κs K * Λ := mul_nonneg hκ₀.le (zero_le_one.trans hΛ₁)
    have h₄ := mul_le_mul_of_nonneg_left h₂ h₃
    have h₅ := mul_le_mul_of_nonneg_right hkC (mul_nonneg (hpw i).1.le (hsmall i).2.1)
    rw [hCm] at h₅
    rw [hu]
    linarith only [h₄, h₅]
  -- the gauge field on the lattice of the label
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hz : ((0 : ℝ) : ℂ) * Complex.I = 0 := by rw [Complex.ofReal_zero, zero_mul]
  obtain ⟨O, hO⟩ : ∃ O : Finset (Site C.size), O = S.A.readSites ∩ S.ℓ.support := ⟨_, rfl⟩
  rw [← hO] at hY hW hnear ⊢
  have hΩ' : Ω = fun i ↦ C.toScales.toTorus (S.ℓ.Ω i) := funext hΩ
  have hfine (X : Finset (Site C.size)) : RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (C.toScales.toTorus X) = Site.cast S.Φ.D₀.size_eq_N0 '' (X : Set (Site C.size)) := S.Φ.D₀.ef_preimage_toTorus X
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : Config N C.size, U₀ = U.cast S.Φ.D₀.size_eq_N0.symm := ⟨_, rfl⟩
  have hU₁ : U₀.cast S.Φ.D₀.size_eq_N0 = U := by rw [hU₀, Config.cast_cast, Config.cast_rfl]
  have hUr (μ : Fin 4) (x : Site C.size) : U₀ μ x ∈ G.carrier := by
    have h := hUl.real μ (x.cast S.Φ.D₀.size_eq_N0)
    change U μ _ ∈ G.carrier at h
    rwa [← hU₁, Config.cast_apply_cast] at h
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : GField G C.size, V₀.toConfig = U₀ := ⟨fun μ x ↦ ⟨U₀ μ x, hUr μ x⟩, rfl⟩
  have hfac {j : ℕ} (hj : j ≤ n) : S.Φ.ρ.factor .large S.n j * S.Φ.ρ.reg j ≤ c K / max 1 K.Kreg := by
    obtain ⟨h₁, h₂⟩ := hv.factor_mem (S := S.Φ.D₀.toSeqDom) .large (l := j) (j := S.n) hj
    have h₃ : 0 ≤ c K / max 1 K.Kreg := div_nonneg (hc K).le (zero_le_one.trans (le_max_left _ _))
    exact (mul_le_mul_of_nonneg_left (hregn j) ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans h₁)).trans (mul_le_of_le_one_left h₃ h₂)
  have hm₁ : m₀ ≤ C.eM := by
    have h₁ : m₀ ≤ K.eMc := (pow_le_pow_iff_right₀ (by exact_mod_cast (by have := B.hL; omega : 1 < B.L))).1 hm₀
    have h₂ : K.eMc ≤ C.eM₂ := S.heMc
    have h₃ := C.eM₂_add_two_le
    omega
  obtain ⟨l, Hlin⟩ : ∃ l : (Site C.size → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form0 N C.size, S.ℓ.IsAnchorField G V₀.toConfig ((1 + K.ν.βd) / 2) C₀ r₀ l := by
    refine Hc K S.hCL hm₁ S.t.1.formation (α := c K) (hc K).le le_rfl (F := V₀) (fun j hj₁ hj p hp ↦ ?_) fun j hj₁ hj b hb ↦ ?_
    · have h := hUl.plaq j hj hj₁ p.2.1 p.2.2 (p.1.cast S.Φ.D₀.size_eq_N0) (by
        change LatticePaths.PlaqIn (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (Ω j)) _ _ _
        rw [hΩ]
        exact (plaqIn_fineSet_cast_iff (hfine _)).2 (mem_plaquettesIn.1 hp).2)
      change hs ((plaq U _ _ _ : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _ at h
      rw [← hU₁, plaq_cast, S.Φ.D₀.a0_toSeqDom, S.Φ.D₀.sp_toSeqDom] at h
      change hs ((plaq V₀.toConfig _ _ _ : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
      rw [hV₀]
      exact h.trans (mul_le_mul_of_nonneg_right ((hfac hj).trans (div_le_self (hc K).le (le_max_left _ _))) (sq_nonneg _))
    · have h := hUl.current j hj hj₁ b.1 (b.2.cast S.Φ.D₀.size_eq_N0) (by
        change _ ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (Ω j)) _
        rw [hΩ]
        exact (cast_mem_bondsOf_fineSet_iff (hfine _)).2 hb)
      change ‖current _ _ U _ _‖ ≤ _ at h
      rw [← hU₁, S.Φ.D₀.aC_toSeqDom, current_cast, S.Φ.D₀.sp_toSeqDom] at h
      rw [hV₀]
      refine h.trans (div_le_div_of_nonneg_right ?_ (pow_pos (C.spacing_pos j) 3).le)
      have h₁ : 0 ≤ S.Φ.ρ.Kreg := zero_le_one.trans hUl.one_le
      refine (mul_le_mul_of_nonneg_left (hfac hj) h₁).trans ?_
      rw [hKρ, mul_div_assoc', div_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _)), mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hc K).le
  rw [hV₀, hU₀] at Hlin
  -- the values at the anchors
  obtain ⟨X, hX⟩ : ∃ X : ℂ → Site C.size → Matrix (Fin N) (Fin N) ℂ, ∀ z y, X z y = if y ∈ S.ℓ.anchors ∩ O then invExponent (w z) y else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hanch (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) {x : Site C.size} (hx : x ∈ S.ℓ.anchors ∩ O) : AnchorBound (w (y * Complex.I) x) (κs K * t (S.ℓ.toDomainSeq.toDomSeq.sc x)) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 hx
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.1 h₁
    rw [ht]
    exact (hnear y hy x h₂).anchor q hq hxq
  have hinv (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) {x : Site C.size} (hx : x ∈ S.ℓ.anchors ∩ O) : ‖(((w (y * Complex.I) x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κs K := (hanch y hy hx).2.trans (hκt _).2
  have hre₁ : re ≤ 1 / 2 := hre.le_half
  have hXa (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ X z x) (y * Complex.I) := by
    simp only [hX]
    split_ifs with h
    · exact analyticAt_invExponent_of_analyticAt ((hWa y hy).2.2 x) ((hinv y hy h).trans_lt (by linarith only [k₂, hre₁]))
    · exact analyticAt_const
  have hXr : ∀ᶠ x : ℝ in 𝓝 0, ∀ b, X x b ∈ G.lie := by
    have hx₀ : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
    have hs : ∀ᶠ z : ℂ in 𝓝 0, ∀ b ∈ S.ℓ.anchors ∩ O, ‖(((w z b)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < re := by
      refine (eventually_all_finset _).2 fun b hb ↦ ?_
      have h₁ := RelativeAverage.inv_analyticAt ((hWa 0 h0).2.2 b)
      have h₂ := hinv 0 h0 hb
      rw [hz] at h₁ h₂
      exact (h₁.continuousAt.sub continuousAt_const).norm.eventually_lt_const (h₂.trans_lt (by linarith only [k₂, hre₀]))
    filter_upwards [hWr, hx₀.eventually hs] with x hx hxs b
    rw [hX]
    split_ifs with h
    · exact invExponent_mem_lie hre (hx.2.2 b) (hxs b h).le
    · exact G.zero_mem_lie
  have hXc (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z : ℂ in 𝓝 ((y : ℂ) * Complex.I), ∀ b, X z b ∈ G.lieC := by
    refine eventually_all.2 fun b ↦ ?_
    have h := eventually_mem_lieC_line (G := G) S.Φ.c.hG (F := fun q : Unit × ℂ ↦ X q.2 b) (e₀ := ()) (fun y' hy' ↦ (continuous_snd.tendsto (((), (y' : ℂ) * Complex.I) : Unit × ℂ)).eventually (hXa y' hy' b).eventually_analyticAt)
      ((continuous_snd.tendsto (((), (0 : ℝ)) : Unit × ℝ)).eventually (hXr.mono fun x hx ↦ G.lie_subset_lieC (hx b))) y hy
    have h' : Tendsto (fun z : ℂ ↦ (((), z) : Unit × ℂ)) (𝓝 ((y : ℂ) * Complex.I)) (𝓝 ((), (y : ℂ) * Complex.I)) := (Continuous.prodMk_right ()).tendsto _
    exact h'.eventually h
  have hXn (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ b ∈ S.ℓ.anchors, ‖X (y * Complex.I) b‖ ≤ u (S.ℓ.toDomainSeq.toDomSeq.sc b) := fun b _ ↦ by
    rw [hX]
    split_ifs with h
    · rw [hu]
      exact norm_invExponent_le (hanch y hy h).2 ((hκt _).2.trans (by linarith only [k₂, hre₁, hre₀]))
    · rw [norm_zero]
      exact (hu₀ _).1
  -- the size of the interpolation
  have hlX (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) : ‖l (X (y * Complex.I)) x‖ ≤ u (S.ℓ.toDomainSeq.toDomSeq.sc x) :=
    (Hlin.size (X (y * Complex.I)) (u (S.ℓ.toDomainSeq.toDomSeq.sc x)) x (hu₀ _).1 (fun b hb h ↦ h ▸ hXn y hy b hb) x ((dinf_self x).trans_le (Nat.zero_le _))).1
  -- the numbers of the conditions, with the radii of the frame
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℕ → ℝ, ∀ σ i, d σ i = S.Φ.ρ.factor .large S.n (min i S.n) * 1 - (1 - σ) * S.Φ.ρ.room * 2⁻¹ ^ (S.n - min i S.n) * 1 := ⟨_, fun _ _ ↦ rfl⟩
  have hdσ {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) {i : ℕ} (hi : i ≤ S.n) (r : ℝ) : (S.Φ.ρ.narrow σ).factor .large S.n i * (S.Φ.ρ.narrowScale σ * r) = d σ i * r := by
    rw [hv.narrow_large hβ₀ hσ hσ₁, hd, min_eq_left hi]
    ring
  have hd₀ (i : ℕ) : d (1 / 2) i ∈ Set.Icc (0 : ℝ) 1 := by
    have hi : min i S.n ≤ S.n := min_le_right _ _
    have h₁ : d (1 / 2) i = d (1 / 2) (min i S.n) := by rw [hd, hd, min_eq_left hi]
    have h₂ := hdσ (σ := 1 / 2) (by norm_num) (by norm_num) hi 1
    obtain ⟨h₃, h₄⟩ := (hv.narrow hβ₀ (σ := 1 / 2) (by norm_num) (by norm_num)).factor_mem (S := S.Φ.D₀.toSeqDom) .large hi
    obtain ⟨h₅, h₆⟩ := hv.narrowScale_mem hβ₀ (σ := 1 / 2) (by norm_num) (by norm_num)
    have h₇ : 0 ≤ S.Φ.ρ.narrowScale (1 / 2) := by linarith only [h₅, hv.half_le]
    have h₈ : 0 ≤ (S.Φ.ρ.narrow (1 / 2)).factor .large S.n (min i S.n) := (by norm_num : (0 : ℝ) ≤ 1 / 16).trans h₃
    rw [mul_one, mul_one] at h₂
    rw [h₁, ← h₂]
    exact ⟨mul_nonneg h₈ h₇, mul_le_one₀ h₄ h₇ h₆⟩
  have hdd {i : ℕ} (hi : i ≤ S.n) : d (3 / 4) i = d (1 / 2) i + 1 / 128 * 2⁻¹ ^ (S.n - i) := by
    rw [hd, hd, hroomρ, min_eq_left hi]
    ring
  have h0Ω : Ω 0 = Set.univ := (hΩ 0).trans ((congrArg C.toScales.toTorus S.ℓ.Ω_zero).trans C.toTorus_univ)
  have hanti : ∀ i < S.n, Ω (i + 1) ⊆ Ω i := fun i _ ↦ by rw [hΩ, hΩ]; exact C.toScales.toTorus_mono (S.ℓ.Ω_succ_subset i)
  have hβd : S.Φ.Q₀.βd ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← S.hβd, K.hν.2.2.2.2]
    exact ⟨B.hβd.1.le, B.hβd.2.le⟩
  have hβm : S.βm = (1 + K.ν.βd) / 2 := by rw [S.hβd]
  have hN8 : 8 < SequenceAverages.N0 S.Φ.D₀.toSeqDom := by
    rw [← S.Φ.D₀.size_eq_N0]
    change 8 < 2 * C.L ^ (C.mT + C.k)
    have h₁ : 1 ≤ C.mT + C.k := by
      have h₂ := C.eM₂_add_two_le
      have h₃ := C.eM_le_mT
      omega
    have h₂ : C.L ≤ C.L ^ (C.mT + C.k) := le_self_pow₀ (by omega) (by omega)
    omega
  have hWc (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := hW y hy
  obtain ⟨W', F', hW', f₁, f₂, f₃⟩ := Label.IsAnchorField.twistedFamily (ℓ := S.ℓ) (O := O) (Ω := Ω) (Y := Y) S.Φ.D₀ S.Φ.c.hG G.carrier_le_complexified hL (by have := C.eM₂_add_two_le; omega) S.ℓ.ord_le hN8 Hlin (hβK K).2.le hC₀ hΩ' hY
    (βd := S.Φ.Q₀.βd) (CJ := S.Φ.ρ.CJ) (d := d (1 / 2)) (d' := d (3 / 4)) (ρ₀ := S.Φ.ρ.ρ₀) (ρ₁ := S.Φ.ρ.ρ₁) (u := u) hβd hCJ hd₀ (fun i ↦ (hsmall i).1) (fun i ↦ ⟨(hsmall i).2.1, (hsmall i).2.2.2.2⟩) (fun i ↦ (hsmall i).2.2.2.1)
    (fun i ↦ (hu₀ i).1) (fun i _ ↦ (hu₀ i).2.trans (by linarith only [k₁])) (fun i ↦ by rw [← hΛ]; linarith only [hΛu i, (ht₀ i).2])
    (fun i hi ↦ by
      have h₁ : d (1 / 2) i * S.Φ.ρ.ρ₀ i ≤ 1 := (mul_le_of_le_one_left (hsmall i).1 (hd₀ i).2).trans ((hsmall i).2.2.1.trans (by norm_num))
      have h₂ : 0 ≤ Λ * u i := mul_nonneg (zero_le_one.trans hΛ₁) (hu₀ i).1
      have h₃ := mul_le_mul_of_nonneg_left h₁ h₂
      have h₄ := hΛu i
      have h₅ := ht i
      rw [← hΛ, hdd hi]
      linarith only [h₂, h₃, h₄, h₅])
    (fun i hi ↦ by
      have h₂ : 0 ≤ Λ * u i := mul_nonneg (zero_le_one.trans hΛ₁) (hu₀ i).1
      have h₄ := hΛu' i
      rw [← hΛ, hdd hi]
      linarith only [h₂, h₄])
    (X := X) hXa hXr (fun y hy ↦ ⟨(hXc y hy).self_of_nhds, hXn y hy⟩) (W := W) (F := F) (fun y hy ↦ ⟨(hWa y hy).1, (hWa y hy).2.1⟩) (hWr.mono fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
    fun y hy ↦ ⟨(hWc y hy).2.1.mono_products hβd.1 h0Ω hanti (Set.Subset.refl _) (fun i hi ↦ (hdσ (by norm_num) (by norm_num) hi _).le) (fun i hi ↦ (hdσ (by norm_num) (by norm_num) hi _).le) hCJ.le, by
      rw [← hβm]
      exact fun i x hx μ ν x' γ h₂ h₃ h₄ h₅ ↦ ((hWc y hy).2.2.1 i x hx μ ν x' γ h₂ h₃ h₄ h₅).trans (hdσ (by norm_num) (by norm_num) hx.le _).le⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ z x, g z x = expU (Complex.I • l (X z) x) := ⟨_, fun _ _ ↦ rfl⟩
  have hla (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ l (X z) x) (y * Complex.I) := by
    have h₂ : AnalyticAt ℂ (fun z ↦ X z) (y * Complex.I) := analyticAt_pi_iff.2 (hXa y hy)
    exact ((LinearMap.toContinuousLinearMap ((LinearMap.proj (R := ℂ) (φ := fun _ : Site C.size ↦ Matrix (Fin N) (Fin N) ℂ) x).comp l)).analyticAt (X (y * Complex.I))).comp_of_eq (f := fun z ↦ X z) h₂ rfl
  have hEq (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : EqOnBondsIn O ((W' (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm) ((S.config (y * Complex.I)).gauge fun x ↦ g (y * Complex.I) x * w (y * Complex.I) x) := fun b hb ↦ by
    have h₁ : (W' (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm = ((W (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm).gauge (g (y * Complex.I)) := by
      rw [hW', Config.cast_cast, Config.cast_rfl]
      exact congrArg _ (funext fun x ↦ (hg _ x).symm)
    have h₂ : ((W (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm).gauge (g (y * Complex.I)) b.1 b.2 = ((S.config (y * Complex.I)).gauge (w (y * Complex.I))).gauge (g (y * Complex.I)) b.1 b.2 :=
      congrArg (fun V : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ g (y * Complex.I) b.2 * V * (g (y * Complex.I) (b.2 + unit _ b.1))⁻¹) ((hW y hy).1 b hb)
    rw [h₁, h₂, Config.gauge_gauge]
    rfl
  -- the new gauge at the sites
  have hg₁ (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) {x : Site C.size} (hx : x ∈ S.ℓ.anchors ∩ O) : g (y * Complex.I) x * w (y * Complex.I) x = 1 := by
    rw [hg, Hlin.self _ x (Finset.mem_inter.1 hx).1, hX, if_pos hx, expU_invExponent ((hinv y hy hx).trans_lt (by linarith only [k₂, hre₁])), inv_mul_cancel]
  have hg₂ (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) : AnchorBound (g (y * Complex.I) x) (4 * (κs K * t (S.ℓ.toDomainSeq.toDomSeq.sc x))) := by
    have h₁ := hlX y hy x
    rw [hg]
    refine (anchorBound_expU (h₁.trans ((hu₀ _).2.trans (by linarith only [hκ₁, hκ₀])))).mono ?_
    rw [hu] at h₁
    linarith only [h₁]
  have hsmallG (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z : ℂ in 𝓝 ((y : ℂ) * Complex.I), ∀ x, l (X z) x ∈ G.lieC ∧ ‖l (X z) x‖ ≤ min (K.nb.η / 8) (1 / 512) := by
    have h₁ : ∀ᶠ z : ℂ in 𝓝 ((y : ℂ) * Complex.I), ∀ x, ‖l (X z) x‖ < min (K.nb.η / 8) (1 / 512) := eventually_all.2 fun x ↦
      (hla y hy x).continuousAt.norm.eventually_lt_const ((hlX y hy x).trans_lt ((hu₀ _).2.trans_lt (lt_min (by linarith only [k₄, K.hη]) (by linarith only [hκ₁]))))
    filter_upwards [h₁, hXc y hy] with z h₂ h₃ x
    exact ⟨Hlin.mem_lieC (X z) h₃ x, (h₂ x).le⟩
  have hbase (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ q : (Fin 3 → (C.pi S.n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (S.s, (y : ℂ) * Complex.I), ∀ t' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x ∈ O, t' x = g q.2 x * w q.2 x) →
      S.Φ.bases.holds S.n Ω Y U ((((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)).gauge t').cast S.Φ.D₀.size_eq_N0) := by
    filter_upwards [(hW y hy).2.2.2, (continuous_snd.tendsto (S.s, (y : ℂ) * Complex.I)).eventually (hsmallG y hy)] with q h₁ h₂ t' ht'
    exact h₁ t' fun x hx ↦ ⟨l (X q.2) x, (h₂ x).1, (h₂ x).2, by rw [ht' x hx, hg]⟩
  refine ⟨W', F', fun z x ↦ g z x * w z x, fun y hy ↦ ⟨(f₁ y hy).1, (f₁ y hy).2, fun x ↦ ?_⟩, ?_, fun y hy ↦ ⟨hEq y hy, ?_, ?_, ?_, hbase y hy⟩, fun y hy x hx ↦ ?_⟩
  · simp only [Units.val_mul, hg]
    exact (analyticAt_expU (hla y hy x) Complex.I).mul ((hWa y hy).2.2 x)
  · filter_upwards [f₂, hWr, hXr] with x h₁ h₂ h₃
    refine ⟨h₁.1, h₁.2, fun b ↦ ?_⟩
    rw [hg]
    exact G.carrier.mul_mem (GaugeGroup.expU_I_smul_mem (Hlin.mem_lie (X x) h₃ b)) (h₂.2.2 b)
  · exact (f₃ y hy).1.mono_products hβd.1 h0Ω hanti (Set.Subset.refl _) (fun i hi ↦ (hdσ (by norm_num) (by norm_num) hi _).ge) (fun i hi ↦ (hdσ (by norm_num) (by norm_num) hi _).ge) hCJ.le
  · have h := (f₃ y hy).2
    rw [← hβm] at h
    exact fun i x hx μ ν x' γ h₂ h₃ h₄ h₅ ↦ (h i x hx μ ν x' γ h₂ h₃ h₄ h₅).trans (hdσ (by norm_num) (by norm_num) hx.le _).ge
  · refine S.Φ.bases_holds_congr hY ((hbase y hy).self_of_nhds (fun x ↦ g (y * Complex.I) x * w (y * Complex.I) x) fun _ _ ↦ rfl) fun b hb ↦ ?_
    rw [Config.cast_cast, Config.cast_rfl]
    exact hEq y hy b hb
  · -- the distance to the gauge of the argument
    obtain ⟨hr₀', hr₁'⟩ := hroom x
    have hκroom : 0 ≤ κr K * S.room x := mul_nonneg (hκr K).le hr₀'.le
    by_cases hxa : x ∈ S.ℓ.anchors
    · have e₁ := hg₁ y hy (Finset.mem_inter.2 ⟨hxa, hx⟩)
      obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.1 hxa
      have e₂ : S.argGauge (y * Complex.I) x = 1 := S.argGauge_anchor (y * Complex.I) hq hxq
      have h₁ : G.NearGroup (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) (κr K * S.room x) := ⟨1, G.carrier.one_mem, by rw [inv_one, mul_one]; exact anchorBound_one hκroom⟩
      have e₃ : S.IsNearArgument (κr K) (y * Complex.I) x (g (y * Complex.I) x * w (y * Complex.I) x) := by
        rw [e₁]
        exact ⟨fun _ ↦ by rw [e₂, mul_one]; exact h₁, fun _ ↦ h₁, fun _ _ _ ↦ anchorBound_one hκroom⟩
      exact e₃
    · have hlr : S.layerRoom x ≤ S.room x := by
        refine Finset.le_min' _ _ _ fun v hv' ↦ ?_
        rcases Finset.mem_insert.1 hv' with rfl | hv'
        · exact le_rfl
        · obtain ⟨q, hq, -⟩ := Finset.mem_image.1 hv'
          obtain ⟨hq, hxq⟩ := Finset.mem_filter.1 hq
          exact absurd (Finset.mem_biUnion.2 ⟨q, hq, hxq⟩) hxa
      have htl : t (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ S.layerRoom x := by
        have h := (hcoup _ (S.ℓ.sc_le x)).1
        rw [one_mul] at h
        rw [ht, mul_comm]
        exact mul_le_mul h (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left (le_max_right 1 _) _)) (by positivity) ((hsmall _).1.trans h)
      have hl₁ : S.layerRoom x ≤ 1 := hlr.trans hr₁'
      have hnew {p r : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hp : p = g (y * Complex.I) x * r) (hr : G.NearGroup r (κs K * S.layerRoom x)) : G.NearGroup p (κr K * S.room x) := by
        obtain ⟨v, hv₁, hv₂⟩ := hr
        refine ⟨v, hv₁, ?_⟩
        rw [hp, mul_assoc]
        have h₀ : 0 ≤ κs K * S.layerRoom x := mul_nonneg hκ₀.le ((ht₀ _).1.trans htl)
        have h₁ : κs K * t (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ κs K * S.layerRoom x := mul_le_mul_of_nonneg_left htl hκ₀.le
        have h₂ : κs K * S.layerRoom x ≤ 1 / 4 := (mul_le_of_le_one_right hκ₀.le hl₁).trans (by linarith only [hκ₁, hκ₀])
        have h₃ := mul_le_mul_of_nonneg_left h₂ h₀
        have h₄ : κs K * S.layerRoom x ≤ κr K / 16 * S.room x := mul_le_mul k₅ hlr ((ht₀ _).1.trans htl) (div_nonneg (hκr K).le (by norm_num))
        refine (((hg₂ y hy x).mono (show _ ≤ 4 * (κs K * S.layerRoom x) by linarith only [h₁])).mul hv₂).mono ?_
        linarith only [h₀, h₃, h₄]
      refine ⟨fun h ↦ hnew (mul_assoc _ _ _) ((((hnear y hy x hx).outer h)).mono ?_), fun h ↦ hnew rfl ((hnear y hy x hx).inner h), fun q hq hxq ↦ absurd (Finset.mem_biUnion.2 ⟨q, hq, hxq⟩) hxa⟩
      rw [← ht]
      exact mul_le_mul_of_nonneg_left htl hκ₀.le

end CoreLean.WilsonLoop

end
