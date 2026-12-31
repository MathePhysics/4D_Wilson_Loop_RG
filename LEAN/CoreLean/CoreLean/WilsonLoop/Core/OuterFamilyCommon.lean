module

public import CoreLean.WilsonLoop.Core.HolderRadii
public import CoreLean.WilsonLoop.Core.HolderDecayFamily
public import CoreLean.WilsonLoop.Core.ThirdExcessFamily

/-!
# The comparison fields of the outer family

Core, `prop:third-configuration`, `prop:chain-excess` and `prop:chain-membership`(iii).
The comparison on the common sequence supplies both the current estimate
and the decay of the difference of the fields on the interior balls.
-/

@[expose] public section

open Set Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo RetainedVariational SmallFieldBlocks SequenceIndex Transports LatticePaths LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

open RetainedSmallField
open Lattices WalkLocal

/-- The holomorphic comparison on a common sequence with the decay of
the relative field (`prop:third-configuration`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_relative_family_decay [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) (hlarge : 28 ≤ L) :
    ∃ δ C Cm Cd c A ϱ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ Cm ∧ 0 ≤ Cd ∧ 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e₁ : ℕ} {he₁ : e₁ ≤ S.mT} {R₁ : ℕ} [NeZero R₁] {D₁ : DomainSeq S e₁ he₁ R₁} {e₂ : ℕ} {he₂ : e₂ ≤ S.mT} {R₂ : ℕ} [NeZero R₂]
      {D₂ : DomainSeq S e₂ he₂ R₂} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'}, K.Fits D₁ → ϱ ≤ ((R₁ * S.L ^ e₁ : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e₁ → 27 ≤ R₁ →
      K.Fits D₂ → ϱ ≤ ((R₂ * S.L ^ e₂ : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e₂ → 27 ≤ R₂ → K.Fits D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' → ϱ ≤ (S.L : ℝ) ^ e' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W₁ : D₁.Support K.eM₁ heM₁ K.R₂) (W₂ : D₂.Support K.eM₁ heM₁ K.R₂) (W' : D'.Support K.eM₁ heM₁ K.R₂), W'.sites ⊆ W₁.sites → W'.sites ⊆ W₂.sites → (∀ j, D'.Ω j ⊆ D₁.Ω j) → (∀ j, D'.Ω j ⊆ D₂.Ω j) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₁₀ V₂₀ V' : Data G S} {Z₁ Z₂ : MinimiserCentre G S}, IsRegularData hr D₁ W₁.sites V₁₀ ε → D₁.IsCentreAt hr hG W₁.sites K.a₀v K.a₁v Kd ε V₁₀ Z₁ →
      IsRegularData hr D₂ W₂.sites V₂₀ ε → D₂.IsCentreAt hr hG W₂.sites K.a₀v K.a₁v Kd ε V₂₀ Z₂ → IsRegularData hr D' W'.sites V' ε → ∀ {η η' : ℝ}, 0 < η → 0 ≤ η' → A * (η + η') ≤ ε →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (V'.toComplex i) η' (S.complexAverages Z₁.field.toConfig i)) →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (V'.toComplex i) η' (S.complexAverages Z₂.field.toConfig i)) →
      -- the two families
      ∀ {V₁ V₂ : ℂ → ComplexData N S}, letI U₁ := fun z ↦ D₁.centredMinimiser hG W₁.sites Z₁ (V₁ z); letI U₂ := fun z ↦ D₂.centredMinimiser hG W₂.sites Z₂ (V₂ z)
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), G.IsMoveOn (D₁.layerBonds i hi ∩ S.bondsWithin i hi W₁.sites) (V₁₀.toComplex i) η (V₁ (y * Complex.I) i)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), G.IsMoveOn (D₂.layerBonds i hi ∩ S.bondsWithin i hi W₂.sites) (V₂₀.toComplex i) η (V₂ (y * Complex.I) i)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, AnalyticAt ℂ (fun z ↦ (S.complexAverages (U₁ z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, AnalyticAt ℂ (fun z ↦ (S.complexAverages (U₂ z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, S.complexAverages (U₁ x) i b.1 b.2 ∈ G.carrier) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, S.complexAverages (U₂ x) i b.1 b.2 ∈ G.carrier) →
      -- the comparison at each member
      ∀ {κ₀ : ∀ i, Fin 4 × Site (S.cellNum i) → ℝ}, (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, κ₀ i b ≤ 1 / 2 ^ 30) →
      ∀ ⦃ηg : Site S.size → ℝ⦄, (∀ x, 0 < ηg x) → (∀ x, ηg x ≤ η) → (∀ y ∈ Icc (-1 : ℝ) 1, ∃ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ ηg x ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites,
        ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ S.complexAverages (U₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (S.complexAverages (U₂ (y * Complex.I))).gauge (D'.cellGauge g) i b.1 b.2) →
      ∀ {κ : Site S.size → ℝ}, (∀ x, 0 < κ x) →
      (∀ x ∈ W'.sites, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, κ₀ i b ≤ κ x * Real.exp (δ * D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq x) ((S.cells i hi).centre b.2))) →
      ∃ (g : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔡 : ℂ → Form1 N S.size) (k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        ((∀ z x, ∃ l ∈ G.lieC, g z x = expU (Complex.I • l)) ∧ (∀ z x, AnalyticAt ℂ (fun z ↦ (g z x : Matrix (Fin N) (Fin N) ℂ)) z) ∧ ∀ (t : ℝ) x, g t x ∈ G.carrier) ∧
        (∀ᶠ t : ℝ in 𝓝 0, (∀ μ x, 𝔡 t μ x ∈ G.lie) ∧ ∀ x, k t x ∈ G.carrier) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ 64 * ηg x ∧ g (y * Complex.I) x = expU (Complex.I • l)) ∧ (∀ μ x, AnalyticAt ℂ (fun z ↦ 𝔡 z μ x) (y * Complex.I)) ∧ (∀ x, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
          D'.IsCurrentMove hG W'.sites ((U₂ (y * Complex.I)).gauge (D'.cellGauge (g (y * Complex.I)))) (fun x ↦ C * κ x) (𝔡 (y * Complex.I)) (k (y * Complex.I)) (U₁ (y * Complex.I))
          ∧ D'.HasRelativeDecay G W'.sites ((U₂ (y * Complex.I)).gauge (D'.cellGauge (g (y * Complex.I))))
            (𝔡 (y * Complex.I)) (Cm * ε) (fun x ↦ Cd * κ x) := by
  classical
  rcases hK.exists_relative_of_common hS with ⟨δ, C, C₁, C₂, c₀, A₀, ϱ, hδ, hC, hC₁, hC₂, hc₀, hA₀, hcom⟩
  rcases hS.exists_centredMinimiser_restrict_eq hK with ⟨c', A', ϱ', hc', hA', hres⟩
  rcases hK.exists_hasRelativeDecay hS hlarge with ⟨cd, ϱd, M, hcd, hdec⟩
  have hs₁ : 0 ≤ summationC1 L (1 / 2) (δ / 2) := summationC1_nonneg L (1 / 2) (δ / 2)
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + C₂) * (C₁ * (8 * summationC1 L (1 / 2) (δ / 2))) := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hr₀ : 0 < r := hr.pos
  refine ⟨δ / 2, C * 49285, 8 * C₁ * summationC1 L (1 / 2) (δ / 2) / 9,
    4 * (C₁ * (8 * summationC1 L (1 / 2) (δ / 2) * (48 * 49285 *
      Real.exp (δ / 2 * (16 * L + 4))))),
    min cd (min (min c₀ c') (min (min (1 / 2 ^ 6) r) (1 / (32 * (q + 1))))), 2 ^ 14 * (A₀ + A'), max (max ϱd (M : ℝ)) (max (max ϱ ϱ') (summationR1 L (1 / 2) (δ / 2))),
    half_pos hδ, by positivity, by positivity, by positivity, by positivity, by linarith only [hA₀, hA'], ?_⟩
  intro S hmT e₁ he₁ R₁ _ D₁ e₂ he₂ R₂ _ D₂ e' he' R' _ D' hD₁ hϱ₁ hM₁ hR₁ hD₂ hϱ₂ hM₂ hR₂ hD' hϱ₃ hM' hR' hsize heM₁ W₁ W₂ W' hW₁ hW₂ hΩ₁ hΩ₂ ε hε hεc V₁₀ V₂₀ V' Z₁ Z₂ hV₁₀ hZ₁ hV₂₀ hZ₂ hV' η η' hη hη' hAη hη₁ hη₂ V₁ V₂ hV₁ hV₂ an₁ an₂ re₁ re₂ κ₀ hκ₀ ηg hηg hηg' hex κ hκ hdom
  have hM : M ≤ S.L ^ e' := by
    have hle : (M : ℝ) ≤ (S.L : ℝ) ^ e' :=
      (le_max_right ϱd (M : ℝ)).trans ((le_max_left _ _).trans hsize)
    exact_mod_cast hle
  have hϱd : ϱd ≤ ((R' * S.L ^ e' : ℕ) : ℝ) :=
    (le_max_left ϱd (M : ℝ)).trans ((le_max_left _ _).trans hϱ₃)
  replace hϱ₁ := (le_max_right _ _).trans hϱ₁
  replace hϱ₂ := (le_max_right _ _).trans hϱ₂
  replace hϱ₃ := (le_max_right _ _).trans hϱ₃
  rcases le_min_iff.1 hεc with ⟨hεd,hεc⟩
  simp only [le_min_iff, max_le_iff] at hεc hϱ₁ hϱ₂ hϱ₃
  rcases hεc with ⟨⟨hc₁, hc₂⟩, ⟨hc₃, hc₄⟩, hc₅⟩
  rw [le_div_iff₀' (by positivity)] at hc₅
  obtain ⟨U₁, hU₁⟩ : ∃ U₁ : ℂ → Config N S.size, U₁ = fun z ↦ D₁.centredMinimiser hG W₁.sites Z₁ (V₁ z) := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : ℂ → Config N S.size, U₂ = fun z ↦ D₂.centredMinimiser hG W₂.sites Z₂ (V₂ z) := ⟨_, rfl⟩
  rw [← hU₁] at an₁ re₁ hex ⊢
  rw [← hU₂] at an₂ re₂ hex ⊢
  -- the numbers
  have hs : 0 < η + η' := by linarith only [hη, hη']
  have h₁ : 2 ^ 14 * (A₀ * (η + η')) + 2 ^ 14 * (A' * (η + η')) ≤ ε := by linarith only [hAη]
  have h₂ : η + η' ≤ A₀ * (η + η') := le_mul_of_one_le_left hs.le hA₀
  have h₃ : η + η' ≤ A' * (η + η') := le_mul_of_one_le_left hs.le hA'
  have hε₀ : 0 < ε := by linarith only [h₁, h₂, h₃, hs]
  obtain ⟨t, ht⟩ : ∃ t, t = 64 * η + A' * (η + η') := ⟨_, rfl⟩
  have ht₀ : 0 < t := by linarith only [ht, h₃, hs, hη]
  have ht₁ : 6 * t ≤ ε / 18 := by linarith only [ht, h₁, h₂, h₃, hη, hη']
  -- the centre of the common sequence
  have hone : ∀ i ≤ S.k, (V'.gauge (D'.cellGauge fun _ ↦ (1 : G.carrier))).toComplex i = V'.toComplex i := fun i hi ↦ V'.toComplex_gauge_one hi
  rcases D'.exists_isCentreAt (hr := hr) (hG := hG) (W := W'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) (V'.gauge (D'.cellGauge fun _ ↦ (1 : G.carrier))) with ⟨Z', hZ'⟩
  rcases D'.exists_isCentreAt (hr := hr) (hG := hG) (W := W'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) V' with ⟨Z'', hZ''⟩
  rcases hcom (S := S) (D₁ := D₁) (D₂ := D₂) (D' := D') hmT hD₁ hϱ₁.1.1 hM₁ hR₁ hD₂ hϱ₂.1.1 hM₂ hR₂ hD' hϱ₃.1.1 hM' hR' W₁ W₂ W' hW₁ hW₂ hΩ₁ hΩ₂ hε hc₁ (h₀ := fun _ ↦ 1) hV₁₀ hZ₁ hV₂₀ hZ₂ hV' hZ' with ⟨H, w, hmap, hmain⟩
  -- the averages of the two families are near data in `G`
  have mv₁ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
      ∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites)
        (V'.toComplex i) (A' * (η + η')) (S.complexAverages (D₁.centredMinimiser hG W₁.sites Z₁ (V₁ (y * Complex.I))) i) :=
    (hres (S := S) (D := D₁) (D' := D') (V := V₁ (y * Complex.I)) hmT hD₁ hϱ₁.1.2 hM₁ hR₁ hD' hϱ₃.1.2 hM' hR' W₁ W' hW₁ hΩ₁ hε hc₂ hV₁₀ hZ₁ hV' hZ'' hη.le hη' (by linarith only [h₁, h₂, h₃, hs]) hη₁ (hV₁ y hy)).1
  have mv₂ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
      ∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites)
        (V'.toComplex i) (A' * (η + η')) (S.complexAverages (D₂.centredMinimiser hG W₂.sites Z₂ (V₂ (y * Complex.I))) i) :=
    (hres (S := S) (D := D₂) (D' := D') (V := V₂ (y * Complex.I)) hmT hD₂ hϱ₂.1.2 hM₂ hR₂ hD' hϱ₃.1.2 hM' hR' W₂ W' hW₂ hΩ₂ hε hc₂ hV₂₀ hZ₂ hV' hZ'' hη.le hη' (by linarith only [h₁, h₂, h₃, hs]) hη₂ (hV₂ y hy)).1
  have ev₂ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
      EqOnBondsIn W'.sites (D₂.centredMinimiser hG W₂.sites Z₂ (V₂ (y * Complex.I)))
        (D'.centredMinimiser hG W'.sites Z'' (S.complexAverages (D₂.centredMinimiser hG W₂.sites Z₂ (V₂ (y * Complex.I))))) :=
    (hres (S := S) (D := D₂) (D' := D') (V := V₂ (y * Complex.I)) hmT hD₂ hϱ₂.1.2 hM₂ hR₂ hD' hϱ₃.1.2 hM' hR' W₂ W' hW₂ hΩ₂ hε hc₂ hV₂₀ hZ₂ hV' hZ'' hη.le hη' (by linarith only [h₁, h₂, h₃, hs]) hη₂ (hV₂ y hy)).2.2
  have hU₁' (z : ℂ) : D₁.centredMinimiser hG W₁.sites Z₁ (V₁ z) = U₁ z := by rw [hU₁]
  have hU₂' (z : ℂ) : D₂.centredMinimiser hG W₂.sites Z₂ (V₂ z) = U₂ z := by rw [hU₂]
  simp only [hU₁'] at mv₁
  simp only [hU₂'] at mv₂ ev₂
  -- the holomorphic gauge transformation
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ∀ x, κ x₀ ≤ κ x := Finite.exists_min κ
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min (κ x₀) (1 / 64) := ⟨_, rfl⟩
  have hε'₀ : 0 < ε' := by rw [hε']; exact lt_min (hκ x₀) (by norm_num)
  have hε'₁ (x) : ε' ≤ κ x := hε'.trans_le ((min_le_left _ _).trans (hx₀ x))
  have hε'₂ : ε' ≤ 1 / 64 := hε'.trans_le (min_le_right _ _)
  let ι := {b : Σ i : Fin (S.k + 1), Fin 4 × Site (S.cellNum i) // b.2 ∈ D'.layerBonds b.1 (Nat.lt_succ_iff.1 b.1.2) ∩ S.bondsWithin b.1 (Nat.lt_succ_iff.1 b.1.2) W'.sites}
  have hle (b : ι) : (b.1.1 : ℕ) ≤ S.k := Nat.lt_succ_iff.1 b.1.1.2
  have h64 : A' * (η + η') ≤ 1 / 2 ^ 12 := by linarith only [h₁, h₂, h₃, hs, hc₃]
  rcases exists_holomorphic_gauge_of_moves (V := Site S.size) (ι := ι) hG (s := fun b ↦ SmallFieldBlocks.bc D'.toDomSeq ((S.cells b.1.1 (hle b)).centre b.1.2.2))
    (t := fun b ↦ SmallFieldBlocks.bc D'.toDomSeq ((S.cells b.1.1 (hle b)).centre (b.1.2.2 + unit _ b.1.2.1))) (M₁ := fun z b ↦ S.complexAverages (U₁ z) b.1.1 b.1.2.1 b.1.2.2) (M₂ := fun z b ↦ S.complexAverages (U₂ z) b.1.1 b.1.2.1 b.1.2.2)
    (U₁ := fun b ↦ V'.toComplex b.1.1 b.1.2.1 b.1.2.2) (U₂ := fun b ↦ V'.toComplex b.1.1 b.1.2.1 b.1.2.2) (κ := fun b ↦ κ₀ b.1.1 b.1.2) (η := ηg) (ε := ε') (fun b ↦ (V' _ _ _).2) (fun b ↦ (V' _ _ _).2)
    (fun y hy b ↦ an₁ y hy _ (hle b) _ b.2) (fun y hy b ↦ an₂ y hy _ (hle b) _ b.2) (re₁.mono fun x h b ↦ h _ (hle b) _ b.2) (re₂.mono fun x h b ↦ h _ (hle b) _ b.2)
    (fun y hy b ↦ by
      rcases mv₁ hy _ (hle b) _ b.2 with ⟨T, hT, hTn, e⟩
      exact ⟨T, hT, hTn.trans h64, e⟩)
    (fun y hy b ↦ by
      rcases mv₂ hy _ (hle b) _ b.2 with ⟨T, hT, hTn, e⟩
      exact ⟨T, hT, hTn.trans h64, e⟩)
    (fun b ↦ hκ₀ _ (hle b) _ b.2) hηg (fun x ↦ (hηg' x).trans (by linarith only [h₁, h₂, h₃, hη', hη, hc₃])) hε'₀ (fun y hy ↦ by
      rcases hex y hy with ⟨g, hg, hrow⟩
      choose l hl hln hle' using hg
      refine ⟨l, fun x ↦ ⟨hl x, hln x⟩, fun b ↦ ?_⟩
      rcases hrow _ (hle b) _ b.2 with ⟨Y, hY, hYn, e⟩
      refine ⟨Y, hY, hYn, e.trans ?_⟩
      rw [ComplexData.gauge_apply_of_le _ _ (hle b), ← hle', ← hle']
      rfl) with ⟨l, l_an, l_mem, l_real, hl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ z x, g z x = expU (Complex.I • l z x) := ⟨_, fun _ _ ↦ rfl⟩
  have g_an (z x) : AnalyticAt ℂ (fun z ↦ (g z x : Matrix (Fin N) (Fin N) ℂ)) z := by
    simp only [hg, expU_val]
    exact AnalyticAt.comp_of_eq (NormedSpace.exp_analytic (𝕂 := ℂ) (Complex.I • l z x)) (((l_an x).analyticAt z).fun_const_smul (c := Complex.I)) rfl
  have g_real (t : ℝ) (x) : g t x ∈ G.carrier := by rw [hg]; exact GaugeGroup.expU_I_smul_mem (l_real t x)
  have gb {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (x) : ∃ X ∈ G.lieC, ‖X‖ ≤ 64 * ηg x ∧ g (y * Complex.I) x = expU (Complex.I • X) := ⟨_, l_mem _ x, (hl y hy).1 x, hg _ _⟩
  have gb' {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (x) : ∃ X ∈ G.lieC, ‖X‖ ≤ 64 * η ∧ g (y * Complex.I) x = expU (Complex.I • X) := (gb hy x).imp fun _ h ↦ ⟨h.1, h.2.1.trans (mul_le_mul_of_nonneg_left (hηg' x) (by norm_num)), h.2.2⟩
  have hh (z : ℂ) : (fun x ↦ g z x * (((fun _ ↦ 1 : Site S.size → G.carrier) x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = g z := funext fun x ↦ by rw [OneMemClass.coe_one, mul_one]
  -- the two families of rows
  obtain ⟨M₁, hM₁'⟩ : ∃ M₁ : ℂ → ComplexData N S, ∀ z, M₁ z = S.complexAverages (U₁ z) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨M₂, hM₂'⟩ : ∃ M₂ : ℂ → ComplexData N S, ∀ z, M₂ z = (S.complexAverages (U₂ z)).gauge (D'.cellGauge (g z)) := ⟨_, fun _ ↦ rfl⟩
  have zdata : Z'.data = V'.gauge (D'.cellGauge fun _ ↦ (1 : G.carrier)) := hZ'.data_eq
  have mr₁ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) i (hi : i ≤ S.k) : G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (Z'.data.toComplex i) (6 * t) (M₁ (y * Complex.I) i) := by
    rw [zdata, hone i hi, hM₁']
    exact (mv₁ hy i hi).mono subset_rfl (by linarith only [ht, hη, h₃, hs])
  have mr₂ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) i (hi : i ≤ S.k) : G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (Z'.data.toComplex i) (6 * t) (M₂ (y * Complex.I) i) := by
    have key : G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites)
        ((V'.gauge (D'.cellGauge fun _ ↦ (1 : G.carrier))).toComplex i) (6 * t)
        ((S.complexAverages (U₂ (y * Complex.I))).gauge
          (fun x ↦ D'.cellGauge (g (y * Complex.I)) x *
            ((D'.cellGauge (fun _ ↦ (1 : G.carrier)) x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) i) :=
      ((mv₂ hy i hi).mono subset_rfl (by linarith only [ht, hη] : A' * (η + η') ≤ t)).gauge_data (S := S) (V₀ := V') (V := S.complexAverages (U₂ (y * Complex.I))) hG hi (h₀ := D'.cellGauge fun _ ↦ (1 : G.carrier)) (g := D'.cellGauge (g (y * Complex.I))) (by linarith only [ht₁, hc₃, hε₀]) fun x ↦ by
      rcases gb' hy (SmallFieldBlocks.bc D'.toDomSeq x) with ⟨X, hX, hXn, e⟩
      exact ⟨X, hX, hXn.trans (by linarith only [ht, h₃, hs]), e⟩
    have e : (fun x ↦ D'.cellGauge (g (y * Complex.I)) x * ((D'.cellGauge (fun _ ↦ (1 : G.carrier)) x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = D'.cellGauge (g (y * Complex.I)) := funext fun x ↦ mul_one _
    rw [e] at key
    rw [zdata, hM₂']
    exact key
  have ma₁ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) i (hi : i ≤ S.k) (b) (hb : b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) : AnalyticAt ℂ (fun z ↦ (M₁ z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    simp only [hM₁']
    exact an₁ y hy i hi b hb
  have ma₂ {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) i (hi : i ≤ S.k) (b) (hb : b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) : AnalyticAt ℂ (fun z ↦ (M₂ z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    simp only [hM₂', ComplexData.gauge_apply_of_le _ _ hi, Config.gauge, Units.val_mul]
    exact ((g_an _ _).fun_mul (an₂ y hy i hi b hb)).fun_mul (g_an _ _).val_units_inv
  have me₁ : ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, M₁ x i b.1 b.2 ∈ G.carrier := by
    simpa only [hM₁'] using re₁
  have me₂ : ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, M₂ x i b.1 b.2 ∈ G.carrier := by
    filter_upwards [re₂] with x hx i hi b hb
    rw [hM₂', ComplexData.gauge_apply_of_le _ _ hi]
    exact mul_mem (mul_mem (g_real _ _) (hx i hi b hb)) (inv_mem (g_real _ _))
  have h6 : 6 * t ≤ 1 / 4 := by linarith only [ht₁, hc₃, hε₀]
  have hrow {M : ℂ → ComplexData N S} (mr : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → ∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) (Z'.data.toComplex i) (6 * t) (M (y * Complex.I) i))
      (ma : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, AnalyticAt ℂ (fun z ↦ (M z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
      (me : ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, M x i b.1 b.2 ∈ G.carrier) :
      (∀ y ∈ Icc (-1 : ℝ) 1, D'.centredRows W'.sites Z' (M (y * Complex.I)) ∈ rowPolydiscC G (LBond D'.toSeqDom) (ε / 9) ∧ AnalyticAt ℂ (fun z ↦ D'.centredRows W'.sites Z' (M z)) (y * Complex.I)) ∧
        ∀ᶠ x : ℝ in 𝓝 0, D'.centredRows W'.sites Z' (M x) ∈ rowPolydisc G (LBond D'.toSeqDom) (ε / 9) := by
    refine ⟨fun y hy ↦ ⟨DomainSeq.centredRows_mem_rowPolydiscC hG (by positivity) (by linarith only [hc₃, Real.log_two_gt_d9]) fun i hi ↦ (mr hy i hi).mono subset_rfl (by linarith only [ht₁, hε₀]),
      DomainSeq.analyticAt_centredRows hG (by positivity) h6 (mr hy) (ma hy)⟩, ?_⟩
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
    specialize mr h0
    specialize ma h0
    rw [e0] at mr ma
    exact DomainSeq.eventually_centredRows_mem_rowPolydisc hG hr (by positivity) h6 (by linarith only [ht₁, hc₄, hε₀]) (by linarith only [ht₁, hε₀]) mr ma me
  rcases hrow mr₁ ma₁ me₁ with ⟨row₁, real₁⟩
  rcases hrow mr₂ ma₂ me₂ with ⟨row₂, real₂⟩
  -- the forms are small
  have hL : S.L = L := hD'.L_eq
  have hsmall {b} (hb : b ∈ rowPolydiscC G (LBond D'.toSeqDom) (ε / 9)) (μ : Fin 4) {x : Site S.size} (hx : x ∈ W'.sites) : S.spacing 0 * ‖H b μ x‖ ≤ 1 / 32 := by
    have h₄ : S.spacing (D'.toDomSeq.sc x) * ‖fun μ ↦ H b μ x‖ +
        ‖(w b x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        (1 + C₂) * (C₁ * (8 * summationC1 S.L (1 / 2) (δ / 2) * (ε / 9))) :=
      (hmap.isSmoothLayerMove (b := b) hδ hC₁ hC₂ (by linarith only [(hK.minimiserHyp hD' W').two_mul_L_le]) (hL ▸ hϱ₃.2) (by positivity) hb).size_le x hx
    have h₅ : (1 + C₂) * (C₁ * (8 * summationC1 S.L (1 / 2) (δ / 2) * (ε / 9))) ≤ 1 / 32 := by
      rw [hL]
      calc _ = q * ε / 9 := by rw [hq]; ring
        _ ≤ _ := by linarith only [hc₅, mul_nonneg hq₀ hε, hε]
    have h₆ : S.spacing 0 * ‖H b μ x‖ ≤ S.spacing (D'.toDomSeq.sc x) * ‖fun μ ↦ H b μ x‖ := mul_le_mul (S.spacing_monotone (Nat.zero_le _)) (norm_le_pi_norm (fun μ ↦ H b μ x) μ) (norm_nonneg _) (S.spacing_pos _).le
    linarith only [h₄, h₅, h₆, norm_nonneg ((w b x : Matrix (Fin N) (Fin N) ℂ) - 1)]
  refine ⟨g, fun z ↦ DomainSeq.relativeForm S W'.sites (H (D'.centredRows W'.sites Z' (M₂ z))) (H (D'.centredRows W'.sites Z' (M₁ z))) (w (D'.centredRows W'.sites Z' (M₂ z))),
    fun z x ↦ w (D'.centredRows W'.sites Z' (M₁ z)) x * (w (D'.centredRows W'.sites Z' (M₂ z)) x)⁻¹, ⟨fun z x ↦ ⟨_, l_mem z x, hg z x⟩, g_an, g_real⟩, ?_, fun y hy ↦ ⟨gb hy, fun μ x ↦ ?_, fun x ↦ ?_, ?_⟩⟩
  · filter_upwards [real₁, real₂] with x h₄ h₅
    exact ⟨DomainSeq.relativeForm_mem_lie hG (hmap.form_mem _ h₅) (hmap.form_mem _ h₄) (hmap.gauge_mem _ h₅) fun μ x hx ↦ by linarith only [hsmall (rowPolydisc_subset_rowPolydiscC h₄) μ hx, hsmall (rowPolydisc_subset_rowPolydiscC h₅) μ hx],
      fun x ↦ mul_mem (hmap.gauge_mem _ h₄ x) (inv_mem (hmap.gauge_mem _ h₅ x))⟩
  · rcases row₁ y hy with ⟨m₁, a₁⟩
    rcases row₂ y hy with ⟨m₂, a₂⟩
    have f₁ (μ x) : AnalyticAt ℂ (fun z ↦ H (D'.centredRows W'.sites Z' (M₁ z)) μ x) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b ↦ H b μ x) (hmap.analyticAt_form _ m₁ μ x) a₁ rfl
    have f₂ (μ x) : AnalyticAt ℂ (fun z ↦ H (D'.centredRows W'.sites Z' (M₂ z)) μ x) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b ↦ H b μ x) (hmap.analyticAt_form _ m₂ μ x) a₂ rfl
    have w₂ (x) : AnalyticAt ℂ (fun z ↦ (w (D'.centredRows W'.sites Z' (M₂ z)) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b ↦ (w b x : Matrix (Fin N) (Fin N) ℂ)) (hmap.analyticAt_gauge _ m₂ x) a₂ rfl
    exact DomainSeq.analyticAt_relativeForm f₂ f₁ w₂ (fun μ x hx ↦ (add_le_add (hsmall m₁ μ hx) (hsmall m₂ μ hx)).trans (by norm_num)) μ x
  · rcases row₁ y hy with ⟨m₁, a₁⟩
    rcases row₂ y hy with ⟨m₂, a₂⟩
    have w₁ : AnalyticAt ℂ (fun z ↦ (w (D'.centredRows W'.sites Z' (M₁ z)) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b ↦ (w b x : Matrix (Fin N) (Fin N) ℂ)) (hmap.analyticAt_gauge _ m₁ x) a₁ rfl
    have w₂ : AnalyticAt ℂ (fun z ↦ (w (D'.centredRows W'.sites Z' (M₂ z)) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := AnalyticAt.comp_of_eq (g := fun b ↦ (w b x : Matrix (Fin N) (Fin N) ℂ)) (hmap.analyticAt_gauge _ m₂ x) a₂ rfl
    simp only [Units.val_mul]
    exact w₁.fun_mul w₂.val_units_inv
  · have hY : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites, ∃ Y : Matrix (Fin N) (Fin N) ℂ, ‖Y‖ ≤ 49284 * κ₀ i b + ε' ∧
        S.complexAverages (U₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (S.complexAverages (U₂ (y * Complex.I))).gauge (D'.cellGauge (g (y * Complex.I))) i b.1 b.2 := by
      intro i hi b hb
      rcases (hl y hy).2 ⟨⟨⟨i, Nat.lt_succ_iff.2 hi⟩, b⟩, hb⟩ with ⟨Y, -, hYn, e⟩
      refine ⟨Y, hYn, e.trans ?_⟩
      rw [ComplexData.gauge_apply_of_le _ _ hi, ← hg, ← hg]
      rfl
    choose! Y hYn hYe using hY
    have hrow' (i) (hi : i ≤ S.k) (b) (hb : b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) :
        ‖Y i b‖ ≤ 1 / 16 ∧ M₁ (y * Complex.I) i b.1 b.2 =
          expU (Complex.I • Y i b) * M₂ (y * Complex.I) i b.1 b.2 := by
      rw [hM₁', hM₂']
      exact ⟨(hYn i hi b hb).trans (by linarith only [hκ₀ i hi b hb, hε'₂]), hYe i hi b hb⟩
    have hpos (x) (_ : x ∈ W'.sites) : 0 ≤ 49285 * κ x := mul_nonneg (by norm_num) (hκ x).le
    have hgrowth (x) (hx : x ∈ W'.sites) (i) (hi : i ≤ S.k)
        (b) (hb : b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) :
        ‖Y i b‖ ≤ 49285 * κ x * Real.exp (δ / 2 *
          D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq x) ((S.cells i hi).centre b.2)) := by
      have h₅ : κ x ≤ κ x * Real.exp (δ / 2 * D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq x)
          ((S.cells i hi).centre b.2)) := le_mul_of_one_le_right (hκ x).le
        (Real.one_le_exp (mul_nonneg (half_pos hδ).le (D'.siteDist_nonneg _ _)))
      linarith only [hYn i hi b hb, hdom x hx i hi b hb, h₅, hε'₁ x]
    constructor
    · specialize hmain (η := 64 * η) (η' := η') (by positivity) hη'
        (by linarith only [h₁, h₂, h₃, hs, mul_nonneg (zero_le_one.trans hA₀) hη', mul_nonneg (zero_le_one.trans hA₀) hη.le])
        (fun i hi ↦ by rw [hone i hi]; exact hη₁ i hi) hη₂
        (V₁ := V₁ (y * Complex.I)) (V₂ := V₂ (y * Complex.I)) (g := g (y * Complex.I))
        (fun i hi ↦ (hV₁ y hy i hi).mono subset_rfl (by linarith only [hη]))
        (fun i hi ↦ (hV₂ y hy i hi).mono subset_rfl (by linarith only [hη])) (gb' hy) (Y := Y)
        (by simp only [hh, hU₁', hU₂', ← hM₁', ← hM₂']; exact hrow')
        (κ := fun x ↦ 49285 * κ x) hpos hgrowth
      simp only [hh, hU₁', hU₂', ← hM₁', ← hM₂', ← mul_assoc] at hmain
      exact hmain
    · have hfive : 5 * S.L ≤ R' * S.L ^ e' := by
        have hpow : S.L ≤ S.L ^ e' := by
          rw [hL] at hM' ⊢
          exact (Nat.le_mul_of_pos_right L K.R₂_pos).trans
            ((Nat.le_mul_of_pos_right _ K.M₁_pos).trans hM')
        exact Nat.mul_le_mul (by omega) hpow
      have hgauge : C₂ * (8 * C₁ * summationC1 L (1 / 2) (δ / 2) * (ε / 9)) ≤ 1 / 4 := by
        have hle : C₂ * (C₁ * (8 * summationC1 L (1 / 2) (δ / 2))) ≤ q := by
          rw [hq]
          exact mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
        linarith only [mul_le_mul_of_nonneg_right hle hε, hc₅, hε]
      specialize hdec (S := S) (D := D') hmT hD' hϱd hM' hR' hM W' hε hεd hV' hZ'' hZ'
        (δ := δ) (C := C₁) (C' := C₂) hδ hC₁ hC₂ (hL ▸ hϱ₃.2) hgauge
        (H := H) (w := w) hmap (V₂ := U₂ (y * Complex.I)) (V := S.complexAverages (U₂ (y * Complex.I)))
        (t := t) (g := g (y * Complex.I)) (ev₂ hy) ht₀.le (by linarith only [ht₁, hε])
        (fun i hi ↦ (mv₂ hy i hi).mono subset_rfl (by linarith only [ht, hη]))
        (fun x ↦ by
          rcases gb' hy x with ⟨X,hX,hXn,e⟩
          exact ⟨X,hX,hXn.trans (by linarith only [ht,h₃,hs]),e⟩)
        (by rw [← hM₂']; exact (row₂ y hy).1)
        (D'.centredRows W'.sites Z' (M₁ (y * Complex.I))) (row₁ y hy).1 hfive
        (fun x ↦ 48 * (49285 * κ x)) (fun x hx ↦ mul_nonneg (by norm_num) (hpos x hx))
        (by
          rw [← hM₂']
          exact DomainSeq.holderRowGrowth (S := S) (D := D') (T := W'.sites) (Z := Z')
            (V₁ := M₂ (y * Complex.I)) (V₂ := M₁ (y * Complex.I)) (δ := δ)
            (t := 6 * t) (κ := fun x ↦ 49285 * κ x) (Y := Y)
            (by linarith only [ht₁,hc₃]) (mr₂ hy) hrow' hpos hgrowth)
      simp only [← hM₂', hL] at hdec
      convert hdec using 1
      · ring
      · funext x
        ring

open Finset

/-- The two configurations on the common support of the chain
(`prop:third-configuration`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_family_thirdConfigDecay [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) (hlarge : 28 ≤ L) :
    ∃ δ C Cm Cd A₀ c ϱ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ Cm ∧ 0 ≤ Cd ∧ 1 ≤ A₀ ∧ 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄, (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → (C'.pi n ℓ.ord_le).IsUnion Y₂ → Y₁ ⊆ Y₂ →
      -- the real centres
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C'.toScales⦄, IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V' ε → ∀ ⦃η η' : ℝ⦄, 0 < η → 0 ≤ η' → A₀ * (η + η') ≤ ε →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C'.complexAverages Z.field₁.toConfig i)) →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C'.complexAverages Z.field₂.toConfig i)) →
      -- the links over the family
      ∀ ⦃A : ℂ → ℓ.ChainArguments N⦄, letI c₁ := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z (A z); letI c₂ := fun z ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A (y * Complex.I)) Y₁) (A (y * Complex.I)).form₁ (c₂ (y * Complex.I)) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C'.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 (A (y * Complex.I)).cutReference (A (y * Complex.I)).config) (A (y * Complex.I)).form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z (A (y * Complex.I))) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), AnalyticAt ℂ (fun z ↦ (C'.complexAverages (c₁ z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), AnalyticAt ℂ (fun z ↦ (C'.complexAverages (c₂ z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), C'.complexAverages (c₁ x) i b.1 b.2 ∈ G.carrier) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), C'.complexAverages (c₂ x) i b.1 b.2 ∈ G.carrier) →
      -- the rows at each member
      ∀ ⦃κ₀ : ∀ i, Fin 4 × Site (C'.cellNum i) → ℝ⦄, (∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), κ₀ i b ≤ 1 / 2 ^ 30) →
      ∀ ⦃ηg : Site C'.size → ℝ⦄, (∀ x, 0 < ηg x) → (∀ x, ηg x ≤ η) → (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ g : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ ηg x ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)),
        ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ C'.complexAverages (c₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (C'.complexAverages (c₂ (y * Complex.I))).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge g) i b.1 b.2) →
      ∀ ⦃κ : Site C'.size → ℝ⦄, (∀ x, 0 < κ x) →
      (∀ x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport), ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)),
        κ₀ i b ≤ κ x * Real.exp (δ * (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).siteDist (SmallFieldBlocks.bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ((C'.cells i hi).centre b.2))) →
      -- the comparison
      ∃ (g : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔡 : ℂ → Form1 N C'.size) (k : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        ((∀ z x, ∃ l ∈ G.lieC, g z x = expU (Complex.I • l)) ∧ (∀ z x, AnalyticAt ℂ (fun z ↦ (g z x : Matrix (Fin N) (Fin N) ℂ)) z) ∧ ∀ (t : ℝ) x, g t x ∈ G.carrier) ∧
        (∀ᶠ t : ℝ in 𝓝 0, (∀ μ x, 𝔡 t μ x ∈ G.lie) ∧ ∀ x, k t x ∈ G.carrier) ∧
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ 64 * ηg x ∧ g (y * Complex.I) x = expU (Complex.I • l)) ∧ (∀ μ x, AnalyticAt ℂ (fun z ↦ 𝔡 z μ x) (y * Complex.I)) ∧ (∀ x, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
          (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).IsCurrentMove hG (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ((c₂ (y * Complex.I)).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge (g (y * Complex.I)))) (fun x ↦ C * κ x) (𝔡 (y * Complex.I)) (k (y * Complex.I)) (c₁ (y * Complex.I))
          ∧ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).HasRelativeDecay G (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))
            ((c₂ (y * Complex.I)).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge (g (y * Complex.I))))
            (𝔡 (y * Complex.I)) (Cm * ε) (fun x ↦ Cd * κ x) := by
  rcases hK.exists_relative_family_decay hS hlarge with
    ⟨δ, C, Cm, Cd, c, A₀, ϱ, hδ, hC, hCm, hCd, hc, hA, hfam⟩
  refine ⟨δ, C, Cm, Cd, A₀, c, ϱ, hδ, hC, hCm, hCd, hA, hc, ?_⟩
  intro eMc hMc hϱ₁ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hY₂ hY Z ε hε hεc hV₁ hZ₁ hV₂ hZ₂ V' hV' η η' hη hη' hAη hη₁ hη₂ A hm₁ hm₂ an₁ an₂ re₁ re₂ κ₀ hκ₀ ηg hηg hηg' hex κ hκ hdom
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ : ∃ W : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Support K.eM₁ h𝔟.eM₁_le K.R₂,
      W.sites = Y₁ ∩ ℓ.linkSupport := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  obtain ⟨W₂, hW₂⟩ : ∃ W : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Support K.eM₁ h𝔟.eM₁_le K.R₂,
      W.sites = Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL hY₂
  obtain ⟨W', hW'⟩ : ∃ W : (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).Support K.eM₁ h𝔟.eM₁_le K.R₂,
      W.sites = Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := h𝔟.exists_support_commonSeqOn h𝒳 hL hY₁.choose_spec
  have hpow : (C'.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (C'.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have hfit (D : DomainSeq C'.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  rw [← hW₁, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₁
  rw [← hW₂, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₂
  rw [← hW₁] at hV₁ hm₁
  rw [← hW₂] at hV₂ hm₂
  rw [← hW'] at hV' hη₁ hη₂ an₁ an₂ re₁ re₂ hκ₀ hex hdom ⊢
  specialize hfam (S := C'.toScales) (D₁ := ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
    (D₂ := h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (D' := h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁)
    C'.two_le_mT (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl hϱ₁ W₁ W₂ W'
    (by rw [hW', hW₁]; exact inter_subset_inter_left inter_subset_right) (by rw [hW', hW₂]; exact inter_subset_inter_right hY) (h𝒳.commonSeqOn_Ω_subset_labelSeqOn _ hL) (h𝒳.commonSeqOn_Ω_subset_outerSeqOn _ hL hY)
    hε hεc hV₁ hZ₁ hV₂ hZ₂ hV' hη hη' hAη hη₁ hη₂ (V₁ := fun z ↦ ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A z) Y₁) (A z).form₁ (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)))
    (V₂ := fun z ↦ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 (A z).cutReference (A z).config) (A z).form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z (A z))) hm₁ hm₂
  rw [hW₁, hW₂] at hfam
  exact hfam (κ := κ) (κ₀ := κ₀) an₁ an₂ re₁ re₂ hκ₀ hηg hηg' hex hκ hdom

omit [NeZero N] [CompactSpace G.carrier] in
/-- Removal of the two transformations in the comparison of
`prop:third-configuration`. The adjoint bound is kept on the entire
common support, including the margin of the reading set. -/
theorem DomainSeq.HasRelativeDecay.outerDecayOfMove {S : Scales} {e R : ℕ}
    {he : e ≤ S.mT} {D : DomainSeq S e he R} {T X : Finset (Site S.size)}
    {V₂ W₂ W c₁ : Config N S.size} {H : Form1 N S.size}
    {k u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {m : ℝ} {κ : Site S.size → ℝ}
    (h : D.HasRelativeDecay G T V₂ H m κ) (hc : IsFormMove G T (S.spacing 0) V₂ H k c₁)
    (hx : X ⊆ T) (hv : EqOnBondsIn T V₂ (W₂.gauge u))
    (hu : ∀ x ∈ T, ∀ Z, ‖Ad (u x)⁻¹ Z‖ ≤ 4 * ‖Z‖)
    (hw : EqOnBondsIn X c₁ (W.gauge fun x ↦ k x * u x)) :
    D.HasOuterDecay G T X W₂ W m κ := by
  refine ⟨V₂, H, u, h, hv, hu, ?_⟩
  intro b hb
  have hb' : b ∈ bondsIn T := bondsIn_mono hx hb
  have eq : (W.gauge fun x ↦ k x * u x) b.1 b.2 =
      (moveC V₂ ((S.spacing 0 : ℂ) • H)).gauge k b.1 b.2 :=
    (hw b hb).symm.trans (hc.eq_gauge_moveC b hb')
  simp only [Config.gauge, moveC, Pi.smul_apply, hv b hb'] at eq
  simp only [expMul, AdF1, ← Ad_smul, ← expU_conj, inv_inv]
  apply mul_left_cancel (a := k b.2 * u b.2)
  apply mul_right_cancel (b := (k (b.2 + unit _ b.1) * u (b.2 + unit _ b.1))⁻¹)
  rw [eq]
  simp only [mul_smul]
  group

/-- The excess and its comparison in the same gauge at every member
of the segment (`prop:chain-excess`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_family_thirdExcessDecay [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) (hlarge : 28 ≤ L) :
    ∃ δ C Cm Cd A₀ c ϱ ρ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ Cm ∧ 0 ≤ Cd ∧ 1 ≤ A₀ ∧ 0 < c ∧ 0 < ρ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄, (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → (C'.cells n ℓ.ord_le).IsUnion Y₁ → (∀ X ∈ 𝒳, ((C'.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C'.pi n ℓ.ord_le).unionSites X ⊆ Y₁) → (C'.pi n ℓ.ord_le).IsUnion Y₂ → Y₁ ⊆ Y₂ →
      -- the real centres
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 < ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C'.toScales⦄, IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V' ε → ∀ ⦃η η' : ℝ⦄, 0 < η → 0 ≤ η' → A₀ * (η + η') ≤ ε → 2048 * η ≤ 1 →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C'.complexAverages Z.field₁.toConfig i)) →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C'.complexAverages Z.field₂.toConfig i)) →
      -- the links over the family
      ∀ ⦃A : ℂ → ℓ.ChainArguments N⦄, letI c₁ := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z (A z); letI c₂ := fun z ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A (y * Complex.I)) Y₁) (A (y * Complex.I)).form₁ (c₂ (y * Complex.I)) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C'.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 (A (y * Complex.I)).cutReference (A (y * Complex.I)).config) (A (y * Complex.I)).form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z (A (y * Complex.I))) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi → AnalyticAt ℂ (fun z ↦ (Z.pairLabelData P 𝒳 (A z) Y₁ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi → Z.pairLabelData P 𝒳 (A x) Y₁ i b.1 b.2 ∈ G.carrier) →
      ∀ ⦃U₀ : GField G C'.size⦄ ⦃B : ℂ → Form1 N C'.size⦄ ⦃k₂ : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄, ℓ.toDomainSeq.IsFamilyMoveOn G ρ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) U₀ B (fun z ↦ (A z).form₁) k₂ c₂ →
      -- the rows at each member
      ∀ ⦃κ₀ : ∀ i, Fin 4 × Site (C'.cellNum i) → ℝ⦄, (∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), κ₀ i b ≤ 1 / 2 ^ 30) →
      ∀ ⦃ηg : Site C'.size → ℝ⦄, (∀ x, 0 < ηg x) → (∀ x, ηg x ≤ η) → (∀ x, ηg (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ≤ ηg x) → (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ g : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ ηg x ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)),
        ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ C'.complexAverages (c₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (C'.complexAverages (c₂ (y * Complex.I))).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge g) i b.1 b.2) →
      ∀ ⦃κ : Site C'.size → ℝ⦄, (∀ x, 0 < κ x) →
      (∀ x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport), ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)),
        κ₀ i b ≤ κ x * Real.exp (δ * (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).siteDist (SmallFieldBlocks.bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ((C'.cells i hi).centre b.2))) →
      -- the second link as a collar flow over the base, near a set `X`
      ∀ ⦃e' R' e'' R'' : ℕ⦄ [NeZero R'] ⦃he' : e' ≤ C'.mT⦄ ⦃he'' : e'' ≤ C'.mT⦄ ⦃𝔖 : LocalisedSetting (S := C'.toScales) he'' R'' he' R'⦄ ⦃ν : FlowNumbers⦄ ⦃Cfl cg t₀ τ₀ β : ℝ⦄ ⦃Cβ : ℝ → ℝ⦄ ⦃V : SupportField G 𝔖.X⦄ ⦃Zr : MinimiserCentre G C'.toScales⦄ ⦃σ ϱd s : Site C'.size → ℝ⦄ ⦃X : Finset (Site C'.size)⦄,
      C'.L ≤ R'' * C'.L ^ e'' → 0 ≤ t₀ → V ∈ regularFields 𝔖.D 𝔖.X hG t₀ → 0 ≤ ν.rate → 0 ≤ Cfl → 0 ≤ Cβ β → 0 < β → β ≤ ν.βd → β ≤ 1 → (∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) →
      (∀ x ∈ X, ∀ x', d1 x x' ≤ C'.L ^ 𝔖.D.toDomSeq.sc x → x' ∈ 𝔖.Y) → (∀ x ∈ X, (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x) → (∀ x ∈ X, 512 * (C'.L : ℝ) ^ 2 * Real.sqrt N * (t₀ + τ₀ + (Cfl + Cβ β) * σ x) ≤ 1) → (∀ x ∈ X, (Cfl + Cβ β) * σ x ≤ 1 / 8192) → τ₀ ≤ 1 / 4096 →
      (∀ x ∈ X, 4 * (C * κ x) ≤ 1 / 8192) → (∀ x ∈ X, ϱd x ≤ 1 / 8192) → (∀ x ∈ X, C * κ x ≤ s x) → (∀ b ∈ innerBondsIn X, ∀ μ ≠ b.1, C * κ (b.2 - unit _ μ) ≤ s b.2) →
      ∀ ⦃I : ℂ → FlowArgument N C'.toScales⦄ ⦃𝔶 𝔄 : ℂ → Form1 N C'.size⦄ ⦃gf : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄,
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Zr t₀ τ₀ (I (v * Complex.I)) (𝔶 (v * Complex.I)) (gf (v * Complex.I))) → (∀ v ∈ Set.Icc (-1 : ℝ) 1, IsBaseRep 𝔖 hG ν.βd τ₀ (V.extend 1).toConfig (I (v * Complex.I)).form (I (v * Complex.I)).config) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (c₂ (v * Complex.I)) ((expMul (C'.spacing 0 : ℂ) (𝔶 (v * Complex.I)) (I (v * Complex.I)).config).gauge (k₂ (v * Complex.I)))) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn X, 𝔄 (v * Complex.I) b.1 b.2 ∈ G.lieC) ∧ ∀ x ∈ X, unitNorm (V.extend 1).toConfig (𝔄 (v * Complex.I)) ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).spacingAt x) x ≤ ϱd x) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, ∀ x' ∈ 𝔖.Y, d1 x' x ≤ C'.L ^ 𝔖.D.toDomSeq.sc x → 𝔖.linkSource ν.rate β (V.extend 1).toConfig (I (v * Complex.I)).move (I (v * Complex.I)).exponent x' ≤ σ x) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ ((I z).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (v * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔶 z b.1 b.2) (v * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔄 z b.1 b.2) (v * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, (I x).config b.1 b.2 ∈ G.carrier ∧ 𝔶 x b.1 b.2 ∈ G.lie ∧ 𝔄 x b.1 b.2 ∈ G.lie) ∧ ∀ x' ∈ X, k₂ x x' ∈ G.carrier) →
      -- the excess
      ∃ (𝔡 : ℂ → Form1 N C'.size) (F : ℂ → SecondEntryForms N C'.size) (w : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        (∀ v ∈ Set.Icc (-1 : ℝ) 1, (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).IsExcessOn hG X β (V.extend 1).toConfig (expMul (C'.spacing 0 : ℂ) (𝔄 (v * Complex.I)) (I (v * Complex.I)).config) (I (v * Complex.I)).config
          (fun x ↦ 8 * (4 * (C * κ x) + (Cfl + Cβ β) * σ x + ϱd x) + 5125 * N * ((Cfl + Cβ β) * σ x) + 2 * 4 * s x) (𝔡 (v * Complex.I)) (F (v * Complex.I)) ∧
          EqOnBondsIn X (c₁ (v * Complex.I)) ((expMul (C'.spacing 0 : ℂ) (𝔡 (v * Complex.I)) (expMul (C'.spacing 0 : ℂ) (𝔄 (v * Complex.I)) (I (v * Complex.I)).config)).gauge (w (v * Complex.I))) ∧
          (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).HasOuterDecay G (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) X
            (expMul (C'.spacing 0 : ℂ) (𝔶 (v * Complex.I)) (I (v * Complex.I)).config)
            (expMul (C'.spacing 0 : ℂ) (𝔡 (v * Complex.I)) (expMul (C'.spacing 0 : ℂ) (𝔄 (v * Complex.I)) (I (v * Complex.I)).config))
            (Cm * ε) (fun x ↦ Cd * κ x) ∧
          ∀ x ∈ X, ∃ p ∈ G.complexified, ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (C * κ x) + 128 * ηg x ∧ w (v * Complex.I) x = p * k₂ (v * Complex.I) x) ∧
        (∀ v ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ 𝔡 z b.1 b.2) (v * Complex.I)) ∧ SecondEntryForms.IsAnalyticOn X F (v * Complex.I) ∧ ∀ x ∈ X, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (v * Complex.I)) ∧
        ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, 𝔡 x b.1 b.2 ∈ G.lie) ∧ (F x).IsRealOn G X ∧ ∀ x' ∈ X, w x x' ∈ G.carrier := by
  rcases hK.exists_family_thirdConfigDecay hS hlarge with ⟨δ, C, Cm, Cd, A₀, c₁, ϱ₁, hδ, hC, hCm, hCd, hA, hc₁, hout⟩
  rcases hK.exists_analytic_thirdConfig hS with ⟨c₂, ϱ₂, C₂, ρ, hc₂, hC₂, hρ, hlink⟩
  refine ⟨δ, C, Cm, Cd, max A₀ 18, min c₁ c₂, max ϱ₁ ϱ₂, ρ, hδ, hC, hCm, hCd, hA.trans (le_max_left _ _), lt_min hc₁ hc₂, hρ, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hY₁c hsat hY₂ hY Z ε hε hεc hV₁ hZ₁ hV₂ hZ₂ V' hV' η η' hη hη' hAη hη32 hη₁ hη₂ A hm₁ hm₂ hDa hDr U₀ B k₂ hfam κ₀ hκ₀ ηg hηg hηg' hηb hex κ hκ hdom e' R' e'' R'' _ he' he'' 𝔖 ν Cfl cg t₀ τ₀ β Cβ V Zr σ ϱd s X
    hRM ht₀ hV hrate hCfl hCβ hβ hβd hβ₁ hXT hX hD hσs hσm hτ₀ hκX hϱd hκs hκs' I 𝔶 𝔄 gf hfl hbase hc₂eq h𝔄 hσ han hre
  have hsum : 0 ≤ η + η' := by linarith only [hη, hη']
  have hA₀ : A₀ * (η + η') ≤ ε := (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum).trans hAη
  have h18 : 18 * η ≤ ε := by linarith only [(mul_le_mul_of_nonneg_right (le_max_right A₀ 18) hsum).trans hAη, hη']
  -- the averages of the two configurations, and the comparison
  rcases hlink (eMc := eMc) (C' := C') (𝔫 := 𝔫) (n := n) (ℓ := ℓ) (P := P) (𝒳 := 𝒳)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (ε := ε) (η := η) (A := A) (U₀ := U₀) (B := B) (k := k₂) hMc ((le_max_right _ _).trans hϱ) hL h𝔫 h𝒳 hY₁ hY₁c hsat hε (hεc.trans (min_le_right _ _)) hV₁ hZ₁ hη.le h18 hm₁ hDa hDr hfam with ⟨⟨an₁, an₂, re₁, re₂⟩, -, -⟩
  rcases hout (eMc := eMc) (C' := C') (𝔫 := 𝔫) (n := n) (ℓ := ℓ) (P := P) (𝒳 := 𝒳)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (ε := ε) (η := η) (A := A) (η' := η') (V' := V') (κ₀ := κ₀) (κ := κ) hMc ((le_max_left _ _).trans hϱ) hL h𝔫 h𝒳 hY₁ hY₂ hY hε.le (hεc.trans (min_le_left _ _)) hV₁ hZ₁ hV₂ hZ₂ hV' hη hη' hA₀ hη₁ hη₂ hm₁ hm₂ an₁ an₂ re₁ re₂ hκ₀ hηg hηg' hex hκ hdom with ⟨g, H, k, ⟨-, hga, hgr⟩, hHr, hcmp⟩
  have hGc : G.carrier ≤ G.complexified := carrier_le_complexified G G.isClosed_mats (isConnected_iff_connectedSpace.2 inferInstance)
  have hXT' : X ⊆ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := fun x hx ↦ (mem_bondsIn.1 (hXT x hx 0)).1
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ z x, u z x = (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge (g z) x * k₂ z x := ⟨_, fun _ _ ↦ rfl⟩
  have hua (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) (x) (hx : x ∈ X) : AnalyticAt ℂ (fun z ↦ (u z x : Matrix (Fin N) (Fin N) ℂ)) (v * Complex.I) := by
    simp only [hu, Units.val_mul]
    exact (hga _ _).fun_mul (hfam.analyticAt_gauge v hv x (hXT' hx))
  have hk₂ (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) (x) (hx : x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) : k₂ (v * Complex.I) x ∈ G.complexified ⊔ G.carrier ∧ ∀ Y, ‖Ad (k₂ (v * Complex.I) x)⁻¹ Y‖ ≤ 2 * ‖Y‖ := by
    have hx' : x ∈ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ∩ ℓ.toDomainSeq.Ω 0 := Finset.mem_inter.2 ⟨hx, by rw [ℓ.toDomainSeq.Ω_zero]; exact Finset.mem_univ _⟩
    exact ⟨((hfam.isComplexMoveOn v hv).self_of_nhds 0 (Nat.zero_le _)).gauge_mem x hx',
      fun Y ↦ (((hfam.isComplexMoveOn v hv).self_of_nhds 0 (Nat.zero_le _)).gauge_le x hx' Y).2⟩
  have hreal : ∀ᶠ x : ℝ in 𝓝 0, ∀ x' ∈ X, u x x' ∈ G.carrier := hre.mono fun x h x' hx' ↦ by
    rw [hu]
    exact mul_mem (hgr _ _) (h.2 x' hx')
  -- the second configuration after the transformation
  have hV₂ (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) : EqOnBondsIn (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ((h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A (v * Complex.I))).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge (g (v * Complex.I))))
      ((expMul (C'.spacing 0 : ℂ) (𝔶 (v * Complex.I)) (I (v * Complex.I)).config).gauge (u (v * Complex.I))) := by
    intro b hb
    specialize hc₂eq v hv b hb
    beta_reduce at hc₂eq
    simp only [Config.gauge, hc₂eq, hu]
    group
  have hustab (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) : (∀ x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport), u (v * Complex.I) x ∈ G.lieCStabilizer) ∧ ∀ x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport), ∀ Y, ‖Ad (u (v * Complex.I) x)⁻¹ Y‖ ≤ 4 * ‖Y‖ := by
    refine ⟨fun x hx ↦ ?_, fun x hx Y ↦ ?_⟩
    · rw [hu]
      rcases (hcmp v hv).1 (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) with ⟨l, hl, -, e⟩
      refine mul_mem ?_ (sup_le (G.complexified_le_lieCStabilizer hG) G.carrier_le_lieCStabilizer (hk₂ v hv x hx).1)
      change g (v * Complex.I) (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ∈ _
      rw [e]
      exact G.complexified_le_lieCStabilizer hG (expU_mem_complexified hG hl)
    · rcases (hcmp v hv).1 (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) with ⟨l, -, hl, e⟩
      have h₄ : u (v * Complex.I) x = expU (Complex.I • l) * k₂ (v * Complex.I) x := by
        rw [hu, ← e]
        rfl
      rw [h₄, mul_inv_rev, Ad_mul, ← expU_I_smul_neg]
      have h₅ : ‖Ad (expU (Complex.I • -l)) Y‖ ≤ 2 * ‖Y‖ := norm_Ad_expU_I_le (X := -l) (by rw [norm_neg]; linarith only [hl, hηg' (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x), hη32]) Y
      exact ((hk₂ v hv x hx).2 _).trans (by linarith only [h₅])
  have hreal' : ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, (I x).config b.1 b.2 ∈ G.carrier ∧ 𝔶 x b.1 b.2 ∈ G.lie ∧ H x b.1 b.2 ∈ G.lie ∧ 𝔄 x b.1 b.2 ∈ G.lie) ∧ ∀ x' ∈ X, u x x' ∈ G.carrier := by
    filter_upwards [hre, hreal, hHr] with x e₁ e₂ e₃
    exact ⟨fun b hb ↦ ⟨(e₁.1 b hb).1, (e₁.1 b hb).2.1, e₃.1 _ _, (e₁.1 b hb).2.2⟩, e₂⟩
  -- the factor of the transformation before `k₂`
  have hηb' (x : Site C'.size) : 2048 * ηg x ≤ 1 := (mul_le_mul_of_nonneg_left (hηg' x) (by norm_num)).trans hη32
  have hp (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) (x) (hx : x ∈ X) : ∃ p ∈ G.complexified, ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (C * κ x) + 128 * ηg x ∧ k (v * Complex.I) x * u (v * Complex.I) x = p * k₂ (v * Complex.I) x := by
    rcases (hcmp v hv).1 (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) with ⟨l, hl, hl₁, e⟩
    have h₁ : ‖(k (v * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * κ x :=
      (le_add_of_nonneg_left (mul_nonneg (C'.spacing_pos _).le (norm_nonneg _))).trans ((hcmp v hv).2.2.2.1.size_le x (hXT' hx))
    have h₂ : ‖(expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 128 * ηg x := (norm_expU_I_smul_sub_one_le_two_mul (by linarith only [hl₁, hηb x, hηb' x])).trans (by linarith only [hl₁, hηb x])
    have h₃ : ‖(expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 := by
      have h₄ : ‖(expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ‖(expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ := by simpa only [sub_add_cancel] using norm_add_le ((expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1) 1
      rw [norm_one] at h₄
      linarith only [h₂, h₄, hηb' x]
    refine ⟨k (v * Complex.I) x * expU (Complex.I • l), mul_mem ((hcmp v hv).2.2.2.1.gauge_mem_complexified x) (expU_mem_complexified hG hl), ?_, ?_⟩
    · have e₁ : ((k (v * Complex.I) x * expU (Complex.I • l) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 = ((k (v * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1) * (expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) + ((expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
        rw [Units.val_mul, sub_mul, one_mul]
        abel
      rw [e₁]
      have h₅ : ‖((k (v * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1) *
          (expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * κ x * 2 := (norm_mul_le ((k (v * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1) (expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ)).trans (mul_le_mul h₁ h₃ (norm_nonneg _) ((norm_nonneg _).trans h₁))
      exact (norm_add_le _ _).trans (by linarith only [h₅, h₂])
    · rw [hu, ← e, mul_assoc]
      rfl
  rcases DomainSeq.exists_family_isExcessOn
    (S := C'.toScales) (hG := hG) (𝔖 := 𝔖) (ν := ν) (Cfl := Cfl) (cg := cg) (Cβ := Cβ)
    (β := β) (V := V) (Z := Zr) (σ := σ) (t₀ := t₀) (τ₀ := τ₀) (I := I) (y := 𝔶) (𝔄 := 𝔄) (g := gf)
    (D := h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (X := X) (T := Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (r := ϱd) (t := fun x ↦ C * κ x) (s := s) (M := 4) (u := u) (k := k) (H := H) (V₂ := fun z ↦ (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge (g z)))
    (c₁ := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z (A z))
    hGc hRM ht₀ hV hrate hCfl hCβ hβ hβd hβ₁ hXT hX hD (by norm_num) hσs hσm hτ₀ hκX hϱd (fun x hx ↦ by linarith only [hκX x hx]) hκs hκs' (fun v hv ↦ (hcmp v hv).2.2.2.1) hfl hbase hV₂ (fun v hv ↦ ⟨(hustab v hv).1, fun x hx ↦ (hustab v hv).2 x (hXT' hx)⟩) h𝔄 hσ (fun v hv b hb ↦ (han v hv b hb).1)
    (fun v hv b hb ↦ (han v hv b hb).2.1) (fun v hv b _ ↦ (hcmp v hv).2.1 b.1 b.2) (fun v hv b hb ↦ (han v hv b hb).2.2) hua hreal' with ⟨𝔡, F, h₁, h₂, h₃⟩
  · refine ⟨𝔡, F, fun z x ↦ k z x * u z x, fun v hv ↦ ⟨(h₁ v hv).1, (h₁ v hv).2,
      (hcmp v hv).2.2.2.2.outerDecayOfMove (X := X) (u := u (v * Complex.I))
        (hcmp v hv).2.2.2.1.toIsFormMove hXT' (hV₂ v hv) (hustab v hv).2 (h₁ v hv).2, hp v hv⟩, fun v hv ↦ ⟨(h₂ v hv).1, (h₂ v hv).2, fun x hx ↦ ?_⟩, ?_⟩
    · simp only [Units.val_mul]
      exact ((hcmp v hv).2.2.1 x).fun_mul (hua v hv x hx)
    · filter_upwards [h₃, hreal, hHr] with x e₁ e₂ e₃
      exact ⟨e₁.1, e₁.2, fun x' hx' ↦ mul_mem (e₃.2 x') (e₂ x' hx')⟩

end CoreLean.WilsonLoop

end
