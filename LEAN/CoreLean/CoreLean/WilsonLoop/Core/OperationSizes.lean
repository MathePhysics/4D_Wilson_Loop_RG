module

public import CoreLean.WilsonLoop.Core.MinimiserJoint
public import CoreLean.WilsonLoop.Core.OperationFamily
public import CoreLean.WilsonLoop.Core.SmallSystems
public import CoreLean.WilsonLoop.Core.StepArgNums

/-!
# The sizes of the numbers of an operation

Core, `eq:layer-condition`, `lem:third-exists`: the numbers of an operation with small couplings.

* `OperationFamily.atStage`, `ForSmallOperations.atStages`: the same points at another stage and at other parameters.
* `forSmall_constants`, `OperationFamily.minimiserSetting`: the block size `M_c` is large, and the numbers of the chain are those of the minimiser.
* `forSmall_sizes`: the threshold `ε_n` and the radii are positive and below any number which depends on the constants chosen before the couplings.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- The same numbers of the minimiser have the same products and radii. -/
theorem MinimiserConstants.IsSame.numbers {r r' : ℝ} {L L' : ℕ} {K' : MinimiserConstants G r' L'} {K : MinimiserConstants G r L} (h : K'.IsSame K) : L' * K'.R₂ * K'.M₁ = L * K.R₂ * K.M₁ ∧ K'.a₁v = K.a₁v := by
  cases h
  exact ⟨rfl, rfl⟩

/-- **The third link at the numbers of the minimiser** (Core, `thm:minimiser`, `def:chain-pair`(ii)): the sequence of the label localised to `Y₁` fits the numbers, `Y₁ ∩ W'` is a support, and regular data and their centre are so at these numbers. -/
theorem HistoryTests.MinimiserSetting.thirdLink_setting {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C' : CubeSystem} {𝔫 : StageNumbers C' G}
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C' n} {P : OperationParams} {𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)} {Y₁ : Finset (Site C'.size)} (hY₁ : ∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) {Z : ℓ.ChainCentre G} {ε : ℝ}
    (hV : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε)
    (hZ : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z)) :
    K.Fits (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) ∧ (∃ (heM₁ : K.eM₁ ≤ C'.mT + C'.k) (V : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Support K.eM₁ heM₁ K.R₂), V.sites = Y₁ ∩ ℓ.linkSupport) ∧
      IsRegularData hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε ∧
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt hr hG (Y₁ ∩ ℓ.linkSupport) K.a₀v K.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W, hW⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ
  exact ⟨h𝔫.fits le_rfl (by norm_num) _, ⟨h𝔟.eM₁_le, W, hW⟩, hV, hZ⟩

namespace OperationFamily

/-- The same points at another stage and at other parameters. -/
def atStage (S : OperationFamily G K T f c ϖ a C n) (D : S.t.1.label.ChainDomains) (hD : D ∈ S.𝒟) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) :
    OperationFamily G K T f c ϖ a C n := { S with D := D, hD := hD, s := s, hs_mem := hs }

/-- A property for small couplings holds at all stages and all parameters of the polydisc. -/
theorem _root_.CoreLean.WilsonLoop.ForSmallOperations.atStages {B : OperationBase G} {P : ∀ {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}, OperationFamily G K T f c ϖ a C n → Prop}
    (h : ForSmallOperations B P) : ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦
      ∀ D (hD : D ∈ S.𝒟), ∀ s (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)), P (S.atStage D hD s hs) := by
  obtain ⟨m₀, ε₀, b₀, hε₀, hb₀, H⟩ := h
  refine ⟨m₀, ε₀, b₀, hε₀, hb₀, fun K hm hε hb ↦ ?_⟩
  obtain ⟨f₀, c₀, ϑ₀, hf₀, hc₀, hϑ₀, H⟩ := H K hm hε hb
  exact ⟨f₀, c₀, ϑ₀, hf₀, hc₀, hϑ₀, fun T f c ϖ hf hc hc' hϖ h₁ h₂ h₃ ↦ (H T f c ϖ hf hc hc' hϖ h₁ h₂ h₃).mono fun _ _ H n S ht hτ ha D hD s hs ↦ H n (S.atStage D hD s hs) ht hτ ha⟩

/-- The conditions on the block size `M_c` and on the number `ε` of the bases. -/
theorem forSmall_constants (B : OperationBase G) (ϱ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) : ForSmallOperations B fun {K _ _ _ _ _ _ _} _ ↦ B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc ∧ ϱ ≤ (B.L : ℝ) ^ K.eMc ∧ K.nb.ε ≤ c₀ := by
  have hL : 28 ≤ B.L := B.hL
  have hL₁ : (1 : ℝ) < B.L := by exact_mod_cast (by omega : 1 < B.L)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ϱ hL₁
  refine ⟨max m (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1), c₀, fun _ ↦ 1, hc₀, fun _ ↦ one_pos, fun K hK hε _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ _ _ _ _ _ _ _ ↦ ⟨1 / 2, by norm_num, by norm_num, fun γ hγ _ {a C} _ n S _ _ _ ↦ ⟨?_, ?_, hε⟩⟩⟩⟩
  · have h := B.Kₘ.R₂_mul_M₁_le_pow (eMc := B.Kₘ.eM₁ + B.Kₘ.R₂) le_rfl
    calc B.L * B.Kₘ.R₂ * B.Kₘ.M₁ = B.L * (B.Kₘ.R₂ * B.Kₘ.M₁) := mul_assoc _ _ _
      _ ≤ B.L * B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂) := Nat.mul_le_mul_left _ h
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := (pow_succ' _ _).symm
      _ ≤ B.L ^ K.eMc := Nat.pow_le_pow_right (by omega) ((le_max_right _ _).trans hK)
  · exact hm.le.trans (pow_le_pow_right₀ hL₁.le ((le_max_left _ _).trans hK))

/-- The numbers of the chain are those of the minimiser. -/
theorem minimiserSetting (S : OperationFamily G K T f c ϖ a C n) (h : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc) : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := by
  have hu : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  exact { hu with isMinimalOrbit := B.hKₘ, R₂_mul_M₁_le := by rw [S.hCL]; exact (Nat.le_mul_of_pos_left _ (show 0 < B.L from (by norm_num : 0 < 28).trans_le B.hL)).trans (by rw [← mul_assoc]; exact h), eMc_le_eM₂ := S.heMc }

/-- The same with the numbers of the density. -/
theorem frameSetting (S : OperationFamily G K T f c ϖ a C n) (h : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc) :
    S.A.𝔫.MinimiserSetting S.Φ.c.minimiser S.Φ.c.hr S.Φ.c.hG S.Φ.c.eMc ∧ C.L * S.Φ.c.minimiser.R₂ * S.Φ.c.minimiser.M₁ ≤ C.L ^ S.Φ.c.eMc := by
  have hM : C.L * S.Φ.c.minimiser.R₂ * S.Φ.c.minimiser.M₁ ≤ C.L ^ S.Φ.c.eMc := by
    rw [S.hmin.isSame.numbers.1, S.hmin.eMc_eq, S.hCL]
    exact h
  have hu : S.A.𝔫.UsesMinimiserConstants S.Φ.c.minimiser S.Φ.c.hr S.Φ.c.hG S.Φ.c.eMc := by
    rw [S.h𝔫]
    exact ⟨rfl, S.Φ.c.heMc, rfl⟩
  exact ⟨{ hu with isMinimalOrbit := S.hmin.isMinimalOrbit B.hKₘ, R₂_mul_M₁_le := (Nat.le_mul_of_pos_left _ C.L_pos).trans (by rw [← mul_assoc]; exact hM), eMc_le_eM₂ := by rw [S.hmin.eMc_eq]; exact S.heMc }, hM⟩

end OperationFamily

/-- **The number of the third field is small** (Core, `eq:a-star`): it is below any number which is chosen before the couplings. -/
theorem forSmall_thirdNumber (B : OperationBase G) {δ : OperationConstants G B → ℝ} (hδ : ∀ K, 0 < δ K) : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ S.t₁ ≤ δ K := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, δ K, le_rfl, one_pos, hδ K, fun T f c ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  exact (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C _ n S ht _ _ ↦ ht

/-- **The threshold and the radii are positive and small.** -/
theorem forSmall_sizes (B : OperationBase G) {δ : OperationConstants G B → ℝ} (hδ : ∀ K, 0 < δ K) : ForSmallOperations B fun {K _ _ _ _ a _ n} S ↦
    0 < S.Φ.ρ.β ∧ a.ε n ≤ δ K ∧ ∀ i ≤ n, (0 < S.Φ.ρ.ρ₀ i ∧ S.Φ.ρ.ρ₀ i ≤ δ K) ∧ 0 < S.Φ.ρ.ρ₁ i ∧ S.Φ.ρ.ρ₁ i ≤ δ K := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hf₀ : 0 < f := one_pos.trans_le hf
  refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ (hδ K) 0).mono fun a C h n S _ _ _ ↦ ⟨by rw [S.hρ]; norm_num [StepNumbers.radii], (h.2.1 n S.t.1.label.ord_le).2.1, fun i _ ↦ ?_⟩
  obtain ⟨-, -, -, -, p₀, p₁⟩ := h.1 (min i C.k) (min_le_right _ _)
  obtain ⟨-, -, -, l₀, l₁⟩ := h.2.1 (min i C.k) (min_le_right _ _)
  rw [S.hρ]
  exact ⟨⟨div_pos p₀ hf₀, (div_le_self p₀.le hf).trans l₀⟩, div_pos p₁ hf₀, (div_le_self p₁.le hf).trans l₁⟩

end CoreLean.WilsonLoop

end
