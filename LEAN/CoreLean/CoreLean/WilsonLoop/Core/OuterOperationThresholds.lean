module

public import CoreLean.WilsonLoop.Core.HolderDecayInterior
public import CoreLean.WilsonLoop.Core.OperationLinkData
public import CoreLean.WilsonLoop.Core.OperationSizes
public import CoreLean.WilsonLoop.Core.OuterFamilyBase
public import CoreLean.WilsonLoop.Core.SmallSystems

/-!
# The numbers of the outer family of an operation

Core, `eq:layer-condition`, `def:admissible`, `prop:membership-operation`.

* `forSmall_outerNumbers`: the conditions on the numbers of the outer family.
-/

@[expose] public section

open Finset Metric Function Filter

noncomputable section

namespace CoreLean.WilsonLoop

open OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The common radius of `lem:frame-base` is at most a multiple of the bound of the data. -/
theorem outerBaseRadius_le {L : ℕ} {q s Cfl cg Kg : ℝ} (hq : 0 ≤ q) (hqs : q ≤ s) (hcg : 0 ≤ cg) (hKg : 0 ≤ Kg) :
    outerBaseRadius L q s Cfl cg Kg ≤ s * (2 + L + 4 * (L * |Cfl| + L) + 4 * cg + 2 * Kg) := by
  have hs : 0 ≤ s := hq.trans hqs
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h₁ : (L : ℝ) * q ≤ L * s := mul_le_mul_of_nonneg_left hqs hL
  have h₂ : (L : ℝ) * (Cfl * s) ≤ L * (|Cfl| * s) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hs) hL
  have h₃ : Kg * q ≤ Kg * s := mul_le_mul_of_nonneg_left hqs hKg
  have k₁ : 0 ≤ (L : ℝ) * s := mul_nonneg hL hs
  have k₂ : 0 ≤ (L : ℝ) * (|Cfl| * s) := mul_nonneg hL (mul_nonneg (abs_nonneg _) hs)
  have k₃ : 0 ≤ cg * s := mul_nonneg hcg hs
  have k₄ : 0 ≤ Kg * s := mul_nonneg hKg hs
  have e : s * (2 + L + 4 * (L * |Cfl| + L) + 4 * cg + 2 * Kg) = 2 * s + L * s + 4 * (L * (|Cfl| * s)) + 4 * (L * s) + 4 * (cg * s) + 2 * (Kg * s) := by ring
  rw [e, outerBaseRadius]
  refine max_le (max_le (by linarith only [h₁, k₁, k₂, k₃, k₄, hs]) (by linarith only [k₁, k₂, k₃, k₄, hs])) ?_
  have h₄ : max (2 * (L * (Cfl * s) + L * q)) (2 * (cg * s) + Kg * q) ≤ 2 * (L * (|Cfl| * s)) + 2 * (L * s) + 2 * (cg * s) + Kg * s :=
    max_le (by linarith only [h₁, h₂, k₃, k₄]) (by linarith only [h₃, k₁, k₂])
  linarith only [h₄, k₁]

/-- **The numbers of the outer family.** The number `ϑ` bounds the moves of the data, and `ε` is that of the bases. -/
theorem forSmall_outerNumbers (B : OperationBase G) (Q : OuterConstants) : ∃ ϑ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦
    let q₀ := outerArgumentRadius S.outerRadii.θ S.outerRadii.β S.n S.outerRadii.ρ₁
    let t := outerBaseRadius B.L q₀ (ϑ K) K.m.Cfl K.m.cg Q.Kg
    B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc ∧ Q.ϱ ≤ (B.L : ℝ) ^ K.eMc ∧ 4 * C.L ≤ 27 * C.L ^ S.A.𝔫.toBoundaryParams.eMc ∧ K.nb.ε ≤ Q.c ∧ Q.A₀ * (ϑ K + ϑ K) ≤ K.nb.ε ∧ 2048 * ϑ K ≤ 1 ∧ ϑ K ≤ Q.c ∧ t ≤ Q.c ∧
      Q.Am * (136 + 1539 * Q.Bm) * t ≤ K.nb.ε ∧ K.m.cg * ϑ K ≤ 1 ∧ K.m.C₂₈ * S.ς ≤ ϑ K ∧ 8 * holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Q.Cm * K.nb.ε) < 1 / 256 ∧
      q₀ ≤ flowGaugeRadius B.hr B.hG B.L ∧ Q.Kg * q₀ ≤ 1 ∧ 0 ≤ S.t₀ ∧ S.t₀ ≤ flowGaugeRadius B.hr B.hG B.L ∧ S.τ₀ ≤ 1 / 4096 ∧ (C.L : ℝ) ^ 2 * S.τ₀ ≤ 1 / 2048 ∧ S.small 1 ≤ ϑ K ∧ 1 ≤ C.eM ∧ 0 < S.small 1 := by
  obtain ⟨-, hC₀, hCm, -, hA₀, hc, -, hAm, hBm, hKg⟩ := Q.pos
  have hL : (28 : ℝ) ≤ B.L := by exact_mod_cast B.hL
  have hfG : 0 < flowGaugeRadius B.hr B.hG B.L := by
    obtain ⟨-, h, -⟩ := (LocalisedSetting.exists_flowGauge B.hr B.hG B.L).choose_spec
    exact h
  -- the bound of the number `ε` of the bases
  have hβ : 0 < (1 + B.βd) / 2 ∧ (1 + B.βd) / 2 < 1 := ⟨by linarith only [B.hβd.1], by linarith only [B.hβd.2]⟩
  obtain ⟨Λ₂, hΛ₂⟩ : ∃ Λ₂ : ℝ, Λ₂ = (InteriorSchauder.CI ((1 + B.βd) / 2) + 2 * B.L) * ((B.L : ℝ) ^ 3 * Q.Cm) := ⟨_, rfl⟩
  have hΛ₂₀ : 0 ≤ Λ₂ := by
    have h := InteriorSchauder.CI_nonneg hβ.1 hβ.2
    rw [hΛ₂]
    positivity
  have hε₂ : 0 < min Q.c (1 / (4096 * (Λ₂ + 1))) := lt_min hc (by positivity)
  -- the bound of the data
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : OperationConstants G B → ℝ, ∀ K, Λ K = 2 + B.L + 4 * (B.L * |K.m.Cfl| + B.L) + 4 * K.m.cg + 2 * Q.Kg := ⟨_, fun _ ↦ rfl⟩
  have hΛ₀ (K : OperationConstants G B) : 0 < Λ K := by
    have h := K.hm.1
    rw [hΛ]
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Q.Am * (136 + 1539 * Q.Bm) := ⟨_, rfl⟩
  have hE₀ : 0 < E := by rw [hE]; positivity
  obtain ⟨ϑ, hϑ, u₁, u₂, u₃, u₄, u₅, u₆⟩ : ∃ ϑ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ K) ∧ (∀ K, ϑ K ≤ Q.c / Λ K) ∧ (∀ K, ϑ K ≤ K.nb.ε / (E * Λ K)) ∧ (∀ K, ϑ K ≤ K.nb.ε / (2 * Q.A₀)) ∧ (∀ K, ϑ K ≤ 1 / 2048) ∧ (∀ K, ϑ K ≤ Q.c) ∧
      ∀ K, ϑ K ≤ 1 / (1 + K.m.cg) := by
    refine ⟨fun K ↦ min (Q.c / Λ K) (min (K.nb.ε / (E * Λ K)) (min (K.nb.ε / (2 * Q.A₀)) (min (1 / 2048) (min Q.c (1 / (1 + K.m.cg)))))), fun K ↦ ?_, ?_⟩
    · have h₁ := hΛ₀ K
      have h₂ := K.hε.1
      have h₃ := K.hm.1
      positivity
    · simp only [min_le_iff, le_refl, true_or, or_true, implies_true, and_self]
  obtain ⟨δ, hδ, w₁, w₂, w₃, w₄⟩ : ∃ δ : OperationConstants G B → ℝ, (∀ K, 0 < δ K) ∧ (∀ K, δ K ≤ ϑ K) ∧ (∀ K, δ K ≤ flowGaugeRadius B.hr B.hG B.L) ∧ (∀ K, δ K ≤ 1 / Q.Kg) ∧ ∀ K, δ K ≤ ϑ K / ((1 + K.m.C₂₈) * (1 + K.Cς)) := by
    refine ⟨fun K ↦ min (ϑ K) (min (flowGaugeRadius B.hr B.hG B.L) (min (1 / Q.Kg) (ϑ K / ((1 + K.m.C₂₈) * (1 + K.Cς))))), fun K ↦ ?_, ?_⟩
    · have h₁ := hϑ K
      have h₂ := K.hm.2.2
      have h₃ := K.hCς
      positivity
    · simp only [min_le_iff, le_refl, true_or, or_true, implies_true, and_self]
  have hbase : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ S.t₀ ≤ flowGaugeRadius B.hr B.hG B.L ∧ S.τ₀ ≤ 1 / (4096 * (B.L : ℝ) ^ 2) := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, min (flowGaugeRadius B.hr B.hG B.L) (1 / (4096 * (B.L : ℝ) ^ 2)), le_rfl, one_pos, lt_min hfG (by positivity), fun T f c ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
    exact (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C _ n S ht hτ _ ↦ ⟨(S.ht₁.trans ht).trans (min_le_left _ _), hτ.trans (min_le_right _ _)⟩
  refine ⟨ϑ, hϑ, (((forSmall_constants B Q.ϱ hε₂).and (forSmall_sizes B hδ)).and hbase).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨hM, hϱ, hε⟩, ⟨hβ₀, hεn, hr⟩⟩, ⟨ht₀, hτ₀⟩⟩
  have hv := S.hΦ.valid
  obtain ⟨g₁, g₂⟩ := hv.narrowScale_mem hβ₀ (σ := 1 / 2) (by norm_num) (by norm_num)
  have hθ : 0 < S.Φ.ρ.θ := by linarith only [hv.half_le]
  have hv₁ := hv.narrow hβ₀ (σ := 1 / 2) (by norm_num) (by norm_num)
  have hv₂ : S.outerRadii.IsValid N S.Φ.D₀.toSeqDom.L := hv₁.outer hβ₀ S.n
  have hold : S.old ≤ n := S.lt.le
  have hCLr : (C.L : ℝ) = B.L := congrArg Nat.cast S.hCL
  -- the largest radius of the argument
  have hq₀ : 0 ≤ outerArgumentRadius S.outerRadii.θ S.outerRadii.β S.n S.outerRadii.ρ₁ := le_max_left _ _
  have hq : outerArgumentRadius S.outerRadii.θ S.outerRadii.β S.n S.outerRadii.ρ₁ ≤ δ K := by
    refine max_le (hδ K).le (Finset.sup'_le _ _ fun i hi ↦ ?_)
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h₁ : S.outerRadii.θ * layerFactor S.outerRadii.β S.n i ≤ 1 := mul_le_one₀ hv₂.lt_one.le (layerFactor_nonneg (by linarith only [hv₂.β_le]) S.n i) (layerFactor_le_one hv₂.β_nonneg S.n i)
    have h₂ : S.radii.ρ₁ i ≤ S.Φ.ρ.ρ₁ i := mul_le_of_le_one_left (hv.ρ₁_nonneg i) g₂
    have h₃ : S.outerRadii.ρ₁ i ≤ S.radii.ρ₁ i := mul_le_of_le_one_left (hv₁.ρ₁_nonneg i) (hv₁.narrowScale_mem hβ₀ (σ := 1 / 4) (by norm_num) (by norm_num)).2
    exact (mul_le_of_le_one_left (hv₂.ρ₁_nonneg i) h₁).trans ((h₃.trans h₂).trans (hr i hin).2.2)
  generalize outerArgumentRadius S.outerRadii.θ S.outerRadii.β S.n S.outerRadii.ρ₁ = q₀ at hq₀ hq ⊢
  have ht : outerBaseRadius B.L q₀ (ϑ K) K.m.Cfl K.m.cg Q.Kg ≤ ϑ K * Λ K := by
    rw [hΛ]
    exact outerBaseRadius_le hq₀ (hq.trans (w₁ K)) K.hm.1 hKg.le
  dsimp only
  generalize outerBaseRadius B.L q₀ (ϑ K) K.m.Cfl K.m.cg Q.Kg = t at ht ⊢
  have hs : S.small 1 = S.Φ.ρ.narrowScale (1 / 2) * S.Φ.ρ.ρ₁ S.old := one_mul _
  have hLM : B.L ≤ B.L ^ K.eMc := by
    refine le_trans ?_ hM
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos B.Kₘ.R₂_pos B.Kₘ.M₁_pos)
  have heMc : S.A.𝔫.toBoundaryParams.eMc = K.eMc := (S.minimiserSetting hM).eMc_eq
  have hL₂ : (1 : ℝ) ≤ (B.L : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hL])
  have hϑK := hϑ K
  refine ⟨hM, hϱ, ?_, hε.trans (min_le_left _ _), ?_, by linarith only [u₄ K], u₅ K, ?_, ?_, ?_, ?_, ?_, hq.trans (w₂ K), ?_, S.ht₀, ht₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heMc, S.hCL]
    omega
  · have h := (le_div_iff₀ (by positivity)).1 (u₃ K)
    linarith only [h]
  · exact ht.trans ((le_div_iff₀ (hΛ₀ K)).1 (u₁ K))
  · rw [← hE]
    have h := (le_div_iff₀ (mul_pos hE₀ (hΛ₀ K))).1 (u₂ K)
    calc E * t ≤ E * (ϑ K * Λ K) := mul_le_mul_of_nonneg_left ht hE₀.le
      _ = ϑ K * (E * Λ K) := by ring
      _ ≤ K.nb.ε := h
  · have hcg := K.hm.1
    have h := (le_div_iff₀ (by positivity)).1 (u₆ K)
    linarith only [h, hϑK]
  · have h₂₈ := K.hm.2.2
    have hCς := K.hCς
    have h := (le_div_iff₀ (by positivity)).1 (w₄ K)
    calc K.m.C₂₈ * S.ς ≤ K.m.C₂₈ * (K.Cς * δ K) := mul_le_mul_of_nonneg_left (S.hς.trans (mul_le_mul_of_nonneg_left (hr n le_rfl).1.2 hCς)) h₂₈
      _ = δ K * (K.m.C₂₈ * K.Cς) := by ring
      _ ≤ δ K * ((1 + K.m.C₂₈) * (1 + K.Cς)) := mul_le_mul_of_nonneg_left (by linarith only [h₂₈, hCς, show (1 + K.m.C₂₈) * (1 + K.Cς) = 1 + K.m.C₂₈ + K.Cς + K.m.C₂₈ * K.Cς by ring]) (hδ K).le
      _ ≤ ϑ K := h
  · have e : holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Q.Cm * K.nb.ε) = Λ₂ * K.nb.ε := by
      rw [K.hν.2.2.2.2, holderDecayCost, hΛ₂, hCLr]
      ring
    rw [e]
    have h₁ : Λ₂ * K.nb.ε ≤ Λ₂ * (1 / (4096 * (Λ₂ + 1))) := mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hΛ₂₀
    have h₂ : Λ₂ * (1 / (4096 * (Λ₂ + 1))) ≤ 1 / 4096 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hΛ₂₀]
    linarith only [h₁, h₂]
  · have h := (le_div_iff₀ hKg).1 (hq.trans (w₃ K))
    linarith only [h]
  · refine hτ₀.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    linarith only [hL₂]
  · have h := (le_div_iff₀ (by positivity)).1 hτ₀
    rw [hCLr]
    linarith only [h]
  · rw [hs]
    exact (mul_le_of_le_one_left (hr S.old hold).2.1.le g₂).trans ((hr S.old hold).2.2.trans (w₁ K))
  · have h := S.A.𝔫.toBoundaryParams.eMc_add_two_le
    omega
  · rw [hs]
    exact mul_pos (hθ.trans g₁) (hr S.old hold).2.1

end CoreLean.WilsonLoop

end
