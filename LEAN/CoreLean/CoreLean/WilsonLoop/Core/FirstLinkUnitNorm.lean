module

public import CoreLean.WilsonLoop.Core.ChainPairGeometry
public import CoreLean.WilsonLoop.Core.FirstFieldBounds

/-!
# The unit norm of a form at the sites of the first link

Core, `def:chain-base`(iii), `lem:factor-field`(ii): a form on the domain `Y ∩ (W ∪ 𝒵)` of a pair, continued by zero, is measured by the first link also at the sites next to its domain `Y₃ ∩ (W' ∪ 𝒵)`. In the layers `m ≥ 1` the plaquettes at these sites lie in the domain of the pair, and in the layer zero the
first differences are bounded by the values.

## Main statements

* `Label.AreSmallOld.plaqCorners_subset_of_mem_plusSites`: the plaquettes of the layers `m ≥ 1`.
* `Label.AreSmallOld.unitNorm_le_of_layers`: **the unit norm from the bounds in the layers**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open RetainedVariational Transports Blocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The plaquettes at the sites of the first link in the layers `m ≥ 1`** lie in the domain `Y ∩ (W ∪ 𝒵)` of the pair, if `Y` contains the cubes of `Y₃` and their neighbours. -/
theorem plaqCorners_subset_of_mem_plusSites (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {Y₃ Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₃ ⊆ Y) {x : Site C.size} (hx : x ∈ (h𝒳.firstSetting 𝔟 hL Y₃).plusSites)
    (hsc : 1 ≤ (h𝒳.chainNewSeq hL).toDomSeq.sc x) (μ ν : Fin 4) : plaqCorners x μ ν ⊆ Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳) := fun w hw ↦ by
  have hn : (h𝒳.chainNewSeq hL).toDomSeq.sc x ≤ n := (h𝒳.chainNewSeq hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)])
  have hxw : dinf x w ≤ 2 := by
    simp only [plaqCorners, mem_insert, mem_singleton] at hw
    have e₁ := dinf_self_add_unit x μ
    have e₂ := dinf_self_add_unit x ν
    have e₃ := dinf_self_add_unit (x + unit C.size μ) ν
    have e₄ := dinf_triangle x (x + unit C.size μ) (x + unit C.size μ + unit C.size ν)
    have e₅ := dinf_self x
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨v, hv, hxv⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have hwv : dinf w v ≤ 3 := by
    have e₁ := dinf_triangle w x v
    rw [dinf_comm w x] at e₁
    omega
  refine mem_inter.2 ⟨hY ((siteNbhd_mono subset_rfl ?_).trans ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 Y₃) (mem_siteNbhd.2 ⟨v, (mem_inter.1 hv).1, hwv⟩)), ?_⟩
  · rw [mul_one, CubeSystem.pi_side]
    exact (by norm_num : 3 ≤ 28 * 1).trans (Nat.mul_le_mul (hL.trans C.L_le_M) (Nat.one_le_pow _ _ C.L_pos))
  · refine h𝒳.mem_support_union_of_mem_chainNewSeq hL (e' := 1) (by have := C.eM₂_add_two_le; omega) hsc (hn.trans ℓ.ord_le) (x := x) ((h𝒳.chainNewSeq hL).toDomSeq.mem_sc x) ?_
    rw [dinf_comm]
    exact hxw.trans ((by norm_num : 2 ≤ 28 * 1).trans (Nat.mul_le_mul (hL.trans (pow_one C.L).ge) (Nat.one_le_pow _ _ C.L_pos)))

/-- **The unit norm from the bounds in the layers** (Core, `def:chain-base`(iii)): let `a_m‖c‖ ≤ q_m` in the layer `m` of the new sequence, `a₀‖c‖ ≤ q₀` everywhere, and let the first differences on the plaquettes of the domain of the pair be at most `q_m/a_m²`. Then `N(c; x) ≤ 3q_m` at the sites `x` of the first
link and their neighbours, for the gauge field restricted to the set of the link. -/
theorem unitNorm_le_of_layers (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {Y₃ Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₃ ⊆ Y) {U : GField G C.size} {c : Form1 N C.size} {q : ℕ → ℝ}
    (h₀ : ∀ μ x, C.spacing 0 * ‖c μ x‖ ≤ q 0) (h₁ : ∀ μ x, C.spacing ((h𝒳.chainNewSeq hL).toDomSeq.sc x) * ‖c μ x‖ ≤ q ((h𝒳.chainNewSeq hL).toDomSeq.sc x))
    (h₂ : ∀ μ ν x, 1 ≤ (h𝒳.chainNewSeq hL).toDomSeq.sc x → plaqCorners x μ ν ⊆ Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳) → C.spacing ((h𝒳.chainNewSeq hL).toDomSeq.sc x) ^ 2 * ‖gradU (C.spacing 0 : ℂ) U.toConfig c (μ, ν) x‖ ≤ q ((h𝒳.chainNewSeq hL).toDomSeq.sc x))
    {x : Site C.size} (hx : x ∈ (h𝒳.firstSetting 𝔟 hL Y₃).plusSites) :
    unitNorm ((SupportField.restrict (h𝒳.firstSetting 𝔟 hL Y₃).X U).extend 1).toConfig c ((h𝒳.firstSetting 𝔟 hL Y₃).D.spacingAt x) x ≤ 3 * q ((h𝒳.chainNewSeq hL).toDomSeq.sc x) := by
  have hXn : ∀ w : Site C.size, dinf x w ≤ C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x + 1 → w ∈ (h𝒳.firstSetting 𝔟 hL Y₃).X := fun w hw ↦ h𝒳.mem_firstSetting_X_of_dinf_le 𝔟 hx hw
  have hxX : x ∈ (h𝒳.firstSetting 𝔟 hL Y₃).X := (mem_inter.1 hx).1
  have hUU := SupportField.eqOnBondsIn_toConfig_extend_restrict (h𝒳.firstSetting 𝔟 hL Y₃).X U 1
  have hAd (μ : Fin 4) (z : Site C.size) (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (((SupportField.restrict (h𝒳.firstSetting 𝔟 hL Y₃).X U).extend 1).toConfig μ z) Z‖ ≤ 1 * ‖Z‖ := by
    rw [one_mul]
    exact (G.opNorm_Ad (GField.isGField_toConfig _ μ z) Z).le
  have hsp : (h𝒳.firstSetting 𝔟 hL Y₃).D.spacingAt x = C.spacing ((h𝒳.chainNewSeq hL).toDomSeq.sc x) := rfl
  rw [unitNorm, hsp]
  generalize ((SupportField.restrict (h𝒳.firstSetting 𝔟 hL Y₃).X U).extend 1).toConfig = U₁ at hUU hAd ⊢
  obtain ⟨i, hi⟩ : ∃ i, i = (h𝒳.chainNewSeq hL).toDomSeq.sc x := ⟨_, rfl⟩
  have ha (j : ℕ) : 0 < C.spacing j := C.toScales.spacing_pos j
  have hv := fun μ : Fin 4 ↦ h₁ μ x
  rw [← hi] at hv
  have hq : 0 ≤ q i := (mul_nonneg (ha i).le (norm_nonneg _)).trans (hv 0)
  have hgrad (ι : Fin 4 × Fin 4) : C.spacing i ^ 2 * ‖gradU (C.spacing 0 : ℂ) U₁ c ι x‖ ≤ 2 * q i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · have h₅ := norm_mul_norm_Dfw_le_of_norm_Ad_le (a := (C.spacing 0 : ℂ)) (μ := ι.1) (x := x) (C := 1) (Complex.ofReal_ne_zero.2 (ha 0).ne') (U := U₁)
        (fun Z ↦ hAd ι.1 x Z) (c ι.2)
      rw [Complex.norm_real, Real.norm_of_nonneg (ha 0).le, one_mul] at h₅
      have h₆ := h₀ ι.2 (x + unit C.size ι.1)
      have h₇ := h₀ ι.2 x
      rw [h]
      calc C.spacing 0 ^ 2 * ‖gradU (C.spacing 0 : ℂ) U₁ c ι x‖ = C.spacing 0 * (C.spacing 0 * ‖gradU (C.spacing 0 : ℂ) U₁ c ι x‖) := by ring
        _ ≤ C.spacing 0 * (‖c ι.2 (x + unit C.size ι.1)‖ + ‖c ι.2 x‖) := mul_le_mul_of_nonneg_left h₅ (ha 0).le
        _ ≤ _ := by rw [mul_add]; linarith only [h₆, h₇]
    · rw [gradU_congr_of_eqOnBondsIn hUU (C.spacing 0 : ℂ) hxX (fun μ ↦ hXn _ ((dinf_self_add_unit x μ).trans (Nat.le_add_left _ _))) ι]
      have h₅ := h₂ ι.1 ι.2 x (hi ▸ h) (h𝒳.plaqCorners_subset_of_mem_plusSites hL 𝔟 hY hx (hi ▸ h) ι.1 ι.2)
      rw [← hi] at h₅
      linarith only [h₅, hq]
  have hv₁ : C.spacing i * ‖fun μ ↦ c μ x‖ ≤ q i := by
    rw [← le_div_iff₀' (ha i)]
    exact (pi_norm_le_iff_of_nonneg (div_nonneg hq (ha i).le)).2 fun μ ↦ (le_div_iff₀' (ha i)).2 (hv μ)
  have hv₂ : C.spacing i ^ 2 * ‖fun ι ↦ gradU (C.spacing 0 : ℂ) U₁ c ι x‖ ≤ 2 * q i := by
    have hai₂ : 0 < C.spacing i ^ 2 := pow_pos (ha i) 2
    rw [← le_div_iff₀' hai₂]
    exact (pi_norm_le_iff_of_nonneg (div_nonneg (by linarith only [hq]) hai₂.le)).2 fun ι ↦ (le_div_iff₀' hai₂).2 (hgrad ι)
  rw [← hi]
  linarith only [hv₁, hv₂]

end CoreLean.WilsonLoop.Label.AreSmallOld

end
