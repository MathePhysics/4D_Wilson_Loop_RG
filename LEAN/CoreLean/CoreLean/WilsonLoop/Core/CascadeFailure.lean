module

public import CoreLean.WilsonLoop.Core.CascadeRoom
public import CoreLean.WilsonLoop.Core.StageNearPlaquettes

/-!
# A failed function of the cascade

Core (`BALABAN_CORE.tex`), `prop:operation-failures`, step (d) of the proof: where a function of the cascade is less than one, at regular data, a plaquette of the configuration of the stage in `X^{∼-1}` is larger than its threshold, and the threshold is at least `¾ε_l(a₀/a_l)²` for a
layer `l` in whose domain the first corner of the plaquette lies.

* `Label.IsSmallOld.exists_mem_cascadeMarks`: the layer of a site with a number, and the lower bound of the number.
* `Label.IsSmallOld.exists_plaqDev_of_cascadeFunction_lt_one`: the large plaquette.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open Blocks Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)

include hX in
/-- **The number of a site of the cascade from below** (Core, `prop:operation-failures`, step (d) of the proof): a site with a number at the stage `m` lies in a domain `Ω_l` of the stage, `h ≤ l ≤ h + m`, and one of its numbers is at least `¾ε_l(a₀/a_l)²`, for `β ≤ ¼`. -/
theorem exists_mem_cascadeMarks (hβ : P.β ≤ 1 / 4) {ε : ℕ → ℝ≥0∞} {m : ℕ} {x : Site C.size} (hx : (ℓ.cascadeMarks P X ε m x).Nonempty) :
    ∃ l, P.oldOrder n ≤ l ∧ l ≤ P.oldOrder n + m ∧ x ∈ ℓ.stageΩ P.toOperationParams X m l ∧ ∃ s ∈ ℓ.cascadeMarks P X ε m x, C.cascadeNumber ε (3 / 4) l ≤ s.2 := by
  have hβ0 := P.β_pos
  obtain ⟨hxX, hxΩ, hxW⟩ := hX.cascadeMarks_nonempty_iff.1 hx
  have h2 : ∀ k : ℕ, (1 : ℝ) ≤ 2 ^ k := fun k ↦ one_le_pow₀ one_le_two
  rcases notMem_cascadeInner_or_exists (m := m) hxW with h | ⟨i, h₁, h₂, h₃, h₄⟩
  · refine ⟨_, le_self_add, le_rfl, hX.mem_stageΩ_of_notMem_cascadeInner le_self_add le_rfl hxX hxW h, ?_⟩
    rcases le_or_gt (P.oldOrder n + m) (P.baseOrder C n) with hj | hj
    · rw [hX.cascadeMarks_of_le_baseOrder hj hxX hxΩ h]
      exact ⟨_, mem_singleton_self _, CubeSystem.cascadeNumber_le_cascadeNumber (by linarith only [hβ])⟩
    · obtain ⟨l, h₁, h₂, h₃, h₄⟩ := exists_mem_cascadeDomain hj.le hxX hxΩ
      rw [hX.cascadeMarks_of_baseOrder_lt hj h₁ h₂ hxX h₃ h₄ h]
      refine ⟨_, mem_singleton_self _, CubeSystem.cascadeNumber_le_cascadeNumber ?_⟩
      have e₁ : (1 : ℝ) ≤ if P.oldOrder n + m = n ∧ n - 1 ≤ l then 3 else 1 := by split_ifs <;> norm_num
      have e₂ : (3 / 4 : ℝ) ≤ 1 - P.β / 2 := by linarith only [hβ]
      calc (3 / 4 : ℝ) = 1 * (3 / 4) * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul e₁ e₂ (by norm_num) (zero_le_one.trans e₁)) (h2 _) zero_le_one (mul_nonneg (zero_le_one.trans e₁) ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans e₂))
  · refine ⟨i, h₁, h₂.le, hX.mem_stageΩ_of_notMem_cascadeInner h₁ h₂.le hxX hxW h₄, ?_⟩
    rw [hX.cascadeMarks_of_mem_reducedRegion h₁ h₂ h₃ h₄]
    refine ⟨_, mem_singleton_self _, CubeSystem.cascadeNumber_le_cascadeNumber ?_⟩
    have e₁ : (3 / 4 : ℝ) ≤ 1 - P.β * (1 - 2⁻¹ ^ (P.oldOrder n + m - i + 1)) := by
      have : 0 ≤ P.β * 2⁻¹ ^ (P.oldOrder n + m - i + 1) := by positivity
      linarith only [this, hβ]
    calc (3 / 4 : ℝ) = 3 / 4 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul e₁ (h2 _) zero_le_one ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans e₁)

variable (hL : 28 ≤ C.L) {G : GaugeGroup N} [CompactSpace G.carrier] {𝔫 : StageNumbers C G}

/-- **A failed function of the cascade gives a large plaquette** (Core, `prop:operation-failures`, step (d) of the proof): let `χ^{(m)}_X < 1` at regular data. Then a plaquette `p` of `U^{(m)}_{n,X}` in `X^{∼-1}` has `(a_l/a₀)²|U^{(m)}_{n,X}(∂p) − 1| ≥ ¾ε_l` for a layer `l`, `h ≤ l ≤ h + m`,
in whose domain its first corner lies, and this corner has a distance of at least `MR_{h+1}a_{h+1}` from `W_h`. -/
theorem exists_plaqDev_of_cascadeFunction_lt_one {m : ℕ} {W : Data G C.toScales} (hκ : 0 < 𝔫.κs) (hβ : P.β ≤ 1 / 4) (hreg : hX.IsStageRegular hL 𝔫 m W) (hm : P.oldOrder n + m ≤ n) {ε : ℕ → ℝ} (hε : ∀ i ≤ n, 𝔫.ε i = ENNReal.ofReal (ε i)) (hε0 : ∀ i ≤ n, 0 ≤ ε i)
    (h : hX.cascadeFunction hL 𝔫 m W < 1) :
    ∃ p ∈ plaquettesIn (ℓ.componentInterior X), ∃ l, P.oldOrder n ≤ l ∧ l ≤ P.oldOrder n + m ∧ p.1 ∈ (hX.stageLocalSeq hL 𝔫 m).Ω l ∧
      (∀ y ∈ ℓ.oldNbhd X (P.oldOrder n) 0, C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf p.1 y) ∧
        3 / 4 * ε l ≤ (C.spacing l / C.spacing 0) ^ 2 * plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) p := by
  have hκc := P.cascadeSoftness_pos hκ
  obtain ⟨p, hp, hT, hlt⟩ : ∃ p ∈ plaquettesIn (ℓ.componentInterior X), ℓ.cascadeThreshold P X 𝔫.ε m p ≠ ⊤ ∧
      ENNReal.ofReal ((1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth - m)) * ℓ.cascadeThreshold P X 𝔫.ε m p < (plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) p : ℝ≥0∞) := by
    by_contra! hcon
    exact h.ne (hX.cascadeFunction_eq_one hL hκ hreg hcon)
  have hmarks : ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, (ℓ.cascadeMarks P X 𝔫.ε m x).Nonempty := by
    by_contra hcon
    exact hT (cascadeThreshold_eq_top hcon)
  have hp₁ := mem_plaqCorners_self p.1 p.2.1 p.2.2
  have hin := (mem_plaquettesIn.1 hp).2 hp₁
  obtain ⟨l, hl, hlm, hlΩ, s, hs, hle⟩ := hX.exists_mem_cascadeMarks hβ (hmarks _ hp₁)
  refine ⟨p, hp, l, hl, hlm, ?_, fun y hy ↦ ?_, ?_⟩
  · rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le (hlm.trans hm), stageSeq_Ω]
    exact mem_inter.2 ⟨hlΩ, wilsonInnerSites_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le (hlm.trans hm) (componentInterior_subset_wilsonInnerSites hin)⟩
  · have h1 := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 0 1 y hy p.1 (mem_compl.2 (hX.cascadeMarks_nonempty_iff.1 (hmarks _ hp₁)).2.2)
    rw [dinf_comm] at h1
    omega
  · -- the threshold is at least the number of the first corner
    have h1 : C.cascadeNumber 𝔫.ε (3 / 4) l ≤ (plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) p : ℝ≥0∞) := by
      refine hle.trans (le_trans ?_ hlt.le)
      have h2 : s.2 ≤ ℓ.cascadeThreshold P X 𝔫.ε m p := by
        rw [cascadeThreshold_of_forall_nonempty hmarks]
        exact (Finset.le_sup (f := Prod.snd) hs).trans (Finset.le_sup (f := fun x ↦ (ℓ.cascadeMarks P X 𝔫.ε m x).sup Prod.snd) hp₁)
      refine h2.trans (le_mul_of_one_le_left zero_le' ?_)
      rw [ENNReal.one_le_ofReal]
      exact one_le_pow₀ (by linarith only [hκc])
    have hl0 := C.spacing_pos l
    have h00 := C.spacing_pos 0
    have hεl := hε0 l (hlm.trans hm)
    rw [CubeSystem.cascadeNumber, hε l (hlm.trans hm), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at h1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
    field_simp

end CoreLean.WilsonLoop.Label.IsSmallOld
