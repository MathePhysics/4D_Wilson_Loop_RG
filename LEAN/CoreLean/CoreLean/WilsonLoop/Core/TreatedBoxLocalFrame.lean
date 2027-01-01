module

public import CoreLean.WilsonLoop.Core.LocalBoxGauge
public import CoreLean.WilsonLoop.Core.TreatedBoxFrame

/-!
# The gauge of the box of a component for a field which is regular in the component

Core, the remark after `prop:second-configuration`, `def:chain-base`(ii): the gauge of the box exists also if the field is regular only on the part of the domain of a pair in the support.

* `Label.AreSmallOld.exists_isBoxFrame_treatedBox_of_subset`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The gauge of the box of a component for a field which is regular in the component** (Core, the remark after `prop:second-configuration`, by `lem:box-gauge`): there are `B₀(β)` such that for `m` large and `M = L^m` there is `c > 0` such that for `R_n ≥ L` and `α ≤ c` every gauge field in `𝔘(α)` of the new sequence, on a set which contains the
treated component `X`, has a gauge on the box `Λ_X`, which is a frame with the constant `B₀(β)Mα` for every `0 < β < 1` (Core, `def:chain-base`(ii): `t_Λ ≤ K_ΛMt`). Only `c` depends on `M`. -/
theorem Label.AreSmallOld.exists_isBoxFrame_treatedBox_of_subset (hG : G.LieInput) {L : ℕ} (hL₅ : 5 ≤ L) :
    ∃ (m₀ : ℕ) (B₀ : ℝ → ℝ), (∀ β, 0 ≤ B₀ β) ∧ ∀ m : ℕ, m₀ ≤ m → ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → C.eM = m → ∀ {n : ℕ}, C.L ≤ C.R n → ∀ {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {hL : 28 ≤ C.L} {α : ℝ}, 0 ≤ α → α ≤ c → ∀ {U : GField G C.size} {T : Finset (Site C.size)}, SupportField.restrict T U ∈ regularFields (h𝒳.chainNewSeq hL) T hG α → ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 → (C.pi n ℓ.ord_le).unionSites X ⊆ T →
      ∃ (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N C.size), ∀ β : ℝ, 0 < β → β < 1 → IsBoxFrame C.toScales G n β (B₀ β * (L : ℝ) ^ m * α) (ℓ.treatedBox P X) U.toConfig v A := by
  obtain ⟨m₀, B₀, H⟩ := exists_boxGauge_on (G := G) hG hL₅
  have hB₀ (β : ℝ) : 0 ≤ B₀ β := by
    obtain ⟨c, B, B', -, hB, hBB, -⟩ := H m₀ le_rfl
    have hLm : (0 : ℝ) < (L : ℝ) ^ m₀ := pow_pos (Nat.cast_pos.2 (by omega)) _
    exact nonneg_of_mul_nonneg_left ((hBB β).2 ▸ hB.trans (hBB β).1) hLm
  refine ⟨m₀, B₀, hB₀, fun m hm ↦ ?_⟩
  obtain ⟨c, B, B', hc, hB, hBB, Hb⟩ := H m hm
  refine ⟨c, hc, ?_⟩
  intro C hCL hCm n hR ℓ P 𝒳 h𝒳 hL α hα hαc U T hU X hX hXT
  subst hCm
  obtain ⟨x₀, q, hq, hq', hqn, hsub, -⟩ := (h𝒳 X hX).exists_box_treatedBox hL hR
  obtain ⟨x, hx⟩ := (h𝒳 X hX).treatedBox_nonempty
  have hLn : C.L ^ n ≤ C.M * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have hM : C.L ^ C.eM * C.L ^ n = C.M * C.L ^ n := rfl
  have hbox : ∀ y ∈ Cubes.box x₀ fun _ ↦ q, ∀ z ∉ (C.pi n ℓ.ord_le).unionSites X, 22 * (C.L ^ C.eM * C.L ^ n) < dinf y z := fun y hy z hz ↦ by
    have h₁ := (h𝒳 X hX).distGE_treatedBox_compl x hx z (mem_compl.2 hz)
    have h₂ : dinf x y ≤ q := (dinf_le_iff.2 (Cubes.near_iff.1 (Cubes.near_of_mem_box (fun _ ↦ le_rfl) (hsub hx) hy))).trans (Nat.sub_le _ _)
    have h₃ : dinf x z ≤ dinf x y + dinf y z := dinf_triangle x y z
    have h₄ : 280 * (C.M * C.L ^ n) ≤ 10 * (C.M * C.R n * C.L ^ n) := by
      calc 280 * (C.M * C.L ^ n) = 10 * (C.M * 28 * C.L ^ n) := by ring
        _ ≤ 10 * (C.M * C.R n * C.L ^ n) := by gcongr; exact hL.trans hR
    have h₅ : 0 < C.M * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos n)
    rw [hM]
    omega
  have hUX : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) U ∈ regularFields (h𝒳.chainNewSeq hL) ((C.pi n ℓ.ord_le).unionSites X) hG α := SupportField.restrict_mem_regularFields_of_subset hXT hU
  obtain ⟨v, A, h⟩ := Hb (S := C.toScales) hCL (h𝒳.chainNewSeq hL) le_rfl le_rfl ℓ.ord_le hq (hq'.trans (Nat.mul_le_mul_right _ (by norm_num))) ((Nat.add_le_add_left hLn q).trans hqn) (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX) hbox hα hαc hUX
  exact ⟨v, A, fun β hβ hβ₁ ↦ (hBB β).2 ▸ (h.isBoxFrame β hβ hβ₁).mono hsub⟩

end CoreLean.WilsonLoop

end
