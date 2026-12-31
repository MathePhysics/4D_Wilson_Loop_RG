module

public import CoreLean.WilsonLoop.Core.PlainOperationPatch
public import CoreLean.WilsonLoop.Core.PlainOperationSmall
public import CoreLean.WilsonLoop.Core.MovedConfigAverages

/-!
# The patch read by a boundary field of a kept term

Core, `lem:chain-boundary-fields`(iii) and `lem:kept-pieces`.
The plain minimiser is a small move of a regular field on the
comparison support. Only the two cells of the bond are needed.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The input of `exists_plainBoundaryRow` from the plain move in the
reference chart. The factor `L` allows a cell to meet the next finer layer. -/
theorem exists_plainBoundaryPatch (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
    ∀ {W : Finset (Site S.size)} {U : GField G S.size} {V : Config N S.size}
      {A : Form1 N S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {p p₀ : Site S.size → ℝ} {α ρ t : ℝ},
    0 ≤ α → α ≤ c → (S.L : ℝ) ^ 2 * α ≤ ρ →
    SupportField.restrict W U ∈ regularFields D W hG α →
    D.IsLayerMove G W U.toConfig p₀ A k V →
    ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)},
    b ∈ S.bondsMeeting i hi (D.Ω i) → S.bondCells hi b ⊆ W →
    (∀ x ∈ S.bondCells hi b, S.L * p₀ x ≤ min c ρ) →
    (∀ x ∈ S.bondCells hi b, 0 ≤ p x ∧ S.L * p x ≤ t) →
    D.PlainBoundaryPatch G V W p hi b ρ t := by
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  obtain ⟨c₀, hc₀, hreal⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  obtain ⟨c₁, K, hc₁, hK, hav⟩ := exists_complexAverage_gauge_moveC_eq hG L
  have hk := zero_lt_one.trans_le hK
  let c := min (min c₀ (c₁ / 2)) (min (1 / 4) (1 / 8 / K / 2))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro S hL hm e R he D hR W U V A k p p₀ α ρ t hα hαc hρ hU h i hi b hb hw hp₀ hp
  have hc' : c ≤ c₀ ∧ c ≤ c₁ / 2 ∧ c ≤ 1 / 4 ∧ c ≤ 1 / 8 / K / 2 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hL₁ : 1 ≤ (S.L : ℝ) := Nat.one_le_cast.mpr S.L_pos
  have hρ₀ := (mul_nonneg (sq_nonneg _) hα).trans hρ
  have hpl : D.PlaqDevLE W (ρ / (S.L : ℝ) ^ 2) U := by
    intro j hj q hq
    have hdev := hU.1 j hj q hq
    rw [SupportField.plaqDev_extend_congr 1 U _ (plaquettesIn_mono inter_subset_left hq),
      SupportField.extend_restrict] at hdev
    exact hdev.trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀' (by positivity : 0 < (S.L : ℝ) ^ 2)).2 hρ) (sq_nonneg _))
  have hpc (x) (hx : x ∈ S.bondCells hi b) : p₀ x ≤ c :=
    (le_mul_of_one_le_left (h.bound_nonneg (hw hx)) hL₁).trans ((hp₀ x hx).trans (min_le_left _ _))
  have hΩ := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hR hi hb
  have hpatch := h.plainMove_patch hρ₀ hpl hw hΩ hi
    (fun x hx ↦ ⟨(hpc x hx).trans hc'.2.2.1, (hp₀ x hx).trans (min_le_right _ _)⟩)
    (H := 0) (t := 0) (fun _ _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simp⟩)
  have hsp {x} (hx : x ∈ S.bondCells hi b) : S.spacing i ≤ S.L * D.spacingAt x := by
    have hj := (D.toDomSeq.mem_iff x (i - 1)).1 (hΩ hx)
    rw [spacingAt, ← S.spacing_succ]
    exact S.spacing_monotone (by omega)
  refine ⟨hw, ?_, ⟨U, A, k, hpatch⟩, ?_⟩
  · intro x hx
    obtain ⟨hn, hle⟩ := hp x hx
    refine ⟨(le_mul_of_one_le_left hn hL₁).trans hle,
      (mul_le_mul_of_nonneg_right (hsp hx) hn).trans ?_⟩
    rw [mul_comm (S.L : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (D.spacingAt_pos x).le
  have hA : S.NormLeOnBlocks hi b ((S.spacing 0 : ℂ) • A) c := by
    intro μ x hx _
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (S.spacing_pos _).le, ← mul_assoc, ← Scales.spacing_eq_pow_mul]
    refine (mul_le_mul_of_nonneg_right (hsp hx) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun ν ↦ A ν x) μ) (D.spacingAt_pos x).le).trans
        (h.mul_norm_form_le (hw hx))) (zero_le_one.trans hL₁)).trans
          ((hp₀ x hx).trans (min_le_left _ _))
  obtain ⟨-, Y, hY, hn, heq⟩ := hav hL hm D hR hα
    (hαc.trans (by linarith only [hc'.2.1, hc])) hU hc.le hc.le
    (by linarith only [hc'.2.1]) h.mem_lieC h.gauge_mem_complexified hi hb hw hA
    (fun x hx ↦ (h.norm_gauge_sub_one_le (hw hx)).trans (hpc x hx))
  have hv : S.complexAverage i hi U.toConfig b.1 b.2 ∈ G.carrier := by
    rw [← hreal hL D hR hG hα (hαc.trans hc'.1) hU rfl U hi b hb hw]
    exact Subtype.property _
  have hsmall : ‖Y‖ ≤ 1 / 8 := hn.trans ((le_div_iff₀' hk).1
    (by linarith only [hc'.2.2.2]))
  have had := norm_expU_I_smul_sub_one_le_two_mul (hsmall.trans (by norm_num))
  dsimp only
  rw [Scales.complexAverage_congr (h.toIsFormMove.mono hw).eq_gauge_moveC, heq]
  refine ⟨mul_mem (Subgroup.mem_sup_left (expU_mem_complexified hG hY))
    (Subgroup.mem_sup_right hv), norm_mul_norm_inv_le zero_le_two fun X ↦ ?_⟩
  rw [Ad_mul]
  exact (norm_Ad_le_two_of_near (had.trans (by linarith only [hsmall])) _).1.trans_eq
    (by rw [G.opNorm_Ad hv])

end CoreLean.WilsonLoop.DomainSeq

end
