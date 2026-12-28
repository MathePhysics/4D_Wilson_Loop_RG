module

public import CoreLean.SBW64
public import CoreLean.ScalarBlockInverseWalksStatementT
public import CoreLean.SupW28

@[expose] public section

/-! # `lem:scalar-block-inverse-walks` at `Ω_D = 𝕋`

BALABAN_CORE.tex, `lem:scalar-block-inverse-walks` (l. 9922–9946). The constants: `δ ≤ min(δ_sf'/2, θ_C/4)` is the
common rate of the input families (those of `lem:sup-walks` have the rate `δ_sf'/2`, those of one cube `θ_C/4`, `θ_C`
depending on `L` only); the family of the block inverse has the rate `δ/16 = 2^{-8}δ_sf` with `δ_sf = 16δ`, and the
constant `2B_sf` with `B_sf = √N·√N·2/ξ = √N·√N·K_C a₀⁴`, the constant of the family `𝓘_□`. The threshold `m_w` makes
`M_w = L^{m_M}` larger than the numbers which `lem:sup-walks`, `lem:walk-expansion-product` (`27M ≥ r₁`,
`27δM ≥ 16 log L`) and `c₁N''θ_C ≤ ½` (`θ_C ≤ K_θ/M_w`) require, all of which depend on `L` and `R_W` only
(`r1_congrL`, `c1_congrL`, `Ktheta_congr`).
* `scalar_block_inverse_walks_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

/-- **`lem:scalar-block-inverse-walks`** (core l. 9922) at `Ω_D = 𝕋`. -/
theorem scalar_block_inverse_walks_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ScalarBlockInverseWalksStatementT G hG := by
  intro R₀ h28 RW hRW
  have hh₀ : 1 ≤ hS R₀ := by unfold SequenceAverages.hS; omega
  obtain ⟨m₀s, e₀s, mws, aws, cws, Cn, Bss, Cw, δs, haws, hcws, hCn, hBss, hCw, hδs, hsupS⟩ :=
    sup_src_families G (sup_walks_T G hGc hG hconn) R₀ h28
  obtain ⟨m0g, mwg, awg, hawg, hgoodS⟩ := good_config G hGc hG hconn (hS R₀) hh₀ R₀.L (by omega)
  obtain ⟨m₀c, hm₀c, c, C₁, hc, hC₁0, hcube⟩ := cube_facts_uniform G hGc hG hconn (hS R₀) hh₀
  have hθ₀ := thetaC_pos R₀ N
  obtain ⟨δ, hδ1, hδθ0, hδ⟩ : ∃ δ : ℝ, δ ≤ δs / 2 ∧ δ ≤ thetaC R₀ N / 2 / 2 ∧ 0 < δ :=
    ⟨min (δs / 2) (thetaC R₀ N / 2 / 2), min_le_left _ _, min_le_right _ _,
      lt_min (by positivity) (by positivity)⟩
  have hBA : (0 : ℝ) ≤ 2 * (48 * Cn * Bss) := by positivity
  have hBG : (0 : ℝ) ≤ 48 * Cn * Bss := by positivity
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (by omega : 1 < R₀.L)
  obtain ⟨nT, hnT⟩ := pow_unbounded_of_one_lt
    (max (2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw)
      (max ((R₀.toContSeq).r1 (1 / 4) δ) (max ((R₀.toContSeq).r1 (1 / 2) (δ / 4 / 2))
        (max ((R₀.toContSeq).r1 (1 / 4) (δ / 4 / 2)) (max (4 * 4 * Real.log R₀.L / δ)
          (max (2 * ((R₀.toContSeq).c1 (1 / 2) (δ / 4 / 2) * countN2 R₀.L RW) *
              Ktheta R₀ N RW δ (2 * (48 * Cn * Bss)) (48 * Cn * Bss) C₁)
            (2 * ((R₀.toContSeq).c1 (1 / 4) (δ / 4 / 2) * countN2 R₀.L RW) *
              Ktheta R₀ N RW δ (2 * (48 * Cn * Bss)) (48 * Cn * Bss) C₁))))))) hL1
  have hT1 := (le_max_left _ _).trans hnT.le
  have hT2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hnT.le
  have hT3 := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hnT.le
  have hT4 := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hnT.le
  have hT5 := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hnT.le
  have hT6 := ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hnT.le
  have hT7 := ((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hnT.le
  obtain ⟨ne, hne⟩ := pow_unbounded_of_one_lt ((R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N)) hL1
  have hxi : 0 < xiC N := by unfold xiC; positivity
  refine ⟨max (max m₀s m0g) m₀c, max e₀s ne, max (max 3 mws) (max mwg nT), min aws awg, min cws c,
    Real.sqrt N * (Real.sqrt N * (2 / xiC N)), 16 * δ, lt_min haws hawg, lt_min hcws hc, ?_, by positivity, ?_⟩
  · have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  intro S hSL hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep ΩD hD hΩW
  have hhS : hS S = hS R₀ := by unfold SequenceAverages.hS; rw [hSL]
  have hm2 : 2 ≤ m' := by omega
  have h21 : 21 * S.L ≤ S.L ^ (e - m') := by
    rw [show 21 * S.L = 21 * R₀.L by rw [hSL]]
    exact hRe
  have hmM3 : 3 ≤ S.mM := by omega
  have hX : (R₀.L : ℝ) ^ nT ≤ (S.L : ℝ) ^ S.mM := by
    rw [hSL]
    exact pow_le_pow_right₀ hL1.le (by omega)
  have hr1e : (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) := by
    rw [CoreLean.WalkLocal.dirichletBlockRate_congr hSL, r1_congrL hSL]
    refine hne.le.trans ?_
    push_cast
    rw [hSL]
    exact pow_le_pow_right₀ hL1.le (by omega)
  obtain ⟨hIn, hHI, hHQ, hHZ1, hHZ2, hHE⟩ :=
    hcube S hhS hmM3 hRM hnn hM hR hme heM he (by omega) h21 hr1e hD
  obtain ⟨bA, bG, hAf, hGf, hAGx⟩ := hsupS S hSL hM hR hme heM hT10 he (by omega)
    (by omega) (by omega) hRe hnn hRM (by rw [show (S.L : ℝ) = R₀.L by rw [hSL]] at hX ⊢; exact hT1.trans hX) RW hD
  obtain ⟨hr1, hlog, hr2, hr3, hθ1, hθ2⟩ := seq_thresholds S RW hδ hBA hBG hC₁0 (by omega)
    (by rw [r1_congrL hSL]; exact hT2.trans hX) (by rw [r1_congrL hSL]; exact hT3.trans hX)
    (by rw [r1_congrL hSL]; exact hT4.trans hX)
    (by rw [show (S.L : ℝ) = R₀.L by rw [hSL]] at hX ⊢; exact hT5.trans hX)
    (by rw [CoreLean.SFBounds.c1_congr hSL, Ktheta_congr hSL, show countN2 S.L RW = countN2 R₀.L RW by rw [hSL]]
        exact hT6.trans hX)
    (by rw [CoreLean.SFBounds.c1_congr hSL, Ktheta_congr hSL, show countN2 S.L RW = countN2 R₀.L RW by rw [hSL]]
        exact hT7.trans hX)
  have hδθ : δ ≤ thetaC S N / 2 / 2 := by rw [thetaC_congrL hSL]; exact hδθ0
  have hK0 := KcC_nonneg S N
  have hbI : 0 ≤ Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4) := by positivity
  have hbE' : 0 ≤ Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)) := by
    positivity
  have hbQ : 0 ≤ 2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))) := by
    positivity
  have hCl : 0 ≤ Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) :=
    mul_nonneg (Real.sqrt_nonneg _) (Cv_nonneg S _ _)
  have hbZ1 := zConst_nonneg S (thetaC S N) hCl hbE' (c1_nonneg (S := S) (1 / 2) (thetaC S N))
  have hbZ2 := z2Const_nonneg S (thetaC S N) hCl hbE' (c1_nonneg (S := S) (1 / 2) (thetaC S N))
    (c1_nonneg (S := S) 1 (dirichletBlockRate S N))
    (mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _) :
      (0 : ℝ) ≤ Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)))
  have hbE := ecommConst_nonneg S N C₁
  obtain ⟨b, hfam, hexp⟩ := sbi_per_seq hG hme heM hD he hm2 hnn RW hRW (by omega) hsep
    (min_le_right cws c) hbI hbQ hbZ1 hbZ2 hbE (thetaC_pos S N) hδ hδθ hIn hHI hHQ hHZ1 hHZ2 hHE
    (famG_src hAf (min_le_left cws c) hδ1) (famG_src hGf (min_le_left cws c) hδ1)
    (fun Φ hadm hwc => (hAGx Φ (admissible_Qw_mono (min_le_left cws c) hadm)
      (walkConfig_mono (min_le_left aws awg) hwc)).1)
    (fun Φ hadm hwc => (hAGx Φ (admissible_Qw_mono (min_le_left cws c) hadm)
      (walkConfig_mono (min_le_left aws awg) hwc)).2)
    (fun U hwc => hgoodS S hSL hhS hM hR hme heM (by omega) hT10 he (by omega) hRe hRM hnn hD U
      (walkConfig_mono (min_le_right aws awg) hwc))
    hr1 hlog hr2 hr3 hθ1 hθ2
  intro 𝔔 Dset Cinv good
  have hbIeq : Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4) =
      Real.sqrt N * (Real.sqrt N * (2 / xiC N)) := by
    rw [mul_assoc (Real.sqrt N) (KcC S N), KcC_a0]
  exact ⟨b, hfam.congr_params (by rw [hbIeq]) rfl (by ring), fun Φ hΦ => hexp Φ hΦ⟩

end WalkFamilies
end CoreLean

end
