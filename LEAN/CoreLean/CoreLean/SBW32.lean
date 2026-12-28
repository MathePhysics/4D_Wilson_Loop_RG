module

public import CoreLean.SBW31

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block bounds of `𝓘_□` and `𝒬_□` at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "`𝓘_□` has the block bound
`(B_sf, -4, δ)` in `□`, and since `‖(Q'^*μ)(x)‖ ≤ 2‖μ(y(x))‖` …, `𝒬_□` has the block bound `(2B_sf, -4, δ)`". At a
configuration small on `□̃⁹` these hold in `□̃⁴` with the kernel bound of `C_□` (`clipped_cube_block_kernel`) and the
doubling of the inverse transports at the frame `V` of `frame_global`, which agrees with the configuration on `□̃⁵`;
`C_□` and `𝒬_□` read `□̃⁵` (`localInv_loc`, `Q1op_loc`).
* `IE_HB_adm`: `𝓘_□E = h_□C_□h_□E`, data → data, `(N K_Ca₀⁴, -4, θ_C)` in `□̃⁴`;
* `Q1_HB_adm`: `𝒬_□`, data → sources, `(2N^{3/2}K_Ca₀⁴, -4, θ_C)` in `□̃⁴`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal CompressedInverse SequenceAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The block bounds of `𝓘_□E` and `𝒬_□` at the configurations small on `□̃⁹`**, in `□̃⁴`. -/
theorem IQ_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q),
        2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
          (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
              (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) →
        (∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
          MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l) →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
        smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U
          (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q *
            blockSiteCorner hG S (S.ef ⁻¹' ΩD) :
              Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
          (enl q 4) (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)) (-4) (thetaC S N) ∧
        HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (Q1op hG hM hR hme heM hD q U)
          (enl q 4) (2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))) (-4)
          (thetaC S N) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mK, hmK, aK, haK, hKer⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨mK, hmK, min cG (min (1 / 32) (aK / (18 * Lr ^ 2))),
    lt_min hcG (lt_min (by norm_num) (by positivity)), ?_⟩
  intro S hSh hRM hnn hM hR e m' hme heM he hm hRe ΩD hD hWD q hq hRMT hnT U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haK' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aK := by
    have h1 : α + α₁ ≤ aK / (18 * Lr ^ 2) := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, -, -, hWS, -⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  have hloc := hKer S hSL hM hR hme heM he hm hRe' hD Fact.out
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haK' q hq hSmallV
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  have hIE := IE_blockBound hG hM hR hme heM hD V (KcC_nonneg S N) (thetaC_pos S N).le q hq (fun _ => hloc)
  have hQ := Q1_blockBound hG hM hR hme heM hD V (KcC_nonneg S N) (thetaC_pos S N).le q hq (fun _ => hloc)
    (fun y _ x Z => ((hWS y.1 y.2 x).2 Z).2)
  refine ⟨?_, ?_⟩
  · rw [localInv_loc hme heM hD hG hq he hRMT hnT U V hUV]
    exact hIE
  · rw [Q1op_loc hme heM hD hG hq he hnn hRMT hnT U V hUV]
    exact hQ

end WalkFamilies
end CoreLean

end
