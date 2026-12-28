module

public import CoreLean.GWC3

@[expose] public section

/-! # `lem:g-walks`: the block bound of `P_{□,1}(h_□)G_□h_□` at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). At a configuration `𝐔` small on `□̃⁹` with
`α + α₁ ≤ c`, the frame `V` of `frame_global` agrees with `𝐔` on `□̃⁵`, its links and the transports of the local sequence
lie in `G^c` and at most double norms, and it is small on `□̃⁵` with the parameters `(c - α₁, α₁)`. At `V` the term has
the single-block bound of `gwC_single_small`, reads its argument on `□̃⁶` and vanishes at the sites whose block centres
lie outside `□̃⁶` (`gwC_rest`, `gwC_cut`, `gwC_van`), so it has the block bound `(gwCb, 0, ρ₀/16)` in `□̃⁶`
(`HB_src1_of_single`); by `gwC_loc5` so does the term at `𝐔`.
* `gwC_HB_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The block bound of `P_{□,1}(h_□)G_□h_□` in `□̃⁶` at the configurations small on `□̃⁹`.** -/
theorem gwC_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ KoW CW' Koₜ Cₜ C1 : ℝ, 0 ≤ C1 ∧
      ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → 3 ≤ S.mM →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 1 (gwCrate S N / 64) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q)
        (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
        smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind1 U (gwC hG hM hR hme heM hD U q) (enl q 6)
          (gwCb S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N
            (gwKv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c))
            C1 (18 * (S.L : ℝ) ^ 2 * c)) 0 (gwCrate S N / 4 / 4) := by
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hK⟩ := gwC_single_small G hGc hG hconn h₀ hh₀
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  obtain ⟨C1, hC10, hC1⟩ := prof_lip
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((2 * h₀ + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = min cG (min (1 / 32) (a / (18 * Lr ^ 2))) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hcd]; exact lt_min hcG (lt_min (by norm_num) (by positivity))
  refine ⟨m₀, hm₀, c, hcpos, KoW, CW', Koₜ, Cₜ, C1, hC10, ?_⟩
  intro S hSh hRM21 hnn hM3 hM hR e m' hme heM he hmm hRe hr1 ΩD hD hWD q hq U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (hcd ▸ min_le_left _ _)
  have h32 : c ≤ 1 / 32 := hcd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hca : 18 * (S.L : ℝ) ^ 2 * c ≤ a := by
    have h1 : c ≤ a / (18 * Lr ^ 2) := hcd ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  -- the frame
  obtain ⟨V, hVU, hVc, hVb, -, hWT⟩ := hGlob S hSh hRM21 hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  have hSmallV' : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V (c - α₁) α₁ :=
    hSmallV.le_params (by linarith) le_rfl
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  have hsc : c - α₁ + α₁ = c := sub_add_cancel c α₁
  have hb0 : 0 ≤ gwCb S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N
      (gwKv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c))
      C1 (18 * (S.L : ℝ) ^ 2 * c) := by
    have hk : 0 ≤ max C1 (3 : ℝ) := le_max_of_le_right (by norm_num)
    have hρ := gwCrate_pos S N
    have hK0 := KcC_nonneg S N
    have hcc : 0 ≤ (S.toContSeq).c1 1 (gwCrate S N / 64) := by unfold Summation.ContSeq.c1; positivity
    unfold gwCb gwCbL projectionMixedCoefficient gwKv
    positivity
  have hHB := HB_src1_of_single V (gwC hG hM hR hme heM hD V q) (enl q 6) hb0
    (fun J => gwC_rest hme heM hD hG V q J) (fun J => gwC_cut hme heM hD hG V hq J)
    (fun J μ x hx => gwC_van hme heM hD hG V hq J μ x hx)
    (fun y₀ J m hm hJ hsupp μ x => by
      have h := hK S hSh hM3 hM hR hme heM he hmm hRe hr1 hD hq V (α₀ := c - α₁) (α₁ := α₁) (by linarith) hα₁
        (by rw [hsc]; exact h32) (by rw [hsc]; exact hca) hSmallV' hVc hVb hWT hC10 hC1 J y₀ hm hJ hsupp μ x
      rw [hsc] at h
      exact h)
  rw [gwC_loc5 hme heM hD hG hq he (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq (hm₀.trans hmm)) U V hUV]
  exact hHB

end WalkFamilies
end CoreLean

end
