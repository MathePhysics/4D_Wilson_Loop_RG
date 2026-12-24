module

public import CoreLean.GQ1

@[expose] public section

/-! # `lem:g-walks`: `𝒬¹_□` at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). `𝒬¹_□ = Q'^*χ_□C_□χ` reads the configuration on
the bonds of `□̃⁵`: `C_□` does (`localInv_loc`), and `Q'^*` at a site whose block centre lies in `□̃⁴` reads the
transports within that block (`Qsd_congr_at`, `ball_enl5`), while at the other sites its argument vanishes. At a
configuration small on `□̃⁹` the frame `V` of `frame_global` agrees with it on `□̃⁵`, the kernel bound of `C_□` holds at
`V` (`clipped_cube_block_kernel`), and the inverse transports of `V` at most double the norms; `gwQ1_HB` gives the block
bound `(2√N K_C a₀⁴, −4, θ_C)` in `□̃⁴`, as for `𝒬_□` (`IQ_HB_adm`).
* `gwQ1_loc`, `gwQ1_HB_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse Transports BlockCalc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **`𝒬¹_□` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma gwQ1_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    gwQ1 hme heM hD hG U q = gwQ1 hme heM hD hG U' q := by
  classical
  have hA : gwQ1A hme heM hD hG U q = gwQ1A hme heM hD hG U' q := by
    unfold gwQ1A
    rw [localInv_loc hme heM hD hG hq he hRMT hnT U U' hUU]
  refine LinearMap.ext fun f => ?_
  change Qsd S U (gwQ1A hme heM hD hG U q f) = Qsd S U' (gwQ1A hme heM hD hG U' q f)
  rw [hA]
  set g : Fine → Mat := gwQ1A hme heM hD hG U' q f
  funext x
  by_cases hx : bc S.toDomSeq x ∈ enl q 4
  · exact Qsd_congr_at hnn g hUU x (fun z hz => ball_enl5 hD hq hx z hz)
  · have hg : g (bc S.toDomSeq x) = 0 := by
      have h0 : chiC hM hR (q := q) (bc S.toDomSeq x) = 0 := by
        by_contra h
        apply hx
        have := chiC_near hM hR (q := q) _ h
        have hs := sM_pos (S := S) q.1
        show dist (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
        push_cast; linarith
      change gwQ1A hme heM hD hG U' q f (bc S.toDomSeq x) = 0
      rw [gwQ1A_apply hme heM hD hG U' hq]
      change (chiC hM hR (q := q) (bc S.toDomSeq x) : ℂ) • _ = 0
      rw [h0]; simp
    rw [Qsd_val, Qsd_val, hg]
    simp [Ad]

/-- **The block bound of `𝒬¹_□` in `□̃⁴` at the configurations small on `□̃⁹`.** -/
theorem gwQ1_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {q : Cube S hM hR}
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
        HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (gwQ1 hme heM hD hG U q)
          (enl q 4) (2 * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)) (-4) (thetaC S N) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mK, hmK, aK, haK, hKer⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨mK, hmK, min cG (min (1 / 32) (aK / (18 * Lr ^ 2))),
    lt_min hcG (lt_min (by norm_num) (by positivity)), ?_⟩
  intro S hSh hRM hnn hM hR e m' hme heM he hm hRe hD q hq hRMT hnT U α α₁ hα hα₁ hc hU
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
  have hloc := hKer S hSL hM hR hme heM he hm hRe' hD (wideDom_univ S)
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haK' q hq hSmallV
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hloc
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  have hQ := gwQ1_HB hme heM hD hG V (KcC_nonneg S N) (thetaC_pos S N).le hq hloc
    (fun y _ x Z => ((hWS y.1 y.2 x).2 Z).2)
  rw [gwQ1_loc hme heM hD hG hq he hnn hRMT hnT U V hUV]
  exact hQ

end WalkFamilies
end CoreLean

end
