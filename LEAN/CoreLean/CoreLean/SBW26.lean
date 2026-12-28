module

public import CoreLean.ClippedCubeFineOps
public import CoreLean.SBW25
public import CoreLean.SBW20

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block bound of `𝒵_□` at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933). At a configuration small on
`□̃⁹` the bound of `Z1_HB_frame` holds: the frame `V` of `frame_global` agrees with the configuration on `□̃⁵` and has the
global data; at `V` the frame of the local sequence (`clipped_cube_fine_ops_U`) gives the inputs of `local_value`, and
`clipped_cube_block_kernel` the kernel bound of `C_□` at the rate `θ_C ≤ δ_sf/64`; the summation at the rate `θ_C/2`
follows from `r₁(1, θ_C/8) ≤ L^e`. `𝒵_□` reads `□̃⁵` (`Z1_loc`), and the block norms of data and sources do not depend
on the configuration.
* `thetaC_le_dsf0`, `r1_half_le`, `Z1_HB_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal CompressedInverse SequenceAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- `θ_C ≤ (7/8)δ_sf`. -/
lemma thetaC_le_dsf0 (S : SeqDom) (N : ℕ) : thetaC S N ≤ 7 / 8 * dsf0 S := by
  have h1 : thetaC S N ≤ 1 / 64 * dsf0 S := by unfold thetaC; exact min_le_left _ _
  have h2 : 0 < dsf0 S := dsf0_pos S
  linarith

omit [NeZero N] in
/-- `r₁(1/2, θ_C) ≤ RM` from `r₁(1, θ_C/8) ≤ L^e` and `e ≤ m`. -/
lemma r1_half_le (S : SeqDom) (N : ℕ) {e : ℕ} (he : e ≤ S.mM) (hR1 : 1 ≤ S.R)
    (hl : (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ)) :
    (S.toContSeq).r1 (1 / 2) (thetaC S N) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
  have hθ := thetaC_pos S N
  have h1 : (S.toContSeq).r1 (1 / 2) (thetaC S N) ≤ (S.toContSeq).r1 1 (dirichletBlockRate S N) := by
    unfold Summation.ContSeq.r1 dirichletBlockRate
    refine max_le_max le_rfl (div_le_div_of_nonneg_left ?_ (mul_pos one_pos (div_pos hθ (by norm_num))) (by linarith))
    have := Real.log_natCast_nonneg (S.toContSeq).L
    linarith
  refine h1.trans (hl.trans ?_)
  exact_mod_cast (Nat.pow_le_pow_right S.Lpos he).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- **The block bound of `𝒵_□` at the configurations small on `□̃⁹`**: in `□̃⁶`, from data into sources,
`(zConst, -4, θ_C/4)` with `C_l = √N C_v`, `b_E = N^{3/2}K_Ca₀⁴` and `c = c₁(1/2, θ_C)`. -/
theorem Z1_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) →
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
        HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U
          (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
            Gqaop hM hR hme heM hD hq U * Q1op hG hM hR hme heM hD q U :
              Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (enl q 6)
          (zConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) (thetaC S N)) (-4) (thetaC S N / 2 / 2) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mK, hmK, aK, haK, hKer⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨mC, hmC, aC, KoW, CW', haC, hcube⟩ := clipped_cube_fine_ops_U G hGc hG (NeZero.pos N) hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨max mK mC, le_trans hmK (le_max_left _ _),
    min cG (min (1 / 32) (min (aK / (18 * Lr ^ 2)) (aC / (18 * Lr ^ 2)))),
    lt_min hcG (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), ?_⟩
  intro S hSh hM3 hRM hnn hM hR e m' hme heM he hm hRe hlRM ΩD hD hWD q hq hRMT hnT U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haK' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aK := by
    have h1 : α + α₁ ≤ aK / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [← hLS]
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [le_div_iff₀ hpos] at h1
    linarith
  have haC' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aC := by
    have h1 : α + α₁ ≤ aC / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [← hLS]
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [le_div_iff₀ hpos] at h1
    linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hR1 : 1 ≤ S.R := by have := S.Lpos; omega
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
    nlinarith
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, -, hVb, hWS, hWT⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  -- the kernel bound of `C_□` at `V`
  have hloc := hKer S hSL hM hR hme heM he (le_trans (le_max_left _ _) hm) hRe' hD Fact.out
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haK' q hq hSmallV
  -- the frame of the local sequence at `V`
  obtain ⟨B, u, huG, -, -, -, hGp, H, -⟩ := hcube S hM hR hme heM hD Fact.out hq
    he hSL (le_trans (le_max_right _ _) hm) hRe' V α α₁ hα hα₁ h32 haC' hSmallV
  have hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  -- the summation at the rate `θ_C/2`
  have hr := r1_half_le S N (by omega : e ≤ S.mM) hR1 hlRM
  have hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(thetaC S N / 2 * dB S y z)) ≤
      (S.toContSeq).c1 (1 / 2) (thetaC S N) := fun y => by
    have e : ∀ z : Bp S, Real.exp (-(thetaC S N / 2 * dB S y z)) =
        Real.exp (-(1 / 2 * thetaC S N * S.dF y.1 z.1)) := fun z => by
      show Real.exp (-(thetaC S N / 2 * S.dF y.1 z.1)) = _
      congr 1; ring
    simp only [e]
    rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(1 / 2 * thetaC S N * S.dF y.1 z)))]
    exact S.summation_fine (by norm_num) (thetaC_pos S N) hr y.2
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (thetaC S N) := by unfold Summation.ContSeq.c1; positivity
  -- the bound at `V`
  have hHB : HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind V
      (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM hD hq V * Q1op hG hM hR hme heM hD q V :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (enl q 6)
      (zConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (dsf0 S) (Csc S N)
          (4 * N * (S.L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
        ((S.toContSeq).c1 (1 / 2) (thetaC S N)) (thetaC S N)) (-4) (thetaC S N / 2 / 2) :=
    Z1_HB_frame hG hM hR hme heM hD (by omega) hM3 hq V hVb (fun y hy x Z => (hWS y hy x).2 Z)
      (fun y hy x Z => (hWT y hy x).2 Z) hRM2 hR1 (KcC_nonneg S N) (thetaC_pos S N).le hc1 (fun _ => hloc)
      B u hu (δ := dsf0 S) H hGp (thetaC_le_dsf0 S N) hsum
  rw [Cv_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM] at hHB
  rw [Z1_loc hme heM hD hG hq he hnn hRMT hnT U V fun μ x h1 h2 => (hVU μ x h1 h2).symm]
  exact hHB

end WalkFamilies
end CoreLean

end
