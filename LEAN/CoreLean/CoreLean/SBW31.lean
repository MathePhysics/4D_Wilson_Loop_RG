module

public import CoreLean.SBW30
public import CoreLean.SBW18

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block bound of `𝒵'_□` at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9937). As for `𝒵_□` (`Z1_HB_adm`):
the frame `V` of `frame_global` agrees with the configuration on `□̃⁵` and has the global data; at `V` the frame of the
local sequence (`cube_fine_ops_U`) gives the inputs of `local_value`, `clipped_cube_block_kernel` the kernel bound of
`C_□`, `clipped_scalar_frame_and_bonds` the clipped frame and the unit of the local operator for the second `G'_□`, and
`DeltaS_comm_pi` the commutation of `π` with the local `Δ'_𝖺`. The summations at the rate `θ_C/2` in the blocks of the
sequence and of the local sequence follow from `r₁(1, θ_C/8) ≤ L^e`, which is the condition `r₁ ≤ RM` of the local
sequence. `𝒵'_□` reads `□̃⁵` (`Z2_loc`).
* `Z2_HB_adm`: HasBlockBound of `𝒵'_□` in `□̃⁶`, `(z2Const, -2, θ_C/4)`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal CompressedInverse SequenceAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The block bound of `𝒵'_□` at the configurations small on `□̃⁹`**: in `□̃⁶`, from data into sources,
`(z2Const, -2, θ_C/4)` with `C_l = √N C_v`, `b_E = N^{3/2}K_Ca₀⁴`, `c = c₁(1/2, θ_C)`, `c_T = c₁(1, θ_C/8)` and
`B_l = √N max(0, C_val)`. -/
theorem Z2_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) →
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
        HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U
          (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
            Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
              Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U :
              Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (enl q 6)
          (z2Const S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
            (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N)) (-2) (thetaC S N / 2 / 2) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mK, hmK, aK, haK, hKer⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨mC, hmC, aC, KoW, CW', haC, hcube⟩ := cube_fine_ops_U G hGc hG (NeZero.pos N) hconn (2 * h₀ + 1) hL3
  obtain ⟨mF, hmF, aF, haF, hFrame⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨max mK (max mC mF), le_trans hmK (le_max_left _ _),
    min cG (min (1 / 32) (min (aK / (18 * Lr ^ 2)) (min (aC / (18 * Lr ^ 2)) (aF / (18 * Lr ^ 2))))),
    lt_min hcG (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))), ?_⟩
  intro S hSh hM3 hRM hnn hM hR e m' hme heM he hm hRe hlRM hD q hq hRMT hnT U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hpos : 0 < 18 * Lr ^ 2 := by positivity
  have haK' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aK := by
    have h1 : α + α₁ ≤ aK / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have haC' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aC := by
    have h1 : α + α₁ ≤ aC / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have haF' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aF := by
    have h1 : α + α₁ ≤ aF / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hR1 : 1 ≤ S.R := by have := S.Lpos; omega
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
    nlinarith
  have hmK' : mK ≤ m' := le_trans (le_max_left _ _) hm
  have hmC' : mC ≤ m' := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hmF' : mF ≤ m' := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hm
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, hVc, hVb, hWS, hWT⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  -- the kernel bound of `C_□` at `V`
  have hloc := hKer S hSL hM hR hme heM he hmK' hRe' hD (wideDom_univ S)
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haK' q hq hSmallV
  -- the frame of the local sequence at `V`
  obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, -⟩ := hcube S hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)
    (by norm_num) he hSL hmC' hRe' V α α₁ hα hα₁ h32 haC' hSmallV
  have hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  -- the clipped frame and the unit of the local operator at `V`
  obtain ⟨hKV, hFr⟩ := hFrame S hSL hM hR hme heM he hmF' hRe' hD (wideDom_univ S)
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haF' q hq hSmallV
  obtain ⟨F, -⟩ := hFr
  have hKV' : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V))) := by
    have hop : scalarCubeOp hM hR hme heM hD V q =
        (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) := by
      simp only [scalarCubeOp, dite_eq_left hq]
    rw [hop] at hKV
    exact hKV
  have hcommT := DeltaS_comm_pi (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG V
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) (fun μ x Z => proj_Ad hG (hVc μ x) Z)
    (fun y hy x _ Z => proj_Ad hG (hWT y hy x).1 Z)
  -- the summations at the rate `θ_C/2`
  have hθ := thetaC_pos S N
  have hr := r1_half_le S N (by omega : e ≤ S.mM) hR1 hlRM
  have hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(thetaC S N / 2 * dB S y z)) ≤
      (S.toContSeq).c1 (1 / 2) (thetaC S N) := fun y => by
    have e : ∀ z : Bp S, Real.exp (-(thetaC S N / 2 * dB S y z)) =
        Real.exp (-(1 / 2 * thetaC S N * S.dF y.1 z.1)) := fun z => by
      show Real.exp (-(thetaC S N / 2 * S.dF y.1 z.1)) = _
      congr 1; ring
    simp only [e]
    rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(1 / 2 * thetaC S N * S.dF y.1 z)))]
    exact S.summation_fine (by norm_num) hθ hr y.2
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (thetaC S N) := by unfold Summation.ContSeq.c1; positivity
  have hη : 0 < dirichletBlockRate S N := div_pos hθ (by norm_num)
  have hTRM : ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toContSeq).r1 1 (dirichletBlockRate S N) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) := by
    have hm : (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM = S.L ^ e := by
      change S.L ^ (e - m') * S.L ^ m' = S.L ^ e
      rw [← pow_add]
      congr 1
      omega
    rw [hm, r1_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM]
    exact hlRM
  have hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
      ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
        Real.exp (-(thetaC S N / 2 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤
          (S.toContSeq).c1 1 (dirichletBlockRate S N) := fun y =>
    (CoreLean.WalkLocal.block_sum_of_rate_le (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hη
      (by unfold dirichletBlockRate; linarith) hTRM y).trans_eq
      (c1_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM _ _)
  have hcT : 0 ≤ (S.toContSeq).c1 1 (dirichletBlockRate S N) := by unfold Summation.ContSeq.c1; positivity
  -- the bound at `V`
  have hHB : HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind V
      (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Q1op hG hM hR hme heM hD q V :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (enl q 6)
      (z2Const S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (dsf0 S) (Csc S N)
          (4 * N * (S.L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
        ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
        (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N)) (-2) (thetaC S N / 2 / 2) :=
    Z2_HB_frame hG hM hR hme heM hD (by omega) hM3 hq V hVb hVc (fun y hy x Z => (hWS y hy x).2 Z)
      (fun y hy x => (hWS y hy x).1) (fun y hy x Z => (hWT y hy x).2 Z) (fun y hy x => (hWT y hy x).1)
      ⟨F⟩ hKV' hcommT hRM2 hR1 (KcC_nonneg S N) hθ.le hc1 hcT (fun _ => hloc)
      B u hu (δ := dsf0 S) H hGp (thetaC_le_dsf0 S N) (thetaC_le_dsf0 S N) hsum hsumT
  rw [Cv_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM] at hHB
  rw [Z2_loc hme heM hD hG hq he hnn hRMT hnT U V fun μ x h1 h2 => (hVU μ x h1 h2).symm]
  exact hHB

end WalkFamilies
end CoreLean

end
