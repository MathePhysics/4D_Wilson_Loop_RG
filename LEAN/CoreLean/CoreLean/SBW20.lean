module

public import CoreLean.SBW19
public import CoreLean.WalkClippedBlockKernel
public import CoreLean.SFOpBridge

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block bound of `ℰ_□` at the quadruples small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): `ℰ_□` has its block bound at
every pair admissible on `□̃⁹`. At a configuration small on `□̃⁹` (`smallCfg`, the domain `𝔔_w(□, 0)`), the frame `V`
of `frame_global` agrees with it on `□̃⁵`, so `ℰ_□` is the same at both (`Ecomm_loc`) and the block norms of data do
not depend on the configuration; at `V` the data of `Ecomm_BB` hold: `V` is small on `□̃⁵` (`smallCfg` on `□̃⁹`, carried
by the agreement), so the clipped frame and the unit of the local sequence (`clipped_scalar_frame_and_bonds`) and the
kernel bound of `C_□` (`clipped_cube_block_kernel`) hold; the links and the transports of the local sequence lie in
`G^c` and double at most (`frame_global`), so `π` commutes with its `Δ'_𝖺` (`DeltaS_comm_pi`).
* `smallOn_congr`, `ecommConst_nonneg`, `Ecomm_HB_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds SFBox CompressedInverse BlockCalc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- `SmallOn` reads the configuration on the bonds of the set. -/
lemma smallOn_congr {G : GaugeGroup N} {S : SeqDom} {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
    {U V : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ} (h : SmallOn G S j Q U α α₁)
    (hUV : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → V μ x = U μ x) : SmallOn G S j Q V α α₁ := by
  obtain ⟨U0, A'', A, v, hv, hA, hA'', hU, hg, hval, hdiff⟩ := h
  exact ⟨U0, A'', A, v, hv, hA, hA'', fun μ x hx hx' => (hUV μ x hx hx').trans (hU μ x hx hx'), hg, hval, hdiff⟩

omit [NeZero N] in
lemma ecommConst_nonneg (S : SeqDom) (N : ℕ) (C₁ : ℝ) : 0 ≤ ecommConst S N C₁ := by
  have hC3 : 0 ≤ max C₁ (3 : ℝ) := le_max_of_le_right (by norm_num)
  have hs := dsf0_pos S
  have hK := KcC_nonneg S N
  have hc : 0 ≤ (S.toContSeq).c1 1 (dirichletBlockRate S N) := by
    unfold Summation.ContSeq.c1; positivity
  unfold ecommConst
  dsimp only
  positivity

/-- **The block bound of `ℰ_□` at the configurations small on `□̃⁹`.** -/
theorem Ecomm_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ →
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
      ∀ {C1 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
        smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U (Ecomm hG hM hR hme heM hD q U)
          (enl q 4) (ecommConst S N C1) 0 (thetaC S N / 2) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mF, hmF, aF, haF, hFrame⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨mK, hmK, aK, haK, hKer⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨max mF mK, le_trans hmF (le_max_left _ _),
    min cG (min (1 / 32) (min (aF / (18 * Lr ^ 2)) (aK / (18 * Lr ^ 2)))),
    lt_min hcG (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), ?_⟩
  intro S hSh hRM hnn hM hR e m' hme heM he hm hRe hlRM ΩD hD hWD q hq hRMT hnT C1 hC10 hC1 U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haF' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aF := by
    have h1 : α + α₁ ≤ aF / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [← hLS]
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [le_div_iff₀ hpos] at h1
    linarith
  have haK' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aK := by
    have h1 : α + α₁ ≤ aK / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [← hLS]
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [le_div_iff₀ hpos] at h1
    linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, hVc, -, -, hWT⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  -- the clipped frame and the unit at `V`
  obtain ⟨hKV, hFr⟩ := hFrame S hSL hM hR hme heM he (le_trans (le_max_left _ _) hm) hRe' hD Fact.out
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
  -- the kernel bound of `C_□` at `V`
  have hloc := hKer S hSL hM hR hme heM he (le_trans (le_max_right _ _) hm) hRe' hD Fact.out
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haK' q hq hSmallV
  -- the transports and the commutation of `π` for the local sequence at `V`
  have hWT' : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
        ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ :=
    fun y hy x _ Z => (hWT y hy x).2 Z
  have hcommT := DeltaS_comm_pi (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG V
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) (fun μ x Z => proj_Ad hG (hVc μ x) Z)
    (fun y hy x _ Z => proj_Ad hG (hWT y hy x).1 Z)
  have hBB := Ecomm_BB hG hM hR hme heM hD V q hq hC10 hC1 hlRM ⟨F⟩ hKV' hWT' hcommT hloc
  have hHB := Ecomm_HB_of_BB hG hM hR hme heM hD q V (ecommConst_nonneg S N C1) hBB
  rw [Ecomm_loc hme heM hD hG hq he hRMT hnT U V fun μ x h1 h2 => (hVU μ x h1 h2).symm]
  exact hHB

end WalkFamilies
end CoreLean

end
