/-
The block bound of the local block inverse `C_□` of a cube of the walks (BALABAN_CORE.tex, the proof of the statements of
`thm:walks` on the block inverse: "`h_□C_□h_□` has the block bound `(B_sf, -4, δ)` … by `lem:cube-small-field`(iii) and
`thm:propagators`(vii) for the local sequence"), on the fine model, at the walk configuration `𝐔`: with `𝐔 = V^u` on the
bonds near the Dirichlet domain `Ω_D^□` of the local sequence, `V = e^{i truncD B}`, the local block inverse at `𝐔` is
that at `V^u` (`blockInvD_local`, the averages being local, `Qpseq_local'`), which is `V`'s conjugated by `u`
(`blockInvD_gauge_loc`, the cone condition by `QGood_torus`), whose kernel is that of `blockInv_kernel_dir` in the frame
of the cube (`ScalarHyp` of `cube_fine_ops_U`).

* `truncD_lieC`, `local_C_kernel`.
-/
module

public import CoreLean.WalkBlockCoinc
public import CoreLean.SFDirichletBlock
public import CoreLean.SFDirichletCov
public import CoreLean.SFCovDischarge

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The truncation of a field with values in `𝔤^c` has values in `𝔤^c`. -/
lemma truncD_lieC {G : GaugeGroup N} {T : SeqDom} {ΩD : Set (Site (SequenceAverages.N0 T))}
    {B : Fin 4 → Site (SequenceAverages.N0 T) → Mat} (hBc : ∀ μ x, B μ x ∈ G.lieC) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    truncD T ΩD B μ x ∈ G.lieC := by
  classical
  unfold truncD
  split_ifs
  · exact hBc μ x
  · exact ⟨0, G.zero_mem_lie, 0, G.zero_mem_lie, by simp⟩

open scoped Classical in
/-- **The kernel of the local block inverse at the walk configuration.** -/
theorem local_C_kernel (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
      (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q),
      SequenceAverages.hS S = h₀ → G.carrier ≤ G.complexified → MCond (cubeT hM hR hq hme heM) N → 2 ≤ e →
      ∀ (U : Config N (SequenceAverages.N0 S)) (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
        (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) → (∀ μ x, B μ x ∈ G.lieC) →
      ∀ {α₁ η : ℝ},
        ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          η (cubeD (S := S) hM hR hq hme heM) (dsf0 (cubeT hM hR hq hme heM)) →
        (∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
          U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z) →
        CTd (cubeT hM hR hq hme heM) N (dsf0 (cubeT hM hR hq hme heM)) α₁ η *
            ((cubeT hM hR hq hme heM).toContSeq).c1 (1 / 2) (1 / 32 * dsf0 (cubeT hM hR hq hme heM)) ≤
          ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 →
        α₁ * (cubeT hM hR hq hme heM).L < c →
        ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
          hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
              (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
            ((SequenceAverages.a0 (cubeT hM hR hq hme heM)) ^ 4)⁻¹ *
              (((((cubeT hM hR hq hme heM).L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc
                  (ptOfBP (cubeT hM hR hq hme heM) b))) : ℝ)⁻¹ *
              (2 / ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 *
                Real.exp (-(min (1 / 64 * dsf0 (cubeT hM hR hq hme heM)) (min (1 / 4 * dsf0 (cubeT hM hR hq hme heM) / 2)
                  (((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 * (1 / 4 * dsf0 (cubeT hM hR hq hme heM)) /
                  (6 * (kappaB (cubeT hM hR hq hme heM) N (dsf0 (cubeT hM hR hq hme heM)) + 1) *
                    (((cubeT hM hR hq hme heM).toContSeq).c1 (1 / 2) (1 / 8 * dsf0 (cubeT hM hR hq hme heM)) + 1))))) *
                  (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
                    (ptOfBP (cubeT hM hR hq hme heM) b')) * hs Z)) := by
  obtain ⟨cK, hcK, hK⟩ := blockInv_kernel_dir h₀ hh₀ G hGc hG
  obtain ⟨cQ, hcQ, hQG⟩ := QGood_torus h₀ hh₀ G hGc hN
  refine ⟨min cK cQ, lt_min hcK hcQ, ?_⟩
  intro S hM hR e m' hme heM q hq hSh hGG hMC he U B u huG hBc α₁ η H hbond hsmallT hαc b b' Z
  set V := cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) with hVd
  have hShT : SequenceAverages.hS (cubeT hM hR hq hme heM) = h₀ := hSh
  have hU1 : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU1 x)]; linarith [norm_nonneg Z]
  have hW := cubeDir_wide hM hR hme heM (r := 0) hq he
  have hD : ∀ x, (cubeT hM hR hq hme heM).ef x ∈ (cubeT hM hR hq hme heM).Ω 1 → x ∈ cubeD (S := S) hM hR hq hme heM := fun x hx => (hW.hwide x hx).1
  have hUD : ∀ μ x, x ∈ cubeD (S := S) hM hR hq hme heM → x + unit _ μ ∈ cubeD (S := S) hM hR hq hme heM →
      U μ x = V.gauge u μ x := fun μ x hx _ => hbond μ x (mem_nearD_of_mem hx)
  have hQp := Qpseq_local' (S := (cubeT hM hR hq hme heM)) hMC.hRM2' hMC.hn hD hW hUD
  have hC1 := blockInvD_local (S := (cubeT hM hR hq hme heM)) hG hbond hQp 1
  have hY := hQG (cubeT hM hR hq hme heM) hShT hMC.hRM2' hMC.hn H.hX H.hα0 (hαc.trans_le (min_le_right _ _)).le
  set μ : SequenceIndex.BPt (cubeT hM hR hq hme heM) → Mat := fun y => Ad (SFCov.uB (cubeT hM hR hq hme heM) u y)⁻¹ ((Pi.single b' Z : SequenceIndex.BPt (cubeT hM hR hq hme heM) → Mat) y) with hμd
  have hgauge := blockInvD_gauge_loc (S := (cubeT hM hR hq hme heM)) hG V u huc hu2 hY 1 (cubeD (S := S) hM hR hq hme heM) μ
  have hμ : (fun y => Ad (SFCov.uB (cubeT hM hR hq hme heM) u y) (μ y)) = Pi.single b' Z := funext fun y => by
    simp only [hμd]
    have := Ad_inv_Ad (SFCov.uB (cubeT hM hR hq hme heM) u y)⁻¹ ((Pi.single b' Z : SequenceIndex.BPt (cubeT hM hR hq hme heM) → Mat) y)
    rwa [inv_inv] at this
  have hμ' : μ = Pi.single b' (Ad (SFCov.uB (cubeT hM hR hq hme heM) u b')⁻¹ Z) := funext fun y => by
    simp only [hμd]
    by_cases hy : y = b'
    · subst hy; simp
    · simp [Pi.single_eq_of_ne hy, Ad]
  rw [hC1]
  unfold blockInvD
  have key := congrFun ((congrArg (⇑(CompressedInverse.cinv (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
    (CompressedInverse.Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) (V.gauge u) 1
      (cubeD (S := S) hM hR hq hme heM)) (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) (V.gauge u))
      (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) (V.gauge u))))) hμ).symm.trans hgauge) b
  refine le_trans (le_of_eq (congrArg hs key)) ?_
  have hub : ∀ y, ((SFCov.uB (cubeT hM hR hq hme heM) u y : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun y => hU1 _
  show hs (Ad (SFCov.uB (cubeT hM hR hq hme heM) u b) _) ≤ _
  rw [hs_Ad_unitary (hub b), hμ']
  refine (hK (cubeT hM hR hq hme heM) hShT hMC.hRM2' hMC.hn hGG (cubeD (S := S) hM hR hq hme heM) H hMC.hRMb hMC.hRMs4 hsmallT
    (truncD_lieC hBc) (hαc.trans_le (min_le_left _ _)) b b' _).trans (le_of_eq ?_)
  rw [hs_Ad_unitary (SupportCont.unitary_inv (hub b'))]

end WalkLocal
end CoreLean

end
