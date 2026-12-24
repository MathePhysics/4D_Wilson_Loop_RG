/-
`lem:domain-difference`(ii) of BALABAN_CORE.tex on the fine model: for a `0`-form `F` which vanishes outside the
Dirichlet domain `Ω_D^□` of the local sequence of `□`, `G'F - G'_□F = -G'Z_□G'_□F` with
`Z_□w = Δ'_𝖺w - Π_{Ω_D^□}Δ'_{𝖺,□}w` (the core's `Z_□`: the difference at the sites of `Ω_D^□`, `Δ'_𝖺w` elsewhere),
because `Π_{Ω_D^□}Δ'_{𝖺,□}G'_□F = F` (`P_T_cinv`); and `Z_□w` vanishes at the sites within `3sM` of the centre of `□`,
where the two operators agree (`agree`, `sc_local_eq`, `DeltaS_local_eq`).

* `Zq`, `domain_diff_ii`, `Zq_zero_near`.
-/
module

public import CoreLean.WalkKerC

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **`Z_□w = Δ'_𝖺w - Π_{Ω_D^□}Δ'_{𝖺,□}w`.** -/
def Zq (U : Config N (SequenceAverages.N0 S)) (w : Site (SequenceAverages.N0 S) → Mat) :
    Site (SequenceAverages.N0 S) → Mat :=
  fun x => DeltaS S.toDomSeq U (Wf S U) w x -
    piD (cubeD (S := S) hM hR hq hme heM)
      (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w) x

/-- **`lem:domain-difference`(ii)**: `G'F - G'_□F = -G'Z_□G'_□F` for `F` vanishing outside `Ω_D^□`. -/
theorem domain_diff_ii [NeZero N] (U : Config N (SequenceAverages.N0 S))
    (hK : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR hq hme heM))
      (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U))))
    (hΔ : IsUnit (DeltaC S U)) (F : Site (SequenceAverages.N0 S) → Mat)
    (hF : ∀ x, x ∉ cubeD (S := S) hM hR hq hme heM → F x = 0) :
    Ring.inverse (DeltaC S U) F -
        @id (Site (SequenceAverages.N0 S) → Mat)
          (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) F) =
      -(Ring.inverse (DeltaC S U) (Zq hM hR hq hme heM U
        (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
          (cubeD (S := S) hM hR hq hme heM) F))) := by
  classical
  set Ginv := Ring.inverse (DeltaC S U) with hGinv
  set w : Site (SequenceAverages.N0 S) → Mat := Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
    (cubeD (S := S) hM hR hq hme heM) F with hw
  have hinv : ∀ v, Ginv (DeltaC S U v) = v := fun v => by
    have h1 := Ring.inverse_mul_cancel _ hΔ
    have := congrArg (fun T : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat) => T v) h1
    simpa using this
  have hP := piD_idem (N := N) (cubeD (S := S) hM hR hq hme heM)
  have h1 := CompressedInverse.P_T_cinv hP hK F
  have hPF : piD (N := N) (cubeD (S := S) hM hR hq hme heM) F = F := by
    funext x
    rw [piD_apply]
    split_ifs with hx
    · rfl
    · exact (hF x hx).symm
  have hD : DeltaC S U w = F + Zq hM hR hq hme heM U w := by
    funext x
    have e1 : piD (N := N) (cubeD (S := S) hM hR hq hme heM)
        (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w) = F := by
      rw [← hPF]; exact h1
    simp only [Zq, Pi.add_apply, DeltaC_apply, e1]
    abel
  calc Ginv F - w = Ginv F - Ginv (DeltaC S U w) := by rw [hinv]
    _ = Ginv F - Ginv (F + Zq hM hR hq hme heM U w) := by rw [hD]
    _ = -(Ginv (Zq hM hR hq hme heM U w)) := by rw [map_add]; abel

include hq in
/-- **`Z_□w` vanishes at the sites within `3sM` of the centre of `□`.** -/
theorem Zq_zero_near [NeZero N] (U : Config N (SequenceAverages.N0 S)) (w : Site (SequenceAverages.N0 S) → Mat)
    {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    Zq hM hR hq hme heM U w x = 0 := by
  have hWc := isWalkCube_of_InD hM hR hq
  have hs := sM_pos (S := S) q.1
  have hxD : x ∈ cubeD (S := S) hM hR hq hme heM := by
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hq).ρ 0
    have : (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 = (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) *
        ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
    rw [this]
    have h0 : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
    push_cast at h0 ⊢
    linarith
  have hsc : (cubeT hM hR hq hme heM).toDomSeq.sc x = S.toDomSeq.sc x :=
    sc_local_eq (cubeLoc hM hR hme heM (r := 0) hq) fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc
      x (hx.trans (by push_cast; linarith)) n
  have e1 : piD (N := N) (cubeD (S := S) hM hR hq hme heM)
      (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w) x =
      DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w x :=
    (piD_apply (N := N) (n := SequenceAverages.N0 S) (cubeD (S := S) hM hR hq hme heM)
      (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w) x).trans (if_pos hxD)
  have e2 := DeltaS_local_eq (cubeLoc hM hR hme heM (r := 0) hq) U w hsc
  unfold Zq
  exact sub_eq_zero.2 (e2.symm.trans e1.symm)

end WalkLocal
end CoreLean

end
