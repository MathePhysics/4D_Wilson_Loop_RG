module

public import CoreLean.GP1

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒵^P_□` in `□̃⁶`, its locality, and the bound at small configurations

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). From the single-data bound `gwZP_single`:
`𝒵^P_□` reads its data on `□` (the factor `χ`), its values vanish on the blocks whose centres lie outside `□̃⁶`
(`Zq_vanish_far`), and the data sum is that of the single data. It reads `𝐔` on the bonds of `□̃⁵` (`Zop_loc`,
`Gqa_loc`, and `Q'^*χ` as for `𝒜_□`). At a configuration small on `□̃⁹` the frame of `frame_global` and the frame of the
local sequence (`cube_fine_ops_U`, rate `δ_sf,0`) give the inputs of `gwZP_HB_frame`.
* `gwZP_HB_frame`, `Qsd_inC_loc`, `gwZP_loc`, `gwZP_HB_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

open scoped Classical in
/-- **The block bound of `𝒵^P_□` in `□̃⁶`**, `(zPConst, 0, (7/16)δ)`, from data into sources, at a configuration with
the frame data. -/
theorem gwZP_HB_frame (he : 1 ≤ e) (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
    (B : Fin 4 → Fine → Mat) (u : Fine → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B) α₁
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))) η
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ)
    (hGp : Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) =
      SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u *
        Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
              (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)))
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) *
        SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => (u x)⁻¹)) :
    HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind V (gwZP hme heM hD hq V) (enl q 6)
      (zPConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4)) δ) 0 (7 / 8 * δ / 2) := by
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hTd
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ : 0 ≤ δ := H.hδ0.le
  have hBs : 0 ≤ Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := mul_nonneg (Real.sqrt_nonneg _) hcn.1
  have hK0 : 0 ≤ zPConst S (Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) δ := by
    unfold zPConst; positivity
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · have hh : hmulL (inC hM hR (q := q)) f =
        hmulL (inC hM hR (q := q)) ((pointDataKind (N := N) (S := S)).rest (enl q 6) f) := by
      funext z
      change ((inC hM hR (q := q) z : ℝ) : ℂ) • f z =
        ((inC hM hR (q := q) z : ℝ) : ℂ) • (if z ∈ enl q 6 then f z else 0)
      by_cases h0 : inC hM hR (q := q) z = 0
      · rw [h0]; simp
      · rw [if_pos (inC_mem_enl6 h0)]
    show (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V)
        (Qsd S V (hmulL (inC hM hR (q := q)) f)) =
      (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V)
        (Qsd S V (hmulL (inC hM hR (q := q)) ((pointDataKind (N := N) (S := S)).rest (enl q 6) f)))
    rw [hh]
  · refine le_antisymm ((sourceKind_le_nrmB V _ y).trans (nrmB_le_of le_rfl fun x hx => ?_)) (supSet_nonneg _ _)
    have hbx : bc S.toDomSeq x ∉ enl q 6 := by rw [bc_of_mem_blk S.toDomSeq y.2 hx]; exact hy
    rw [gwZP_apply hme heM hD hq V, Zq_vanish_far hme heM hD he hq V
      (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Qsd S V (hmulL (inC hM hR (q := q)) f)))
      (fun z hz => Gp'_supp T V (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) _ hz) hbx, norm_zero]
  · refine (sourceKind_le_nrmB V _ y).trans ?_
    rw [gwZP_single_sum hme heM hD hq V f]
    refine (nrmB_sum_le _ _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun y' _ => ?_
    by_cases h6 : y'.1 ∈ enl q 6
    · rw [if_pos h6, zpow_zero, mul_one]
      exact gwZP_single hme heM hD hM3 hq V hU hWS hWT hRM2 hR1 B u hu H hGp y' (f y'.1) y
    · rw [ite_eq_right_iff.2 (fun h => absurd h h6)]
      have h0 : inC hM hR (q := q) y'.1 = 0 := by
        by_contra h
        exact h6 (inC_mem_enl6 h)
      rw [gwZP_single_zero hme heM hD hq V y'.1 (f y'.1) h0]
      exact nrmB_le_of le_rfl fun x _ => by simp

/-- **`Q'^*χ` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma Qsd_inC_loc {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) (f : Fine → Mat) :
    Qsd S U (hmulL (inC hM hR (q := q)) f) = Qsd S U' (hmulL (inC hM hR (q := q)) f) := by
  funext x
  by_cases hx : bc S.toDomSeq x ∈ enl q 4
  · exact Qsd_congr_at hnn _ hUU x (fun z hz => ball_enl5 hD hq hx z hz)
  · have h0 : inC hM hR (q := q) (bc S.toDomSeq x) = 0 := by
      by_contra h
      exact hx (inC_mem_enl4 h)
    rw [Qsd_val, Qsd_val]
    change Ad _ (((inC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ) • f (bc S.toDomSeq x)) =
      Ad _ (((inC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ) • f (bc S.toDomSeq x))
    rw [h0]; simp [Ad]

/-- **`𝒵^P_□` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma gwZP_loc {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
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
    gwZP hme heM hD hq U = gwZP hme heM hD hq U' := by
  refine LinearMap.ext fun f => ?_
  show Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U (Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U
      (Qsd S U (hmulL (inC hM hR (q := q)) f))) =
    Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' (Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U'
      (Qsd S U' (hmulL (inC hM hR (q := q)) f)))
  rw [Gqa_loc hme heM hD hq he hRMT hnT U U' hUU, Qsd_inC_loc hD hq hnn U U' hUU f]
  exact Zop_loc hme heM hD hq he hnn hRMT hnT U U' hUU _
    fun x hx => Gqaop_supp hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' _ hx

end WalkFamilies
end CoreLean

end
