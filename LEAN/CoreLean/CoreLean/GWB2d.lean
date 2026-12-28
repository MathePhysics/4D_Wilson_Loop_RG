module

public import CoreLean.WalkIsWide
public import CoreLean.GWB2c
public import CoreLean.GWG2
public import CoreLean.SupW14
public import CoreLean.SBW9

@[expose] public section

/-! # `lem:g-walks`: `𝒢_□` as a block bound in `□̃⁴`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the bound of `g_BB` on `gOp` (from the sums
`‖J‖ = Σ_μ‖J_μ‖_{∞,Δ(y')}` over all blocks, the spacing `L^{j(y)}`) as the block bound of `𝒢_□ = a₀^{-1}gOp` from
sources (`1`-forms) to sources in `□̃⁴`: `𝒢_□` reads its argument where `h_□ ≠ 0`, whose block centres lie in `□̃⁴`
(`bc_mem_enl4`); `Σ_μ‖J_μ‖_{∞,Δ(y')} ≤ 4‖J‖_{∞,Δ(y')}`; and `a_j(y) = a₀L^{j(y)}`, so the number is `4b/a₀²`.
* `hcut`, `HL_hcut`, `gwG_hcut`, `nrmB1_hcut_le`, `gwG_HB_of_BB`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse BlockCalc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

open Classical in
/-- The `1`-form cut off where `h_□` vanishes. -/
def hcut (q : Cube S hM hR) (J : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => if hWDir S hM hR hD q x = 0 then 0 else J μ x

omit [NeZero N] in
lemma HL_hcut (q : Cube S hM hR) (J : Form1 N (SequenceAverages.N0 S)) :
    HL (hWDir S hM hR hD q) (hcut hD q J) = HL (hWDir S hM hR hD q) J := by
  classical
  funext ν x
  rw [HL_apply, HL_apply]
  unfold hmul hcut
  by_cases h0 : hWDir S hM hR hD q x = 0 <;> simp [h0]

omit [NeZero N] in
lemma HL_rest (q : Cube S hM hR) (J : Form1 N (SequenceAverages.N0 S)) :
    HL (hWDir S hM hR hD q) ((sourceKind1 (N := N) (S := S)).rest (enl q 4) J) = HL (hWDir S hM hR hD q) J := by
  classical
  funext ν x
  rw [HL_apply, HL_apply]
  unfold hmul
  change ((hWDir S hM hR hD q x : ℝ) : ℂ) • (if x ∈ enl q 4 then J ν x else 0) = ((hWDir S hM hR hD q x : ℝ) : ℂ) • J ν x
  by_cases h0 : hWDir S hM hR hD q x = 0
  · simp [h0]
  · rw [if_pos (mem_enl4_of_hW hM hR hD q h0)]

/-- `𝒢_□` reads its argument through `h_□J`. -/
lemma gwG_HL {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    {J J' : Form1 N (SequenceAverages.N0 S)} (hJ : HL (hWDir S hM hR hD q) J = HL (hWDir S hM hR hD q) J') :
    gwG hG hM hR hme heM hD U q J = gwG hG hM hR hme heM hD U q J' := by
  unfold gwG
  simp only [LinearMap.comp_apply, mul_apply_eq_comp, hJ]

open Classical in
/-- **`Σ_μ‖(J')_μ‖_{∞,Δ(y')} ≤ 4‖J‖_{∞,Δ(y')}` on `□̃⁴`, and `0` off `□̃⁴`**, `J'` the cut-off form. -/
lemma nrmB1_hcut_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) (y' : Bp S) :
    nrmB1 S (hcut hD q J) y' ≤
      if y'.1 ∈ enl q 4 then 4 * (sourceKind1 (N := N) (S := S)).blk U J y' else 0 := by
  classical
  by_cases hy : y'.1 ∈ enl q 4
  · rw [if_pos hy]
    have hs : (0 : ℝ) ≤ (sourceKind1 (N := N) (S := S)).blk U J y' :=
      (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U J y'
    calc nrmB1 S (hcut hD q J) y' = ∑ μ, nrmB S (hcut hD q J μ) y' := rfl
      _ ≤ ∑ _μ : Fin 4, (sourceKind1 (N := N) (S := S)).blk U J y' := by
          refine Finset.sum_le_sum fun μ _ => nrmB_le_of hs fun x hx => ?_
          rw [src1_eq]
          refine le_trans ?_ ((norm_le_pi_norm (fun i => J i x) μ).trans
            (norm_le_supSet J (X := (blockOf y' : Set Fine)) (Finset.mem_coe.2 hx)))
          unfold hcut
          split_ifs <;> simp
      _ = 4 * (sourceKind1 (N := N) (S := S)).blk U J y' := by simp
  · rw [if_neg hy]
    refine Finset.sum_nonpos fun μ _ => le_of_eq (le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _))
    unfold hcut
    by_cases h0 : hWDir S hM hR hD q x = 0
    · simp [h0]
    · exfalso
      apply hy
      have hb := bc_mem_enl4 hD hq h0
      rwa [(SmallFieldDecay.sc_mem_blk S.toDomSeq y'.2 hx).2] at hb

open Classical in
/-- **The block bound of `𝒢_□` in `□̃⁴`** from the bound `(b, 1, κ)` of `gOp` from all blocks to blocks in `□̃⁴`. -/
theorem gwG_HB_of_BB {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Xo : Finset (Bp S)}
    (hXo : ∀ y ∈ Xo, y.1 ∈ enl q 4) {b κ : ℝ} (hb : 0 ≤ b)
    (hBB : BB (aB S) (dB S) (gOpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hWDir S hM hR hD q))
      (nrmB1 S) (nrmB S) Xo Finset.univ b 1 κ) :
    HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwG hG hM hR hme heM hD U q) (enl q 4)
      (4 * b / SequenceAverages.a0 S ^ 2) 1 κ := by
  have ha0 := SequenceAverages.a0_pos S
  have hnrm : ∀ J (y : Bp S), (sourceKind (N := N) (S := S)).blk U (gwG hG hM hR hme heM hD U q J) y ≤
      (SequenceAverages.a0 S)⁻¹ *
        nrmB S (gOpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hWDir S hM hR hD q) (hcut hD q J)) y := by
    intro J y
    rw [gwG_HL hme heM hD hG U q (HL_hcut hD q J).symm, gwG_eq_gOp hme heM hD hG U hq]
    refine (sourceKind_le_nrmB U _ y).trans ((nrmB_smul_le _ _ y).trans_eq ?_)
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  refine ⟨fun f => gwG_HL hme heM hD hG U q (HL_rest hD q f).symm, fun f y hy => ?_, fun f y hy => ?_⟩
  · have hyo : y ∉ Xo := fun h => hy (hXo y h)
    have h0 := (hBB (hcut hD q f) y).1 hyo
    refine le_antisymm ((hnrm f y).trans ?_) ((sourceKind_isBlockNorm (N := N) (S := S)).nonneg U _ y)
    rw [h0, mul_zero]
  · refine (hnrm f y).trans ?_
    by_cases hyo : y ∈ Xo
    · have h1 := (hBB (hcut hD q f) y).2 hyo
      have hsum : ∑ y' ∈ Finset.univ, Real.exp (-(κ * dB S y y')) * nrmB1 S (hcut hD q f) y' ≤
          4 * ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4),
            Real.exp (-(κ * S.dF y.1 y'.1)) * (sourceKind1 (N := N) (S := S)).blk U f y' := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun y' _ => ?_
        have hc := nrmB1_hcut_le hD hq U f y'
        have he := (Real.exp_pos (-(κ * S.dF y.1 y'.1))).le
        split_ifs at hc ⊢ with hy'
        · calc Real.exp (-(κ * dB S y y')) * nrmB1 S (hcut hD q f) y'
              ≤ Real.exp (-(κ * S.dF y.1 y'.1)) * (4 * (sourceKind1 (N := N) (S := S)).blk U f y') :=
                mul_le_mul_of_nonneg_left hc he
            _ = _ := by ring
        · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hc
      have hspace : aB S y ^ (1 : ℤ) = (SequenceAverages.a0 S)⁻¹ * WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) := by
        simp only [zpow_one, aB, WalkLocal.vectorBlockSpacing]
        field_simp
      have hS0 : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4),
          Real.exp (-(κ * S.dF y.1 y'.1)) * (sourceKind1 (N := N) (S := S)).blk U f y' :=
        Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le
          ((sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U f y')
      have hv : 0 ≤ WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) := by
        rw [zpow_one]; exact (WalkLocal.vectorBlockSpacing_pos S y.1).le
      calc (SequenceAverages.a0 S)⁻¹ *
            nrmB S (gOpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hWDir S hM hR hD q) (hcut hD q f)) y
          ≤ (SequenceAverages.a0 S)⁻¹ * (b * aB S y ^ (1 : ℤ) *
              ∑ y' ∈ Finset.univ, Real.exp (-(κ * dB S y y')) * nrmB1 S (hcut hD q f) y') :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ha0.le)
        _ ≤ (SequenceAverages.a0 S)⁻¹ * (b * aB S y ^ (1 : ℤ) *
              (4 * ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4),
                Real.exp (-(κ * S.dF y.1 y'.1)) * (sourceKind1 (N := N) (S := S)).blk U f y')) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum ?_) (inv_nonneg.2 ha0.le)
            rw [zpow_one]; unfold aB; positivity
        _ = 4 * b / SequenceAverages.a0 S ^ 2 * WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) *
              ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4),
                Real.exp (-(κ * S.dF y.1 y'.1)) * (sourceKind1 (N := N) (S := S)).blk U f y' := by
            rw [hspace]; field_simp
    · rw [(hBB (hcut hD q f) y).1 hyo, mul_zero]
      refine mul_nonneg (mul_nonneg (by positivity) ?_) (Finset.sum_nonneg fun y' _ => mul_nonneg
        (Real.exp_pos _).le ((sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U f y'))
      rw [zpow_one]; exact (WalkLocal.vectorBlockSpacing_pos S y.1).le

end WalkFamilies
end CoreLean

end
