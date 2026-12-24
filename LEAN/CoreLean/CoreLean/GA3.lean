module

public import CoreLean.GA2

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒜_{□,κ}` in `□̃⁶` at a configuration with the frame data

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). From the single-data bound `gwA_single`:
* `𝒜_{□,κ}` reads its data on `□ ⊆ □̃⁶` (the factor `χ`);
* its values vanish at the sites outside the neighbourhood of the Dirichlet domain of the cube (`Dfw_Gp'_off`), which
  lies in `□̃⁵`, so at the blocks whose centres lie outside `□̃⁶` (`nearD_cubeDir_mem`, `bc_mem_enl6_of_enl5`);
* at a site `x` of the block of `y ∈ □̃⁶`, `L^{j^□(x)} ≤ L^{j+1} ≤ L²L^{j(y)}` (`cubeT_sc_le`, `sc_ge_of_near`) and
  `d(y, y') ≤ d(y^□(x), y') + 4` (`dF_bc_le`, `dF_bcT_le`), which gives the constant `gwAConst` with the exponent `1` and
  the rate `(7/8)δ`; the data sum is that of the single data (`gwA_single_sum`).
* `inC_mem_enl6`, `gwA_single_zero`, `gwA_HB_frame`. -/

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

omit [NeZero N] in
/-- **`χ ≠ 0` only in `□̃⁶`.** -/
lemma inC_mem_enl6 {q : Cube S hM hR} {z : Fine} (h : inC hM hR (q := q) z ≠ 0) : z ∈ enl q 6 := by
  have := inC_ne hM hR h
  have hs := sM_pos (S := S) q.1
  show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((6 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast; linarith

open scoped Classical in
/-- **`𝒜_{□,κ}(Zδ_{y'}) = 0` when `χ(y') = 0`.** -/
lemma gwA_single_zero {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (y' : Fine) (Z : Mat)
    (h0 : inC hM hR (q := q) y' = 0) : gwA hme heM hD hG κ U hq (Pi.single y' Z) = 0 := by
  have hz : hmulL (inC hM hR (q := q)) (Pi.single y' Z : Fine → Mat) = 0 := by
    funext z
    change ((inC hM hR (q := q) z : ℝ) : ℂ) • (Pi.single y' Z : Fine → Mat) z = 0
    by_cases hzy : z = y'
    · rw [hzy, h0]; simp
    · rw [Pi.single_eq_of_ne hzy, smul_zero]
  show (DdL true U κ * ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U))
      (Qsd S U (hmulL (inC hM hR (q := q)) (Pi.single y' Z))) = 0
  rw [hz, map_zero, map_zero]

open scoped Classical in
/-- **The block bound of `𝒜_{□,κ}` in `□̃⁶`**, `(gwAConst, 1, (7/8)δ)`, from data into sources, at a configuration with
links in `G^c`, transports of the sequence at most doubling the norms, and the frame data of the local sequence. -/
theorem gwA_HB_frame {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (V : Config N (SequenceAverages.N0 S))
    (hUc : ∀ μ x, V μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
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
        SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) →
      V μ z = (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)).gauge u μ z) :
    HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind V (gwA hme heM hD hG κ V hq) (enl q 6)
      (gwAConst (N := N) S (Real.sqrt N * Cg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) α₁) δ) 1 (7 / 8 * δ) := by
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hTd
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ : 0 ≤ δ := H.hδ0.le
  have hρ : 0 ≤ 7 / 8 * δ := by positivity
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := (SequenceAverages.a0_pos S).le
  set Kg := Real.sqrt N * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ with hKgd
  have hKg : 0 ≤ Kg := mul_nonneg hsN hcn.2
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp0 : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · -- `𝒜_{□,κ}` reads its data on `□ ⊆ □̃⁶`
    have hh : hmulL (inC hM hR (q := q)) f =
        hmulL (inC hM hR (q := q)) ((pointDataKind (N := N) (S := S)).rest (enl q 6) f) := by
      funext z
      change ((inC hM hR (q := q) z : ℝ) : ℂ) • f z =
        ((inC hM hR (q := q) z : ℝ) : ℂ) • (if z ∈ enl q 6 then f z else 0)
      by_cases h0 : inC hM hR (q := q) z = 0
      · rw [h0]; simp
      · rw [if_pos (inC_mem_enl6 h0)]
    show (DdL true V κ * ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V))
        (Qsd S V (hmulL (inC hM hR (q := q)) f)) =
      (DdL true V κ * ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V))
        (Qsd S V (hmulL (inC hM hR (q := q)) ((pointDataKind (N := N) (S := S)).rest (enl q 6) f)))
    rw [hh]
  · -- the values vanish on the blocks whose centres lie outside `□̃⁶`
    refine le_antisymm ((sourceKind_le_nrmB V _ y).trans (nrmB_le_of le_rfl fun x hx => ?_)) (supSet_nonneg _ _)
    have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
    have hxN : x ∉ nearD T (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) := by
      intro hxN
      obtain ⟨z, hz, hxz⟩ := hxN
      have h5 : x ∈ enl q 5 := nearD_cubeDir_mem hme heM hD hq S (x := x) (x' := x)
        ⟨z, by rwa [scalarCubeDir_univ hM hR hme heM hD hq], hxz⟩ (by rw [dinf_self'']; omega)
      have h6 := CoreLean.WalkFamilies.bc_enl6 hD hq h5
      rw [hbx] at h6
      exact hy h6
    have h0 := Dfw_Gp'_off T V (Wf T V) (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) κ
      (Qsd S V (hmulL (inC hM hR (q := q)) f)) hxN
    have h0' : Dfw 1 V κ (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Qsd S V (hmulL (inC hM hR (q := q)) f))) x = 0 := h0
    rw [gwA_val hme heM hD hG κ V hUc hq, h0', hp0, smul_zero, norm_zero]
  · -- the sum over single data
    have hy7 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((6 : ℕ) : ℝ) + 1) * sM S q.1 := hy
    have hs := sM_pos (S := S) q.1
    have hysc : (q.1 : ℕ) ≤ S.toDomSeq.sc y.1 + 1 :=
      sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by push_cast at hy7; linarith)
    refine (sourceKind_le_nrmB V _ y).trans ?_
    rw [gwA_single_sum hme heM hD hG κ V hq f]
    refine (nrmB_sum_le _ _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun y' _ => ?_
    by_cases h6 : y'.1 ∈ enl q 6
    · rw [if_pos h6]
      have hR0 : 0 ≤ gwAConst (N := N) S Kg δ * WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) *
          (Real.exp (-(7 / 8 * δ * S.dF y.1 y'.1)) * (pointDataKind (N := N) (S := S)).blk V f y') := by
        have hv := (WalkLocal.vectorBlockSpacing_pos S y.1).le
        have hb : 0 ≤ (pointDataKind (N := N) (S := S)).blk V f y' := norm_nonneg _
        unfold gwAConst
        positivity
      refine nrmB_le_of hR0 fun x hx => (gwA_single hme heM hD hG κ V hUc hWS hq B u hu H hGp hbond y' (f y'.1) x).trans ?_
      have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
      -- the spacing
      have hsc : (S.L : ℝ) ^ (T.toDomSeq.sc x) ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (S.toDomSeq.sc y.1) := by
        have h1 : T.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := CoreLean.WalkLocal.sc_cube_le_succ hM hR (inD_of_inDdir S hM hR hD hq) hme heM x
        rw [← pow_add]
        exact pow_le_pow_right₀ hL1 (by omega)
      -- the distance
      have hexp : Real.exp (-(7 / 8 * δ * S.dF (bc T.toDomSeq x) y'.1)) ≤
          Real.exp (4 * (7 / 8 * δ)) * Real.exp (-(7 / 8 * δ * S.dF y.1 y'.1)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := dF_triangle (S := S) y.1 x y'.1
        have h2 := dF_triangle (S := S) x (bc T.toDomSeq x) y'.1
        have h3 : S.dF y.1 x ≤ 2 := by
          have := dF_bc_le S x
          rw [hbx] at this
          rw [dF_comm (S := S)]; exact this
        have h4 := dF_bcT_le hM hR (inD_of_inDdir S hM hR hD hq) hme heM x
        have h5 : S.dF y.1 y'.1 ≤ S.dF (bc T.toDomSeq x) y'.1 + 4 := by linarith
        have := mul_le_mul_of_nonneg_left h5 hρ
        linarith
      have hA : Kg * (S.L : ℝ) ^ (T.toDomSeq.sc x) ≤ Kg * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (S.toDomSeq.sc y.1)) :=
        mul_le_mul_of_nonneg_left hsc hKg
      have hB : Kg * (S.L : ℝ) ^ (T.toDomSeq.sc x) * Real.exp (-(7 / 8 * δ * S.dF (bc T.toDomSeq x) y'.1)) ≤
          Kg * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (S.toDomSeq.sc y.1)) *
            (Real.exp (4 * (7 / 8 * δ)) * Real.exp (-(7 / 8 * δ * S.dF y.1 y'.1))) :=
        mul_le_mul hA hexp (Real.exp_pos _).le (mul_nonneg hKg (by positivity))
      have hC := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 * ‖f y'.1‖)
      have hD' := mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ SequenceAverages.a0 S ^ 2 * Real.sqrt N)
      refine hD'.trans (le_of_eq ?_)
      change _ = gwAConst (N := N) S Kg δ * WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) *
        (Real.exp (-(7 / 8 * δ * S.dF y.1 y'.1)) * ‖f y'.1‖)
      unfold gwAConst WalkLocal.vectorBlockSpacing
      rw [zpow_one]
      ring
    · rw [ite_eq_right_iff.2 (fun h => absurd h h6)]
      have h0 : inC hM hR (q := q) y'.1 = 0 := by
        by_contra h
        exact h6 (inC_mem_enl6 h)
      rw [gwA_single_zero hme heM hD hG κ V hq y'.1 (f y'.1) h0]
      exact nrmB_le_of le_rfl fun x _ => by simp

end WalkFamilies
end CoreLean

end
