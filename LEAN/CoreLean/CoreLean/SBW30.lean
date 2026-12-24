module

public import CoreLean.SBW29

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: `𝒵'_□` as a block bound in `□̃⁶` at a configuration with the global data

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9937): `𝒵'_□` reads the data on
`□̃⁴` (`Q1_blockBound`), its values vanish at the sites whose block centre lies outside `□̃⁶` (`Zq_vanish_far`), and on
the blocks of `□̃⁶` the bound is the sum over single data (`Q1op_single_sum`, `Q1op_single_zero`) of `Z2_single`.
* `Z2_HB_frame`: HasBlockBound of `𝒵'_□` in `□̃⁶`, from data into sources, `(z2Const, -2, θ/4)`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

open scoped Classical in
include hme heM in
/-- **The block bound of `𝒵'_□` in `□̃⁶`** at a configuration with the global data, the clipped frame and the unit of
the local sequence: `(z2Const, -2, θ/4)`, from data into sources. -/
theorem Z2_HB_frame (he : 1 ≤ e) (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hUc : ∀ μ x, V μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWSc : ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S V y x ∈ G.complexified)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWTc : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x,
      Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x ∈ G.complexified)
    {α : ℝ} (hframe : Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) V α (dsf0 S)))
    (hK : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V))))
    (hcommT : ∀ f, piF0 hG Set.univ (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) f) =
      DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) (piF0 hG Set.univ f))
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
    {K θ c cT : ℝ} (hK0 : 0 ≤ K) (hθ : 0 ≤ θ) (hc : 0 ≤ c) (hcT : 0 ≤ cT)
    (hlocq : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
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
    (hθδ : θ ≤ 7 / 8 * δ) (hθd : θ ≤ 7 / 8 * dsf0 S)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c)
    (hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
      ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
        Real.exp (-(θ / 2 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤ cT) :
    HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind V
      (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Q1op hG hM hR hme heM hD q V : Op) (enl q 6)
      (z2Const S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4))) c cT
        (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) θ) (-2) (θ / 2 / 2) := by
  classical
  have h46 : ∀ {x : Fine}, x ∈ enl q 4 → x ∈ enl q 6 := fun hx => tcube_mono S q.1 _ (by norm_num : 4 ≤ 6) hx
  have hQ1 := (Q1_blockBound hG hM hR hme heM hD V hK0 hθ q hq hlocq fun y _ x Z => (hWS y.1 y.2 x Z).2).1
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · -- `𝒵'_□` reads the data on `□̃⁴ ⊆ □̃⁶`
    have hr : (pointDataKind (N := N) (S := S)).rest (enl q 4) f =
        (pointDataKind (N := N) (S := S)).rest (enl q 4) ((pointDataKind (N := N) (S := S)).rest (enl q 6) f) := by
      funext x
      change (if x ∈ enl q 4 then f x else 0) = if x ∈ enl q 4 then (if x ∈ enl q 6 then f x else 0) else 0
      by_cases h4 : x ∈ enl q 4
      · rw [if_pos h4, if_pos h4, if_pos (h46 h4)]
      · rw [if_neg h4, if_neg h4]
    have e : Q1op hG hM hR hme heM hD q V f =
        Q1op hG hM hR hme heM hD q V ((pointDataKind (N := N) (S := S)).rest (enl q 6) f) := by
      rw [hQ1 f, hr, ← hQ1]
    simp only [Module.End.mul_apply]
    rw [e]
  · -- `𝒵'_□` vanishes on the blocks whose centre lies outside `□̃⁶`
    refine le_antisymm ((sourceKind_le_nrmB V _ y).trans (nrmB_le_of le_rfl fun x hx => ?_)) (supSet_nonneg _ _)
    have hsupp : ∀ z, z ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM →
        Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
            (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
            (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Q1op hG hM hR hme heM hD q V f)) z = 0 :=
      fun z hz => Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) _ hz
    have hbx : bc S.toDomSeq x ∉ enl q 6 := by rw [bc_of_mem_blk S.toDomSeq y.2 hx]; exact hy
    rw [Z2_apply hG hM hR hme heM hD hq, Pi.smul_apply, Zq_vanish_far hme heM hD he hq V _ hsupp hbx, smul_zero,
      norm_zero]
  · -- the sum over single data
    have hdec : (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
          Q1op hG hM hR hme heM hD q V : Op) f =
        ∑ y' : Bp S, (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
            Q1op hG hM hR hme heM hD q V : Op) (Pi.single y'.1 (f y'.1)) := by
      simp only [Module.End.mul_apply]
      rw [Q1op_single_sum hG hM hR hme heM hD q V f, map_sum, map_sum, map_sum]
    refine (sourceKind_le_nrmB V _ y).trans ?_
    rw [hdec]
    refine (nrmB_sum_le _ _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun y' _ => ?_
    by_cases h6 : y'.1 ∈ enl q 6
    · rw [if_pos h6]
      exact Z2_single hG hM hR hme heM hD hM3 hq V hU hUc hWS hWSc hWT hWTc hframe hK hcommT hRM2 hR1 hK0 hθ hc hcT
        hlocq B u hu H hGp hθδ hθd hsum hsumT y' (f y'.1) y hy
    · rw [if_neg h6]
      have h0 : hWDir S hM hR hD q y'.1 = 0 := by
        by_contra h
        exact h6 (h46 (mem_enl4_of_hW hM hR hD q h))
      have e0 : (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
            Q1op hG hM hR hme heM hD q V : Op) (Pi.single y'.1 (f y'.1)) = 0 := by
        simp only [Module.End.mul_apply, Q1op_single_zero hG hM hR hme heM hD q V y'.1 (f y'.1) h0, map_zero]
      rw [e0]
      exact nrmB_le_of le_rfl fun x _ => by simp

end WalkFamilies
end CoreLean

end
