module

public import CoreLean.GR1

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒵^ρ_□` in `□̃⁶` and its locality

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). From the single-data bound `gwZR_single`:
`𝒵^ρ_□` reads its data on `□̃⁴` (the block bound of `Eχ_□C_□χ`), its values vanish on the blocks whose centres lie
outside `□̃⁶` (`Zq_vanish_far`), and its value is the sum of its values on single data (`Qsd_HB_single_sum`). It reads
`𝐔` on the bonds of `□̃⁵` (`Zop_loc`, `Gqa_loc`, `gwQ1E_loc`).
* `gwZR_single_sum`, `gwZR_HB_frame`, `gwZR_loc`. -/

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
/-- **`𝒵^ρ_□ν = Σ_{y'}𝒵^ρ_□(ν(y')δ_{y'})`**, given the block bound of `Eχ_□C_□χ`. -/
lemma gwZR_single_sum {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (V : Config N (SequenceAverages.N0 S)) {X : Set Fine} {b : ℝ}
    {p : ℤ} {θ : ℝ}
    (hA : HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind V (gwQ1EA hme heM hD hG V q) X b p θ)
    (f : Fine → Mat) :
    gwZR hme heM hD hG hq V f = ∑ y' : Bp S, gwZR hme heM hD hG hq V (Pi.single y'.1 (f y'.1)) := by
  show (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V)
      (Qsd S V (gwQ1EA hme heM hD hG V q f)) =
    ∑ y' : Bp S, (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
      Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V) (Qsd S V (gwQ1EA hme heM hD hG V q
        (Pi.single y'.1 (f y'.1))))
  rw [Qsd_HB_single_sum V hA f, map_sum]

open scoped Classical in
/-- **The block bound of `𝒵^ρ_□` in `□̃⁶`**, `(zConst, −4, θ/4)`, from data into sources, at a configuration with the
frame data. -/
theorem gwZR_HB_frame (he : 1 ≤ e) (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
    {K θ c : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hc : 0 ≤ c)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) V 1 (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (Pi.single b' Z) b) ≤
        K * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc
          (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b)
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z))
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
    (hθδ : θ ≤ 7 / 8 * δ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c) :
    HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind V (gwZR hme heM hD hG hq V) (enl q 6)
      (zConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)) c θ) (-4) (θ / 2 / 2) := by
  have h46 : ∀ {x : Fine}, x ∈ enl q 4 → x ∈ enl q 6 := fun hx => tcube_mono S q.1 _ (by norm_num : 4 ≤ 6) hx
  have hA := gwQ1EA_HB hme heM hD hG V hK hθ hq hloc
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · -- `𝒵^ρ_□` reads the data on `□̃⁴ ⊆ □̃⁶`
    have hr : (pointDataKind (N := N) (S := S)).rest (enl q 4) f =
        (pointDataKind (N := N) (S := S)).rest (enl q 4) ((pointDataKind (N := N) (S := S)).rest (enl q 6) f) := by
      funext x
      change (if x ∈ enl q 4 then f x else 0) = if x ∈ enl q 4 then (if x ∈ enl q 6 then f x else 0) else 0
      by_cases h4 : x ∈ enl q 4
      · rw [if_pos h4, if_pos h4, if_pos (h46 h4)]
      · rw [if_neg h4, if_neg h4]
    have e : gwQ1EA hme heM hD hG V q f =
        gwQ1EA hme heM hD hG V q ((pointDataKind (N := N) (S := S)).rest (enl q 6) f) := by
      rw [hA.1 f, hr, ← hA.1]
    show (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V)
        (Qsd S V (gwQ1EA hme heM hD hG V q f)) =
      (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V)
        (Qsd S V (gwQ1EA hme heM hD hG V q ((pointDataKind (N := N) (S := S)).rest (enl q 6) f)))
    rw [e]
  · -- `𝒵^ρ_□` vanishes on the blocks whose centre lies outside `□̃⁶`
    refine le_antisymm ((sourceKind_le_nrmB V _ y).trans (nrmB_le_of le_rfl fun x hx => ?_)) (supSet_nonneg _ _)
    have hbx : bc S.toDomSeq x ∉ enl q 6 := by rw [bc_of_mem_blk S.toDomSeq y.2 hx]; exact hy
    rw [gwZR_apply hme heM hD hG hq V, Zq_vanish_far hme heM hD he hq V
      (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Qsd S V (gwQ1EA hme heM hD hG V q f)))
      (fun z hz => Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) _ hz) hbx, norm_zero]
  · -- the sum over single data
    refine (sourceKind_le_nrmB V _ y).trans ?_
    rw [gwZR_single_sum hme heM hD hG hq V hA f]
    refine (nrmB_sum_le _ _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun y' _ => ?_
    by_cases h6 : y'.1 ∈ enl q 6
    · rw [if_pos h6]
      exact gwZR_single hme heM hD hM3 hG hq V hU hWS hWT hRM2 hR1 hK hθ hc hloc B u hu H hGp hθδ hsum y'
        (f y'.1) y hy
    · rw [if_neg h6]
      have h0 : inC hM hR (q := q) y'.1 = 0 := by
        by_contra h
        exact h6 (inC_mem_enl6 h)
      rw [gwZR_single_zero hme heM hD hG hq V y'.1 (f y'.1) h0]
      exact nrmB_le_of le_rfl fun x _ => by simp

/-- **`𝒵^ρ_□` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma gwZR_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (he : 2 ≤ e) (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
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
    gwZR hme heM hD hG hq U = gwZR hme heM hD hG hq U' := by
  refine LinearMap.ext fun f => ?_
  show Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U (Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U
      (gwQ1E hme heM hD hG U q f)) =
    Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' (Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U'
      (gwQ1E hme heM hD hG U' q f))
  rw [Gqa_loc hme heM hD hq he hRMT hnT U U' hUU, gwQ1E_loc hme heM hD hG hq he hnn hRMT hnT U U' hUU]
  exact Zop_loc hme heM hD hq he hnn hRMT hnT U U' hUU _
    fun x hx => Gqaop_supp hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' _ hx

end WalkFamilies
end CoreLean

end
