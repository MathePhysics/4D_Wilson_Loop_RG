import CoreLean.WalkClippedOperatorUnits
import CoreLean.WalkLocalCUnif
import CoreLean.WalkBlockDirichletAssembly
import CoreLean.WalkCount

/-! The local block inverse kernel on the clipped Dirichlet cubes. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open scoped Classical in
set_option maxHeartbeats 3200000 in
-- The kernel is evaluated in the local determining set.
/-- The clipped local block inverse has the same decay and kernel
constant as the local inverse on the torus. -/
theorem clipped_cube_block_kernel (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
                hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
                  (Pi.single b' Z) b) ≤
                  KcC S N * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
                    (Real.exp (-(thetaC S N * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z) := by
  classical
  obtain ⟨m₀, hm₀, a, ha, hB⟩ := blockInv_kernel_sfG G hGc hG (NeZero.pos N) hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let Uc : Config N (SequenceAverages.N0 T) := U
  obtain ⟨hW, B, u, hu, hBc, hreg, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U V hUV hα₀ hα₁ hα hsmall
  let uT : Site (SequenceAverages.N0 T) → Matˣ := u
  let U' : Config N (SequenceAverages.N0 T) := (cfgX (truncD T D B)).gauge uT
  have hUU (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) :
      Uc μ x = U' μ x := by
    change U μ x = U' μ x
    rw [hU μ x hx]
    have ht : truncD T D B μ x = B μ x := truncD_of_mem hx
    exact congrArg (fun X : Mat => uT x * expU (Complex.I • X) *
      (uT (x + unit (SequenceAverages.N0 T) μ))⁻¹) ht.symm
  have hTl : T.L = L := hSL
  have hTr : 21 * L ≤ T.R := hRe
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h2 : 2 * T.L ≤ T.R := by omega
    exact_mod_cast h2.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hn := hn_of_mM T (hm₀.trans hm)
  have hUD (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ D)
      (_ : x + unit _ μ ∈ D) : Uc μ x = U' μ x := hUU μ x (mem_nearD_of_mem hx)
  have hDom (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ T.Ω 1) : x ∈ D :=
    (hW.hwide x hx).1
  have hQ := Qpseq_local' hRM hn hDom hW hUD
  have hloc := blockInvD_local hG hUU hQ 1
  dsimp only
  intro b b' Z
  let g (y : SequenceIndex.BPt T) := SFCov.uB T uT y
  let Z' := Ad (g b')⁻¹ Z
  have hsrc : (fun y => Ad (g y) ((Pi.single b' Z' : SequenceIndex.BPt T → Mat) y)) =
      Pi.single b' Z := by
    funext y
    by_cases hy : y = b'
    · subst y
      simp only [Pi.single_eq_same, Z']
      have h := Ad_inv_Ad (g b')⁻¹ Z
      rwa [inv_inv] at h
    · simp [Pi.single_eq_of_ne hy, Ad]
  have hUb : (g b' : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    unfold g SFCov.uB
    exact G.unitary _ (hu _)
  have hZ : hs Z' = hs Z := hs_Ad_unitary (SupportCont.unitary_inv hUb) Z
  have key := hB T hTl hm hTr B α D hW.hwide hreg (by dsimp [α]; positivity) ha' hBc uT hu b b' Z'
  change hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
    (fun y => Ad (g y) ((Pi.single b' Z' : SequenceIndex.BPt T → Mat) y)) b) ≤ _ at key
  rw [hsrc, hZ] at key
  change hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) Uc 1 D (Pi.single b' Z) b) ≤ _
  rw [hloc]
  refine key.trans (le_of_eq ?_)
  simp only [KcC, thetaC, xiC, T, a0_cubeT, L_cubeT, dsf0_cubeT, kappaB_cubeT, c1_cubeT]
  ring

open scoped Classical in
theorem restrict_single_det (T : SeqDom) (x : Site (SequenceAverages.N0 T))
    (hx : x ∈ detB T.toDomSeq) (W : Mat) :
    RpL T (Pi.single x W) = Pi.single (toBP T x hx) W := by
  classical
  funext c
  change (Pi.single x W : Site (SequenceAverages.N0 T) → Mat) (ptOfBP T c) = _
  by_cases hc : c = toBP T x hx
  · rw [hc, ptOfBP_toBP T x hx]
    simp
  · have hp : ptOfBP T c ≠ x := by
      intro h
      obtain ⟨hcB, hcT⟩ := ptOfBP_spec T c
      let toData (z : ↥(detB T.toDomSeq)) := toBP T z.1 z.2
      have he : (⟨ptOfBP T c, hcB⟩ : ↥(detB T.toDomSeq)) = ⟨x, hx⟩ := Subtype.ext h
      have hf := congrArg toData he
      change toBP T (ptOfBP T c) hcB = toBP T x hx at hf
      exact hc (hcT.symm.trans hf)
    rw [Pi.single_eq_of_ne hp, Pi.single_eq_of_ne hc]

section FirstApproximation

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

open scoped Classical in
set_option maxHeartbeats 2900000 in
-- A single determining datum is transported to both retained sequences.
/-- The contribution of one clipped cube to the first block approximation
has the local inverse entry bound after inserting both cutoffs. -/
theorem blockDirichlet_windowed_inv_entry (U : Config N (SequenceAverages.N0 S))
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (q : (WalkBridge.toScales S hM hR).Idx)
    (y y' : Bp S) (Z : Mat) :
    let H : Op := hCDir S hM hR hD q
    let L := blockDirichletLocalInv hM hR hme heM hD hG U q
    ‖(H * L * H) (Pi.single y'.1 Z) y.1‖ ≤
      Real.sqrt N * K * (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ *
        Real.exp (-(θ * S.dF y.1 y'.1)) * ‖Z‖ := by
  classical
  let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
  let L := blockDirichletLocalInv hM hR hme heM hD hG U
  let φ : Fine → Mat := Pi.single y'.1 Z
  let B := Real.sqrt N * K * (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ *
    Real.exp (-(θ * S.dF y.1 y'.1)) * ‖Z‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hφ (q : (WalkBridge.toScales S hM hR).Idx) :
      H q φ = Pi.single y'.1 ((hWDir S hM hR hD q y'.1 : ℂ) • Z) := by
    funext x
    change (hWDir S hM hR hD q x : ℂ) • (Pi.single y'.1 Z : Fine → Mat) x = _
    by_cases hx : x = y'.1
    · subst x; simp
    · simp [Pi.single_eq_of_ne hx]
  have hmem (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) :
      hWDir S hM hR hD q x ∈ Set.Icc (0 : ℝ) 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (lift S x)
  by_cases hy' : hWDir S hM hR hD q y'.1 = 0
  · have hz : H q φ = 0 := by rw [hφ]; simp [hy', Pi.single_zero]
    change ‖(H q * L q) (H q φ) y.1‖ ≤ B
    rw [hz, map_zero, Pi.zero_apply, norm_zero]
    exact hB
  have hy' : hWDir S hM hR hD q y'.1 ≠ 0 := hy'
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra hq
    exact hy' (by simp [hWDir, Domains.hpu, hq])
  by_cases hy : hWDir S hM hR hD q y.1 = 0
  · change ‖(hWDir S hM hR hD q y.1 : ℂ) • L q (H q φ) y.1‖ ≤ _
    simpa [hy] using hB
  · let hqt := inD_of_inDdir S hM hR hD hq
    let T := cubeT hM hR hqt hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    let C := blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let W := (hWDir S hM hR hD q y'.1 : ℂ) • Z
    have hsize := sM_pos (S := S) q.1
    have hd := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hy)
    have hd' := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hy')
    have hnear : dist (S.ef y.1) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
      linarith
    have hnear' : dist (S.ef y'.1) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
      linarith
    have hyt : (y.1 : Site (SequenceAverages.N0 T)) ∈ detB T.toDomSeq :=
      (detB_near_iff hM hR hqt hme heM hnear).2 y.2
    have hyt' : (y'.1 : Site (SequenceAverages.N0 T)) ∈ detB T.toDomSeq :=
      (detB_near_iff hM hR hqt hme heM hnear').2 y'.2
    let b := toBP T y.1 hyt
    let b' := toBP T y'.1 hyt'
    have hb : ptOfBP T b = y.1 := ptOfBP_toBP T y.1 hyt
    have hb' : ptOfBP T b' = y'.1 := ptOfBP_toBP T y'.1 hyt'
    have hsingle : RpL T (Pi.single y'.1 W) = Pi.single b' W :=
      restrict_single_det T y'.1 hyt' W
    have hEval : L q (H q φ) y.1 = C (Pi.single b' W) b := by
      rw [hφ]
      have hL : L q = blockSiteInverse hG T D U := by
        dsimp only [L, blockDirichletLocalInv]
        exact dite_eq_left hq
      rw [hL]
      change extB T (C (RpL T (Pi.single y'.1 W))) y.1 = _
      rw [hsingle]
      exact dite_eq_left hyt
    have hW : hs W ≤ ‖Z‖ := by
      refine (hs_le_opNorm (NeZero.pos N) _).trans ?_
      dsimp only [W]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmem q y'.1).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hmem q y'.1).2
    have key := hloc q hq b b' W
    have hsc := sc_near_eq hM hR hqt hme heM hnear
    have hdist : S.dF y.1 y'.1 ≤ T.dF (ptOfBP T b) (ptOfBP T b') := by
      rw [hb, hb']
      exact dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) _ _
    have hE : Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) ≤
        Real.exp (-(θ * S.dF y.1 y'.1)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hdist hθ))
    have hpow : T.toDomSeq.sc (ptOfBP T b) = S.toDomSeq.sc y.1 := by
      rw [hb]
      exact hsc
    change hs (C (Pi.single b' W) b) ≤ _ at key
    rw [hpow] at key
    change ‖(hWDir S hM hR hD q y.1 : ℂ) • L q (H q φ) y.1‖ ≤ B
    rw [hEval, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmem q y.1).1]
    calc
      _ ≤ ‖C (Pi.single b' W) b‖ := mul_le_of_le_one_left (norm_nonneg _) (hmem q y.1).2
      _ ≤ Real.sqrt N * hs (C (Pi.single b' W) b) := norm_le_sqrt_hs _
      _ ≤ B := by
        refine (mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg _)).trans ?_
        calc
          _ ≤ Real.sqrt N * (K * (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ *
                (Real.exp (-(θ * S.dF y.1 y'.1)) * ‖Z‖)) := by
            gcongr
            exact hs_nonneg _
          _ = B := by dsimp only [B]; ring

open scoped Classical in
set_option maxHeartbeats 3300000 in
-- The input single is carried to the local determining set at each contributing cube.
/-- Entry bound for the first block approximation on a Dirichlet domain.
Only cubes with a nonzero cutoff at the source contribute. -/
theorem blockDirichlet_first_approx_entry (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (y y' : Bp S) (Z : Mat) :
    ‖WalkIdentities.G0 (hCDir S hM hR hD) (blockDirichletLocalInv hM hR hme heM hD hG U)
      (Pi.single y'.1 Z) y.1‖ ≤
      48 * (Real.sqrt N * K * (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ *
        Real.exp (-(θ * S.dF y.1 y'.1)) * ‖Z‖) := by
  classical
  let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
  let L := blockDirichletLocalInv hM hR hme heM hD hG U
  let φ : Fine → Mat := Pi.single y'.1 Z
  let B := Real.sqrt N * K * (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ *
    Real.exp (-(θ * S.dF y.1 y'.1)) * ‖Z‖
  let cubes := Finset.univ.filter fun q => hWDir S hM hR hD q y'.1 ≠ 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hφ (q : (WalkBridge.toScales S hM hR).Idx) :
      H q φ = Pi.single y'.1 ((hWDir S hM hR hD q y'.1 : ℂ) • Z) := by
    funext x
    change (hWDir S hM hR hD q x : ℂ) • (Pi.single y'.1 Z : Fine → Mat) x = _
    by_cases hx : x = y'.1
    · subst x; simp
    · simp [Pi.single_eq_of_ne hx]
  have hterm (q : (WalkBridge.toScales S hM hR).Idx) (hq' : q ∈ cubes) :
      ‖(H q * L q * H q) φ y.1‖ ≤ B :=
    blockDirichlet_windowed_inv_entry hM hR hme heM hD hG U hK hθ hloc q y y' Z
  have hcount : cubes.card ≤ 48 := by
    refine (Finset.card_le_card (show cubes ⊆ Finset.univ.filter (fun q => y' ∈ ptsB hM hR q)
      from ?_)).trans (card_ptsB_le hM hR hM3 y')
    intro q hq
    have h0 := dir_cutoff_ne_zero hM hR hD (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_ptsB hM hR).mpr ?_⟩
    exact Finset.mem_filter.mpr ⟨y'.2, y'.1, bc_of_detB S y'.2, y'.1,
      by rw [dinf_self'' S]; omega, h0⟩
  change ‖WalkIdentities.G0 H L φ y.1‖ ≤ 48 * B
  unfold WalkIdentities.G0
  rw [LinearMap.sum_apply, Finset.sum_apply]
  have hsum : ∑ q, (H q * L q * H q) φ y.1 = ∑ q ∈ cubes, (H q * L q * H q) φ y.1 := by
    refine (Finset.sum_filter_of_ne fun q _ hq => ?_).symm
    by_contra hz
    apply hq
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hφ]
    simp [hz, Pi.single_zero]
  rw [hsum]
  calc
    _ ≤ ∑ q ∈ cubes, ‖(H q * L q * H q) φ y.1‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ cubes, B := Finset.sum_le_sum hterm
    _ = (cubes.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hB

end FirstApproximation

end WalkLocal
end CoreLean
