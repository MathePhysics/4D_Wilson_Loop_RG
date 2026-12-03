import CoreLean.WalkBlockDirichletFar
import CoreLean.WalkBlockDirichletMiddle
import CoreLean.WalkRCComm2

/-! The commutator in the first Dirichlet block remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The retained Dirichlet cutoff is Lipschitz in the local weighted
distance, with a coefficient inversely proportional to the large-block size. -/
theorem hWDir_lip_dT
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (x x' : Fine) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    |hWDir S hM hR hD q x - hWDir S hM hR hD q x'| ≤
      (776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM * T.dF x x' := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have heta := eta_pos (k := S.k) S.Lpos
  have hK : 0 ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have h1 := hWDir_lip S hM hR hD hC0 hC q x x'
  have h2 := SeqDom.dF_ge_dinf (cubeT hM hR hqt hme heM) (cubeT_Ω_empty hM hR hqt hme heM) x x'
  refine h1.trans ?_
  have hs : (WalkBridge.toScales S hM hR).s q.1 = (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := by
    show ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 = _
    unfold sp; push_cast; ring
  rw [hs]
  calc (776 * max C 3 * S.L + 3) / ((S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k)) *
        ((Blocks.dinf x x' : ℝ) * eta S.L S.k)
      = (776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM *
          ((Blocks.dinf x x' : ℝ) / (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) := by
        field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The clipped scalar Green kernel in its own sequence, for general inputs. -/
theorem clipped_block_scalar_green_kernel (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (C : Set (Site (SequenceAverages.N0 T)))
    {α δ : ℝ} (frame : ClippedScalarFrame T C U α δ)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
      DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD C) (DeltaS T.toDomSeq U (Wf T U))))
    (f : Site (SequenceAverages.N0 T) → Mat) (y : Bp T) :
    let F := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let B := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N δ)
    nrmB T (F f) y ≤ B * (T.L : ℝ) ^ (2 * T.toDomSeq.sc y.1) *
      ∑ z : Bp T, Real.exp (-(7 / 8 * δ * T.dF y.1 z.1)) * nrmB T f z := by
  dsimp only
  refine scalar_kernel_of_block_values T _ (by positivity) ?_ f y
  intro z g m hm hg hsupp x
  refine (clipped_block_green_values T C hG U frame hcomm hK z.1 z.2 g hm hg hsupp x).trans ?_
  calc
    _ ≤ (SequenceAverages.a0 T ^ 2 * Real.sqrt N) *
        ((max 0 (scalarValueCoeff T N δ) * (T.L : ℝ) ^ (2 * T.toDomSeq.sc x)) *
          (m * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq x) z.1)))) := by
      gcongr
      exact le_max_right _ _
    _ = _ := by ring

open scoped Classical in
set_option maxHeartbeats 1600000 in
-- The two types of determining points are related by restriction.
/-- The clipped local inverse's entry bound gives the full block bound
in its own determining sequence. -/
theorem block_site_inverse_bound (T : SeqDom) (C : Set (Site (SequenceAverages.N0 T)))
    (U : Config N (SequenceAverages.N0 T)) {K θ : ℝ} (hK : 0 ≤ K)
    (hloc : ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
      hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C (Pi.single b' Z) b) ≤
        K * (((T.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
          (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z)) :
    BB (aB T) (dB T) (blockSiteInverse hG T C U) (nrmD T) (nrmD T) Finset.univ Finset.univ
      (Real.sqrt N * K) (-4) θ := by
  classical
  let A := blockSiteInverse hG T C U
  have hentry (y z : Bp T) (Z : Mat) :
      ‖A (Pi.single z.1 Z) y.1‖ ≤
        (Real.sqrt N * K) * aB T y ^ (-4 : ℤ) * (Real.exp (-(θ * dB T y z)) * ‖Z‖) := by
    let b := toBP T y.1 y.2
    let b' := toBP T z.1 z.2
    let L := blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    have he : A (Pi.single z.1 Z) y.1 = L (Pi.single b' Z) b := by
      change extB T (L (RpL T (Pi.single z.1 Z))) y.1 = _
      rw [restrict_single_det T z.1 z.2 Z]
      exact dite_eq_left y.2
    have hkey := hloc b b' Z
    rw [show ptOfBP T b = y.1 from ptOfBP_toBP T y.1 y.2,
      show ptOfBP T b' = z.1 from ptOfBP_toBP T z.1 z.2] at hkey
    have hp : aB T y ^ (-4 : ℤ) = (((T.L : ℝ) ^ (4 * T.toDomSeq.sc y.1)))⁻¹ := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      unfold aB
      rw [← pow_mul']
    rw [he, hp]
    calc
      _ ≤ Real.sqrt N * hs (L (Pi.single b' Z) b) := norm_le_sqrt_hs _
      _ ≤ Real.sqrt N * (K * (((T.L : ℝ) ^ (4 * T.toDomSeq.sc y.1)))⁻¹ *
          (Real.exp (-(θ * T.dF y.1 z.1)) * hs Z)) :=
        mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg _)
      _ ≤ _ := by
        unfold dB
        rw [mul_assoc (Real.sqrt N * K)]
        calc
          _ ≤ Real.sqrt N * (K * (((T.L : ℝ) ^ (4 * T.toDomSeq.sc y.1)))⁻¹ *
              (Real.exp (-(θ * T.dF y.1 z.1)) * ‖Z‖)) := by
            gcongr
            exact hs_le_opNorm (NeZero.pos N) _
          _ = _ := by ring
  have h := block_data_BBon_of_single (S := T) hG C A (blockSiteInverse_corner hG T C U) Finset.univ
    (fun y z _ Z => hentry y z Z)
  intro f y
  exact h f (fun z hz => (hz (Finset.mem_univ z)).elim) y

local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

set_option maxHeartbeats 4200000 in
-- The local block bound is evaluated on fine sites common to both sequences.
/-- The cutoff commutator contributes an inverse large-block factor to
the global Dirichlet remainder. -/
theorem blockDirichlet_comm_remainder_bound (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {B ρ K θ C₁ c : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hC₁ : 0 ≤ C₁) (hprof : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hX : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      BB (aB T) (dB T) (blockSiteOp hG T C U) (nrmD T) (nrmD T) Finset.univ Finset.univ B 4 ρ)
    (hL : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      BB (aB T) (dB T) (blockSiteInverse hG T C U) (nrmD T) (nrmD T) Finset.univ Finset.univ K (-4) θ)
    (hε : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (4 : ℝ) * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ min (ρ / 2) θ / 4)
    (hsum : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(min (ρ / 2) θ / 4 * dB T y z)) ≤ c) :
    let H : Op := hCDir S hM hR hD q
    let X := blockDirichletLocalOp hM hR hme heM hD hG U q
    let L := blockDirichletLocalInv hM hR hme heM hD hG U q
    let χ : Op := chiq hM hR q
    let E := blockSiteCorner hG S (S.ef ⁻¹' ΩD)
    let I := blockDirichletCutoffData hM hR hD q
    let Kh := (776 * max C₁ 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
    BB (aB S) (dB S) ((χ * X * H - H * (χ * X)) * L * H * E : Op) (nrmD S) (nrmD S)
      Finset.univ I (c * (S.L : ℝ) ^ 4 * ((B * Kh * (2 / ρ)) * K) * Real.sqrt N)
      0 (min (ρ / 2) θ / 2) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let D := S.ef ⁻¹' ΩD
  let E := blockSiteCorner hG S D
  let H : Op := hCDir S hM hR hD q
  let χ : Op := chiq hM hR q
  let X : Op := blockSiteOp hG T C U
  let L : Op := blockSiteInverse hG T C U
  let V := χ * X * H - H * (χ * X)
  let I := blockDirichletCutoffData hM hR hD q
  let Kh := (776 * max C₁ 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
  let rate := min (ρ / 2) θ
  let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let b := c * (T.L : ℝ) ^ 4 * ((B * Kh * (2 / ρ)) * K)
  have hxe : blockDirichletLocalOp hM hR hme heM hD hG U q = X := by
    dsimp only [blockDirichletLocalOp]
    exact dite_eq_left hq
  have hle : blockDirichletLocalInv hM hR hme heM hD hG U q = L := by
    dsimp only [blockDirichletLocalInv]
    exact dite_eq_left hq
  rw [hxe, hle]
  have hKh : 0 ≤ Kh := by
    dsimp only [Kh]
    have : (0 : ℝ) ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
    positivity
  have hb₁ : 0 ≤ B * Kh * (2 / ρ) := by positivity
  have hrate : 0 ≤ rate := le_min (by positivity) hθ
  have hl : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hε₀ : 0 ≤ ε := div_nonneg (Real.log_nonneg hl) (by positivity)
  have hsum₀ : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hV : BB (aB T) (dB T) V (nrmD T) (nrmD T) Finset.univ Finset.univ
      (B * Kh * (2 / ρ)) 4 (ρ / 2) := by
    have hv := comm_kernel_local T X (chiC (S := S) hM hR (q := q)) (hWDir S hM hR hD q)
      hB hρ hKh (fun z => chiC_abs (S := S) hM hR z)
      (fun z z' => hWDir_lip_dT hM hR hme heM hD q hq hC₁ hprof z z') hX
    intro f y
    exact hv f y
  have hnD := nrmD_nonneg (N := N) T
  have hd := dB_nonneg T
  have h₁ := BB_rate_mono hd hnD (fun y _ => mul_nonneg hb₁ (zpow_pos (aB_pos T y) _).le)
    (min_le_left (ρ / 2) θ) hV
  have h₂ := BB_rate_mono hd hnD (fun y _ => mul_nonneg hK (zpow_pos (aB_pos T y) _).le)
    (min_le_right (ρ / 2) θ) hL
  have hsp : (-4 : ℤ).natAbs * ε ≤ (1 / 2) * rate / 2 := by
    change 4 * ε ≤ (1 / 2) * rate / 2
    have hh : 4 * ε ≤ rate / 4 := hε
    linarith only [hh]
  have hsu (y : Bp T) : ∑ z : Bp T, Real.exp (-((1 / 2) * rate / 2 * dB T y z)) ≤ c := by
    rw [show (1 / 2) * rate / 2 = rate / 4 by ring]
    exact hsum y
  have hlocal := BB_comp (aB_pos T) hd (fun x y z => T.dF_triangle x.1 y.1 z.1) hl hε₀
    (aB_up T) (aB_dn T) hnD hnD hb₁ hK hrate (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hsp hsu h₁ h₂
  have hS : T.L = S.L := rfl
  intro f y
  refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
  let g := H (E f)
  change ‖V (L g) y.1‖ ≤ (c * (S.L : ℝ) ^ 4 * ((B * Kh * (2 / ρ)) * K) * Real.sqrt N) *
    aB S y ^ (0 : ℤ) * ∑ z ∈ I, Real.exp (-(rate / 2 * dB S y z)) * nrmD S f z
  have hzero (z : Fine) (hz : hWDir S hM hR hD q z = 0) : g z = 0 := by
    change (hWDir S hM hR hD q z : ℂ) • E f z = 0
    simp [hz]
  have houtside (z : Bp S) (hz : z ∉ I) : g z.1 = 0 := by
    by_cases hbD : z.1 ∈ BD S D
    · apply hzero
      by_contra hw
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbD, hw⟩)
    · change (hWDir S hM hR hD q z.1 : ℂ) • blockSiteCorner hG S D f z.1 = 0
      rw [blockSiteCorner_apply, ite_eq_right hbD, smul_zero]
  let ν (z : Fine) := Real.exp (-(rate / 2 * S.dF y.1 z)) * ‖g z‖
  have hν₀ (z : Fine) : 0 ≤ ν z := by dsimp only [ν]; positivity
  have hνnear (z : Fine) (hz : ν z ≠ 0) :
      dist (S.ef z) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have hz' : hWDir S hM hR hD q z ≠ 0 := fun he => hz (by simp [ν, hzero z he])
    have h := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hz')
    linarith [sM_pos (S := S) q.1]
  by_cases hyχ : chiC hM hR (q := q) y.1 = 0
  · have hv : V (L g) y.1 = 0 := by
      change (chiC hM hR (q := q) y.1 : ℂ) • (X (H (L g)) y.1) -
        (hWDir S hM hR hD q y.1 : ℂ) • ((chiC hM hR (q := q) y.1 : ℂ) • X (L g) y.1) = 0
      simp [hyχ]
    rw [hv, norm_zero, ← hS]
    exact mul_nonneg (mul_nonneg (mul_nonneg hb (Real.sqrt_nonneg _)) (by simp))
      (Finset.sum_nonneg fun _ _ => by unfold nrmD; positivity)
  have hynear := chiC_near hM hR y.1 hyχ
  have hyT : (y.1 : Site (SequenceAverages.N0 T)) ∈ detB T.toDomSeq :=
    (detB_near_iff hM hR hqt hme heM (by linarith [sM_pos (S := S) q.1])).2 y.2
  let v : Bp T := ⟨y.1, hyT⟩
  have hVg := (hlocal g v).2 (Finset.mem_univ _)
  simp only [Function.comp_apply, show (4 : ℤ) + -4 = 0 by norm_num, zpow_zero, mul_one,
    show (-4 : ℤ).natAbs = 4 by norm_num,
    show (1 - 1 / 2 : ℝ) * rate = rate / 2 by ring] at hVg
  have hdcomp : ∀ z : Bp T, S.dF y.1 z.1 ≤ T.dF v.1 z.1 := fun z =>
    dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 z.1
  have ht : (∑ z : Bp T, Real.exp (-(rate / 2 * dB T v z)) * nrmD T g z) ≤
      ∑ z ∈ I, Real.exp (-(rate / 2 * dB S y z)) * nrmD S f z * Real.sqrt N := by
    calc
      _ ≤ ∑ z : Bp T, ν z.1 := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hdcomp z) (by positivity)))
      _ ≤ ∑ z : Bp S, ν z.1 := sum_BpT_le hM hR hqt hme heM ν hν₀ hνnear
      _ = ∑ z ∈ I, ν z.1 := (Finset.sum_filter_of_ne fun z _ hz => by
        by_contra h
        exact hz (by simp [ν, houtside z (fun hi => h (Finset.mem_filter.mp hi).2)])).symm
      _ ≤ _ := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hg : ‖g z.1‖ ≤ Real.sqrt N * ‖f z.1‖ := by
          change ‖(hWDir S hM hR hD q z.1 : ℂ) • E f z.1‖ ≤ _
          have hh : hWDir S hM hR hD q z.1 ∈ Set.Icc (0 : ℝ) 1 :=
            (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z.1)
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hh.2).trans (block_site_corner_norm hG S D f z)
        exact (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le).trans
          (le_of_eq (by unfold nrmD dB; ring))
  rw [zpow_zero, mul_one, ← hS]
  refine hVg.trans ((mul_le_mul_of_nonneg_left ht hb).trans (le_of_eq ?_))
  rw [← Finset.sum_mul]
  dsimp only [b]
  ring

end WalkLocal
end CoreLean
