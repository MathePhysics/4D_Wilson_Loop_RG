import CoreLean.WalkVectorDirichletProjectionContribution

/-! Composition of the local Green operator with the projection
difference in the transposed vector remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 3200000 in
-- The cutoff selects the intermediate output blocks of the projection.
open scoped Classical in
private theorem transposed_projection_comp
    (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (A : Op) (Yi : Finset (Bp S)) {Bv Bg b ρ c : ℝ} (hBv : 0 ≤ Bv) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 4 * dB S y z)) ≤ c)
    (hρv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg) :
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let I := ptsB hM hR q
    BB (aB S) (dB S) (HL (blkI S I) * A * HL (blkI S Yi) : Op) (nrmB1 S) (nrmB1 S) I Yi
      (4 * ‖(((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹)‖ ^ 2 * b) (-2) ρ →
    BB (aB S) (dB S) (H * F * H * A * HL (blkI S Yi) : Op) (nrmB1 S) (nrmB1 S) I Yi
      (c * (S.L : ℝ) ^ 2 * (32 * Real.sqrt N * b * Bv)) 0 (ρ / 2) := by
  classical
  dsimp only
  intro hp
  let H : Op := HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let I := ptsB hM hR q
  let h := hWDir S hM hR hD q
  have hcut (v : Forms) : H (HL (blkI S I) v) = H v := by
    funext μ x
    by_cases hx : h x = 0
    · change (h x : ℂ) • ((blkI S I x : ℂ) • v μ x) = (h x : ℂ) • v μ x
      rw [hx, Complex.ofReal_zero, zero_smul, zero_smul]
    · have hm := dir_cutoff_block_mem hM hR hD hx
      have hh : blkI S I x = 1 := by unfold blkI; exact ite_eq_left hm
      change (h x : ℂ) • ((blkI S I x : ℂ) • v μ x) = (h x : ℂ) • v μ x
      rw [hh, Complex.ofReal_one, one_smul]
  have hv := vector_cutoff_green_BB hM hR hme heM hD hG U hM3 q hq hBv hρ hρv hkernel
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε₀ := div_nonneg (Real.log_nonneg hL₁) (by positivity : 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  have hρ' : (1 / 2 : ℝ) * ρ / 2 = ρ / 4 := by ring
  have hnorm (v : Forms) (y : Bp S) : 0 ≤ nrmB1 S v y :=
    Finset.sum_nonneg fun _ _ => nrmB_nonneg _ _
  have hc := BB_comp (aB_pos S) (dB_nonneg S) (fun y z w => S.dF_triangle y.1 z.1 w.1)
    hL₁ hε₀ (aB_up S) (aB_dn S) hnorm hnorm
    (by positivity : 0 ≤ 8 * Real.sqrt N * SequenceAverages.a0 S ^ 2 * Bv)
    (by positivity : 0 ≤ 4 * ‖(((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹)‖ ^ 2 * b) hρ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rwa [hρ', show (-2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat]) (by rwa [hρ']) hv hp
  have ha := (SequenceAverages.a0_pos S).ne'
  have hcoef :
      (8 * Real.sqrt N * SequenceAverages.a0 S ^ 2 * Bv) *
        (4 * ‖(((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹)‖ ^ 2 * b) =
      32 * Real.sqrt N * b * Bv := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
    field_simp [ha] <;> ring
  rw [show (2 + -2 : ℤ) = 0 by norm_num, show (-2 : ℤ).natAbs = 2 by norm_num,
    show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, hcoef] at hc
  refine BB_congr (fun v => ?_) hc
  simp only [Function.comp_apply, mul_apply_eq_comp]
  change H (F (H (HL (blkI S I) (A (HL (blkI S Yi) v))))) =
    H (F (H (A (HL (blkI S Yi) v))))
  rw [hcut]

set_option maxHeartbeats 2800000 in
open scoped Classical in
/-- Compose the clipped Green kernel with an already assembled directed
vector projection difference. The input mask restricts its source blocks. -/
theorem vector_transposed_projection_difference_of_BB
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (Yi : Finset (Bp S)) {Bv Bg b ρ c : ℝ} (hBv : 0 ≤ Bv) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 4 * dB S y z)) ≤ c)
    (hρv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dt := scalarCubeDir (S := S) hM hR hme heM hD q
    let Q : Op := vectorDirichletDP hG T U Dt
    let E : Op := vectorDirichletDP hG S U D - Q
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let I := ptsB hM hR q
    let a := SequenceAverages.a0 S
    BB (aB S) (dB S) (HL (blkI S I) * E : Op) (nrmB1 S) (nrmB1 S) I Finset.univ
      ((a ^ 2)⁻¹ * b) (-2) ρ →
    BB (aB S) (dB S) (H * F * H * E * HL (blkI S Yi) : Op) (nrmB1 S) (nrmB1 S) I Yi
      (c * (S.L : ℝ) ^ 2 * (8 * Real.sqrt N * b * Bv)) 0 (ρ / 2) := by
  classical
  dsimp only
  intro hSource
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dt := scalarCubeDir (S := S) hM hR hme heM hD q
  let Q : Op := vectorDirichletDP hG T U Dt
  let E : Op := vectorDirichletDP hG S U D - Q
  let I := ptsB hM hR q
  let a := SequenceAverages.a0 S
  have hMask (f : Forms) (z : Bp S) :
      nrmB1 S (HL (blkI S Yi) f) z = if z ∈ Yi then nrmB1 S f z else 0 := by
    unfold nrmB1
    have h (i : Fin 4) : nrmB S (HL (blkI S Yi) f i) z =
        if z ∈ Yi then nrmB S (f i) z else 0 :=
      nrmB_blkI Yi (f i) z
    simp only [h]
    split_ifs <;> simp
  have h₀ : 4 * ‖((a : ℂ)⁻¹)‖ ^ 2 * (b / 4) = (a ^ 2)⁻¹ * b := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le, inv_pow]
    ring
  have h := transposed_projection_comp hM hR hme heM hD hG U hM3 q hq E Yi
    hBv (show 0 ≤ b / 4 by positivity) hρ hε hsum hρv hkernel
  rw [h₀] at h
  have hRestricted : BB (aB S) (dB S) (HL (blkI S I) * E * HL (blkI S Yi) : Op)
      (nrmB1 S) (nrmB1 S) I Yi ((a ^ 2)⁻¹ * b) (-2) ρ := by
    intro f y
    have hh := hSource (HL (blkI S Yi) f) y
    simp only [mul_apply_eq_comp] at hh ⊢
    have he : (∑ z : Bp S, Real.exp (-(ρ * dB S y z)) * nrmB1 S (HL (blkI S Yi) f) z) =
        ∑ z ∈ Yi, Real.exp (-(ρ * dB S y z)) * nrmB1 S f z := by
      rw [← Finset.sum_subset (Finset.subset_univ Yi) (fun z _ hz => by rw [hMask, if_neg hz, mul_zero])]
      exact Finset.sum_congr rfl fun z hz => by rw [hMask, if_pos hz]
    rw [he] at hh
    exact hh
  simpa only [show 32 * Real.sqrt N * (b / 4) * Bv = 8 * Real.sqrt N * b * Bv by ring]
    using h hRestricted

set_option maxHeartbeats 3200000 in
-- The cutoff selects the intermediate output blocks of the projection difference.
open scoped Classical in
/-- The transposed projection-difference contribution has block order
zero by composing the two already scaled bounds in their actual order. -/
theorem vector_transposed_projection_difference_bound
    (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (Yi : Finset (Bp S)) {Bv Bg b ρ c : ℝ} (hBv : 0 ≤ Bv) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 4 * dB S y z)) ≤ c)
    (hρv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : Module.End ℂ (Fine → Mat) := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let A := vectorDirichletDP hG S U D
    let Al : Op := vectorDirichletDP hG T U Dl
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let I := ptsB hM hR q
    (∀ κ ν : Fin 4, BB (aB S) (dB S)
      (fun f => hmul (blkI S I) ((DfwL S U κ * (P - Pl) * DbwL S U ν : Module.End ℂ (Fine → Mat))
        (hmul (blkI S Yi) f))) (nrmB S) (nrmB S) I Yi b (-2) ρ) →
    BB (aB S) (dB S) (H * F * H * (A - Al) * HL (blkI S Yi) : Op)
      (nrmB1 S) (nrmB1 S) I Yi
      (c * (S.L : ℝ) ^ 2 * (32 * Real.sqrt N * b * Bv)) 0 (ρ / 2) := by
  dsimp only
  intro hproj
  exact transposed_projection_comp hM hR hme heM hD hG U hM3 q hq _ Yi
    hBv hb hρ hε hsum hρv hkernel
    (vector_dirichlet_projection_difference_BB hM hR hme heM hD hG U q hq _ Yi hb hproj)

set_option maxHeartbeats 2700000 in
-- The scalar estimate spends part of its decay crossing the gap to the cutoff.
open scoped Classical in
/-- The global projection term for exterior sources in the transposed
remainder. The distance to the cutoff gives the inverse-large-block factor. -/
theorem vector_transposed_projection_exterior_bound
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    {Bv Bg b ρ c : ℝ} (hBv : 0 ≤ Bv) (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c)
    (hρv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ / 2 ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg) :
    let D := S.ef ⁻¹' ΩD
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let A := vectorDirichletDP hG S U D
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let O := outF hM hR (q := q)
    (∀ κ ν : Fin 4, BB (aB S) (dB S)
      (DfwL S U κ * P * DbwL S U ν : Module.End ℂ (Fine → Mat))
      (nrmB S) (nrmB S) Finset.univ Finset.univ b (-2) ρ) →
    BB (aB S) (dB S) (H * F * H * A * HL (blkI S O) : Op)
      (nrmB1 S) (nrmB1 S) (ptsB hM hR q) O
      ((c * (S.L : ℝ) ^ 2 * (32 * Real.sqrt N * (b * (8 * (S.L : ℝ) ^ 3 / ρ)) * Bv)) /
        (S.L : ℝ) ^ S.mM) 0 (ρ / 4) := by
  classical
  dsimp only
  intro hP
  let hqt := inD_of_inDdir S hM hR hD hq
  let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
  let I := ptsB hM hR q
  let O := outF hM hR (q := q)
  let L := (S.L : ℝ)
  let M := L ^ S.mM
  let gap := M / (4 * L ^ 3)
  let b' := b * ((8 * L ^ 3 / ρ) / M)
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hL _
  have hb' : 0 ≤ b' := by dsimp only [b']; positivity
  have hgap (y : Bp S) (hy : y ∈ I) (z : Bp S) (hz : z ∈ O) : gap ≤ dB S y z :=
    (projectionNearF_distance hM hR hqt hML y (ptsB_subset_projectionNearF hM hR q hy)).2
      z.1 (Finset.mem_filter.mp hz).2
  have hgain : b * Real.exp (-(ρ / 2 * gap)) ≤ b' := by
    have hp : 0 < ρ / 2 * gap := by dsimp only [gap]; positivity
    have he : Real.exp (-(ρ / 2 * gap)) ≤ (ρ / 2 * gap)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hp ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    refine (mul_le_mul_of_nonneg_left he hb).trans_eq ?_
    dsimp only [b', gap]
    field_simp [hρ.ne', hM₀.ne', hL.ne'] <;> ring
  have hproj (κ ν : Fin 4) := BB_gain (fun f y => nrmB_nonneg f y) hρ.le
    (fun y _ => mul_nonneg hb (zpow_pos (aB_pos S y) _).le) hgap
    (BB_blk_out (BB_blk_in hb (hP κ ν)))
  have hv := BB_vector_of_mixed_scalar S U P ((SequenceAverages.a0 S : ℝ) : ℂ) I O
    hb' (fun κ ν => BB_mono (fun f y => nrmB_nonneg f y) (aB_pos S) hgain (hproj κ ν))
  have hr : ρ / 2 / 4 = ρ / 8 := by ring
  have hc := transposed_projection_comp hM hR hme heM hD hG U hM3 q hq
    (vectorDirichletDP hG S U (S.ef ⁻¹' ΩD)) O hBv hb' (by positivity : 0 ≤ ρ / 2)
    (by rwa [hr]) (by rwa [hr]) hρv hkernel hv
  rw [show ρ / 2 / 2 = ρ / 4 by ring] at hc
  have he : c * L ^ 2 * (32 * Real.sqrt N * b' * Bv) =
      c * L ^ 2 * (32 * Real.sqrt N * (b * (8 * L ^ 3 / ρ)) * Bv) / M := by
    dsimp only [b']
    ring
  rw [he] at hc
  exact hc

set_option maxHeartbeats 2200000 in
-- The exterior block mask commutes with the Lie projection on retained bonds.
/-- On exterior inputs the actual transposed factor is the elliptic
term plus the global projection term. The local projection term
vanishes because the cutoff kills the masked source. -/
theorem vector_factor_transposed_exterior
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM) (J : Forms)
    (hJ : piF1 hG (S.ef ⁻¹' ΩD) J = J) :
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let A := Asop S hG U
    let P := vectorDirichletDP hG S U (S.ef ⁻¹' ΩD)
    let K := H * A - A * H
    let O := HL (blkI S (outF hM hR (q := q)))
    vectorDirichletFactorT hG hM hR hme heM hD U q (O J) =
      -(H (F (K (O J)))) + (H * F * H * P * O) J := by
  classical
  dsimp only
  let H : Op := HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let A := Asop S hG U
  let P := vectorDirichletDP hG S U (S.ef ⁻¹' ΩD)
  let O : Op := HL (blkI S (outF hM hR (q := q)))
  let hqt := inD_of_inDdir S hM hR hD hq
  have hOJ : piF1 hG (S.ef ⁻¹' ΩD) (O J) = O J := by
    dsimp only [O]
    rw [piF1_hmul, hJ]
  have hzero : H (O J) = 0 := by
    funext i x
    change (hWDir S hM hR hD q x : ℂ) • ((blkI S (outF hM hR (q := q)) x : ℂ) • J i x) = 0
    by_cases hz : hWDir S hM hR hD q x = 0
    · rw [hz, Complex.ofReal_zero, zero_smul]
    · let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
      have hy := dir_cutoff_block_mem hM hR hD hz
      have hyin := (projectionNearF_distance hM hR hqt hML y
        (ptsB_subset_projectionNearF hM hR q hy)).1
      have hyout : y ∉ outF hM hR (q := q) := fun h =>
        (Finset.mem_filter.mp hyin).2 (Finset.mem_filter.mp h).2
      have hb : blkI S (outF hM hR (q := q)) x = 0 := by
        unfold blkI
        exact ite_eq_right hyout
      rw [hb, Complex.ofReal_zero, zero_smul, smul_zero]
  have he := vector_factor_transposed_dirichlet hG hM hR hme heM hD U hU q hq (O J) hOJ
  dsimp only at he
  rw [he]
  let Q : Op := vectorDirichletDP hG (cubeT hM hR hqt hme heM) U
    (scalarCubeDir (S := S) hM hR hme heM hD q)
  change H (F (-(H (A (O J)) - A (H (O J))) + H (P (O J)) - Q (H (O J)))) =
    -(H (F (H (A (O J)) - A (H (O J))))) + H (F (H (P (O J))))
  simp only [hzero, map_zero, sub_zero, map_add, map_neg]

set_option maxHeartbeats 2400000 in
-- Keep the three estimated terms in the same order as the transposed identity.
/-- The actual transposed factor on retained input splits into the
elliptic term, the projection difference, and the local commutator. -/
theorem vector_factor_transposed_terms
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (J : Forms) (hJ : piF1 hG (S.ef ⁻¹' ΩD) J = J) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let A := Asop S hG U
    let K := H * A - A * H
    let P := vectorDirichletDP hG S U (S.ef ⁻¹' ΩD)
    let Q : Op := vectorDirichletDP hG T U C
    vectorDirichletFactorT hG hM hR hme heM hD U q J =
      -(H (F (K J))) + (H * F * H * (P - Q)) J + H (F (H (Q J) - Q (H J))) := by
  dsimp only
  let H : Op := HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let A := Asop S hG U
  let P := vectorDirichletDP hG S U (S.ef ⁻¹' ΩD)
  let Q : Op := vectorDirichletDP hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U
    (scalarCubeDir (S := S) hM hR hme heM hD q)
  let k := H (A J) - A (H J)
  have he := vector_factor_transposed_dirichlet hG hM hR hme heM hD U hU q hq J hJ
  dsimp only at he
  rw [he]
  change H (F (-k + H (P J) - Q (H J))) =
    -(H (F k)) + H (F (H ((P - Q) J))) + H (F (H (Q J) - Q (H J)))
  have hsplit : -k + H (P J) - Q (H J) = -k + H ((P - Q) J) + (H (Q J) - Q (H J)) := by
    rw [LinearMap.sub_apply, H.map_sub]
    abel
  rw [hsplit]
  simp only [map_add, map_neg]

end WalkLocal
end CoreLean
