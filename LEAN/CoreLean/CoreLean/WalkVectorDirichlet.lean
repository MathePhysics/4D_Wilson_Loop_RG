import CoreLean.WalkVecFirstRem
import CoreLean.WalkDirichletRemainder
import CoreLean.WalkScalarDirichlet

/-! The first vector remainder on the actual clipped Dirichlet cubes. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The vector operator of the local sequence, using the clipped domain
for its projection term. -/
noncomputable def vectorCubeOp (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ Forms := by
  classical
  exact if hq : (toDomainsDirichlet S hM hR hD).InD q then
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
      (scalarCubeDir (S := S) hM hR hme heM hD q)
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
  else 1

/-- The local vector Green operator compressed to the retained bonds. -/
noncomputable def vectorCubeGreen (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ Forms :=
  cinv (piF1 hG (scalarCubeDir hM hR hme heM hD q)) (vectorCubeOp hM hR hme heM hD hG U q)

/-- The unconstrained local terms used in the vector commutator identity. -/
noncomputable def vectorCubeBase (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ Forms := by
  classical
  exact if hq : (toDomainsDirichlet S hM hR hD).InD q then
    Asop (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG U
  else Asop S hG U

/-- The local (DPD^*) term on a retained walk cube. -/
noncomputable def vectorCubeProjectionPart (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ Forms := by
  classical
  exact if (toDomainsDirichlet S hM hR hD).InD q then
    vectorCubeBase hM hR hme heM hD hG U q - vectorCubeOp hM hR hme heM hD hG U q
  else 0

/-- The square partition on forms compressed to the retained bonds. -/
theorem dirichlet_vector_partition :
    let P : Module.End ℂ Forms := piF1 hG (S.ef ⁻¹' ΩD)
    ∑ q, P * (HL (hWDir S hM hR hD q) * HL (hWDir S hM hR hD q)) = P := by
  classical
  dsimp only
  refine LinearMap.ext fun f => funext fun μ => funext fun x => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  let D := S.ef ⁻¹' ΩD
  change ∑ q, (bondsOf D μ).indicator
      (fun z => piProj hG ((hWDir S hM hR hD q z : ℂ) •
        ((hWDir S hM hR hD q z : ℂ) • f μ z))) x =
    (bondsOf D μ).indicator (fun z => piProj hG (f μ z)) x
  by_cases hx : x ∈ bondsOf D μ
  · have hs (q : (WalkBridge.toScales S hM hR).Idx) :
        (hWDir S hM hR hD q x : ℂ) * (hWDir S hM hR hD q x : ℂ) =
          ((hWDir S hM hR hD q x ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow, pow_two]
    simp only [Set.indicator_of_mem hx, proj_smul, smul_smul, hs]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum S hM hR hD hx.1,
      Complex.ofReal_one, one_smul]
  · simp [Set.indicator_of_notMem hx]

private theorem dirichlet_local_inverse (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hK : IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
      (vectorCubeOp hM hR hme heM hD hG U q))) :
    let P : Module.End ℂ Forms := piF1 hG (S.ef ⁻¹' ΩD)
    let H : Module.End ℂ Forms := HL (hWDir S hM hR hD q)
    P * (H * vectorCubeOp hM hR hme heM hD hG U q *
      vectorCubeGreen hM hR hme heM hD hG U q * H) = P * (H * H) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir hM hR hme heM hD q
  let Δ := vectorCubeOp hM hR hme heM hD hG U q
  let w := hWDir S hM hR hD q
  refine LinearMap.ext fun f => funext fun μ => funext fun x => ?_
  have hP := congrFun (congrFun (P_T_cinv (piF1_idem hG C) hK (HL w f)) μ) x
  change (bondsOf D μ).indicator (fun z =>
      piProj hG ((w z : ℂ) • Δ (cinv (piF1 hG C) Δ (HL w f)) μ z)) x =
    (bondsOf D μ).indicator (fun z => piProj hG ((w z : ℂ) • ((w z : ℂ) • f μ z))) x
  by_cases hx : x ∈ bondsOf D μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    by_cases hw : w x = 0
    · simp [hw]
    have hc := hW_bond_cubeD hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (dir_cutoff_ne_zero hM hR hD hw) μ
    have hxc : x ∈ bondsOf C μ := by
      change x ∈ C ∧ x + unit _ μ ∈ C
      simp only [C, scalarCubeDir, dite_eq_left hq]
      exact ⟨⟨hx.1, hc.1⟩, ⟨hx.2, hc.2⟩⟩
    change (bondsOf C μ).indicator (fun z =>
        piProj hG (Δ (cinv (piF1 hG C) Δ (HL w f)) μ z)) x =
      (bondsOf C μ).indicator (fun z => piProj hG ((w z : ℂ) • f μ z)) x at hP
    rw [Set.indicator_of_mem hxc, Set.indicator_of_mem hxc] at hP
    rw [proj_smul, hP] <;> simp only [proj_smul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

private theorem dirichlet_base_local (hM2 : 2 ≤ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRMT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) :
    HL (N := N) (hWDir S hM hR hD q) * Asop S hG U =
      HL (hWDir S hM hR hD q) * vectorCubeBase hM hR hme heM hD hG U q := by
  classical
  refine LinearMap.ext fun f => funext fun μ => funext fun x => ?_
  let hq' := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hq' hme heM
  let w := hWDir S hM hR hD q
  have hbase : vectorCubeBase hM hR hme heM hD hG U q = Asop T hG U := by
    unfold vectorCubeBase
    exact dite_eq_left hq
  rw [hbase]
  change (w x : ℂ) • Asop S hG U f μ x = (w x : ℂ) • Asop T hG U f μ x
  by_cases hw : w x = 0
  · simp [hw]
  have hx := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hw)
  have hpos := sM_pos (S := S) q.1
  have hc := constraintOp_local hM hR hq' hme heM hM2 hRMS hRMT hn
    U ((1 : ℝ) : ℂ) f (x := x) (by linarith) μ
  have eqv : Asop S hG U f μ x = Asop T hG U f μ x := by
    let a : ℂ := (SequenceAverages.a0 S : ℝ)
    let ha : a ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
    let b := hessLin a hG ha U f μ x + (D0L a U ∘ₗ Ds1L a U) f μ x
    have h₁ : Asop S hG U f μ x =
        b + SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U 1 f μ x := rfl
    have h₂ : Asop T hG U f μ x =
        b + SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U 1 f μ x := rfl
    rw [h₁, h₂]
    exact congrArg (b + ·) (by simpa only [Complex.ofReal_one] using hc.symm)
  rw [eqv]

set_option maxHeartbeats 2800000 in
/-- The vector first remainder at the walk configuration on retained
Dirichlet bonds, using the operators of the actual clipped local domain. -/
theorem first_remainder_vec_dirichlet (U : Config N (SequenceAverages.N0 S))
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q))) :
    let D := S.ef ⁻¹' ΩD
    let P : Module.End ℂ Forms := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Forms :=
      fun q => HL (hWDir S hM hR hD q)
    let Gq := vectorCubeGreen hM hR hme heM hD hG U
    let Pq := vectorCubeProjectionPart hM hR hme heM hD hG U
    P * (Δ * WalkIdentities.G0 H Gq) = P - P * WalkIdentities.RG A (A - Δ) Pq H Gq := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let P : Module.End ℂ Forms := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let H (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ Forms :=
    HL (hWDir S hM hR hD q)
  let Gq := vectorCubeGreen hM hR hme heM hD hG U
  let Pq := vectorCubeProjectionPart hM hR hme heM hD hG U
  let Aq := vectorCubeBase hM hR hme heM hD hG U
  have hloc q : P * (H q * A * Gq q * H q) = P * (H q * Aq q * Gq q * H q) := by
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · have h := dirichlet_base_local hM hR hme heM hD hG hM2 hRMS hn U q hq (hRMT q hq)
      change H q * A = H q * Aq q at h
      rw [h]
    · have hbase : Aq q = A := by
        dsimp only [Aq, A]
        unfold vectorCubeBase
        exact dite_eq_right hq
      rw [hbase]
  have hinv q : P * (H q * (Aq q - Pq q) * Gq q * H q) = P * (H q * H q) := by
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · have hpq : Pq q = Aq q - vectorCubeOp hM hR hme heM hD hG U q := by
        simp only [Pq, vectorCubeProjectionPart, ite_eq_left hq, Aq]
      rw [hpq, sub_sub_cancel]
      exact dirichlet_local_inverse hM hR hme heM hD hG U q hq (hK q hq)
    · have hw : hWDir S hM hR hD q = 0 := by
        funext x
        simp [hWDir, Domains.hpu, hq]
      have hz : H q = 0 := by
        dsimp only [H]
        rw [hw]
        exact LinearMap.ext fun f => funext fun μ => funext fun x => by
          change ((0 : ℝ) : ℂ) • f μ x = 0
          simp
      simp [hz]
  change P * (Δ * WalkIdentities.G0 H Gq) = P - P * WalkIdentities.RG A (A - Δ) Pq H Gq
  have hsplit : Δ = A - (A - Δ) := (sub_sub_cancel A Δ).symm
  conv_lhs => rw [hsplit]
  unfold WalkIdentities.G0 WalkIdentities.RG
  rw [Finset.mul_sum, Finset.mul_sum]
  have hterm q := WalkIdentities.first_remainder_cube_P P A (A - Δ) (Aq q)
    (Pq q) (H q) (Gq q) (hloc q) (hinv q)
  simp only [hterm, mul_sub, Finset.sum_sub_distrib]
  rw [dirichlet_vector_partition hM hR hD hG, Finset.mul_sum]

/-- Projections for nested Dirichlet domains compose to the projection of
the smaller domain in either order. -/
theorem piF1_nested {n : ℕ} [NeZero n] {C D : Set (Site n)} (hCD : C ⊆ D) :
    piF1 hG D * piF1 hG C = piF1 hG C ∧ piF1 hG C * piF1 hG D = piF1 hG C := by
  have hz : piProj hG (0 : Mat) = 0 := by
    simpa using proj_smul hG (0 : ℂ) (0 : Mat)
  constructor <;> refine LinearMap.ext fun f => funext fun μ => funext fun x => ?_
  all_goals
    by_cases hx : x ∈ bondsOf C μ
    · have h := (show x ∈ bondsOf D μ from ⟨hCD hx.1, hCD hx.2⟩)
      simp [piF1, Set.indicator_apply, hx, h, piProj_idem, mul_apply_eq_comp]
    · simp [piF1, Set.indicator_apply, hx, mul_apply_eq_comp, hz]

set_option maxHeartbeats 2400000 in
/-- The vector Neumann series on the retained bonds once the compressed
vector remainder is contractive. -/
theorem vector_series_cubes (U : Config N (SequenceAverages.N0 S))
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q))) :
    let D := S.ef ⁻¹' ΩD
    let P : Module.End ℂ Forms := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Forms :=
      fun q => HL (hWDir S hM hR hD q)
    let Gq := vectorCubeGreen hM hR hme heM hD hG U
    let Pq := vectorCubeProjectionPart hM hR hme heM hD hG U
    let R := (P * WalkIdentities.RG A (A - Δ) Pq H Gq) * P
    ‖LinearMap.toContinuousLinearMap R‖ < 1 →
      IsUnit (ckern P Δ) ∧ cinv P Δ =
        WalkIdentities.G0 H Gq *
          ((∑' n : ℕ, LinearMap.toContinuousLinearMap R ^ n : Forms →L[ℂ] Forms) :
            Module.End ℂ Forms) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let P : Module.End ℂ Forms := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let H (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ Forms :=
    HL (hWDir S hM hR hD q)
  let Gq := vectorCubeGreen hM hR hme heM hD hG U
  let Pq := vectorCubeProjectionPart hM hR hme heM hD hG U
  let R := P * WalkIdentities.RG A (A - Δ) Pq H Gq
  intro hR₀
  change ‖LinearMap.toContinuousLinearMap (R * P)‖ < 1 at hR₀
  have hPP : P * P = P := LinearMap.ext (piF1_idem hG D)
  have hH q : P * H q = H q * P := LinearMap.ext (piF1_hmul hG D _)
  have hGq q : P * Gq q = Gq q ∧ Gq q * P = Gq q := by
    let C := scalarCubeDir hM hR hme heM hD q
    let E : Module.End ℂ Forms := piF1 hG C
    let K := vectorCubeOp hM hR hme heM hD hG U q
    let V := cinv E K
    change P * V = V ∧ V * P = V
    have hCD : C ⊆ D := by
      unfold C scalarCubeDir
      split_ifs
      · exact Set.inter_subset_left
      · exact Set.empty_subset _
    obtain ⟨hPE, hEP⟩ := piF1_nested hG hCD
    have h₁ : E * V = V := LinearMap.ext (P_cinv (T := K) (piF1_idem hG C))
    have h₂ : V * E = V := LinearMap.ext (cinv_P (T := K) (piF1_idem hG C))
    change P * E = E at hPE
    change E * P = E at hEP
    constructor
    · calc P * V = P * (E * V) := congrArg (P * ·) h₁.symm
        _ = V := by rw [← mul_assoc, hPE, h₁]
    · calc V * P = (V * E) * P := congrArg (· * P) h₂.symm
        _ = V := by rw [mul_assoc, hEP, h₂]
  have hPG : P * WalkIdentities.G0 H Gq = WalkIdentities.G0 H Gq := by
    unfold WalkIdentities.G0
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [← mul_assoc, ← mul_assoc, hH, mul_assoc (H q), (hGq q).1]
  have hGP : WalkIdentities.G0 H Gq * P = WalkIdentities.G0 H Gq := by
    unfold WalkIdentities.G0
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by
      rw [mul_assoc, ← hH, ← mul_assoc, mul_assoc (H q), (hGq q).2]
  have hf := first_remainder_vec_dirichlet hM hR hme heM hD hG U hM2 hRMS hn hRMT hK
  change P * (Δ * WalkIdentities.G0 H Gq) = P - R at hf
  have hPR : P * R = R := by
    dsimp only [R]
    rw [← mul_assoc, hPP]
  exact WalkGSeries.cinv_series P Δ (WalkIdentities.G0 H Gq) R hPP hPG hGP
    (by rw [mul_assoc, hf, hPR]) hR₀

end WalkLocal
end CoreLean
