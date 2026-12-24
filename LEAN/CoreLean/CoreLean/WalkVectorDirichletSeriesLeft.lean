module

public import CoreLean.WalkVectorDirichletAdjoint
public import CoreLean.WalkVectorDirichletContraction

@[expose] public section

/-! Left Neumann expansion of the retained vector inverse. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse ConcretePairing PairConcrete SequenceSymmetry CriticalSequence
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "CLM" => Forms →L[ℂ] Forms
-- Transpose the first-remainder identity before multiplying by the compressed inverse.
/-- With the transposed remainder contractive, the vector Neumann
series acts on the left of the first approximation. -/
theorem vector_dirichlet_series_left
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified)
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) :
    let D := S.ef ⁻¹' ΩD
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let Pr : Op := piF1 hG D
    let Δ := DeltaAD S hG d.inN d.log U 1 D (aC_ne S)
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let Rt : Op := ∑ q, Pr * vectorDirichletFactorT hG hM hR hme heM hD U q * Pr
    UnitG' S hG d → UnitMD S hG d → IsUnit (ckern Pr Δ) →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q))) →
    ‖LinearMap.toContinuousLinearMap Rt‖ < 1 →
    cinv Pr Δ =
      ((∑' n : ℕ, LinearMap.toContinuousLinearMap Rt ^ n : CLM) : Op) *
        WalkIdentities.G0 H F := by
  classical
  dsimp only
  intro hG' hM' hKG hCube hsmall
  let D := S.ef ⁻¹' ΩD
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
  let Pr : Op := piF1 hG D
  let Δ := DeltaAD S hG d.inN d.log U 1 D (aC_ne S)
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let R := (Pr * WalkIdentities.RG (Asop S hG U) (Asop S hG U - Δ)
    (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * Pr
  let Rt : Op := ∑ q, Pr * vectorDirichletFactorT hG hM hR hme heM hD U q * Pr
  let G₀ := WalkIdentities.G0 H F
  let G₁ := cinv Pr Δ
  let Δc := Pr * Δ * Pr
  let B := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
  have hPi (l k : Forms) : B (Pr l) k = B l (Pr k) := piF1_symm hG D (aC S) l k
  have hFq (q : (WalkBridge.toScales S hM hR).Idx) : Pr * F q = F q ∧ F q * Pr = F q := by
    let C := scalarCubeDir hM hR hme heM hD q
    let P : Op := piF1 hG C
    have hCD : C ⊆ D := by
      dsimp only [C, scalarCubeDir]
      split_ifs
      · exact Set.inter_subset_left
      · exact Set.empty_subset _
    obtain ⟨hl, hr⟩ := piF1_nested hG hCD
    change Pr * P = P at hl
    change P * Pr = P at hr
    have hp (x : Forms) : P (F q x) = F q x := P_cinv (piF1_idem hG C) x
    have hq (x : Forms) : F q (P x) = F q x := cinv_P (piF1_idem hG C) x
    have hPf : P * F q = F q := LinearMap.ext hp
    have hFp : F q * P = F q := LinearMap.ext hq
    constructor
    · calc Pr * F q = Pr * (P * F q) := congrArg (Pr * ·) hPf.symm
        _ = F q := by rw [← mul_assoc, hl, hPf]
    · calc F q * Pr = (F q * P) * Pr := congrArg (· * Pr) hFp.symm
        _ = F q := by rw [mul_assoc, hr, hFp]
  have hH q : Pr * H q = H q * Pr := LinearMap.ext (piF1_hmul hG D _)
  have hPG : Pr * G₀ = G₀ := by
    dsimp only [G₀, WalkIdentities.G0]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [← mul_assoc, ← mul_assoc, hH, mul_assoc (H q), (hFq q).1]
  have hGP : G₀ * Pr = G₀ := by
    dsimp only [G₀, WalkIdentities.G0]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by
      rw [mul_assoc, ← hH, ← mul_assoc, mul_assoc (H q), (hFq q).2]
  have hK (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) := (hCube q hq).2.2
  have hFirst : Δc * G₀ = Pr - R := by
    have h := first_remainder_vec_dirichlet hM hR hme heM hD hG U hM2 hRMS hn hRMT hK
    have he := congrArg (· * Pr) h
    have hPP : Pr * Pr = Pr := LinearMap.ext (piF1_idem hG D)
    change (Pr * (Δ * G₀)) * Pr = (Pr - Pr * WalkIdentities.RG (Asop S hG U) (Asop S hG U - Δ)
      (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * Pr at he
    rw [mul_assoc, mul_assoc, hGP, sub_mul, hPP] at he
    simpa only [Δc, R, mul_assoc, hPG] using he
  have ha : WalkIdentities.IsAdj B Δc Δc := by
    intro f g
    change B (Pr (Δ (Pr f))) g = B f (Pr (Δ (Pr g)))
    rw [hPi (Δ (Pr f)) g, ← hPi f (Δ (Pr g))]
    exact DAD_symm S hG d hG' hM' _ _ (piF1_idem hG D _) (piF1_idem hG D _)
  have hG₀s : WalkIdentities.IsAdj B G₀ G₀ := by
    apply WalkIdentities.IsAdj.sum
    intro q
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      obtain ⟨hGT, hMT, hKG⟩ := hCube q hq
      have hUnit : IsUnit (ckern (piF1 hG C)
          (DeltaAD T hG dT.inN dT.log dT.U dT.aa C (aC_ne T))) := by
        have hOp : vectorCubeOp hM hR hme heM hD hG U q =
            DeltaAD T hG dT.inN dT.log dT.U dT.aa C (aC_ne T) := by
          unfold vectorCubeOp
          exact dite_eq_left hq
        rwa [hOp] at hKG
      have hF' : WalkIdentities.IsAdj B (F q) (F q) := by
        intro f g
        dsimp only [B, F]
        rw [vectorCubeGreen_active hM hR hme heM hD hG U q hq]
        exact GsD_symm T hG dT hGT hMT hUnit f g
      have hH' : WalkIdentities.IsAdj B (H q) (H q) := HL_pairForm1_symm (aC S) _
      simpa only [mul_assoc] using (hH'.mul hF').mul hH'
    · have hzero : H q = 0 := by
        refine LinearMap.ext fun f => funext fun i => funext fun x => ?_
        change (hWDir S hM hR hD q x : ℂ) • f i x = _
        simp [hWDir, Domains.hpu, hq]
      simp [hzero, WalkIdentities.IsAdj]
  have hR : WalkIdentities.IsAdj B R Rt := by
    have hs := WalkIdentities.IsAdj.sum (B := B) Finset.univ
      (vector_dirichlet_factor_families_adjoint hG hM hR hme heM hD U hU hG' hM' hCube)
    have he : R = ∑ q, Pr * vectorDirichletFactor hM hR hme heM hD hG U q * Pr := by
      dsimp only [R, WalkIdentities.RG]
      rw [Finset.mul_sum, Finset.sum_mul]
      rfl
    rwa [← he] at hs
  have hleft : G₀ * Δc = Pr - Rt := by
    have hp : WalkIdentities.IsAdj B Pr Pr := hPi
    have hr := hp.sub hR
    have ha' := ha.mul hG₀s
    rw [hFirst] at ha'
    apply LinearMap.ext
    intro g
    apply sub_eq_zero.mp
    exact (pairForm1_nondegenerate (N := N) (SequenceAverages.a0_pos S)).2 _ fun f => by
      change B f ((G₀ * Δc) g - (Pr - Rt) g) = 0
      rw [map_sub, ← ha' f g, hr f g, sub_self]
  have hP₁ : Pr * G₁ = G₁ := LinearMap.ext (P_cinv (piF1_idem hG D))
  have hΔG : Δc * G₁ = Pr := by
    dsimp only [Δc]
    rw [mul_assoc, hP₁]
    exact LinearMap.ext (P_T_cinv (piF1_idem hG D) hKG)
  have hEq : (1 - Rt) * G₁ = G₀ := by
    calc
      _ = (Pr - Rt) * G₁ := by rw [sub_mul, one_mul, sub_mul, hP₁]
      _ = G₀ * (Δc * G₁) := by rw [← hleft, mul_assoc]
      _ = G₀ := by rw [hΔG, hGP]
  let Rc := LinearMap.toContinuousLinearMap Rt
  let M := ∑' n : ℕ, Rc ^ n
  have hinv : M * (1 - Rc) = 1 :=
    (WalkProduct.one_sub_inverse Rc (summable_geometric_of_norm_lt_one hsmall)).1
  have hInvOp : (M : Op) * (1 - Rt) = 1 := LinearMap.ext fun f =>
    congrArg (fun A : CLM => A f) hinv
  change G₁ = (M : Op) * G₀
  rw [← hEq, ← mul_assoc, hInvOp, one_mul]

end WalkLocal
end CoreLean
