import CoreLean.WalkVectorDirichletProjectionTranspose
import CoreLean.SFDirichletSymm

/-! Bilinear transposition of the compressed vector factors. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse ConcretePairing SequenceSymmetry PairConcrete CriticalSequence
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- Multiplication by the cutoff is symmetric for the bilinear pairing. -/
theorem HL_pairForm1_symm {n : ℕ} [NeZero n] (a : ℂ) (h : Site n → ℝ)
    (f g : Form1 N n) :
    pairForm1 a (HL h f) g = pairForm1 a f (HL h g) := by
  simp only [pairForm1_apply', wpair_apply, HL_apply, hmul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]

omit [NeZero N] in
private theorem D0L_Ds1L_symm {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n)
    (f g : Form1 N n) :
    pairForm1 a (D0L a U (Ds1L a U f)) g = pairForm1 a f (D0L a U (Ds1L a U g)) := by
  rw [D0L_transpose, pairForm1_symm a f, D0L_transpose, pairForm0_symm]

/-- The unconstrained elliptic operator is symmetric on retained Lie forms. -/
theorem Asop_pairForm1_symm (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (D : Set (Site (SequenceAverages.N0 S))) (f g : Form1 N (SequenceAverages.N0 S))
    (hf : piF1 hG D f = f) (hg : piF1 hG D g = g) :
    pairForm1 (aC S) (Asop S hG U f) g = pairForm1 (aC S) f (Asop S hG U g) := by
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
  have hH := hess_symm S hG d f g hf hg
  have hC := constraintOp_symm S d f g
  have hD := D0L_Ds1L_symm (aC S) U f g
  dsimp only [d] at hH hC
  simp only [Asop, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hH hD) hC

/-- The gradient–projection–divergence term has the same bilinear
symmetry as the clipped scalar projection. -/
theorem vectorDirichletDP_pairForm1_symm (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (D : Set (Site (SequenceAverages.N0 S))) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    UnitG' S hG d → UnitMD S hG d →
    ∀ f g : Form1 N (SequenceAverages.N0 S),
      pairForm1 (aC S) (vectorDirichletDP hG S U D f) g =
        pairForm1 (aC S) f (vectorDirichletDP hG S U D g) := by
  dsimp only
  intro hG' hM f g
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
  let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let R := RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  have hP (l k : Form0 N (SequenceAverages.N0 S)) :
      pairForm0 (aC S) (P l) k = pairForm0 (aC S) l (P k) := by
    have hR := RsD_symm S hG d hG' hM l k
    change pairForm0 (aC S) ((piF0 hG D - P) l) k =
      pairForm0 (aC S) l ((piF0 hG D - P) k) at hR
    simp only [LinearMap.sub_apply, map_sub] at hR
    rw [piF0_symm hG D] at hR
    exact (sub_right_inj.mp hR)
  change pairForm1 (aC S) (D0L (aC S) U (P (Ds1L (aC S) U f))) g =
    pairForm1 (aC S) f (D0L (aC S) U (P (Ds1L (aC S) U g)))
  rw [D0L_transpose, hP, pairForm1_symm (aC S) f, D0L_transpose, pairForm0_symm]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 4100000 in
-- The local Green field is retained in both domains.
/-- The transposed factor is the bilinear adjoint of the forward
factor after compressing both to the retained bonds. -/
theorem vector_dirichlet_factors_adjoint
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
    let P : Op := piF1 hG D
    UnitG' S hG d → UnitMD S hG d → UnitG' T hG dT → UnitMD T hG dT →
    IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q)) →
    WalkIdentities.IsAdj (pairForm1 (aC S))
      (P * vectorDirichletFactor hM hR hme heM hD hG U q * P)
      (P * vectorDirichletFactorT hG hM hR hme heM hD U q * P) := by
  classical
  dsimp only
  intro hG' hPD hGT' hPC hKG
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
  let P : Op := piF1 hG D
  let H : Op := HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let A := Asop S hG U
  let PG := vectorDirichletDP hG S U D
  let PL : Op := vectorDirichletDP hG T U C
  let Vf := vectorDirichletFactor hM hR hme heM hD hG U q
  let Vt := vectorDirichletFactorT hG hM hR hme heM hD U q
  let B := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
  have hPi (f g : Forms) : B (P f) g = B f (P g) := piF1_symm hG D (aC S) f g
  have hH (f g : Forms) : B (H f) g = B f (H g) := HL_pairForm1_symm (aC S) _ f g
  have hPG (f g : Forms) : B (PG f) g = B f (PG g) :=
    vectorDirichletDP_pairForm1_symm hG S U D hG' hPD f g
  have hPL (f g : Forms) : B (PL f) g = B f (PL g) :=
    vectorDirichletDP_pairForm1_symm hG T U C hGT' hPC f g
  have hF (f g : Forms) : B (F f) g = B f (F g) := by
    have hUnit : IsUnit (ckern (piF1 hG C)
        (DeltaAD T hG dT.inN dT.log dT.U dT.aa C (aC_ne T))) := by
      have hOp : vectorCubeOp hM hR hme heM hD hG U q =
          DeltaAD T hG dT.inN dT.log dT.U dT.aa C (aC_ne T) := by
        unfold vectorCubeOp
        exact dite_eq_left hq
      rwa [hOp] at hKG
    dsimp only [F, B]
    rw [vectorCubeGreen_active hM hR hme heM hD hG U q hq]
    exact GsD_symm T hG dT hGT' hPC hUnit f g
  have hSub : C ⊆ D := by
    dsimp only [C, scalarCubeDir]
    rw [dite_eq_left hq]
    exact Set.inter_subset_left
  intro f g
  let f' := P f
  let g' := P g
  let v := F (H f')
  let k := H (A v) - A (H v)
  let w := -(H (A g') - A (H g')) + H (PG g') - PL (H g')
  have hg' : P g' = g' := piF1_idem hG D g
  have hvC : piF1 hG C v = v := P_cinv (piF1_idem hG C) (H f')
  have hv : P v = v := by
    have hn := LinearMap.congr_fun (piF1_nested hG hSub).1 v
    change P (piF1 hG C v) = piF1 hG C v at hn
    rwa [hvC] at hn
  have hHv : P (H v) = H v := by
    change piF1 hG D (HL _ v) = _
    rw [piF1_hmul, hv]
  have hHg : P (H g') = H g' := by
    change piF1 hG D (HL _ g') = _
    rw [piF1_hmul, hg']
  have hA (a b : Forms) (ha : P a = a) (hb : P b = b) :
      B (A a) b = B a (A b) := Asop_pairForm1_symm hG S U D a b ha hb
  have hk : B k g' = B v (-(H (A g') - A (H g'))) := by
    dsimp only [k]
    simp only [map_neg, map_sub, LinearMap.neg_apply, LinearMap.sub_apply]
    rw [hH (A v) g', hA v _ hv hHg, hA _ g' hHv hg', hH v (A g')]
    abel
  have hFw : Vf f' = k + PG (H v) - H (PL v) := by
    have he : Vf f' = k + (PG - PL) (H v) + (PL (H v) - H (PL v)) :=
      vector_factor_dirichlet hG hM hR hme heM hD U hU q hq f'
    rw [he, LinearMap.sub_apply]
    abel
  have hTw : Vt g' = H (F w) := vector_factor_transposed_dirichlet hG hM hR hme heM hD U hU q hq g' hg'
  change B (P (Vf f')) g = B f (P (Vt g'))
  rw [hPi (Vf f') g, ← hPi f (Vt g'), hFw, hTw]
  calc
    _ = B v w := by
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
      rw [hk, hPG (H v) g', hH v (PG g'), hH (PL v) g', hPL v (H g')]
      simp only [w, map_sub, map_add]
    _ = B f' (H (F w)) := by
      change B (F (H f')) w = _
      rw [hF, hH]

set_option maxHeartbeats 1800000 in
-- Cubes absent from the retained walk partition have zero cutoff.
/-- The compressed forward and transposed families are adjoints on
the full index set used by the retained remainder. -/
theorem vector_dirichlet_factor_families_adjoint
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified) :
    let D := S.ef ⁻¹' ΩD
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let P : Op := piF1 hG D
    UnitG' S hG d → UnitMD S hG d →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q))) →
    ∀ q, WalkIdentities.IsAdj (pairForm1 (aC S))
      (P * vectorDirichletFactor hM hR hme heM hD hG U q * P)
      (P * vectorDirichletFactorT hG hM hR hme heM hD U q * P) := by
  classical
  dsimp only
  intro hG' hPD hCube q
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · obtain ⟨hGT, hPC, hKG⟩ := hCube q hq
    exact vector_dirichlet_factors_adjoint hG hM hR hme heM hD U hU q hq hG' hPD hGT hPC hKG
  have hH (f : Forms) : HL (hWDir S hM hR hD q) f = 0 := by
    funext i x
    change (hWDir S hM hR hD q x : ℂ) • f i x = 0
    simp [hWDir, Domains.hpu, hq]
  have hV (f : Forms) : vectorDirichletFactor hM hR hme heM hD hG U q f = 0 := by
    simp only [vectorDirichletFactor, mul_apply_eq_comp, hH, map_zero]
  have hVt (f : Forms) : vectorDirichletFactorT hG hM hR hme heM hD U q f = 0 := by
    simp only [vectorDirichletFactorT, mul_apply_eq_comp, hH]
  intro f g
  simp only [mul_apply_eq_comp, hV, hVt, map_zero, LinearMap.zero_apply]

end WalkLocal
end CoreLean
