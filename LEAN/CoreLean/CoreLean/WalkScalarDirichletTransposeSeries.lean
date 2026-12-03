import CoreLean.WalkScalarDirichletTranspose
import CoreLean.WalkScalarDirichletTerms
import CoreLean.WalkDirichletConvergence

/-! Absolute convergence of the reversed scalar walk expansion. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds CompressedInverse
  ConcretePairing SequenceSymmetry
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Site (SequenceAverages.N0 S) → Mat
local notation "Op" => Form →L[ℂ] Form
local notation "clm" => LinearMap.toContinuousLinearMap
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 1900000 in
/-- Trace transposition as a continuous linear operation on the
finite-dimensional space of scalar operators. -/
noncomputable def scalar_trace_transpose (N n : ℕ) [NeZero n] :
    let F := Site n → Matrix (Fin N) (Fin N) ℂ
    (F →L[ℂ] F) →L[ℂ] (F →L[ℂ] F) := by
  intro F
  let E := F →L[ℂ] F
  let B : LinearMap.BilinForm ℂ F := P0
  let hB : B.Nondegenerate := P0_nondeg
  let t (F : E) := ConcretePairing.transpose B B hB F.toLinearMap
  let T : E →ₗ[ℂ] E :=
    { toFun := fun F => clm (t F)
      map_add' := by
        intro F G
        have h : t F + t G = t (F + G) := by
          apply transpose_unique B B hB
          intro v w
          simp only [LinearMap.add_apply, map_add, t, transpose_spec]
          change B v (F w) + B v (G w) = B v (F w + G w)
          exact (map_add (B v) _ _).symm
        exact (congrArg clm h).symm
      map_smul' := by
        intro c F
        have h : c • t F = t (c • F) := by
          apply transpose_unique B B hB
          intro v w
          simp only [LinearMap.smul_apply, map_smul, t, transpose_spec]
          change c • B v (F w) = B v (c • F w)
          exact (map_smul (B v) c (F w)).symm
        exact (congrArg clm h).symm }
  exact clm T

set_option maxHeartbeats 1600000 in
/-- Each signed reversed term is the transpose of the concrete forward term. -/
theorem scalar_trace_transpose_walk_term (V : Config N (SequenceAverages.N0 S)) (q : Cube) (l : List Cube) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q)
    let Δ := DeltaS S.toDomSeq V (Wf S V)
    scalar_trace_transpose N (SequenceAverages.N0 S) (clm (WalksG.walkTerm Δ H G q l)) =
      clm (scalarDirichletWalkTLinear hM hR hme heM hD V q l) := by
  intro H G Δ
  apply congrArg clm
  symm
  apply transpose_unique P0 P0 P0_nondeg
  intro f g
  rw [scalar_dirichlet_walkT_linear_apply]
  exact (pairForm0_symm _ _ _).trans
    ((scalar_dirichlet_walk_transpose_pairing hM hR hme heM hD V q l g f).symm.trans (pairForm0_symm _ _ _))

set_option maxHeartbeats 1550000 in
theorem scalar_trace_transpose_inverse (V : Config N (SequenceAverages.N0 S)) :
    let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq V (Wf S V)
    scalar_trace_transpose N (SequenceAverages.N0 S) (clm (cinv P Δ)) = clm (cinv P Δ) := by
  intro P Δ
  apply congrArg clm
  symm
  apply transpose_unique P0 P0 P0_nondeg
  intro f g
  by_cases h : IsUnit (ckern P Δ)
  · exact cinv_symm P0 (piD_idem _) (piD_symm _)
      (fun a b _ _ => DeltaS_symm S.toDomSeq V (Wf S V) a b) h f g
  · have hz (f : Form) : cinv P Δ f = 0 := by rw [cinv_apply, Ring.inverse_non_unit _ h]; simp
    change P0 (cinv P Δ f) g = P0 f (cinv P Δ g)
    rw [hz f, hz g]
    simp only [map_zero, LinearMap.zero_apply]

open Classical in
/-- The sum of the signed reversed walk levels is the scalar inverse. -/
def ScalarTransposeSeriesClaims (V : Config N (SequenceAverages.N0 S)) : Prop :=
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let Δ := DeltaS S.toDomSeq V (Wf S V)
  let term := fun n : ℕ => clm (∑ q : Cube, ∑ l : Fin n → Cube,
    if List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: List.ofFn l)
      then scalarDirichletWalkTLinear hM hR hme heM hD V q (List.ofFn l) else 0)
  HasSum term (clm (cinv P Δ)) ∧ ∀ p, SummableIn p term (clm (cinv P Δ))

open Classical in
set_option maxHeartbeats 2900000 in
/-- The reversed walks sum to the same retained scalar inverse and
their series converges absolutely in every operator seminorm. -/
theorem scalar_dirichlet_transpose_walk_hasSum (V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) :
    let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq V (Wf S V)
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q)
    let R := clm (P * WalksG.Rp Δ H G * P)
    ‖R‖ < 1 →
    cinv P Δ = WalksG.G0 H G * ((∑' n : ℕ, R ^ n : Op) : Module.End ℂ Form) →
    ScalarTransposeSeriesClaims hM hR hme heM hD V := by
  intro P Δ H G R hNormR hInv
  unfold ScalarTransposeSeriesClaims
  intro _ _ term
  let original := fun n : ℕ => clm (∑ q : Cube, ∑ l : Fin n → Cube,
    if List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: List.ofFn l)
      then WalksG.walkTerm Δ H G q (List.ofFn l) else 0)
  let T := scalar_trace_transpose N (SequenceAverages.N0 S)
  have hclm {ι : Type} (I : Finset ι) (F : ι → Module.End ℂ Form) :
      clm (∑ i ∈ I, F i) = ∑ i ∈ I, clm (F i) := by
    apply ContinuousLinearMap.ext
    intro x
    change (∑ i ∈ I, F i) x = (∑ i ∈ I, clm (F i)) x
    rw [LinearMap.sum_apply, ContinuousLinearMap.sum_apply]
    rfl
  have hMap (n : ℕ) : T (original n) = term n := by
    dsimp only [original, term, T]
    simp only [hclm, map_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · exact scalar_trace_transpose_walk_term hM hR hme heM hD V q (List.ofFn l)
    · simp
  obtain ⟨hSum, hNorm⟩ := scalar_dirichlet_walk_hasSum hM hR hme heM hD V hM₃ hNormR hInv
  have hHas : HasSum term (clm (cinv P Δ)) := by
    have hh := T.hasSum hSum
    change HasSum (fun n => T (original n)) (T (clm (cinv P Δ))) at hh
    have hi : T (clm (cinv P Δ)) = clm (cinv P Δ) := scalar_trace_transpose_inverse (ΩD := ΩD) V
    simpa only [hMap, hi] using hh
  have hAbs : Summable (fun n => ‖term n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hNorm.mul_left ‖T‖)
    intro n
    rw [← hMap]
    exact T.le_opNorm _
  exact ⟨hHas, summableIn_of_hasSum hHas hAbs⟩

end CoreLean.WalkLocal
