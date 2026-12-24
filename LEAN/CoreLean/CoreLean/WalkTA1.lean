module

public import CoreLean.WalkScalarLocalSup
public import CoreLean.WalkScalarDirichletTransposeFactor
public import CoreLean.WalkUnitsL2FDD

@[expose] public section

/-! # The transposed factor of a cube with a frame

BALABAN_CORE.tex, l. 9826 (second statement of `lem:scalar-walk-expansion`). The transposed factor
`E'_□ = h_□G'_□K'(h_□)` is minus the transpose of the forward factor `E_□ = K'(h_□)G'_□h_□` for the trace pairing
(`transpose_factor_pairing`); it is therefore determined by the configuration on the bonds of `□̃⁵`, as the forward
factor is (`transpose_factor_local`), and at a configuration with a frame of the cube it has the block bound of
`scalar_dirichlet_transpose_factor_blocks` (`transpose_factor_of_frame`). -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SmallFieldDecay SFBounds CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The transposed factor is minus the transpose of the forward factor** for the trace pairing. -/
lemma transpose_factor_pairing (U : Config N (SequenceAverages.N0 S)) (r : Cube) (v w : Fine → Mat) :
    P0 v (scalarDirichletTransposeFactor hM hR hme heM hD U r w) =
      -P0 (((piD (S.ef ⁻¹' ΩD) : Module.End ℂ (Fine → Mat)) *
        (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD r) *
        cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r) *
        hCDir (N := N) S hM hR hD r)) v) w := by
  let H := hCDir (N := N) S hM hR hD r
  let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  have hH (a b : Fine → Mat) : P0 (H a) b = P0 a (H b) := P0_hmul S (hWDir S hM hR hD r) a b
  have hK (a b : Fine → Mat) : P0 (K a) b = P0 a (K b) := scalar_cube_green_symmetric hM hR hme heM hD U r a b
  have hΔ (a b : Fine → Mat) : P0 (Δ a) b = P0 a (Δ b) := DeltaS_symm S.toDomSeq U (Wf S U) a b
  have hKp (a b : Fine → Mat) : P0 a (WalksG.Kp Δ H b) = -P0 (WalksG.Kp Δ H a) b := by
    change P0 a (H (Δ b) - Δ (H b)) = -P0 (H (Δ a) - Δ (H a)) b
    rw [map_sub, map_sub, LinearMap.sub_apply, ← hH a, ← hΔ (H a), ← hΔ a, ← hH (Δ a)]
    ring
  change P0 v (H (K (WalksG.Kp Δ H (piD (S.ef ⁻¹' ΩD) w)))) =
    -P0 (piD (S.ef ⁻¹' ΩD) (WalksG.Kp Δ H (K (H v)))) w
  rw [← hH, ← hK, hKp]
  exact congrArg Neg.neg (piD_symm (S.ef ⁻¹' ΩD) _ w).symm

/-- **The transposed factor is local**: it is the same for configurations agreeing on the bonds of `□̃⁵`. -/
theorem transpose_factor_local (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube)
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = V μ x) :
    scalarDirichletTransposeFactor hM hR hme heM hD U q = scalarDirichletTransposeFactor hM hR hme heM hD V q := by
  have hE := (scalar_dirichlet_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hwide q hUV).2
  apply LinearMap.ext
  intro w
  apply sub_eq_zero.1
  refine P0_nondeg.2 _ fun v => ?_
  rw [map_sub, sub_eq_zero, transpose_factor_pairing hM hR hme heM hD U q v w,
    transpose_factor_pairing hM hR hme heM hD V q v w]
  exact congrArg (fun A : Module.End ℂ (Fine → Mat) => -P0 (A v) w) hE

/-- **The transposed factor of a cube with a frame** has at `U` the block bound of
`scalar_dirichlet_transpose_factor_blocks`: it is that at the frame. -/
theorem transpose_factor_of_frame (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (q : Cube) (hq : CubeFrame hM hR hme heM hD U α q) :
    WalksG.FBound (nrmB S) (fun (y z : Bp S) => S.dF y.1 z.1) (dsf0 S)
      (fun v => scalarDirichletTransposeFactor hM hR hme heM hD U q v) (ptsB hM hR q) (fun _ => B) := by
  obtain ⟨V, hUV, hframe⟩ := hq
  rw [transpose_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hwide q hUV]
  exact scalar_dirichlet_transpose_factor_blocks hM hR hme heM hD V hM₃ hC₁ hLip hC₂ hSecond hframe hB hCoef q

end CoreLean.WalkLocal
