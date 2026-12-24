module

public import CoreLean.WalkScalarDirichletSupport
public import CoreLean.WalkScalarDirichletTransposeWalk

@[expose] public section

/-! Support of the cutoff scalar walk output on enlarged blocks. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds CompressedInverse

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

local notation "Fine" => Site (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

private theorem dir_cutoff_zero_off_enlarged_stencil
    (q : Cube) (y : Bp S) (hy : y.1 ∉ ptsQt hM hR (q := q))
    {x z : Fine} (hx : (Blocks.dinf x y.1 : ℝ) < aB S y) (hz : Blocks.dinf z x ≤ 1) :
    hWDir S hM hR hD q z = 0 := by
  by_contra hcut
  exact hy (Finset.mem_filter.2 ⟨y.2, x, hx, z, hz, dir_cutoff_ne_zero hM hR hD hcut⟩)

variable {N : ℕ} [NeZero N] {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

omit [NeZero N] in
/-- After the enlarged-block cutoff, a first output difference can only
receive terms whose first cube meets the cutoff stencil. -/
theorem scalar_dirichlet_walk_cutoff_Dd_zero
    (V : Config N (SequenceAverages.N0 S)) (q : Cube) (l : List Cube) (y : Bp S) (f : Form)
    (b : Bool) (κ : Fin 4) (ζ : Fine → ℝ)
    (hζ : ∀ x, aB S y ≤ (Blocks.dinf x y.1 : ℝ) → ζ x = 0)
    (hy : y.1 ∉ ptsQt hM hR (q := q)) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q)
    let Δ := DeltaS S.toDomSeq V (Wf S V)
    (fun x => (ζ x : ℂ) • Dd b V κ (WalksG.walkTerm Δ H G q l f) x) = 0 := by
  intro H G Δ
  rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD V]
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let E (r : Cube) := P * (WalksG.Kp Δ (H r) * G r * H r)
  let v := G q (H q (WalksG.applyE (fun r w => E r w) l f))
  funext x
  change (ζ x : ℂ) • Dd b V κ (H q v) x = 0
  by_cases hzx : ζ x = 0
  · rw [hzx, Complex.ofReal_zero, zero_smul]
  have hx : (Blocks.dinf x y.1 : ℝ) < aB S y := lt_of_not_ge fun h => hzx (hζ x h)
  have hval (z : Fine) (hz : Blocks.dinf z x ≤ 1) : H q v z = 0 := by
    change (hWDir S hM hR hD q z : ℂ) • v z = 0
    rw [dir_cutoff_zero_off_enlarged_stencil hM hR hD q y hy hx hz,
      Complex.ofReal_zero, zero_smul]
  have hdiff : Dd b V κ (H q v) x = 0 := by
    rw [Dd_congr_at b V κ (l' := 0)
      (hval x (by rw [dinf_self'' S]; omega)) (hval _ (dinf_sh_le b κ x))]
    exact congrFun (map_zero (DdL b V κ)) x
  rw [hdiff, smul_zero]

omit [NeZero N] in
/-- After the enlarged-block cutoff, a transposed term can only contribute
where the last cube of the original walk meets the cutoff stencil. -/
theorem scalar_dirichlet_transpose_cutoff_zero
    (V : Config N (SequenceAverages.N0 S)) (q : Cube) (l : List Cube) (y : Bp S) (f : Form)
    (ζ : Fine → ℝ) (hζ : ∀ x, aB S y ≤ (Blocks.dinf x y.1 : ℝ) → ζ x = 0)
    (hy : y.1 ∉ ptsQt hM hR (q := WalksG.lastCube q l)) :
    (fun x => (ζ x : ℂ) • scalarDirichletWalkT hM hR hme heM hD V q l f x) = 0 := by
  funext x
  change (ζ x : ℂ) • scalarDirichletWalkT hM hR hme heM hD V q l f x = 0
  by_cases hzx : ζ x = 0
  · rw [hzx, Complex.ofReal_zero, zero_smul]
  have hx : (Blocks.dinf x y.1 : ℝ) < aB S y := lt_of_not_ge fun h => hzx (hζ x h)
  have hcut := dir_cutoff_zero_off_enlarged_stencil hM hR hD (WalksG.lastCube q l) y hy hx
    (by rw [dinf_self'' S]; omega)
  rw [scalar_dirichlet_transpose_zero_of_output hM hR hme heM hD V q l f x (Or.inl hcut), smul_zero]

omit [NeZero N] in
/-- An inactive endpoint makes the forward walk vanish, including the
walk with no remainder factors. -/
theorem scalar_dirichlet_walk_zero_of_inactive_end
    (V : Config N (SequenceAverages.N0 S)) (q : Cube) (l : List Cube) (f : Form)
    (h : ¬ (toDomainsDirichlet S hM hR hD).InD q ∨
      ¬ (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l)) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q)
    let Δ := DeltaS S.toDomSeq V (Wf S V)
    WalksG.walkTerm Δ H G q l f = 0 := by
  intro H G Δ
  rcases h with hq | hLast
  · rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD V]
    let P : Op := piD (S.ef ⁻¹' ΩD)
    let E (r : Cube) := P * (WalksG.Kp Δ (H r) * G r * H r)
    change H q (G q (H q (WalksG.applyE (fun r v => E r v) l f))) = 0
    have hz : H q = 0 := inactive_scalar_cutoff hM hR hD q hq
    rw [hz, LinearMap.zero_apply]
  · apply walk_zero_of_last_cutoff hM hR hme heM hD V q l f
    rw [inactive_scalar_cutoff hM hR hD (WalksG.lastCube q l) hLast, LinearMap.zero_apply]

omit [NeZero N] in
/-- An inactive endpoint likewise makes the transposed walk vanish. -/
theorem scalar_dirichlet_transpose_zero_of_inactive_end
    (V : Config N (SequenceAverages.N0 S)) (q : Cube) (l : List Cube) (f : Form)
    (h : ¬ (toDomainsDirichlet S hM hR hD).InD q ∨
      ¬ (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l)) :
    scalarDirichletWalkT hM hR hme heM hD V q l f = 0 := by
  rcases h with hq | hLast
  · rw [← scalar_dirichlet_walkT_linear_apply, scalarDirichletWalkTLinear]
    simp [inactive_scalar_cutoff hM hR hD q hq]
  · funext x
    apply scalar_dirichlet_transpose_zero_of_output hM hR hme heM hD V
    left
    simp [hWDir, Domains.hpu, hLast]

end CoreLean.WalkLocal
