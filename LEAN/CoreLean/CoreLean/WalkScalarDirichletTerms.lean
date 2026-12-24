module

public import CoreLean.WalkScalarRemainderNorm
public import CoreLean.WalkNeighbourCount

@[expose] public section

/-! Individual scalar walk terms on the retained Dirichlet domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SmallFieldDecay SFBounds CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The active cubes are adjacent when their closed cubes meet. -/
def scalarDirichletAdjacent (q q' : Cube) : Prop :=
  (toDomainsDirichlet S hM hR hD).InD q ∧ (toDomainsDirichlet S hM hR hD).InD q' ∧
    ∃ z : Tor (ellT S.L S.mT),
      dist z (cubeC hM hR (q := q)) ≤ sM S q.1 ∧ dist z (cubeC hM hR (q := q')) ≤ sM S q'.1

open Classical in
/-- Retaining the domain can only reduce the number of adjacent cubes. -/
theorem card_scalar_dirichlet_adjacent_le (q : Cube) :
    (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤
      5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4 := by
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · refine (Finset.card_le_card ?_).trans
      (card_walk_cube_neighbours_le hM hR q (inD_of_inDdir S hM hR hD hq))
    intro q' hq'
    obtain ⟨_, _, hactive, z, hz, hz'⟩ := Finset.mem_filter.mp hq'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, inD_of_inDdir S hM hR hD hactive, ?_⟩
    exact (dist_triangle_left _ _ z).trans (add_le_add hz hz')
  · have hz : (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q' hq'
      exact hq (Finset.mem_filter.mp hq').2.1
    rw [hz, Finset.card_empty]
    exact Nat.zero_le _

-- Elaborating the local Green operator involves the dependent clipped sequence.
/-- Multiplying a scalar factor by the preceding cutoff gives zero
unless the two active walk cubes meet. -/
theorem scalar_dirichlet_factor_disjoint (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (q q' : Cube) (hdisj : ¬ scalarDirichletAdjacent hM hR hD q q') :
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H := hCDir (N := N) S hM hR hD
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q'))
      (scalarCubeOp hM hR hme heM hD U q')
    H q * (WalksG.Kp Δ (H q') * G * H q') = 0 := by
  classical
  dsimp only
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H := hCDir (N := N) S hM hR hD
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q'))
    (scalarCubeOp hM hR hme heM hD U q')
  change H q * (WalksG.Kp Δ (H q') * G * H q') = 0
  by_cases hq' : (toDomainsDirichlet S hM hR hD).InD q'
  swap
  · have hz : H q' = 0 := by
      apply LinearMap.ext
      intro f
      funext x
      change (hWDir S hM hR hD q' x : ℂ) • f x = 0
      have he : hWDir S hM hR hD q' x = 0 := by
        rw [hWDir, PartitionUnity.Domains.hpu, ite_eq_right hq']
      simp only [he, Complex.ofReal_zero, zero_smul]
    simp [hz, WalksG.Kp]
  apply LinearMap.ext
  intro f
  funext x
  change (hWDir S hM hR hD q x : ℂ) • ((WalksG.Kp Δ (H q') * G * H q') f x) = 0
  by_cases hx : hWDir S hM hR hD q x = 0
  · simp [hx]
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra hn
    exact hx (by simp [hWDir, PartitionUnity.Domains.hpu, hn])
  have hs : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1 := by
    have ht := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hx)
    linarith only [ht, sM_pos (S := S) q.1]
  have hOut : bc S.toDomSeq x ∉ ptsQ hM hR (q := q') := by
    intro hMem
    have ht := near_of_ptsQ hM hR (inD_of_inDdir S hM hR hD hq') hM₃ hMem (x := x) rfl
    exact hdisj ⟨hq, hq', S.ef x, hs, ht⟩
  have hz : (WalksG.Kp Δ (H q') * G * H q') f x = 0 :=
    dirichlet_scalar_commutator_vanish hM hR hD U q' (G (H q' f)) x hOut
  rw [hz, smul_zero]

omit [NeZero N] in
/-- The input of a cutoff local Green factor can be restricted to the
retained domain. -/
theorem scalar_cube_green_mul_cutoff_piD (U : Config N (SequenceAverages.N0 S)) (q : Cube) :
    let P : Module.End ℂ (Fine → Mat) := piD (S.ef ⁻¹' ΩD)
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    G * H * P = G * H := by
  classical
  dsimp only
  let P : Module.End ℂ (Fine → Mat) := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD q
  let C := scalarCubeDir hM hR hme heM hD q
  let G := cinv (piD C) (scalarCubeOp hM hR hme heM hD U q)
  have hSub := scalarCubeDir_subset hM hR hme heM hD q
  apply LinearMap.ext
  intro f
  change G (H (P f)) = G (H f)
  have hGi (g : Fine → Mat) : G (piD C g) = G g := cinv_P (piD_idem C) g
  have hEq : piD C (H (P f)) = piD C (H f) := by
    funext x
    by_cases hx : x ∈ C
    · simp only [piD_apply, ite_eq_left hx]
      change (hWDir S hM hR hD q x : ℂ) • (P f x) =
        (hWDir S hM hR hD q x : ℂ) • f x
      rw [show P f x = f x from (piD_apply _ _ _).trans (ite_eq_left (hSub hx))]
    · simp only [piD_apply, ite_eq_right hx]
  rw [← hGi (H (P f)), hEq, hGi]

open Classical in
-- The identity compares powers of endomorphisms carrying the local compressions.
/-- Each finite level of the retained scalar Neumann series is the sum
of its individual terms over chains of meeting cubes. -/
theorem scalar_dirichlet_walk_level (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (n : ℕ) :
    let Op := Module.End ℂ (Fine → Mat)
    let P : Op := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let R := P * WalksG.Rp Δ H G * P
    WalksG.G0 H G * R ^ n =
      ∑ q₀ : Cube, ∑ f : Fin n → Cube,
        if List.IsChain (scalarDirichletAdjacent hM hR hD) (q₀ :: List.ofFn f)
          then WalksG.walkTerm Δ H G q₀ (List.ofFn f) else 0 := by
  classical
  let Op := Module.End ℂ (Fine → Mat)
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let A := WalksG.G0 H G
  let B := WalksG.Rp Δ H G
  let R := P * B * P
  let meet := scalarDirichletAdjacent hM hR hD
  change A * R ^ n = ∑ q₀ : Cube, ∑ f : Fin n → Cube,
    if List.IsChain meet (q₀ :: List.ofFn f) then WalksG.walkTerm Δ H G q₀ (List.ofFn f) else 0
  have hGH (q : Cube) : G q * H q * P = G q * H q :=
    scalar_cube_green_mul_cutoff_piD hM hR hme heM hD U q
  have hA : A * P = A := by
    unfold A WalksG.G0
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    calc
      _ = H q * (G q * H q * P) := by noncomm_ring
      _ = _ := by rw [hGH, mul_assoc]
  have hB : B * P = B := by
    unfold B WalksG.Rp
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    calc
      _ = WalksG.Kp Δ (H q) * (G q * H q * P) := by noncomm_ring
      _ = _ := by rw [hGH, mul_assoc]
  have hAP (k : ℕ) : (A * B ^ k) * P = A * B ^ k := by
    cases k with
    | zero => simpa only [pow_zero, mul_one] using hA
    | succ k => rw [pow_succ, ← mul_assoc, mul_assoc (A * B ^ k) B P, hB]
  have hR' : R = P * B := by
    change P * B * P = P * B
    rw [mul_assoc, hB]
  have hPow : A * R ^ n = A * B ^ n := by
    induction n with
    | zero => simp
    | succ k hk =>
      calc
        A * R ^ (k + 1) = (A * R ^ k) * R := by rw [pow_succ, mul_assoc]
        _ = (A * B ^ k) * P * B := by rw [hk, hR']; noncomm_ring
        _ = A * B ^ (k + 1) := by rw [hAP, pow_succ, mul_assoc]
  rw [hPow, WalksG.G0_mul_pow Δ H G n]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
  split_ifs with hc
  · rfl
  · exact WalksG.walk_term_eq_zero Δ H G meet
      (scalar_dirichlet_factor_disjoint hM hR hme heM hD U hM₃) q (List.ofFn f) hc

/-- The Neumann series `A Σ_n Rⁿ` of an operator of norm less than one, on a general complete space. -/
private theorem neumann_hasSum_mul_left {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {R : X →L[ℂ] X} (hR : ‖R‖ < 1) (A : X →L[ℂ] X) :
    HasSum (fun n : ℕ => A * R ^ n) (A * ∑' n : ℕ, R ^ n) :=
  (summable_geometric_of_norm_lt_one hR).hasSum.mul_left A

open Classical in
-- The walk levels are transferred to continuous endomorphisms.
/-- Summing the finite walk levels gives the retained scalar inverse.
The series grouped by length is absolutely summable in operator norm. -/
theorem scalar_dirichlet_walk_hasSum (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) :
    let V := Fine → Mat
    let P : Module.End ℂ V := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let R := LinearMap.toContinuousLinearMap (P * WalksG.Rp Δ H G * P)
    let term := fun n : ℕ => LinearMap.toContinuousLinearMap
      (∑ q₀ : Cube, ∑ f : Fin n → Cube,
        if List.IsChain (scalarDirichletAdjacent hM hR hD) (q₀ :: List.ofFn f)
          then WalksG.walkTerm Δ H G q₀ (List.ofFn f) else 0)
    ‖R‖ < 1 →
    cinv P Δ = WalksG.G0 H G * ((∑' n : ℕ, R ^ n : V →L[ℂ] V) : Module.End ℂ V) →
    HasSum term (LinearMap.toContinuousLinearMap (cinv P Δ)) ∧
      Summable (fun n => ‖term n‖) := by
  classical
  let V := Fine → Mat
  let P : Module.End ℂ V := piD (S.ef ⁻¹' ΩD)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let R := P * WalksG.Rp Δ H G * P
  let Rc := LinearMap.toContinuousLinearMap R
  let A := LinearMap.toContinuousLinearMap (WalksG.G0 H G)
  let T (n : ℕ) := LinearMap.toContinuousLinearMap
    (∑ q₀ : Cube, ∑ f : Fin n → Cube,
      if List.IsChain (scalarDirichletAdjacent hM hR hD) (q₀ :: List.ofFn f)
        then WalksG.walkTerm Δ H G q₀ (List.ofFn f) else 0)
  change ‖Rc‖ < 1 → cinv P Δ = WalksG.G0 H G *
    ((∑' n : ℕ, Rc ^ n : V →L[ℂ] V) : Module.End ℂ V) →
    HasSum T (LinearMap.toContinuousLinearMap (cinv P Δ)) ∧ Summable (fun n => ‖T n‖)
  intro hNorm hInv
  have hMul (B C : Module.End ℂ V) : LinearMap.toContinuousLinearMap (B * C) =
      LinearMap.toContinuousLinearMap B * LinearMap.toContinuousLinearMap C := rfl
  have hPow (n : ℕ) : LinearMap.toContinuousLinearMap (R ^ n) = Rc ^ n := by
    induction n with
    | zero => rfl
    | succ n hn => rw [pow_succ, pow_succ, hMul, hn]
  have hEq (n : ℕ) : A * Rc ^ n = T n := by
    rw [← hPow, ← hMul]
    exact congrArg LinearMap.toContinuousLinearMap (scalar_dirichlet_walk_level hM hR hme heM hD U hM₃ n)
  constructor
  · have h : HasSum (fun n : ℕ => A * Rc ^ n) (A * ∑' n : ℕ, Rc ^ n) :=
      neumann_hasSum_mul_left (X := V) hNorm A
    have he : LinearMap.toContinuousLinearMap (cinv P Δ) = A * ∑' n : ℕ, Rc ^ n := by
      rw [hInv, hMul]
      rfl
    exact he.symm ▸ (h.congr_fun fun n => (hEq n).symm)
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((summable_geometric_of_lt_one (norm_nonneg Rc) hNorm).mul_left ‖A‖)
    intro n
    rw [← hEq n]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le Rc n) (norm_nonneg _))

open Classical in
/-- At most `48 N'^n` length-`n` scalar walks can contribute at a
given output block. -/
theorem card_scalar_dirichlet_walks_at_block_le (hM₃ : 3 ≤ S.mM) (y : Bp S) (n : ℕ) :
    Fintype.card (Σ q : {q : Cube // y ∈ ptsB hM hR q},
      {f : Fin n → Cube // List.IsChain (scalarDirichletAdjacent hM hR hD) (q.1 :: List.ofFn f)}) ≤
      48 * (5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4) ^ n := by
  classical
  let B := 5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4
  let Starts := {q : Cube // y ∈ ptsB hM hR q}
  have hStart : Fintype.card Starts ≤ 48 := by
    simpa only [Starts, Fintype.card_subtype] using card_ptsB_le hM hR hM₃ y
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _q : Starts, B ^ n := Finset.sum_le_sum fun q _ =>
      card_chains_from_le (scalarDirichletAdjacent hM hR hD)
        (card_scalar_dirichlet_adjacent_le hM hR hD) n q.1
    _ = Fintype.card Starts * B ^ n := by
      simp [Finset.sum_const]
    _ ≤ _ := Nat.mul_le_mul_right _ hStart

end CoreLean.WalkLocal
