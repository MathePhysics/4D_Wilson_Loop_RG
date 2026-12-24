module

public import CoreLean.WalkScalarDirichletUniformData
public import CoreLean.WalkScalarDirichletTermBounds

@[expose] public section

/-! The scalar finite walk levels, their counting, and the absolute walk sum. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

open Classical in
/-- The scalar first-remainder identity and the absolutely convergent
walk expansion, with the retained adjacency and overlap counts. -/
def ScalarWalkExpansionClaims (V : Config N (SequenceAverages.N0 S)) : Prop :=
  let P : Module.End ℂ (Fine → Mat) := piD (S.ef ⁻¹' ΩD)
  let Δ := DeltaS S.toDomSeq V (Wf S V)
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD V q)
  let R := P * WalksG.Rp Δ H G * P
  let N' := 5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4
  P * Δ * WalksG.G0 H G = P - P * WalksG.Rp Δ H G ∧
  (∀ q, (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤ N') ∧
  (∀ y : Bp S, (Finset.univ.filter fun q => y ∈ ptsB hM hR q).card ≤ 48) ∧
  (∀ q p : Cube, scalarDirichletAdjacent hM hR hD q p →
    (q.1 : ℕ) ≤ (p.1 : ℕ) + 1 ∧ (p.1 : ℕ) ≤ (q.1 : ℕ) + 1) ∧
  (∀ n : ℕ, WalksG.G0 H G * R ^ n = ∑ q : Cube, ∑ f : Fin n → Cube,
    if List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: List.ofFn f)
      then WalksG.walkTerm Δ H G q (List.ofFn f) else 0) ∧
  (∀ (f : Fine → Mat) (x : Fine),
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    Summable (fun n : ℕ =>
      ∑ w : (Σ q : {q : Cube // y ∈ ptsB hM hR q},
        {l : Fin n → Cube // List.IsChain (scalarDirichletAdjacent hM hR hD) (q.1 :: List.ofFn l)}),
        ‖WalksG.walkTerm Δ H G w.1.1 (List.ofFn w.2.1) f x‖))
/-- Derive the scalar walk expansion and its absolute summability from
the scalar frames and the common size and step inequalities. -/
theorem scalar_dirichlet_walk_expansion (V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ C_w : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b,
      |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hC_w : 0 < C_w) (hData : RetainedScalarWalkData S hM hR hme heM hD V α)
    (hStep : Cw S N (dsf0 S) α C₁ C₂ * S.toContSeq.c1 (7 / 16) (dsf0 S) ≤ C_w)
    (hSize : 2 * (5 ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * C_w ≤ (S.L : ℝ) ^ S.mM) :
    ScalarWalkExpansionClaims hM hR hme heM hD V := by
  classical
  unfold ScalarWalkExpansionClaims
  intro P Δ H G R N'
  let M := (S.L : ℝ) ^ S.mM
  let c := S.toContSeq.c1 (7 / 16) (dsf0 S)
  let B := C_w / c
  have hδ := dsf0_pos S
  have hL : (0 : ℝ) < S.toContSeq.L := by change (0 : ℝ) < S.L; exact_mod_cast S.Lpos
  have hc : 0 < c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hM₀ : 0 < M := pow_pos hL _
  have hB : 0 ≤ B := div_nonneg hC_w.le hc.le
  have hCoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B := (le_div_iff₀ hc).2 hStep
  have hSize' : (N' : ℝ) * (B / M * c) < 1 := by
    have hbc : B / M * c = C_w / M := by dsimp only [B]; field_simp [hc.ne', hM₀.ne']
    rw [hbc, ← mul_div_assoc]
    refine ((div_le_iff₀ hM₀).2 ?_).trans_lt (show (1 / 2 : ℝ) < 1 by norm_num)
    dsimp only [N']
    push_cast
    linarith only [hSize]
  refine ⟨scalar_first_remainder_cubes hM hR hme heM hD V (fun q hq => (hData.cubes q hq).2.1),
    card_scalar_dirichlet_adjacent_le hM hR hD, card_ptsB_le hM hR hM₃, ?_,
    scalar_dirichlet_walk_level hM hR hme heM hD V hM₃, ?_⟩
  · intro q p h
    obtain ⟨hq, hp, x, hx, hx'⟩ := h
    exact walk_cube_scales_of_near hM hR (inD_of_inDdir S hM hR hD hq)
      (inD_of_inDdir S hM hR hD hp) ((dist_triangle_left _ _ x).trans (add_le_add hx hx'))
  · exact scalar_dirichlet_walks_summable_at_site hM hR hme heM hD V hM₃ hC₁ hLip hC₂ hSecond
      (fun q hq => ⟨((hData.cubes q hq).2.2).choose⟩) hB hCoef
      ((r1_716_le S hδ).trans hData.summation_size) hSize'

end CoreLean.WalkLocal
