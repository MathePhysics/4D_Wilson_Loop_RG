import CoreLean.WalkScalarDirichletTermBounds
import CoreLean.WalkScalarDirichletLocality

/-! # The block bound of a walk of `G'` from frames of the cubes of the walk only

BALABAN_CORE.tex, l. 9820–9826 (`lem:scalar-walk-expansion`): at a pair admissible for `𝔔_w` on `X(ω)` the
configuration is small on the cubes of the walk only, and the bounds of the walk term are those of its factors.

* `CubeFrame`: a configuration agreeing with `U` on the bonds of `□̃⁵` with the clipped scalar frames of all the
  cubes of the Dirichlet domain (`frame_of_smallCfg` with `clipped_scalar_frame_of_small_on` supplies one);
* `cube_factors_of_frame`: the two factors of a cube with a frame have at `U` the block bounds of
  `scalar_dirichlet_walk_block_factors` (they are those at the frame, `scalar_dirichlet_factor_local`);
* `walk_term_block_bound_loc`: `scalar_dirichlet_walk_term_block_bound` with frames of the cubes of the walk only (the
  factors of the other cubes are replaced by `0`, which does not change the walk). -/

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
/-- `applyE` reads its factors at the cubes of the list only. -/
lemma applyE_congr_mem {D V : Type*} (E F : D → V → V) (l : List D) (v : V)
    (h : ∀ q ∈ l, E q = F q) : WalksG.applyE E l v = WalksG.applyE F l v := by
  induction l with
  | nil => rfl
  | cons q l ih =>
      simp only [WalksG.applyE]
      rw [h q List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- **A frame of a cube** for the configuration `U`: a configuration agreeing with `U` on the bonds of `□̃⁵` with the
clipped scalar frames of all the cubes of the Dirichlet domain. -/
def CubeFrame (U : Config N (SequenceAverages.N0 S)) (α : ℝ) (q : Cube) : Prop :=
  ∃ V : Config N (SequenceAverages.N0 S),
    (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      U μ x = V μ x) ∧
    ∀ r (hr : (toDomainsDirichlet S hM hR hD).InD r),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hr) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD r) V α (dsf0 S))

/-- **The two factors of a cube with a frame** have the block bounds of `scalar_dirichlet_walk_block_factors` at `U`:
they are those at the frame (`scalar_dirichlet_factor_local`). -/
theorem cube_factors_of_frame (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B) (q : Cube) (hq : CubeFrame hM hR hme heM hD U α q) :
    let P : Module.End ℂ (Fine → Mat) := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let d := fun (y z : Bp S) => S.dF y.1 z.1
    let ρ := 7 / 8 * dsf0 S
    WalksG.FBound (nrmB S) d ρ (fun f => (H q * G q * H q) f) (ptsB hM hR q)
        (fun y => max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1)) ∧
      WalksG.FBound (nrmB S) d ρ (fun f => (P * (WalksG.Kp Δ (H q) * G q * H q)) f)
        (ptsB hM hR q) (fun _ => B / (S.L : ℝ) ^ S.mM) := by
  obtain ⟨V, hUV, hframe⟩ := hq
  obtain ⟨hK, hE⟩ := scalar_dirichlet_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hwide q hUV
  have h := scalar_dirichlet_walk_block_factors hM hR hme heM hD V hM₃ hC₁ hLip hC₂ hSecond hframe hB hCoef q
  dsimp only at hK hE h ⊢
  rw [hE, hK]
  exact h

/-- **The block bound of one walk at a configuration with frames of the cubes of the walk only**
(`scalar_dirichlet_walk_term_block_bound` with the frames of `q :: l` in place of those of all the cubes): the
factors of the other cubes are replaced by `0`, which does not change the walk. -/
theorem walk_term_block_bound_loc (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B)
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (q : Cube) (l : List Cube) (hfr : ∀ z ∈ q :: l, CubeFrame hM hR hme heM hD U α z)
    (f : Fine → Mat) (y : Bp S) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR (WalksG.lastCube q l),
      WalksG.IsLow (ptsB hM hR) (fun (w z : Bp S) => S.dF w.1 z.1) l y z (Dω z)) :
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    nrmB S (WalksG.walkTerm Δ H G q l f) y ≤
      (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1)) *
        ((B / (S.L : ℝ) ^ S.mM) * c) ^ l.length *
        ∑ z ∈ ptsB hM hR (WalksG.lastCube q l),
          Real.exp (-(7 / 8 * dsf0 S / 2 * Dω z)) * nrmB S f z := by
  classical
  let Op := Module.End ℂ (Fine → Mat)
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let F (r : Cube) : (Fine → Mat) → (Fine → Mat) :=
    if r ∈ q :: l then fun g => (H r * G r * H r) g else fun _ => 0
  let E (r : Cube) : (Fine → Mat) → (Fine → Mat) :=
    if r ∈ q :: l then fun g => (P * (WalksG.Kp Δ (H r) * G r * H r)) g else fun _ => 0
  let d (y z : Bp S) := S.dF y.1 z.1
  let ρ := 7 / 8 * dsf0 S
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let b := B / (S.L : ℝ) ^ S.mM
  let a (y : Bp S) := max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1)
  have hLr : (0 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos.le
  have ha (y : Bp S) : 0 ≤ a y := mul_nonneg (le_max_left _ _) (pow_nonneg hLr _)
  have hb : 0 ≤ b := div_nonneg hB (pow_nonneg hLr _)
  have hzero (X : Finset (Bp S)) (bb : Bp S → ℝ) (hbb : ∀ y, 0 ≤ bb y) :
      WalksG.FBound (nrmB S) d ρ (fun _ : Fine → Mat => (0 : Fine → Mat)) X bb := by
    intro μ y
    have h0 : nrmB S (0 : Fine → Mat) y = 0 :=
      le_antisymm (nrmB_le_of le_rfl fun x _ => by simp) (nrmB_nonneg _ _)
    refine ⟨fun _ => h0, fun _ => ?_⟩
    rw [h0]
    exact mul_nonneg (hbb y) (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  have hF (r : Cube) : WalksG.FBound (nrmB S) d ρ (F r) (ptsB hM hR r) a := by
    by_cases hr : r ∈ q :: l
    · simp only [F, if_pos hr]
      exact (cube_factors_of_frame hM hR hme heM hD U hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond hB hCoef r
        (hfr r hr)).1
    · simp only [F, if_neg hr]
      exact hzero _ _ ha
  have hE (r : Cube) : WalksG.FBound (nrmB S) d ρ (E r) (ptsB hM hR r) fun _ => b := by
    by_cases hr : r ∈ q :: l
    · simp only [E, if_pos hr]
      exact (cube_factors_of_frame hM hR hme heM hD U hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond hB hCoef r
        (hfr r hr)).2
    · simp only [E, if_neg hr]
      exact hzero _ _ fun _ => hb
  have hEq : WalksG.walkTerm Δ H G q l f = F q (WalksG.applyE E l f) := by
    rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U q l f]
    have hl : WalksG.applyE (fun r g => (P * (WalksG.Kp Δ (H r) * G r * H r)) g) l f = WalksG.applyE E l f :=
      applyE_congr_mem _ _ l f fun r hr => by simp only [E, if_pos (List.mem_cons_of_mem q hr)]
    change (H q * G q * H q) (WalksG.applyE (fun r g => (P * (WalksG.Kp Δ (H r) * G r * H r)) g) l f) = _
    rw [hl]
    simp only [F, if_pos (List.mem_cons_self : q ∈ q :: l)]
  have hρ : 0 < ρ := mul_pos (by norm_num) (dsf0_pos S)
  change nrmB S (WalksG.walkTerm Δ H G q l f) y ≤
    a y * (b * c) ^ l.length * ∑ z ∈ ptsB hM hR (WalksG.lastCube q l),
      Real.exp (-(ρ / 2 * Dω z)) * nrmB S f z
  rw [hEq]
  exact WalksG.walk_bound (pts := ptsB hM hR) (d := d) (δ := ρ)
    (fun _ _ => nrmB_nonneg _ _) (fun _ _ => S.dF_nonneg _ _) hρ
    F E ha hb hF hE (hsum_inst S hsum) q l f y Dω hDω

end CoreLean.WalkLocal
