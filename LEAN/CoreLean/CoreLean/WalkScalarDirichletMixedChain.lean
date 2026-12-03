import CoreLean.WalkScalarDirichletMixedEnd
import CoreLean.WalkScalarDirichletTermBounds
import CoreLean.WalkUnitsL2T
import CoreLean.WalkBBSingle
import CoreLean.WalksGL2
import CoreLean.WalkDDw

/-! The mixed (L^2) walk bound on the retained scalar lattice. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  CompressedInverse SFBounds

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

lemma norm_blkPart (y : Bp S) (f : Form) :
    Real.sqrt (∑ x, hs2 (blkPart S.toDomSeq y.1 f x)) = nrm2 S f y := by
  classical
  unfold nrm2
  refine congrArg Real.sqrt ?_
  have hs : (∑ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, hs2 (blkPart S.toDomSeq y.1 f x)) =
      ∑ x, hs2 (blkPart S.toDomSeq y.1 f x) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    rw [blkPart_supp S.toDomSeq y.2 f x hx, hs2_zero0]
  rw [← hs]
  exact Finset.sum_congr rfl fun x hx => congrArg hs2 (blkPart_mem S y f hx)

lemma apply_of_supported_blocks (A : Op) (f : Form) (I : Finset (Bp S))
    (hA : ∀ z ∉ I, A (blkPart S.toDomSeq z.1 f) = 0) :
    A f = ∑ z ∈ I, A (blkPart S.toDomSeq z.1 f) := by
  classical
  conv_lhs => rw [← sum_blkPart_Bp S f, map_sum]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => hA z hz)).symm

lemma block_l2_by_source (A : Op) (f : Form) (y : Bp S) (I : Finset (Bp S))
    (hA : ∀ z ∉ I, A (blkPart S.toDomSeq z.1 f) = 0) :
    nrm2 S (A f) y ≤ ∑ z ∈ I, nrm2 S (A (blkPart S.toDomSeq z.1 f)) y := by
  classical
  let B := Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1
  have hsum := apply_of_supported_blocks A f I hA
  unfold nrm2
  change Real.sqrt (∑ x ∈ B, hs2 (A f x)) ≤
    ∑ z ∈ I, Real.sqrt (∑ x ∈ B, hs2 (A (blkPart S.toDomSeq z.1 f) x))
  rw [← l2_ind, hsum, indF_sum]
  refine (l2_sum_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun z _ => congrArg Real.sqrt (l2_ind B (A (blkPart S.toDomSeq z.1 f)))

lemma cutoff_zero_off_stencil (q : Cube) (y : Bp S) (hy : y ∉ ptsB hM hR q)
    {x z : Fine} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1)
    (hz : Blocks.dinf z x ≤ 1) : hWDir S hM hR hD q z = 0 := by
  by_contra hcut
  have hbc := bc_of_mem_blk S.toDomSeq y.2 hx
  have hQ := bc_mem_ptsQ_of_near hM hR (q := q) ((Blocks.dinf_comm _ _).trans_le hz)
    (dir_cutoff_ne_zero hM hR hD hcut)
  rw [hbc] at hQ
  exact hy ((mem_ptsB hM hR).mpr hQ)

lemma cutoff_blkPart_zero (q : Cube) (y : Bp S) (hy : y ∉ ptsB hM hR q) (f : Form) :
    hCDir (N := N) S hM hR hD q (blkPart S.toDomSeq y.1 f) = 0 := by
  funext x
  change (hWDir S hM hR hD q x : ℂ) • blkPart S.toDomSeq y.1 f x = 0
  by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1
  · rw [cutoff_zero_off_stencil hM hR hD q y hy hx (by rw [dinf_self'' S]; omega)]
    simp
  · rw [blkPart_supp S.toDomSeq y.2 f x hx, smul_zero]

omit [NeZero N] in
lemma cutoff_Dd_zero (U : Config N (SequenceAverages.N0 S)) (b : Bool) (ν : Fin 4)
    (q : Cube) (y : Bp S) (hy : y ∉ ptsB hM hR q) {f : Form}
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → f x = 0) :
    hCDir (N := N) S hM hR hD q (Dd b U ν f) = 0 := by
  funext x
  change (hWDir S hM hR hD q x : ℂ) • Dd b U ν f x = 0
  by_cases hx : hWDir S hM hR hD q x = 0
  · simp [hx]
  have hnot₀ : x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := fun h =>
    hx (cutoff_zero_off_stencil hM hR hD q y hy h (by rw [dinf_self'' S]; omega))
  have hnot₁ : x + sh b ν ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := fun h =>
    hx (cutoff_zero_off_stencil hM hR hD q y hy h ((Blocks.dinf_comm _ _).trans_le (dinf_sh_le b ν x)))
  rw [Dd_congr_at b U ν (l' := 0) (w := x) (hf x hnot₀) (hf _ hnot₁)]
  cases b <;> simp [Dd, Dfw, Dbw, Ad]

omit [NeZero N] in
lemma derivative_cutoff_out (U : Config N (SequenceAverages.N0 S)) (b : Bool) (κ : Fin 4)
    (q : Cube) (y : Bp S) (hy : y ∉ ptsB hM hR q) (f : Form)
    {x : Fine} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    Dd b U κ (hCDir (N := N) S hM hR hD q f) x = 0 := by
  have h₀ := cutoff_zero_off_stencil hM hR hD q y hy hx (by rw [dinf_self'' S]; omega)
  have h₁ := cutoff_zero_off_stencil hM hR hD q y hy hx (dinf_sh_le b κ x)
  have hval (z : Fine) (hz : hWDir S hM hR hD q z = 0) :
      hCDir (N := N) S hM hR hD q f z = 0 := by
    change (hWDir S hM hR hD q z : ℂ) • f z = 0
    simp [hz]
  rw [Dd_congr_at b U κ (l' := 0) (w := x) (hval x h₀) (hval _ h₁)]
  cases b <;> simp [Dd, Dfw, Dbw, Ad]

omit [NeZero N] in
lemma inactive_scalar_cutoff (q : Cube)
    (hq : ¬ (toDomainsDirichlet S hM hR hD).InD q) :
    hCDir (N := N) S hM hR hD q = 0 := by
  apply LinearMap.ext
  intro f
  funext x
  change (hWDir S hM hR hD q x : ℂ) • f x = 0
  simp [hWDir, Domains.hpu, hq]

/-- The block (L^2) norm weighted by its spacing in fine lattice units. -/
noncomputable def scalarWalkBlockL2 (S : SeqDom) (f : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) : ℝ :=
  (S.L : ℝ) ^ S.toDomSeq.sc y.1 * nrm2 S f y

noncomputable def scalarWalkFirstL2Coeff (S : SeqDom) (N : ℕ) (δ C : ℝ) : ℝ :=
  (12 * S.L + (776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) *
    (Csc S N * Real.exp (2 * δ) * Real.exp (2 * δ))

set_option maxHeartbeats 4000000 in
/-- The differentiated first factor is a kernel from the spacing-weighted
source blocks to the ordinary output blocks. -/
theorem scalar_dirichlet_first_L2_blocks (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ a b, |prof a - prof b| ≤ C * |a - b|)
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (SFBox.cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (κ : Fin 4) (q : Cube) (f : Form) (y : Bp S) :
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    nrm2 S (Dd b U κ ((H * G * H) f)) y ≤
      scalarWalkFirstL2Coeff S N δ C * ∑ z ∈ ptsB hM hR q,
        Real.exp (-(δ * S.dF y.1 z.1)) * scalarWalkBlockL2 S f z := by
  classical
  dsimp only
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let A : Op := DdL b U κ * (H * G * H)
  let c := scalarWalkFirstL2Coeff S N δ C
  let I := ptsB hM hR q
  have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
  have hc : 0 ≤ c := by dsimp only [c, scalarWalkFirstL2Coeff]; positivity
  have hrhs : 0 ≤ c * ∑ z ∈ I, Real.exp (-(δ * S.dF y.1 z.1)) * scalarWalkBlockL2 S f z :=
    mul_nonneg hc (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg S.L) _) (nrm2_nonneg S f z)))
  change nrm2 S (A f) y ≤ _
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hA : A = 0 := by simp [A, hH]
    rw [hA]
    exact (nrm2_eq_zero S _ y (fun _ _ => rfl)).trans_le hrhs
  by_cases hy : y ∈ I
  swap
  · exact (nrm2_eq_zero S _ y fun x hx =>
      derivative_cutoff_out hM hR hD U b κ q y hy (G (H f)) hx).trans_le hrhs
  obtain ⟨F, hbond⟩ := hframe q hq
  have hA (z : Bp S) (hz : z ∉ I) : A (blkPart S.toDomSeq z.1 f) = 0 := by
    change DdL b U κ (H (G (H (blkPart S.toDomSeq z.1 f)))) = 0
    rw [cutoff_blkPart_zero hM hR hD q z hz f, map_zero, map_zero, map_zero]
  refine (block_l2_by_source A f y I hA).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  let g := indB S.toDomSeq y.1
  have hgs : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → g x = 0 := by
    intro x hx
    simp [g, indB, hx]
  have hgb : ∀ x, |g x| ≤ 1 := fun x => by simp only [g, indB]; split_ifs <;> simp
  have hb := scalar_dirichlet_walk_first_Dd_L2 hM hR hme heM hD U hM₃ hq hC hLip F hbond b κ
    ((mem_ptsB hM hR).mp hy) ((mem_ptsB hM hR).mp hz) g zero_le_one hgs hgb
    (blkPart_supp S.toDomSeq z.2 f)
  change Real.sqrt (∑ x, hs2 (hmul g (A (blkPart S.toDomSeq z.1 f)) x)) ≤ _ at hb
  rw [norm_blkPart z f] at hb
  refine le_of_eq_of_le ?_ (hb.trans_eq ?_)
  · exact (congrArg Real.sqrt (hmul_indB S.toDomSeq y.1 (A (blkPart S.toDomSeq z.1 f)))).symm
  · dsimp only [scalarWalkFirstL2Coeff, scalarWalkBlockL2]
    ring

noncomputable def scalarWalkInteriorL2Coeff (S : SeqDom) (N : ℕ) (δ C₁ C₂ : ℝ) : ℝ :=
  ((96 * (S.L : ℝ) ^ 2 * (776 * max C₁ 3 * S.L + 3) +
    4 * (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 4 +
    4 * N * (776 * max C₁ 3 * S.L + 3) * S.L) / (S.L : ℝ) ^ S.mM) *
    (2 * S.L * Csc S N * Real.exp (2 * δ))

private noncomputable def retainedBlockWeight (ΩD : Set (Tor (ellT S.L S.mT))) (y : Bp S) (x : Fine) : ℝ := by
  classical
  exact if x ∈ S.ef ⁻¹' ΩD then indB S.toDomSeq y.1 x else 0

private lemma retainedBlockWeight_properties (ΩD : Set (Tor (ellT S.L S.mT))) (y : Bp S) :
    (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → retainedBlockWeight ΩD y x = 0) ∧
    (∀ x, retainedBlockWeight ΩD y x ≠ 0 → S.ef x ∈ ΩD) ∧
    (∀ x, |retainedBlockWeight ΩD y x| ≤ 1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp [retainedBlockWeight, indB, hx]
  · intro x hx
    by_contra hr
    exact hx (ite_eq_right (show x ∉ S.ef ⁻¹' ΩD from hr))
  · intro x
    simp only [retainedBlockWeight, indB]
    split_ifs <;> simp

omit [NeZero N] in
private lemma norm_retainedBlockWeight (ΩD : Set (Tor (ellT S.L S.mT))) (y : Bp S) (f : Form)
    (hf : ∀ x, x ∉ S.ef ⁻¹' ΩD → f x = 0) :
    Real.sqrt (∑ x, hs2 (hmul (retainedBlockWeight ΩD y) f x)) = nrm2 S f y := by
  classical
  have hw : hmul (retainedBlockWeight ΩD y) f = hmul (indB S.toDomSeq y.1) f := by
    funext x
    by_cases hx : x ∈ S.ef ⁻¹' ΩD
    · have hgx : retainedBlockWeight ΩD y x = indB S.toDomSeq y.1 x := ite_eq_left hx
      change (retainedBlockWeight ΩD y x : ℂ) • f x = (indB S.toDomSeq y.1 x : ℂ) • f x
      rw [hgx]
    · simp [hmul, hf x hx]
  rw [hw, hmul_indB S.toDomSeq y.1 f]
  rfl

set_option maxHeartbeats 5500000 in
/-- The retained intermediate factor has an exponentially decaying
kernel on the spacing-weighted blocks. -/
theorem scalar_dirichlet_interior_L2_blocks (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ))
    (q : Cube) :
    let P : Op := piD (S.ef ⁻¹' ΩD)
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let E := P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * G * H)
    WalksG.FBound (scalarWalkBlockL2 S) (fun (y z : Bp S) => S.dF y.1 z.1) δ
      (fun f => E f) (ptsB hM hR q) (fun _ => scalarWalkInteriorL2Coeff S N δ C₁ C₂) := by
  classical
  dsimp only
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let A := WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H
  let E := P * (A * G * H)
  let c := scalarWalkInteriorL2Coeff S N δ C₁ C₂
  let I := ptsB hM hR q
  change WalksG.FBound (scalarWalkBlockL2 S) _ δ (fun f => E f) I (fun _ => c)
  intro f y
  let p := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  have hp : 0 ≤ p := pow_nonneg (Nat.cast_nonneg S.L) _
  constructor
  · intro hy
    change p * nrm2 S (E f) y = 0
    suffices hzero : nrm2 S (E f) y = 0 by rw [hzero, mul_zero]
    apply nrm2_eq_zero
    intro x hx
    have hbc := bc_of_mem_blk S.toDomSeq y.2 hx
    have hxq : bc S.toDomSeq x ∉ ptsQ hM hR (q := q) := by
      rw [hbc]
      exact fun h => hy ((mem_ptsB hM hR).mpr h)
    have he := dirichlet_scalar_commutator_vanish hM hR hD U q (G (H f)) x hxq
    change piD (S.ef ⁻¹' ΩD)
      (fun z => commE S.toDomSeq U (Wf S U) (hWDir S hM hR hD q) z (G (H f))) x = 0
    rw [piD_apply, he, ite_self]
  intro hy
  have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
  have hc : 0 ≤ c := by dsimp only [c, scalarWalkInteriorL2Coeff]; positivity
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hE : E = 0 := by simp [E, hH]
    change p * nrm2 S (E f) y ≤ _
    rw [hE, show nrm2 S ((0 : Op) f) y = 0 from nrm2_eq_zero S _ y (fun _ _ => rfl), mul_zero]
    exact mul_nonneg hc (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg S.L) _) (nrm2_nonneg S f z)))
  obtain ⟨F⟩ := hframe q hq
  have hA (z : Bp S) (hz : z ∉ I) : E (blkPart S.toDomSeq z.1 f) = 0 := by
    change P (A (G (H (blkPart S.toDomSeq z.1 f)))) = 0
    rw [cutoff_blkPart_zero hM hR hD q z hz f, map_zero, map_zero, map_zero]
  change p * nrm2 S (E f) y ≤ _
  refine (mul_le_mul_of_nonneg_left (block_l2_by_source E f y I hA) hp).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  let g := retainedBlockWeight ΩD y
  obtain ⟨hgs, hgR, hgb⟩ := retainedBlockWeight_properties ΩD y
  let v := blkPart S.toDomSeq z.1 f
  have hw := norm_retainedBlockWeight ΩD y (E v) (fun x hx => by
    change piD (S.ef ⁻¹' ΩD) ((A * G * H) v) x = 0
    rw [piD_apply, ite_eq_right hx])
  have hb := scalar_dirichlet_walk_interior_L2 hM hR hme heM hD U hM₃ hq hC₁ hLip hC₂ hSecond F
    ((mem_ptsB hM hR).mp hy) ((mem_ptsB hM hR).mp hz) g zero_le_one hgs hgR hgb
    (blkPart_supp S.toDomSeq z.2 f)
  change p * Real.sqrt (∑ x, hs2 (hmul g (E v) x)) ≤ _ at hb
  rw [hw, norm_blkPart z f] at hb
  refine hb.trans_eq ?_
  dsimp only [scalarWalkBlockL2, c, scalarWalkInteriorL2Coeff]
  ring

noncomputable def scalarWalkLastL2Coeff (S : SeqDom) (N : ℕ) (δ C₁ C₂ : ℝ) : ℝ :=
  Csc S N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) * KED S C₁ C₂ N

set_option maxHeartbeats 4300000 in
/-- The differentiated last factor maps a single source block
to the spacing-weighted output blocks. -/
theorem scalar_dirichlet_last_L2_block (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (SFBox.cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (ν : Fin 4) (q : Cube) (y y' : Bp S) (hy : y ∈ ptsB hM hR q)
    (f : Form) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 → f x = 0) :
    let P : Op := piD (S.ef ⁻¹' ΩD)
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let E := P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * G * H)
    scalarWalkBlockL2 S (E (Dd b U ν f)) y ≤ scalarWalkLastL2Coeff S N δ C₁ C₂ *
      Real.exp (-(δ * S.dF y'.1 y.1)) * Real.sqrt (∑ x, hs2 (f x)) := by
  classical
  dsimp only
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let A := WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H
  let E := P * (A * G * H)
  let c := scalarWalkLastL2Coeff S N δ C₁ C₂
  let p := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  have hp : 0 < p := pow_pos (by exact_mod_cast S.Lpos) _
  have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
  have hc : 0 ≤ c := by dsimp only [c, scalarWalkLastL2Coeff, KED, KFD2]; positivity
  have hzero : scalarWalkBlockL2 S (0 : Form) y = 0 := by
    unfold scalarWalkBlockL2
    have h : nrm2 S (0 : Form) y = 0 := nrm2_eq_zero S _ y (fun _ _ => rfl)
    rw [h, mul_zero]
  have hrhs : 0 ≤ c * Real.exp (-(δ * S.dF y'.1 y.1)) * Real.sqrt (∑ x, hs2 (f x)) :=
    mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  change scalarWalkBlockL2 S (E (Dd b U ν f)) y ≤ _
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hE : E (Dd b U ν f) = 0 := by simp [E, hH]
    rw [hE, hzero]
    exact hrhs
  by_cases hy' : y' ∈ ptsB hM hR q
  swap
  · have hE : E (Dd b U ν f) = 0 := by
      change P (A (G (H (Dd b U ν f)))) = 0
      rw [cutoff_Dd_zero hM hR hD U b ν q y' hy' hf, map_zero, map_zero, map_zero]
    rw [hE, hzero]
    exact hrhs
  obtain ⟨F, hbond⟩ := hframe q hq
  obtain ⟨hgs, hgR, hgb⟩ := retainedBlockWeight_properties ΩD y
  let v := E (Dd b U ν f)
  have hw := norm_retainedBlockWeight ΩD y v (fun x hx => by
    change piD (S.ef ⁻¹' ΩD) ((A * G * H) (Dd b U ν f)) x = 0
    rw [piD_apply, ite_eq_right hx])
  have hb := scalar_dirichlet_walk_end_Dd_L2 hM hR hme heM hD U hM₃ hq hC₁ hLip hC₂ hSecond
    F hbond b ν ((mem_ptsB hM hR).mp hy) ((mem_ptsB hM hR).mp hy')
    (retainedBlockWeight ΩD y) zero_le_one hgs hgR hgb hf
  simp only [one_mul] at hb
  change Real.sqrt (∑ x, hs2 (hmul (retainedBlockWeight ΩD y) v x)) ≤
    c * p⁻¹ * Real.exp (-(δ * S.dF y.1 y'.1)) * Real.sqrt (∑ x, hs2 (f x)) at hb
  rw [hw, S.dF_comm y.1 y'.1] at hb
  change p * nrm2 S v y ≤ _
  refine (mul_le_mul_of_nonneg_left hb hp.le).trans_eq ?_
  field_simp [hp.ne']
  ring

set_option maxHeartbeats 4400000 in
/-- A retained scalar walk of positive length obeys the mixed L²
estimate for both signs at either end. The decay uses the walk distance,
and each commutator contributes one factor of the inverse block size. -/
theorem scalar_dirichlet_walk_mixed_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ C₂ c b : ℝ} (hδ : 0 < δ) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (SFBox.cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hb : 0 ≤ b) (hbE : scalarWalkInteriorL2Coeff S N δ C₁ C₂ ≤ b)
    (hbL : scalarWalkLastL2Coeff S N δ C₁ C₂ ≤ b)
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(δ / 2 * S.dF x.1 z.1)) ≤ c)
    (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4)
    (q₀ qn : Cube) (l : List Cube) (y y' : Bp S)
    (f : Form) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 → f x = 0)
    (Dω : ℝ) (hDω : WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) (l ++ [qn]) y y' Dω) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    nrm2 S (Dd s U κ (WalksG.walkTerm Δ H G q₀ (l ++ [qn]) (Dd t U ν f))) y ≤
      scalarWalkFirstL2Coeff S N δ C₁ * (b * c) ^ (l.length + 1) *
        Real.exp (-(δ / 2 * Dω)) * Real.sqrt (∑ x, hs2 (f x)) := by
  classical
  dsimp only
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let F (q : Cube) := H q * G q * H q
  let E (q : Cube) := P * (WalksG.Kp Δ (H q) * G q * H q)
  let d (x z : Bp S) := S.dF x.1 z.1
  let μ := E qn (Dd t U ν f)
  let Φ (v : Form) := nrm2 S (Dd s U κ v) y
  let n := Real.sqrt (∑ x, hs2 (f x))
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hnn (u : Form) (z : Bp S) : 0 ≤ scalarWalkBlockL2 S u z :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg S.L) _) (nrm2_nonneg S u z)
  have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
  have hF₀ : 0 ≤ scalarWalkFirstL2Coeff S N δ C₁ := by
    unfold scalarWalkFirstL2Coeff
    positivity
  have hF (v : Form) : Φ (F q₀ v) ≤ scalarWalkFirstL2Coeff S N δ C₁ *
      ∑ z ∈ ptsB hM hR q₀, Real.exp (-(δ * d y z)) * scalarWalkBlockL2 S v z :=
    scalar_dirichlet_first_L2_blocks hM hR hme heM hD U hM₃ hC₁ hLip hframe s κ q₀ v y
  have hE (q : Cube) : WalksG.FBound (scalarWalkBlockL2 S) d δ
      (fun v => E q v) (ptsB hM hR q) (fun _ => b) := by
    intro v z
    have h := scalar_dirichlet_interior_L2_blocks hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
      (fun q hq => ⟨(hframe q hq).choose⟩) q v z
    refine ⟨h.1, fun hz => (h.2 hz).trans ?_⟩
    exact mul_le_mul_of_nonneg_right hbE
      (Finset.sum_nonneg fun w _ => mul_nonneg (Real.exp_pos _).le (hnn v w))
  have hμ (z : Bp S) (hz : z ∈ ptsB hM hR qn) :
      scalarWalkBlockL2 S μ z ≤ b * Real.exp (-(δ * d y' z)) * n := by
    have h := scalar_dirichlet_last_L2_block hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
      hframe t ν qn z y' hz f hf
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbL (Real.exp_pos _).le) hn)
  have hres := WalksG.walk_bound_phi_last1 (pts := ptsB hM hR) (d := d)
    hnn (fun x z => S.dF_nonneg _ _) (fun x => S.dF_self x.1)
    (fun x y z => S.dF_triangle x.1 y.1 z.1) (fun x z => S.dF_comm x.1 z.1)
    (ε := 0) le_rfl (show 0 < δ - 0 by simpa using hδ) Φ
    (fun q v => F q v) (fun q v => E q v) hF₀ hb q₀ y hF hE
    (fun x => by simpa only [sub_zero] using hsum x) l qn μ y' hb hn
    (fun z => (hE qn (Dd t U ν f) z).1)
    (fun z hz => by simpa only [zero_mul, Real.exp_zero, mul_one] using hμ z hz) Dω hDω
  change nrm2 S (Dd s U κ (WalksG.walkTerm Δ H G q₀ (l ++ [qn]) (Dd t U ν f))) y ≤ _
  rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U]
  change Φ (F q₀ (WalksG.applyE (fun q v => E q v) (l ++ [qn]) (Dd t U ν f))) ≤ _
  rw [WalksG.applyE_snoc]
  refine hres.trans_eq ?_
  rw [sub_zero, pow_succ]
  ring

noncomputable def scalarWalkSingleL2Coeff (S : SeqDom) (N : ℕ) (δ C : ℝ) : ℝ :=
  Csc S N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) * KDFD S C

set_option maxHeartbeats 2800000 in
/-- The length-zero mixed bound also holds when one of the prescribed
blocks misses the cutoff, in which case the term vanishes. -/
theorem scalar_dirichlet_walk_empty_mixed_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ a b, |prof a - prof b| ≤ C * |a - b|)
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (SFBox.cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4)
    (q : Cube) (y y' : Bp S) (f : Form)
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 → f x = 0) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    nrm2 S (Dd s U κ (WalksG.walkTerm Δ H G q [] (Dd t U ν f))) y ≤
      scalarWalkSingleL2Coeff S N δ C * Real.exp (-(δ * S.dF y.1 y'.1)) *
        Real.sqrt (∑ x, hs2 (f x)) := by
  classical
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let A : Op := DdL s U κ * (H * G * H)
  let c := scalarWalkSingleL2Coeff S N δ C
  let μ := Dd t U ν f
  have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
  have hc : 0 ≤ c := by dsimp only [c, scalarWalkSingleL2Coeff, KDFD, KFD2]; positivity
  have hrhs : 0 ≤ c * Real.exp (-(δ * S.dF y.1 y'.1)) * Real.sqrt (∑ x, hs2 (f x)) :=
    mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  have hzero : nrm2 S (0 : Form) y = 0 := nrm2_eq_zero S _ y (fun _ _ => rfl)
  simp only [WalksG.walkTerm, List.map_nil, List.prod_nil, mul_one]
  change nrm2 S (A μ) y ≤ _
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hA : A μ = 0 := by simp [A, hH]
    simpa only [hA, hzero] using hrhs
  by_cases hy : y ∈ ptsB hM hR q
  swap
  · have h := nrm2_eq_zero S (A μ) y (fun x hx =>
      derivative_cutoff_out hM hR hD U s κ q y hy (G (H μ)) hx)
    simpa only [h] using hrhs
  by_cases hy' : y' ∈ ptsB hM hR q
  swap
  · have hA : A μ = 0 := by
      change DdL s U κ (H (G (H (Dd t U ν f)))) = 0
      rw [cutoff_Dd_zero hM hR hD U t ν q y' hy' hf, map_zero, map_zero, map_zero]
    simpa only [hA, hzero] using hrhs
  obtain ⟨F, hbond⟩ := hframe q hq
  let g := indB S.toDomSeq y.1
  have hgs : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → g x = 0 := by
    intro x hx
    simp [g, indB, hx]
  have hgb : ∀ x, |g x| ≤ 1 := fun x => by simp only [g, indB]; split_ifs <;> simp
  have hb := scalar_dirichlet_walk_single_mixed_L2 hM hR hme heM hD U hM₃ hq hC hLip F hbond s κ t ν
    ((mem_ptsB hM hR).mp hy) ((mem_ptsB hM hR).mp hy') g zero_le_one hgs hgb hf
  simp only [one_mul] at hb
  change Real.sqrt (∑ x, hs2 (hmul g (A μ) x)) ≤ _ at hb
  change Real.sqrt (∑ x, hs2 (hmul (indB S.toDomSeq y.1) (A μ) x)) ≤ _ at hb
  rw [hmul_indB S.toDomSeq y.1 (A μ)] at hb
  exact hb

end CoreLean.WalkLocal
