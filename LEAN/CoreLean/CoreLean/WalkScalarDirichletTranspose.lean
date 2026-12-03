import CoreLean.WalkScalarDirichletLocality
import CoreLean.WalkUnitsL2TT
import CoreLean.WalksGT

/-! The scalar Dirichlet walk transposed for the bilinear trace pairing. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Site (SequenceAverages.N0 S) → Mat
local notation "clm" => LinearMap.toContinuousLinearMap
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- The reversed scalar walk in the original configuration and cutoff geometry. -/
noncomputable def scalarDirichletWalkT (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) : Form → Form :=
  let H := hCDir (N := N) S hM hR hD
  let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
    (scalarCubeOp hM hR hme heM hD U r)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  WalksG.walkTermT (clm Δ) (fun r => clm (H r)) (fun r => clm (G r)) q l

/-- A reversed commutator factor restricted on its input to retained sites. -/
noncomputable def scalarDirichletTransposeFactor (U : Config N (SequenceAverages.N0 S))
    (q : Cube) : Module.End ℂ Form :=
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  H * G * WalksG.Kp Δ H * piD (S.ef ⁻¹' ΩD)

private theorem applyE_compress_eq {Q V : Type*} (P : V → V) (E E' : Q → V → V) (v : V)
    (hv : P v = v) (hfix : ∀ r w, P (E r w) = E r w)
    (heq : ∀ r w, P w = w → E' r w = E r w) (l : List Q) :
    P (WalksG.applyE E l v) = WalksG.applyE E l v ∧
      WalksG.applyE E' l v = WalksG.applyE E l v := by
  induction l with
  | nil => exact ⟨hv, rfl⟩
  | cons r rest ih =>
    exact ⟨hfix r _, by simp only [WalksG.applyE, ih.2, heq _ _ ih.1]⟩

omit [NeZero N] in
set_option maxHeartbeats 1650000 in
-- The local inverse returns a form supported on the retained domain.
/-- The reversed walk can compress each intermediate input to the physical
Dirichlet domain without changing the term. -/
theorem scalar_dirichlet_walk_transpose_apply_with_compression (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (f : Form) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
      (scalarCubeOp hM hR hme heM hD U r)
    scalarDirichletWalkT hM hR hme heM hD U q l f =
      ((-1 : ℂ) ^ l.length) • WalksG.applyE
        (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) l.reverse ((H q * G q * H q) f) := by
  intro H G
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let E (r : Cube) (w : Form) := H r (G r (WalksG.Kp Δ (H r) w))
  let E' (r : Cube) (w : Form) := scalarDirichletTransposeFactor hM hR hme heM hD U r w
  have hFix (r : Cube) (w : Form) : P (H r (G r w)) = H r (G r w) := by
    funext x
    by_cases hx : x ∈ S.ef ⁻¹' ΩD
    · exact (piD_apply _ _ _).trans (ite_eq_left hx)
    · rw [show P (H r (G r w)) x = 0 from (piD_apply _ _ _).trans (ite_eq_right hx)]
      have hD' : x ∉ scalarCubeDir (S := S) hM hR hme heM hD r :=
        fun h => hx (scalarCubeDir_subset hM hR hme heM hD r h)
      have hzero : G r w x = 0 := by
        let D := scalarCubeDir (S := S) hM hR hme heM hD r
        change piD D (Ring.inverse (ckern (piD D) (scalarCubeOp hM hR hme heM hD U r)) w) x = 0
        rw [piD_apply, ite_eq_right hD']
      change 0 = (hWDir S hM hR hD r x : ℂ) • G r w x
      rw [hzero, smul_zero]
  let v := (H q * G q * H q) f
  have hv : P v = v := hFix q (H q f)
  have heq (r : Cube) (w : Form) (hw : P w = w) : E' r w = E r w := by
    change H r (G r (WalksG.Kp Δ (H r) (P w))) = _
    rw [hw]
  have hE (r : Cube) (w : Form) : P (E r w) = E r w := hFix r (WalksG.Kp Δ (H r) w)
  have hTail := applyE_compress_eq (fun w : Form => P w) E E' v hv hE heq l.reverse
  change ((-1 : ℂ) ^ l.length) • WalksG.applyE E l.reverse v =
    ((-1 : ℂ) ^ l.length) • WalksG.applyE E' l.reverse v
  exact congrArg (fun w : Form => ((-1 : ℂ) ^ l.length) • w) hTail.2.symm

/-- The reversed walk as a linear operator. -/
noncomputable def scalarDirichletWalkTLinear (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) : Module.End ℂ Form :=
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  ((-1 : ℂ) ^ l.length) •
    ((l.reverse.map (scalarDirichletTransposeFactor hM hR hme heM hD U)).prod * (H * G * H))

private theorem applyE_linear_prod {Q V : Type*} [AddCommGroup V] [Module ℂ V]
    (E : Q → Module.End ℂ V) (l : List Q) (v : V) :
    WalksG.applyE (fun q w => E q w) l v = (l.map E).prod v := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [WalksG.applyE, ih, List.map_cons, List.prod_cons]; rfl

omit [NeZero N] in
theorem scalar_dirichlet_walkT_linear_apply (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (f : Form) :
    scalarDirichletWalkTLinear hM hR hme heM hD U q l f = scalarDirichletWalkT hM hR hme heM hD U q l f := by
  rw [scalar_dirichlet_walk_transpose_apply_with_compression hM hR hme heM hD U,
    applyE_linear_prod]
  rfl

omit [NeZero N] in
theorem scalar_cube_green_symmetric (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (v w : Form) :
    let P : Module.End ℂ Form := piD (scalarCubeDir (S := S) hM hR hme heM hD q)
    let Δ := scalarCubeOp hM hR hme heM hD U q
    P0 (cinv P Δ v) w = P0 v (cinv P Δ w) := by
  classical
  intro P Δ
  by_cases h : IsUnit (ckern P Δ)
  · refine cinv_symm P0 (piD_idem _) (piD_symm _) (fun a b _ _ => ?_) h v w
    change P0 (scalarCubeOp hM hR hme heM hD U q a) b =
      P0 a (scalarCubeOp hM hR hme heM hD U q b)
    unfold scalarCubeOp
    split
    · exact DeltaS_symm _ U _ a b
    · rfl
  · have hz (f : Form) : cinv P Δ f = 0 := by rw [cinv_apply, Ring.inverse_non_unit _ h]; simp
    rw [hz v, hz w]
    simp only [map_zero, LinearMap.zero_apply]

omit [NeZero N] in
set_option maxHeartbeats 850000 in
/-- The transpose of a concrete scalar walk is the reversed product with a sign
for each commutator. The pairing is the bilinear matrix trace pairing. -/
theorem scalar_dirichlet_walk_transpose_pairing (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (v w : Form) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
      (scalarCubeOp hM hR hme heM hD U r)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    P0 (WalksG.walkTerm Δ H G q l v) w =
      P0 v (scalarDirichletWalkT hM hR hme heM hD U q l w) := by
  intro H G Δ
  let Hc (r : Cube) := clm (H r)
  let Gc (r : Cube) := clm (G r)
  let Δc := clm Δ
  have hE (r : Cube) (f : Form) :
      WalksG.Efac Δc Hc Gc r f = (WalksG.Kp Δ (H r) * G r * H r) f := rfl
  have hTail (tail : List Cube) :
      WalksG.applyE (WalksG.Efac Δc Hc Gc) tail v =
        (tail.map (fun r => WalksG.Kp Δ (H r) * G r * H r)).prod v := by
    induction tail with
    | nil => rfl
    | cons r rest ih =>
      rw [WalksG.applyE, hE, ih, List.map_cons, List.prod_cons]
      rfl
  have hEq : WalksG.walkTerm Δc Hc Gc q l v = WalksG.walkTerm Δ H G q l v := by
    rw [WalksG.walkTerm_apply, hTail]
    rfl
  have hΔ (f g : Form) : P0 (Δc f) g = P0 f (Δc g) :=
    DeltaS_symm S.toDomSeq U (Wf S U) f g
  have hH (r : Cube) (f g : Form) : P0 (Hc r f) g = P0 f (Hc r g) :=
    P0_hmul S (hWDir S hM hR hD r) f g
  have hG (r : Cube) (f g : Form) : P0 (Gc r f) g = P0 f (Gc r g) :=
    scalar_cube_green_symmetric hM hR hme heM hD U r f g
  exact (congrArg (fun f : Form => P0 f w) hEq.symm).trans
    (WalksG.B_walkTerm (Δ := Δc) (h := Hc) (G := Gc) P0 hΔ hH hG q l v w)

omit [NeZero N] in
private theorem eq_zero_on_of_pairing (B : Set Fine) (w : Form)
    (h : ∀ v : Form, P0 (piD B v) w = 0) {x : Fine} (hx : x ∈ B) : w x = 0 := by
  have he : piD B w = 0 := P0_nondeg.2 _ fun v => (piD_symm B v w).symm.trans (h v)
  have hx₀ := congrFun he x
  rwa [piD_apply, ite_eq_left hx] at hx₀

set_option maxHeartbeats 1600000 in
-- Testing at the output site exchanges the support condition with the forward source.
/-- The scalar transpose and its first differences are supported on blocks
centred in the last cube of the original walk. -/
theorem scalar_dirichlet_walk_transpose_output_support (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (q : Cube) (l : List Cube) (y : Bp S) (w : Form)
    (hy : sM S (WalksG.lastCube q l).1 <
      dist (S.ef y.1) (cubeC hM hR (q := WalksG.lastCube q l)))
    {x : Fine} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    let v := scalarDirichletWalkT hM hR hme heM hD U q l w
    v x = 0 ∧ ∀ b κ, Dd b U κ v x = 0 := by
  intro v
  let B : Set Fine := {x}
  have hB : x ∈ B := Set.mem_singleton x
  have hsupp (f : Form) (z : Fine) (hz : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf z y.1 : ℝ)) :
      piD B f z = 0 := by
    refine (piD_apply B f z).trans (ite_eq_right ?_)
    intro h
    have hz' : z = x := h
    rw [hz'] at hz
    exact (not_lt_of_ge hz) (dinf_lt_of_blk S hx)
  have hTest (f : Form) := scalar_dirichlet_walk_source_support hM hR hme heM hD U hM₃ q l y
    (piD B f) (hsupp f) hy
  refine ⟨eq_zero_on_of_pairing B v (fun f => ?_) hB, fun b κ =>
    eq_zero_on_of_pairing B (Dd b U κ v) (fun f => ?_) hB⟩
  · rw [← scalar_dirichlet_walk_transpose_pairing hM hR hme heM hD U q l (piD B f) w,
      (hTest f).1, map_zero, LinearMap.zero_apply]
  · rw [P0_Dd S U b κ, ← scalar_dirichlet_walk_transpose_pairing hM hR hme heM hD U q l
      (Dd (!b) U κ (piD B f)) w, (hTest f).2 (!b) κ, map_zero, LinearMap.zero_apply]

set_option maxHeartbeats 1600000 in
-- The input cutoff of the transpose is the output cutoff of the forward product.
/-- The transpose only sees enlarged input blocks centred in the first
cube of the original walk, also when the source carries a signed difference. -/
theorem scalar_dirichlet_walk_transpose_source_support (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (q : Cube) (l : List Cube) (y : Bp S) (f : Form)
    (hf : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf z y.1 : ℝ) → f z = 0)
    (hy : sM S q.1 < dist (S.ef y.1) (cubeC hM hR (q := q))) :
    scalarDirichletWalkT hM hR hme heM hD U q l f = 0 ∧
      ∀ b κ, scalarDirichletWalkT hM hR hme heM hD U q l (Dd b U κ f) = 0 := by
  classical
  let H := hCDir (N := N) S hM hR hD
  let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
    (scalarCubeOp hM hR hme heM hD U r)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let Tail := (l.map fun r => WalksG.Kp Δ (H r) * G r * H r).prod
  have hyq : y.1 ∉ ptsQt hM hR (q := q) := fun h =>
    (not_le_of_gt hy) (ptsQt_mem_walk_cube hM hR hM₃ q h)
  have hkill (g : Form) (hg : H q g = 0) : scalarDirichletWalkT hM hR hme heM hD U q l g = 0 := by
    apply P0_nondeg.2
    intro v
    rw [← scalar_dirichlet_walk_transpose_pairing hM hR hme heM hD U q l v g]
    change P0 (H q (G q (H q (Tail v)))) g = 0
    change P0 (hmul (hWDir S hM hR hD q) (G q (H q (Tail v)))) g = 0
    rw [P0_hmul S]
    change P0 (G q (H q (Tail v))) (H q g) = 0
    rw [hg, map_zero]
  refine ⟨hkill f ?_, fun b κ => hkill _
    (scalar_dirichlet_cutoff_source_Dd_zero hM hR hD U y.2 hyq hf b κ)⟩
  funext x
  change (hWDir S hM hR hD q x : ℂ) • f x = 0
  by_cases hx : hWDir S hM hR hD q x = 0
  · simp [hx]
  have hd : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf x y.1 : ℝ) := le_of_not_gt fun he =>
    hyq (Finset.mem_filter.2 ⟨y.2, x, he, x, by rw [dinf_self'' S]; omega,
      dir_cutoff_ne_zero hM hR hD hx⟩)
  rw [hf x hd, smul_zero]

set_option maxHeartbeats 1200000 in
-- Equality of the forward operators gives equality of the transposes by trace pairing.
/-- The transpose has the same configuration locality as the forward walk. -/
theorem scalar_dirichlet_walk_transpose_local_on_cubes (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube) (l : List Cube)
    (hUV : ∀ z ∈ q :: l, ∀ μ x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
      x + unit _ μ ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → U μ x = V μ x) :
    scalarDirichletWalkT hM hR hme heM hD U q l = scalarDirichletWalkT hM hR hme heM hD V q l := by
  funext w
  apply sub_eq_zero.1
  refine P0_nondeg.2 _ fun v => ?_
  rw [map_sub, sub_eq_zero, ← scalar_dirichlet_walk_transpose_pairing hM hR hme heM hD U q l v w,
    ← scalar_dirichlet_walk_transpose_pairing hM hR hme heM hD V q l v w]
  exact congrArg (fun A : Module.End ℂ Form => P0 (A v) w)
    (scalar_dirichlet_walk_local_on_cubes hM hR hme heM hD U V hM₃ hm he hR₀ hwide q l hUV)

omit [NeZero N] in
set_option maxHeartbeats 950000 in
-- Test with the conjugate transpose restricted to the output block.
/-- The trace-pairing characterization needed to transfer a scalar block L²
bound to the transpose. -/
theorem scalar_block_l2_le_of_pairing (y : Bp S) (w : Form) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Form, (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → v x = 0) →
      ‖P0 v w‖ ≤ C * nrm2 S v y) : nrm2 S w y ≤ C := by
  classical
  let B := Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1
  let φ (x : Fine) : Mat := if x ∈ B then Matrix.conjTranspose (w x) else 0
  have hφ (x : Fine) (hx : x ∉ B) : φ x = 0 := ite_eq_right hx
  have hRe : nrm2 S w y ^ 2 = (P0 φ w).re := by
    unfold nrm2
    change Real.sqrt (∑ x ∈ B, hs2 (w x)) ^ 2 = _
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => hs2_nonneg _), P0_apply', Complex.re_sum]
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => by rw [hφ x hx]; simp [ntr])]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [φ, ite_eq_left hx, hs2]
  have hNorm : nrm2 S φ y = nrm2 S w y := by
    unfold nrm2
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun x hx => ?_)
    rw [show φ x = Matrix.conjTranspose (w x) from ite_eq_left hx]
    exact hs2_conjTranspose _
  have hq : nrm2 S w y ^ 2 ≤ C * nrm2 S w y := by
    rw [hRe, ← hNorm]
    exact (Complex.re_le_norm _).trans (h φ hφ)
  by_contra hn
  have hn' : C < nrm2 S w y := lt_of_not_ge hn
  have hlt := mul_lt_mul_of_pos_right hn' (hC.trans_lt hn')
  nlinarith only [hq, hlt]

set_option maxHeartbeats 1650000 in
-- The pairing moves the source operator to the output before applying the forward estimate.
/-- A forward scalar block L² bound transfers to the source of the reversed
walk. The source operators include a signed difference or a product of two. -/
theorem scalar_dirichlet_walk_transpose_source_L2_of_forward (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (y z : Bp S) {C : ℝ} (hC : 0 ≤ C)
    (A At : Form → Form) (hAdj : ∀ v w : Form, P0 v (A w) = P0 (At v) w)
    (f : Form) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f x = 0) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
      (scalarCubeOp hM hR hme heM hD U r)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    (∀ v : Form, (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → v x = 0) →
      nrm2 S (At (WalksG.walkTerm Δ H G q l v)) z ≤ C * nrm2 S v y) →
    nrm2 S (scalarDirichletWalkT hM hR hme heM hD U q l (A f)) y ≤ C * nrm2 S f z := by
  classical
  intro H G Δ hF
  have hf₀ (p : Bp S) (hp : p ≠ z) : nrm2 S f p = 0 := by
    apply nrm2_eq_zero
    intro x hx
    refine hf x fun hx' => hp (Subtype.ext ?_)
    exact (bc_of_mem_blk S.toDomSeq p.2 hx).symm.trans (bc_of_mem_blk S.toDomSeq z.2 hx')
  apply scalar_block_l2_le_of_pairing y _ (mul_nonneg hC (nrm2_nonneg S f z))
  intro v hv
  rw [← scalar_dirichlet_walk_transpose_pairing hM hR hme heM hD U q l v (A f), hAdj]
  refine (P0_block_le S _ _).trans ?_
  change (∑ p : Bp S, nrm2 S (At (WalksG.walkTerm Δ H G q l v)) p * nrm2 S f p) ≤ _
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) (fun p _ hp => by rw [hf₀ p hp, mul_zero])]
  exact (mul_le_mul_of_nonneg_right (hF v hv) (nrm2_nonneg S f z)).trans_eq (by ring)

set_option maxHeartbeats 1150000 in
-- Changing the sign and reversing the order is the trace adjoint of two differences.
/-- The two source-only L² transfer rules for a transposed walk. -/
theorem scalar_dirichlet_walk_transpose_signed_source_L2 (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (y z : Bp S) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    (f : Form) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f x = 0) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
      (scalarCubeOp hM hR hme heM hD U r)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let W := WalksG.walkTerm Δ H G q l
    (∀ v : Form, (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → v x = 0) →
      nrm2 S (Dd (!b) U κ (W v)) z ≤ C₁ * nrm2 S v y) →
    (∀ v : Form, (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → v x = 0) →
      nrm2 S (Dd (!b') U ν (Dd (!b) U κ (W v))) z ≤ C₂ * nrm2 S v y) →
    nrm2 S (scalarDirichletWalkT hM hR hme heM hD U q l (Dd b U κ f)) y ≤ C₁ * nrm2 S f z ∧
      nrm2 S (scalarDirichletWalkT hM hR hme heM hD U q l (Dd b U κ (Dd b' U ν f))) y ≤ C₂ * nrm2 S f z := by
  intro H G Δ W h₁ h₂
  refine ⟨scalar_dirichlet_walk_transpose_source_L2_of_forward hM hR hme heM hD U q l y z hC₁
    (Dd b U κ) (Dd (!b) U κ) (P0_Dd S U b κ) f hf h₁, ?_⟩
  exact scalar_dirichlet_walk_transpose_source_L2_of_forward hM hR hme heM hD U q l y z hC₂
    (fun v => Dd b U κ (Dd b' U ν v)) (fun v => Dd (!b') U ν (Dd (!b) U κ v))
    (fun v w => (P0_Dd S U b κ v (Dd b' U ν w)).trans (P0_Dd S U b' ν (Dd (!b) U κ v) w)) f hf h₂

end CoreLean.WalkLocal
