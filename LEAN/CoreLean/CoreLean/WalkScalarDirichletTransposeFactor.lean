import CoreLean.WalkScalarDirichletTranspose
import CoreLean.WalkUnitsHS4
import CoreLean.WalkUnitsHE2
import CoreLean.WalkHolderTE2
import CoreLean.WalkVectorDirichletCutoff
import CoreLean.WalkScalarDirichletMixedHolderOutput
import CoreLean.WalkScalarDirichletHolderZero

/-! The scalar transposed commutator factor in the local Dirichlet frame. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

private theorem transpose_factor_source_data (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (u : Site (SequenceAverages.N0 T) → Matˣ)
    (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (f : Site (SequenceAverages.N0 T) → Mat) (B : Finset (Site (SequenceAverages.N0 T)))
    {A : ℝ} (hA : 0 ≤ A) (hf : ∀ x ∉ B, f x = 0) (hAf : ∀ x, ‖f x‖ ≤ A) :
    let w := SFCov.AdL0 T (fun x => (u x)⁻¹) (piD D f)
    (∀ x ∉ B, w x = 0) ∧ (∀ x ∉ D, w x = 0) ∧ ∀ x, hs (w x) ≤ A := by
  classical
  intro w
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · change Ad (u x)⁻¹ (piD D f x) = 0
    rw [piD_apply]
    split_ifs <;> simp [hf x hx, Ad]
  · change Ad (u x)⁻¹ (piD D f x) = 0
    rw [piD_apply, ite_eq_right hx]
    simp [Ad]
  · change hs (Ad (u x)⁻¹ (piD D f x)) ≤ A
    rw [hs_Ad_unitary (SupportCont.unitary_inv (hu x)), piD_apply]
    split_ifs
    · exact (hs_le_opNorm (NeZero.pos N) _).trans (hAf x)
    · simpa only [RegularAverages.hs_zero'] using hA

private theorem dir_cutoff_centered_second {q : Cube} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (i : Fin 4) (p : Fine) (hp : S.ef p ∈ ΩD) :
    let h := hWDir S hM hR hD q
    |h (p + unit _ i) + h (p - unit _ i) - 2 * h p| ≤ mh2 hM hR (q := q) C₁ C₂ := by
  intro h
  have hc := dir_cutoff_signed_second hM hR hD hC₁ hLip hC₂ hSecond q p hp true i false i
  change |h (p + sh true i + sh false i) - h (p + sh true i) - h (p + sh false i) + h p| ≤ _ at hc
  have hp' : p + sh true i = p + unit _ i := rfl
  have hp'' : p + sh false i = p - unit _ i := by rw [sub_eq_add_neg]; rfl
  have hp₀ : p + sh true i + sh false i = p := by
    change p + unit _ i + -(unit _ i) = p
    rw [← sub_eq_add_neg, add_sub_cancel_right]
  rw [hp₀, hp', hp''] at hc
  have he : h (p + unit _ i) + h (p - unit _ i) - 2 * h p =
      -(h p - h (p + unit _ i) - h (p - unit _ i) + h p) := by ring
  rw [he, abs_neg]
  exact hc

private theorem transpose_factor_coefficient_le (T S : SeqDom) (N : ℕ) (δ C₁ C₂ : ℝ)
    {Q m₁ m₂ : ℝ} (hQ : 0 ≤ Q) (j : ℕ)
    (hm₁ : m₁ * (T.L : ℝ) ^ j ≤ Km1 S C₁) (hm₂ : m₂ * (T.L : ℝ) ^ (2 * j) ≤ Km2 S C₁ C₂) :
    Q * (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3) *
      (16 * T.L * Csc T N * ((4 * N + 9) * m₁ * (T.L : ℝ) ^ 4 * (T.L : ℝ) ^ (2 * j) +
        8 * m₂ * (T.L : ℝ) ^ 6 * (T.L : ℝ) ^ (3 * j))) ≤
      (Q * (T.L : ℝ) ^ j) * PE T S N δ C₁ C₂ := by
  let a := (T.L : ℝ) ^ j
  let E := Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (16 * T.L * Csc T N)
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  calc
    _ = (Q * a) * E * ((4 * N + 9) * (T.L : ℝ) ^ 4 * (m₁ * a) +
        8 * (T.L : ℝ) ^ 6 * (m₂ * (T.L : ℝ) ^ (2 * j))) := by
      dsimp only [a, E]
      rw [show 2 * j = j + j by ring, show 3 * j = j + j + j by ring]
      simp only [pow_add]
      ring
    _ ≤ (Q * a) * E * ((4 * N + 9) * (T.L : ℝ) ^ 4 * Km1 S C₁ +
        8 * (T.L : ℝ) ^ 6 * Km2 S C₁ C₂) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm₁ (by positivity))
        (mul_le_mul_of_nonneg_left hm₂ (by positivity))) (by dsimp only [a]; positivity)
    _ = _ := by dsimp only [a, E, PE, Km1, Km2]; ring

set_option maxHeartbeats 1450000 in
-- The sign of the transposed factor comes from the commutator alone.
/-- A transposed factor does not read a source supported on a block outside its
cutoff stencil. -/
theorem scalar_dirichlet_transpose_factor_zero_of_source (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (z : Bp S) (hz : z ∉ ptsB hM hR q) (f : Form)
    (hf : ∀ x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1, f x = 0) :
    scalarDirichletTransposeFactor hM hR hme heM hD U q f = 0 := by
  classical
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let R := WalksG.Kp Δ H
  have hH (v w : Form) : P0 (H v) w = P0 v (H w) := P0_hmul S _ v w
  have hG (v w : Form) : P0 (G v) w = P0 v (G w) :=
    scalar_cube_green_symmetric hM hR hme heM hD U q v w
  have hΔ (v w : Form) : P0 (Δ v) w = P0 v (Δ w) := DeltaS_symm S.toDomSeq U (Wf S U) v w
  have hAnti (v w : Form) : P0 (R v) w = -P0 v (R w) := by
    change P0 (H (Δ v) - Δ (H v)) w = -P0 v (H (Δ w) - Δ (H w))
    rw [map_sub, LinearMap.sub_apply, map_sub, hH, hΔ, hΔ, hH]
    ring
  apply P0_nondeg.1
  intro w
  change P0 (H (G (R (P f)))) w = 0
  rw [hH, hG, hAnti, piD_symm, neg_eq_zero, P0_apply']
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1
  swap
  · simp [hf x hx, ntr]
  have hxQ : bc S.toDomSeq x ∉ ptsQ hM hR (q := q) := by
    rw [bc_of_mem_blk S.toDomSeq z.2 hx]
    exact fun h => hz ((mem_ptsB hM hR).2 h)
  have hzero : R (G (H w)) x = 0 :=
    dirichlet_scalar_commutator_vanish hM hR hD U q (G (H w)) x hxQ
  change ntr (f x * P (R (G (H w))) x) = 0
  rw [piD_apply, hzero]
  simp [ntr]

set_option maxHeartbeats 2150000 in
-- The local inverse only reads the commutator on its retained sites.
/-- Conjugate the concrete transposed factor to the small-field cube
with the source projected onto the retained domain. -/
theorem scalar_dirichlet_transpose_factor_frame (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ : ℝ} (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ) (f : Form) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    let h := hWDir S hM hR hD q
    let V := cfgX (truncD T D F.field)
    let w := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) (piD (S.ef ⁻¹' ΩD) f)
    scalarDirichletTransposeFactor hM hR hme heM hD U q f =
      SFCov.AdL0 T F.gauge (hmul h (Gp' T.toDomSeq V (Wf T V) D (fun x =>
        commE T.toDomSeq V (Wf T V) h x w))) := by
  classical
  intro T D h V w
  let hqt := inD_of_inDdir S hM hR hD hq
  let spec := cubeLoc hM hR hme heM (r := 0) hqt
  let u := F.gauge
  let A := SFCov.AdL0 T u
  let Ainv := SFCov.AdL0 T (fun x => (u x)⁻¹)
  let fD : Form := piD (S.ef ⁻¹' ΩD) f
  let LU (x : Fine) := commE S.toDomSeq U (Wf S U) h x fD
  let LV (x : Fine) := commE T.toDomSeq V (Wf T V) h x w
  let K := Gp' T.toDomSeq V (Wf T V) D
  have hcut (x : Fine) (hx : h x ≠ 0) : dist (S.ef x) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 := by
    have hx' : hW S hM hR q x ≠ 0 := dir_cutoff_ne_zero hM hR hD hx
    exact dist_lt_of_hW_ne hM hR hx'
  have hj (x : Fine) (hx : x ∈ D) : Ainv LU x = LV x := by
    by_cases hn : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1
    · have hsc : spec.toSeqDom.toDomSeq.sc x = S.toDomSeq.sc x :=
        sc_local_eq spec fun n => agree hR hme heM (by norm_num) (isWalkCube_of_InD hM hR hqt) x
          (hn.trans (by push_cast; linarith [sM_pos (S := S) q.1])) n
      have e₁ := commE_local spec U h hsc fD
      have e₂ := commE_piD T.toDomSeq T.toDomSeq U (V.gauge u)
        (Wf T U) (Wf T (V.gauge u)) D F.locality h hx fD
      have e₃ := commE_gauge (S := T) V (V.gauge u) (Wf T V) (Wf T (V.gauge u)) u F.operator_cov h x w
      have hf : A w = fD := by
        funext t
        change Ad (u t) (Ad (u t)⁻¹ (fD t)) = fD t
        simpa only [inv_inv] using Ad_inv_Ad (u t)⁻¹ (fD t)
      change Ad (u x)⁻¹ (commE S.toDomSeq U (Wf S U) h x fD) = LV x
      rw [e₁, e₂, ← hf, e₃, Ad_inv_Ad]
    · have hxQ : bc S.toDomSeq x ∉ ptsQ hM hR (q := q) := by
        intro hm
        have hd := near_of_ptsQ hM hR hqt hM₃ hm (x := x) rfl
        exact hn (hd.trans (by linarith [sM_pos (S := S) q.1]))
      have hLU : LU x = 0 := dirichlet_scalar_commutator_vanish hM hR hD U q fD x hxQ
      have hLV : LV x = 0 := commE_T_far_of_cutoff hM hR hqt hme heM hM₃ V (Wf T V) h hcut
        (lt_of_not_ge hn) w
      change Ad (u x)⁻¹ (LU x) = LV x
      rw [hLU, hLV]
      simp [Ad]
  have hP : piD D (Ainv LU) = piD D LV := piD_congr' D hj
  have hK (v : Form) : K (piD D v) = K v := cinv_P (piD_idem D) v
  have hLV : K (Ainv LU) = K LV := (hK _).symm.trans ((congrArg K hP).trans (hK _))
  let G := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  have hG : G = Gp' T.toDomSeq U (Wf T U) D := by
    simp only [G, scalarCubeOp, dite_eq_left hq]
    rfl
  have hEq : G LU = A (K (Ainv LU)) := by
    rw [hG, F.inverse_cov]
    rfl
  change hmul h (G LU) = A (hmul h (K LV))
  rw [hEq, hLV]
  funext x
  change (h x : ℂ) • Ad (u x) (K LV x) = Ad (u x) ((h x : ℂ) • K LV x)
  exact (Ad_smul _ _ _).symm

set_option maxHeartbeats 2650000 in
-- The centred second differences are only used at retained source sites.
/-- The transposed factor has the ordinary pointwise bound with an inverse
large-block size. -/
theorem scalar_dirichlet_transpose_factor_sup (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    {y z x : Fine} (hy : y ∈ ptsQt hM hR (q := q)) (hz : z ∈ ptsQ hM hR (q := q))
    (hx : (Blocks.dinf x y : ℝ) < 2 * (S.L : ℝ) ^ S.toDomSeq.sc y)
    (f : Form) (hf : ∀ x', x' ∉ Blk S.toDomSeq (S.toDomSeq.sc z) z → f x' = 0)
    {A : ℝ} (hA : 0 ≤ A) (hfA : ∀ x', ‖f x'‖ ≤ A) :
    ‖scalarDirichletTransposeFactor hM hR hme heM hD U q f x‖ ≤
      bSE S S N δ C₁ C₂ * Real.exp (-(δ * S.dF y z)) * A := by
  classical
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let V := cfgX (truncD T D F.field)
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let w := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) (P f)
  let m₁ := mh1 hM hR (q := q) C₁
  let m₂ := mh2 hM hR (q := q) C₁ C₂
  let jy := T.toDomSeq.sc y
  let jz := T.toDomSeq.sc z
  let a := (T.L : ℝ) ^ jy
  let a' := (T.L : ℝ) ^ jz
  have hTL : T.L = S.L := rfl
  have hδ := F.estimate.hδ0.le
  have hh (x' : Fine) : |h x'| ≤ 1 := by
    obtain ⟨hp, hu⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S x')
    exact (abs_of_nonneg hp).trans_le hu
  obtain ⟨hyT, hsy⟩ := ptsQt_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hzT, hsz⟩ := ptsQ_T hM hR hqt hme heM hM₃ hz
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc z = _ at hsz
  have hhx : (Blocks.dinf x y : ℝ) < 2 * a := by dsimp only [a, jy]; rwa [hsy, hTL]
  have hfT (x' : Fine) (hx' : x' ∉ Blk T.toDomSeq jz z) : f x' = 0 := by
    change x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z at hx'
    rw [hsz] at hx'
    exact hf x' hx'
  obtain ⟨hws, hwD, hwb⟩ := transpose_factor_source_data T (S.ef ⁻¹' ΩD) F.gauge F.unitary
    f (Blk T.toDomSeq jz z) hA hfT hfA
  have hm₁ i x' := dir_cutoff_first hM hR hD hC₁ hLip q x' i
  have hm₁₀ : 0 ≤ m₁ := (abs_nonneg _).trans (hm₁ 0 x).1
  have hm₂₀ : 0 ≤ m₂ := by
    have hC : 0 ≤ max C₁ 3 := le_max_of_le_left hC₁
    dsimp only [m₂, mh2]
    positivity
  have hm₂ (i : Fin 4) (p : Fine) (hp : p ∈ S.ef ⁻¹' ΩD) :
      |h (p + unit _ i) + h (p - unit _ i) - 2 * h p| ≤ m₂ :=
    dir_cutoff_centered_second hM hR hD (q := q) hC₁ hLip hC₂ hSecond i p hp
  have hosc (p : Fine) (hp : p ∈ Blk T.toDomSeq jz z) (r : Fine) (hr : r ∈ Blk T.toDomSeq jz z) :
      |h p - h r| ≤ m₁ * a' := by
    have hp' : p ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z := by
      change p ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z at hp
      rwa [hsz] at hp
    have hr' : r ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z := by
      change r ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z at hr
      rwa [hsz] at hr
    dsimp only [a', jz]
    rw [hTL, hsz]
    exact dirichlet_cutoff_osc_in_block hM hR hD hC₁ hLip hp' hr'
  have hp := sup_Ep_on (T := T) F.estimate h hh hm₁ (S.ef ⁻¹' ΩD) hm₂₀ hm₂
    (show 0 ≤ m₁ * a' from by positivity) hzT hhx hosc hA hws hwD hwb
  have hj : jz ≤ jy + 2 := by
    dsimp only [jy, jz]
    rw [hsy, hsz]
    have hy₀ := sc_ge_of_near hM hR hqt (x := y) ((ptsQt_mem_walk_cube hM hR hM₃ q hy).trans
      (by have hs := sM_pos (S := S) q.1; linarith))
    have hz₀ := (ptsQ_scale hM hR hqt hM₃ hz).2
    omega
  have hc := conv_Ep T N (δ := δ) (QS_nonneg T N δ jy) hm₁₀ hm₂₀ hA
    (Real.exp_pos (-phiY T δ z y)).le hj
  have hp' := hp.trans hc
  let J := Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (16 * T.L * Csc T N)
  let K₁ := Km1 S C₁
  let K₂ := Km2 S C₁ C₂
  have hm₁a : m₁ * a ≤ K₁ := by
    dsimp only [a, jy, K₁]
    rw [hsy, hTL]
    exact mh1_le hM hR q C₁ (ptsQt_scale hM hR hqt hM₃ hy)
  have hm₂a : m₂ * a ^ 2 ≤ K₂ := by
    dsimp only [a, jy, K₂]
    rw [← pow_mul, hsy, hTL, mul_comm (S.toDomSeq.sc y) 2]
    exact mh2_le hM hR q C₁ C₂ hC₂ (ptsQt_scale hM hR hqt hM₃ hy)
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hQ : 0 ≤ QS T N δ jy := QS_nonneg T N δ jy
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hK : 0 ≤ (4 * N + 9 : ℝ) * (T.L : ℝ) ^ 4 * K₁ + 8 * (T.L : ℝ) ^ 6 * K₂ := by
    have hK₁ : 0 ≤ K₁ := (mul_nonneg hm₁₀ (by positivity)).trans hm₁a
    have hK₂ : 0 ≤ K₂ := (mul_nonneg hm₂₀ (sq_nonneg _)).trans hm₂a
    positivity
  have he : Real.exp (-phiY T δ z y) ≤ Real.exp (-(δ * S.dF y z)) := by
    unfold phiY
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y z) hδ))
  have hF := scalar_dirichlet_transpose_factor_frame hM hR hme heM hD U hM₃ hq F f
  rw [hF]
  change ‖Ad (F.gauge x) (hmul h (Gp' T.toDomSeq V (Wf T V) D
    (fun p => commE T.toDomSeq V (Wf T V) h p w)) x)‖ ≤ _
  rw [SupportCont.opNorm_Ad_unitary (F.unitary x)]
  have hFinal : hs (hmul h (Gp' T.toDomSeq V (Wf T V) D (fun p => commE T.toDomSeq V (Wf T V) h p w)) x) ≤
      ((QS T N δ jy * a) * J * ((4 * N + 9) * (T.L : ℝ) ^ 4 * K₁ + 8 * (T.L : ℝ) ^ 6 * K₂)) *
        (Real.exp (-(δ * S.dF y z)) * A) := by
    refine hp'.trans ?_
    have hscale : QS T N δ jy * (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3) *
          (16 * T.L * Csc T N * ((4 * N + 9) * m₁ * (T.L : ℝ) ^ 4 * (T.L : ℝ) ^ (2 * jy) +
            8 * m₂ * (T.L : ℝ) ^ 6 * (T.L : ℝ) ^ (3 * jy))) =
        (QS T N δ jy * a) * J *
          ((4 * N + 9) * (T.L : ℝ) ^ 4 * (m₁ * a) + 8 * (T.L : ℝ) ^ 6 * (m₂ * a ^ 2)) := by
      dsimp only [a, J]
      rw [show 2 * jy = jy + jy by ring, show 3 * jy = jy + jy + jy by ring]
      simp only [pow_add]
      ring
    change _ * (Real.exp (-phiY T δ z y) * A) ≤ _
    rw [hscale]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hm₁a (by positivity)) (mul_le_mul_of_nonneg_left hm₂a (by positivity)))
      (by positivity : 0 ≤ (QS T N δ jy * a) * J)) (mul_le_mul_of_nonneg_right he hA)
      (by positivity) (by positivity)
  refine ((opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left hFinal (Real.sqrt_nonneg _))).trans_eq ?_
  rw [show QS T N δ jy * a = _ from QS_mul T N δ jy]
  dsimp only [J, K₁, K₂, bSE, Km1, Km2]
  rw [hTL, show Csc T N = Csc S N from rfl,
    show C2 T δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) = C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) from rfl]
  ring

set_option maxHeartbeats 2100000 in
-- Split only into the input blocks that meet the transposed stencil.
/-- The ordinary scalar transposed-factor kernel bound on all source blocks. -/
theorem scalar_dirichlet_transpose_factor_blocks (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ))
    (hB : 0 ≤ B) (hCoef : bSE S S N δ C₁ C₂ ≤ B) (q : Cube) :
    WalksG.FBound (nrmB S) (fun (y z : Bp S) => S.dF y.1 z.1) δ
      (fun v => scalarDirichletTransposeFactor hM hR hme heM hD U q v) (ptsB hM hR q) (fun _ => B) := by
  classical
  let E := scalarDirichletTransposeFactor hM hR hme heM hD U q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H := hCDir (N := N) S hM hR hD q
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let I := ptsB hM hR q
  intro f y
  change (y ∉ I → nrmB S (E f) y = 0) ∧ (y ∈ I → nrmB S (E f) y ≤
    B * ∑ z ∈ I, Real.exp (-(δ * S.dF y.1 z.1)) * nrmB S f z)
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
    have hzero := cutoff_zero_off_stencil hM hR hD q y hy hx (by rw [dinf_self'' S]; omega)
    change ‖(hWDir S hM hR hD q x : ℂ) • (G (WalksG.Kp Δ H (P f))) x‖ ≤ 0
    rw [hzero, Complex.ofReal_zero, zero_smul, norm_zero]
  have hRhs : 0 ≤ B * ∑ z ∈ I, Real.exp (-(δ * S.dF y.1 z.1)) * nrmB S f z :=
    mul_nonneg hB (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  apply nrmB_le_of hRhs
  intro x hx
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hz : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hz' : E = 0 := by change H * G * WalksG.Kp Δ H * P = 0; rw [hz]; simp
    simpa only [hz', LinearMap.zero_apply, Pi.zero_apply, norm_zero] using hRhs
  obtain ⟨F⟩ := hframe q hq
  have hkill (z : Bp S) (hz : z ∉ I) : E (blkPart S.toDomSeq z.1 f) = 0 :=
    scalar_dirichlet_transpose_factor_zero_of_source hM hR hme heM hD U q z hz _ (blkPart_supp S.toDomSeq z.2 f)
  rw [apply_of_supported_blocks E f I hkill, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  have hbd (p : Fine) : ‖blkPart S.toDomSeq z.1 f p‖ ≤ nrmB S f z :=
    (norm_blkPart_le S z f p).trans (blkPart_nrmB_le S z f)
  have hx' := dinf_lt_of_blk S hx
  have hx₂ : (Blocks.dinf x y.1 : ℝ) < 2 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
    linarith only [hx', show (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 by positivity]
  have h := scalar_dirichlet_transpose_factor_sup hM hR hme heM hD U hM₃ hq hC₁ hLip hC₂ hSecond F
    (ptsQ_subset_ptsQt hM hR q ((mem_ptsB hM hR).1 hy)) ((mem_ptsB hM hR).1 hz) hx₂ (blkPart S.toDomSeq z.1 f)
    (blkPart_supp S.toDomSeq z.2 f) (nrmB_nonneg _ _) hbd
  exact (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (Real.exp_pos _).le)
    (nrmB_nonneg _ _))).trans_eq (by ring)

set_option maxHeartbeats 2650000 in
-- The frame Holder inequality uses the same block and cutoff data as the pointwise inequality.
/-- The reversed commutator factor in the transported local Holder norm. -/
theorem scalar_dirichlet_transpose_factor_holder (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    {y z : Fine} (hy : y ∈ ptsQt hM hR (q := q)) (hz : z ∈ ptsQ hM hR (q := q))
    (hyD : S.ef y ∈ ΩD) (hSize : 2 * S.L ^ S.toDomSeq.sc y < SequenceAverages.N0 S)
    {β A : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hA : 0 ≤ A)
    (f : Form) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z) z → f x = 0)
    (hfA : ∀ x, ‖f x‖ ≤ A)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ x, (S.L : ℝ) ^ S.toDomSeq.sc y ≤ (Blocks.dinf x y : ℝ) → ζ x = 0)
    (hζI : ∀ x, |ζ x| ≤ I)
    (hζZ : ∀ x w, (Blocks.d1 x w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y →
      |ζ x - ζ w| ≤ Z * ((Blocks.d1 x w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y) ^ β) :
    Transports.holderNorm S.L (S.toDomSeq.sc y) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • scalarDirichletTransposeFactor hM hR hme heM hD U q f x) ≤
      (1 + 12 * S.L * α) * ((Z + I * Km1 S C₁ + I) * Qc S N δ β * PE S S N δ C₁ C₂) *
        Real.exp (-(δ * S.dF y z)) * A := by
  classical
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let V := cfgX (truncD T D F.field)
  let w := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) (piD (S.ef ⁻¹' ΩD) f)
  let m₁ := mh1 hM hR (q := q) C₁
  let m₂ := mh2 hM hR (q := q) C₁ C₂
  let jy := T.toDomSeq.sc y
  let jz := T.toDomSeq.sc z
  let a := (T.L : ℝ) ^ jy
  let a' := (T.L : ℝ) ^ jz
  let v (x : Fine) := (ζ x : ℂ) • hmul h (Gp' T.toDomSeq V (Wf T V) D
    (fun p => commE T.toDomSeq V (Wf T V) h p w)) x
  have hTL : T.L = S.L := rfl
  have hδ := F.estimate.hδ0.le
  have hh (x : Fine) : |h x| ≤ 1 := by
    obtain ⟨hp, hu⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S x)
    exact (abs_of_nonneg hp).trans_le hu
  obtain ⟨hyT, hsy⟩ := ptsQt_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hzT, hsz⟩ := ptsQ_T hM hR hqt hme heM hM₃ hz
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc z = _ at hsz
  have hfT (x : Fine) (hx : x ∉ Blk T.toDomSeq jz z) : f x = 0 := by
    change x ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z at hx
    rw [hsz] at hx
    exact hf x hx
  obtain ⟨hws, hwD, hwb⟩ := transpose_factor_source_data T (S.ef ⁻¹' ΩD) F.gauge F.unitary
    f (Blk T.toDomSeq jz z) hA hfT hfA
  have hm₁ i x := dir_cutoff_first hM hR hD hC₁ hLip q x i
  have hm₁₀ : 0 ≤ m₁ := (abs_nonneg _).trans (hm₁ 0 y).1
  have hm₂₀ : 0 ≤ m₂ := by
    have hC : 0 ≤ max C₁ 3 := le_max_of_le_left hC₁
    dsimp only [m₂, mh2]
    positivity
  have hm₂ := dir_cutoff_centered_second hM hR hD (q := q) hC₁ hLip hC₂ hSecond
  have hosc (p : Fine) (hp : p ∈ Blk T.toDomSeq jz z) (r : Fine) (hr : r ∈ Blk T.toDomSeq jz z) :
      |h p - h r| ≤ m₁ * a' := by
    have hp' : p ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z := by
      change p ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z at hp
      rwa [hsz] at hp
    have hr' : r ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z := by
      change r ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z at hr
      rwa [hsz] at hr
    dsimp only [a', jz]
    rw [hTL, hsz]
    exact dirichlet_cutoff_osc_in_block hM hR hD hC₁ hLip hp' hr'
  have hzS (x : Fine) (hx : (T.L : ℝ) ^ T.toDomSeq.sc y ≤ (Blocks.dinf x y : ℝ)) : ζ x = 0 := by
    apply hζs x
    rwa [hsy, hTL] at hx
  have hzM : ∀ x w, (Blocks.d1 x w : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y →
      |ζ x - ζ w| ≤ Z * ((Blocks.d1 x w : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β := by
    rw [hsy, hTL]
    exact hζZ
  have hb := holder_Ep_on (T := T) F.estimate h hh hm₁
    (LipSteps.lip_of_steps h (fun x μ => (hm₁ μ x).1)) (S.ef ⁻¹' ΩD) hm₂₀ hm₂
    (show 0 ≤ m₁ * a' from by positivity) hzT hosc hA hws hwD hwb hβ₀ hβ₁ ζ hZ hI hzS hζI hzM
  have hj : jz ≤ jy + 2 := by
    dsimp only [jy, jz]
    rw [hsy, hsz]
    have hy₀ := sc_ge_of_near hM hR hqt (x := y) ((ptsQt_mem_walk_cube hM hR hM₃ q hy).trans
      (by have hs := sM_pos (S := S) q.1; linarith))
    have hz₀ := (ptsQ_scale hM hR hqt hM₃ hz).2
    omega
  let Q := QV T N δ β (Z + I * m₁ * a) I jy
  have hQ : 0 ≤ Q := QV_nonneg T N hβ₀ hβ₁ (by positivity) hI jy
  have hcon := conv_Ep T N (δ := δ) hQ hm₁₀ hm₂₀ hA (Real.exp_pos (-phiY T δ z y)).le hj
  have hm₁a : m₁ * a ≤ Km1 S C₁ := by
    dsimp only [a, jy]
    rw [hsy, hTL]
    exact mh1_le hM hR q C₁ (ptsQt_scale hM hR hqt hM₃ hy)
  have hm₂a : m₂ * (T.L : ℝ) ^ (2 * jy) ≤ Km2 S C₁ C₂ := by
    dsimp only [jy]
    rw [hsy, hTL]
    exact mh2_le hM hR q C₁ C₂ hC₂ (ptsQt_scale hM hR hqt hM₃ hy)
  let C := (Z + I * Km1 S C₁ + I) * Qc T N δ β * PE T S N δ C₁ C₂
  have hQc : 0 ≤ Qc T N δ β := by
    have hk := QV_nonneg T N (δ := δ) hβ₀ hβ₁ zero_le_one le_rfl jy
    have he := QV_mul T N δ β 1 0 jy
    change QV T N δ β 1 0 jy * a = (1 + 0 : ℝ) * Qc T N δ β at he
    rw [add_zero, one_mul] at he
    rw [← he]
    exact mul_nonneg hk (by dsimp only [a]; positivity)
  have hPE : 0 ≤ PE T S N δ C₁ C₂ := by
    have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
    have hm : 0 ≤ max C₁ 3 := le_max_of_le_left hC₁
    unfold PE
    positivity
  have hQPE : (Q * a) * PE T S N δ C₁ C₂ ≤ C := by
    have he : Q * a = (Z + I * m₁ * a + I) * Qc T N δ β := QV_mul T N δ β _ _ jy
    rw [he]
    have hsum : Z + I * m₁ * a + I ≤ Z + I * Km1 S C₁ + I := by
      rw [mul_assoc I]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm₁a hI)) le_rfl
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hQc) hPE
  have hC : 0 ≤ C := (mul_nonneg (mul_nonneg hQ (by dsimp only [a]; positivity)) hPE).trans hQPE
  have hd : Real.exp (-phiY T δ z y) ≤ Real.exp (-(δ * S.dF y z)) := by
    unfold phiY
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y z) hδ))
  have hFinal : Transports.holderNorm T.L jy SmallPlaquettes.triv β (fun (_ : Unit) => v) ≤
      C * (Real.exp (-(δ * S.dF y z)) * A) := by
    refine hb.trans (hcon.trans ?_)
    refine (mul_le_mul_of_nonneg_right
      ((transpose_factor_coefficient_le T S N δ C₁ C₂ hQ jy hm₁a hm₂a).trans hQPE) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hA) hC
  let yT : Bp T := ⟨y, hyT⟩
  have hyRet : yT.1 ∈ D := by
    change y ∈ scalarCubeDir (S := S) hM hR hme heM hD q
    simp only [scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
    refine ⟨hyD, ptsQt_cubeD hM hR hqt hme heM hM₃ hy ?_⟩
    rw [dinf_self'' S, Nat.cast_zero]
    positivity
  have hSizeT : 2 * T.L ^ T.toDomSeq.sc yT.1 < SequenceAverages.N0 T := by
    change 2 * T.L ^ T.toDomSeq.sc y < SequenceAverages.N0 S
    rwa [hsy, hTL]
  have hbActual := clipped_scalar_output_holder_from_frame (T := T) D hW U F hbond yT hyRet hSizeT
    hβ₀.le hβ₁.le v (fun x hx => by
      change (ζ x : ℂ) • _ = 0
      rw [hzS x (by exact_mod_cast hx), Complex.ofReal_zero, zero_smul]) hFinal
  have he : (fun (_ : Unit) x => (ζ x : ℂ) • scalarDirichletTransposeFactor hM hR hme heM hD U q f x) =
      (fun (_ : Unit) x => Ad (F.gauge x) (v x)) := by
    funext _ x
    rw [scalar_dirichlet_transpose_factor_frame hM hR hme heM hD U hM₃ hq F f]
    exact (Ad_smul _ _ _).symm
  rw [he]
  change Transports.holderNorm T.L (T.toDomSeq.sc y) U β (fun (_ : Unit) x => Ad (F.gauge x) (v x)) ≤ _ at hbActual
  rw [hsy, hTL] at hbActual
  refine hbActual.trans_eq ?_
  dsimp only [C, Qc, PE]
  rw [hTL, show Csc T N = Csc S N from rfl,
    show C2 T δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) = C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) from rfl,
    show CTh T δ (Csc S N) = CTh S δ (Csc S N) from rfl]
  ring

set_option maxHeartbeats 1950000 in
-- The ordinary source decomposition is shared by the pointwise and Holder estimates.
/-- The positive-exponent transposed-factor Holder bound for arbitrary input. -/
theorem scalar_dirichlet_transpose_factor_holder_blocks (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (y : Bp S) (hy : y.1 ∈ ptsQt hM hR (q := q)) (hyD : S.ef y.1 ∈ ΩD)
    (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (f : Form)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ x, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf x y.1 : ℝ) → ζ x = 0)
    (hζI : ∀ x, |ζ x| ≤ I)
    (hζZ : ∀ x w, (Blocks.d1 x w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 →
      |ζ x - ζ w| ≤ Z * ((Blocks.d1 x w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β) :
    Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • scalarDirichletTransposeFactor hM hR hme heM hD U q f x) ≤
      ((1 + 12 * S.L * α) * ((Z + I * Km1 S C₁ + I) * Qc S N δ β * PE S S N δ C₁ C₂)) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * S.dF y.1 z.1)) * nrmB S f z := by
  classical
  let E := scalarDirichletTransposeFactor hM hR hme heM hD U q
  let X := ptsB hM hR q
  have hkill (z : Bp S) (hz : z ∉ X) : E (blkPart S.toDomSeq z.1 f) = 0 :=
    scalar_dirichlet_transpose_factor_zero_of_source hM hR hme heM hD U q z hz _ (blkPart_supp S.toDomSeq z.2 f)
  have heq : (fun (_ : Unit) x => (ζ x : ℂ) • E f x) =
      (fun (_ : Unit) x => ∑ z ∈ X, (ζ x : ℂ) • E (blkPart S.toDomSeq z.1 f) x) := by
    funext i x
    rw [apply_of_supported_blocks E f X hkill, Finset.sum_apply, Finset.smul_sum]
  rw [heq]
  refine (holderNorm_sum_le S X (fun z x => (ζ x : ℂ) • E (blkPart S.toDomSeq z.1 f) x)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hbd (p : Fine) : ‖blkPart S.toDomSeq z.1 f p‖ ≤ nrmB S f z :=
    (norm_blkPart_le S z f p).trans (blkPart_nrmB_le S z f)
  have h := scalar_dirichlet_transpose_factor_holder hM hR hme heM hD U hM₃ hq hC₁ hLip hC₂ hSecond
    F hW hbond hy ((mem_ptsB hM hR).1 hz) hyD hSize hβ₀ hβ₁ (nrmB_nonneg _ _)
    (blkPart S.toDomSeq z.1 f) (blkPart_supp S.toDomSeq z.2 f) hbd ζ hZ hI hζs hζI hζZ
  exact h.trans_eq (by ring)

end CoreLean.WalkLocal
