import CoreLean.WalkScalarDirichletMixedChain
import CoreLean.WalkSignedDiff
import CoreLean.WalkVectorDirichletCutoff
import CoreLean.WalksGH

/-! Scalar walks in the block Hilbert–Schmidt norms. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Site (SequenceAverages.N0 S) → Mat
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 1700000 in
-- The comparison is performed on the undifferentiated form supported in the local domain.
/-- The clipped scalar first factor obeys the second-stencil gauge comparison,
including stencils that cross the retained domain boundary. -/
theorem clipped_scalar_second_Dd_frame_hs {T : SeqDom} (D : Set (Site (SequenceAverages.N0 T)))
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ x, x ∈ nearD T D → U μ x = (cfgX (truncD T D F.field)).gauge F.gauge μ x)
    (hU : ∀ i x W, hs (Ad (U i x) W) ≤ 2 * hs W)
    (h : Site (SequenceAverages.N0 T) → ℝ) (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    (f : Site (SequenceAverages.N0 T) → Mat) (x : Site (SequenceAverages.N0 T)) :
    let V := cfgX (truncD T D F.field)
    let v := SFCov.AdL0 T (fun z => (F.gauge z)⁻¹) f
    hs (Dd b U κ (Dd b' U ν (FL T U (Wf T U) D h f)) x) ≤
      2 * hs (Dd b V κ (Dd b' V ν (FL T V (Wf T V) D h v)) x) := by
  intro V v
  let u := F.gauge
  let U' := V.gauge u
  let w := FL T U (Wf T U) D h f
  let v₀ := FL T V (Wf T V) D h v
  have hU' (i : Fin 4) (z : Site (SequenceAverages.N0 T)) (hz : z ∉ nearD T D) :
      (U' i z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    have he : U' i z = u z * (u (z + unit (SequenceAverages.N0 T) i))⁻¹ := by
      change u z * expU (Complex.I • truncD T D F.field i z) * _ = _
      rw [truncD_of_not_mem hz, smul_zero, expU_zero, mul_one]
    rw [he, Units.val_mul]
    exact Submonoid.mul_mem (Matrix.unitaryGroup (Fin N) ℂ) (F.unitary z)
      (SupportCont.unitary_inv (F.unitary _))
  have hv₀ (z : Site (SequenceAverages.N0 T)) (hz : z ∉ D) : v₀ z = 0 := by
    change FL T V (Wf T V) D h v z = 0
    rw [FL_apply]
    unfold hmul
    rw [Gp'_out _ _ _ _ _ hz, smul_zero]
  have hF : w = fun z => Ad (u z) (v₀ z) := FL_gauge (T := T) D U V u F.inverse_cov h f
  change hs (Dd b U κ (Dd b' U ν w) x) ≤ 2 * hs (Dd b V κ (Dd b' V ν v₀) x)
  rw [hF]
  exact signed_second_gauge_hs_le (T := T) D U V u F.unitary hbond hU hU' b b' κ ν v₀ hv₀ x

set_option maxHeartbeats 2900000 in
-- The local second-difference coefficient depends only on the two cube scale bounds.
/-- The concrete first factor obeys the pure second-output block L² estimate
with either sign in each stencil. -/
theorem scalar_dirichlet_second_L2_block_pair (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hU : ∀ i x W, hs (Ad (U i x) W) ≤ 2 * hs W)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    (y z : Bp S) (hy : y ∈ ptsB2 hM hR q) (hz : z ∈ ptsB hM hR q) (f : Form)
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f x = 0) :
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    nrm2 S (Dd b U κ (Dd b' U ν ((H * G * H) f))) y ≤
      2 * KDDF S S N δ C₁ C₂ * Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * Real.sqrt (∑ x, hs2 (f x)) := by
  classical
  intro H G
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let V := cfgX (truncD T D F.field)
  let v := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) f
  let h := hWDir S hM hR hD q
  let m₁ := mh1 hM hR (q := q) C₁
  let m₂ := mh2 hM hR (q := q) C₁ C₂
  let g := indB S.toDomSeq y.1
  let a := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let a' := (S.L : ℝ) ^ S.toDomSeq.sc z.1
  let p := Dd b U κ (Dd b' U ν ((H * G * H) f))
  let p₀ := Dd b V κ (Dd b' V ν (FL T V (Wf T V) D h v))
  have hTL : T.L = S.L := rfl
  have hδ := F.estimate.hδ0.le
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hh (x : Site (SequenceAverages.N0 T)) : |h x| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S x)
    exact (abs_of_nonneg h₀).trans_le h₁
  have hm₂ : 0 ≤ m₂ := by
    have hC : 0 ≤ max C₁ 3 := le_max_of_le_left hC₁
    dsimp only [m₂, mh2]
    positivity
  obtain ⟨hyT, hsy⟩ := ptsQ2_T hM hR hqt hme heM hM₃ ((mem_ptsB2 hM hR).1 hy)
  obtain ⟨hzT, hsz⟩ := ptsQ_T hM hR hqt hme heM hM₃ ((mem_ptsB hM hR).1 hz)
  change T.toDomSeq.sc y.1 = _ at hsy
  change T.toDomSeq.sc z.1 = _ at hsz
  have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1 → g x = 0 := by
    intro x hx
    rw [hsy] at hx
    exact ite_eq_right hx
  have hgb (x : Site (SequenceAverages.N0 T)) : |g x| ≤ 1 := by
    simp only [g, indB]
    split_ifs <;> simp
  have hvs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1 → v x = 0 := by
    intro x hx
    rw [hsz] at hx
    change Ad (F.gauge x)⁻¹ (f x) = 0
    simp [hf x hx, Ad]
  have hG : G = Gp' T.toDomSeq U (Wf T U) D := by
    simp only [G, scalarCubeOp, dite_eq_left hq]
    rfl
  have hFrame (x : Site (SequenceAverages.N0 T)) : hs (p x) ≤ 2 * hs (p₀ x) := by
    have hEq : (H * G * H) f = FL T U (Wf T U) D h f := by rw [hG]; rfl
    dsimp only [p]
    rw [hEq]
    exact clipped_scalar_second_Dd_frame_hs (T := T) D U F hbond hU h b κ b' ν f x
  have hSq (x : Site (SequenceAverages.N0 T)) : hs2 (hmul g p x) ≤ 4 * hs2 (hmul g p₀ x) := by
    simp only [hmul, ← hs_sq, RegularAverages.hs_smul]
    exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hs_nonneg _))
      (mul_le_mul_of_nonneg_left (hFrame x) (norm_nonneg _)) 2).trans_eq (by ring)
  have hn : Real.sqrt (∑ x, hs2 (hmul g p x)) ≤ 2 * Real.sqrt (∑ x, hs2 (hmul g p₀ x)) := by
    have hs := Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ) fun x _ => hSq x)
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Finset.mul_sum, Real.sqrt_mul (by norm_num), h4] at hs
    exact hs
  have hv := L2_DDF_on (T := T) (m1 := m₁) (m2 := m₂) F.estimate h hh
    (fun i x => dir_cutoff_first hM hR hD hC₁ hLip q x i) b κ b' ν hm₂
    (fun x hx => dir_cutoff_signed_second hM hR hD hC₁ hLip hC₂ hSecond q x
      (scalarCubeDir_subset hM hR hme heM hD q hx) b κ b' ν) hyT hzT g zero_le_one hgs hgb hvs
  change Real.sqrt (∑ x, hs2 (hmul g p₀ x)) ≤ _ at hv
  have hnormv (x : Site (SequenceAverages.N0 T)) : hs2 (v x) = hs2 (f x) :=
    hs2_Ad_unitary (SupportCont.unitary_inv (F.unitary x)) _
  rw [hsy, hsz, hTL] at hv
  simp only [hnormv, one_mul] at hv
  have hm₁a' : m₁ * a' ≤ Km1 S C₁ :=
    mh1_le hM hR q C₁ (ptsQ_scale hM hR hqt hM₃ ((mem_ptsB hM hR).1 hz)).2
  have hpp : a * a' ≤ (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) := by
    dsimp only [a, a']
    rw [← pow_add]
    have hy₀ := (ptsQ2_scale hM hR hqt hM₃ ((mem_ptsB2 hM hR).1 hy)).2
    have hz₀ := (ptsQ_scale hM hR hqt hM₃ ((mem_ptsB hM hR).1 hz)).2
    exact pow_le_pow_right₀ hL (by omega)
  have hm₂aa' : m₂ * (a * a') ≤ Km2 S C₁ C₂ :=
    (mul_le_mul_of_nonneg_left hpp hm₂).trans (mh2_le hM hR q C₁ C₂ hC₂ le_rfl)
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hK2 : 0 ≤ K2s T N δ := add_nonneg (K2L_nonneg T N hδ) (K2Lb_nonneg T N hδ)
  have hC : K2s T N δ + (24 * S.L * m₁ + m₂ * a) * Real.exp (2 * δ) *
      (Csc T N * Real.exp (2 * δ) * a') ≤ KDDF T S N δ C₁ C₂ := by
    unfold KDDF
    have he : (24 * S.L * m₁ + m₂ * a) * Real.exp (2 * δ) * (Csc T N * Real.exp (2 * δ) * a') =
        Real.exp (2 * δ) * (Csc T N * Real.exp (2 * δ)) * (24 * S.L * (m₁ * a') + m₂ * (a * a')) := by ring
    rw [he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hm₁a' (by positivity)) hm₂aa') (by positivity))
  have hm₁ : 0 ≤ m₁ := (abs_nonneg _).trans (dir_cutoff_first hM hR hD hC₁ hLip q y.1 0).1
  have he : Real.exp (-(7 / 8 * δ * T.dF y.1 z.1)) ≤ Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 z.1) (by positivity)))
  change nrm2 S p y ≤ _
  rw [← show Real.sqrt (∑ x, hs2 (hmul g p x)) = nrm2 S p y from congrArg Real.sqrt (hmul_indB S.toDomSeq y.1 p)]
  have hfinal : Real.sqrt (∑ x, hs2 (hmul g p₀ x)) ≤
      Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * KDDF T S N δ C₁ C₂ * Real.sqrt (∑ x, hs2 (f x)) :=
    hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul he hC (by positivity) (Real.exp_pos _).le) (Real.sqrt_nonneg _))
  refine (hn.trans (mul_le_mul_of_nonneg_left hfinal (by norm_num))).trans_eq ?_
  rw [show KDDF T S N δ C₁ C₂ = KDDF S S N δ C₁ C₂ from rfl]
  ring

set_option maxHeartbeats 2400000 in
-- The second stencil uses the two-site cutoff neighbourhood. The weighted input is
-- exchanged for an inverse output spacing by comparing the scales inside one cube.
/-- The pure second-output first factor as a bound on all input blocks. -/
theorem scalar_dirichlet_second_L2_blocks (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hU : ∀ i x W, hs (Ad (U i x) W) ≤ 2 * hs W)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (q : Cube) (f : Form) (y : Bp S) :
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    nrm2 S (Dd b U κ (Dd b' U ν ((H * G * H) f))) y ≤
      (2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.toDomSeq.sc y.1) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * scalarWalkBlockL2 S f z := by
  classical
  intro H G
  let A := DdL b U κ * (DdL b' U ν * (H * G * H))
  let I := ptsB hM hR q
  let a := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let C := 2 * max 0 (KDDF S S N δ C₁ C₂)
  have hLam : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ha : 0 < a := pow_pos hLam _
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (le_max_left _ _)
  have hRhs : 0 ≤ (C * (S.L : ℝ) ^ 2 / a) *
      ∑ z ∈ I, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * scalarWalkBlockL2 S f z := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le ?_)
    exact mul_nonneg (pow_nonneg hLam.le _) (nrm2_nonneg S f z)
  change nrm2 S (A f) y ≤ _
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hA : A = 0 := by simp [A, hH]
    rw [hA]
    exact (nrm2_eq_zero S _ y (fun _ _ => rfl)).trans_le hRhs
  by_cases hy : y ∈ ptsB2 hM hR q
  swap
  · refine (nrm2_eq_zero S _ y fun x hx => ?_).trans_le hRhs
    let w := H (G (H f))
    have hw (t : Site (SequenceAverages.N0 S)) (ht : Blocks.dinf t x ≤ 2) : w t = 0 := by
      change (hWDir S hM hR hD q t : ℂ) • G (H f) t = 0
      have hzero : hWDir S hM hR hD q t = 0 := by
        by_contra hne
        exact (dir_cutoff_ne_zero hM hR hD hne) (hW_zero_of_not_ptsB2 hM hR q hy hx ht)
      rw [hzero, Complex.ofReal_zero, zero_smul]
    have hd (p : Site (SequenceAverages.N0 S)) (hp : Blocks.dinf p x ≤ 1) : Dd b' U ν w p = 0 := by
      have h₂ : Blocks.dinf (p + sh b' ν) x ≤ 2 :=
        (Blocks.dinf_triangle _ p x).trans (by have ht := dinf_sh_le b' ν p; omega)
      rw [Dd_congr_at b' U ν (l' := 0) (hw p (hp.trans (by norm_num))) (hw _ h₂)]
      cases b' <;> simp [Dd, Dfw, Dbw, Ad]
    change Dd b U κ (Dd b' U ν w) x = 0
    rw [Dd_congr_at b U κ (l' := 0) (hd x (by rw [dinf_self'' S]; omega)) (hd _ (dinf_sh_le b κ x))]
    cases b <;> simp [Dd, Dfw, Dbw, Ad]
  obtain ⟨F, hbond⟩ := hframe q hq
  have hA (z : Bp S) (hz : z ∉ I) : A (blkPart S.toDomSeq z.1 f) = 0 := by
    change DdL b U κ (DdL b' U ν (H (G (H (blkPart S.toDomSeq z.1 f))))) = 0
    rw [cutoff_blkPart_zero hM hR hD q z hz f, map_zero, map_zero, map_zero, map_zero]
  refine (block_l2_by_source A f y I hA).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have h := scalar_dirichlet_second_L2_block_pair hM hR hme heM hD U hM₃ hq
    hC₁ hLip hC₂ hSecond F hbond hU b κ b' ν y z hy hz (blkPart S.toDomSeq z.1 f)
    (blkPart_supp S.toDomSeq z.2 f)
  change nrm2 S (A (blkPart S.toDomSeq z.1 f)) y ≤ _ at h
  rw [norm_blkPart z f] at h
  let a' := (S.L : ℝ) ^ S.toDomSeq.sc z.1
  let hqt := inD_of_inDdir S hM hR hD hq
  have hy₀ := (ptsQ2_scale hM hR hqt hM₃ ((mem_ptsB2 hM hR).1 hy)).2
  have hz₀ := (ptsQ_scale hM hR hqt hM₃ ((mem_ptsB hM hR).1 hz)).1
  have haScale : a ≤ (S.L : ℝ) ^ 2 * a' := by
    dsimp only [a, a']
    rw [← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (by omega)
  have hr : 1 ≤ (S.L : ℝ) ^ 2 * a' / a := (le_div_iff₀ ha).2 (by simpa using haScale)
  refine h.trans ?_
  have hCscale : 2 * KDDF S S N δ C₁ C₂ ≤ C * ((S.L : ℝ) ^ 2 * a' / a) :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num)).trans (le_mul_of_one_le_right hC hr)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCscale (Real.exp_pos _).le)
    (nrm2_nonneg S f z)).trans_eq ?_
  dsimp only [scalarWalkBlockL2]
  change C * ((S.L : ℝ) ^ 2 * a' / a) * Real.exp _ * _ = (C * (S.L : ℝ) ^ 2 / a) * (Real.exp _ * (a' * _))
  ring

set_option maxHeartbeats 2850000 in
-- The cutoff Green factor is conjugated to the small-field L² estimate on the local cube.
/-- The undifferentiated first factor has one output spacing and one source
spacing in its block L² estimate. -/
theorem scalar_dirichlet_value_L2_blocks (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ : ℝ} (hδ : 0 ≤ δ)
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ))
    (q : Cube) (f : Form) (y : Bp S) :
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    nrm2 S ((H * G * H) f) y ≤
      (Csc S N * Real.exp (4 * δ) * (S.L : ℝ) ^ S.toDomSeq.sc y.1) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * S.dF y.1 z.1)) * scalarWalkBlockL2 S f z := by
  classical
  intro H G
  let A := H * G * H
  let I := ptsB hM hR q
  let C := Csc S N * Real.exp (4 * δ) * (S.L : ℝ) ^ S.toDomSeq.sc y.1
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hRhs : 0 ≤ C * ∑ z ∈ I, Real.exp (-(δ * S.dF y.1 z.1)) * scalarWalkBlockL2 S f z := by
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    exact mul_nonneg hC (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg S.L) _) (nrm2_nonneg S _ _)))
  change nrm2 S (A f) y ≤ _
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hA : A = 0 := by simp [A, hH]
    rw [hA]
    exact (nrm2_eq_zero S _ y (fun _ _ => rfl)).trans_le hRhs
  by_cases hy : y ∈ I
  swap
  · refine (nrm2_eq_zero S _ y fun x hx => ?_).trans_le hRhs
    have hzero := cutoff_zero_off_stencil hM hR hD q y hy hx (by rw [dinf_self'' S]; omega)
    change (hWDir S hM hR hD q x : ℂ) • G (H f) x = 0
    simp [hzero]
  obtain ⟨F⟩ := hframe q hq
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let V := cfgX (truncD T D F.field)
  let h := hWDir S hM hR hD q
  let g := indB S.toDomSeq y.1
  have hh (x : Site (SequenceAverages.N0 T)) : |h x| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S x)
    exact (abs_of_nonneg h₀).trans_le h₁
  have hA (z : Bp S) (hz : z ∉ I) : A (blkPart S.toDomSeq z.1 f) = 0 := by
    change H (G (H (blkPart S.toDomSeq z.1 f))) = 0
    rw [cutoff_blkPart_zero hM hR hD q z hz f, map_zero, map_zero]
  refine (block_l2_by_source A f y I hA).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  let w := blkPart S.toDomSeq z.1 f
  let v := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) w
  obtain ⟨hyT, hsy⟩ := ptsQ_T hM hR hqt hme heM hM₃ ((mem_ptsB hM hR).1 hy)
  obtain ⟨hzT, hsz⟩ := ptsQ_T hM hR hqt hme heM hM₃ ((mem_ptsB hM hR).1 hz)
  change T.toDomSeq.sc y.1 = _ at hsy
  change T.toDomSeq.sc z.1 = _ at hsz
  have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1 → g x = 0 := by
    intro x hx
    rw [hsy] at hx
    exact ite_eq_right hx
  have hgb (x : Site (SequenceAverages.N0 T)) : |g x| ≤ 1 := by
    simp only [g, indB]
    split_ifs <;> simp
  have hvs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1 → v x = 0 := by
    intro x hx
    rw [hsz] at hx
    change Ad (F.gauge x)⁻¹ (w x) = 0
    simp [w, blkPart_supp S.toDomSeq z.2 f x hx, Ad]
  have hF : A w = FL T U (Wf T U) D h w := by
    have hG : G = Gp' T.toDomSeq U (Wf T U) D := by
      simp only [G, scalarCubeOp, dite_eq_left hq]
      rfl
    change (H * G * H) w = _
    rw [hG]
    rfl
  have hnorm (x : Site (SequenceAverages.N0 T)) : hs2 (hmul g (A w) x) =
      hs2 (hmul g (FL T V (Wf T V) D h v) x) := by
    rw [hF, FL_gauge (T := T) D U V F.gauge F.inverse_cov h w]
    change hs2 ((g x : ℂ) • Ad (F.gauge x) (FL T V (Wf T V) D h v x)) = _
    rw [← Ad_smul, hs2_Ad_unitary (F.unitary x)]
    rfl
  have hnormv : Real.sqrt (∑ x, hs2 (v x)) = nrm2 S f z := by
    have he (x : Site (SequenceAverages.N0 T)) : hs2 (v x) = hs2 (w x) :=
      hs2_Ad_unitary (SupportCont.unitary_inv (F.unitary x)) _
    simp only [he]
    exact norm_blkPart z f
  have hv := L2_F (T := T) F.estimate h hh hyT hzT g zero_le_one hgs hgb hvs
  rw [hnormv, hsy, hsz] at hv
  have hdec : Real.exp (-(δ * T.dF y.1 z.1)) ≤ Real.exp (-(δ * S.dF y.1 z.1)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 z.1) hδ))
  have hz0 := nrm2_nonneg S f z
  change nrm2 S (A w) y ≤ _
  rw [← show Real.sqrt (∑ x, hs2 (hmul g (A w) x)) = nrm2 S (A w) y from
    congrArg Real.sqrt (hmul_indB S.toDomSeq y.1 (A w))]
  change Real.sqrt (∑ x : Site (SequenceAverages.N0 T), hs2 (hmul g (A w) x)) ≤ _
  simp only [hnorm]
  refine hv.trans ?_
  rw [show T.L = S.L from rfl, show Csc T N = Csc S N from rfl]
  simp only [mul_one]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec (by positivity)) (by positivity)).trans_eq ?_
  dsimp only [C, scalarWalkBlockL2]
  rw [show 4 * δ = 2 * δ + 2 * δ by ring, Real.exp_add]
  ring

set_option maxHeartbeats 2300000 in
-- The common weighted norm cancels all intermediate lattice spacings.
/-- Apply an output estimate for the first factor to the complete walk, using
the spacing-weighted block L² estimate on every interior factor. -/
theorem scalar_dirichlet_walk_L2_of_first_bound (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ ρ C₁ C₂ c b : ℝ} (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ))
    (hb : 0 ≤ b) (hbE : scalarWalkInteriorL2Coeff S N δ C₁ C₂ ≤ b)
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * S.dF x.1 z.1)) ≤ c)
    (q : Cube) (l : List Cube) (y : Bp S) (Φ : Form → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hFirst : let H := hCDir (N := N) S hM hR hD q
      let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)
      ∀ v, Φ ((H * G * H) v) ≤ K * ∑ z ∈ ptsB hM hR q,
        Real.exp (-(ρ * S.dF y.1 z.1)) * scalarWalkBlockL2 S v z)
    (f : Form) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR (WalksG.lastCube q l),
      WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y z (Dω z)) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    Φ (WalksG.walkTerm Δ H G q l f) ≤ K * (b * c) ^ l.length *
      ∑ z ∈ ptsB hM hR (WalksG.lastCube q l), Real.exp (-(ρ / 2 * Dω z)) * scalarWalkBlockL2 S f z := by
  classical
  intro H G Δ
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let F (q : Cube) := H q * G q * H q
  let E (q : Cube) := P * (WalksG.Kp Δ (H q) * G q * H q)
  let d (x z : Bp S) := S.dF x.1 z.1
  have hnn (v : Form) (z : Bp S) : 0 ≤ scalarWalkBlockL2 S v z :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg S.L) _) (nrm2_nonneg S v z)
  have hE (r : Cube) : WalksG.FBound (scalarWalkBlockL2 S) d ρ
      (fun v => E r v) (ptsB hM hR r) (fun _ => b) := by
    intro v z
    have h := scalar_dirichlet_interior_L2_blocks hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond hframe r v z
    refine ⟨h.1, fun hz => (h.2 hz).trans ((mul_le_mul_of_nonneg_right hbE
      (Finset.sum_nonneg fun w _ => mul_nonneg (Real.exp_pos _).le (hnn v w))).trans ?_)⟩
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hnn v w)) hb
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρδ (S.dF_nonneg _ _)))
  rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U]
  exact WalksG.walk_bound_phi (pts := ptsB hM hR) (d := d) hnn (fun _ _ => S.dF_nonneg _ _) hρ Φ
    (fun r v => F r v) (fun r v => E r v) hK hb q y hFirst hE hsum l f Dω hDω

set_option maxHeartbeats 2150000 in
-- The first-factor estimate converts the spacing-weighted source block to the value norm.
/-- The block L² estimate of an undifferentiated scalar walk at every length. -/
theorem scalar_dirichlet_walk_value_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ C₂ c b : ℝ} (hδ : 0 < δ) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ))
    (hb : 0 ≤ b) (hbE : scalarWalkInteriorL2Coeff S N δ C₁ C₂ ≤ b)
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(δ / 2 * S.dF x.1 z.1)) ≤ c)
    (q : Cube) (l : List Cube) (y : Bp S) (f : Form) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR (WalksG.lastCube q l),
      WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y z (Dω z)) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    nrm2 S (WalksG.walkTerm Δ H G q l f) y ≤
      (Csc S N * Real.exp (4 * δ) * (S.L : ℝ) ^ S.toDomSeq.sc y.1) * (b * c) ^ l.length *
        ∑ z ∈ ptsB hM hR (WalksG.lastCube q l), Real.exp (-(δ / 2 * Dω z)) * scalarWalkBlockL2 S f z := by
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  exact scalar_dirichlet_walk_L2_of_first_bound hM hR hme heM hD U hM₃ hδ le_rfl hC₁ hLip hC₂ hSecond
    hframe hb hbE hsum q l y (fun v => nrm2 S v y) (by positivity)
    (scalar_dirichlet_value_L2_blocks hM hR hme heM hD U hM₃ hδ.le hframe q · y) f Dω hDω

set_option maxHeartbeats 2150000 in
-- The signed first factor is already bounded from the spacing-weighted block norm.
/-- The first output difference of a concrete scalar walk in block L²,
including the empty walk and both signs. -/
theorem scalar_dirichlet_walk_first_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ C₂ c b : ℝ} (hδ : 0 < δ) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hb : 0 ≤ b) (hbE : scalarWalkInteriorL2Coeff S N δ C₁ C₂ ≤ b)
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(δ / 2 * S.dF x.1 z.1)) ≤ c)
    (s : Bool) (κ : Fin 4) (q : Cube) (l : List Cube) (y : Bp S)
    (f : Form) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR (WalksG.lastCube q l),
      WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y z (Dω z)) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    nrm2 S (Dd s U κ (WalksG.walkTerm Δ H G q l f)) y ≤
      scalarWalkFirstL2Coeff S N δ C₁ * (b * c) ^ l.length *
        ∑ z ∈ ptsB hM hR (WalksG.lastCube q l), Real.exp (-(δ / 2 * Dω z)) * scalarWalkBlockL2 S f z := by
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hK : 0 ≤ scalarWalkFirstL2Coeff S N δ C₁ := by unfold scalarWalkFirstL2Coeff; positivity
  exact scalar_dirichlet_walk_L2_of_first_bound hM hR hme heM hD U hM₃ hδ le_rfl hC₁ hLip hC₂ hSecond
    (fun r hr => ⟨(hframe r hr).choose⟩) hb hbE hsum q l y (fun v => nrm2 S (Dd s U κ v) y) hK
    (scalar_dirichlet_first_L2_blocks hM hR hme heM hD U hM₃ hC₁ hLip hframe s κ q · y) f Dω hDω

set_option maxHeartbeats 2200000 in
-- Use the same weighted chain with the second-output first factor.
/-- The pure second-output block L² bound at every length and for either sign
in each stencil, including first blocks at the retained boundary. -/
theorem scalar_dirichlet_walk_second_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ C₂ c b : ℝ} (hδ : 0 < δ) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hU : ∀ i x W, hs (Ad (U i x) W) ≤ 2 * hs W)
    (hb : 0 ≤ b) (hbE : scalarWalkInteriorL2Coeff S N δ C₁ C₂ ≤ b)
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(7 / 8 * δ / 2 * S.dF x.1 z.1)) ≤ c)
    (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4) (q : Cube) (l : List Cube) (y : Bp S)
    (f : Form) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR (WalksG.lastCube q l),
      WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y z (Dω z)) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    nrm2 S (Dd s U κ (Dd t U ν (WalksG.walkTerm Δ H G q l f))) y ≤
      (2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.toDomSeq.sc y.1) *
        (b * c) ^ l.length * ∑ z ∈ ptsB hM hR (WalksG.lastCube q l),
          Real.exp (-(7 / 8 * δ / 2 * Dω z)) * scalarWalkBlockL2 S f z := by
  have hρ : 0 < 7 / 8 * δ := by positivity
  have hρδ : 7 / 8 * δ ≤ δ := by linarith only [hδ]
  exact scalar_dirichlet_walk_L2_of_first_bound hM hR hme heM hD U hM₃ hρ hρδ hC₁ hLip hC₂ hSecond
    (fun r hr => ⟨(hframe r hr).choose⟩) hb hbE hsum q l y (fun v => nrm2 S (Dd s U κ (Dd t U ν v)) y)
    (by positivity)
    (scalar_dirichlet_second_L2_blocks hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond hframe hU
      s κ t ν q · y) f Dω hDω

end CoreLean.WalkLocal
