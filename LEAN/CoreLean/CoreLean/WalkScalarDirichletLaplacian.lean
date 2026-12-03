import CoreLean.WalkScalarDirichletFirstSup

/-! Pointwise Laplacians of the retained scalar walk factors. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero n] in
private lemma lap_one_eq_signed (U : Config N n) (v : Site n → Mat) (x : Site n) :
    Lap 1 U v x = -(∑ κ : Fin 4, (Dd true U κ v x + Dd false U κ v x)) := by
  rw [← Finset.sum_neg_distrib]
  unfold Lap
  apply Finset.sum_congr rfl
  intro κ _
  change Dbw 1 U κ (Dfw 1 U κ v) x = -(Dfw 1 U κ v x + Dbw 1 U κ v x)
  have he : Ad (U κ (x - unit n κ))⁻¹ (Ad (U κ (x - unit n κ)) (v x)) = v x := by
    rw [← Ad_mul, inv_mul_cancel, Ad_one]
  simp only [Dbw, Dfw, inv_one, one_smul, Config.val,
    Bool.false_eq_true, ite_false, sub_add_cancel, Ad_sub, he]
  abel

variable {S : SeqDom} [NeZero N]
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

noncomputable def scalarWalkLapCoeff (S : SeqDom) (N : ℕ) (δ α C₁ C₂ : ℝ) : ℝ :=
  max 0 (Real.sqrt N * max (Cuw2 S S N δ α C₁ C₂) (8 * Cuw1 S S N δ α C₁ 0))

set_option maxHeartbeats 5100000 in
-- Outside the clip the output stencil lies at scale zero, so the first-difference bound suffices.
/-- The Laplacian of the retained scalar factor has order zero
in every output block, including the exterior fine stencil. -/
theorem scalar_dirichlet_factor_lap_sup (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    {y y' x : Fine} (hy : y ∈ ptsQ hM hR (q := q)) (hy' : y' ∈ ptsQ hM hR (q := q))
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (f : Fine → Mat) (hf : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc y') y' → f z = 0)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ z, ‖f z‖ ≤ B) :
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    ‖Lap 1 U ((H * K * H) f) x‖ ≤ scalarWalkLapCoeff S N δ α C₁ C₂ *
      Real.exp (-(7 / 8 * δ * S.dF y y')) * B := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  let V := cfgX (truncD T D F.field)
  let u := F.gauge
  let v := SFCov.AdL0 T (fun z => (u z)⁻¹) f
  let m₁ := mh1 hM hR (q := q) C₁
  let m₂ := mh2 hM hR (q := q) C₁ C₂
  let R := Real.exp (-(7 / 8 * δ * S.dF y y'))
  obtain ⟨hyT, hsy⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hy'T, hsy'⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy'
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc y' = _ at hsy'
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y := by rw [hsy]; exact hx
  change ‖Lap 1 U ((H * K * H) f) x‖ ≤ _
  by_cases hD_x : x ∈ D
  swap
  · have hx₀ : T.toDomSeq.sc x = 0 := by
      by_contra hn
      have hx' : 1 ≤ T.toDomSeq.sc x := by omega
      have ht : T.ef x ∈ T.Ω 1 := T.mem_toDomSeq_Ω.mp ((T.toDomSeq.mem_iff x 1).2 hx')
      exact hD_x ((hW.hwide x ht).1)
    have hsc : S.toDomSeq.sc y = 0 := by
      let x₀ : Site (SequenceAverages.N0 T) := x
      let y₀ : Site (SequenceAverages.N0 T) := y
      have hbc : bc T.toDomSeq x₀ = y₀ := bc_of_mem_blk T.toDomSeq hyT hxT
      have hsc₀ : T.toDomSeq.sc (bc T.toDomSeq x₀) = T.toDomSeq.sc x₀ := sc_bc T.toDomSeq x₀
      exact hsy.symm.trans ((congrArg T.toDomSeq.sc hbc.symm).trans (hsc₀.trans hx₀))
    let c := Real.sqrt N * Cuw1 S S N δ α C₁ 0 * R * B
    have hgrad (b : Bool) (κ : Fin 4) : ‖Dd b U κ ((H * K * H) f) x‖ ≤ c := by
      have b := (scalar_dirichlet_factor_first_sup hM hR hme heM hD U hM₃ hq hC₁ hLip F hbond
        b κ hy hy' hx f hf hB hfB).1
      rwa [hsc] at b
    rw [lap_one_eq_signed, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 4, (c + c) := Finset.sum_le_sum fun κ _ =>
        (norm_add_le _ _).trans (add_le_add (hgrad true κ) (hgrad false κ))
      _ = (Real.sqrt N * (8 * Cuw1 S S N δ α C₁ 0)) * R * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)).trans
          (le_max_right 0 _)) (Real.exp_pos _).le) hB
  have hK : K = Gp' T.toDomSeq U (Wf T U) D := by
    simp only [K, scalarCubeOp, dite_eq_left hq]
    rfl
  have hG : H * K * H = FL T U (Wf T U) D h := by rw [hK]; rfl
  have hh (z : Fine) : |h z| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg h₀).trans_le h₁
  have hvs (z : Fine) (hz : z ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y') : v z = 0 := by
    rw [hsy'] at hz
    change Ad (u z)⁻¹ (f z) = 0
    simp [hf z hz, Ad]
  have hv (z : Fine) : hs (v z) ≤ B := by
    change hs (Ad (u z)⁻¹ (f z)) ≤ B
    rw [hs_Ad_unitary (SupportCont.unitary_inv (F.unitary z))]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hfB z)
  have hb := units_i_lap (T := T) F.estimate h hh (m1 := m₁) (m2 := m₂) hyT hy'T hxT hD_x
    (fun i => dir_cutoff_first hM hR hD hC₁ hLip q x i)
    (dir_cutoff_second hM hR hD hC₁ hLip hC₂ hSecond q x
      (scalarCubeDir_subset hM hR hme heM hD q hD_x)) hB hvs hv
  have hval : Lap 1 U ((H * K * H) f) x = Ad (u x) (Lap 1 V (FL T V (Wf T V) D h v) x) := by
    rw [hG]
    exact (congrArg (fun g => Lap 1 U g x) (FL_gauge (T := T) D U V u F.inverse_cov h f)).trans
      (Lap_gauge_at U V u x
        (fun i => ⟨hbond i x (mem_nearD_of_mem hD_x), hbond i _ (mem_nearD_sub hD_x i)⟩) _)
  obtain ⟨hCv, hCg⟩ := consts_nonneg (N := N) F.estimate
  have hCu : Cu2 T N δ α m₁ m₂ (T.toDomSeq.sc y) ≤ Cuw2 S S N δ α C₁ C₂ := by
    rw [hsy]
    exact Cu2_le hM hR T rfl q δ α C₁ C₂ hC₂ hCv hCg (ptsQ_scale hM hR hqt hM₃ hy).2
  have hCu₀ : 0 ≤ Cuw2 S S N δ α C₁ C₂ := by
    have hCd := CDel_nonneg (N := N) T F.estimate.hδ0 hCv
    have hC : 0 ≤ max C₁ 3 := le_max_of_le_left hC₁
    change 0 ≤ Cuw2 T S N δ α C₁ C₂
    unfold Cuw2
    positivity
  have he : Real.exp (-(7 / 8 * δ * T.dF y y')) ≤ R :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y') (by have := F.estimate.hδ0.le; positivity)))
  rw [hval, SupportCont.opNorm_Ad_unitary (F.unitary x)]
  refine (opNorm_le_sqrt_mul_hs _).trans ?_
  calc
    _ ≤ Real.sqrt N * (Cuw2 S S N δ α C₁ C₂ * R * B) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hCu he (Real.exp_pos _).le hCu₀) hB)) (Real.sqrt_nonneg _)
    _ = (Real.sqrt N * Cuw2 S S N δ α C₁ C₂) * R * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)).trans
        (le_max_right 0 _)) (Real.exp_pos _).le) hB

set_option maxHeartbeats 3900000 in
-- The source is split into blocks before applying the one-block Laplacian estimate.
/-- The Laplacian of the first retained scalar factor has an
order-zero block kernel. -/
theorem scalar_dirichlet_first_lap_sup_blocks (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (q : Cube) (f : Fine → Mat) (y : Bp S) :
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    nrmB S (Lap 1 U ((H * K * H) f)) y ≤
      scalarWalkLapCoeff S N δ α C₁ C₂ * ∑ z ∈ ptsB hM hR q,
        Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S f z := by
  classical
  dsimp only
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let A : Op := LapL S U * (H * K * H)
  let c := scalarWalkLapCoeff S N δ α C₁ C₂
  let I := ptsB hM hR q
  have hAeq (v : Fine → Mat) : A v = Lap 1 U ((H * K * H) v) := by
    funext x
    exact LapL_apply S U ((H * K * H) v) x
  have hrhs : 0 ≤ c * ∑ z ∈ I, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S f z :=
    mul_nonneg (le_max_left _ _) (Finset.sum_nonneg fun z _ =>
      mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  rw [← hAeq f]
  apply nrmB_le_of hrhs
  intro x hx
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hz : A f = 0 := by simp [A, hH]
    simpa only [hz, Pi.zero_apply, norm_zero] using hrhs
  by_cases hy : y ∈ I
  swap
  · have hz : A f x = 0 := by
      rw [hAeq f, lap_one_eq_signed U ((H * K * H) f) x]
      have h (b : Bool) (κ : Fin 4) : Dd b U κ ((H * K * H) f) x = 0 :=
        derivative_cutoff_out hM hR hD U b κ q y hy (K (H f)) hx
      rw [Finset.sum_eq_zero (fun κ _ => by rw [h true κ, h false κ, add_zero]), neg_zero]
    simpa only [hz, norm_zero] using hrhs
  obtain ⟨F, hbond⟩ := hframe q hq
  have hA (z : Bp S) (hz : z ∉ I) : A (blkPart S.toDomSeq z.1 f) = 0 := by
    change LapL S U (H (K (H (blkPart S.toDomSeq z.1 f)))) = 0
    rw [cutoff_blkPart_zero hM hR hD q z hz f, map_zero, map_zero, map_zero]
  rw [apply_of_supported_blocks A f I hA, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  have hbd (w : Fine) : ‖blkPart S.toDomSeq z.1 f w‖ ≤ nrmB S f z :=
    (norm_blkPart_le S z f w).trans (blkPart_nrmB_le S z f)
  change ‖LapL S U ((H * K * H) (blkPart S.toDomSeq z.1 f)) x‖ ≤ _
  rw [LapL_apply]
  have hh := scalar_dirichlet_factor_lap_sup hM hR hme heM hD U hM₃ hq hC₁ hLip hC₂ hSecond
    F (hW q hq) hbond ((mem_ptsB hM hR).mp hy) ((mem_ptsB hM hR).mp hz) hx
    (blkPart S.toDomSeq z.1 f) (blkPart_supp S.toDomSeq z.2 f) (nrmB_nonneg _ _) hbd
  exact hh.trans_eq (by dsimp only [c]; ring)

set_option maxHeartbeats 5700000 in
-- The two output operators use the same convolution of the retained scalar factors.
/-- The signed first differences and the Laplacian of a retained
scalar walk satisfy the pointwise estimates at every length. -/
theorem scalar_dirichlet_walk_first_and_lap_pointwise (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B_w : ℝ} (hα : 0 ≤ α) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hB_w : 0 ≤ B_w) (hcoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B_w)
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (s : Bool) (κ : Fin 4) (q : Cube) (l : List Cube) (y y' : Bp S)
    (f : Fine → Mat) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 → f x = 0)
    {A : ℝ} (hA : 0 ≤ A) (hfA : ∀ x, ‖f x‖ ≤ A) (Dω : ℝ)
    (hDω : WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y y' Dω) :
    let H := hCDir (N := N) S hM hR hD
    let K := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let v := WalksG.walkTerm Δ H K q l f
    let b := B_w / (S.L : ℝ) ^ S.mM
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let R := (b * c) ^ l.length * Real.exp (-(7 / 8 * dsf0 S / 2 * Dω)) * A
    nrmB S (Dd s U κ v) y ≤ (Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ (S.toDomSeq.sc y.1)) * R ∧
      nrmB S (Lap 1 U v) y ≤ scalarWalkLapCoeff S N (dsf0 S) α C₁ C₂ * R := by
  classical
  dsimp only
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD
  let K := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let F (q : Cube) := H q * K q * H q
  let E (q : Cube) := P * (WalksG.Kp Δ (H q) * K q * H q)
  let d (x z : Bp S) := S.dF x.1 z.1
  let δ := dsf0 S
  let ρ := 7 / 8 * δ
  let b := B_w / (S.L : ℝ) ^ S.mM
  let c := (S.toContSeq).c1 (7 / 16) δ
  let R := (b * c) ^ l.length * Real.exp (-(ρ / 2 * Dω)) * A
  have hδ : 0 < δ := dsf0_pos S
  have hρ : 0 < ρ := mul_pos (by norm_num) hδ
  have hb : 0 ≤ b := div_nonneg hB_w (pow_nonneg (Nat.cast_nonneg S.L) _)
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hE (z : Cube) : WalksG.FBound (nrmB S) d ρ
      (fun v => E z v) (ptsB hM hR z) (fun _ => b) :=
    (scalar_dirichlet_walk_block_factors hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
      (fun z hz => ⟨(hframe z hz).choose⟩) hB_w hcoef z).2
  let D' (z : Bp S) := if z = y' then Dω else 0
  have hLow (z : Bp S) (hz : z ∈ ptsB hM hR (WalksG.lastCube q l)) :
      WalksG.IsLow (ptsB hM hR) d l y z (D' z) := by
    by_cases he : z = y'
    · subst z
      simpa only [D', ite_true] using hDω
    · have hl := WalksG.IsLow_nonpos (pts := ptsB hM hR) (d := d)
        (fun x z => S.dF_nonneg x.1 z.1) l y z (D₀ := 0) le_rfl
      simpa only [D', ite_eq_right he] using hl
  have hsumF : (∑ z ∈ ptsB hM hR (WalksG.lastCube q l), Real.exp (-(ρ / 2 * D' z)) * nrmB S f z) ≤
      Real.exp (-(ρ / 2 * Dω)) * A := by
    let M := Real.exp (-(ρ / 2 * Dω)) * A
    have hM₀ : 0 ≤ M := mul_nonneg (Real.exp_pos _).le hA
    calc
      _ ≤ ∑ z ∈ ptsB hM hR (WalksG.lastCube q l), if z = y' then M else 0 := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases he : z = y'
        · subst z
          simp only [D', ite_true]
          exact mul_le_mul_of_nonneg_left (nrmB_le_of hA fun x _ => hfA x) (Real.exp_pos _).le
        · have hzero : nrmB S f z = 0 := by
            refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
            have hn : x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 := fun hy =>
              he (Subtype.ext ((bc_of_mem_blk S.toDomSeq z.2 hx).symm.trans
                (bc_of_mem_blk S.toDomSeq y'.2 hy)))
            rw [hf x hn, norm_zero]
          rw [hzero, mul_zero, ite_eq_right he]
      _ ≤ _ := by
        rw [Finset.sum_ite_eq']
        by_cases hz : y' ∈ ptsB hM hR (WalksG.lastCube q l)
        · simpa only [ite_eq_left hz] using (le_rfl : M ≤ M)
        · simpa only [ite_eq_right hz] using hM₀
  have hbound (Φ : (Fine → Mat) → ℝ) (J : ℝ) (hJ : 0 ≤ J)
      (hF : ∀ v, Φ (F q v) ≤ J * ∑ z ∈ ptsB hM hR q, Real.exp (-(ρ * d y z)) * nrmB S v z) :
      Φ (F q (WalksG.applyE (fun z v => E z v) l f)) ≤ J * R := by
    have h := WalksG.walk_bound_phi (pts := ptsB hM hR) (d := d)
      (fun v z => nrmB_nonneg v z) (fun x z => S.dF_nonneg x.1 z.1) hρ Φ
      (fun q v => F q v) (fun q v => E q v) hJ hb q y hF hE (hsum_inst S hsum) l f D' hLow
    exact h.trans ((mul_le_mul_of_nonneg_left hsumF (mul_nonneg hJ (pow_nonneg (mul_nonneg hb hc) _))).trans_eq
      (by dsimp only [R]; ring))
  have hCw := scalar_walk_first_sup_coeff_nonneg S N (S.toDomSeq.sc y.1) hδ.le hα hC₁
  rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U]
  refine ⟨hbound (fun v => nrmB S (Dd s U κ v) y) _ (mul_nonneg (Real.sqrt_nonneg _) hCw)
    (fun v => scalar_dirichlet_first_Dd_sup_blocks hM hR hme heM hD U hM₃ hC₁ hLip hframe s κ q v y hCw),
    hbound (fun v => nrmB S (Lap 1 U v) y) _ (le_max_left _ _)
      (fun v => scalar_dirichlet_first_lap_sup_blocks hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond hframe hW q v y)⟩

end CoreLean.WalkLocal
