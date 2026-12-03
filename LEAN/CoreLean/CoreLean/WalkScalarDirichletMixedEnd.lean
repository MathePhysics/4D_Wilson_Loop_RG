import CoreLean.WalkClippedScalarMixed
import CoreLean.WalkUnitsSecG

/-! The source derivative of the last factor of a retained scalar walk. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds SFBox SequenceOperators CompressedInverse

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- A source difference on the enlarged source block cannot enter a
retained factor whose cutoff misses that block and its stencil. -/
theorem scalar_dirichlet_cutoff_source_Dd_zero (U : Config N (SequenceAverages.N0 S))
    {q : Cube} {y : Fine} (hy : y ∈ detB S.toDomSeq) (hyq : y ∉ ptsQt hM hR (q := q))
    {f : Fine → Mat}
    (hf : ∀ x, (S.L : ℝ) ^ S.toDomSeq.sc y ≤ (Blocks.dinf x y : ℝ) → f x = 0)
    (b : Bool) (ν : Fin 4) :
    hmul (hWDir S hM hR hD q) (Dd b U ν f) = 0 := by
  have ht := hmulD_zero_of_not_ptsQt hM hR (q := q) U hy hyq hf b ν
  funext x
  by_cases hx : hWDir S hM hR hD q x = 0
  · simp [hmul, hx]
  have hcut : (hW S hM hR q x : ℂ) ≠ 0 := by
    exact_mod_cast dir_cutoff_ne_zero hM hR hD hx
  have hval : (hW S hM hR q x : ℂ) • Dd b U ν f x = 0 := congrFun ht x
  have hzero := (smul_eq_zero.mp hval).resolve_left hcut
  simp [hmul, hzero]

/-- The retained cutoff oscillation within a block is bounded by the
first-difference constant times the block spacing. -/
lemma dirichlet_cutoff_osc_in_block {q : Cube} {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ a b, |prof a - prof b| ≤ C * |a - b|) {y x z : Fine}
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (hz : z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
    |hWDir S hM hR hD q x - hWDir S hM hR hD q z| ≤
      mh1 hM hR (q := q) C * (S.L : ℝ) ^ S.toDomSeq.sc y := by
  have hd : Blocks.dinf x z ≤ S.L ^ S.toDomSeq.sc y := by
    have ht := Blocks.dinf_triangle x y z
    rw [Blocks.dinf_comm y z] at ht
    have hwidth := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc y)
    have h₁ := dinf_le_half S hx
    have h₂ := dinf_le_half S hz
    omega
  have hK : 0 ≤ (776 * max C 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 := by
    have := (WalkBridge.toScales S hM hR).s_pos q.1
    have : 0 ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  refine (hWDir_lip S hM hR hD hC hLip q x z).trans ?_
  have hdR : (Blocks.dinf x z : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hdR (eta_pos (k := S.k) S.Lpos).le) hK).trans_eq ?_
  simp only [mh1]
  ring

/-- The scalar commutator factor and its frame have the same
Hilbert–Schmidt norm at a retained site. -/
theorem scalar_dirichlet_commE_frame_at (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ : ℝ}
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    {y x : Fine} (hy : y ∈ ptsQ hM hR (q := q))
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) (hxR : S.ef x ∈ ΩD) (f : Fine → Mat) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    let h := hWDir S hM hR hD q
    let V := cfgX (truncD T D F.field)
    let v := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) f
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
    let E := piD (S.ef ⁻¹' ΩD) * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K * H)
    let E' x := commE T.toDomSeq V (Wf T V) h x (Gp' T.toDomSeq V (Wf T V) D (hmul h v))
    hs2 (E f x) = hs2 (E' x) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let spec := cubeLoc hM hR hme heM (r := 0) hqt
  let T := cubeT hM hR hqt hme heM
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let V := cfgX (truncD T D F.field)
  let P : Module.End ℂ (Fine → Mat) := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  let E := P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K * H)
  have hK : K = Gp' T.toDomSeq U (Wf T U) D := by
    simp only [K, scalarCubeOp, dite_eq_left hq]
    rfl
  have hbx : bc S.toDomSeq x = y := bc_of_mem_blk S.toDomSeq (Finset.mem_filter.1 hy).1 hx
  have hxD : x ∈ D := by
    change x ∈ scalarCubeDir (S := S) hM hR hme heM hD q
    simp only [scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
    exact ⟨hxR, ptsQ_mem_cubeD hM hR hqt hme heM hM₃ hy hbx⟩
  have hsc : spec.toSeqDom.toDomSeq.sc x = S.toDomSeq.sc x :=
    sc_local_eq spec fun n => agree hR hme heM (by norm_num)
      (isWalkCube_of_InD hM hR hqt) x
      ((near_of_ptsQ hM hR hqt hM₃ hy hbx).trans
        (by push_cast; linarith [sM_pos (S := S) q.1])) n
  have hE : E f x = commE S.toDomSeq U (Wf S U) h x
      (Gp' T.toDomSeq U (Wf T U) D (hmul h f)) := by
    change P ((WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K * H) f) x = _
    have hxR' : x ∈ S.ef ⁻¹' ΩD := hxR
    rw [piD_apply, ite_eq_left hxR', hK]
    rfl
  have hframe := E_gauge_hs spec D U V F.gauge F.unitary
    F.inverse_cov F.locality F.operator_cov h hsc hxD f
  change hs2 (E f x) = _
  rw [hE]
  exact hframe

/-- The retained scalar commutator factor is isometric to its frame
in the weighted squared L² norm. -/
theorem scalar_dirichlet_commE_frame_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ : ℝ}
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    {y : Fine} (hy : y ∈ ptsQ hM hR (q := q))
    (g : Fine → ℝ) (hg : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y) y → g x = 0)
    (hgR : ∀ x, g x ≠ 0 → S.ef x ∈ ΩD) (f : Fine → Mat) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    let h := hWDir S hM hR hD q
    let V := cfgX (truncD T D F.field)
    let v := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) f
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
    let E := piD (S.ef ⁻¹' ΩD) * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K * H)
    let E' x := commE T.toDomSeq V (Wf T V) h x (Gp' T.toDomSeq V (Wf T V) D (hmul h v))
    (∑ x, hs2 (hmul g (E f) x)) = ∑ x, hs2 (hmul g E' x) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro x _
  by_cases hxg : g x = 0
  · simp only [hmul, hxg, Complex.ofReal_zero, zero_smul]
  have hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y := not_not.mp (fun hn => hxg (hg x hn))
  have hframe := scalar_dirichlet_commE_frame_at hM hR hme heM hD U hM₃ hq F hy hx (hgR x hxg) f
  simp only [hmul, RegularAverages.hs2_smul]
  exact congrArg (fun r : ℝ => ‖(g x : ℂ)‖ ^ 2 * r) hframe

set_option maxHeartbeats 4700000 in
/-- A source derivative of the retained last factor costs one inverse
spacing and one inverse large-block size. Both signs use the same
estimate, with the weight supported on the retained part of the block. -/
theorem scalar_dirichlet_walk_end_Dd_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (ν : Fin 4)
    {y y' : Fine} (hy : y ∈ ptsQ hM hR (q := q)) (hy' : y' ∈ ptsQ hM hR (q := q))
    (g : Fine → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y) y → g x = 0)
    (hgR : ∀ x, g x ≠ 0 → S.ef x ∈ ΩD) (hgB : ∀ x, |g x| ≤ B)
    {f : Fine → Mat} (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y') y' → f x = 0) :
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let E := piD (S.ef ⁻¹' ΩD) * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K * H)
    Real.sqrt (∑ x, hs2 (hmul g (E (Dd b U ν f)) x)) ≤
      B * Csc S N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) * KED S C₁ C₂ N *
        ((S.L : ℝ) ^ S.toDomSeq.sc y)⁻¹ * Real.exp (-(δ * S.dF y y')) *
        Real.sqrt (∑ x, hs2 (f x)) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let V := cfgX (truncD T D F.field)
  let u := F.gauge
  let v := SFCov.AdL0 T (fun z => (u z)⁻¹) f
  let G := Gp' T.toDomSeq V (Wf T V) D
  let a' := Dd b V ν v
  let P : Module.End ℂ (Fine → Mat) := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  let E := P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K * H)
  let E' (x : Fine) := commE T.toDomSeq V (Wf T V) h x (G (hmul h a'))
  have hGa := clipped_scalar_source_in_frame (T := T) D U F hbond h b ν f
  have hout : (∑ x, hs2 (hmul g (E (Dd b U ν f)) x)) = ∑ x, hs2 (hmul g E' x) := by
    exact (scalar_dirichlet_commE_frame_L2 hM hR hme heM hD U hM₃ hq F hy g hg hgR
      (Dd b U ν f)).trans (congrArg
        (fun v => ∑ x, hs2 (hmul g (fun z => commE T.toDomSeq V (Wf T V) h z v) x)) hGa)
  have hin : (∑ x, hs2 (v x)) = ∑ x, hs2 (f x) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← hs_sq, ← hs_sq]
    exact congrArg (· ^ 2) (hs_Ad_unitary (SupportCont.unitary_inv (F.unitary x)) (f x))
  obtain ⟨hyT, hsy⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hy'T, hsy'⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy'
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc y' = _ at hsy'
  let m₁ := mh1 hM hR (q := q) C₁
  let m₂ := mh2 hM hR (q := q) C₁ C₂
  let m₃ := m₁ * (S.L : ℝ) ^ S.toDomSeq.sc y
  have hh (z : Fine) : |h z| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg h₀).trans_le h₁
  have hm₁ : 0 ≤ m₁ := (abs_nonneg _).trans (dir_cutoff_first hM hR hD hC₁ hLip q y 0).1
  have hm₂ : 0 ≤ m₂ := by
    have hC : 0 ≤ max C₁ 3 := le_max_of_le_left hC₁
    dsimp only [m₂, mh2]
    positivity
  have hv (x : Fine) (hx : x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y') : v x = 0 := by
    rw [hsy'] at hx
    change Ad (u x)⁻¹ (f x) = 0
    rw [hf x hx]
    simp [Ad]
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hm₃ : 0 ≤ m₃ := mul_nonneg hm₁ (pow_nonneg hL.le _)
  have hb := L2_ED_on F.estimate h hh
    (fun i z => dir_cutoff_first hM hR hD hC₁ hLip q z i) hm₂
    hm₃
    b ν hyT hy'T (by
      rw [hsy]
      exact fun x hx z hz => dirichlet_cutoff_osc_in_block hM hR hD hC₁ hLip hx hz)
    g hB (by rw [hsy]; exact hg) hgB
    (fun i z hz => dir_cutoff_second hM hR hD hC₁ hLip hC₂ hSecond q z (hgR z hz) i)
    (lam := v) hv
  change Real.sqrt (∑ x, hs2 (hmul g (E (Dd b U ν f)) x)) ≤ _
  rw [hout]
  refine hb.trans ?_
  rw [hin, hsy, hsy', show T.L = S.L from rfl, show Csc T N = Csc S N from rfl]
  let p := (S.L : ℝ) ^ S.toDomSeq.sc y
  let p' := (S.L : ℝ) ^ S.toDomSeq.sc y'
  let k₁ := (776 * max C₁ 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 4 / (S.L : ℝ) ^ S.mM
  have hp : 0 < p := pow_pos hL _
  have hk₁ : m₁ * p ≤ k₁ := mh1_le hM hR q C₁ (ptsQ_scale hM hR hqt hM₃ hy).2
  have hk₁' : m₁ * p' ≤ k₁ := mh1_le hM hR q C₁ (ptsQ_scale hM hR hqt hM₃ hy').2
  have hk₂ : m₂ * p ^ 2 ≤ k₂ := by
    rw [show p ^ 2 = (S.L : ℝ) ^ (2 * S.toDomSeq.sc y) by rw [mul_comm 2, pow_mul]]
    exact mh2_le hM hR q C₁ C₂ hC₂ (ptsQ_scale hM hR hqt hM₃ hy).2
  have hA : 4 * (24 * (S.L : ℝ) * m₁ + m₂ * p) + 4 * N * p⁻¹ * m₃ ≤
      (96 * S.L * k₁ + 4 * k₂ + 4 * N * k₁) * p⁻¹ := by
    rw [show m₃ = m₁ * p from rfl]
    have ha := mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ 96 * (S.L : ℝ) by positivity)
    have hb := mul_le_mul_of_nonneg_left hk₂ (show (0 : ℝ) ≤ 4 by norm_num)
    have hc := mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ 4 * (N : ℝ) by positivity)
    rw [← div_eq_mul_inv (96 * S.L * k₁ + 4 * k₂ + 4 * N * k₁) p]
    apply (le_div_iff₀ hp).2
    calc
      _ = 96 * S.L * (m₁ * p) + 4 * (m₂ * p ^ 2) + 4 * N * (m₁ * p) := by
        field_simp
        ring
      _ ≤ _ := add_le_add (add_le_add ha hb) hc
  have hC : 4 * Csc S N * (1 + m₁ * (S.L : ℝ) ^ 2 * p') ≤
      Csc S N * KFD2 S C₁ := by
    unfold KFD2
    have hc := mul_le_mul_of_nonneg_left hk₁' (show 0 ≤ (S.L : ℝ) ^ 2 by positivity)
    have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
    have hle : 1 + m₁ * (S.L : ℝ) ^ 2 * p' ≤ 1 + (S.L : ℝ) ^ 2 * k₁ := by
      rw [mul_comm m₁, mul_assoc]
      linarith only [hc]
    exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * Csc S N)).trans_eq (by
      dsimp only [k₁]
      ring)
  have hd := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y'
  have hExp := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd F.estimate.hδ0.le))
  have hC₀ : 0 ≤ 4 * Csc S N * (1 + m₁ * (S.L : ℝ) ^ 2 * p') := by
    have hCsc : 0 ≤ Csc S N := by unfold Csc; positivity
    have hp' : 0 ≤ p' := pow_nonneg hL.le _
    positivity
  calc
    _ ≤ ((96 * S.L * k₁ + 4 * k₂ + 4 * N * k₁) * p⁻¹) * B *
        (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) *
          (Csc S N * KFD2 S C₁) * Real.sqrt (∑ x, hs2 (f x))) := by
      have hA₀ : 0 ≤ (96 * S.L * k₁ + 4 * k₂ + 4 * N * k₁) * p⁻¹ :=
        (by positivity : 0 ≤ 4 * (24 * (S.L : ℝ) * m₁ + m₂ * p) + 4 * N * p⁻¹ * m₃).trans hA
      have hExp' := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hExp (Real.exp_pos (δ * (S.L + 2))).le)
        (Real.exp_pos (2 * δ)).le
      have hExp₀ : 0 ≤ Real.exp (2 * δ) *
          (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) := by positivity
      have hY := mul_le_mul hExp' hC hC₀ hExp₀
      exact mul_le_mul (mul_le_mul_of_nonneg_right hA hB)
        (mul_le_mul_of_nonneg_right hY (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (by positivity) hC₀) (Real.sqrt_nonneg _))
        (mul_nonneg hA₀ hB)
    _ = _ := by unfold KED k₁ k₂ p; ring

set_option maxHeartbeats 3000000 in
/-- The commutator estimate without a source difference. Only the
second differences on the support of the output weight are used. -/
theorem scalar_L2_E_on {T : SeqDom} {D : Set (Site (SequenceAverages.N0 T))}
    {X : Form1 N (SequenceAverages.N0 T)} {α η δ : ℝ}
    {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → Matˣ}
    (F : ScalarHyp T X α W η D δ) (h : Site (SequenceAverages.N0 T) → ℝ)
    (hh : ∀ z, |h z| ≤ 1) {m₁ m₂ m₃ : ℝ}
    (hm₁ : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m₁ ∧ |h (z - unit _ μ) - h z| ≤ m₁)
    (hm₂ : 0 ≤ m₂) (hm₃ : 0 ≤ m₃)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hosc : ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
      ∀ z ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, |h x - h z| ≤ m₃)
    (g : Site (SequenceAverages.N0 T) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → g x = 0) (hgB : ∀ x, |g x| ≤ B)
    (hsecond : ∀ μ z, g z ≠ 0 → |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m₂)
    {f : Site (SequenceAverages.N0 T) → Mat}
    (hf : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y' → f x = 0) :
    let V := cfgX X
    let K := Gp' T.toDomSeq V W D (hmul h f)
    let Q := Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) *
      (2 * Csc T N * ((T.L : ℝ) ^ T.toDomSeq.sc y' * T.L * Real.sqrt (∑ x, hs2 (f x))))
    Real.sqrt (∑ x, hs2 (hmul g (fun z => commE T.toDomSeq V W h z K) x)) ≤
      (4 * (24 * T.L * m₁ + m₂ * (T.L : ℝ) ^ T.toDomSeq.sc y) +
        4 * N * ((T.L : ℝ) ^ T.toDomSeq.sc y)⁻¹ * m₃) * B * Q := by
  dsimp only
  let V := cfgX X
  let K := Gp' T.toDomSeq V W D (hmul h f)
  let a := (T.L : ℝ) ^ T.toDomSeq.sc y'
  let n := Real.sqrt (∑ x, hs2 (f x))
  let n' := Real.sqrt (∑ x, hs2 (hmul h f x))
  let e := Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'))
  let Q := e * (2 * Csc T N * (a * T.L * n))
  have hQ : 0 ≤ Q := by
    have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
    dsimp only [Q, e, a, n]
    positivity
  have hn : n' ≤ n := l2_hmul_le h hh f
  have hs (x : Site (SequenceAverages.N0 T))
      (hx : (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf x y' : ℝ)) : hmul h f x = 0 := by
    have hxb : x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y' := by
      intro hmem
      have h₁ := dinf_le_half T hmem
      have h₂ := Blocks.two_half_add_one T.L_odd (T.toDomSeq.sc y')
      have h₃ : T.L ^ T.toDomSeq.sc y' ≤ Blocks.dinf x y' := by exact_mod_cast hx
      omega
    simp [hmul, hf x hxb]
  have hv (w : Site (SequenceAverages.N0 T) → ℝ) (Hw : ℝ) (hHw : 0 ≤ Hw)
      (hws : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → w x = 0) (hwb : ∀ x, |w x| ≤ Hw) :=
    fr_tilde F hy hy' (f := hmul h f) (gg := 0) hs (by simp) w hHw hws hwb
  have hcoeff : 2 * Csc T N * (a * T.L * n') ≤ 2 * Csc T N * (a * T.L * n) := by
    have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by dsimp only [a]; positivity))
      (by positivity)
  refine L2_commE_abs_on F h hm₁ hm₂ hm₃ hy hosc g hB hg hgB hsecond K hQ ?_ ?_
  · intro w Hw hHw hws hwb
    have hb := (hv w Hw hHw hws hwb).1
    simp only [map_zero, add_zero, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero,
      Real.sqrt_zero] at hb
    refine hb.trans ?_
    have hW : 0 ≤ (T.L : ℝ) ^ T.toDomSeq.sc y * Real.exp (2 * δ) *
        Real.exp (-(δ * T.dF y y')) * Hw := by positivity
    refine (mul_le_mul_of_nonneg_left hcoeff hW).trans_eq ?_
    ring
  · intro b μ w Hw hHw hws hwb
    have hb := (hv w Hw hHw hws hwb).2 b μ
    simp only [map_zero, add_zero, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero,
      Real.sqrt_zero] at hb
    refine hb.trans ?_
    change 12 * T.L * (e * Hw) * (2 * Csc T N * (a * T.L * n')) ≤ _
    refine (mul_le_mul_of_nonneg_left hcoeff (by dsimp only [e]; positivity)).trans_eq ?_
    ring

set_option maxHeartbeats 4200000 in
/-- Each intermediate scalar factor has an inverse large-block size
in the L² norms multiplied by the block spacing. -/
theorem scalar_dirichlet_walk_interior_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    {y y' : Fine} (hy : y ∈ ptsQ hM hR (q := q)) (hy' : y' ∈ ptsQ hM hR (q := q))
    (g : Fine → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y) y → g x = 0)
    (hgR : ∀ x, g x ≠ 0 → S.ef x ∈ ΩD) (hgB : ∀ x, |g x| ≤ B)
    {f : Fine → Mat} (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y') y' → f x = 0) :
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let E := piD (S.ef ⁻¹' ΩD) * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K * H)
    let k := (96 * (S.L : ℝ) ^ 2 * (776 * max C₁ 3 * S.L + 3) +
      4 * (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 4 +
      4 * N * (776 * max C₁ 3 * S.L + 3) * S.L) / (S.L : ℝ) ^ S.mM
    (S.L : ℝ) ^ S.toDomSeq.sc y * Real.sqrt (∑ x, hs2 (hmul g (E f) x)) ≤
      B * k * (2 * S.L * Csc S N * Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y'))) *
        ((S.L : ℝ) ^ S.toDomSeq.sc y' * Real.sqrt (∑ x, hs2 (f x))) := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let v := SFCov.AdL0 T (fun z => (F.gauge z)⁻¹) f
  let m₁ := mh1 hM hR (q := q) C₁
  let m₂ := mh2 hM hR (q := q) C₁ C₂
  let p := (S.L : ℝ) ^ S.toDomSeq.sc y
  let p' := (S.L : ℝ) ^ S.toDomSeq.sc y'
  let m₃ := m₁ * p
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hp : 0 < p := pow_pos hLp _
  have hp' : 0 ≤ p' := pow_nonneg hLp.le _
  have hout := scalar_dirichlet_commE_frame_L2 hM hR hme heM hD U hM₃ hq F hy g hg hgR f
  rw [hout]
  obtain ⟨hyT, hsy⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hy'T, hsy'⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy'
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc y' = _ at hsy'
  have hh (z : Fine) : |h z| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg h₀).trans_le h₁
  have hm₁ : 0 ≤ m₁ := (abs_nonneg _).trans (dir_cutoff_first hM hR hD hC₁ hLip q y 0).1
  have hm₂ : 0 ≤ m₂ := by dsimp only [m₂, mh2]; positivity
  have hv (x : Fine) (hx : x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y') : v x = 0 := by
    rw [hsy'] at hx
    change Ad (F.gauge x)⁻¹ (f x) = 0
    simp [hf x hx, Ad]
  have hin : (∑ x, hs2 (v x)) = ∑ x, hs2 (f x) :=
    Finset.sum_congr rfl fun x _ => hs2_Ad_unitary (SupportCont.unitary_inv (F.unitary x)) (f x)
  have hb := scalar_L2_E_on (T := T) F.estimate h hh (m₁ := m₁)
    (fun i z => dir_cutoff_first hM hR hD hC₁ hLip q z i) hm₂ (mul_nonneg hm₁ hp.le)
    hyT hy'T (by rw [hsy]; exact fun x hx z hz => dirichlet_cutoff_osc_in_block hM hR hD hC₁ hLip hx hz)
    g hB (by rw [hsy]; exact hg) hgB
    (fun i z hz => dir_cutoff_second hM hR hD hC₁ hLip hC₂ hSecond q z (hgR z hz) i)
    (f := v) hv
  refine (mul_le_mul_of_nonneg_left hb hp.le).trans ?_
  rw [hin, hsy, hsy', show T.L = S.L from rfl, show Csc T N = Csc S N from rfl]
  let k₁ := (776 * max C₁ 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 4 / (S.L : ℝ) ^ S.mM
  let k := 96 * (S.L : ℝ) * k₁ + 4 * k₂ + 4 * N * k₁
  let A := 4 * (24 * (S.L : ℝ) * m₁ + m₂ * p) + 4 * N * p⁻¹ * m₃
  have hA : 0 ≤ A := by dsimp only [A, m₃]; positivity
  have hk₁ : m₁ * p ≤ k₁ := mh1_le hM hR q C₁ (ptsQ_scale hM hR hqt hM₃ hy).2
  have hk₂ : m₂ * p ^ 2 ≤ k₂ := by
    rw [show p ^ 2 = (S.L : ℝ) ^ (2 * S.toDomSeq.sc y) by rw [mul_comm 2, pow_mul]]
    exact mh2_le hM hR q C₁ C₂ hC₂ (ptsQ_scale hM hR hqt hM₃ hy).2
  have hk : p * A ≤ k := by
    have ha := mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ 96 * (S.L : ℝ) by positivity)
    have hb := mul_le_mul_of_nonneg_left hk₂ (show (0 : ℝ) ≤ 4 by norm_num)
    have hc := mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ 4 * (N : ℝ) by positivity)
    calc
      _ = 96 * S.L * (m₁ * p) + 4 * (m₂ * p ^ 2) + 4 * N * (m₁ * p) := by
        dsimp only [A, m₃]
        field_simp
        ring
      _ ≤ _ := add_le_add (add_le_add ha hb) hc
  have hk₀ := (mul_nonneg hp.le hA).trans hk
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  let e := Real.exp (2 * δ)
  let eT := Real.exp (-(δ * T.dF y y'))
  let eS := Real.exp (-(δ * S.dF y y'))
  let n := Real.sqrt (∑ x, hs2 (f x))
  let c := 2 * S.L * Csc S N * e
  have hExp : eT ≤ eS := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
    (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y') F.estimate.hδ0.le))
  have hc : 0 ≤ c := by dsimp only [c, e]; positivity
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  calc
    _ = (p * A) * B * (c * eT * (p' * n)) := by dsimp only [A, c, e, eT, p, p', n]; ring
    _ ≤ k * B * (c * eS * (p' * n)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hk hB)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hc) (mul_nonneg hp' hn))
        (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (mul_nonneg hp' hn))
        (mul_nonneg hk₀ hB)
    _ = _ := by dsimp only [k, k₁, k₂, c, e, eS, p', n]; ring

end CoreLean.WalkLocal
