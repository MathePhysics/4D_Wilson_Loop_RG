import CoreLean.WalkScalarDirichletKernel
import CoreLean.WalkScalarDirichletTerms
import CoreLean.WalksGL1

/-! Block bounds for the end and interior factors of retained scalar walks. -/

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

private lemma cutoff_block_mem (q : Cube) {x : Fine} (hx : hWDir S hM hR hD q x ≠ 0) :
    (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q := by
  classical
  apply (mem_ptsB hM hR).mpr
  exact Finset.mem_filter.mpr ⟨bc_mem_detB S x, x, rfl, x,
    by rw [dinf_self'' S]; omega, dir_cutoff_ne_zero hM hR hD hx⟩

set_option maxHeartbeats 3700000 in
-- The two sets of block bounds use the same clipped inverse at dependent indices.
/-- The first scalar factor gains two spacings and each remaining
factor costs an inverse large-block size. The convolution is restricted
to the blocks of the corresponding cube. -/
theorem scalar_dirichlet_walk_block_factors (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hB : 0 ≤ B) (hCoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B) :
    let P : Module.End ℂ (Fine → Mat) := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let d := fun (y z : Bp S) => S.dF y.1 z.1
    let ρ := 7 / 8 * dsf0 S
    ∀ q : Cube,
      WalksG.FBound (nrmB S) d ρ (fun f => (H q * G q * H q) f) (ptsB hM hR q)
        (fun y => max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1)) ∧
      WalksG.FBound (nrmB S) d ρ (fun f => (P * (WalksG.Kp Δ (H q) * G q * H q)) f)
        (ptsB hM hR q) (fun _ => B / (S.L : ℝ) ^ S.mM) := by
  classical
  dsimp only
  intro q
  let P : Module.End ℂ (Fine → Mat) := piD (S.ef ⁻¹' ΩD)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let I := ptsB hM hR q
  let ρ := 7 / 8 * dsf0 S
  let b := B / (S.L : ℝ) ^ S.mM
  let k := max 0 (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM)
  have hMpos : 0 < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hLpos : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hb : 0 ≤ b := div_nonneg hB hMpos.le
  have hk : k ≤ b := max_le hb (div_le_div_of_nonneg_right hCoef hMpos.le)
  let ν (f : Fine → Mat) (z : Fine) :=
    if hz : z ∈ detB S.toDomSeq then nrmB S f ⟨z, hz⟩ else 0
  have hν (f : Fine → Mat) (z : Bp S) : ν f z.1 = nrmB S f z := by
    simp only [ν, dite_eq_left z.2]
  have hν₀ (f : Fine → Mat) (z : Fine) : 0 ≤ ν f z := by
    dsimp only [ν]
    split_ifs
    · exact nrmB_nonneg _ _
    · exact le_rfl
  have hνf (f : Fine → Mat) (x : Fine) : ‖f x‖ ≤ ν f (bc S.toDomSeq x) := by
    rw [hν f ⟨_, bc_mem_detB S x⟩]
    exact norm_le_nrmB f ⟨_, bc_mem_detB S x⟩ (mem_blk_bc S x)
  let K (f : Fine → Mat) (y : Bp S) :=
    ∑ z ∈ I, Real.exp (-(ρ * S.dF y.1 z.1)) * nrmB S f z
  have hK (f : Fine → Mat) (y : Bp S) : 0 ≤ K f y :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  constructor
  · intro f y
    let T := (H q * G q * H q) f
    let c := max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1)
    have hc : 0 ≤ c := mul_nonneg (le_max_left _ _) (pow_nonneg hLpos.le _)
    have hAt (x : Fine) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
        ‖T x‖ ≤ c * K f y := by
      by_cases hcut : hWDir S hM hR hD q x = 0
      · change ‖(hWDir S hM hR hD q x : ℂ) • (G q (H q f) x)‖ ≤ _
        simpa only [hcut, Complex.ofReal_zero, zero_smul, norm_zero] using mul_nonneg hc (hK f y)
      have hq : (toDomainsDirichlet S hM hR hD).InD q := by
        by_contra hn
        exact hcut (by rw [hWDir, PartitionUnity.Domains.hpu, ite_eq_right hn])
      obtain ⟨F⟩ := hframe q hq
      have he := clipped_scalar_first_factor hM hR hme heM hD U hq F f (ν f)
        (hν₀ f) (hνf f) x hcut
      have hbc := bc_of_mem_blk S.toDomSeq y.2 hx
      have hsc : S.toDomSeq.sc x = S.toDomSeq.sc y.1 := by rw [← hbc, sc_bc]
      dsimp only at he
      rw [hbc, hsc, sum_ptsQ_eq hM hR] at he
      simp only [hν] at he
      let Tq := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      have hG : G q = Gp' Tq.toDomSeq U (Wf Tq U) (scalarCubeDir (S := S) hM hR hme heM hD q) := by
        simp only [G, scalarCubeOp, dite_eq_left hq]
        rfl
      change ‖hmul (hWDir S hM hR hD q) (G q (hmul (hWDir S hM hR hD q) f)) x‖ ≤ _
      rw [hG]
      exact he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hLpos.le _)) (hK f y))
    refine ⟨?_, fun _ => nrmB_le_of (mul_nonneg hc (hK f y)) hAt⟩
    intro hy
    refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
    have hz : hWDir S hM hR hD q x = 0 := by
      by_contra hne
      have hh := cutoff_block_mem hM hR hD q hne
      apply hy
      rwa [show (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y from
        Subtype.ext (bc_of_mem_blk S.toDomSeq y.2 hx)] at hh
    change ‖(hWDir S hM hR hD q x : ℂ) • (G q (H q f) x)‖ ≤ 0
    simp only [hz, Complex.ofReal_zero, zero_smul, norm_zero, le_refl]
  · intro f y
    let E := WalksG.Kp Δ (H q) * G q * H q
    let g (x : Fine) := if (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ I then f x else 0
    let μ (z : Fine) := if hz : z ∈ detB S.toDomSeq then
      if (⟨z, hz⟩ : Bp S) ∈ I then nrmB S f ⟨z, hz⟩ else 0 else 0
    have hμ (z : Bp S) : μ z.1 = if z ∈ I then nrmB S f z else 0 := by
      simp only [μ, dite_eq_left z.2]
    have hμ₀ (z : Fine) : 0 ≤ μ z := by
      dsimp only [μ]
      split_ifs
      · exact nrmB_nonneg _ _
      all_goals exact le_rfl
    have hg (x : Fine) : ‖g x‖ ≤ μ (bc S.toDomSeq x) := by
      rw [hμ ⟨_, bc_mem_detB S x⟩]
      dsimp only [g]
      split_ifs
      · exact norm_le_nrmB f ⟨_, bc_mem_detB S x⟩ (mem_blk_bc S x)
      · rw [norm_zero]
    have hH : H q g = H q f := by
      funext x
      change (hWDir S hM hR hD q x : ℂ) • g x = (hWDir S hM hR hD q x : ℂ) • f x
      by_cases hx : hWDir S hM hR hD q x = 0
      · simp only [hx, Complex.ofReal_zero, zero_smul]
      · rw [show g x = f x from ite_eq_left (cutoff_block_mem hM hR hD q hx)]
    have hEg : E g = E f := by
      change WalksG.Kp Δ (H q) (G q (H q g)) = WalksG.Kp Δ (H q) (G q (H q f))
      rw [hH]
    have hSum : (∑ z : Bp S, Real.exp (-(ρ * S.dF y.1 z.1)) * μ z.1) = K f y := by
      dsimp only [K]
      rw [show I = Finset.univ.filter (fun z : Bp S => z ∈ I) by ext z; simp, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro z _
      rw [hμ, mul_ite, mul_zero]
    have hAt (x : Fine) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
        ‖(P * E) f x‖ ≤ if y ∈ I then b * K f y else 0 := by
      have hbc : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y :=
        Subtype.ext (bc_of_mem_blk S.toDomSeq y.2 hx)
      let yx : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
      change yx = y at hbc
      change ‖P (E f) x‖ ≤ _
      rw [show P (E f) x = if x ∈ S.ef ⁻¹' ΩD then E f x else 0 from piD_apply _ _ _]
      by_cases hd : x ∈ S.ef ⁻¹' ΩD
      · rw [ite_eq_left hd]
        have hh := scalar_factor_cubes_profile hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
          hframe q g μ hμ₀ hg x hd
        change ‖E g x‖ ≤ (if yx ∈ I then k *
          ∑ z : Bp S, Real.exp (-(ρ * S.dF yx.1 z.1)) * μ z.1 else 0) at hh
        rw [hEg, hbc, hSum] at hh
        refine hh.trans ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_right hk (hK f y)
        · exact le_rfl
      · rw [ite_eq_right hd, norm_zero]
        split_ifs
        · exact mul_nonneg hb (hK f y)
        · exact le_rfl
    refine ⟨fun hy => le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _),
      fun hy => nrmB_le_of (mul_nonneg hb (hK f y)) fun x hx => ?_⟩
    · have hh := hAt x hx
      rwa [ite_eq_right (show y ∉ I from hy)] at hh
    · have hh := hAt x hx
      rwa [ite_eq_left (show y ∈ I from hy)] at hh

omit [NeZero N] in
set_option maxHeartbeats 2000000 in
/-- The projections on the intermediate factors can be inserted
without changing a retained scalar walk. -/
theorem scalar_dirichlet_walk_apply_with_compression (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (f : Fine → Mat) :
    let P : Module.End ℂ (Fine → Mat) := piD (S.ef ⁻¹' ΩD)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let E := fun q => WalksG.Kp Δ (H q) * G q * H q
    WalksG.walkTerm Δ H G q l f =
      (H q * G q * H q) (WalksG.applyE (fun q f => (P * E q) f) l f) := by
  classical
  let Op := Module.End ℂ (Fine → Mat)
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let F (q : Cube) := H q * G q * H q
  let E (q : Cube) := WalksG.Kp Δ (H q) * G q * H q
  have hG (q : Cube) : G q * H q * P = G q * H q :=
    scalar_cube_green_mul_cutoff_piD hM hR hme heM hD U q
  have hRight (A : Op) (q : Cube) : (A * G q * H q) * P = A * G q * H q := by
    calc
      _ = A * (G q * H q * P) := by noncomm_ring
      _ = _ := by rw [hG, mul_assoc]
  have hProd (l : List Cube) (A : Op) (hA : A * P = A) :
      A * (l.map fun q => P * E q).prod = A * (l.map E).prod := by
    induction l generalizing A with
    | nil => rfl
    | cons q l ih =>
      simp only [List.map_cons, List.prod_cons]
      calc
        _ = A * P * E q * (l.map fun q => P * E q).prod := by noncomm_ring
        _ = (A * E q) * (l.map fun q => P * E q).prod := by rw [hA]
        _ = (A * E q) * (l.map E).prod := ih _ (by rw [mul_assoc, hRight])
        _ = _ := by rw [mul_assoc]
  have hApply (l : List Cube) :
      WalksG.applyE (fun q f => (P * E q) f) l f = (l.map fun q => P * E q).prod f := by
    induction l with
    | nil => rfl
    | cons q l ih => rw [WalksG.applyE, ih]; rfl
  change WalksG.walkTerm Δ H G q l f = F q (WalksG.applyE (fun q f => (P * E q) f) l f)
  rw [hApply]
  change (F q * (l.map E).prod) f = (F q * (l.map fun q => P * E q).prod) f
  rw [hProd l (F q) (hRight (H q) q)]

set_option maxHeartbeats 2800000 in
-- This uses the distance-chain estimate with the retained scalar factors.
/-- An individual retained scalar walk has quadratic output spacing,
the geometric factor from its length, and the exponential of its walk distance. -/
theorem scalar_dirichlet_walk_term_block_bound (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hB : 0 ≤ B) (hCoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B)
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (q : Cube) (l : List Cube) (f : Fine → Mat) (y : Bp S) (Dω : Bp S → ℝ)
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
  let F (q : Cube) := H q * G q * H q
  let E (q : Cube) := WalksG.Kp Δ (H q) * G q * H q
  let d (y z : Bp S) := S.dF y.1 z.1
  let ρ := 7 / 8 * dsf0 S
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let b := B / (S.L : ℝ) ^ S.mM
  let a (y : Bp S) := max 0 (scalarValueCoeff S N (dsf0 S)) *
    (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1)
  have hLr : (0 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos.le
  have ha (y : Bp S) : 0 ≤ a y := mul_nonneg (le_max_left _ _) (pow_nonneg hLr _)
  have hb : 0 ≤ b := div_nonneg hB (pow_nonneg hLr _)
  have hEq : WalksG.walkTerm Δ H G q l f =
      F q (WalksG.applyE (fun q f => (P * E q) f) l f) :=
    scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U q l f
  have hFactor := scalar_dirichlet_walk_block_factors hM hR hme heM hD U hM₃
    hC₁ hLip hC₂ hSecond hframe hB hCoef
  have hρ : 0 < ρ := mul_pos (by norm_num) (dsf0_pos S)
  change nrmB S (WalksG.walkTerm Δ H G q l f) y ≤
    a y * (b * c) ^ l.length * ∑ z ∈ ptsB hM hR (WalksG.lastCube q l),
      Real.exp (-(ρ / 2 * Dω z)) * nrmB S f z
  rw [hEq]
  exact WalksG.walk_bound (pts := ptsB hM hR) (d := d) (δ := ρ)
    (fun _ _ => nrmB_nonneg _ _) (fun _ _ => S.dF_nonneg _ _) hρ
    (fun q f => F q f) (fun q f => (P * E q) f) ha hb
    (fun q => (hFactor q).1) (fun q => (hFactor q).2) (hsum_inst S hsum) q l f y Dω hDω

open Classical in
set_option maxHeartbeats 3200000 in
-- The absolute sum is taken over the dependent finite walk types.
/-- The absolute scalar walk sum at a site is geometric after counting
the contributing walks of each length. -/
theorem scalar_dirichlet_walks_summable_at_site (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hB : 0 ≤ B) (hCoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B)
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSmall : ((5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4 : ℕ) : ℝ) *
      ((B / (S.L : ℝ) ^ S.mM) * (S.toContSeq).c1 (7 / 16) (dsf0 S)) < 1)
    (f : Fine → Mat) (x : Fine) :
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    Summable (fun n : ℕ =>
      ∑ w : (Σ q : {q : Cube // y ∈ ptsB hM hR q},
        {l : Fin n → Cube // List.IsChain (scalarDirichletAdjacent hM hR hD) (q.1 :: List.ofFn l)}),
        ‖WalksG.walkTerm Δ H G w.1.1 (List.ofFn w.2.1) f x‖) := by
  classical
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let W (n : ℕ) := Σ q : {q : Cube // y ∈ ptsB hM hR q},
    {l : Fin n → Cube // List.IsChain (scalarDirichletAdjacent hM hR hD) (q.1 :: List.ofFn l)}
  let d (y z : Bp S) := S.dF y.1 z.1
  let N' : ℕ := 5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let r := (B / (S.L : ℝ) ^ S.mM) * c
  let a := max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1)
  let C := a * ∑ z : Bp S, nrmB S f z
  have hL : (0 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos.le
  have ha : 0 ≤ a := mul_nonneg (le_max_left _ _) (pow_nonneg hL _)
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum_inst S hsum y)
  have hr : 0 ≤ r := mul_nonneg (div_nonneg hB (pow_nonneg hL _)) hc
  have hC : 0 ≤ C := mul_nonneg ha (Finset.sum_nonneg fun _ _ => nrmB_nonneg _ _)
  change Summable (fun n : ℕ => ∑ w : W n, ‖WalksG.walkTerm Δ H G w.1.1 (List.ofFn w.2.1) f x‖)
  refine Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg N') hr) hSmall).mul_left (48 * C))
  intro n
  have hTerm (w : W n) : ‖WalksG.walkTerm Δ H G w.1.1 (List.ofFn w.2.1) f x‖ ≤ C * r ^ n := by
    let l := List.ofFn w.2.1
    have hLow (z : Bp S) : WalksG.IsLow (ptsB hM hR) d l y z 0 :=
      WalksG.IsLow_nonpos (ptsB hM hR) d (fun _ _ => S.dF_nonneg _ _) l y z le_rfl
    have h := scalar_dirichlet_walk_term_block_bound hM hR hme heM hD U hM₃ hC₁ hLip hC₂
      hSecond hframe hB hCoef hsum w.1.1 l f y (fun _ => 0) (fun z _ => hLow z)
    dsimp only at h
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, l, List.length_ofFn] at h
    refine (norm_le_nrmB _ y (mem_blk_bc S x)).trans (h.trans ?_)
    have hSubset := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (ptsB hM hR (WalksG.lastCube w.1.1 l))) (fun z _ _ => nrmB_nonneg f z)
    exact (mul_le_mul_of_nonneg_left hSubset (mul_nonneg ha (pow_nonneg hr _))).trans_eq (by
      dsimp only [C]; ring)
  have hCount : (Fintype.card (W n) : ℝ) ≤ 48 * (N' : ℝ) ^ n := by
    exact_mod_cast card_scalar_dirichlet_walks_at_block_le hM hR hD hM₃ y n
  calc
    _ ≤ ∑ _w : W n, C * r ^ n := Finset.sum_le_sum fun w _ => hTerm w
    _ = (Fintype.card (W n) : ℝ) * (C * r ^ n) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ (48 * (N' : ℝ) ^ n) * (C * r ^ n) :=
      mul_le_mul_of_nonneg_right hCount (mul_nonneg hC (pow_nonneg hr _))
    _ = _ := by simp only [mul_pow]; ring

end CoreLean.WalkLocal
