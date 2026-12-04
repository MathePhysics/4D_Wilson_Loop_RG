import CoreLean.WalkScalarDirichletMixedChain
import CoreLean.WalkScalarDirichletTerms

/-! Source and output support at the two ends of a retained scalar walk. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds CompressedInverse

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

local notation "Fine" => Site (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 2400000 in
-- The distance estimate uses the given scale and the scale of the source block.
/-- The centres of the enlarged blocks meeting the cutoff stencil lie
strictly inside the corresponding walk cube. -/
theorem ptsQt_strict_mem_walk_cube (hM₃ : 3 ≤ S.mM) (q : Cube) {y : Fine}
    (hy : y ∈ ptsQt hM hR (q := q)) :
    dist (S.ef y) (cubeC hM hR (q := q)) < sM S q.1 := by
  classical
  obtain ⟨_, x, hxy, w, hdist, hw⟩ := Finset.mem_filter.1 hy
  have hq : (WalkBridge.toDomains S hM hR).InD q := by
    by_contra hn
    exact hw (by simp [hW, Domains.hpu, hn])
  let j := (q.1 : ℕ)
  let a := (S.L : ℝ) ^ j
  let M := (S.L : ℝ) ^ S.mM
  let t := eta S.L S.k
  let c := cubeC hM hR (q := q)
  have ht : 0 < t := eta_pos S.Lpos
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL₀ : (0 : ℝ) ≤ S.L := by linarith only [hL]
  have hL₁ : (1 : ℝ) ≤ S.L := by linarith only [hL]
  have ha : 1 ≤ a := one_le_pow₀ hL₁
  have hM₀ : 0 ≤ M := pow_nonneg hL₀ _
  have hpow : (S.L : ℝ) ^ S.toDomSeq.sc y ≤ S.L * a := by
    rw [show (S.L : ℝ) * a = (S.L : ℝ) ^ (j + 1) from (pow_succ' _ _).symm]
    exact pow_le_pow_right₀ hL₁ (ptsQt_scale hM hR hq hM₃ hy)
  have hxy' : dist (S.ef y) (S.ef x) ≤ ((S.L : ℝ) * a) * t := by
    rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), Blocks.dinf_comm]
    exact mul_le_mul_of_nonneg_right (hxy.le.trans hpow) ht.le
  have hxw : dist (S.ef x) (S.ef w) ≤ t := by
    rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), Blocks.dinf_comm]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hdist : (Blocks.dinf w x : ℝ) ≤ 1)
      ht.le).trans_eq (one_mul _)
  have hwc : dist (S.ef w) c < 2 / 3 * sM S q.1 :=
    dist_lt_of_hW_ne hM hR hw
  have hM3 : (S.L : ℝ) ^ 3 ≤ M := pow_le_pow_right₀ hL₁ hM₃
  have hL2 : (9 : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith only [sq_nonneg ((S.L : ℝ) - 3), hL]
  have hL3 : 9 * (S.L : ℝ) ≤ (S.L : ℝ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hL2 hL₀
    linarith only [h, show (S.L : ℝ) ^ 2 * S.L = (S.L : ℝ) ^ 3 by ring]
  have hM' : 1 + (S.L : ℝ) ≤ M / 3 := by linarith only [hL, hL3, hM3]
  have hscale : sM S q.1 = (M * a) * t := scale_eq hM hR q
  have hEdge : (S.L : ℝ) * a * t + t ≤ (1 / 3) * sM S q.1 := by
    calc
      _ ≤ ((S.L : ℝ) * a + a) * t := by
        have h := mul_le_mul_of_nonneg_right ha ht.le
        nlinarith only [h]
      _ = (1 + (S.L : ℝ)) * a * t := by ring
      _ ≤ (M / 3) * a * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM' (zero_le_one.trans ha)) ht.le
      _ = _ := by rw [hscale]; ring
  have htri : dist (S.ef y) c ≤ dist (S.ef y) (S.ef x) + (dist (S.ef x) (S.ef w) + dist (S.ef w) c) :=
    (dist_triangle (S.ef y) (S.ef x) c).trans
      (add_le_add le_rfl (dist_triangle (S.ef x) (S.ef w) c))
  exact htri.trans_lt (by linarith only [hxy', hxw, hwc, hEdge])

/-- The closed-cube form of the enlarged-block containment. -/
theorem ptsQt_mem_walk_cube (hM₃ : 3 ≤ S.mM) (q : Cube) {y : Fine}
    (hy : y ∈ ptsQt hM hR (q := q)) :
    dist (S.ef y) (cubeC hM hR (q := q)) ≤ sM S q.1 :=
  (ptsQt_strict_mem_walk_cube hM hR hM₃ q hy).le

/-- A cube contributing on the enlarged block is at most one scale away. -/
theorem ptsQt_walk_cube_scales (hM₃ : 3 ≤ S.mM) (q : Cube) {y : Fine}
    (hy : y ∈ ptsQt hM hR (q := q)) :
    (q.1 : ℕ) ≤ S.toDomSeq.sc y + 1 ∧ S.toDomSeq.sc y ≤ (q.1 : ℕ) + 1 := by
  classical
  obtain ⟨_, _, _, w, _, hw⟩ := Finset.mem_filter.1 hy
  have hq : (WalkBridge.toDomains S hM hR).InD q := by
    by_contra hn
    exact hw (by simp [hW, Domains.hpu, hn])
  have hyc := ptsQt_strict_mem_walk_cube hM hR hM₃ q hy
  have hpos := sM_pos (S := S) q.1
  exact ⟨sc_ge_of_near hM hR hq (by linarith only [hyc, hpos]), ptsQt_scale hM hR hq hM₃ hy⟩

lemma ptsQ_subset_ptsQt (q : Cube) {y : Fine} (hy : y ∈ ptsQ hM hR (q := q)) :
    y ∈ ptsQt hM hR (q := q) := by
  classical
  obtain ⟨hB, x, hbx, w, hwx, hw⟩ := Finset.mem_filter.1 hy
  have hx := mem_blk_bc S x
  rw [hbx] at hx
  exact Finset.mem_filter.2 ⟨hB, x, dinf_lt_of_blk S hx, w, hwx, hw⟩

open Classical in
set_option maxHeartbeats 1600000 in
-- The cube index is a dependent grid over the scales of the sequence.
/-- At most 48 cubes have cutoff stencils that meet a fixed enlarged block. -/
theorem card_ptsQt_cubes_le (hM₃ : 3 ≤ S.mM) (y : Bp S) :
    (Finset.univ.filter fun q : Cube => y.1 ∈ ptsQt hM hR (q := q)).card ≤ 48 := by
  let T := WalkBridge.toScales S hM hR
  let j := S.toDomSeq.sc y.1
  let I := Finset.univ.filter
    (fun i : Fin (T.k + 1) => (i : ℕ) ≤ j + 1 ∧ j ≤ (i : ℕ) + 1)
  let F (i : Fin (T.k + 1)) := Fintype.piFinset fun μ =>
    Finset.univ.filter fun m : ZMod (T.P i) =>
      |rep T.hℓ (WalkBridge.lift S y.1 μ - corner (T.s i) m)| < T.s i
  have hsub : (Finset.univ.filter fun q : Cube => y.1 ∈ ptsQt hM hR (q := q)) ⊆ I.sigma F := by
    intro q hq
    have hy := (Finset.mem_filter.mp hq).2
    have hscale := ptsQt_walk_cube_scales hM hR hM₃ q hy
    have hdist : dT T.hℓ (WalkBridge.lift S y.1) (cen (T.s q.1) q.2) < T.s q.1 := by
      rw [WalkBridge.dT_eq, ← dist_eq_norm]
      exact ptsQt_strict_mem_walk_cube hM hR hM₃ q hy
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hscale⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro μ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (le_dT T.hℓ (WalkBridge.lift S y.1) (cen (T.s q.1) q.2) μ).trans_lt hdist
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sigma]
  have hF (i : Fin (T.k + 1)) : (F i).card ≤ 16 := by
    dsimp only [F]
    rw [Fintype.card_piFinset]
    have : NeZero (T.P i) := ⟨by have := T.hP2 i; omega⟩
    calc
      _ ≤ ∏ _μ : Fin 4, 2 := Finset.prod_le_prod' fun μ _ =>
        card_near_le T.hℓ (T.hP' i) (T.s_pos i) _
      _ = 16 := by simp
  have hI : I.card ≤ 3 := by
    have hc : I.card ≤ (Finset.Icc (j - 1) (j + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_) (fun a _ b _ h => Fin.ext h)
      simp only [I, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    rw [Nat.card_Icc] at hc
    omega
  calc
    ∑ i ∈ I, (F i).card ≤ ∑ _i ∈ I, 16 := Finset.sum_le_sum fun i _ => hF i
    _ = I.card * 16 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 48 := by omega

/-- Every block used in a retained scalar factor lies in its walk cube. -/
theorem ptsB_mem_walk_cube (hM₃ : 3 ≤ S.mM) (q : Cube) (y : Bp S) (hy : y ∈ ptsB hM hR q) :
    dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ sM S q.1 :=
  ptsQt_mem_walk_cube hM hR hM₃ q (ptsQ_subset_ptsQt hM hR q ((mem_ptsB hM hR).mp hy))

variable {N : ℕ} [NeZero N] {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

open Classical in
/-- Count adjacent scalar walks with at most 48 choices of the start. -/
theorem card_scalar_dirichlet_walks_with_starts_le (starts : Cube → Prop)
    [DecidablePred starts] (hcard : (Finset.univ.filter starts).card ≤ 48) (n : ℕ) :
    Fintype.card (Σ q : {q : Cube // starts q},
      {l : Fin n → Cube // List.IsChain (scalarDirichletAdjacent hM hR hD) (q.1 :: List.ofFn l)}) ≤
      48 * (5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4) ^ n := by
  let Starts := {q : Cube // starts q}
  let N' := 5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4
  have hStart : Fintype.card Starts ≤ 48 := by
    simpa only [Starts, Fintype.card_subtype] using hcard
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _q : Starts, N' ^ n := Finset.sum_le_sum fun q _ =>
      card_chains_from_le (scalarDirichletAdjacent hM hR hD)
        (card_scalar_dirichlet_adjacent_le hM hR hD) n q.1
    _ = Fintype.card Starts * N' ^ n := by simp [Finset.sum_const]
    _ ≤ _ := Nat.mul_le_mul_right _ hStart

open Classical in
/-- At most `48 N'^n` adjacent scalar walks of length `n` contribute
to an enlarged block from the first cube. -/
theorem card_scalar_dirichlet_walks_at_enlarged_block_le
    (hM₃ : 3 ≤ S.mM) (y : Bp S) (n : ℕ) :
    Fintype.card (Σ q : {q : Cube // y.1 ∈ ptsQt hM hR (q := q)},
      {l : Fin n → Cube // List.IsChain (scalarDirichletAdjacent hM hR hD) (q.1 :: List.ofFn l)}) ≤
      48 * (5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4) ^ n :=
  card_scalar_dirichlet_walks_with_starts_le hM hR hD (fun q => y.1 ∈ ptsQt hM hR (q := q))
    (card_ptsQt_cubes_le hM hR hM₃ y) n

omit [NeZero N] in
set_option maxHeartbeats 2200000 in
-- The last cutoff is in the first factor for the empty walk.
lemma walk_zero_of_last_cutoff (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (f : Form)
    (hcut : hCDir (N := N) S hM hR hD (WalksG.lastCube q l) f = 0) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    WalksG.walkTerm Δ H G q l f = 0 := by
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let E (q : Cube) := P * (WalksG.Kp Δ (H q) * G q * H q)
  have hzero (qs : List Cube) : WalksG.applyE (fun q v => E q v) qs (0 : Form) = 0 := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
        change E q (WalksG.applyE (fun q v => E q v) qs (0 : Form)) = 0
        rw [ih, map_zero]
  induction l using List.reverseRecOn with
  | nil =>
      change H q f = 0 at hcut
      change WalksG.walkTerm Δ H G q [] f = 0
      simp only [WalksG.walkTerm, List.map_nil, List.prod_nil, mul_one]
      change H q (G q (H q f)) = 0
      rw [hcut, map_zero, map_zero]
  | append_singleton l qn _ =>
      rw [WalksG.lastCube_append] at hcut
      change H qn f = 0 at hcut
      have hE₀ : E qn f = 0 := by
        change P (WalksG.Kp Δ (H qn) (G qn (H qn f))) = 0
        rw [hcut, map_zero, map_zero, map_zero]
      change WalksG.walkTerm Δ H G q (l ++ [qn]) f = 0
      rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U]
      change (H q * G q * H q) (WalksG.applyE (fun z v => E z v) (l ++ [qn]) f) = 0
      rw [WalksG.applyE_snoc, hE₀, hzero, map_zero]

set_option maxHeartbeats 2400000 in
-- The source may enter through a signed difference on the enlarged block.
/-- An enlarged source block must be centred in the last cube for its
source or a signed difference of its source to contribute. -/
theorem scalar_dirichlet_walk_source_support (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (q : Cube) (l : List Cube) (y : Bp S) (f : Form)
    (hf : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf z y.1 : ℝ) → f z = 0)
    (hy : sM S (WalksG.lastCube q l).1 <
      dist (S.ef y.1) (cubeC hM hR (q := WalksG.lastCube q l))) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    WalksG.walkTerm Δ H G q l f = 0 ∧
      ∀ b ν, WalksG.walkTerm Δ H G q l (Dd b U ν f) = 0 := by
  classical
  let qn := WalksG.lastCube q l
  have hyq : y.1 ∉ ptsQt hM hR (q := qn) := fun h =>
    (not_le_of_gt hy) (ptsQt_mem_walk_cube hM hR hM₃ qn h)
  have hz : hCDir (N := N) S hM hR hD qn f = 0 := by
    funext x
    change (hWDir S hM hR hD qn x : ℂ) • f x = 0
    by_cases hx : hWDir S hM hR hD qn x = 0
    · simp [hx]
    have hd : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf x y.1 : ℝ) := le_of_not_gt fun he =>
      hyq (Finset.mem_filter.2 ⟨y.2, x, he, x, by rw [dinf_self'' S]; omega,
        dir_cutoff_ne_zero hM hR hD hx⟩)
    rw [hf x hd, smul_zero]
  refine ⟨walk_zero_of_last_cutoff hM hR hme heM hD U q l f hz, fun b ν => ?_⟩
  exact walk_zero_of_last_cutoff hM hR hme heM hD U q l (Dd b U ν f)
    (scalar_dirichlet_cutoff_source_Dd_zero hM hR hD U y.2 hyq hf b ν)

omit [NeZero N] in
set_option maxHeartbeats 2500000 in
-- The stencil of the output lies outside the first cutoff on the excluded blocks.
/-- The scalar walk and its signed output derivatives vanish on a
block whose centre lies outside the first cube. -/
theorem scalar_dirichlet_walk_output_support (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (q : Cube) (l : List Cube) (y : Bp S) (f : Form)
    (hy : sM S q.1 < dist (S.ef y.1) (cubeC hM hR (q := q)))
    {x : Fine} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    WalksG.walkTerm Δ H G q l f x = 0 ∧
      ∀ b κ, Dd b U κ (WalksG.walkTerm Δ H G q l f) x = 0 := by
  dsimp only
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let E (q : Cube) := P * (WalksG.Kp Δ (H q) * G q * H q)
  have hyq : y ∉ ptsB hM hR q := fun h => (not_le_of_gt hy) (ptsB_mem_walk_cube hM hR hM₃ q y h)
  change WalksG.walkTerm Δ H G q l f x = 0 ∧
    ∀ b κ, Dd b U κ (WalksG.walkTerm Δ H G q l f) x = 0
  rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U]
  let v := G q (H q (WalksG.applyE (fun z w => E z w) l f))
  change H q v x = 0 ∧ ∀ b κ, Dd b U κ (H q v) x = 0
  refine ⟨?_, fun b κ => derivative_cutoff_out hM hR hD U b κ q y hyq v hx⟩
  have hcut : hWDir S hM hR hD q x = 0 := by
    by_contra h
    have hQ := bc_mem_ptsQ_of_near hM hR (q := q) (z := x)
      (by rw [dinf_self'' S]; omega) (dir_cutoff_ne_zero hM hR hD h)
    rw [bc_of_mem_blk S.toDomSeq y.2 hx] at hQ
    exact hyq ((mem_ptsB hM hR).mpr hQ)
  change (hWDir S hM hR hD q x : ℂ) • v x = 0
  simp [hcut]

end CoreLean.WalkLocal
