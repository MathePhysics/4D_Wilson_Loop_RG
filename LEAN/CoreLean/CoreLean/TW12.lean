module

public import CoreLean.TW11
public import CoreLean.BlockInverseIV
public import CoreLean.BlockWalksIII
public import CoreLean.WalkScalarDirichletLocality
public import CoreLean.SFFineLocal
public import CoreLean.LocalUnitsAverages
public import CoreLean.WalkUnitsL2WDD
public import CoreLean.SFHolderGrad
public import CoreLean.FF3
public import CoreLean.SFFarTerm

@[expose] public section

/-! # `lem:transposed-walks`(iii): the unit at a configuration, the constraint pieces, the Hölder modulus of `h_□²`

BALABAN_CORE.tex, proof of `lem:transposed-walks`(iii) (l. 10146–10151).
* `ckern_local`: the compressed local kernel of `□` at `U` is that at a configuration agreeing with `U` on `□̃⁵`
  (as `scalar_dirichlet_factor_local`), so the unit of `RetainedScalarWalkData.cubes` at the frame is a unit at `U`.
* `constraint_apply`, `constraint_piece`: `a₀²Q'^*𝖺Q'` applied to the piece `f_z` of `f` on the block of `z` is supported
  in that block and bounded there by `4a_z^{-2}[f]_z`, when the transports of the block at most double the norms
  (`a₀²a_{j(z)}^{-2} = a_z^{-2}`, `𝖺_j ≤ 1`).
* `hW_lip_sites`, `dF_tilde_le`, `hsq_lip`: on `Δ̃(y)`, `|h_□²(x') - h_□²(x)| ≤ C_h|x - x'|₁/a_y` with
  `C_h = 6C_{pu}L⁵/M_w` (`pu_lip_dF`, `dF_le_near`, `pow_sc_le_dF`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The compressed local kernel of `□` reads only the bonds of `□̃⁵`.** -/
theorem ckern_local {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U V : Config N (SequenceAverages.N0 S)) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube S hM hR)
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = V μ x) :
    ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q) =
      ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q) := by
  classical
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · simp [scalarCubeOp, hq]
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D₀ := cubeDir (S := S) hM hR hme heM (r := 0) hqt
  have hD_eq : D = (S.ef ⁻¹' ΩD) ∩ D₀ := by simp only [D, D₀, scalarCubeDir, dite_eq_left hq]
  have hWD : WideDom T D := by
    intro x y hy hxy
    rw [hD_eq]
    exact ⟨hwide x y (cube_first_layer_subset hM hR hme heM hqt he hy) hxy,
      cubeDir_wide hM hR hme heM (r := 0) hqt he x y hy hxy⟩
  have hNear (x : Fine) (hx : x ∈ nearD T D) : x ∈ nearD T D₀ := by
    obtain ⟨y, hy, hxy⟩ := hx
    rw [hD_eq] at hy
    exact ⟨y, hy.2, hxy⟩
  have hU (μ : Fin 4) (x : Fine) (hx : x ∈ nearD T D) : U μ x = V μ x := by
    apply hUV
    · exact near_mem_tcube hM hR hme heM (r := 0) hqt (hNear x hx)
        (by rw [dinf_self'' S]; omega)
    · exact near_mem_tcube hM hR hme heM (r := 0) hqt (hNear x hx)
        ((dinf_add_unit x μ).trans (by omega))
  have hRM : (2 * (T.L : ℝ)) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hn : 2 * T.L ≤ T.R * T.L ^ T.mM := by
      change 2 * S.L ≤ S.L ^ (e - m') * S.L ^ m'
      exact (show 2 * S.L ≤ S.L ^ (e - m') by omega).trans
        (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
    exact_mod_cast hn
  have hQ := Qpseq_local' (S := T) hRM (hn_of_mM T (show 2 ≤ T.mM from hm))
    (fun x hx => (hWD.hwide x hx).1) hWD (fun μ x hx _ => hU μ x (mem_nearD_of_mem hx))
  have hΔ := DeltaS_local_piD (S := T) hU hQ
  simp only [scalarCubeOp, dite_eq_left hq]
  exact congrArg (fun A => A * piD D + (1 - piD D)) hΔ

/-- **The value of `Q'^*𝖺Q'g`** at a site: `Ad_{W(bc x, x)}^{-1}(𝖺_j a_j^{-2}(Q'g)(bc x))`, `j` the scale of `bc x`. -/
lemma constraint_apply (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) (x : Fine) :
    SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U 1 g x =
      Ad (Wf S U (bc S.toDomSeq x) x)⁻¹
        ((((SequenceOperators.aseq 1 S.L (S.toDomSeq.sc (bc S.toDomSeq x)) : ℝ) : ℂ) *
          (((sp S.L S.k (S.toDomSeq.sc (bc S.toDomSeq x)) : ℝ) : ℂ) ^ 2)⁻¹) •
          avgW S.toDomSeq (Wf S U) (bc S.toDomSeq x) g) := by
  simp only [SequenceOperators.constraintOp0, LinearMap.comp_apply]
  rw [SFBounds.QpseqStar_eq S U]
  simp only [SFBounds.QpStar, SFBounds.extB, dif_pos (bc_mem_detB S x)]
  simp only [ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk]
  rw [SFBounds.Qpseq_eq S U g, ptOfBP_toBP]
  rfl

lemma sp_eq_a0 (j : ℕ) : sp S.L S.k j = (S.L : ℝ) ^ j * SequenceAverages.a0 S := by
  simp [sp, SequenceAverages.a0]

/-- **The constraint term of a block piece**: `a₀²Q'^*𝖺Q'f_z` is supported in the block of `z` and bounded by
`4a_z^{-2}[f]_z`, when the transports of the block of `z` and their inverses at most double the norms. -/
lemma constraint_piece (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) (z : Bp S)
    (hW : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1, ∀ Z : Mat,
      ‖Ad (Wf S U z.1 x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U z.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 →
      (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • SequenceOperators.constraintOp0 S (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (blockPiece f z)) x = 0) ∧
    ∀ x, ‖(((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • SequenceOperators.constraintOp0 S (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (blockPiece f z)) x‖ ≤ 4 * (aB S z ^ 2)⁻¹ * nrmB S f z := by
  classical
  have hzero : ∀ x, bc S.toDomSeq x ≠ z.1 →
      avgW S.toDomSeq (Wf S U) (bc S.toDomSeq x) (blockPiece f z) = 0 := by
    intro x hne
    rw [avgW_blk S.toDomSeq _ (bc_mem_detB S x)]
    refine (congrArg _ (Finset.sum_eq_zero fun x' hx' => ?_)).trans (smul_zero _)
    have h1 : bc S.toDomSeq x' = bc S.toDomSeq x := bc_of_mem_blk S.toDomSeq (bc_mem_detB S x) hx'
    rw [blockPiece_of_not_mem f z fun hz => hne (h1.symm.trans (bc_of_mem_blk S.toDomSeq z.2 hz))]
    simp [Ad]
  have hval : ∀ x, bc S.toDomSeq x ≠ z.1 →
      (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • SequenceOperators.constraintOp0 S (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (blockPiece f z)) x = 0 := by
    intro x hne
    rw [Pi.smul_apply, constraint_apply, hzero x hne]
    simp [Ad]
  have hnn := nrmB_nonneg f z
  refine ⟨fun x hx => hval x fun he => hx (he ▸ mem_blk_bc S x), fun x => ?_⟩
  by_cases hne : bc S.toDomSeq x = z.1
  swap
  · rw [hval x hne, norm_zero]; positivity
  have hxz : x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 := hne ▸ mem_blk_bc S x
  rw [Pi.smul_apply, constraint_apply, hne, norm_smul]
  have hA := fun Z => (hW x hxz Z).2
  have havg : ‖avgW S.toDomSeq (Wf S U) z.1 (blockPiece f z)‖ ≤ 2 * nrmB S f z :=
    (avgW_norm_le S (Wf S U) z (fun x' hx' Z => (hW x' hx' Z).1) _).trans
      (mul_le_mul_of_nonneg_left (nrmB_blockPiece_self f z) (by norm_num))
  set j := S.toDomSeq.sc z.1
  have ha0 := SequenceAverages.a0_pos S
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) _
  have hasq := aseq_le_one S.L j
  have hapos := (SequenceOperators.aseq_pos one_pos S.L j).le
  have hc : ‖((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2‖ *
      ‖(((SequenceOperators.aseq 1 S.L j : ℝ) : ℂ) * (((sp S.L S.k j : ℝ) : ℂ) ^ 2)⁻¹)‖ ≤ (aB S z ^ 2)⁻¹ := by
    rw [norm_pow, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha0, abs_of_nonneg hapos, sp_eq_a0,
      abs_of_pos (mul_pos hLj ha0)]
    have haB : aB S z = (S.L : ℝ) ^ j := rfl
    rw [haB]
    have : SequenceAverages.a0 S ^ 2 * (SequenceOperators.aseq 1 S.L j * (((S.L : ℝ) ^ j * SequenceAverages.a0 S) ^ 2)⁻¹) =
        SequenceOperators.aseq 1 S.L j * (((S.L : ℝ) ^ j) ^ 2)⁻¹ := by
      field_simp
    rw [this]
    exact mul_le_of_le_one_left (by positivity) hasq
  rw [mul_comm (‖((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2‖)]
  calc ‖Ad (Wf S U z.1 x)⁻¹ ((((SequenceOperators.aseq 1 S.L j : ℝ) : ℂ) * (((sp S.L S.k j : ℝ) : ℂ) ^ 2)⁻¹) •
        avgW S.toDomSeq (Wf S U) z.1 (blockPiece f z))‖ * ‖((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2‖
      ≤ 2 * (‖(((SequenceOperators.aseq 1 S.L j : ℝ) : ℂ) * (((sp S.L S.k j : ℝ) : ℂ) ^ 2)⁻¹)‖ * (2 * nrmB S f z)) *
          ‖((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2‖ := by
        gcongr
        refine (hA _).trans ?_
        rw [norm_smul]
        gcongr
    _ = 4 * (‖((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2‖ *
          ‖(((SequenceOperators.aseq 1 S.L j : ℝ) : ℂ) * (((sp S.L S.k j : ℝ) : ℂ) ^ 2)⁻¹)‖) * nrmB S f z := by ring
    _ ≤ 4 * (aB S z ^ 2)⁻¹ * nrmB S f z := by gcongr

variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

/-- **`h_□` is Lipschitz for `d`** at all pairs of sites. -/
lemma hW_lip_sites (q : Cube S hM hR) (x x' : Fine) :
    |hWDir S hM hR hD q x - hWDir S hM hR hD q x'| ≤
      Cpu S.L * (S.L : ℝ) ^ 2 * S.L * S.dF x x' / (S.L : ℝ) ^ S.mM := by
  by_cases hc' : x' ∈ enl q 0
  · exact pu_lip_dF hD q hc'
  · by_cases hc : x ∈ enl q 0
    · rw [abs_sub_comm, S.dF_comm]; exact pu_lip_dF hD q hc
    · rw [hWDir_zero_of_not_mem0 hD hc, hWDir_zero_of_not_mem0 hD hc', sub_zero, abs_zero]
      have h1 := S.dF_nonneg x x'
      have h2 : (0 : ℝ) ≤ Cpu S.L := by linarith [three_le_Cpu S.L]
      positivity

/-- **`d` on `Δ̃(y)`**: `d(x, x') ≤ 3L²|x - x'|₁/a_y` for `x, x'` with `|x - y|_∞, |x' - y|_∞ < a_y`. -/
lemma dF_tilde_le (hRM : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) {x x' : Fine}
    (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) (hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1) :
    S.dF x x' ≤ 3 * (S.L : ℝ) ^ 2 * (Blocks.d1 x x' / aB S y) := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL0 : (0 : ℝ) < S.L := by linarith
  set RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hRMdef
  have hRMpos : 0 < RM := by nlinarith [pow_pos hL0 3]
  set lam : ℝ := Real.log S.L / RM with hlam
  have hlam0 : 0 ≤ lam := div_nonneg (Real.log_nonneg (by linarith)) hRMpos.le
  -- `λ·8L ≤ 1`
  have hlog : Real.log S.L ≤ S.L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hl8 : lam * (8 * S.L) ≤ 1 := by
    rw [hlam, div_mul_eq_mul_div, div_le_one hRMpos]
    have h1 : Real.log S.L * (8 * S.L) ≤ S.L * (8 * S.L) := mul_le_mul_of_nonneg_right hlog (by positivity)
    nlinarith
  have hE : ∀ t : ℝ, 0 ≤ t → t ≤ 8 * (S.L : ℝ) → Real.exp (lam * t) ≤ 3 := fun t ht0 ht => by
    have : lam * t ≤ 1 := (mul_le_mul_of_nonneg_left ht hlam0).trans hl8
    exact (Real.exp_le_exp.2 this).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have h2RM : 2 * (S.L : ℝ) ≤ RM := by nlinarith [pow_pos hL0 2]
  have hdx : S.dF y.1 x ≤ 8 * S.L :=
    SFBounds.dF_cube_le (S := S) h2RM (by
      have : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast hx
      have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by positivity
      linarith)
  -- comparison of the scales of `x` and `y`
  have hsc1 := (pow_sc_le_dF S x y.1).1
  have hsc2 := (pow_sc_le_dF S y.1 x).2
  rw [S.dF_comm x y.1] at hsc1
  have hEx := hE _ (S.dF_nonneg _ _) hdx
  have hPx : (0 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc x := by positivity
  have hPy : (0 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by positivity
  have hyx : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ 3 * S.L * (S.L : ℝ) ^ S.toDomSeq.sc x := by
    calc (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ S.L * (S.L : ℝ) ^ S.toDomSeq.sc x * Real.exp (lam * S.dF y.1 x) := hsc1
      _ ≤ S.L * (S.L : ℝ) ^ S.toDomSeq.sc x * 3 := by gcongr
      _ = 3 * S.L * (S.L : ℝ) ^ S.toDomSeq.sc x := by ring
  have hxinv : ((S.L : ℝ) ^ S.toDomSeq.sc x)⁻¹ ≤ 3 * S.L * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹ := by
    calc ((S.L : ℝ) ^ S.toDomSeq.sc x)⁻¹ ≤ S.L * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹ * Real.exp (lam * S.dF y.1 x) :=
          hsc2
      _ ≤ S.L * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹ * 3 := by gcongr
      _ = 3 * S.L * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹ := by ring
  -- `|x - x'|_∞ < 6L·L^{j(x)}`
  have hxx : (Blocks.dinf x x' : ℝ) < 6 * S.L * (S.L : ℝ) ^ S.toDomSeq.sc x := by
    have ht : Blocks.dinf x x' ≤ Blocks.dinf x y.1 + Blocks.dinf y.1 x' := Blocks.dinf_triangle _ _ _
    have h1 : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast hx
    have h2 : (Blocks.dinf y.1 x' : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
      rw [Blocks.dinf_comm]; exact_mod_cast hx'
    have ht' : (Blocks.dinf x x' : ℝ) ≤ Blocks.dinf x y.1 + Blocks.dinf y.1 x' := by exact_mod_cast ht
    nlinarith
  have h6RM : 6 * S.L * S.L ≤ RM := by nlinarith [pow_pos hL0 2]
  have hnear := S.dF_le_near (c := 6 * S.L) h6RM x x' hxx
  have hp : (S.L : ℝ) ^ S.toDomSeq.sc x ≤ S.L * (S.L : ℝ) ^ (S.toDomSeq.sc x - 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hp0 : (0 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq.sc x - 1) := by positivity
  have hd1 : (0 : ℝ) ≤ Blocks.d1 x x' := Nat.cast_nonneg _
  have hinv : ((S.L : ℝ) ^ (S.toDomSeq.sc x - 1))⁻¹ ≤ S.L * ((S.L : ℝ) ^ S.toDomSeq.sc x)⁻¹ := by
    rw [inv_le_comm₀ hp0 (by positivity), mul_inv, inv_inv]
    calc (S.L : ℝ) ^ (S.toDomSeq.sc x - 1) = (S.L : ℝ)⁻¹ * (S.L * (S.L : ℝ) ^ (S.toDomSeq.sc x - 1)) := by
          field_simp
      _ ≥ (S.L : ℝ)⁻¹ * (S.L : ℝ) ^ S.toDomSeq.sc x := by gcongr
  have haB : aB S y = (S.L : ℝ) ^ S.toDomSeq.sc y.1 := rfl
  calc S.dF x x' ≤ Blocks.d1 x x' / (S.L : ℝ) ^ (S.toDomSeq.sc x - 1) := hnear
    _ = Blocks.d1 x x' * ((S.L : ℝ) ^ (S.toDomSeq.sc x - 1))⁻¹ := div_eq_mul_inv _ _
    _ ≤ Blocks.d1 x x' * (S.L * (3 * S.L * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹)) := by
        gcongr
        exact hinv.trans (mul_le_mul_of_nonneg_left hxinv hL0.le)
    _ = 3 * (S.L : ℝ) ^ 2 * (Blocks.d1 x x' / aB S y) := by rw [haB]; ring

/-- **`h_□²` on `Δ̃(y)`**: `|h_□²(x') - h_□²(x)| ≤ C_h|x - x'|₁/a_y`, `C_h = 6C_{pu}L⁵/M_w`. -/
lemma hsq_lip (hRM : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (q : Cube S hM hR) (y : Bp S)
    {x x' : Fine} (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
    (hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1) :
    |hWDir S hM hR hD q x' ^ 2 - hWDir S hM hR hD q x ^ 2| ≤
      6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM * (Blocks.d1 x x' / aB S y) := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hC : (0 : ℝ) ≤ Cpu S.L := by linarith [three_le_Cpu S.L]
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have h1 := hW_lip_sites hD q x' x
  have h2 := dF_tilde_le hRM y hx hx'
  rw [S.dF_comm x' x] at h1
  have hs : |hWDir S hM hR hD q x' + hWDir S hM hR hD q x| ≤ 2 :=
    (abs_add_le (hWDir S hM hR hD q x') (hWDir S hM hR hD q x)).trans
      (by linarith [hWDir_abs_le hD (q := q) x', hWDir_abs_le hD (q := q) x])
  rw [show hWDir S hM hR hD q x' ^ 2 - hWDir S hM hR hD q x ^ 2 =
    (hWDir S hM hR hD q x' - hWDir S hM hR hD q x) * (hWDir S hM hR hD q x' + hWDir S hM hR hD q x) by ring,
    abs_mul]
  have hq0 : 0 ≤ Blocks.d1 x x' / aB S y := div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le
  calc |hWDir S hM hR hD q x' - hWDir S hM hR hD q x| * |hWDir S hM hR hD q x' + hWDir S hM hR hD q x|
      ≤ (Cpu S.L * (S.L : ℝ) ^ 2 * S.L * (3 * (S.L : ℝ) ^ 2 * (Blocks.d1 x x' / aB S y)) /
          (S.L : ℝ) ^ S.mM) * 2 := by
        refine mul_le_mul (h1.trans ?_) hs (abs_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hM0.le
    _ = 6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM * (Blocks.d1 x x' / aB S y) := by ring

end CoreLean.WalkFamilies
