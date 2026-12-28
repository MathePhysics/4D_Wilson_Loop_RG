module

public import CoreLean.WalkW1Bound
public import CoreLean.SupW2
public import CoreLean.TW4
public import CoreLean.TW8
public import CoreLean.TW12

@[expose] public section

/-! # `lem:transposed-walks`(iii): the profile of `F_□Δ_𝐔f_z`

BALABAN_CORE.tex, proof of `lem:transposed-walks`(iii) (l. 10146–10151). At a configuration at which the compressed local
kernel of `□` is a unit, `eq:transposed-laplacian` at unit spacing reads
`F_□Δ_𝐔g = h_□²g + E'_□g - F_□(a₀²Q'^*𝖺Q'g)` (`first_identity`, from `transposed_laplacian_identity` and
`Lap_scale'`). For the piece `f_z` of `f` on the block of a point `z` of `𝐁` near `□` the three terms are bounded at
the points `p` of `𝐁` near `□` by `[f]_z`, `B e^{-δ_{sf}d(p, z)}[f]_z` (`transpose_factor_of_frame`), and
`4C_vL²e^{-(7δ_{sf}/8 - 2λ)d(z, p)}[f]_z` (`input_id_profile`, `constraint_piece`), with `λ = log L/(RL^{M})`
(`mu_profile`); for `z` not near `□` the term vanishes (`mu_zero`). The block norms of the source are below
`a₀a_z[(0, f, 0)]_z` (`nrmB_le_divKind`).
* `nrmB_le_divKind`, `nrmB_cut_le`, `eq_zero_of_nrmB`, `first_identity`, `blockPiece_of_supp`, `mu_profile`,
  `mu_zero`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The block norm of the `0`-form component of a source in divergence form**: `[f]_z ≤ a₀a_z[(0, f, 0)]_z`. -/
lemma nrmB_le_divKind (β : ℝ) (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) (z : Bp S) :
    nrmB S f z ≤ SequenceAverages.a0 S * aB S z *
      (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), f,
        (0 : Form1 N (SequenceAverages.N0 S))) z := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), f,
      (0 : Form1 N (SequenceAverages.N0 S))) z := ⟨_, rfl⟩
  rw [← hMdef]
  have h0 : 0 ≤ M := hMdef ▸ divKind_blk_nonneg β U _ z
  have hparts := divKind_parts β U ((0 : Form2 N (SequenceAverages.N0 S)), f,
    (0 : Form1 N (SequenceAverages.N0 S))) z (M := M) hMdef.ge
  have ha := mul_pos (SequenceAverages.a0_pos S) (aB_pos S z)
  refine nrmB_le_of (mul_nonneg ha.le h0) fun x hx => ?_
  have hxt : x ∈ blockTilde z := by
    have h1 : (Blocks.dinf x z.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc z.1 := SFBounds.dinf_lt_of_blk (S := S) hx
    have h2 : Blocks.dinf x z.1 < S.L ^ S.toDomSeq.sc z.1 := by exact_mod_cast h1
    exact h2
  exact hparts.2.2.1 x hxt

/-- **The cutoff does not increase the block norms.** -/
lemma nrmB_cut_le {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (q : Cube S hM hR)
    (g : Fine → Mat) (p : Bp S) : nrmB S (hCDir (N := N) S hM hR hD q g) p ≤ nrmB S g p := by
  refine nrmB_le_of (nrmB_nonneg _ _) fun x hx => ?_
  change ‖((hWDir S hM hR hD q x : ℝ) : ℂ) • g x‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hWDir_abs_le hD x)).trans (norm_le_nrmB g p hx)

/-- A function with vanishing block norms vanishes. -/
lemma eq_zero_of_nrmB {g : Fine → Mat} (h : ∀ p : Bp S, nrmB S g p = 0) : g = 0 := by
  funext x
  have hx := norm_le_nrmB g (bcB S x) (mem_blockOf_bcB x)
  rw [h, norm_le_zero_iff] at hx
  exact hx

/-- A function supported in the block of `z` is its own piece there. -/
lemma blockPiece_of_supp {g : Fine → Mat} {z : Bp S}
    (h : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → g x = 0) : blockPiece g z = g := by
  classical
  funext x
  by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1
  · simp [blockPiece, hx]
  · rw [blockPiece_of_not_mem g z hx, h x hx]

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- `F_□ = h_□G'_□h_□` at `U`. -/
noncomputable def Fop (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) : Module.End ℂ (Fine → Mat) :=
  hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q

omit hD in
/-- `a₀²Q'^*𝖺Q'` at `U`. -/
noncomputable def Cop (U : Config N (SequenceAverages.N0 S)) : Module.End ℂ (Fine → Mat) :=
  ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 •
    SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U 1

omit hD in
lemma Cop_apply (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) :
    Cop (N := N) U g = ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 •
      SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U 1 g := rfl

/-- **`eq:transposed-laplacian` at unit spacing**: `F_□Δ_𝐔g = h_□²g + E'_□g - F_□(a₀²Q'^*𝖺Q'g)`, with
`Δ_𝐔 = LapM 𝐔` of spacing `1`, at a configuration at which the compressed local kernel of `□` is a unit. -/
theorem first_identity (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (hK : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (g : Fine → Mat) (hg : piD (S.ef ⁻¹' ΩD) g = g) :
    Fop hme heM hD U q (Lap 1 U g) =
      hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q g) +
        scalarDirichletTransposeFactor hM hR hme heM hD U q g - Fop hme heM hD U q (Cop U g) := by
  have e : PairConcrete.aC S = ((SequenceAverages.a0 S : ℝ) : ℂ) := rfl
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 ≠ 0 := e ▸ pow_ne_zero 2 (PairConcrete.aC_ne S)
  have hL : Lap 1 U g = ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • Lap (PairConcrete.aC S) U g := by
    funext x
    rw [Pi.smul_apply, Lap_scale' S (PairConcrete.aC S) U g x, smul_smul, e, mul_inv_cancel₀ ha, one_smul]
  have hI := transposed_laplacian_identity hM hR hme heM hD U q hK g hg
  simp only at hI
  have hE : scalarDirichletTransposeFactor hM hR hme heM hD U q g =
      (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q) *
        WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD q)) g := by
    exact congrArg (fun v => (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q) *
      WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD q)) v) hg
  rw [hL, map_smul, hE, Cop_apply, map_smul]
  unfold Fop
  rw [← LinearMap.smul_apply, hI, LinearMap.smul_apply]

/-- The first term: `[h_□²f_z]_p ≤ e^{-ρd(z, p)}[f]_z`, and it vanishes off the block of `z`. -/
lemma t1_bound (q : Cube S hM hR) (f : Fine → Mat) (z p : Bp S) (ρ : ℝ) :
    nrmB S (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q (blockPiece f z))) p ≤
      Real.exp (-(ρ * S.dF z.1 p.1)) * nrmB S f z := by
  refine ((nrmB_cut_le hD q _ p).trans (nrmB_cut_le hD q _ p)).trans ?_
  by_cases hpz : p = z
  · subst hpz
    rw [S.dF_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
    exact nrmB_blockPiece_self f p
  · rw [nrmB_blockPiece_ne f hpz]; exact mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)

omit hD in
/-- The constraint term of a piece is its own piece, with `[a₀²Q'^*𝖺Q'f_z]_z ≤ 4a_z^{-2}[f]_z`. -/
lemma Cop_piece (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) (z : Bp S)
    (hW : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1, ∀ Z : Mat,
      ‖Ad (Wf S U z.1 x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U z.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    blockPiece (Cop U (blockPiece f z)) z = Cop U (blockPiece f z) ∧
      nrmB S (Cop U (blockPiece f z)) z ≤ 4 * (aB S z ^ 2)⁻¹ * nrmB S f z := by
  obtain ⟨hk0, hk1⟩ := constraint_piece U f z hW
  refine ⟨blockPiece_of_supp hk0, ?_⟩
  exact nrmB_le_of (by have := nrmB_nonneg f z; positivity) fun x _ => hk1 x

omit hD in
/-- The constraint term of the piece of a point `z` sees only the block of `z`. -/
lemma Cop_piece_ne (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) {z z' : Bp S} (hne : z' ≠ z) :
    nrmB S (Cop U (blockPiece f z)) z' = 0 := by
  classical
  refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
  have hbc : bc S.toDomSeq x = z'.1 := bc_of_mem_blk S.toDomSeq z'.2 hx
  rw [Cop_apply, Pi.smul_apply, constraint_apply]
  have hz0 : avgW S.toDomSeq (Wf S U) (bc S.toDomSeq x) (blockPiece f z) = 0 := by
    rw [avgW_blk S.toDomSeq _ (bc_mem_detB S x)]
    refine (congrArg _ (Finset.sum_eq_zero fun x' hx' => ?_)).trans (smul_zero _)
    have h1 : bc S.toDomSeq x' = bc S.toDomSeq x := bc_of_mem_blk S.toDomSeq (bc_mem_detB S x) hx'
    rw [blockPiece_of_not_mem f z fun hzz =>
      hne (Subtype.ext ((hbc.symm.trans h1.symm).trans (bc_of_mem_blk S.toDomSeq z.2 hzz)))]
    simp [Ad]
  rw [hz0]
  simp [Ad]

omit [Fact (S.IsWide ΩD)] in
/-- The pieces of a function which vanishes off `Ω_D` vanish off `Ω_D`. -/
lemma piD_blockPiece {f : Fine → Mat} (hf : piD (S.ef ⁻¹' ΩD) f = f) (z : Bp S) :
    piD (S.ef ⁻¹' ΩD) (blockPiece f z) = blockPiece f z := by
  classical
  funext x
  rw [piD_apply]
  by_cases hx : x ∈ S.ef ⁻¹' ΩD
  · exact ite_eq_left hx
  · have h0 : f x = 0 := by rw [← hf, piD_apply]; exact ite_eq_right hx
    rw [ite_eq_right hx, blockPiece, h0, ite_self]

/-- The three terms of `F_□Δ_𝐔g` (`first_identity`). -/
lemma mu_split (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (hK : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (g : Fine → Mat) (hg : piD (S.ef ⁻¹' ΩD) g = g) (p : Bp S) :
    nrmB S (Fop hme heM hD U q (Lap 1 U g)) p ≤
      nrmB S (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q g)) p +
        nrmB S (scalarDirichletTransposeFactor hM hR hme heM hD U q g) p +
        nrmB S (Fop hme heM hD U q (Cop U g)) p := by
  rw [first_identity hme heM hD U q hK g hg, sub_eq_add_neg]
  have a1 := nrmB_add_le (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q g) +
    scalarDirichletTransposeFactor hM hR hme heM hD U q g) (-(Fop hme heM hD U q (Cop U g))) p
  have a2 := nrmB_add_le (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q g))
    (scalarDirichletTransposeFactor hM hR hme heM hD U q g) p
  have a3 := nrmB_neg (Fop hme heM hD U q (Cop U g)) p
  linarith

/-- **The profile of `F_□Δ_𝐔f_z`** for a point `z` of `𝐁` near `□`. -/
theorem mu_profile (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B)
    (q : Cube S hM hR) (hfq : CubeFrame hM hR hme heM hD U α q)
    (hK : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (f : Fine → Mat) (hf : piD (S.ef ⁻¹' ΩD) f = f) (z : Bp S) (hz : z ∈ ptsB hM hR q)
    (hW : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1, ∀ Z : Mat,
      ‖Ad (Wf S U z.1 x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U z.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {ρ : ℝ} (hρ : ρ = 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) :
    (∀ p, p ∉ ptsB hM hR q → nrmB S (Fop hme heM hD U q (Lap 1 U (blockPiece f z))) p = 0) ∧
    ∀ p ∈ ptsB hM hR q, nrmB S (Fop hme heM hD U q (Lap 1 U (blockPiece f z))) p ≤
      (1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) *
        (Real.exp (-(ρ * S.dF z.1 p.1)) * nrmB S f z) := by
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) := ⟨_, rfl⟩
  rw [← hεdef] at hρ
  have hε : 0 ≤ ε := hεdef ▸ mul_nonneg zero_le_two
    (div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le)
  have hds := dsf0_pos S
  obtain ⟨hkz, hkn⟩ := Cop_piece U f z hW
  have hin := input_id_profile hme heM U hM₃ hm he hR₀ hD Fact.out hC₁ hLip hC₂ hSecond q hfq
    (Cop U (blockPiece f z)) z z
  simp only at hin
  rw [hkz, ← hεdef] at hin
  have hin1 : ∀ p, p ∉ ptsB hM hR q → nrmB S (Fop hme heM hD U q (Cop U (blockPiece f z))) p = 0 := hin.1
  have hin2 : ∀ p ∈ ptsB hM hR q, nrmB S (Fop hme heM hD U q (Cop U (blockPiece f z))) p ≤
      max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S z ^ 2 * Real.exp (ε * S.dF z.1 p.1) *
        Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S (Cop U (blockPiece f z)) z := hin.2
  have hE := transpose_factor_of_frame hM hR hme heM hD U hM₃ hm he hR₀ Fact.out hC₁ hLip hC₂ hSecond
    hB hCoef q hfq (blockPiece f z)
  constructor
  · intro p hp
    have hpz : p ≠ z := fun h => hp (h ▸ hz)
    refine le_antisymm ((mu_split hme heM hD U q hK _ (piD_blockPiece hf z) p).trans ?_) (nrmB_nonneg _ _)
    rw [(hE p).1 hp, hin1 p hp]
    have := (nrmB_cut_le hD q _ p).trans (nrmB_cut_le hD q (blockPiece f z) p)
    rw [nrmB_blockPiece_ne f hpz] at this
    linarith
  · intro p hp
    have hρd : ρ ≤ dsf0 S := by rw [hρ]; linarith
    have hdz := S.dF_nonneg z.1 p.1
    have hexp : Real.exp (-(dsf0 S * S.dF z.1 p.1)) ≤ Real.exp (-(ρ * S.dF z.1 p.1)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρd hdz))
    have hf0 := nrmB_nonneg f z
    have t1 := t1_bound hD q f z p ρ
    have t2 : nrmB S (scalarDirichletTransposeFactor hM hR hme heM hD U q (blockPiece f z)) p ≤
        B * (Real.exp (-(ρ * S.dF z.1 p.1)) * nrmB S f z) := by
      refine ((hE p).2 hp).trans (mul_le_mul_of_nonneg_left ?_ hB)
      refine (sum_blockPiece_le f (ptsB hM hR q) (fun z' => dsf0 S * S.dF p.1 z'.1) z).trans ?_
      rw [S.dF_comm p.1 z.1]
      exact mul_le_mul_of_nonneg_right hexp hf0
    have hcv := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
    have haz := aB_pos S z
    have he1 : Real.exp (ε * S.dF z.1 p.1) * Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) =
        Real.exp (-(ρ * S.dF z.1 p.1)) := by
      rw [← Real.exp_add, hρ]; ring_nf
    have t3 : nrmB S (Fop hme heM hD U q (Cop U (blockPiece f z))) p ≤
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) *
          (Real.exp (-(ρ * S.dF z.1 p.1)) * nrmB S f z) := by
      refine (hin2 p hp).trans ?_
      have hk0 := nrmB_nonneg (Cop U (blockPiece f z)) z
      have hA0 : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S z ^ 2 := by positivity
      have s1 : max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S z ^ 2 * Real.exp (ε * S.dF z.1 p.1) *
          Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S (Cop U (blockPiece f z)) z =
          max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S z ^ 2 *
            (Real.exp (ε * S.dF z.1 p.1) * Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1))) *
            nrmB S (Cop U (blockPiece f z)) z := by ring
      rw [s1, he1]
      have s2 := mul_le_mul_of_nonneg_left hkn (mul_nonneg hA0 (Real.exp_pos (-(ρ * S.dF z.1 p.1))).le)
      refine s2.trans (le_of_eq ?_)
      field_simp
    have hs := mu_split hme heM hD U q hK (blockPiece f z) (piD_blockPiece hf z) p
    have hX : 0 ≤ Real.exp (-(ρ * S.dF z.1 p.1)) * nrmB S f z := mul_nonneg (Real.exp_pos _).le hf0
    calc nrmB S (Fop hme heM hD U q (Lap 1 U (blockPiece f z))) p
        ≤ Real.exp (-(ρ * S.dF z.1 p.1)) * nrmB S f z + B * (Real.exp (-(ρ * S.dF z.1 p.1)) * nrmB S f z) +
          4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) *
            (Real.exp (-(ρ * S.dF z.1 p.1)) * nrmB S f z) := by linarith
      _ = _ := by ring

/-- **`F_□Δ_𝐔f_z` vanishes for a point `z` of `𝐁` not near `□`.** -/
theorem mu_zero (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B)
    (q : Cube S hM hR) (hfq : CubeFrame hM hR hme heM hD U α q)
    (hK : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (f : Fine → Mat) (hf : piD (S.ef ⁻¹' ΩD) f = f) (z : Bp S) (hz : z ∉ ptsB hM hR q) :
    Fop hme heM hD U q (Lap 1 U (blockPiece f z)) = 0 := by
  have hE := transpose_factor_of_frame hM hR hme heM hD U hM₃ hm he hR₀ Fact.out hC₁ hLip hC₂ hSecond
    hB hCoef q hfq (blockPiece f z)
  have hF := input_id_of_frame hme heM U hM₃ hm he hR₀ hD Fact.out hC₁ hLip hC₂ hSecond q hfq
  refine eq_zero_of_nrmB fun p => le_antisymm ((mu_split hme heM hD U q hK _ (piD_blockPiece hf z) p).trans (le_of_eq ?_))
    (nrmB_nonneg _ _)
  have hH : hCDir (N := N) S hM hR hD q (blockPiece f z) = 0 :=
    cutoff_zero_id hM hR hD q z hz (fun x hx => blockPiece_of_not_mem f z hx)
  have hEz : nrmB S (scalarDirichletTransposeFactor hM hR hme heM hD U q (blockPiece f z)) p = 0 := by
    by_cases hp : p ∈ ptsB hM hR q
    · refine le_antisymm (((hE p).2 hp).trans (le_of_eq ?_)) (nrmB_nonneg _ _)
      rw [Finset.sum_eq_zero fun z' hz' => by
        rw [nrmB_blockPiece_ne f (fun h : z' = z => hz (h ▸ hz')), mul_zero], mul_zero]
    · exact (hE p).1 hp
  have hTk : nrmB S (Fop hme heM hD U q (Cop U (blockPiece f z))) p = 0 := by
    by_cases hp : p ∈ ptsB hM hR q
    · refine le_antisymm (((hF (Cop U (blockPiece f z)) p).2 hp).trans (le_of_eq ?_)) (nrmB_nonneg _ _)
      rw [Finset.sum_eq_zero fun z' hz' => by
        rw [Cop_piece_ne U f (fun h : z' = z => hz (h ▸ hz')), mul_zero], mul_zero]
    · exact (hF (Cop U (blockPiece f z)) p).1 hp
  rw [hH, map_zero, hEz, hTk]
  have : nrmB S (0 : Fine → Mat) p = 0 :=
    le_antisymm (nrmB_le_of le_rfl fun x _ => by simp) (nrmB_nonneg _ _)
  rw [this]; ring

end CoreLean.WalkFamilies
