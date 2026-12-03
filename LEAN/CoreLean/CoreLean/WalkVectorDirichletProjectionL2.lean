import CoreLean.WalkVectorDirichletDivergenceL2

/-! Hilbert–Schmidt interpolation of the block kernels in the vector
projection contribution. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds PartitionUnity SmallFieldBlocks
  WalkBridge VecUnits SequenceOperators BlockCalc SequenceSymmetry ConcretePairing PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "ScalarOp" => Module.End ℂ (Form0 N (SequenceAverages.N0 S))
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

private theorem vector_BB_site (T : Op) (Xo Xi : Finset (Bp S))
    {b δ : ℝ} (hb : 0 ≤ b)
    (hT : BB (aB S) (dB S) T (nrmB1 S) (nrmB1 S) Xo Xi b (-2) δ)
    (y p : Bp S) (hy : y ∈ Xo) (f : Forms)
    (hf : SuppIn (↑(block(p.1)) : Set Fine) f)
    (m : ℝ) (hfB : ∀ i x, ‖f i x‖ ≤ m) (x : Fine) (hx : x ∈ block(y.1)) (i : Fin 4) :
    ‖T f i x‖ ≤ (4 * b * (aB S y)⁻¹ ^ 2 * Real.exp (-(δ * dB S y p))) * m := by
  have hval : ‖T f i x‖ ≤ nrmB1 S (T f) y :=
    (norm_le_nrmB _ y hx).trans
      (Finset.single_le_sum (fun k _ => nrmB_nonneg (T f k) y) (Finset.mem_univ i))
  have hsum := nrmB1_one_blk S hf hfB (fun z => Real.exp (-(δ * dB S y z))) (Real.exp_nonneg _)
  have hsum' := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Xi)
    (fun z _ _ => mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun k _ => nrmB_nonneg (f k) z))).trans hsum
  refine (hval.trans ((hT f y).2 hy)).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum' (mul_nonneg hb (zpow_pos (aB_pos S y) _).le)).trans_eq ?_
  have hpow : (aB S y) ^ (2 : ℤ) = (aB S y) ^ (2 : ℕ) := zpow_natCast _ _
  rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, hpow, inv_pow]
  ring

set_option maxHeartbeats 2300000 in
-- The two BB bounds become the row and column estimates of the same matrix.
/-- Interpolate two order-minus-two vector block bounds for mutually
transposed operators. The two inverse spacings enter symmetrically. -/
theorem vector_BB_pair_block_l2 (T Tt : Op)
    (hpair : ∀ f g : Forms, ∑ x, ∑ i, ntr (T f i x * g i x) = ∑ x, ∑ i, ntr (f i x * Tt g i x))
    (Xo Xi : Finset (Bp S)) {b δ : ℝ} (hb : 0 ≤ b)
    (hT : BB (aB S) (dB S) T (nrmB1 S) (nrmB1 S) Xo Xi b (-2) δ)
    (hTt : BB (aB S) (dB S) Tt (nrmB1 S) (nrmB1 S) Xi Xo b (-2) δ)
    (y p : Bp S) (hy : y ∈ Xo) (hp : p ∈ Xi) (f : Forms)
    (hf : SuppIn (↑(block(p.1)) : Set Fine) f) :
    n2 (restr (↑(block(y.1)) : Set Fine) (T f)) ≤
      (Real.sqrt ((N : ℝ) ^ 3) * (4 * b) * (aB S y)⁻¹ * (aB S p)⁻¹ *
        Real.exp (-(δ * dB S y p))) * n2 f := by
  let B (z w : Bp S) := 4 * b * (aB S z)⁻¹ ^ 2 * Real.exp (-(δ * dB S z w))
  have hB (z w : Bp S) : 0 ≤ B z w := by dsimp only [B]; positivity
  have key := BlockInterp.block_interpolation (1 : ℝ) zero_le_one T Tt hpair
    (block(y.1)) (block(p.1)) (hB y p) (hB p y)
    (fun v m hv hvs x hx i => vector_BB_site T Xo Xi hb hT y p hy v hvs m hv x hx i)
    (fun v m hv hvs x hx i => vector_BB_site Tt Xi Xo hb hTt p y hp v hvs m hv x hx i)
    f hf
  simp only [one_mul] at key
  rw [n2_restr_finset]
  refine (Real.sqrt_le_sqrt key).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)^3) (hB y p)) (hB p y))]
  have hn : √(∑ x, ∑ i, hs2 (f i x)) = n2 f := by
    unfold n2
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hn]
  congr 1
  dsimp only [B]
  have hsym : dB S p y = dB S y p := S.dF_comm _ _
  rw [hsym]
  have E : 0 ≤ Real.sqrt ((N : ℝ) ^ 3) * (4 * b) * (aB S y)⁻¹ * (aB S p)⁻¹ *
      Real.exp (-(δ * dB S y p)) := by
    have hy := (aB_pos S y).le
    have hp := (aB_pos S p).le
    positivity
  rw [← Real.sqrt_sq E]
  congr 1
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

set_option maxHeartbeats 2600000 in
-- Sum the two-ended block estimate against one input spacing.
/-- An order-one Hilbert–Schmidt input profile cancels the inverse input
spacing in the paired block bounds. The output keeps one inverse spacing. -/
theorem vector_BB_pair_profile_l2 (T Tt : Op)
    (hpair : ∀ f g : Forms, ∑ x, ∑ i, ntr (T f i x * g i x) = ∑ x, ∑ i, ntr (f i x * Tt g i x))
    {b δ σ A c : ℝ} (hb : 0 ≤ b) (hσ : 0 ≤ σ) (hδ : 2 * σ ≤ δ) (hA : 0 ≤ A)
    (hT : BB (aB S) (dB S) T (nrmB1 S) (nrmB1 S) Finset.univ Finset.univ b (-2) δ)
    (hTt : BB (aB S) (dB S) Tt (nrmB1 S) (nrmB1 S) Finset.univ Finset.univ b (-2) δ)
    (y p₀ : Bp S) (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c) (v : Forms)
    (hv : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) v) ≤
      (aB S p) * A * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    n2 (restr (↑(block(y.1)) : Set Fine) (T v)) ≤
      Real.sqrt ((N : ℝ) ^ 3) * (4 * b) * (aB S y)⁻¹ * A * c * Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  let Bk (p : Bp S) : Set Fine := ↑(block(p.1))
  let vp (p : Bp S) := restr (Bk p) v
  let C := Real.sqrt ((N : ℝ) ^ 3) * (4 * b) * (aB S y)⁻¹ * A
  let E := Real.exp (-(σ * S.dF y.1 p₀.1))
  have ha (p : Bp S) : 0 < aB S p := aB_pos S p
  have hC : 0 ≤ C := by
    have hy := (ha y).le
    dsimp only [C]
    positivity
  have hTerm (p : Bp S) :
      n2 (restr (Bk y) (T (vp p))) ≤ C * E * Real.exp (-(σ * S.dF y.1 p.1)) := by
    have he := vector_BB_pair_block_l2 T Tt hpair Finset.univ Finset.univ hb hT hTt
      y p (Finset.mem_univ y) (Finset.mem_univ p) (vp p) (restr_supp _ _)
    let k := Real.sqrt ((N : ℝ) ^ 3) * (4 * b) * (aB S y)⁻¹ * (aB S p)⁻¹
    let W := Real.exp (-(δ * S.dF y.1 p.1))
    let Ep := Real.exp (-(σ * S.dF p.1 p₀.1))
    have hk : 0 ≤ k := by
      have hy := (ha y).le
      have hp := (ha p).le
      dsimp only [k]
      positivity
    have hE : W * Ep ≤ E * Real.exp (-(σ * S.dF y.1 p.1)) := by
      dsimp only [W, Ep, E]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (S.dF_triangle y.1 p.1 p₀.1) hσ,
        mul_le_mul_of_nonneg_right hδ (S.dF_nonneg y.1 p.1)]
    calc
      _ ≤ k * W * n2 (vp p) := he
      _ ≤ k * W * (aB S p * A * Ep) := mul_le_mul_of_nonneg_left (hv p) (by dsimp only [W]; positivity)
      _ = C * (W * Ep) := by
        dsimp only [k, C]
        field_simp [(ha p).ne', (ha y).ne'] <;> ring
      _ ≤ C * (E * Real.exp (-(σ * S.dF y.1 p.1))) := mul_le_mul_of_nonneg_left hE hC
      _ = _ := by ring
  have hDisj (p : Bp S) (_ : p ∈ Finset.univ) (q : Bp S) (_ : q ∈ Finset.univ) (hpq : p ≠ q) :
      Disjoint (Bk p) (Bk q) := by
    refine Set.disjoint_left.mpr fun x hp hq => hpq (Subtype.ext ?_)
    exact (bc_of_mem_blk S.toDomSeq p.2 hp).symm.trans (bc_of_mem_blk S.toDomSeq q.2 hq)
  have hSupp (i : Fin 4) (x : Fine) (hx : ∀ p ∈ Finset.univ, x ∉ Bk p) : v i x = 0 :=
    (hx ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ (Finset.mem_univ _) (mem_blk_bc S x)).elim
  have hp : v = ∑ p : Bp S, vp p := split_eq Finset.univ Bk hDisj v hSupp
  have hSplit : restr (Bk y) (T v) = ∑ p : Bp S, restr (Bk y) (T (vp p)) := by
    rw [hp, map_sum]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs <;> simp
  change n2 (restr (Bk y) (T v)) ≤ _
  rw [hSplit]
  refine (Finset.le_sum_of_subadditive (fun f : Forms => n2 f) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => hTerm p).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (Real.exp_nonneg _))).trans_eq (by dsimp only [C, E]; ring)

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 1900000 in
-- Both clipped operators live on the same fine lattice with the same physical spacing.
/-- Block Hilbert–Schmidt interpolation for the actual global-minus-local
Dirichlet projection term (D(P-P_\square)D^*). -/
theorem vector_dirichlet_projection_difference_block_l2
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (Xo Xi : Finset (Bp S)) {b δ : ℝ} (hb : 0 ≤ b) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let dl : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Dl⟩
    let P : Op := vectorDirichletDP hG T U Dl
    let A := vectorDirichletDP hG S U D - P
    UnitG' S hG d → UnitMD S hG d → UnitG' T hG dl → UnitMD T hG dl →
    BB (aB S) (dB S) (HL (blkI S Xo) * A * HL (blkI S Xi) : Op) (nrmB1 S) (nrmB1 S) Xo Xi b (-2) δ →
    BB (aB S) (dB S) (HL (blkI S Xi) * A * HL (blkI S Xo) : Op) (nrmB1 S) (nrmB1 S) Xi Xo b (-2) δ →
    ∀ y p : Bp S, y ∈ Xo → p ∈ Xi → ∀ f : Forms, SuppIn (↑(block(p.1)) : Set Fine) f →
      n2 (restr (↑(block(y.1)) : Set Fine) (A f)) ≤
        (Real.sqrt ((N : ℝ) ^ 3) * (4 * b) * (aB S y)⁻¹ * (aB S p)⁻¹ *
          Real.exp (-(δ * dB S y p))) * n2 f := by
  dsimp only
  intro hGS hMS hGT hMT hB hBt y p hy hp f hf
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let P : Op := vectorDirichletDP hG T U Dl
  let A := vectorDirichletDP hG S U D - P
  let Hₒ : Op := HL (blkI S Xo)
  let Hᵢ : Op := HL (blkI S Xi)
  let B : Op := Hₒ * A * Hᵢ
  let Bt : Op := Hᵢ * A * Hₒ
  have hA (f g : Forms) : pairForm1 (aC S) (A f) g = pairForm1 (aC S) f (A g) := by
    have hP := vectorDirichletDP_pairForm1_symm hG S U D hGS hMS f g
    have hPl := vectorDirichletDP_pairForm1_symm hG T U Dl hGT hMT f g
    change pairForm1 (aC S) (P f) g = pairForm1 (aC S) f (P g) at hPl
    simp only [A, LinearMap.sub_apply, map_sub, hP, hPl]
  have he (f g : Forms) :
      pairForm1 (aC S) f g = (aC S) ^ 4 * ∑ x, ∑ i, ntr (f i x * g i x) := by
    simp only [pairForm1_apply', wpair_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hpair (f g : Forms) : ∑ x, ∑ i, ntr (B f i x * g i x) = ∑ x, ∑ i, ntr (f i x * Bt g i x) := by
    have h : pairForm1 (aC S) (B f) g = pairForm1 (aC S) f (Bt g) := by
      change pairForm1 (aC S) (HL (blkI S Xo) (A (HL (blkI S Xi) f))) g =
        pairForm1 (aC S) f (HL (blkI S Xi) (A (HL (blkI S Xo) g)))
      rw [HL_pairForm1_symm, hA, HL_pairForm1_symm]
    rw [he, he] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (aC_ne S)) h
  have hI : Hᵢ f = f := by
    funext i x
    change (blkI S Xi x : ℂ) • f i x = f i x
    by_cases hx : x ∈ block(p.1)
    · rw [blkI_of_mem Xi hx, if_pos hp, Complex.ofReal_one, one_smul]
    · rw [hf i x hx, smul_zero]
  have hO : restr (↑(block(y.1)) : Set Fine) (B f) = restr (↑(block(y.1)) : Set Fine) (A f) := by
    classical
    funext i x
    have he : B f i x = (blkI S Xo x : ℂ) • A f i x := by
      change (blkI S Xo x : ℂ) • A (Hᵢ f) i x = _
      rw [hI]
    by_cases hx : x ∈ block(y.1)
    · have h := (blkI_of_mem Xo hx).trans (if_pos hy)
      simp [restr, hx, he, h]
    · simp [restr, hx]
  have h := vector_BB_pair_block_l2 B Bt hpair Xo Xi hb hB hBt y p hy hp f hf
  rw [hO] at h
  exact h

set_option maxHeartbeats 3200000 in
-- Interpolation gives one inverse spacing at each end, and the input spacing cancels.
/-- The projection-difference contribution on the cutoff field, from
the two directional projection kernel bounds. The output has one
inverse block spacing and one inverse power of the walk size. -/
theorem vector_dirichlet_projection_difference_profile_l2
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (Xo : Finset (Bp S)) {b δ σ A c : ℝ}
    (hb : 0 ≤ b) (hσ : 0 ≤ σ) (hδ : 2 * σ ≤ δ) (hA : 0 ≤ A) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let dl : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Dl⟩
    let P₀ := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : ScalarOp := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let P : Op := vectorDirichletDP hG T U Dl
    let Q := vectorDirichletDP hG S U D - P
    let Xi := ptsB hM hR q
    let H := HL (hWDir S hM hR hD q)
    let s := SequenceAverages.a0 S
    let M := (S.L : ℝ) ^ S.mM
    UnitG' S hG d → UnitMD S hG d → UnitG' T hG dl → UnitMD T hG dl →
    (∀ κ ν : Fin 4, BB (aB S) (dB S)
      (fun f => hmul (blkI S Xo) ((DfwL S U κ * (P₀ - Pl) * DbwL S U ν : ScalarOp) (hmul (blkI S Xi) f)))
      (nrmB S) (nrmB S) Xo Xi (b / M) (-2) δ) →
    (∀ κ ν : Fin 4, BB (aB S) (dB S)
      (fun f => hmul (blkI S Xi) ((DfwL S U κ * (P₀ - Pl) * DbwL S U ν : ScalarOp) (hmul (blkI S Xo) f)))
      (nrmB S) (nrmB S) Xi Xo (b / M) (-2) δ) →
    ∀ y p₀ : Bp S, y ∈ Xo → (∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c) →
    ∀ v : Forms,
      (∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) v) ≤
        (s * aB S p) * A * Real.exp (-(σ * S.dF p.1 p₀.1))) →
      n2 (restr (↑(block(y.1)) : Set Fine) (Q (H v))) ≤
        (Real.sqrt ((N : ℝ) ^ 3) * (16 * b) * A * c) / (M * (s * aB S y)) *
          Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  dsimp only
  intro hGS hMS hGT hMT hS hSt y p₀ hy hsum v hv
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let P : Op := vectorDirichletDP hG T U Dl
  let Q := vectorDirichletDP hG S U D - P
  let Xi := ptsB hM hR q
  let h := hWDir S hM hR hD q
  let V := HL h v
  let s := SequenceAverages.a0 S
  let M := (S.L : ℝ) ^ S.mM
  let b' := 4 * b / (M * s ^ 2)
  let Bk (p : Bp S) : Set Fine := ↑(block(p.1))
  let C := Real.sqrt ((N : ℝ) ^ 3) * (4 * b') * (aB S y)⁻¹ * s * A
  let E := Real.exp (-(σ * S.dF y.1 p₀.1))
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hb' : 0 ≤ b' := by dsimp only [b', M]; positivity
  have hbM : 0 ≤ b / M := by dsimp only [M]; positivity
  have hcoef : 4 * ‖((s : ℂ)⁻¹)‖ ^ 2 * (b / M) = b' := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
    dsimp only [b']
    field_simp <;> ring
  have hB := vector_dirichlet_projection_difference_BB hM hR hme heM hD hG U q hq Xo Xi hbM hS
  have hBt := vector_dirichlet_projection_difference_BB hM hR hme heM hD hG U q hq Xi Xo hbM hSt
  rw [hcoef] at hB hBt
  have hC : 0 ≤ C := by
    have h := (aB_pos S y).le
    dsimp only [C]
    positivity
  have ha (p : Bp S) : 0 < aB S p := aB_pos S p
  have hh (x : Fine) : ‖(h x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hx := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    exact (abs_of_nonneg hx.1).trans_le hx.2
  have hDisj (i : Bp S) (_ : i ∈ Xi) (j : Bp S) (_ : j ∈ Xi) (hij : i ≠ j) :
      Disjoint (Bk i) (Bk j) := by
    refine Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext ?_)
    exact (bc_of_mem_blk S.toDomSeq i.2 hi).symm.trans (bc_of_mem_blk S.toDomSeq j.2 hj)
  have hSupp (i : Fin 4) (x : Fine) (hx : ∀ p ∈ Xi, x ∉ Bk p) : V i x = 0 := by
    have hz : h x = 0 := by
      by_contra he
      exact hx ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ (dir_cutoff_block_mem hM hR hD he) (mem_blk_bc S x)
    change (h x : ℂ) • v i x = 0
    rw [hz, Complex.ofReal_zero, zero_smul]
  have hTerm (p : Bp S) (hp : p ∈ Xi) :
      n2 (restr (Bk y) (Q (restr (Bk p) V))) ≤ C * E * Real.exp (-(σ * S.dF y.1 p.1)) := by
    have hBlock := vector_dirichlet_projection_difference_block_l2 hG hM hR hme heM hD U q hq Xo Xi hb'
      hGS hMS hGT hMT hB hBt y p hy hp (restr (Bk p) V) (restr_supp _ _)
    let k := Real.sqrt ((N : ℝ) ^ 3) * (4 * b') * (aB S y)⁻¹ * (aB S p)⁻¹
    let W := Real.exp (-(δ * S.dF y.1 p.1))
    let V₀ := Real.exp (-(σ * S.dF p.1 p₀.1))
    change n2 (restr (Bk y) (Q (restr (Bk p) V))) ≤ k * W * n2 (restr (Bk p) V) at hBlock
    have hk : 0 ≤ k := by
      have hy := (ha y).le
      have hp := (ha p).le
      dsimp only [k]
      positivity
    have hv' : n2 (restr (Bk p) V) ≤ s * aB S p * A * V₀ := by
      have hmul := n2_restr_site_smul (block(p.1)) (fun x => (h x : ℂ)) v zero_le_one (fun x _ => hh x)
      rw [one_mul] at hmul
      exact hmul.trans (hv p)
    have hE : W * V₀ ≤ E * Real.exp (-(σ * S.dF y.1 p.1)) := by
      dsimp only [W, V₀, E]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (S.dF_triangle y.1 p.1 p₀.1) hσ,
        mul_le_mul_of_nonneg_right hδ (S.dF_nonneg y.1 p.1)]
    calc
      _ ≤ k * W * n2 (restr (Bk p) V) := hBlock
      _ ≤ k * W * (s * aB S p * A * V₀) := mul_le_mul_of_nonneg_left hv' (by dsimp only [W]; positivity)
      _ = C * (W * V₀) := by
        dsimp only [k, C]
        field_simp [(ha p).ne', (ha y).ne'] <;> ring
      _ ≤ C * (E * Real.exp (-(σ * S.dF y.1 p.1))) := mul_le_mul_of_nonneg_left hE hC
      _ = _ := by ring
  have hSplit : restr (Bk y) (Q V) = ∑ p ∈ Xi, restr (Bk y) (Q (restr (Bk p) V)) := by
    conv_lhs => rw [split_eq Xi Bk hDisj V hSupp, map_sum]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs <;> simp
  change n2 (restr (Bk y) (Q V)) ≤ _
  rw [hSplit]
  refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum hTerm).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Xi)
      (fun _ _ _ => Real.exp_nonneg _)).trans hsum)
    (mul_nonneg hC (Real.exp_nonneg _))).trans_eq ?_
  dsimp only [C, E, b', s, M]
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  field_simp [hs.ne', (ha y).ne', (pow_pos hL S.mM).ne']
  <;> ring

end WalkLocal
end CoreLean
