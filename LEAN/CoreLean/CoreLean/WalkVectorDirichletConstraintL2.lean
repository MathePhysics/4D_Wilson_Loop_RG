import CoreLean.WalkVectorDirichletAdjoint
import CoreLean.WalkVectorDirichletElliptic
import CoreLean.VecWalkUnitsOp

/-! Block Hilbert–Schmidt estimates for the constraint term in the
elliptic cutoff commutator. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom PartitionUnity SFBounds VecUnits SmallFieldBlocks
  SequenceOperators SequenceSymmetry ConcretePairing PairConcrete WalkBridge
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

/-- The contribution of the averaging constraint to the vector
elliptic cutoff commutator. -/
noncomputable def constraintCutoffComm (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) : Op :=
  let Q := SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U 1
  HL h * Q - Q * HL h

set_option maxHeartbeats 1400000 in
-- The cutoff gain is summed over the at most 24 averaging boxes through a bond.
/-- The constraint commutator costs one inverse block spacing and one
power of the physical cutoff slope. -/
theorem constraint_cutoff_comm_row (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hLip : ∀ x z, |h x - h z| ≤ SequenceAverages.a0 S * m * (Blocks.dinf x z : ℝ))
    (hQ : ∀ (v : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U v q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖v b.2 b.1‖)
    (v : Forms) {M : ℝ} (hv : ∀ i x, ‖v i x‖ ≤ M) (μ : Fin 4) (x : Fine) :
    ‖constraintCutoffComm U h v μ x‖ ≤
      (768 * N * S.L * K ^ 2 * m) * (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x)⁻¹ * M := by
  classical
  let a := SequenceAverages.a0 S
  let u := (S.L : ℝ) ^ S.toDomSeq.sc x
  let X := (QB S).filter fun q => (x, μ) ∈ Bq S q.1 q.2.1 q.2.2
  let η (q : ℕ × Fine × Fin 4) := 2 * a * m * (S.L : ℝ) ^ q.1
  have ha := SequenceAverages.a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hu : 0 < u := pow_pos hL _
  have hM := (norm_nonneg _).trans (hv μ x)
  have hη (q : ℕ × Fine × Fin 4) (_ : q ∈ QB S) (_ : (x, μ) ∈ Bq S q.1 q.2.1 q.2.2)
      (b : Fine × Fin 4) (hb : b ∈ Bq S q.1 q.2.1 q.2.2) : |h b.1 - h q.2.1| ≤ η q := by
    have hd : (Blocks.dinf b.1 q.2.1 : ℝ) ≤ 2 * (S.L : ℝ) ^ q.1 := by
      exact_mod_cast (dinf_Xc S (Finset.mem_filter.mp hb).2.1).1
    refine (hLip _ _).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
    dsimp only [η]
    ring
  have key := comm_constraint_bound S U 1 h v μ x hK hM η hQ hη
    (fun _ _ _ b _ => hv b.2 b.1)
  let B := 32 * N * (S.L : ℝ) * K ^ 2 * m * (a * u)⁻¹ * M
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRM' : 2 * S.L ≤ S.R * S.L ^ S.mM := by exact_mod_cast hRM
  have hcard := card_QB_bond S hRM' (x, μ)
  refine key.trans ?_
  change (N : ℝ) * ‖(1 : ℂ)‖ * (a ^ 2)⁻¹ *
    (∑ q ∈ X, ((S.L : ℝ) ^ q.1) ^ 2 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * (16 * K ^ 2 * η q * M)) ≤ _
  rw [norm_one, mul_one, Finset.mul_sum]
  calc
    _ ≤ ∑ _q ∈ X, B := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hq, hxq⟩ := Finset.mem_filter.mp hq
      have hsc := hcard.2 q hq hxq
      have hw : 0 < (S.L : ℝ) ^ q.1 := pow_pos hL _
      have hpow : u ≤ (S.L : ℝ) ^ q.1 * S.L := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hL1 hsc
      have hi : ((S.L : ℝ) ^ q.1)⁻¹ ≤ S.L * u⁻¹ := by
        rw [← one_div, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ hw hu).mpr (by simpa only [one_mul, mul_comm (S.L : ℝ)] using hpow)
      calc
        _ = (32 * N * K ^ 2 * m * a⁻¹ * M) * ((S.L : ℝ) ^ q.1)⁻¹ := by
          dsimp only [η]
          field_simp [ha.ne', hw.ne'] <;> ring
        _ ≤ (32 * N * K ^ 2 * m * a⁻¹ * M) * (S.L * u⁻¹) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
        _ = B := by dsimp only [B]; field_simp [ha.ne', hu.ne']
    _ = (X.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 24 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.1) hB
    _ = _ := by dsimp only [B, u, a]; ring

/-- The constraint cutoff commutator is antisymmetric for the bilinear
form pairing, including before compression to retained bonds. -/
theorem constraint_cutoff_comm_pair (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ)
    (v w : Forms) :
    pairForm1 (aC S) (constraintCutoffComm U h v) w =
      pairForm1 (aC S) v (-(constraintCutoffComm U h w)) := by
  let Q := SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U 1
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Set.univ⟩
  have hQ (f g : Forms) : pairForm1 (aC S) (Q f) g = pairForm1 (aC S) f (Q g) := by
    exact constraintOp_symm S d f g
  change pairForm1 (aC S) (HL h (Q v) - Q (HL h v)) w =
    pairForm1 (aC S) v (-(HL h (Q w) - Q (HL h w)))
  rw [neg_sub, map_sub, LinearMap.sub_apply, map_sub, HL_pairForm1_symm, hQ, hQ, HL_pairForm1_symm]

omit [NeZero N] in
/-- The squared Hilbert–Schmidt norm of a restriction sums over its sites. -/
theorem n2_restr_finset (Y : Finset Fine) (v : Forms) :
    n2 (restr (↑Y : Set Fine) v) = √(∑ x ∈ Y, ∑ i, hs2 (v i x)) := by
  classical
  unfold n2
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have he (x : Fine) : (∑ i : Fin 4, hs2 (restr (↑Y : Set Fine) v i x)) =
      if x ∈ Y then ∑ i : Fin 4, hs2 (v i x) else 0 := by
    by_cases hx : x ∈ Y <;> simp [restr, hx, hs2, ntr]
  simp_rw [he]
  rw [← Finset.sum_filter, show (Finset.univ.filter fun x => x ∈ Y) = Y by ext x; simp]

set_option maxHeartbeats 2000000 in
-- Apply the finite-dimensional interpolation lemma to the antisymmetric commutator.
/-- The constraint commutator on a pair of blocks is bounded in the
Hilbert–Schmidt norm by the geometric mean of the two row bounds.
There is no factor depending on the number of sites of the blocks. -/
theorem constraint_cutoff_comm_block_l2 (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hLip : ∀ x z, |h x - h z| ≤ SequenceAverages.a0 S * m * (Blocks.dinf x z : ℝ))
    (hQ : ∀ (v : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U v q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖v b.2 b.1‖)
    (y p : Bp S) (v : Forms) (hv : SuppIn (↑(block(p.1)) : Set Fine) v) :
    let a (z : Bp S) := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc z.1
    let B := 768 * N * (S.L : ℝ) * K ^ 2 * m
    n2 (restr (↑(block(y.1)) : Set Fine) (constraintCutoffComm U h v)) ≤
      √((N : ℝ) ^ 3 * (B * (a y)⁻¹) * (B * (a p)⁻¹)) * n2 v := by
  let C := constraintCutoffComm U h
  let a (z : Bp S) := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc z.1
  let B := 768 * N * (S.L : ℝ) * K ^ 2 * m
  let b (z : Bp S) := B * (a z)⁻¹
  have hb (z : Bp S) : 0 ≤ b z := by
    have ha := (SequenceAverages.a0_pos S).le
    dsimp only [b, B, a]
    positivity
  have hpair (f g : Forms) :
      ∑ x, ∑ i, ntr (C f i x * g i x) = ∑ x, ∑ i, ntr (f i x * (-C) g i x) := by
    have he (f g : Forms) :
        pairForm1 (aC S) f g = (aC S) ^ 4 * ∑ x, ∑ i, ntr (f i x * g i x) := by
      simp only [pairForm1_apply', wpair_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have h := constraint_cutoff_comm_pair U h f g
    change pairForm1 (aC S) (C f) g = pairForm1 (aC S) f ((-C) g) at h
    rw [he, he] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (aC_ne S)) h
  have hrow (z : Bp S) (f : Forms) (M : ℝ) (hf : ∀ i x, ‖f i x‖ ≤ M)
      (x : Fine) (hx : x ∈ block(z.1)) (i : Fin 4) : ‖C f i x‖ ≤ b z * M := by
    have hk := constraint_cutoff_comm_row U h hRM hK hm hLip hQ f hf i x
    rw [sc_of_mem_blk S z.2 hx] at hk
    exact hk
  have hnorm := BlockInterp.block_interpolation (1 : ℝ) zero_le_one C (-C) hpair
    (block(y.1)) (block(p.1)) (hb y) (hb p) (fun f M hf _ x hx i => hrow y f M hf x hx i)
    (fun f M hf _ x hx i => by simpa only [LinearMap.neg_apply, Pi.neg_apply, norm_neg] using hrow p f M hf x hx i)
    v hv
  simp only [one_mul] at hnorm
  change n2 (restr (↑(block(y.1)) : Set Fine) (C v)) ≤ √((N : ℝ) ^ 3 * b y * b p) * n2 v
  rw [n2_restr_finset]
  refine (Real.sqrt_le_sqrt hnorm).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3) (hb y)) (hb p))]
  unfold n2
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- The commutator can couple two blocks only if an averaging box through
an output bond meets the source block. -/
theorem constraint_cutoff_comm_zero_far (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (y p : Bp S) (hp : 16 * (S.L : ℝ) + 4 < S.dF y.1 p.1)
    (v : Forms) (hv : SuppIn (↑(block(p.1)) : Set Fine) v) :
    restr (↑(block(y.1)) : Set Fine) (constraintCutoffComm U h v) = 0 := by
  classical
  funext i x
  by_cases hx : x ∈ block(y.1)
  · have hbc := bc_of_mem_blk S.toDomSeq y.2 hx
    have hyx : S.dF y.1 x ≤ 2 := by
      rw [← hbc, S.dF_comm]
      exact dF_bc_le (S := S) x
    have hvan (q : ℕ × Fine × Fin 4) (hq : q ∈ QB S) (hqx : (x, i) ∈ Bq S q.1 q.2.1 q.2.2)
        (b : Fine × Fin 4) (hb : b ∈ Bq S q.1 q.2.1 q.2.2) : v b.2 b.1 = 0 := by
      apply hv b.2 b.1
      intro hp'
      have hin : b.1 ∈ block(p.1) := hp'
      have hz := (elliptic_stencil_scale_distance S hRM x b.1 i
        (Or.inr ⟨q, hq, hqx, (Finset.mem_filter.mp hb).2.1⟩)).2
      have hzp : S.dF b.1 p.1 ≤ 2 := by
        rw [← bc_of_mem_blk S.toDomSeq p.2 hin]
        exact dF_bc_le (S := S) b.1
      have h₁ := S.dF_triangle y.1 x p.1
      have h₂ := S.dF_triangle x b.1 p.1
      linarith only [hyx, hz, hzp, h₁, h₂, hp]
    have hv₀ := constraintOp_zero_of_boxes S hn U 1 v x i hvan
    have hh₀ := constraintOp_zero_of_boxes S hn U 1 (HL h v) x i
      (fun q hq hqx b hb => by
        change (h b.1 : ℂ) • v b.2 b.1 = 0
        rw [hvan q hq hqx b hb, smul_zero])
    have hx' : x ∈ (↑(block(y.1)) : Set Fine) := hx
    rw [restr, if_pos hx']
    change (h x : ℂ) • SequenceAverages.constraintOp S (fun _ => True)
      (fun W => LogM (W : Mat)) U 1 v i x -
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U 1 (HL h v) i x = 0
    rw [hv₀, hh₀, smul_zero, sub_zero]
  · have hx' : x ∉ (↑(block(y.1)) : Set Fine) := hx
    simp only [restr, if_neg hx', Pi.zero_apply]

set_option maxHeartbeats 3600000 in
-- The block sum uses the exact locality of the averaging boxes and the spacing ratio.
/-- The constraint contribution to the differentiated remainder for a
field with one physical power of block spacing in its local values.
Interpolation and locality give a bound independent of fine-site counts. -/
theorem constraint_cutoff_comm_block_profile_l2 (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    {K m σ A c : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hLip : ∀ x z, |h x - h z| ≤ SequenceAverages.a0 S * m * (Blocks.dinf x z : ℝ))
    (hQ : ∀ (v : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U v q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖v b.2 b.1‖)
    (y p₀ : Bp S) (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c)
    (v : Forms)
    (hprof : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) v) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc p.1) * A * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    let R := 16 * (S.L : ℝ) + 4
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    n2 (restr (↑(block(y.1)) : Set Fine) (constraintCutoffComm U h v)) ≤
      Real.exp (2 * σ * R) * c * √((N : ℝ) ^ 3) * (768 * N * S.L * K ^ 2 * m) *
        √(S.L * Real.exp (ε * R)) * A * Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  let R := 16 * (S.L : ℝ) + 4
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let a (p : Bp S) := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc p.1
  let B := 768 * N * (S.L : ℝ) * K ^ 2 * m
  let L := (S.L : ℝ)
  let E := Real.exp (σ * R)
  let Q := Real.exp (-(σ * S.dF y.1 p₀.1))
  let D := √((N : ℝ) ^ 3) * B * √(L * Real.exp (ε * R))
  let I := Finset.univ.filter fun p : Bp S => S.dF y.1 p.1 ≤ R
  let C := constraintCutoffComm U h
  let vb (p : Bp S) := restr (↑(block(p.1)) : Set Fine) v
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have ha (p : Bp S) : 0 < a p := by
    have hs := SequenceAverages.a0_pos S
    dsimp only [a]
    positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have haR : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith only [hL, hRM]
  have hrow (p : Bp S) :
      n2 (restr (↑(block(y.1)) : Set Fine) (C (vb p))) ≤ if p ∈ I then D * A * E * Q else 0 := by
    by_cases hp : p ∈ I
    · rw [if_pos hp]
      have hp' := (Finset.mem_filter.mp hp).2
      have hr : a p / a y ≤ L * Real.exp (ε * R) := by
        have hh := (pow_sc_le_dF S y.1 p.1).1
        have he : Real.exp (ε * S.dF y.1 p.1) ≤ Real.exp (ε * R) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp' hε)
        refine (div_le_iff₀ (ha y)).mpr ?_
        have h := mul_le_mul_of_nonneg_left
          (hh.trans (mul_le_mul_of_nonneg_left he (by positivity))) (SequenceAverages.a0_pos S).le
        dsimp only [a, L]
        simpa only [mul_comm, mul_left_comm, mul_assoc] using h
      have hw : Real.exp (-(σ * S.dF p.1 p₀.1)) ≤ E * Q := by
        dsimp only [E, Q]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left (S.dF_triangle y.1 p.1 p₀.1) hσ,
          mul_le_mul_of_nonneg_left hp' hσ]
      let F := (N : ℝ) ^ 3 * (B * (a y)⁻¹) * (B * (a p)⁻¹)
      have hF : 0 ≤ F := by
        dsimp only [F]
        exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hB (inv_nonneg.mpr (ha y).le)))
          (mul_nonneg hB (inv_nonneg.mpr (ha p).le))
      have hscale : √F * a p = √((N : ℝ) ^ 3) * B * √(a p / a y) := by
        calc
          _ = √(F * (a p) ^ 2) := by rw [Real.sqrt_mul hF, Real.sqrt_sq (ha p).le]
          _ = √((√((N : ℝ) ^ 3) * B) ^ 2 * (a p / a y)) := by
            congr 1
            rw [mul_pow (√((N : ℝ) ^ 3)) B, Real.sq_sqrt (by positivity)]
            dsimp only [F]
            field_simp [(ha y).ne', (ha p).ne'] <;> ring
          _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hscale' : √F * a p ≤ D := by
        rw [hscale]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (by positivity)
      have hf := constraint_cutoff_comm_block_l2 U h haR hK hm hLip hQ y p (vb p) (restr_supp _ _)
      calc
        _ ≤ √F * n2 (vb p) := hf
        _ ≤ √F * (a p * A * Real.exp (-(σ * S.dF p.1 p₀.1))) :=
          mul_le_mul_of_nonneg_left (hprof p) (Real.sqrt_nonneg _)
        _ = (√F * a p) * A * Real.exp (-(σ * S.dF p.1 p₀.1)) := by ring
        _ ≤ (D * A) * (E * Q) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hscale' hA) hw (Real.exp_nonneg _) (by positivity)
        _ = _ := by ring
    · have hp' : R < S.dF y.1 p.1 := lt_of_not_ge fun he =>
        hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      rw [if_neg hp, constraint_cutoff_comm_zero_far U h hRM hn y p hp' (vb p) (restr_supp _ _), n2_zero]
  have hcard : (I.card : ℝ) ≤ E * c := by
    calc
      _ = ∑ _p ∈ I, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ I, E * Real.exp (-(σ * S.dF y.1 p.1)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := (Finset.mem_filter.mp hp).2
        dsimp only [E]
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hp' hσ])
      _ = E * ∑ p ∈ I, Real.exp (-(σ * S.dF y.1 p.1)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          (fun _ _ _ => Real.exp_nonneg _)).trans hsum) (Real.exp_nonneg _)
  let bl (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hpart : (∑ p : Bp S, vb p) = v := by
    have he (p : Bp S) : vb p = WalkGSeries.rst bl p v := by
      funext i x
      have hx : x ∈ (↑(block(p.1)) : Set Fine) ↔ bl x = p := by
        constructor
        · exact fun hn => Subtype.ext (bc_of_mem_blk S.toDomSeq p.2 hn)
        · intro hn
          have hk : bc S.toDomSeq x = p.1 := congrArg Subtype.val hn
          have hm := mem_blk_bc S x
          rwa [hk] at hm
      simp only [vb, restr, WalkGSeries.rst, hx]
    simp_rw [he]
    exact WalkGSeries.sum_rst bl v
  have hs :
      restr (↑(block(y.1)) : Set Fine) (C v) =
        ∑ p : Bp S, restr (↑(block(y.1)) : Set Fine) (C (vb p)) := by
    rw [← hpart, map_sum]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs with hx <;> simp
  change n2 (restr (↑(block(y.1)) : Set Fine) (C v)) ≤ _
  rw [hs]
  refine (Finset.le_sum_of_subadditive (fun f : Forms => n2 f) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => hrow p).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [show (Finset.univ.filter fun p : Bp S => p ∈ I) = I by ext p; simp]
  change (I.card : ℝ) * (D * A * E * Q) ≤ _
  refine (mul_le_mul_of_nonneg_right hcard (by dsimp only [E, Q]; positivity)).trans_eq ?_
  dsimp only [D, E, Q, R, B, ε, L]
  rw [show Real.exp (2 * σ * (16 * (S.L : ℝ) + 4)) =
      Real.exp (σ * (16 * (S.L : ℝ) + 4)) ^ 2 by rw [pow_two, ← Real.exp_add]; congr 1; ring]
  ring

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 3200000 in
-- If the output scale is too large, the cutoff vanishes on every box through the block.
/-- The constraint contribution with the actual retained cube cutoff.
Its block Hilbert–Schmidt norm gains (M^{-1}) at the inverse output
spacing, as required for the differentiated vector remainder. -/
theorem vector_dirichlet_constraint_comm_l2
    (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    {K C σ A c : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hQ : ∀ (v : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U v q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖v b.2 b.1‖)
    (y p₀ : Bp S) (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c)
    (v : Forms)
    (hprof : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) v) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc p.1) * A * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    let R := 16 * (S.L : ℝ) + 4
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let k := 776 * max C 3 * (S.L : ℝ) + 3
    let a := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
    n2 (restr (↑(block(y.1)) : Set Fine) (constraintCutoffComm U (hWDir S hM hR hD q) v)) ≤
      Real.exp (2 * σ * R) * c * √((N : ℝ) ^ 3) *
        (768 * N * S.L * K ^ 2 * (k * (S.L : ℝ) ^ 3 / ((S.L : ℝ) ^ S.mM * a))) *
        √(S.L * Real.exp (ε * R)) * A * Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  let a₀ := SequenceAverages.a0 S
  let a := a₀ * (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let h := hWDir S hM hR hD q
  let k := 776 * max C 3 * (S.L : ℝ) + 3
  let s := sM S q.1
  let M := (S.L : ℝ) ^ S.mM
  have ha₀ : 0 < a₀ := SequenceAverages.a0_pos S
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ha : 0 < a := mul_pos ha₀ (pow_pos hL₀ _)
  have hs : 0 < s := sM_pos (S := S) q.1
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hR₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith only [hRM, hL]
  have hR₂' : 2 * S.L ≤ S.R * S.L ^ S.mM := by exact_mod_cast hR₂
  have hm : 0 ≤ k / s := div_nonneg hk hs.le
  have hDlip (x z : Fine) : |h x - h z| ≤ a₀ * (k / s) * (Blocks.dinf x z : ℝ) := by
    refine (hWDir_lip S hM hR hD hC hLip q x z).trans_eq ?_
    change k / s * ((Blocks.dinf x z : ℝ) * a₀) = _
    ring
  by_cases hy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 3
  · have hpow : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ (q.1 : ℕ) * (S.L : ℝ) ^ 3 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hL hy
    have he : s = M * (S.L : ℝ) ^ (q.1 : ℕ) * a₀ := by
      dsimp only [s, M, sM, sp, a₀]
      change _ = _ * _ * eta S.L S.k
      push_cast
      ring
    have hma : k / s ≤ k * (S.L : ℝ) ^ 3 / (M * a) := by
      apply (div_le_div_iff₀ hs (by positivity : 0 < M * a)).mpr
      rw [he]
      calc
        _ = (k * M * a₀) * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by dsimp only [a]; ring
        _ ≤ (k * M * a₀) * ((S.L : ℝ) ^ (q.1 : ℕ) * (S.L : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring
    refine (constraint_cutoff_comm_block_profile_l2 U h hRM hn hK hm hσ hA hc hDlip hQ
      y p₀ hsum v hprof).trans ?_
    gcongr
  · have hne (x : Fine) (hx : h x ≠ 0) : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
      have hd := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hx)
      change _ < 2 / 3 * s at hd
      exact sc_le_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by linarith only [hd, hs])
    have hz : restr (↑(block(y.1)) : Set Fine) (constraintCutoffComm U h v) = 0 := by
      classical
      funext i x
      by_cases hx : x ∈ block(y.1)
      · have hsc := sc_of_mem_blk S y.2 hx
        have hx₀ : h x = 0 := by by_contra he; have := hne x he; omega
        have hb₀ (t : ℕ × Fine × Fin 4) (ht : t ∈ QB S) (hxt : (x, i) ∈ Bq S t.1 t.2.1 t.2.2)
            (b : Fine × Fin 4) (hb : b ∈ Bq S t.1 t.2.1 t.2.2) : h b.1 = 0 := by
          by_contra he
          have h₁ := (card_QB_bond S hR₂' (x, i)).2 t ht hxt
          change S.toDomSeq.sc x ≤ t.1 + 1 at h₁
          have h₂ := Xc_scale S hR₂ ht (Finset.mem_filter.mp hb).2.1
          have h₃ := hne b.1 he
          omega
        have hh₀ := constraintOp_zero_of_boxes S hn U 1 (HL h v) x i
          (fun t ht hxt b hb => by
            change (h b.1 : ℂ) • v b.2 b.1 = 0
            rw [hb₀ t ht hxt b hb, Complex.ofReal_zero, zero_smul])
        have hx' : x ∈ (↑(block(y.1)) : Set Fine) := hx
        rw [restr, if_pos hx']
        change (h x : ℂ) • SequenceAverages.constraintOp S (fun _ => True)
          (fun W => LogM (W : Mat)) U 1 v i x -
          SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U 1 (HL h v) i x = 0
        rw [hx₀, hh₀, Complex.ofReal_zero, zero_smul, sub_zero]
      · have hx' : x ∉ (↑(block(y.1)) : Set Fine) := hx
        simp only [restr, if_neg hx', Pi.zero_apply]
    change n2 (restr (↑(block(y.1)) : Set Fine) (constraintCutoffComm U h v)) ≤ _
    rw [hz, n2_zero]
    positivity

end WalkLocal
end CoreLean
