module

public import CoreLean.WalkTA6b
public import CoreLean.WalkTA6c

@[expose] public section

/-! # The block norm of a transposed walk term `(0, a₀G'^T_ωD^*k, 0)`

BALABAN_CORE.tex, l. 9826. A transposed walk term of positive length is
`a₀(-1)^n E'_{□_n}(E'_{□_{n-1}}⋯E'_{□₁}(h_{□₀}G'_{□₀}h_{□₀}D^*k))` (`walkT_cons_eq`). The source `k` is the sum of its
block pieces on the blocks of `□₀` (`input_decomp`), and the chain is linear (`applyE_sum`), so the output stage
(`output_stage`) bounds the block norm by the profiles of the pieces (`transposed_profile`), with the inputs bounded by
`input_factor_local` and the scales of the input points compared with that of `y` (`pow_sc_le_dF`):
`transposed_walk_pos`. The term of length `0` is the terminal factor (`terminal_stage`): `transposed_walk_zero`. In both
the factors `a₀` and `a_{j(y)}` of the norm cancel against those of the bounds. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The product of the factors of a list applied to a vector is `applyE`. -/
lemma applyE_prod_eq {Q V : Type*} [AddCommGroup V] [Module ℂ V] (E : Q → Module.End ℂ V) :
    ∀ (l : List Q) (v : V), (l.map E).prod v = WalksG.applyE (fun q w => E q w) l v
  | [], _ => rfl
  | q :: l, v => by
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, applyE_prod_eq E l v]
      rfl

omit [NeZero N] in
/-- `applyE` of linear factors is additive over finite sums. -/
lemma applyE_sum {Q V ι : Type*} [AddCommGroup V] [Module ℂ V] (E : Q → Module.End ℂ V) (l : List Q)
    (s : Finset ι) (v : ι → V) :
    WalksG.applyE (fun q w => E q w) l (∑ i ∈ s, v i) = ∑ i ∈ s, WalksG.applyE (fun q w => E q w) l (v i) := by
  rw [← applyE_prod_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => applyE_prod_eq E l (v i)

omit [NeZero N] in
/-- **A transposed walk term of positive length** is the transposed factor of its last cube applied to the chain of the
others applied to the input factor. -/
lemma walkT_cons_eq (U : Config N (SequenceAverages.N0 S)) (q qn : Cube S hM hR) (l m : List (Cube S hM hR))
    (hl : l.reverse = qn :: m) (g : Fine → Mat) :
    scalarDirichletWalkTLinear hM hR hme heM hD U q l g =
      ((-1 : ℂ) ^ l.length) • scalarDirichletTransposeFactor hM hR hme heM hD U qn
        (WalksG.applyE (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) m
          ((hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
            (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) g)) := by
  unfold scalarDirichletWalkTLinear
  rw [hl, LinearMap.smul_apply, mul_apply_eq_comp, List.map_cons, List.prod_cons, mul_apply_eq_comp,
    applyE_prod_eq]

omit [NeZero N] in
/-- A transposed walk term of length `0` is the input factor. -/
lemma walkT_nil_eq (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) (g : Fine → Mat) :
    scalarDirichletWalkTLinear hM hR hme heM hD U q [] g =
      (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) g := by
  unfold scalarDirichletWalkTLinear
  simp

/-- **The block norm of a transposed walk term of positive length.** -/
theorem transposed_walk_pos (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U Vn Vq : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (hΩ : ∀ x : Fine, S.ef x ∈ ΩD)
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (q qn : Cube S hM hR) (m : List (Cube S hM hR)) (hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r)
    (hUVn : ∀ μ x, x ∈ tcube S qn.1 (cubeC hM hR (q := qn)) 5 →
      x + unit _ μ ∈ tcube S qn.1 (cubeC hM hR (q := qn)) 5 → U μ x = Vn μ x)
    (hDatan : RetainedScalarWalkData S hM hR hme heM hD Vn α) (hVTn : ∀ y : Bp S, VectorBlockTransports S Vn y 2)
    (hUVq : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = Vq μ x)
    (hDataq : RetainedScalarWalkData S hM hR hme heM hD Vq α)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K J c : ℝ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (hJ0 : 0 ≤ J) (hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ J)
    (hρε : 0 < 7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * S.dF x.1 z.1)) ≤ c)
    (b : Bool) (κ : Fin 4) (n : ℕ) (k : Fine → Mat) (y : Bp S) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR q,
      WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (m ++ [q]) y z (Dω z)) :
    let σ := (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2
    let E := Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3))
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
        ((SequenceAverages.a0 S : ℂ) * (-1 : ℂ) ^ n) • scalarDirichletTransposeFactor hM hR hme heM hD U qn
          (WalksG.applyE (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) m
            ((hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
              (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) (Dd b U κ k))),
        (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      (B + 96 * (S.L : ℝ) ^ 2 * (K * E + 257 * B)) * (B * c) ^ m.length * (c * J * S.L) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(σ * Dω z)) * nrmB S k z := by
  intro σ E
  classical
  set ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hεdef
  set ρ := 7 / 8 * dsf0 S with hρdef
  have hds := dsf0_pos S
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hρδ : ρ ≤ dsf0 S := by rw [hρdef]; linarith
  set F := fun (r : Cube S hM hR) (w : Fine → Mat) => scalarDirichletTransposeFactor hM hR hme heM hD U r w
  set T := hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q with hT
  let μz := fun z : Bp S => T (Dd b U κ (blockPiece k z))
  let w := fun z : Bp S => WalksG.applyE F m (μz z)
  -- the term as the output factor applied to a sum over the block pieces
  have hterm : scalarDirichletTransposeFactor hM hR hme heM hD U qn (WalksG.applyE F m (T (Dd b U κ k))) =
      ∑ z ∈ ptsB hM hR q, scalarDirichletTransposeFactor hM hR hme heM hD U qn (w z) := by
    rw [input_decomp hM hR hme heM hD U q b κ k]
    rw [applyE_sum (fun r => scalarDirichletTransposeFactor hM hR hme heM hD U r), map_sum]
  change (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
    ((SequenceAverages.a0 S : ℂ) * (-1 : ℂ) ^ n) •
      scalarDirichletTransposeFactor hM hR hme heM hD U qn (WalksG.applyE F m (T (Dd b U κ k))),
    (0 : Form1 N (SequenceAverages.N0 S))) y ≤ _
  rw [hterm]
  have hout := output_stage hM hR hme heM hD hLT hRM3 U Vn hM₃ hm he hR₀ hwide hΩ hC₁ hLip hC₂ hSecond qn
    hUVn hDatan hVTn hβ₀ hβ₁ hB hCoef hK0 hK ((SequenceAverages.a0 S : ℂ) * (-1 : ℂ) ^ n) (ptsB hM hR q) w y
  refine hout.trans ?_
  have hc : ‖(SequenceAverages.a0 S : ℂ) * (-1 : ℂ) ^ n‖ = SequenceAverages.a0 S := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (SequenceAverages.a0_pos S)]
  rw [hc]
  -- the profiles of the pieces
  have hc0 : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  have hprof : ∀ z ∈ ptsB hM hR q, ∑ p ∈ ptsB hM hR qn, Real.exp (-(dsf0 S * S.dF y.1 p.1)) * nrmB S (w z) p ≤
      (B * c) ^ m.length * (c * (J * S.L * aB S y) * nrmB S k z) * Real.exp (-(σ * Dω z)) := by
    intro z _
    have hin := input_factor_local hM hR hme heM hD U Vq hM₃ hm he hR₀ hwide hC₁ hLip q hUVq hDataq b κ z
      (blockPiece k z) (fun x hx => blockPiece_of_not_mem k z hx) (nrmB_nonneg _ _) (norm_blockPiece_le k z)
    refine (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρδ (S.dF_nonneg _ _)))) (nrmB_nonneg _ _)).trans ?_
    have hprof := transposed_profile hM hR hme heM hD U hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond hB hCoef hε hρε
      hρδ hsum qn q m hfr (μz z) y z (A := J * S.L * aB S y) (Φ0 := nrmB S k z)
      (mul_nonneg (mul_nonneg hJ0 (by positivity)) (aB_pos S y).le) (nrmB_nonneg _ _)
      (fun p hp => (hin p).1 hp) ?_ (Dω z) (hDω z ‹_›)
    · exact hprof
    · intro p hp
      refine ((hin p).2 hp).trans ?_
      have hsc := (pow_sc_le_dF S y.1 p.1).1
      have hn := nrmB_nonneg (S := S) k z
      have hX : 0 ≤ Real.exp (-(7 / 8 * dsf0 S * S.dF p.1 z.1)) * nrmB S k z := by positivity
      rw [show S.dF p.1 z.1 = S.dF z.1 p.1 from S.dF_comm _ _]
      calc Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * (S.L : ℝ) ^ S.toDomSeq.sc p.1 *
            Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z
          = Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * ((S.L : ℝ) ^ S.toDomSeq.sc p.1 *
            (Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z)) := by ring
        _ ≤ J * ((S.L : ℝ) ^ S.toDomSeq.sc p.1 *
            (Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z)) :=
            mul_le_mul_of_nonneg_right hJ (by positivity)
        _ ≤ J * ((S.L * (S.L : ℝ) ^ S.toDomSeq.sc y.1 * Real.exp (ε * S.dF y.1 p.1)) *
            (Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc (by positivity)) hJ0
        _ = _ := by simp only [aB]; ring
  have hsumz : ∑ z ∈ ptsB hM hR q, ∑ p ∈ ptsB hM hR qn,
        Real.exp (-(dsf0 S * S.dF y.1 p.1)) * nrmB S (w z) p ≤
      ∑ z ∈ ptsB hM hR q, (B * c) ^ m.length * (c * (J * S.L * aB S y) * nrmB S k z) *
        Real.exp (-(σ * Dω z)) := Finset.sum_le_sum hprof
  have hKout : 0 ≤ B + 96 * (S.L : ℝ) ^ 2 * (K * E + 257 * B) := by
    have := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    positivity
  have ha : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ * (SequenceAverages.a0 S *
      (B + 96 * (S.L : ℝ) ^ 2 * (K * E + 257 * B))) :=
    mul_nonneg (inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le)
      (mul_nonneg (SequenceAverages.a0_pos S).le hKout)
  refine (mul_le_mul_of_nonneg_left hsumz ha).trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have ha0 := (SequenceAverages.a0_pos S).ne'
  have haB := (aB_pos S y).ne'
  field_simp

/-- **The block norm of a transposed walk term of length `0`.** -/
theorem transposed_walk_zero (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U Vq : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (hΩ : ∀ x : Fine, S.ef x ∈ ΩD)
    {α C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (q : Cube S hM hR)
    (hUVq : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = Vq μ x)
    (hDataq : RetainedScalarWalkData S hM hR hme heM hD Vq α) (hVTq : ∀ y : Bp S, VectorBlockTransports S Vq y 2)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {J Kt : ℝ} (hJ0 : 0 ≤ J) (hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ J) (hKt0 : 0 ≤ Kt)
    (hKt : scalarTransposeTerminalHolderCoeff S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤ Kt)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 7 / 8 * dsf0 S)
    (b : Bool) (κ : Fin 4) (k : Fine → Mat) (y : Bp S) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR q, Dω z ≤ S.dF y.1 z.1) :
    let E := Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
        (SequenceAverages.a0 S : ℂ) •
          (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
            (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) (Dd b U κ k),
        (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      (J * (S.L : ℝ) ^ 2 * E + 96 * (S.L : ℝ) ^ 2 * (Kt * (S.L : ℝ) ^ 2 * E + 257 * (J * (S.L : ℝ) ^ 2 * E))) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(σ * Dω z)) * nrmB S k z := by
  intro E
  have h := terminal_stage hM hR hme heM hD hLT hRM3 U Vq hM₃ hm he hR₀ hwide hΩ hC₁ hLip q hUVq hDataq hVTq
    hβ₀ hβ₁ hJ0 hJ hKt0 hKt (SequenceAverages.a0 S : ℂ) b κ k y
  refine h.trans ?_
  have hc : ‖(SequenceAverages.a0 S : ℂ)‖ = SequenceAverages.a0 S := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (SequenceAverages.a0_pos S)]
  rw [hc, ← mul_assoc, inv_mul_cancel₀ (SequenceAverages.a0_pos S).ne', one_mul]
  have hK : 0 ≤ J * (S.L : ℝ) ^ 2 * E + 96 * (S.L : ℝ) ^ 2 *
      (Kt * (S.L : ℝ) ^ 2 * E + 257 * (J * (S.L : ℝ) ^ 2 * E)) := by
    have := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    positivity
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => ?_) hK
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (nrmB_nonneg _ _)
  have hd := hDω z hz
  have hd0 := S.dF_nonneg y.1 z.1
  have hρ : 0 ≤ 7 / 8 * dsf0 S := by have := dsf0_pos S; positivity
  calc σ * Dω z ≤ σ * S.dF y.1 z.1 := mul_le_mul_of_nonneg_left hd hσ0
    _ ≤ 7 / 8 * dsf0 S * S.dF y.1 z.1 := mul_le_mul_of_nonneg_right hσ hd0

end CoreLean.WalkFamilies
