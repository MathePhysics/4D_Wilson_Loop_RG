module

public import CoreLean.TW6
public import CoreLean.WalkTA6d
public import CoreLean.SupW15

@[expose] public section

/-! # `lem:transposed-walks`(ii): the block norm of a transposed walk term `(0, a₀²G'^T_ωk, 0)` of positive length

BALABAN_CORE.tex, proof of `lem:transposed-walks`(ii) (l. 10158–10166). As `transposed_walk_pos` for the source
`D^*_{𝐔}k`, with the identity source: the input factor is the sum of the block pieces on the blocks of `□₀`
(`input_decomp_id`), each with the profile of `input_id_profile` (value `a_y²` times the scale factor, with the
rate `ε = 2 log L/(R L^{m_M})`), so `transposed_profile` and `output_stage` give the bound with the factor
`a₀a_{j(y)}` of the exponent `1`.
* `transposed_walk_pos_id`. -/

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

/-- **The block norm of a transposed walk term of positive length with the identity source.** -/
theorem transposed_walk_pos_id (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U Vn : Config N (SequenceAverages.N0 S))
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
    (hfq : CubeFrame hM hR hme heM hD U α q)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K c : ℝ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (hρε : 0 < 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * S.dF x.1 z.1)) ≤ c)
    (n : ℕ) (k : Fine → Mat) (y : Bp S) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR q,
      WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (m ++ [q]) y z (Dω z)) :
    let σ := (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2
    let E := Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3))
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
        ((SequenceAverages.a0 S : ℂ) ^ 2 * (-1 : ℂ) ^ n) • scalarDirichletTransposeFactor hM hR hme heM hD U qn
          (WalksG.applyE (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) m
            ((hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
              (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) k)),
        (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      (B + 96 * (S.L : ℝ) ^ 2 * (K * E + 257 * B)) * (B * c) ^ m.length *
        (c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (SequenceAverages.a0 S * aB S y) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(σ * Dω z)) * nrmB S k z := by
  intro σ E
  classical
  have hσ : σ = (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 := rfl
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 7 / 8 * dsf0 S := ⟨_, rfl⟩
  rw [← hεdef, ← hρdef] at hρε hsum hσ
  have hds := dsf0_pos S
  have hε : 0 ≤ ε := hεdef ▸ mul_nonneg zero_le_two (div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le)
  have hρδ : ρ ≤ dsf0 S := by rw [hρdef]; linarith
  set F := fun (r : Cube S hM hR) (w : Fine → Mat) => scalarDirichletTransposeFactor hM hR hme heM hD U r w
  set T := hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q with hT
  let μz := fun z : Bp S => T (blockPiece k z)
  let w := fun z : Bp S => WalksG.applyE F m (μz z)
  -- the term as the output factor applied to a sum over the block pieces
  have hterm : scalarDirichletTransposeFactor hM hR hme heM hD U qn (WalksG.applyE F m (T k)) =
      ∑ z ∈ ptsB hM hR q, scalarDirichletTransposeFactor hM hR hme heM hD U qn (w z) := by
    rw [input_decomp_id hme heM hD U q k]
    rw [applyE_sum (fun r => scalarDirichletTransposeFactor hM hR hme heM hD U r), map_sum]
  change (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
    ((SequenceAverages.a0 S : ℂ) ^ 2 * (-1 : ℂ) ^ n) •
      scalarDirichletTransposeFactor hM hR hme heM hD U qn (WalksG.applyE F m (T k)),
    (0 : Form1 N (SequenceAverages.N0 S))) y ≤ _
  rw [hterm]
  have hout := output_stage hM hR hme heM hD hLT hRM3 U Vn hM₃ hm he hR₀ hwide hΩ hC₁ hLip hC₂ hSecond qn
    hUVn hDatan hVTn hβ₀ hβ₁ hB hCoef hK0 hK ((SequenceAverages.a0 S : ℂ) ^ 2 * (-1 : ℂ) ^ n) (ptsB hM hR q) w y
  refine hout.trans ?_
  have hc : ‖(SequenceAverages.a0 S : ℂ) ^ 2 * (-1 : ℂ) ^ n‖ = SequenceAverages.a0 S ^ 2 := by
    rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (SequenceAverages.a0_pos S)]
  rw [hc]
  -- the profiles of the pieces
  have hc0 : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  have hprof : ∀ z ∈ ptsB hM hR q, ∑ p ∈ ptsB hM hR qn, Real.exp (-(dsf0 S * S.dF y.1 p.1)) * nrmB S (w z) p ≤
      (B * c) ^ m.length * (c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S y ^ 2) *
        nrmB S k z) * Real.exp (-(σ * Dω z)) := by
    intro z _
    have hin := input_id_profile hme heM U hM₃ hm he hR₀ hD hwide hC₁ hLip hC₂ hSecond q hfq k y z
    refine (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρδ (S.dF_nonneg _ _)))) (nrmB_nonneg _ _)).trans ?_
    have hA0 : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S y ^ 2 :=
      mul_nonneg (mul_nonneg (le_max_left _ _) (by positivity)) (by positivity)
    have hmu1 : ∀ p, p ∉ ptsB hM hR q → nrmB S (μz z) p = 0 := fun p hp => hin.1 p hp
    have hmu2 : ∀ p ∈ ptsB hM hR q, nrmB S (μz z) p ≤
        (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S y ^ 2) * Real.exp (ε * S.dF y.1 p.1) *
          Real.exp (-(ρ * S.dF z.1 p.1)) * nrmB S k z := fun p hp => by
      rw [hεdef, hρdef]; exact hin.2 p hp
    have hP := transposed_profile hM hR hme heM hD U hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond hB hCoef
      (ρ := ρ) (ε := ε) (c := c) hε hρε hρδ hsum qn q m hfr (μz z) y z hA0 (nrmB_nonneg _ _) hmu1 hmu2 (Dω z)
      (hDω z (by assumption))
    rw [hσ]
    exact hP
  have hsumz : ∑ z ∈ ptsB hM hR q, ∑ p ∈ ptsB hM hR qn,
        Real.exp (-(dsf0 S * S.dF y.1 p.1)) * nrmB S (w z) p ≤
      ∑ z ∈ ptsB hM hR q, (B * c) ^ m.length * (c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 *
        aB S y ^ 2) * nrmB S k z) *
        Real.exp (-(σ * Dω z)) := Finset.sum_le_sum hprof
  have hKout : 0 ≤ B + 96 * (S.L : ℝ) ^ 2 * (K * E + 257 * B) := by
    have := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    positivity
  have ha : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ * (SequenceAverages.a0 S ^ 2 *
      (B + 96 * (S.L : ℝ) ^ 2 * (K * E + 257 * B))) :=
    mul_nonneg (inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le)
      (mul_nonneg (pow_nonneg (SequenceAverages.a0_pos S).le 2) hKout)
  refine (mul_le_mul_of_nonneg_left hsumz ha).trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have ha0 := (SequenceAverages.a0_pos S).ne'
  have haB := (aB_pos S y).ne'
  field_simp

end CoreLean.WalkFamilies
