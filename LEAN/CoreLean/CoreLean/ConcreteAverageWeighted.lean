import CoreLean.BlockFormBumpEntries
import CoreLean.WalkConstrLocal2
import CoreLean.WalkVectorDirichletScaledWeight

/-! Weighted bounds for the actual layer average and its transpose. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SmallFieldBlocks SFBounds
  ConcretePairing BlockFormDirichlet.LayerBump
open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Layer" => LBond S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qstar[" U "]" => QseqStar S (fun _ => True) logM U

/-- The fine bonds in the support box of a layer average. -/
def layerAverageSupport (c : Layer) : Finset (Fine × Fin 4) :=
  Bq S c.scale (initialFine S c) c.1.2.2

/-- Layer averages whose support box contains a given fine bond. -/
def layerAveragesThrough (x : Fine) (i : Fin 4) : Finset Layer := by
  classical
  exact univ.filter fun c => (x, i) ∈ layerAverageSupport S c

private lemma bondSpacing_eq (c : Layer) : c.ac = a0 S * (S.L : ℝ) ^ c.scale := by
  unfold LBond.ac LBond.scale sp
  ring

private lemma pairForm1_single_left (A : Form) (i : Fin 4) (x : Fine) (Z : Mat) :
    pairForm1 (a0 S : ℂ) (sgl S i x Z) A = (a0 S : ℂ)^4 * ntr (Z * A i x) := by
  rw [pairForm1_apply', Finset.sum_eq_single i]
  · rw [wpair_apply, Finset.sum_eq_single x]
    · simp [sgl]
    · intro z _ hz
      simp [sgl, hz, ntr]
    · simp
  · intro j _ hj
    simp [wpair_apply, sgl, hj, ntr]
  · simp

private theorem pairForm1_single_weighted_hs_le (A : Form) (i : Fin 4) (x : Fine)
    {w K : ℝ} (hK : 0 ≤ K)
    (h : ∀ Z : Mat, w * ‖pairForm1 (a0 S : ℂ) (sgl S i x Z) A‖ ≤ a0 S ^ 4 * K * ‖Z‖) :
    w * hs (A i x) ≤ Real.sqrt N * K := by
  let Y := A i x
  let a := a0 S
  have ha : 0 < a := a0_pos S
  have hProbe := h Yᴴ
  rw [pairForm1_single_left, Matrix.l2_opNorm_conjTranspose] at hProbe
  change w * ‖(a : ℂ)^4 * ntr (Yᴴ * Y)‖ ≤ a ^ 4 * K * ‖Y‖ at hProbe
  rw [Schur.ntr_conj_self, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (sq_nonneg _)] at hProbe
  have hY : w * hs Y ^ 2 ≤ K * ‖Y‖ := by
    apply le_of_mul_le_mul_left _ (pow_pos ha 4)
    calc
      a ^ 4 * (w * hs Y ^ 2) = w * (a ^ 4 * hs Y ^ 2) := by ring
      _ ≤ a ^ 4 * K * ‖Y‖ := hProbe
      _ = a ^ 4 * (K * ‖Y‖) := by ring
  have hSY := opNorm_le_sqrt_mul_hs Y
  change w * hs Y ≤ _
  by_cases h0 : hs Y = 0
  · rw [h0, mul_zero]
    positivity
  have hpos : 0 < hs Y := lt_of_le_of_ne (hs_nonneg _) (Ne.symm h0)
  apply le_of_mul_le_mul_left _ hpos
  calc
    hs Y * (w * hs Y) = w * hs Y ^ 2 := by ring
    _ ≤ K * ‖Y‖ := hY
    _ ≤ K * (Real.sqrt N * hs Y) := mul_le_mul_of_nonneg_left hSY hK
    _ = hs Y * (Real.sqrt N * K) := by ring

/-- A one-bond test in the physical pairing bounds the matrix norm at that bond. -/
theorem pairForm1_single_weighted_norm_le (A : Form) (i : Fin 4) (x : Fine)
    {w K : ℝ} (hK : 0 ≤ K)
    (h : ∀ Z : Mat, w * ‖pairForm1 (a0 S : ℂ) (sgl S i x Z) A‖ ≤ a0 S ^ 4 * K * ‖Z‖) :
    w * ‖A i x‖ ≤ (N : ℝ) * K := by
  by_cases hw : 0 ≤ w
  · calc
      _ ≤ w * (Real.sqrt N * hs (A i x)) :=
        mul_le_mul_of_nonneg_left (opNorm_le_sqrt_mul_hs _) hw
      _ = Real.sqrt N * (w * hs (A i x)) := by ring
      _ ≤ Real.sqrt N * (Real.sqrt N * K) :=
        mul_le_mul_of_nonneg_left (pairForm1_single_weighted_hs_le S A i x hK h) (Real.sqrt_nonneg _)
      _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) (norm_nonneg _)).trans
      (mul_nonneg (Nat.cast_nonneg _) hK)

private lemma norm_single_probe (i : Fin 4) (x : Fine) (Z : Mat) (b : Fine × Fin 4) :
    ‖sgl S i x Zᴴ b.2 b.1‖ = if b = (x, i) then ‖Z‖ else 0 := by
  obtain ⟨z, j⟩ := b
  by_cases hj : j = i <;> by_cases hz : z = x <;>
    simp [sgl, hj, hz, Matrix.l2_opNorm_conjTranspose]

private lemma average_single_probe (U : Config N (SequenceAverages.N0 S)) {K : ℝ}
    (hRow : ∀ (A : Form) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (i : Fin 4) (x : Fine) (Z : Mat) (c : Layer) :
    c.ac ^ 4 * ‖Q[U] (sgl S i x Zᴴ) c‖ ≤
      (a0 S ^ 4 * K) * (if (x,i) ∈ layerAverageSupport S c then ‖Z‖ else 0) := by
  classical
  let T := layerAverageSupport S c
  have h := hRow (sgl S i x Zᴴ) (rowIndex S c) (rowIndex_mem S c)
  rw [← qseq_rowIndex S] at h
  change ‖Q[U] (sgl S i x Zᴴ) c‖ ≤
    K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ T, ‖sgl S i x Zᴴ b.2 b.1‖ at h
  simp only [norm_single_probe, Finset.sum_ite_eq'] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg c.ac_pos.le _)).trans_eq ?_
  rw [bondSpacing_eq, mul_pow]
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  let Lc := ((S.L : ℝ) ^ c.scale) ^ 4
  let Zt := if (x,i) ∈ T then ‖Z‖ else 0
  have hn : Lc ≠ 0 := (pow_pos (pow_pos hL _) _).ne'
  calc
    _ = (a0 S ^ 4 * K * Zt) * (Lc * Lc⁻¹) := by dsimp only [Lc, Zt]; ring
    _ = _ := by rw [mul_inv_cancel₀ hn, mul_one]

set_option maxHeartbeats 1800000 in
-- Test the physical transpose against one bond and cancel its site volume.
/-- The Hilbert–Schmidt norm of the actual transpose at one fine bond.
The physical layer weights cancel the factors in the row estimate. -/
theorem qseqStar_site_hs_le_of_rows (U : Config N (SequenceAverages.N0 S)) {K : ℝ} (hK : 0 ≤ K)
    (hRow : ∀ (A : Form) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (μ : Layer → Mat) (i : Fin 4) (x : Fine) :
    hs (Qstar[U] μ i x) ≤ Real.sqrt N * K * ∑ c ∈ layerAveragesThrough S x i, ‖μ c‖ := by
  classical
  let a := a0 S
  let M := ∑ c ∈ layerAveragesThrough S x i, ‖μ c‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  change hs (Qstar[U] μ i x) ≤ Real.sqrt N * K * M
  rw [mul_assoc]
  have h := pairForm1_single_weighted_hs_le S (Qstar[U] μ) i x
    (w := 1) (K := K * M) (mul_nonneg hK hM) (fun Z => by
      rw [one_mul, pairForm1_symm, QseqStar_spec]
      change ‖∑ c : Layer, ((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * Q[U] (sgl S i x Z) c)‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      have hterm (c : Layer) :
          ‖((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * Q[U] (sgl S i x Z) c)‖ ≤
            if (x,i) ∈ layerAverageSupport S c then a ^ 4 * K * ‖Z‖ * ‖μ c‖ else 0 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg c.ac_pos.le _)]
        have hin := (norm_ntr_mul_le (μ c) (Q[U] (sgl S i x Z) c)).trans
          (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _)
            (hs_nonneg _) (norm_nonneg _))
        refine (mul_le_mul_of_nonneg_left hin (pow_nonneg c.ac_pos.le _)).trans ?_
        have hsingle := average_single_probe S U hRow i x Zᴴ c
        rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hsingle
        calc
          _ = (c.ac ^ 4 * ‖Q[U] (sgl S i x Z) c‖) * ‖μ c‖ := by ring
          _ ≤ (a ^ 4 * K * (if (x,i) ∈ layerAverageSupport S c then ‖Z‖ else 0)) * ‖μ c‖ :=
            mul_le_mul_of_nonneg_right hsingle (norm_nonneg _)
          _ = _ := by split_ifs <;> simp
      refine (Finset.sum_le_sum fun c _ => hterm c).trans_eq ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      change a ^ 4 * K * ‖Z‖ * M = _
      ring)
  simpa only [one_mul] using h

set_option maxHeartbeats 1800000 in
-- Test the physical transpose against one bond and cancel its site volume.
/-- The actual transpose reads only the layer data whose boxes meet the
observed fine bond. The physical layer weights cancel the row factors. -/
theorem qseqStar_site_le_of_rows (U : Config N (SequenceAverages.N0 S)) {K : ℝ} (hK : 0 ≤ K)
    (hRow : ∀ (A : Form) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (μ : Layer → Mat) (i : Fin 4) (x : Fine) :
    ‖Qstar[U] μ i x‖ ≤ (N : ℝ) * K * ∑ c ∈ layerAveragesThrough S x i, ‖μ c‖ := by
  refine (opNorm_le_sqrt_mul_hs _).trans ?_
  exact (mul_le_mul_of_nonneg_left (qseqStar_site_hs_le_of_rows S U hK hRow μ i x)
    (Real.sqrt_nonneg _)).trans_eq (by
      rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)])

private lemma layerRow_injective : Function.Injective (rowIndex S) := by
  intro c c' h
  apply Subtype.ext
  refine Prod.ext (congrArg (fun q : ℕ × Fine × Fin 4 => q.1) h) (Prod.ext ?_ ?_)
  · have he := congrArg (fun q : ℕ × Fine × Fin 4 => S.ef q.2.1) h
    simpa only [rowIndex, ef_initialFine] using he
  · exact congrArg (fun q : ℕ × Fine × Fin 4 => q.2.2) h

/-- A fine bond lies in at most 24 of the layer support boxes. -/
theorem layerAveragesThrough_card_le (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (x : Fine) (i : Fin 4) :
    (layerAveragesThrough S x i).card ≤ 24 := by
  classical
  rw [← Finset.card_image_of_injective _ (layerRow_injective S)]
  refine (Finset.card_le_card ?_).trans (card_QB_bond S hRM (x,i)).1
  intro r hr
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
  exact Finset.mem_filter.2 ⟨rowIndex_mem S c, (Finset.mem_filter.1 hc).2⟩

private lemma nearby_rpow_scale {L η σ : ℝ} (hL : 1 ≤ L) (hη : 0 < η) (hσ : |σ| ≤ 3)
    {i j : ℕ} (hi : i ≤ j + 1) (hj : j ≤ i + 1) :
    (η * L ^ i) ^ σ ≤ L ^ 3 * (η * L ^ j) ^ σ := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hDiff : |(i : ℝ) - j| ≤ 1 := by
    have h1 : (i : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hi
    have h2 : (j : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hj
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : ((i : ℝ) - j) * σ ≤ 3 := by
    calc
      _ ≤ |((i : ℝ) - j) * σ| := le_abs_self _
      _ = |(i : ℝ) - j| * |σ| := abs_mul _ _
      _ ≤ 1 * 3 := mul_le_mul hDiff hσ (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have he (k : ℕ) : (η * L ^ k) ^ σ = η ^ σ * L ^ ((k : ℝ) * σ) := by
    rw [Real.mul_rpow hη.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
  rw [he, he, mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hLp]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (by
      change (i : ℝ) * σ ≤ 3 + (j : ℝ) * σ
      convert add_le_add_right hs ((j : ℝ) * σ) using 1 <;> ring)) (Real.rpow_nonneg hη.le _)

/-- Fine end of the weighted norms for layer averages. -/
def fineAveragingWeight (ρ σ : ℝ) (p : Bp S) (x : Fine) : ℝ :=
  Real.exp (ρ * S.dF (bc S.toDomSeq x) p.1) * vectorBlockSpacing S x ^ σ

/-- Layer end of the weighted norms for layer averages. -/
def layerAveragingWeight (ρ σ : ℝ) (p : Bp S) (c : Layer) : ℝ :=
  Real.exp (ρ * S.dF (bc S.toDomSeq (initialFine S c)) p.1) * c.ac ^ σ

/-- Loss when transferring a weight across the concrete support box. -/
def averagingWeightLoss (ρ : ℝ) : ℝ := (S.L : ℝ)^3 * Real.exp (ρ * (16 * S.L + 4))

/-- The weighted fine and layer norms agree up to the support-box loss. -/
theorem averagingWeights_compare
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : |σ| ≤ 3) (p : Bp S)
    (c : Layer) (e : Fine × Fin 4) (he : e ∈ layerAverageSupport S c) :
    fineAveragingWeight S ρ σ p e.1 ≤ averagingWeightLoss S ρ * layerAveragingWeight S ρ σ p c ∧
    layerAveragingWeight S ρ σ p c ≤ averagingWeightLoss S ρ * fineAveragingWeight S ρ σ p e.1 := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) ≤ S.L := zero_le_one.trans hL
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    exact_mod_cast (show 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) by linarith)
  have hRM₁ : 1 ≤ S.R * S.L ^ S.mM := Nat.mul_pos S.one_le_R (pow_pos S.Lpos _)
  let y := initialFine S c
  let j := c.scale
  have hRow : (j, y, c.1.2.2) ∈ QB S := rowIndex_mem S c
  have heB : e ∈ Bq S j y c.1.2.2 := he
  have heX : e.1 ∈ Xc S j y c.1.2.2 := (Finset.mem_filter.mp heB).2.1
  have hjy : y ∈ Blk S.toDomSeq j y := by
    have h := add_mem_Blk S c.property.1 (initialFine_inLat S c)
      (fun _ => (0 : ℤ)) (fun _ => by
        have hn : (0 : ℤ) ≤ (Blocks.half S.L j : ℤ) := Int.natCast_nonneg _
        exact ⟨neg_nonpos.mpr hn, hn⟩)
    have hzero : (fun _ : Fin 4 => ((0 : ℤ) : ZMod (SequenceAverages.N0 S))) = (0 : Fine) := by
      funext k
      simp
    rw [hzero, add_zero] at h
    exact h
  have hyX : y ∈ Xc S j y c.1.2.2 := Finset.mem_union.mpr (Or.inl hjy)
  have hsc₁ : j ≤ S.toDomSeq.sc e.1 + 1 := Xc_scale S (by exact_mod_cast hRM₂) hRow heX
  have hsc₂ : S.toDomSeq.sc e.1 ≤ j + 1 := (card_QB_bond S hRM₂ e).2 _ hRow heB
  have ha : 0 < a0 S := a0_pos S
  have hsf : vectorBlockSpacing S e.1 ^ σ ≤ (S.L : ℝ)^3 * c.ac ^ σ := by
    rw [bondSpacing_eq S]
    exact nearby_rpow_scale hL ha hσ hsc₂ hsc₁
  have hsl : c.ac ^ σ ≤ (S.L : ℝ)^3 * vectorBlockSpacing S e.1 ^ σ := by
    rw [bondSpacing_eq S]
    exact nearby_rpow_scale hL ha hσ hsc₁ hsc₂
  let xb := bc S.toDomSeq e.1
  let yb := bc S.toDomSeq y
  let rad := 16 * (S.L : ℝ) + 4
  have hxf : S.dF xb e.1 ≤ 2 := by
    rw [S.dF_comm]
    exact dF_bc_le S e.1
  have hyf : S.dF y yb ≤ 2 := dF_bc_le S y
  have hd : S.dF e.1 y ≤ 16 * S.L := Xc_dF S hRM hRM₁ hRow heX hyX
  have hDistance : S.dF xb yb ≤ rad := by
    dsimp only [rad]
    linarith only [hxf, hyf, hd, S.dF_triangle xb e.1 yb, S.dF_triangle e.1 y yb]
  have hreverse : S.dF yb xb ≤ rad := by rwa [S.dF_comm]
  have hw (x z : Fine) (h : S.dF x z ≤ rad) :
      Real.exp (ρ * S.dF x p.1) ≤ Real.exp (ρ * rad) * Real.exp (ρ * S.dF z p.1) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left ((S.dF_triangle x z p.1).trans
      (add_le_add h (le_refl (S.dF z p.1)))) hρ
    linarith only [hh]
  constructor
  · dsimp only [fineAveragingWeight, layerAveragingWeight, averagingWeightLoss]
    have h := mul_le_mul (hw xb yb hDistance) hsf
      (Real.rpow_nonneg (vectorBlockSpacing_pos S e.1).le _) (by positivity)
    exact h.trans_eq (by dsimp only [xb, yb, y, rad]; ring)
  · dsimp only [fineAveragingWeight, layerAveragingWeight, averagingWeightLoss]
    have h := mul_le_mul (hw yb xb hreverse) hsl (Real.rpow_nonneg c.ac_pos.le _) (by positivity)
    exact h.trans_eq (by dsimp only [xb, yb, y, rad]; ring)

set_option maxHeartbeats 900000 in
-- Apply the concrete support comparison before taking the row sum.
/-- Weighted bounds for the layer average and its physical transpose,
from the existing row estimate on the retained support boxes. -/
theorem qseq_weighted_bounds_of_rows (U : Config N (SequenceAverages.N0 S)) {K : ℝ} (hK : 0 ≤ K)
    (hRow : ∀ (A : Form) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : |σ| ≤ 3) (p : Bp S) :
    (∀ (A : Form) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ σ p x * ‖A i x‖ ≤ M) → ∀ c : Layer,
      layerAveragingWeight S ρ σ p c * ‖Q[U] A c‖ ≤ 8 * K * averagingWeightLoss S ρ * M) ∧
    ∀ (μ : Layer → Mat) (M : ℝ), 0 ≤ M →
      (∀ c, layerAveragingWeight S ρ σ p c * ‖μ c‖ ≤ M) → ∀ i x,
      fineAveragingWeight S ρ σ p x * ‖Qstar[U] μ i x‖ ≤
        24 * (N : ℝ) * K * averagingWeightLoss S ρ * M := by
  classical
  let E := averagingWeightLoss S ρ
  have hE : 0 ≤ E := by dsimp only [E, averagingWeightLoss]; positivity
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  constructor
  · intro A M hM hA c
    let T := layerAverageSupport S c
    let w := layerAveragingWeight S ρ σ p c
    have hw : 0 ≤ w := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg c.ac_pos.le _)
    have h := hRow A (rowIndex S c) (rowIndex_mem S c)
    rw [← qseq_rowIndex S] at h
    change ‖Q[U] A c‖ ≤ K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
      ∑ b ∈ T, ‖A b.2 b.1‖ at h
    have hterm (b : Fine × Fin 4) (hb : b ∈ T) : w * ‖A b.2 b.1‖ ≤ E * M := by
      have hw' := (averagingWeights_compare S hRM hρ hσ p c b hb).2
      exact (mul_le_mul_of_nonneg_right hw' (norm_nonneg _)).trans
        ((by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hA b.2 b.1) hE) :
           E * fineAveragingWeight S ρ σ p b.1 * ‖A b.2 b.1‖ ≤ E * M)
    have ht : (T.card : ℝ) ≤ 8 * ((S.L : ℝ) ^ c.scale) ^ 4 := by
      exact_mod_cast card_Bq S c.property.1 (initialFine_inLat S c) c.1.2.2
    have hPos : 0 < ((S.L : ℝ) ^ c.scale) ^ 4 := pow_pos (pow_pos hL _) _
    refine (mul_le_mul_of_nonneg_left h hw).trans ?_
    calc
      _ = (K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹) * ∑ b ∈ T, w * ‖A b.2 b.1‖ := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ (K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹) * ((T.card : ℝ) * (E * M)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans_eq ?_) (by positivity)
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹) * ((8 * ((S.L : ℝ) ^ c.scale)^4) * (E * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (mul_nonneg hE hM)) (by positivity)
      _ = _ := by
        calc
          _ = 8 * K * E * M * ((((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ((S.L : ℝ) ^ c.scale) ^ 4) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hPos.ne', mul_one]
  · intro μ M hM hμ i x
    let T := layerAveragesThrough S x i
    let w := fineAveragingWeight S ρ σ p x
    have hw : 0 ≤ w := mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
    have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by
      exact_mod_cast (show 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) by linarith)
    have ht : (T.card : ℝ) ≤ 24 := by exact_mod_cast layerAveragesThrough_card_le S hRM₂ x i
    have hterm (c : Layer) (hc : c ∈ T) : w * ‖μ c‖ ≤ E * M := by
      have hc' := (Finset.mem_filter.mp hc).2
      have hw' := (averagingWeights_compare S hRM hρ hσ p c (x,i) hc').1
      refine (mul_le_mul_of_nonneg_right hw' (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hμ c) hE
    refine (mul_le_mul_of_nonneg_left (qseqStar_site_le_of_rows S U hK hRow μ i x) hw).trans ?_
    have hNK : 0 ≤ (N : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK
    calc
      _ = ((N : ℝ) * K) * ∑ c ∈ T, w * ‖μ c‖ := by rw [← Finset.mul_sum]; ring
      _ ≤ ((N : ℝ) * K) * ((T.card : ℝ) * (E * M)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans_eq ?_) hNK
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) * K) * (24 * (E * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (mul_nonneg hE hM)) hNK
      _ = _ := by dsimp only [E]; ring



/-- The scaled entry of the layer block operator formed by an average, a
fine-lattice Green operator, and the physical transpose of the average. -/
def scaledLayerAverageGreenEntry (U : Config N (SequenceAverages.N0 S)) (Gₛ : Module.End ℂ Form)
    (c p : Layer) (Z : Mat) : Mat := by
  classical
  exact ((c.ac * (p.ac ^ 3)⁻¹ : ℝ) : ℂ) • Q[U] (Gₛ (Qstar[U] (Pi.single p Z))) c

set_option maxHeartbeats 1500000 in
-- Test the weighted operator on one layer bond and restore both entry spacings.
/-- An order-minus-three to order-minus-one Green estimate yields
exponential decay of the scaled entries of the concrete layer matrix. -/
theorem scaledLayerAverageGreenEntry_le (U : Config N (SequenceAverages.N0 S))
    (Gₛ : Module.End ℂ Form) {K B ρ : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRow : ∀ (A : Form) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hGreen : ∀ (p : Bp S) (A : Form) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 p x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 1 p x * ‖Gₛ A i x‖ ≤ B * M)
    (c p : Layer) (Z : Mat) :
    ‖scaledLayerAverageGreenEntry S U Gₛ c p Z‖ ≤
      (192 * (N : ℝ) * K ^ 2 * averagingWeightLoss S ρ ^ 2 * B) *
        Real.exp (-(ρ * S.dF (bc S.toDomSeq (initialFine S c)) (bc S.toDomSeq (initialFine S p)))) *
        ‖Z‖ := by
  classical
  let base : Bp S := ⟨bc S.toDomSeq (initialFine S p), bc_mem_detB S (initialFine S p)⟩
  let μ : Layer → Mat := Pi.single p Z
  let E := averagingWeightLoss S ρ
  let M := p.ac ^ 3 * ‖Z‖
  let T := 24 * (N : ℝ) * K * E * M
  let V := Gₛ (Qstar[U] μ)
  have hE : 0 ≤ E := by dsimp only [E, averagingWeightLoss]; positivity
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg p.ac_pos.le _) (norm_nonneg _)
  have hNK : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hμ (b : Layer) : layerAveragingWeight S ρ 3 base b * ‖μ b‖ ≤ M := by
    by_cases he : b = p
    · subst b
      simp [μ, layerAveragingWeight, base, S.dF_self, M]
    · simpa [μ, Pi.single_eq_of_ne he] using hM
  have hA := (qseq_weighted_bounds_of_rows S U hK hRow hRM hρ (by norm_num : |(3 : ℝ)| ≤ 3)
    base).2 μ M hM hμ
  have hV := hGreen base (Qstar[U] μ) T hT hA
  have hY := (qseq_weighted_bounds_of_rows S U hK hRow hRM hρ (by norm_num : |(1 : ℝ)| ≤ 3)
    base).1 V (B * T) (mul_nonneg hB hT) hV c
  let e := Real.exp (ρ * S.dF (bc S.toDomSeq (initialFine S c)) base.1)
  have he : 0 < e := Real.exp_pos _
  have hpc : 0 < p.ac ^ 3 := pow_pos p.ac_pos _
  have hY' : (e * c.ac) * ‖Q[U] V c‖ ≤ 8 * K * E * (B * T) := by
    simpa only [layerAveragingWeight, Real.rpow_one, e, E] using hY
  have hfactor : 0 ≤ e⁻¹ * (p.ac ^ 3)⁻¹ := mul_nonneg (inv_nonneg.mpr he.le) (inv_nonneg.mpr hpc.le)
  calc
    _ = (e⁻¹ * (p.ac ^ 3)⁻¹) * ((e * c.ac) * ‖Q[U] V c‖) := by
      rw [scaledLayerAverageGreenEntry, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg c.ac_pos.le (inv_nonneg.mpr hpc.le))]
      change (c.ac * (p.ac ^ 3)⁻¹) * ‖Q[U] V c‖ = _
      field_simp [he.ne']
      <;> ring
    _ ≤ (e⁻¹ * (p.ac ^ 3)⁻¹) * (8 * K * E * (B * T)) := mul_le_mul_of_nonneg_left hY' hfactor
    _ = _ := by
      rw [Real.exp_neg]
      dsimp only [T, M, E, e, base]
      field_simp [p.ac_pos.ne']
      <;> ring


end

end CoreLean.WalkLocal
