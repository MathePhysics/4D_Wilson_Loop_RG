import CoreLean.ConcreteAverageWeighted
import CoreLean.RemainderLink
import CoreLean.SequenceSymmetry

/-! The weighted quadratic correction for the concrete operators at a pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceIndex
  ConcretePairing PairConcrete SequenceOperators CompressedInverse BlockFormDirichlet.LayerBump
open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Layer" => LBond S

/-- The layer current obtained from the actual minimiser by the physical transpose. -/
def hpiTransposeCurrent {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) : Layer → Mat :=
  ConcretePairing.transpose (pairLB S N) (pairForm1 (aC S))
    (pairLB_nondegenerate S N) (Hpi S hG d) d.J

/-- The transposed current is the layer inverse applied to the averaged
perturbed Green response. Both inverses use the physical compressions. -/
theorem hpiTransposeCurrent_eq {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK0 : SequenceSymmetry.UnitG' S hG d) (hKM' : SequenceSymmetry.UnitM' S hG d)
    (hKπ : IsUnit (ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d)))
    (hBlock : IsUnit (ckern (piFun hG Layer)
      (Qseq S d.inN d.log d.U ∘ₗ Gpi S hG d ∘ₗ QseqStar S d.inN d.log d.U))) :
    hpiTransposeCurrent S hG d =
      cinv (piFun hG Layer) (Qseq S d.inN d.log d.U ∘ₗ Gpi S hG d ∘ₗ QseqStar S d.inN d.log d.U)
        (Qseq S d.inN d.log d.U (Gpi S hG d d.J)) := by
  let Q := Qseq S d.inN d.log d.U
  let Qs := QseqStar S d.inN d.log d.U
  let Gπ := Gpi S hG d
  let M := cinv (piFun hG Layer) (Q ∘ₗ Gπ ∘ₗ Qs)
  have hGs : ∀ A B, pairForm1 (aC S) (Gπ A) B = pairForm1 (aC S) A (Gπ B) :=
    SequenceSymmetry.Gpi_symm S hG d hK0 hKM' hKπ
  have hB (u v : Layer → Mat) :
      pairLB S N ((Q ∘ₗ Gπ ∘ₗ Qs) u) v = pairLB S N u ((Q ∘ₗ Gπ ∘ₗ Qs) v) := by
    change pairLB S N (Q (Gπ (Qs u))) v = pairLB S N u (Q (Gπ (Qs v)))
    calc
      _ = pairLB S N v (Q (Gπ (Qs u))) := pairLB_symm S N _ _
      _ = pairForm1 (aC S) (Qs v) (Gπ (Qs u)) := (QseqStar_spec S _ _ _ _ _).symm
      _ = pairForm1 (aC S) (Gπ (Qs u)) (Qs v) := pairForm1_symm _ _ _
      _ = pairForm1 (aC S) (Qs u) (Gπ (Qs v)) := hGs _ _
      _ = _ := QseqStar_spec S _ _ _ _ _
  have hMs : ∀ u v, pairLB S N (M u) v = pairLB S N u (M v) :=
    cinv_symm _ (piFun_idem hG _) (CriticalSequence.piFun_symm hG _) (fun a b _ _ => hB a b) hBlock
  change hpiTransposeCurrent S hG d = M (Q (Gπ d.J))
  apply sub_eq_zero.mp
  apply (pairLB_nondegenerate S N).1
  intro f
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  calc
    _ = pairForm1 (aC S) d.J (Hpi S hG d f) := transpose_spec _ _ _ _ _ _
    _ = pairForm1 (aC S) d.J (Gπ (Qs (M f))) := rfl
    _ = pairForm1 (aC S) (Gπ d.J) (Qs (M f)) := (hGs _ _).symm
    _ = pairForm1 (aC S) (Qs (M f)) (Gπ d.J) := pairForm1_symm _ _ _
    _ = pairLB S N (M f) (Q (Gπ d.J)) := QseqStar_spec S _ _ _ _ _
    _ = pairLB S N (Q (Gπ d.J)) (M f) := pairLB_symm S N _ _
    _ = _ := (hMs _ _).symm

/-- The order-minus-three bound on the transposed current, from the
order-minus-one estimate for the average and its layer inverse. -/
theorem hpiTransposeCurrent_le {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK0 : SequenceSymmetry.UnitG' S hG d) (hKM' : SequenceSymmetry.UnitM' S hG d)
    (hKπ : IsUnit (ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d)))
    (hBlock : IsUnit (ckern (piFun hG Layer)
      (Qseq S d.inN d.log d.U ∘ₗ Gpi S hG d ∘ₗ QseqStar S d.inN d.log d.U)))
    {B K C γ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hGreen : ∀ (A : Form) (M : ℝ), 0 ≤ M →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖A i x‖ ≤ M) →
      ∀ i x, vectorBlockSpacing S x * ‖Gpi S hG d A i x‖ ≤ B * M)
    (hAverage : ∀ (A : Form) (M : ℝ), 0 ≤ M →
      (∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ M) →
      ∀ c, c.ac * ‖Qseq S d.inN d.log d.U A c‖ ≤ K * M)
    (hInverse : ∀ (ν : Layer → Mat) (M : ℝ), 0 ≤ M →
      (∀ c, c.ac * ‖ν c‖ ≤ M) → ∀ c, c.ac ^ 3 *
        ‖cinv (piFun hG Layer) (Qseq S d.inN d.log d.U ∘ₗ Gpi S hG d ∘ₗ
          QseqStar S d.inN d.log d.U) ν c‖ ≤ C * M)
    (hJ : ∀ i x, vectorBlockSpacing S x ^ 3 * ‖d.J i x‖ ≤ γ) (c : Layer) :
    c.ac ^ 3 * ‖hpiTransposeCurrent S hG d c‖ ≤ (C * K * B) * γ := by
  rw [hpiTransposeCurrent_eq S hG d hK0 hKM' hKπ hBlock]
  have hGπ := hGreen d.J γ hγ hJ
  have hQ := hAverage (Gpi S hG d d.J) (B * γ) (mul_nonneg hB hγ) hGπ
  exact (hInverse _ (K * (B * γ)) (by positivity) hQ c).trans_eq (by ring)

/-- Sum the trace estimates for the boxes meeting a fine bond. -/
theorem layer_quadratic_bound_from_count
    (Q₂ : Form →ₗ[ℂ] Form →ₗ[ℂ] (Layer → Mat)) (D : Module.End ℂ Form) (μ : Layer → Mat)
    (hPair : ∀ X A, pairForm1 (aC S) X (D A) = 2 * pairLB S N μ (Q₂ X A))
    (A : Form) (i : Fin 4) (x : Fine) {n : ℕ}
    (hCard : (layerAveragesThrough S x i).card ≤ n) {w C : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hTerm : ∀ (Z : Mat) (c : Layer),
      w * ‖((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * Q₂ (sgl S i x Z) A c)‖ ≤
        if (x, i) ∈ layerAverageSupport S c then (a0 S)^4 * C * ‖Z‖ else 0) :
    w * ‖D A i x‖ ≤ 2 * (N : ℝ) * n * C := by
  classical
  have hCount : ((layerAveragesThrough S x i).card : ℝ) ≤ n := by exact_mod_cast hCard
  have hNorm := pairForm1_single_weighted_norm_le S (D A) i x (w := w)
    (K := 2 * (n : ℝ) * C) (by positivity) ?_
  · exact hNorm.trans_eq (by ring)
  intro Z
  let term (c : Layer) := ((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * Q₂ (sgl S i x Z) A c)
  let T := (a0 S)^4 * C * ‖Z‖
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  rw [show pairForm1 (a0 S : ℂ) (sgl S i x Z) (D A) = 2 * ∑ c : Layer, term c from hPair _ _,
    norm_mul, Complex.norm_ofNat]
  calc
    w * (2 * ‖∑ c : Layer, term c‖) ≤ 2 * (w * ∑ c : Layer, ‖term c‖) := by
      rw [mul_left_comm w 2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw) (by norm_num)
    _ = 2 * (∑ c : Layer, w * ‖term c‖) := by rw [Finset.mul_sum]
    _ ≤ 2 * (∑ c : Layer, if (x, i) ∈ layerAverageSupport S c then T else 0) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hTerm Z c) (by norm_num)
    _ = 2 * (((layerAveragesThrough S x i).card : ℝ) * T) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ 2 * ((n : ℝ) * T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCount hT) (by norm_num)
    _ = (a0 S)^4 * (2 * (n : ℝ) * C) * ‖Z‖ := by dsimp only [T]; ring

private theorem layer_quadratic_bound_from_terms
    (Q₂ : Form →ₗ[ℂ] Form →ₗ[ℂ] (Layer → Mat)) (D : Module.End ℂ Form) (μ : Layer → Mat)
    (hPair : ∀ X A, pairForm1 (aC S) X (D A) = 2 * pairLB S N μ (Q₂ X A))
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (A : Form) (i : Fin 4) (x : Fine) {w C : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hTerm : ∀ (Z : Mat) (c : Layer),
      w * ‖((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * Q₂ (sgl S i x Z) A c)‖ ≤
        if (x, i) ∈ layerAverageSupport S c then (a0 S)^4 * C * ‖Z‖ else 0) :
    w * ‖D A i x‖ ≤ 48 * (N : ℝ) * C := by
  exact (layer_quadratic_bound_from_count S Q₂ D μ hPair A i x
    (layerAveragesThrough_card_le S hRM x i) hw hC hTerm).trans_eq (by push_cast; ring)

set_option maxHeartbeats 1800000 in
-- A fine-bond probe cancels the fine and coarse volume factors.
/-- The weighted estimate for a quadratic correction represented by a
layer current. The volume and support estimates are shared by the
torus and supported Dirichlet operators. -/
theorem layer_quadratic_weighted_of_probe
    (Q₂ : Form →ₗ[ℂ] Form →ₗ[ℂ] (Layer → Mat)) (D : Module.End ℂ Form) (μ : Layer → Mat)
    (hPair : ∀ X A, pairForm1 (aC S) X (D A) = 2 * pairLB S N μ (Q₂ X A))
    {K γ ρ : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hCurrent : ∀ c, c.ac ^ 3 * ‖μ c‖ ≤ γ)
    (hProbe : ∀ (A : Form) (i : Fin 4) (x : Fine) (Z : Mat) (c : Layer) (m : ℝ), 0 ≤ m →
      (∀ e ∈ layerAverageSupport S c, ‖A e.2 e.1‖ ≤ m) →
      ‖Q₂ (sgl S i x Z) A c‖ ≤
        if (x, i) ∈ layerAverageSupport S c
        then K * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ * m else 0)
    (p : Bp S) (A : Form) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ i x, fineAveragingWeight S ρ 1 p x * ‖A i x‖ ≤ M)
    (i : Fin 4) (x : Fine) :
    fineAveragingWeight S ρ 3 p x * ‖D A i x‖ ≤
      48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * γ * M := by
  classical
  let w := fineAveragingWeight S ρ 3 p x
  let W (c : Layer) := layerAveragingWeight S ρ 1 p c
  let E := averagingWeightLoss S ρ
  let a := a0 S
  have hw : 0 ≤ w := mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  have hW (c : Layer) : 0 < W c := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos c.ac_pos _)
  have hE : 0 ≤ E := by dsimp only [E, averagingWeightLoss]; positivity
  have horder (c : Layer) : layerAveragingWeight S ρ 3 p c = c.ac ^ 2 * W c := by
    dsimp only [W, layerAveragingWeight]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
    ring
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    exact_mod_cast (show 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) by linarith)
  refine (layer_quadratic_bound_from_terms S Q₂ D μ hPair hRM₂ A i x hw
    (C := K * E ^ 2 * γ * M) (by positivity) ?_).trans_eq (by dsimp only [E]; ring)
  intro Z
  let Z₂ := Q₂ (sgl S i x Z) A
  let term (c : Layer) := ((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * Z₂ c)
  let T := a ^ 4 * (K * E ^ 2 * γ * M) * ‖Z‖
  intro c
  change w * ‖term c‖ ≤ if (x, i) ∈ layerAverageSupport S c then T else 0
  have hlocal (e : Fine × Fin 4) (he : e ∈ layerAverageSupport S c) :
      ‖A e.2 e.1‖ ≤ E * M / W c := by
    have hs := (averagingWeights_compare S hRM hρ (show |(1 : ℝ)| ≤ 3 by norm_num) p c e he).2
    apply (le_div_iff₀ (hW c)).mpr
    calc
      ‖A e.2 e.1‖ * W c ≤ ‖A e.2 e.1‖ * (E * fineAveragingWeight S ρ 1 p e.1) :=
        mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ = E * (fineAveragingWeight S ρ 1 p e.1 * ‖A e.2 e.1‖) := by ring
      _ ≤ E * M := mul_le_mul_of_nonneg_left (hA e.2 e.1) hE
  have hMrow : 0 ≤ E * M / W c := div_nonneg (mul_nonneg hE hM) (hW c).le
  have hrow := hProbe A i x Z c (E * M / W c) hMrow hlocal
  change ‖Z₂ c‖ ≤ _ at hrow
  by_cases hc : (x, i) ∈ layerAverageSupport S c
  · rw [ite_eq_left hc] at hrow ⊢
    have hscale : w * (c.ac * ‖μ c‖) ≤ W c * (E * γ) := by
      have hs := (averagingWeights_compare S hRM hρ (show |(3 : ℝ)| ≤ 3 by norm_num)
        p c (x, i) hc).1
      rw [horder] at hs
      calc
        _ ≤ (E * (c.ac ^ 2 * W c)) * (c.ac * ‖μ c‖) :=
          mul_le_mul_of_nonneg_right hs (mul_nonneg c.ac_pos.le (norm_nonneg _))
        _ = (W c * E) * (c.ac ^ 3 * ‖μ c‖) := by ring
        _ ≤ (W c * E) * γ := mul_le_mul_of_nonneg_left (hCurrent c) (mul_nonneg (hW c).le hE)
        _ = _ := by ring
    have ht := (norm_ntr_mul_le (μ c) (Z₂ c)).trans
      (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _)
        (hs_nonneg _) (norm_nonneg _))
    dsimp only [term]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg c.ac_pos.le _)]
    calc
      _ ≤ w * (c.ac ^ 4 * (‖μ c‖ * ‖Z₂ c‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (pow_nonneg c.ac_pos.le _)) hw
      _ ≤ w * (c.ac ^ 4 * (‖μ c‖ *
          (K * c.ac * (a^4 / c.ac^4) * ‖Z‖ * (E * M / W c)))) := by
        gcongr
      _ = (a^4 * K * ‖Z‖ * (E * M / W c)) * (w * (c.ac * ‖μ c‖)) := by
        field_simp [c.ac_pos.ne', (hW c).ne']
      _ ≤ (a^4 * K * ‖Z‖ * (E * M / W c)) * (W c * (E * γ)) :=
        mul_le_mul_of_nonneg_left hscale
          (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (a0_pos S).le _) hK)
            (norm_nonneg _)) hMrow)
      _ = T := by
        dsimp only [T]
        field_simp [(hW c).ne']
  · rw [ite_eq_right hc] at hrow ⊢
    dsimp only [term]
    rw [norm_le_zero_iff.mp hrow]
    simp [ntr]

set_option maxHeartbeats 1800000 in
-- Compare the tested fine spacing with each layer spacing before summing.
/-- A local bound for the quadratic correction using only the support
boxes through the tested bond on which the layer current can be nonzero. -/
theorem layer_quadratic_local_of_probe
    (Q₂ : Form →ₗ[ℂ] Form →ₗ[ℂ] (Layer → Mat)) (D : Module.End ℂ Form) (μ : Layer → Mat)
    (hPair : ∀ X A, pairForm1 (aC S) X (D A) = 2 * pairLB S N μ (Q₂ X A))
    {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (I : Set Layer) (hZero : ∀ c ∉ I, μ c = 0)
    (hCurrent : ∀ c, c.ac ^ 3 * ‖μ c‖ ≤ γ)
    (hProbe : ∀ (A : Form) (i : Fin 4) (x : Fine) (Z : Mat) (c : Layer) (m : ℝ), 0 ≤ m →
      (∀ e ∈ layerAverageSupport S c, ‖A e.2 e.1‖ ≤ m) →
      ‖Q₂ (sgl S i x Z) A c‖ ≤
        if (x, i) ∈ layerAverageSupport S c
        then K * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ * m else 0)
    (A : Form) (i : Fin 4) (x : Fine) (M : ℝ) (hM : 0 ≤ M)
    (hLocal : ∀ c ∈ I, (x, i) ∈ layerAverageSupport S c →
      ∀ e ∈ layerAverageSupport S c, ‖A e.2 e.1‖ ≤ M) :
    vectorBlockSpacing S x ^ 2 * ‖D A i x‖ ≤ 48 * (N : ℝ) * (K * (S.L : ℝ)^2 * γ * M) := by
  classical
  let a := a0 S
  let w := vectorBlockSpacing S x ^ 2
  have hw : 0 ≤ w := sq_nonneg _
  refine layer_quadratic_bound_from_terms S Q₂ D μ hPair hRM A i x hw (by positivity) ?_
  intro Z c
  let Y := Q₂ (sgl S i x Z) A c
  by_cases hBox : (x, i) ∈ layerAverageSupport S c
  · rw [ite_eq_left hBox]
    by_cases hc : c ∈ I
    · have hRow := hProbe A i x Z c M hM (hLocal c hc hBox)
      rw [ite_eq_left hBox] at hRow
      have hSc := (card_QB_bond S hRM (x, i)).2 (rowIndex S c) (rowIndex_mem S c) hBox
      have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have hSpacing : vectorBlockSpacing S x ≤ (S.L : ℝ) * c.ac := by
        have hAc : c.ac = a * (S.L : ℝ) ^ c.scale := by
          unfold LBond.ac LBond.scale sp a
          ring
        rw [vectorBlockSpacing, hAc]
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hSc) (a0_pos S).le).trans_eq ?_
        change a * (S.L : ℝ) ^ (c.scale + 1) = _
        rw [pow_succ]
        ring
      have hScale : w * (c.ac * ‖μ c‖) ≤ (S.L : ℝ)^2 * γ := calc
        _ ≤ ((S.L : ℝ) * c.ac)^2 * (c.ac * ‖μ c‖) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le hSpacing 2)
            (mul_nonneg c.ac_pos.le (norm_nonneg _))
        _ = (S.L : ℝ)^2 * (c.ac^3 * ‖μ c‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hCurrent c) (sq_nonneg _)
      have hTrace : ‖ntr (μ c * Y)‖ ≤ ‖μ c‖ * ‖Y‖ :=
        (norm_ntr_mul_le (μ c) Y).trans
          (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _)
            (hs_nonneg _) (norm_nonneg _))
      change w * ‖((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * Y)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg c.ac_pos.le _)]
      calc
        _ ≤ w * (c.ac ^ 4 * (‖μ c‖ * ‖Y‖)) := by gcongr
        _ ≤ w * (c.ac ^ 4 * (‖μ c‖ * (K * c.ac * (a^4 / c.ac^4) * ‖Z‖ * M))) := by gcongr
        _ = (a^4 * K * ‖Z‖ * M) * (w * (c.ac * ‖μ c‖)) := by
          field_simp [c.ac_pos.ne']
        _ ≤ (a^4 * K * ‖Z‖ * M) * ((S.L : ℝ)^2 * γ) :=
          mul_le_mul_of_nonneg_left hScale (by dsimp only [a]; positivity)
        _ = _ := by dsimp only [a]; ring
    · simp only [hZero c hc, zero_mul, ntr, trace_zero, mul_zero, norm_zero]
      positivity
  · let m := ∑ e ∈ layerAverageSupport S c, ‖A e.2 e.1‖
    have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hmA (e : Fine × Fin 4) (he : e ∈ layerAverageSupport S c) : ‖A e.2 e.1‖ ≤ m :=
      Finset.single_le_sum (fun b _ => norm_nonneg (A b.2 b.1)) he
    have hRow := hProbe A i x Z c m hm hmA
    rw [ite_eq_right hBox, norm_le_zero_iff] at hRow
    simp only [ite_eq_right hBox, hRow, mul_zero, ntr, trace_zero, norm_zero, le_refl]

/-- The actual second-order correction takes weighted fields of order
minus one to sources of order minus three. The inputs are the local
single-bond bound for the second derivative of the layer average,
and the unweighted order-minus-three bound on the transposed current. -/
theorem delta2_weighted_of_probe {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (h2 : ∀ c, ContDiffAt ℂ 2 (remMap S d.inN d.log d.U c) 0)
    {K γ ρ : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hCurrent : ∀ c, c.ac ^ 3 * ‖hpiTransposeCurrent S hG d c‖ ≤ γ)
    (hProbe : ∀ (A : Form) (i : Fin 4) (x : Fine) (Z : Mat) (c : Layer) (m : ℝ), 0 ≤ m →
      (∀ e ∈ layerAverageSupport S c, ‖A e.2 e.1‖ ≤ m) →
      ‖C2 S d.inN d.log d.U (sgl S i x Z) A c‖ ≤
        if (x, i) ∈ layerAverageSupport S c
        then K * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ * m else 0)
    (p : Bp S) (A : Form) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ i x, fineAveragingWeight S ρ 1 p x * ‖A i x‖ ≤ M)
    (i : Fin 4) (x : Fine) :
    fineAveragingWeight S ρ 3 p x * ‖Delta2 S hG d A i x‖ ≤
      48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * γ * M := by
  refine layer_quadratic_weighted_of_probe S (C2 S d.inN d.log d.U)
    (Delta2 S hG d) (hpiTransposeCurrent S hG d) ?_ hK hγ hρ hRM hCurrent hProbe p A M hM hA i x
  intro X Y
  rw [← Delta2_symm, RemainderLink.Delta2_polar S hG d h2, pairForm1_symm]
  exact congrArg (fun z : ℂ => 2 * z) (transpose_spec _ _ _ _ _ _).symm

end

end CoreLean.WalkLocal
