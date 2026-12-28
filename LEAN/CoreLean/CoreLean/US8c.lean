module

public import CoreLean.UnitFormSite
public import CoreLean.US8b

@[expose] public section

/-! # `lem:unit-second-entry`, US8c: the entries of the operator of the term of the current

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The term of the current": the second term of `eq:unit-form` with
the datum `w` is `-2a_n³Σ_{c ∈ 𝖼(𝒪)}tr((Lq_c)⁻¹C̃^{(2)}(B, B')(c) w(b₀(c)))` (`curW_eq_sum`: `hB` on the central bonds is
the datum `a_n^{-1}hB`, and the pairing of the data carries `a_c⁴ = a_n⁴`); "the value `(𝒥_κB')(b)` is a sum over the at
most sixteen bonds `c` with `b ∈ B¹(c)` of transposed maps, of norms of at most `N` times those of the maps": here
`‖(curOpW_wX)(b)‖ ≤ 16NΛ` if `a_n³‖(Lq_c)⁻¹C̃^{(2)}(δ_bZ, X)(c)‖‖w(b₀(c))‖ ≤ ‖δ_bZ‖_cΛ` at every `c` (`curOpW_site_le`;
the boxes cover `b` at most eight times, `sum_normC_deltaB_le_set`).
* `qinvV`, `lbc`, `curW_eq_sum`, `curOpW_site_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Bd" => Fin 4 × Site (nn (hS S) S.mT S.k n)
local notation "Cc" => {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}

variable (S n) in
/-- `(Lq_c)⁻¹` at `V`. -/
abbrev qinvV (V : Config N (nn (hS S) S.mT S.k n)) (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) :
    Mat →L[ℂ] Mat :=
  Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • qc V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))

/-- The bond of the layers carried by the central bond `b₀(c)` of `c ∈ 𝖼(𝒪)`. -/
abbrev lbc (hn : n < S.k) (c : Cc) : LBond (oldSeq S n) :=
  lbOf hn (cb (hS S) S.mT S.k n c.1) (central_mem_bO S hn c.1 c.2)

/-- **The pairing of `Emb hD` with the data**: `⟨Emb hD, w⟩ = a_n³Σ_{c ∈ 𝖼(𝒪)}tr((Lq_c)⁻¹D(c) w(b₀(c)))`. -/
lemma pairLB_embB_hmapV (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n))
    (D : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat) (w : Dat) :
    pairLB (oldSeq S n) N (embB S n (hmapV S n V D)) w =
      ∑ c : Cc, (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) * ntr (qinvV S n V c.1 (D c.1) * w (lbc hn c)) := by
  have ha : (((sp S.L S.k n : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 sp_pos'.ne'
  have e1 : embB S n (hmapV S n V D) = ∑ c ∈ Finset.univ.filter (· ∈ cO S n),
      embB S n (deltaB (cb (hS S) S.mT S.k n c) (qinvV S n V c (D c))) := by
    show embBL S n (hmapV S n V D) = _
    rw [hmapV, map_sum]
    rfl
  rw [e1, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_subtype (Finset.univ.filter (· ∈ cO S n)) (p := fun c => c ∈ cO S n) (fun c => by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [embB_deltaB hn (central_mem_bO S hn c.1 c.2), pairLB_apply',
    Finset.sum_eq_single (lbc hn c) (fun c' _ hc' => by simp [Pi.single_eq_of_ne hc', ntr]) (by simp)]
  rw [Pi.single_eq_same, ac_of_fromBO (fromBO_lbOf hn _), Matrix.smul_mul, ntr_smul]
  have e : (((sp S.L S.k n ^ 4 : ℝ) : ℂ)) * (((sp S.L S.k n : ℝ) : ℂ))⁻¹ = (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) := by
    push_cast; field_simp
  rw [← mul_assoc, e]

/-- **The current term as a sum over `𝖼(𝒪)`.** -/
lemma curW_eq_sum (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat) (B B' : Fm) :
    curW S n V w B B' = -(2 * ∑ c : Cc, (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) *
      ntr (qinvV S n V c.1 (Ct2bil V B B' (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) *
        w (lbc hn c))) := by
  rw [curW, pairLB_embB_hmapV hn]

/-- **The site bound of `curOpW`.** -/
lemma curOpW_site_le (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat) (b : Bd) (X : Fm) {Λ : ℝ}
    (hΛ : 0 ≤ Λ)
    (hc : ∀ (c : Cc) (Z : Mat), sp S.L S.k n ^ 3 *
      (‖qinvV S n V c.1 (Ct2bil V (deltaB b Z) X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S))‖ *
        ‖w (lbc hn c)‖) ≤ normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 (deltaB b Z) * Λ) :
    ‖curOpW S n V w X b.1 b.2‖ ≤ N * (16 * Λ) := by
  refine norm_le_of_ntr_le (by positivity) fun Z => ?_
  have hG : ntr (Z * curOpW S n V w X b.1 b.2) = curW S n V w (deltaB b Z) X := by
    rw [← pF_deltaB, curOpW_spec]
  rw [hG, curW_eq_sum hn, norm_neg, norm_mul, Complex.norm_two]
  have hsp := sp_pos' (S := S) (n := n)
  have hterm : ∀ c : Cc, ‖(((sp S.L S.k n ^ 3 : ℝ) : ℂ)) *
      ntr (qinvV S n V c.1 (Ct2bil V (deltaB b Z) X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) *
        w (lbc hn c))‖ ≤ normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 (deltaB b Z) * Λ := fun c => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_ntr_le_mul _ _) (by positivity)).trans (hc c Z)
  have hcnt : ∑ c : Cc, normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 (deltaB b Z) ≤ 8 * ‖Z‖ := by
    have h := sum_normC_deltaB_le_set (N := N) ((Finset.univ : Finset Cc).map (Function.Embedding.subtype _))
      (h := hS S) (m := S.mT) hn b Z
    rwa [Finset.sum_map] at h
  calc 2 * ‖∑ c : Cc, (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) *
        ntr (qinvV S n V c.1 (Ct2bil V (deltaB b Z) X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) *
          w (lbc hn c))‖
      ≤ 2 * ∑ c : Cc, normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 (deltaB b Z) * Λ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => hterm c)) (by norm_num)
    _ = 2 * ((∑ c : Cc, normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 (deltaB b Z)) * Λ) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * ((8 * ‖Z‖) * Λ) := by gcongr
    _ = 16 * Λ * ‖Z‖ := by ring

end WalkFamilies
end CoreLean

end
