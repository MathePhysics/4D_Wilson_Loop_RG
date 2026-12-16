import CoreLean.UnitInverseRefInv

/-!
# `lem:unit-localised-positivity`: the pairing of functions on bonds

The Hilbert–Schmidt pairing `⟨μ, 𝒮μ⟩_h = Σ_{c ∈ S} tr(μ(c)^*(𝒮μ)(c))` of the proof of
`lem:unit-localised-positivity` (with the normalised trace `ntr` and `hs2`), in terms of the entries of `𝒮`:
* `apply_eq_sum_entry`: `(Aμ)(c) = Σ_{c'} A[c, c']μ(c')`, and over a set containing the support of `μ`;
* `kernel_pair_le`: `|Σ_{c, c' ∈ S} tr(μ(c)^*e[c, c']μ(c'))| ≤ √N K Σ_c |μ(c)|²` if `‖e[c, c']Z‖ ≤ k(c, c')‖Z‖` and the
  row and column sums of `k` are at most `K` (the inequality of Cauchy and Schwarz for the Hilbert–Schmidt pairing,
  `‖X‖ ≤ √N|X|`, and the test of Schur);
* `ims_pair`: the localisation `⟨μ, 𝒮μ⟩ = Σ_□⟨h̄_□μ, 𝒮h̄_□μ⟩ + Σ_{c,c'}½Σ_□(h̄_□(c) - h̄_□(c'))²⟨μ(c), 𝒮[c, c']μ(c')⟩`
  for real `h̄_□` with `Σ_□h̄_□² = 1` on `S` (`eq:ims-localisation`, in entries).
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal Finset

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- The entry `A[c, c']` as a linear map of `𝔤^c`-matrices. -/
def entryL (A : Dat) (c c' : LBond S) : Mat →L[ℂ] Mat :=
  (ContinuousLinearMap.proj c).comp (A.comp (ContinuousLinearMap.single ℂ (fun _ : LBond S => Mat) c'))

omit [NeZero N] in
lemma entryL_apply (A : Dat) (c c' : LBond S) (Z : Mat) : entryL A c c' Z = entry A c c' Z := by
  simp [entryL, entry, Pi.single]

/-- `(Aμ)(c)` over a set containing the support of `μ` (`apply_eq_sum_entry`). -/
lemma apply_eq_sum_entry_supp (A : Dat) (R : Finset (LBond S)) (μ : LBond S → Mat) (hμ : ∀ c ∉ R, μ c = 0)
    (c : LBond S) : A μ c = ∑ c' ∈ R, entry A c c' (μ c') := by
  rw [apply_eq_sum_entry S]
  refine (Finset.sum_subset (Finset.subset_univ R) fun c' _ hc' => ?_).symm
  rw [hμ c' hc', show entry A c c' 0 = 0 from by unfold entry; simp]

omit [NeZero N] in
lemma hs2_conjTranspose (X : Mat) : hs2 Xᴴ = hs2 X := by
  unfold hs2 ntr
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

omit [NeZero N] in
lemma hs_conjTranspose (X : Mat) : hs Xᴴ = hs X := by unfold hs; rw [hs2_conjTranspose]

/-- **The test of Schur for the Hilbert–Schmidt pairing.** -/
theorem kernel_pair_le (R : Finset (LBond S)) (e : LBond S → LBond S → Mat → Mat) (k : LBond S → LBond S → ℝ)
    (hk0 : ∀ c c', 0 ≤ k c c') (he : ∀ c ∈ R, ∀ c' ∈ R, ∀ Z, ‖e c c' Z‖ ≤ k c c' * ‖Z‖) {K : ℝ}
    (hrow : ∀ c ∈ R, ∑ c' ∈ R, k c c' ≤ K) (hcol : ∀ c' ∈ R, ∑ c ∈ R, k c c' ≤ K) (μ : LBond S → Mat) :
    ‖∑ c ∈ R, ∑ c' ∈ R, ntr ((μ c)ᴴ * e c c' (μ c'))‖ ≤ Real.sqrt N * K * ∑ c ∈ R, hs2 (μ c) := by
  set a : LBond S → ℝ := fun c => hs (μ c) with ha
  have ha0 : ∀ c, 0 ≤ a c := fun c => hs_nonneg _
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  -- each term
  have hterm : ∀ c ∈ R, ∀ c' ∈ R, ‖ntr ((μ c)ᴴ * e c c' (μ c'))‖ ≤ Real.sqrt N * (k c c' * (a c * a c')) :=
    fun c hc c' hc' => by
      have h1 := norm_ntr_mul_le (μ c)ᴴ (e c c' (μ c'))
      rw [hs_conjTranspose] at h1
      have h2 : hs (e c c' (μ c')) ≤ k c c' * (Real.sqrt N * a c') :=
        (hs_le_opNorm (NeZero.pos N) _).trans ((he c hc c' hc' _).trans
          (mul_le_mul_of_nonneg_left (opNorm_le_sqrt_mul_hs _) (hk0 c c')))
      calc ‖ntr ((μ c)ᴴ * e c c' (μ c'))‖ ≤ a c * hs (e c c' (μ c')) := h1
        _ ≤ a c * (k c c' * (Real.sqrt N * a c')) := mul_le_mul_of_nonneg_left h2 (ha0 c)
        _ = Real.sqrt N * (k c c' * (a c * a c')) := by ring
  -- the test of Schur
  have hschur : ∑ c ∈ R, ∑ c' ∈ R, k c c' * (a c * a c') ≤ K * ∑ c ∈ R, a c ^ 2 := by
    have hamgm : ∀ c c', k c c' * (a c * a c') ≤ k c c' * (a c ^ 2 + a c' ^ 2) / 2 := fun c c' => by
      have : a c * a c' ≤ (a c ^ 2 + a c' ^ 2) / 2 := by nlinarith only [sq_nonneg (a c - a c')]
      calc k c c' * (a c * a c') ≤ k c c' * ((a c ^ 2 + a c' ^ 2) / 2) := mul_le_mul_of_nonneg_left this (hk0 c c')
        _ = k c c' * (a c ^ 2 + a c' ^ 2) / 2 := by ring
    have h1 : ∑ c ∈ R, ∑ c' ∈ R, k c c' * a c ^ 2 ≤ K * ∑ c ∈ R, a c ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      rw [← Finset.sum_mul]
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_right (hrow c hc) (sq_nonneg _) |>.trans_eq (by ring)
    have h2 : ∑ c ∈ R, ∑ c' ∈ R, k c c' * a c' ^ 2 ≤ K * ∑ c ∈ R, a c ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun c' hc' => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hcol c' hc') (sq_nonneg _) |>.trans_eq (by ring)
    calc ∑ c ∈ R, ∑ c' ∈ R, k c c' * (a c * a c')
        ≤ ∑ c ∈ R, ∑ c' ∈ R, k c c' * (a c ^ 2 + a c' ^ 2) / 2 :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => hamgm c c'
      _ = (∑ c ∈ R, ∑ c' ∈ R, k c c' * a c ^ 2 + ∑ c ∈ R, ∑ c' ∈ R, k c c' * a c' ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun c' _ => by ring
      _ ≤ (K * ∑ c ∈ R, a c ^ 2 + K * ∑ c ∈ R, a c ^ 2) / 2 := by linarith only [h1, h2]
      _ = K * ∑ c ∈ R, a c ^ 2 := by ring
  have hsq : ∑ c ∈ R, a c ^ 2 = ∑ c ∈ R, hs2 (μ c) := Finset.sum_congr rfl fun c _ => hs_sq _
  calc ‖∑ c ∈ R, ∑ c' ∈ R, ntr ((μ c)ᴴ * e c c' (μ c'))‖
      ≤ ∑ c ∈ R, ∑ c' ∈ R, ‖ntr ((μ c)ᴴ * e c c' (μ c'))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => norm_sum_le _ _)
    _ ≤ ∑ c ∈ R, ∑ c' ∈ R, Real.sqrt N * (k c c' * (a c * a c')) :=
        Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun c' hc' => hterm c hc c' hc'
    _ = Real.sqrt N * ∑ c ∈ R, ∑ c' ∈ R, k c c' * (a c * a c') := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
    _ ≤ Real.sqrt N * (K * ∑ c ∈ R, a c ^ 2) := mul_le_mul_of_nonneg_left hschur hsN
    _ = Real.sqrt N * K * ∑ c ∈ R, hs2 (μ c) := by rw [hsq]; ring

omit [NeZero N] in
/-- **`eq:ims-localisation` in entries**: for real `h̄_q` with `Σ_q h̄_q(c)² = 1` at the bonds of `R`. -/
theorem ims_pair {κ : Type*} (R : Finset (LBond S)) (Q : Finset κ) (h : κ → LBond S → ℝ)
    (hsum : ∀ c ∈ R, ∑ q ∈ Q, h q c ^ 2 = 1) (e : LBond S → LBond S → Mat →L[ℂ] Mat) (μ : LBond S → Mat) :
    ∑ c ∈ R, ∑ c' ∈ R, ntr ((μ c)ᴴ * e c c' (μ c')) =
      ∑ q ∈ Q, ∑ c ∈ R, ∑ c' ∈ R, ntr (((h q c : ℂ) • μ c)ᴴ * e c c' ((h q c' : ℂ) • μ c')) +
      ∑ c ∈ R, ∑ c' ∈ R, ((1 / 2 * ∑ q ∈ Q, (h q c - h q c') ^ 2 : ℝ) : ℂ) * ntr ((μ c)ᴴ * e c c' (μ c')) := by
  have hterm : ∀ q c c', ntr (((h q c : ℂ) • μ c)ᴴ * e c c' ((h q c' : ℂ) • μ c')) =
      ((h q c * h q c' : ℝ) : ℂ) * ntr ((μ c)ᴴ * e c c' (μ c')) := fun q c c' => by
    rw [Matrix.conjTranspose_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul]
    unfold ntr
    rw [Matrix.trace_smul, Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [smul_eq_mul, Complex.ofReal_mul]
    ring
  simp only [hterm]
  rw [Finset.sum_comm (s := Q)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.sum_comm (s := Q), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c' hc' => ?_
  rw [← Finset.sum_mul, ← add_mul]
  have e1 : ∑ q ∈ Q, h q c * h q c' = 1 - 1 / 2 * ∑ q ∈ Q, (h q c - h q c') ^ 2 := by
    have : ∀ q, (h q c - h q c') ^ 2 = h q c ^ 2 + h q c' ^ 2 - 2 * (h q c * h q c') := fun q => by ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum c hc, hsum c' hc', ← Finset.mul_sum]
    ring
  have e2 : (∑ q ∈ Q, ((h q c * h q c' : ℝ) : ℂ)) + ((1 / 2 * ∑ q ∈ Q, (h q c - h q c') ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_add, e1]; push_cast; ring
  rw [e2, one_mul]

end WalkFamilies
end CoreLean
