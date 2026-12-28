module

public import CoreLean.WalkLemmaStatements
public import CoreLean.MW2d

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the entries of `Δ^{(2)}_w`

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the bound of a term* (l. 10431): "testing the defining identity
with `A₁` equal to `Z` on `b` and `0` elsewhere". `delta2w_pair`: where `A ↦ B^{(j)}(c)` is `C²` at the bonds with
`w(c) ≠ 0`, `⟨A₁, Δ^{(2)}_wA₂⟩ = 2(w, 𝖢^{(2)}(A₁, A₂))_w` (the symmetrisation of `symOp` is then trivial, `C2_symm`);
`delta2w_entry_le`: the entry `‖(Δ^{(2)}_wA)(x, i)‖ ≤ 48NKM` from the single-probe bounds of `𝖢^{(2)}` at the layer bonds
whose support contains `(x, i)`, with `a_c‖w(c)‖m_c ≤ M` (`layer_quadratic_bound_from_count`, at most `24` such bonds).
* `dataFunctional_eq`, `delta2w_pair`, `delta2w_entry_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete MultiscaleAverages ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
/-- **The functional of the data** is twice the pairing of the layers: `2Σ_ca_c⁴tr ν(c)w(c) = 2(w, ν)_w`. -/
lemma dataFunctional_eq (w ν : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    dataFunctional w ν = 2 * pairLB S N w ν := by
  simp only [dataFunctional, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.mulRight_apply, LinearMap.smul_apply,
    Matrix.traceLinearMap_apply, smul_eq_mul, pairLB, CriticalConcrete.pairF, wpair_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ntr, Matrix.trace_mul_comm]
  push_cast
  ring

omit [NeZero N] in
/-- **The pairing identity of `Δ^{(2)}_w`**: where the maps `A ↦ B^{(j)}(c)` are `C²` at `0` at the bonds with
`w(c) ≠ 0`, `⟨A₁, Δ^{(2)}_wA₂⟩ = 2(w, 𝖢^{(2)}(A₁, A₂))_w`. -/
lemma delta2w_pair (U : Config N (SequenceAverages.N0 S)) (w : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (h2 : ∀ c, w c ≠ 0 → ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (X A : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) X (delta2w U w A) = 2 * pairLB S N w (C2 S (fun _ => True) logM U X A) := by
  have hsym : ∀ A₁ A₂ : Form1 N (SequenceAverages.N0 S),
      pairLB S N w (C2 S (fun _ => True) logM U A₁ A₂) = pairLB S N w (C2 S (fun _ => True) logM U A₂ A₁) := by
    intro A₁ A₂
    simp only [pairLB, CriticalConcrete.pairF, wpair_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : w c = 0
    · simp [hc, ntr]
    · rw [RemainderLink.C2_symm S _ _ U c (h2 c hc) A₁ A₂]
  rw [pairForm1_symm, delta2w, symOp_spec]
  simp only [LinearMap.compr₂_apply, dataFunctional_eq, hsym A X]
  ring

/-- **The entries of `Δ^{(2)}_w`** from the single-probe bounds of `𝖢^{(2)}`: if at every layer bond `c` with
`w(c) ≠ 0` the map `A ↦ B^{(j)}(c)` is `C²` at `0`, the probe `𝖢^{(2)}(e_{(x,i)}Z, A)(c)` is at most
`Ka_c(a₀/a_c)⁴‖Z‖m_c` when `(x, i)` lies in the support of `c` and vanishes otherwise, and `a_c‖w(c)‖m_c ≤ M` at the bonds
whose support contains `(x, i)`, then `‖(Δ^{(2)}_wA)(x, i)‖ ≤ 48NKM`. -/
lemma delta2w_entry_le (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S))
    (w : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (h2 : ∀ c, w c ≠ 0 → ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (A : Form1 N (SequenceAverages.N0 S)) (i : Fin 4) (x : Site (SequenceAverages.N0 S))
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (m : LBond S → ℝ)
    (hC2 : ∀ c (Z : Matrix (Fin N) (Fin N) ℂ), w c ≠ 0 →
      ‖C2 S (fun _ => True) logM U (SFBounds.sgl S i x Z) A c‖ ≤
        if (x, i) ∈ WalkLocal.layerAverageSupport S c
        then K * c.ac * ((a0 S) ^ 4 / c.ac ^ 4) * ‖Z‖ * m c else 0)
    (hw : ∀ c, (x, i) ∈ WalkLocal.layerAverageSupport S c → c.ac * ‖w c‖ * m c ≤ M) :
    ‖delta2w U w A i x‖ ≤ 48 * N * K * M := by
  have h := WalkLocal.layer_quadratic_bound_from_count S (C2 S (fun _ => True) logM U) (delta2w U w) w
    (fun X A' => delta2w_pair U w h2 X A') A i x (WalkLocal.layerAveragesThrough_card_le S hRM x i)
    (w := 1) (C := K * M) zero_le_one (mul_nonneg hK hM) ?_
  · rw [one_mul] at h
    exact h.trans_eq (by push_cast; ring)
  intro Z c
  rw [one_mul]
  have ha := c.ac_pos
  by_cases hwc : w c = 0
  · simp only [hwc, zero_mul, ntr, Matrix.trace_zero, mul_zero, norm_zero]
    split_ifs <;> positivity
  have hb := hC2 c Z hwc
  have ht := (norm_ntr_mul_le (w c) (C2 S (fun _ => True) logM U (SFBounds.sgl S i x Z) A c)).trans
    (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _) (hs_nonneg _) (norm_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ha.le _)]
  split_ifs with hx
  · simp only [hx, ↓reduceIte] at hb
    have hwc' := hw c hx
    calc c.ac ^ 4 * ‖ntr (w c * C2 S (fun _ => True) logM U (SFBounds.sgl S i x Z) A c)‖
        ≤ c.ac ^ 4 * (‖w c‖ * (K * c.ac * ((a0 S) ^ 4 / c.ac ^ 4) * ‖Z‖ * m c)) :=
          mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
            (pow_nonneg ha.le _)
      _ = (a0 S) ^ 4 * K * ‖Z‖ * (c.ac * ‖w c‖ * m c) := by field_simp
      _ ≤ (a0 S) ^ 4 * K * ‖Z‖ * M :=
          mul_le_mul_of_nonneg_left hwc' (by have := SequenceAverages.a0_pos S; positivity)
      _ = (a0 S) ^ 4 * (K * M) * ‖Z‖ := by ring
  · simp only [hx, ↓reduceIte] at hb
    rw [norm_le_zero_iff.mp hb, mul_zero]
    simp [ntr]

end WalkFamilies
end CoreLean

end
