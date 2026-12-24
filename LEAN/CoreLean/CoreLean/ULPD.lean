module

public import CoreLean.ULPC
public import CoreLean.BlockInverseIV
public import CoreLean.UnitInverseRefInv

@[expose] public section

/-!
# `lem:unit-localised-positivity`: the row sums and the double commutators

* `row_sum_dF`: `Σ_{c' ∈ S}e^{-(δ/2)d(c₋, c'₋)} ≤ 4c₁(½, δ)` over a set of bonds of one layer (at most four at a first
  end, `fiber_card_le_four`, and `eq:summation`, `row_sum_dB`), for `RM ≥ r₁(½, δ)`;
* `hW_sq_sum_le`: `Σ_□(h̄_□(c) - h̄_□(c'))² ≤ 2N_𝒟Λ²d(c₋, c'₋)²`, `Λ = C_hL/M_w` (`hWDir_lip_all`; the functions `h̄_□`
  vanish at a point outside the cubes `□̃⁰` which contain it, which are among the `N_𝒟` keys of the point,
  `card_pointKeys_le`);
* `dc_weight_le`: `½·2N_𝒟Λ²d²·N_𝒟C_Ue^{-δ_Ud} ≤ 3N_𝒟²C_UΛ²δ_U^{-2}e^{-δ_Ud/2}` (`dsq_exp_le`, `16/e² ≤ 3`).
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  BlockFormDirichlet

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The row sums over a set of bonds of one layer.** -/
lemma row_sum_dF (R : Set (LBond S)) (n : ℕ) (hRn : ∀ c ∈ R, c.1.1 = n) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {δ : ℝ} (hδ : 0 < δ) (hr1 : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (c : LBond S)
    (hc : c ∈ R) :
    ∑ c' ∈ Finset.univ.filter (· ∈ R), Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) ≤
      4 * (S.toContSeq).c1 (1 / 2) δ := by
  have h := row_sum_dB R n hRn hRM hδ rfl hr1 ⟨c, hc⟩
  refine le_of_eq_of_le ?_ h
  rw [Finset.sum_subtype (Finset.univ.filter (· ∈ R)) (p := (· ∈ R)) (fun x => by simp)]
  refine Finset.sum_congr rfl fun c' _ => ?_
  unfold dB
  rw [layerInitialCenter_val S hRM, layerInitialCenter_val S hRM]
  ring_nf

/-- **The weights of the double commutators**: `Σ_□(h̄_□(c) - h̄_□(c'))² ≤ 2N_𝒟Λ²d²`. -/
lemma hW_sq_sum_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (c c' : LBond S) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
        (hWDir S hM hR hD q.1 (cm c) - hWDir S hM hR hD q.1 (cm c')) ^ 2 ≤
      2 * countND RW * (Cpu S.L * (S.L : ℝ) ^ 2 * S.L * S.dF (cm c) (cm c') / (S.L : ℝ) ^ S.mM) ^ 2 := by
  set Λd := Cpu S.L * (S.L : ℝ) ^ 2 * S.L * S.dF (cm c) (cm c') / (S.L : ℝ) ^ S.mM with hΛd
  -- the cubes at a point
  obtain ⟨A, hAdef⟩ : ∃ A : Site (SequenceAverages.N0 S) →
      Finset {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      A = fun x => Finset.univ.filter fun q => x ∈ enl q.1 0 := ⟨_, rfl⟩
  have hmemA : ∀ x q, q ∈ A x ↔ x ∈ enl q.1 0 := fun x q => by rw [hAdef]; simp
  have hA : ∀ x, ((A x).card : ℝ) ≤ countND RW := fun x => by
    have hinj : ((A x).map ⟨fun q => (q.1, (0 : Fin (RW + 1))), fun q q' h => Subtype.ext (Prod.ext_iff.1 h).1⟩)
        ⊆ pointKeys hD (RW := RW) x := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hk
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2, ?_⟩
      exact enl_mono q.1 (by simp) ((hmemA x q).1 hq)
    have h1 := Finset.card_le_card hinj
    rw [Finset.card_map] at h1
    exact (Nat.cast_le.2 h1).trans (card_pointKeys_le hsep x)
  -- the terms vanish outside `A(c₋) ∪ A(c'₋)` and are at most `Λ²d²`
  have hterm : ∀ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      (hWDir S hM hR hD q.1 (cm c) - hWDir S hM hR hD q.1 (cm c')) ^ 2 ≤
        (if q ∈ A (cm c) ∪ A (cm c') then Λd ^ 2 else 0) := fun q => by
    split_ifs with hq
    · have h := hWDir_lip_all hD q.1 c c'
      rw [← hΛd] at h
      exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    · have h1 : cm c ∉ enl q.1 0 := fun h => hq (Finset.mem_union_left _ ((hmemA _ q).2 h))
      have h2 : cm c' ∉ enl q.1 0 := fun h => hq (Finset.mem_union_right _ ((hmemA _ q).2 h))
      rw [hWDir_zero_of_not_mem0 hD h1, hWDir_zero_of_not_mem0 hD h2]; norm_num
  refine le_trans (Finset.sum_le_sum fun q _ => hterm q) ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hu : ((A (cm c) ∪ A (cm c')).card : ℝ) ≤ ((A (cm c)).card : ℝ) + (A (cm c')).card := by
    exact_mod_cast Finset.card_union_le _ _
  have h2 := add_le_add (hA (cm c)) (hA (cm c'))
  have hΛ := sq_nonneg Λd
  nlinarith only [hu, h2, hΛ]

/-- **The entries of the double commutators**: `½·2N_𝒟Λ²d²·N_𝒟C_Ue^{-δ_Ud} ≤ 3N_𝒟²C_UΛ₀²δ_U^{-2}e^{-δ_Ud/2}` with
`Λ = Λ₀d`. -/
lemma dc_weight_le {ND CU Λ₀ δU d : ℝ} (hCU : 0 ≤ CU) (hδU : 0 < δU) (hd : 0 ≤ d) :
    1 / 2 * (2 * ND * (Λ₀ * d) ^ 2) * (ND * CU * Real.exp (-(δU * d))) ≤
      3 * ND ^ 2 * CU * Λ₀ ^ 2 / δU ^ 2 * Real.exp (-(δU / 2 * d)) := by
  have h1 := dsq_exp_le (half_pos hδU) hd
  have he1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have h2 : (2 / (Real.exp 1 * (δU / 2))) ^ 2 ≤ 3 / δU ^ 2 := by
    rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (7 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
    nlinarith [sq_nonneg δU]
  have hsplit : Real.exp (-(δU * d)) = Real.exp (-(δU / 2 * d)) * Real.exp (-(δU / 2 * d)) := by
    rw [← Real.exp_add]; ring_nf
  have hk : 0 ≤ ND ^ 2 * CU * Λ₀ ^ 2 := by positivity
  calc 1 / 2 * (2 * ND * (Λ₀ * d) ^ 2) * (ND * CU * Real.exp (-(δU * d)))
      = ND ^ 2 * CU * Λ₀ ^ 2 * (d ^ 2 * Real.exp (-(δU / 2 * d))) * Real.exp (-(δU / 2 * d)) := by
        rw [hsplit]; ring
    _ ≤ ND ^ 2 * CU * Λ₀ ^ 2 * (3 / δU ^ 2) * Real.exp (-(δU / 2 * d)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans h2) hk) (Real.exp_pos _).le
    _ = 3 * ND ^ 2 * CU * Λ₀ ^ 2 / δU ^ 2 * Real.exp (-(δU / 2 * d)) := by ring

end WalkFamilies
end CoreLean
