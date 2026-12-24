/-
`lem:partition-of-unity`(ii) at the sites of `T^{(0)}` of a sequence (BALABAN_CORE.tex): the first and the second
differences of `h_□` along the bonds, in the form used by `lem:walk-factor`(ii).

* `hpu_periodic`: `h_□` is periodic with the period `ℓ_𝕋` in each coordinate (`rep_add_int_mul`);
* `lift_add_unit`: the point of `x + e_μ` is that of `x` plus `a₀e_μ`, up to a period;
* `hW_add_unit`, `hW_sub_unit`: `h_□(x ± e_μ) = h_□(lift x ± a₀e_μ)`;
* `hW_first`: `|h_□(x ± e_μ) - h_□(x)| ≤ C₁a₀/(Ma_j)`; `hW_second`: `|h_□(x + e_μ) + h_□(x - e_μ) - 2h_□(x)| ≤
  C₂a₀²/(Ma_j)²`, with `C₁`, `C₂` depending on `L` only (`pu_lip`, `pu_second`, `prof_lip`, `prof_second`).
-/
module

public import CoreLean.WalkCommutatorFine

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices PartitionUnity WalkBridge

local notation "E" => Fin 4 → ℝ

section Periodic

variable {S : Scales}

lemma gT_periodic (s c t : ℝ) (m : ℤ) : gT S.hℓ s c (t + m * S.ℓ) = gT S.hℓ s c t := by
  unfold gT
  rw [show t + m * S.ℓ - c = (t - c) + m * S.ℓ by ring, rep_add_int_mul]

lemma φ_periodic (q : S.Idx) (y w : E) (hw : ∀ μ, ∃ m : ℤ, w μ = m * S.ℓ) : S.φ q (y + w) = S.φ q y := by
  unfold Scales.φ phiT
  refine Finset.prod_congr rfl fun μ _ => ?_
  obtain ⟨m, hm⟩ := hw μ
  rw [Pi.add_apply, hm, gT_periodic]

lemma hpu_periodic (D : Domains S) (q : S.Idx) (y w : E) (hw : ∀ μ, ∃ m : ℤ, w μ = m * S.ℓ) :
    D.hpu q (y + w) = D.hpu q y := by
  have hN : D.N2 (y + w) = D.N2 y := by
    unfold Domains.N2
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [φ_periodic q' y w hw]
  unfold Domains.hpu
  rw [hN, φ_periodic q y w hw]

end Periodic

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

/-- **The point of `x + e_μ`** is that of `x` plus `a₀e_μ`, up to a period of the torus. -/
lemma lift_add_unit (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    ∃ w : E, (∀ ν, ∃ m : ℤ, w ν = m * ellT S.L S.mT) ∧
      lift S (x + unit _ μ) = lift S x + eta S.L S.k • Pi.single μ (1 : ℝ) + w := by
  have hN := ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S)
  have hN1 : SequenceAverages.N0 S ≠ 1 := by
    rw [SequenceAverages.N0_eq S]; omega
  refine ⟨fun ν => lift S (x + unit _ μ) ν - lift S x ν - eta S.L S.k * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν, fun ν => ?_, ?_⟩
  · have hb : (((unit (SequenceAverages.N0 S) μ ν).val : ℕ) : ℝ) = (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν := by
      simp only [unit]
      by_cases h : ν = μ
      · subst h; simp [ZMod.val_one'' hN1]
      · simp [Pi.single_eq_of_ne h]
    have hv : ((x + unit (SequenceAverages.N0 S) μ : Site (SequenceAverages.N0 S)) ν).val =
        ((x ν).val + (unit (SequenceAverages.N0 S) μ ν).val) % SequenceAverages.N0 S := by
      rw [Pi.add_apply, ZMod.val_add]
    obtain ⟨qq, hqq⟩ : ∃ qq, qq = ((x ν).val + (unit (SequenceAverages.N0 S) μ ν).val) / SequenceAverages.N0 S :=
      ⟨_, rfl⟩
    have hdiv := Nat.mod_add_div ((x ν).val + (unit (SequenceAverages.N0 S) μ ν).val) (SequenceAverages.N0 S)
    rw [← hqq] at hdiv
    refine ⟨-(qq : ℤ), ?_⟩
    simp only [lift]
    rw [hv, ← hb, hN]
    have hr : ((((x ν).val + (unit (SequenceAverages.N0 S) μ ν).val) % SequenceAverages.N0 S : ℕ) : ℝ) =
        (((x ν).val : ℝ) + ((unit (SequenceAverages.N0 S) μ ν).val : ℝ)) - (SequenceAverages.N0 S : ℝ) * (qq : ℝ) := by
      have : ((((x ν).val + (unit (SequenceAverages.N0 S) μ ν).val) % SequenceAverages.N0 S +
          SequenceAverages.N0 S * qq : ℕ) : ℝ) = (((x ν).val + (unit (SequenceAverages.N0 S) μ ν).val : ℕ) : ℝ) := by
        rw [hdiv]
      push_cast at this ⊢
      linarith
    rw [hr]
    push_cast
    ring
  · funext ν; simp

/-- `h_□(x + e_μ) = h_□(lift x + a₀e_μ)`. -/
lemma hW_add_unit (q : (WalkBridge.toScales S hM hR).Idx) (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    hW S hM hR q (x + unit _ μ) = (WalkBridge.toDomains S hM hR).hpu q (lift S x + eta S.L S.k • Pi.single μ (1 : ℝ)) := by
  obtain ⟨w, hw, he⟩ := lift_add_unit x μ
  simp only [hW]
  rw [he]
  exact hpu_periodic _ q _ w hw

/-- `h_□(x - e_μ) = h_□(lift x - a₀e_μ)`. -/
lemma hW_sub_unit (q : (WalkBridge.toScales S hM hR).Idx) (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    hW S hM hR q (x - unit _ μ) = (WalkBridge.toDomains S hM hR).hpu q (lift S x - eta S.L S.k • Pi.single μ (1 : ℝ)) := by
  obtain ⟨w, hw, he⟩ := lift_add_unit (x - unit _ μ) μ
  rw [sub_add_cancel] at he
  have e : lift S x - eta S.L S.k • Pi.single μ (1 : ℝ) = lift S (x - unit _ μ) + w := by
    rw [he]; abel
  simp only [hW]
  rw [e]
  exact (hpu_periodic _ q _ w hw).symm

/-- **The first differences of `h_□` along the bonds**: `|h_□(x ± e_μ) - h_□(x)| ≤ K₁a₀/(Ma_j)`. -/
lemma hW_first {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (q : (WalkBridge.toScales S hM hR).Idx) (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    |hW S hM hR q (x + unit _ μ) - hW S hM hR q x| ≤
        (776 * max C 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k ∧
      |hW S hM hR q (x - unit _ μ) - hW S hM hR q x| ≤
        (776 * max C 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k := by
  have hK : 0 ≤ (776 * max C 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 := by
    have := (WalkBridge.toScales S hM hR).s_pos q.1
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have heta := eta_pos (k := S.k) S.Lpos
  have h1 : ((Blocks.dinf (x + unit (SequenceAverages.N0 S) μ) x : ℕ) : ℝ) ≤ 1 := by exact_mod_cast dinf_add_unit x μ
  have h2 : ((Blocks.dinf (x - unit (SequenceAverages.N0 S) μ) x : ℕ) : ℝ) ≤ 1 := by
    have := dinf_add_unit (x - unit (SequenceAverages.N0 S) μ) μ
    rw [sub_add_cancel, Blocks.dinf_comm] at this
    exact_mod_cast this
  constructor
  · refine (hW_lip S hM hR hC0 hC q _ x).trans ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith) hK
  · refine (hW_lip S hM hR hC0 hC q _ x).trans ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith) hK

lemma norm_smul_single_le (t : ℝ) (ht : 0 ≤ t) (μ : Fin 4) : ‖t • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ)‖ ≤ t := by
  refine (pi_norm_le_iff_of_nonneg ht).2 fun ν => ?_
  by_cases h : ν = μ
  · subst h; simp [abs_of_nonneg ht]
  · simp [Pi.single_eq_of_ne h, ht]

/-- **The second differences of `h_□` along the bonds**: `|h_□(x + e_μ) + h_□(x - e_μ) - 2h_□(x)| ≤ K₂a₀²/(Ma_j)²`. -/
lemma hW_second {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (q : (WalkBridge.toScales S hM hR).Idx) (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    |hW S hM hR q (x + unit _ μ) + hW S hM hR q (x - unit _ μ) - 2 * hW S hM hR q x| ≤
      (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 / (WalkBridge.toScales S hM hR).s q.1 ^ 2 := by
  have heta := eta_pos (k := S.k) S.Lpos
  set e : Fin 4 → ℝ := eta S.L S.k • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ)
  have hu : ‖e‖ ≤ (WalkBridge.toScales S hM hR).η := norm_smul_single_le _ heta.le μ
  have hv : ‖-e‖ ≤ (WalkBridge.toScales S hM hR).η := by rw [norm_neg]; exact hu
  have h := (WalkBridge.toDomains S hM hR).pu_second hC10 hC1 hC20 hC2 q (x := lift S x) (Set.mem_univ _) hu hv
  rw [hW_add_unit hM hR q x μ, hW_sub_unit hM hR q x μ]
  have e1 : lift S x + e + -e = lift S x := by abel
  have e2 : lift S x + -e = lift S x - e := by abel
  rw [e1, e2] at h
  have e3 : (WalkBridge.toDomains S hM hR).hpu q (lift S x + e) + (WalkBridge.toDomains S hM hR).hpu q (lift S x - e) -
      2 * hW S hM hR q x = -((WalkBridge.toDomains S hM hR).hpu q (lift S x) -
        (WalkBridge.toDomains S hM hR).hpu q (lift S x + e) - (WalkBridge.toDomains S hM hR).hpu q (lift S x - e) +
        (WalkBridge.toDomains S hM hR).hpu q (lift S x)) := by
    simp only [hW]; ring
  rw [e3, abs_neg]
  exact h

end WalkLocal
end CoreLean

end
