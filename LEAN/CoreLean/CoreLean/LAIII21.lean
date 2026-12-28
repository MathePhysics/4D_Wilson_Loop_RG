module

public import CoreLean.GridU17
public import CoreLean.LAIII2
public import CoreLean.LAConsGoodBg
public import CoreLean.LAIII18

@[expose] public section

/-! # `prop:localised-action`(iii): the sum over the cubes of the constituents of the third kind

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the third kind": "The cubes of `𝒢_l` with
`□₀ ⊂ Y` have their centres in `Y`, on a lattice of the spacing `Ma_{l−1}`, so that there are at most
`2⁴#(Y)L^{4(n−l+1)}` of them, and by `eq:constituent-cube`,
`Σ_□ Σ_{Y₀}|f_{□,Y₀}| ⩽ C(κ)K₀^{10}M^{q_K}E₀η₀ #(Y)e^{−(κ+1)#(Y)} Σ_{l=2}^{n+1} L^{4(n−l+1)}ω_M^{max{0, n−l−2}}`, in
which the last sum is at most `5L^{12}`".

* `sum_cubes_le`: for constituents `K ⊂ consK3` of the third kind (the cubes `□ ∈ 𝒢_l`, at the scale `m = l − 1` of
  `□₀`) with weights `F_□ ⩽ A ω^{(n−m)∸3}`, `Σ_{□ ∈ K, □̂₀ ⊂ Y} F_□ ⩽ 4⁴·5L^{12}A#(Y)`, for `L⁴ω ⩽ ½`. The indices
  `k` at the scale `m` with `□̂₀ ⊂ Y` are at most `#(Y)(L^{n−m} + 3)⁴ ⩽ 4⁴#(Y)L^{4(n−m)}` (`card_cubes_hat_le`; the
  core counts `2⁴#(Y)L^{4(n−m)}` by the centres of the cubes, the count here is by their corners), and
  `Σ_{j ⩽ n} L^{4j}ω^{j∸3} ⩽ 5L^{12}` (`scale_sum_le` with `r = 3`). -/

open Finset
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkFamilies StepCubes RetainedSmallField

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The sum over the cubes of the constituents of the third kind** (see the module documentation). -/
theorem sum_cubes_le (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hnk : n ≤ S.k)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (K : Finset (ConsIdx S n)) (hK : K ⊆ consK3 S n)
    {A ω : ℝ} (hA : 0 ≤ A) (hω : 0 ≤ ω) (hLω : (S.L : ℝ) ^ 4 * ω ≤ 1 / 2) (F : ConsIdx S n → ℝ)
    (hF : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      Sum.inr ⟨m, k⟩ ∈ K → F (Sum.inr ⟨m, k⟩) ≤ A * ω ^ ((n - m) - 3)) :
    ∑ i ∈ K.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y), F i ≤
      4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * A * Y.card := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  -- the weight of a constituent, a function of its scale
  let g : ConsIdx S n → ℝ := Sum.elim (fun _ => 0) (fun x => A * ω ^ ((n - (x.1 : ℕ)) - 3))
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    rcases i with i | x
    · exact le_refl 0
    · exact mul_nonneg hA (pow_nonneg hω _)
  -- `F ⩽ g` on `K`: the constituents of `K` are cubes
  have hFg : ∀ i ∈ K, F i ≤ g i := fun i hi => by
    have hi' := hK hi
    unfold consK3 at hi'
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hi'
    exact hF x.1 x.2 hi
  -- the cubes at the scale `m` with `□̂₀ ⊂ Y`
  let P : (Σ m : Fin (n + 1), {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) → Prop :=
    fun x => consCc S n mw hmw' hC hmn (Sum.inr x) ⊆ Y
  have hsub : K.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y) ⊆ (Finset.univ.filter P).map Function.Embedding.inr :=
    fun i hi => by
      obtain ⟨hiK, hiY⟩ := Finset.mem_filter.1 hi
      have hi' := hK hiK
      unfold consK3 at hi'
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hi'
      exact Finset.mem_map.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hiY⟩, rfl⟩
  have h1 : ∑ i ∈ K.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y), F i ≤
      ∑ x ∈ Finset.univ.filter P, A * ω ^ ((n - (x.1 : ℕ)) - 3) := by
    calc ∑ i ∈ K.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y), F i
        ≤ ∑ i ∈ K.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y), g i :=
          Finset.sum_le_sum fun i hi => hFg i (Finset.mem_filter.1 hi).1
      _ ≤ ∑ i ∈ (Finset.univ.filter P).map Function.Embedding.inr, g i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hg0 i
      _ = ∑ x ∈ Finset.univ.filter P, A * ω ^ ((n - (x.1 : ℕ)) - 3) := Finset.sum_map _ _ _
  -- the count at one scale
  have hcount : ∀ m : Fin (n + 1),
      ((Finset.univ.filter fun k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k} => P ⟨m, k⟩).card : ℝ) ≤
        4 ^ 4 * (S.L : ℝ) ^ (4 * (n - (m : ℕ))) * Y.card := by
    intro m
    have hm : (m : ℕ) ≤ n := Nat.lt_succ_iff.1 m.2
    have h1 : (Finset.univ.filter fun k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k} => P ⟨m, k⟩).card ≤
        (Finset.univ.filter fun k : Fin 4 → Fin (stepQ S m) =>
          hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k) ⊆ Y).card :=
      Finset.card_le_card_of_injOn (fun k => k.1)
        (fun k hk => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩))
        (fun k _ k' _ e => Subtype.ext e)
    have h2 := card_cubes_hat_le S n mw hmw' hC hmn hnk hm Y
    have h3 : ((S.L ^ (n - (m : ℕ)) + 3 : ℕ) : ℝ) ≤ 4 * (S.L : ℝ) ^ (n - (m : ℕ)) := by
      push_cast
      have : (1 : ℝ) ≤ (S.L : ℝ) ^ (n - (m : ℕ)) := one_le_pow₀ hL1
      linarith only [this]
    have h4 : (((S.L ^ (n - (m : ℕ)) + 3 : ℕ) : ℝ)) ^ 4 ≤ 4 ^ 4 * (S.L : ℝ) ^ (4 * (n - (m : ℕ))) := by
      calc (((S.L ^ (n - (m : ℕ)) + 3 : ℕ) : ℝ)) ^ 4 ≤ (4 * (S.L : ℝ) ^ (n - (m : ℕ))) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h3 4
        _ = 4 ^ 4 * (S.L : ℝ) ^ (4 * (n - (m : ℕ))) := by rw [mul_pow, ← pow_mul, mul_comm (n - (m : ℕ)) 4]
    have h5 : ((Finset.univ.filter fun k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k} => P ⟨m, k⟩).card : ℝ) ≤
        Y.card * (((S.L ^ (n - (m : ℕ)) + 3 : ℕ) : ℝ)) ^ 4 := by
      exact_mod_cast h1.trans h2
    calc _ ≤ Y.card * (((S.L ^ (n - (m : ℕ)) + 3 : ℕ) : ℝ)) ^ 4 := h5
      _ ≤ Y.card * (4 ^ 4 * (S.L : ℝ) ^ (4 * (n - (m : ℕ)))) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = 4 ^ 4 * (S.L : ℝ) ^ (4 * (n - (m : ℕ))) * Y.card := by ring
  -- the sum over the cubes, scale by scale
  have h2 : ∑ x ∈ Finset.univ.filter P, A * ω ^ ((n - (x.1 : ℕ)) - 3) ≤
      ∑ m : Fin (n + 1), A * ω ^ ((n - (m : ℕ)) - 3) * (4 ^ 4 * (S.L : ℝ) ^ (4 * (n - (m : ℕ))) * Y.card) := by
    rw [Finset.sum_filter, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← Finset.sum_filter]
    calc ∑ a ∈ Finset.univ.filter (fun k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k} => P ⟨m, k⟩),
          A * ω ^ ((n - (m : ℕ)) - 3)
        = A * ω ^ ((n - (m : ℕ)) - 3) *
            ((Finset.univ.filter fun k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k} => P ⟨m, k⟩).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcount m) (mul_nonneg hA (pow_nonneg hω _))
  -- `Σ_{m ⩽ n} L^{4(n−m)}ω^{(n−m)∸3} = Σ_{j ⩽ n} L^{4j}ω^{j∸3} ⩽ 5L^{12}`
  have h3 : ∑ m : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (m : ℕ))) * ω ^ ((n - (m : ℕ)) - 3) ≤ 5 * (S.L : ℝ) ^ 12 := by
    rw [Fin.sum_univ_eq_sum_range (fun m => (S.L : ℝ) ^ (4 * (n - m)) * ω ^ ((n - m) - 3)) (n + 1)]
    have e := Finset.sum_range_reflect (fun j => (S.L : ℝ) ^ (4 * j) * ω ^ (j - 3)) (n + 1)
    have e' : ∑ j ∈ Finset.range (n + 1), (S.L : ℝ) ^ (4 * (n - j)) * ω ^ ((n - j) - 3) =
        ∑ j ∈ Finset.range (n + 1), (S.L : ℝ) ^ (4 * (n + 1 - 1 - j)) * ω ^ ((n + 1 - 1 - j) - 3) := by
      simp only [Nat.add_sub_cancel]
    rw [e', e]
    have h := scale_sum_le hL1 hω hLω 3 (n + 1)
    norm_num at h ⊢
    exact h
  calc ∑ i ∈ K.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y), F i
      ≤ ∑ m : Fin (n + 1), A * ω ^ ((n - (m : ℕ)) - 3) * (4 ^ 4 * (S.L : ℝ) ^ (4 * (n - (m : ℕ))) * Y.card) :=
        h1.trans h2
    _ = 4 ^ 4 * A * Y.card * ∑ m : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (m : ℕ))) * ω ^ ((n - (m : ℕ)) - 3) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ ≤ 4 ^ 4 * A * Y.card * (5 * (S.L : ℝ) ^ 12) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * A * Y.card := by ring

end RetainedUnit
end CoreLean
