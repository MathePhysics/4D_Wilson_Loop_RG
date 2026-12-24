module

public import CoreLean.LAIII20
public import CoreLean.LAIII19
public import CoreLean.LAIII21
public import CoreLean.LAPairFamily

@[expose] public section

/-! # `prop:localised-action`(iii): the bound of the constituents of the third kind

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the third kind": with
`Σ_{Y₀}|f_{□,Y₀}| ⩽ e^{12⁴κ₁}e^{−(κ+1)#(Y)}sup_s|f_□(s)|`, the count of the cubes, and `eq:constituent-cube`,
"`Σ_□ Σ_{Y₀}|f_{□,Y₀}| ⩽ C(κ)K₀^{10}M^{q_K}E₀η₀ #(Y)e^{−(κ+1)#(Y)} Σ_{l=2}^{n+1} L^{4(n−l+1)}ω_M^{max{0,n−l−2}}`, in
which the last sum is at most `5L^{12}` and `#(Y)e^{−(κ+1)#(Y)} ⩽ e^{−κd_n(Y)}`".

* `third_part_le`: for constituents `K ⊂ consK3` of the third kind, terms `t_□(σ)` with
  `‖t_□(σ)‖ ⩽ F_□e^{−(κ₁−1)#(σ)}` at the `σ = Y₀ ∖ □̂₀` which occur (`Y₀^{∼2} = Y`, `□̂₀ ⊂ Y₀`;
  `eq:constituent-expansion`), `F_□ ⩾ 0` and `F_□ ⩽ Aω^{(n−m)∸3}` (`eq:constituent-cube` at the
  scale `m = l − 1` of `□₀`), the fourth term of `Vcons` at `Y`, with the enlargement `Y₀^{∼2}` (`enl2Cells`) and the
  centres `□̂₀` (`consCc`), is at most `e^{14⁴κ₁}·4⁴·5L^{12}·A·e^{−κd}` for every `0 ⩽ d ⩽ #(Y)` (`d = d_n(Y)` by
  `linearSize_le_card`). The inputs: `sub_enl2Cells` (`Y₀ ⊂ Y₀^{∼2}`), `card_enl2Cells_le` (`5⁴`), `card_hat_cube0_le`
  (`#(□̂₀) ⩽ 14⁴`; the core: `12⁴`), `sum_third_le`, `sum_cubes_le`, `card_mul_exp_le`. -/

open Finset
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkFamilies StepCubes RetainedSmallField

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The bound of the constituents of the third kind** (see the module documentation). -/
theorem third_part_le {M : Type*} [SeminormedAddCommGroup M] (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hnk : n ≤ S.k)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (K : Finset (ConsIdx S n)) (hK : K ⊆ consK3 S n)
    (t : ConsIdx S n → Finset (Tor (ellT (TT).L (TT).mT)) → M)
    {κ κ₁ A ω d : ℝ} (hκ : 0 ≤ κ) (hκ₁ : 1 ≤ κ₁) (hκκ : 5 ^ 4 * (κ + 1 + Real.log 2) ≤ κ₁ - 1)
    (hA : 0 ≤ A) (hω : 0 ≤ ω) (hLω : (S.L : ℝ) ^ 4 * ω ≤ 1 / 2) (hd0 : 0 ≤ d) (hdY : d ≤ Y.card)
    (F : ConsIdx S n → ℝ) (hF0 : ∀ i ∈ K, 0 ≤ F i)
    (ht : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y), ∀ i ∈ K, consCc S n mw hmw' hC hmn i ⊆ Y₀ →
      ‖t i (Y₀ \ consCc S n mw hmw' hC hmn i)‖ ≤
        F i * Real.exp (-(κ₁ - 1) * (Y₀ \ consCc S n mw hmw' hC hmn i).card))
    (hF : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      Sum.inr ⟨m, k⟩ ∈ K → F (Sum.inr ⟨m, k⟩) ≤ A * ω ^ ((n - m) - 3)) :
    ‖∑ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
          (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
        ∑ i ∈ K.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀), t i (Y₀ \ consCc S n mw hmw' hC hmn i)‖ ≤
      Real.exp (14 ^ 4 * κ₁) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * A) * Real.exp (-(κ * d)) := by
  -- only the `σ = Y₀ ∖ □̂₀` with `Y₀^{∼2} = Y` and `□̂₀ ⊂ Y₀` occur: the other terms are put to `0`
  set t' : ConsIdx S n → Finset (Tor (ellT (TT).L (TT).mT)) → M := fun i σ =>
    if ∃ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
        consCc S n mw hmw' hC hmn i ⊆ Y₀ ∧ σ = Y₀ \ consCc S n mw hmw' hC hmn i then t i σ else 0 with ht'd
  have ht' : ∀ i ∈ K, ∀ σ, ‖t' i σ‖ ≤ F i * Real.exp (-(κ₁ - 1) * σ.card) := fun i hi σ => by
    rw [ht'd]
    dsimp only
    split_ifs with h
    · obtain ⟨Y₀, hY₀, hCY, rfl⟩ := h
      exact ht Y₀ hY₀ i hi hCY
    · rw [norm_zero]; exact mul_nonneg (hF0 i hi) (Real.exp_pos _).le
  have heq : (∑ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
      ∑ i ∈ K.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀), t i (Y₀ \ consCc S n mw hmw' hC hmn i)) =
      ∑ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
      ∑ i ∈ K.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀), t' i (Y₀ \ consCc S n mw hmw' hC hmn i) := by
    refine Finset.sum_congr rfl fun Y₀ hY₀ => Finset.sum_congr rfl fun i hi => ?_
    rw [ht'd]
    dsimp only
    rw [if_pos ⟨Y₀, hY₀, (Finset.mem_filter.1 hi).2, rfl⟩]
  rw [heq]
  -- `#(□̂₀) ⩽ 14⁴` for the constituents of `K`
  have hCb : ∀ i ∈ K, ((consCc S n mw hmw' hC hmn i).card : ℝ) ≤ 14 ^ 4 := fun i hi => by
    have hi' := hK hi
    unfold consK3 at hi'
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hi'
    have h := card_hat_cube0_le S n mw hmw' hC hmn hnk (Nat.lt_succ_iff.1 x.1.2) x.2.1
    exact_mod_cast h
  have h1 := sum_third_le (lat_piSide_finite (S := TT) hmn).toFinset K (consCc S n mw hmw' hC hmn)
    (enl2Cells S n mw hmw' hC hmn) t' Y (by norm_num) hκ hκ₁ hκκ
    (fun Y₀ hY₀ => sub_enl2Cells S n mw hmw' hC hmn (Finset.mem_powerset.2 hY₀))
    (fun Y₀ hY₀ => by
      have h := card_enl2Cells_le S n mw hmw' hC hmn hnk Y₀ hY₀
      have h' : ((enl2Cells S n mw hmw' hC hmn Y₀).card : ℝ) ≤ (Y₀.card : ℝ) * 5 ^ 4 := by exact_mod_cast h
      linarith only [h'])
    hCb F ht'
  have h2 := sum_cubes_le S n mw hmw' hC hmn hnk Y K hK hA hω hLω F hF
  have hE : 0 ≤ Real.exp (14 ^ 4 * κ₁) * Real.exp (-((κ + 1) * Y.card)) := by positivity
  have h3 := card_mul_exp_le hd0 hdY hκ
  have hc : 0 ≤ Real.exp (14 ^ 4 * κ₁) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * A) := by positivity
  calc _ ≤ Real.exp (14 ^ 4 * κ₁) * Real.exp (-((κ + 1) * Y.card)) *
          ∑ i ∈ K.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y), F i := h1
    _ ≤ Real.exp (14 ^ 4 * κ₁) * Real.exp (-((κ + 1) * Y.card)) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * A * Y.card) :=
        mul_le_mul_of_nonneg_left h2 hE
    _ = Real.exp (14 ^ 4 * κ₁) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * A) * (Y.card * Real.exp (-((κ + 1) * Y.card))) := by
        ring
    _ ≤ Real.exp (14 ^ 4 * κ₁) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * A) * Real.exp (-(κ * d)) :=
        mul_le_mul_of_nonneg_left h3 hc

end RetainedUnit
end CoreLean
