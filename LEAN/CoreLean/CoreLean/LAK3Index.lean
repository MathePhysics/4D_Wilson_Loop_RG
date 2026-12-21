import CoreLean.LAPairKf3
import CoreLean.LAConsMapK12

/-! # The constituents of the third kind of the step

BALABAN_CORE.tex, `def:constituents`(iii) and the proof of `prop:localised-action`(ii): the constituents of the third
kind at the pairs of (ii) are the good cubes `□` of the step `𝒢_{n+1}` (`consK3top`), `n ⩾ 1`, whose functions
`ζ_□` do not vanish identically. For a cube of the step the function is `ζ^{(n)}_□` itself (the product over the scales
`n < m' ⩽ n` being empty), and it equals `1` at the fine site `s k + η⌊q/2⌋`, `q = L^{m_M + n} ⩾ 2`, which lies within `s/4` of the centre of
the cube, where `ζ₀ = 1` (`scaleZeta_near_centre`); so every good cube of the step is a constituent when `n ⩾ 1`
(`mem_consK3top_iff`).
* `rep_coe_small`, `scaleZeta_near_centre`, `mem_consK3top_iff`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean

namespace StepCubes

/-- The representative of a real number in `[−p/2, p/2)` is the number. -/
lemma rep_coe_small {p : ℝ} [Fact (0 < p)] {x : ℝ} (h1 : -(p / 2) ≤ x) (h2 : x < p / 2) :
    rep p (x : AddCircle p) = x := by
  unfold rep
  rw [AddCircle.equivIco_coe_eq (show x ∈ Set.Ico (-(p / 2)) (-(p / 2) + p) from ⟨h1, by linarith only [h2]⟩)]

end StepCubes

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages StepCubes

/-- **The function of a cube of the step is `1` at a fine site next to the centre of the cube**: the site
`s k + η⌊q/2⌋`, `q = L^{m_M + m}`, lies within `η/2 ⩽ s/4` of the centre `s(k + ½)` in every direction. -/
lemma scaleZeta_near_centre (S : SeqDom) (hM2 : 2 ≤ S.L ^ S.mM) (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) :
    scaleZeta S m k (fun ν => ((stepSide S m * ((k ν : ℕ) : ℝ) +
      eta S.L S.k * (((S.L ^ S.mM * S.L ^ m) / 2 : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))) = 1 := by
  unfold scaleZeta cubeZeta
  have hp : (0 : ℝ) < ellT S.L S.mT := Fact.out
  have he : 0 < eta S.L S.k := eta_pos S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have he1 : eta S.L S.k ≤ 1 := by unfold eta; exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hT : (2 : ℝ) ≤ ellT S.L S.mT := by
    unfold ellT; linarith only [one_le_pow₀ (n := S.mT) hL1]
  set q : ℕ := S.L ^ S.mM * S.L ^ m with hq
  have hq2 : 2 ≤ q := le_trans hM2 (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos m))
  have hs : stepSide S m = (q : ℝ) * eta S.L S.k := by
    unfold stepSide sp; rw [hq]; push_cast; ring
  have ht : 2 * (q / 2) ≤ q ∧ q ≤ 2 * (q / 2) + 1 := ⟨Nat.mul_div_le q 2, by omega⟩
  have ht1 : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast ht.1
  have ht2 : (q : ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast ht.2
  have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  refine Finset.prod_eq_one fun ν _ => ?_
  rw [← AddCircle.coe_sub]
  set x : ℝ := stepSide S m * ((k ν : ℕ) : ℝ) + eta S.L S.k * ((q / 2 : ℕ) : ℝ) -
    stepSide S m * (((k ν : ℕ) : ℝ) + 1 / 2) with hx
  have hx' : x = eta S.L S.k * (((q / 2 : ℕ) : ℝ) - (q : ℝ) / 2) := by rw [hx, hs]; ring
  have hx1 : -(eta S.L S.k / 2) ≤ x := by
    have h := mul_le_mul_of_nonneg_left
      (show -(1 / 2 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) - (q : ℝ) / 2 by linarith only [ht2]) he.le
    rw [hx']; linarith only [h]
  have hx2 : x ≤ 0 := by
    rw [hx']
    exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith only [ht1])
  rw [rep_coe_small (by linarith only [hx1, he1, hT]) (by linarith only [hx2, hp])]
  refine zeta0_eq_one ?_
  have hsp : 0 < stepSide S m := stepSide_pos S m
  rw [abs_div, abs_of_pos hsp, div_le_iff₀ hsp, abs_of_nonpos hx2, hs]
  have h := mul_le_mul_of_nonneg_right hq2' he.le
  linarith only [h, hx1, he]

/-- **The constituents of the third kind of the step are the good cubes of the step**, for `n ⩾ 1`. -/
lemma mem_consK3top_iff {S : SeqDom} {n : ℕ} (hn : 1 ≤ n) (hM2 : 2 ≤ S.L ^ S.mM)
    (k : {k : Fin 4 → Fin (stepQ S (Fin.last n)) // IsGood S (Fin.last n) k}) :
    (Sum.inr ⟨Fin.last n, k⟩ : ConsIdx S n) ∈ consK3top S n := by
  set y : Tor (ellT S.L S.mT) := fun ν => ((stepSide S n * ((k.1 ν : ℕ) : ℝ) +
      eta S.L S.k * (((S.L ^ S.mM * S.L ^ n) / 2 : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT)) with hy
  have hyL : y ∈ S.TL 0 := by
    show y ∈ Lat (ellT S.L S.mT) (sp S.L S.k 0)
    intro ν
    rw [hy]
    generalize (S.L ^ S.mM * S.L ^ n) / 2 = t
    refine ⟨((S.L ^ S.mM * S.L ^ n * (k.1 ν : ℕ) + t : ℕ) : ℤ), ?_⟩
    unfold stepSide sp; push_cast; ring_nf
  unfold consK3top consK3
  refine Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨⟨Fin.last n, k⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn,
    crd S 0 y, ?_⟩, rfl⟩, rfl⟩
  show seqZeta S n (some ⟨Fin.last n, k⟩) (S.ef (crd S 0 y)) ≠ 0
  rw [BlockFormDirichlet.LayerBump.ef_crd0 S hyL]
  show scaleZeta S n k.1 y * ∏ m' ∈ Finset.Ioc n n, badFn S m' y ≠ 0
  rw [Finset.Ioc_self, Finset.prod_empty, mul_one, hy, scaleZeta_near_centre S hM2 n k.1]
  exact one_ne_zero

end RetainedSmallField
end CoreLean
