module

public import CoreLean.NearPartLocal
public import CoreLean.NearDataStatement
public import CoreLean.NearDataDeriv
public import CoreLean.SFComponentsFine
public import CoreLean.TW12

@[expose] public section

/-! # `lem:near-part-space`: the bonds of `Q` as layer bonds

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`, "The sizes of the data": "By
Lemma `lem:near-data-differences`, applied at `𝐀 = t𝐀₀` and in the direction `δ𝐀`, the data `B_Q` and `δB_Q` satisfy
`eq:near-cancellation-data` … the blocks of the ends of the bonds concerned lying in `□^{∼4}`".

The bonds `⟨y, y + e_ν⟩` with `|y − q|_∞ ⩽ 5R` are the layer bonds `(j, y₀ + a_jy, ν)` (`eBond`), and the bond of `Q`
of the graph is one of them (`nBond_eq_eBond`). The translation `y ↦ y + e_μ` is the translation by
`a_je_μ = ef(L^je_μ)` (`step_eq_ef`, `shiftPt_ev`). If `|y − q|_∞ ⩽ 4R` the first end lies in `□^{∼3}` and
`7a_j < Ma_n` (`eBond_geo`). So the four bonds `y`, `y + e_μ`, `y + e_ν`, `y + e_μ + e_ν` with `|y − q|_∞ ⩽ 4R` and the
others within `5R` satisfy the hypotheses on the bonds of `lem:near-data-differences` (`four_bonds`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`a_je_μ = ef(L^je_μ)`.** -/
lemma step_eq_ef (S : SeqDom) (j : ℕ) (μ : Fin 4) :
    step S j μ = S.ef ((S.L ^ j) • unit (SequenceAverages.N0 S) μ) := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (SequenceAverages.N0 S)), SFBounds.ef_smul_unit]
  funext ν
  unfold step
  by_cases h : ν = μ
  · subst h
    simp only [↓reduceIte, Pi.single_eq_same]
    congr 1
    rw [WalkFamilies.sp_eq_a0]
    push_cast
    rfl
  · simp only [h, ↓reduceIte, Pi.single_eq_of_ne h]

variable {S : SeqDom} {hG : G.LieInput}

/-- A point within `4Ma_n` of `y_□` lies in `□^{∼3}`. -/
lemma cube3_ball {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {w : Tor (ellT S.L S.mT)}
    (hw : ‖w - cornerPt S n k‖ ≤ 4 * stepSide S n) : w ∈ cube3 S n k := by
  have h3 : cube3 S n k = cell (2 * (((1 + 3 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hn k 3
  rw [h3, mem_cell]; push_cast; linarith

/-- **The layer bond `(j, y₀ + a_jy, ν)`** for `|y − q|_∞ ⩽ 5R`. -/
def eBond (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (y : Fin 4 → ℤ) (ν : Fin 4)
    (hy : ∀ i, |(y i : ℝ) - 1 / 2| ≤ 5 * ngR S n j) :
    LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) :=
  ⟨(j, shiftPt (S := S) n k j y, ν), by
    refine ⟨hjn.trans hnk, shiftPt_mem k hjn _, Or.inl ?_, ?_, ?_⟩
    · show shiftPt (S := S) n k j y ∈ (if j ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) j else ∅)
      simp only [le_refl, ↓reduceIte]
      refine minimalDomain_anti S Q.P.m₁ Q.mc (cube0 S n k) (by omega : j ≤ n + 1)
        (cube4_subset_top S hnk k Q.m₁_le hM (cube4_ball hnk k ?_))
      rw [stepSide_eq_ngR S hjn]
      have := shiftPt_dist k j hy
      linarith
    · show shiftPt (S := S) n k j y ∉
        (if j + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (j + 1) else ∅)
      intro h; simp at h
    · show _ ∉ (if j + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (j + 1) else ∅)
      intro h; simp at h; exact Set.notMem_empty _ h⟩

lemma nBond_eq_eBond (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (b : BondQ nq (ngR S n j)) :
    nBond Q hnk k hjn hM b = eBond Q hnk k hjn hM b.1.1 b.1.2 (fun i => by
      have := (inCube_bound b.2).1 i; have := ngR_ge_one S n j; linarith) := rfl

/-- The translation by `e_μ`. -/
lemma shiftPt_ev {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (y : Fin 4 → ℤ) (μ : Fin 4) :
    shiftPt (S := S) n k j (y + ev μ) = shiftPt (S := S) n k j y + S.ef ((S.L ^ j) • unit (SequenceAverages.N0 S) μ) := by
  rw [← shiftPt_step k y μ, step_eq_ef]

/-- **The bonds of `lem:near-data-differences`.** -/
theorem four_bonds (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (y : Fin 4 → ℤ) (ν μ μ' : Fin 4)
    (h1 : ∀ i, |(y i : ℝ) - 1 / 2| ≤ 5 * ngR S n j) (h2 : ∀ i, |((y + ev μ) i : ℝ) - 1 / 2| ≤ 5 * ngR S n j)
    (h3 : ∀ i, |((y + ev μ') i : ℝ) - 1 / 2| ≤ 5 * ngR S n j)
    (h4 : ∀ i, |((y + ev μ + ev μ') i : ℝ) - 1 / 2| ≤ 5 * ngR S n j) :
    let c₁ := eBond Q hnk k hjn hM y ν h1
    let c₂ := eBond Q hnk k hjn hM (y + ev μ) ν h2
    let c₃ := eBond Q hnk k hjn hM (y + ev μ') ν h3
    let c₄ := eBond Q hnk k hjn hM (y + ev μ + ev μ') ν h4
    c₁.scale = j ∧ c₂.scale = j ∧ c₃.scale = j ∧ c₄.scale = j ∧
      c₂.val.2.2 = c₁.val.2.2 ∧ c₃.val.2.2 = c₁.val.2.2 ∧ c₄.val.2.2 = c₁.val.2.2 ∧
      c₂.val.2.1 = c₁.val.2.1 + (nearT S Q n k j (hjn.trans hnk)).ef
        ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j (hjn.trans hnk))) μ) ∧
      c₃.val.2.1 = c₁.val.2.1 + (nearT S Q n k j (hjn.trans hnk)).ef
        ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j (hjn.trans hnk))) μ') ∧
      c₄.val.2.1 = c₁.val.2.1 + (nearT S Q n k j (hjn.trans hnk)).ef
        ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j (hjn.trans hnk))) μ +
          (S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j (hjn.trans hnk))) μ') := by
  intro c₁ c₂ c₃ c₄
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, shiftPt_ev k j y μ, shiftPt_ev k j y μ', ?_⟩
  show shiftPt (S := S) n k j (y + ev μ + ev μ') = shiftPt (S := S) n k j y +
    S.ef ((S.L ^ j) • unit (SequenceAverages.N0 S) μ + (S.L ^ j) • unit (SequenceAverages.N0 S) μ')
  rw [shiftPt_ev, shiftPt_ev, SFBounds.ef_add, add_assoc]

/-- **The geometric hypothesis of `lem:near-data-differences`** at a bond with `|y − q|_∞ ⩽ 4R`. -/
theorem eBond_geo (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (y : Fin 4 → ℤ) (ν : Fin 4)
    (h1 : ∀ i, |(y i : ℝ) - 1 / 2| ≤ 5 * ngR S n j) (h4R : ∀ i, |(y i : ℝ) - 1 / 2| ≤ 4 * ngR S n j) :
    ∃ z₀ ∈ cube3 S n k, dist (eBond Q hnk k hjn hM y ν h1).val.2.1 z₀ + 7 * sp S.L S.k j <
      gridSide S (S.L ^ S.mM) n := by
  have ha := sp_pos' (S := S) j
  refine ⟨shiftPt (S := S) n k j y, cube3_ball hnk k ?_, ?_⟩
  · rw [stepSide_eq_ngR S hjn]
    have := shiftPt_dist k j h4R
    linarith
  · show dist (shiftPt (S := S) n k j y) (shiftPt (S := S) n k j y) + 7 * sp S.L S.k j < gridSide S (S.L ^ S.mM) n
    rw [dist_self, zero_add]
    have hg : gridSide S (S.L ^ S.mM) n = ngR S n j * sp S.L S.k j := by
      rw [← stepSide_eq_ngR S hjn]; unfold gridSide stepSide; push_cast; ring
    rw [hg]
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h1' : ((2 * (27 + S.L) * S.L ^ Q.mc : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM
    push_cast at h1'
    have hLc : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.mc := one_le_pow₀ hL1
    have hLn : (S.L : ℝ) ^ S.mM ≤ ngR S n j := by
      unfold ngR; exact pow_le_pow_right₀ hL1 (Nat.le_add_right _ _)
    have : (8 : ℝ) ≤ ngR S n j := by nlinarith
    nlinarith

end RetainedSmallField
end CoreLean

end
