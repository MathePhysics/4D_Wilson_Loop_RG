module

public import CoreLean.PolarisationSum
public import CoreLean.PolarisationDecayGeom
public import CoreLean.NearFunctionTerms

@[expose] public section

/-! # The cross terms: directions supported away from `□^{∼4}`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "`𝓑'_S` … maps to functions on the
bonds of the layers below `j`, whose ends lie outside `□^{∼4}`, at a distance of at least `2R` from `X`. By
`eq:near-derivatives` the right side is at most `3K₀²E₀e^{−κd_j(X)}r_𝓑^{−2}e^{−2δ₆R}‖B₁‖_∞‖B₂‖_∞`, and
`e^{−δ₆R} ⩽ e^{−δ|x' − x|₁}`."

The sets of the terms of `Φ_□` lie in `□^{∼2}` (the pairs) or within `3a_j` of it (the action terms, `z ∈ 𝒵_□`), so that
for `R ⩾ 3` they are at the distance at least `Ra_j` from every point outside `□^{∼4}` (`nfXt_far`). A direction `a`
which vanishes on the bonds with the first point in `□^{∼4}` is therefore at the distance at least `R` (in the units of
`a_j`) from the set of every term, and the second derivative of `Φ_□` at `0` in the directions `a`, `w` is at most
`(C₂₀/min{α₀, α₁})²(Σ_iΦ_i)e^{−δ₆R}‖a‖‖w‖`, `δ₆ = δ_P/2` (`nf_terms`, the sum of the terms: `cross_term_bound`).
* `nfXt_far`, `cross_term_bound`. -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The sets of the terms are at the distance at least `Ra_j` from the complement of `□^{∼4}`.** -/
lemma nfXt_far (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (hj : j ≤ S.k) (hR3 : 3 ≤ ngR S n j) (i : NFIdx S hj n k) {p y : Tor (ellT S.L S.mT)} (hp : p ∈ nfXt S i)
    (hy : y ∉ cube4 S n k) : ngR S n j * sp S.L S.k j ≤ dist p y := by
  have hs : stepSide S n = ngR S n j * sp S.L S.k j := stepSide_eq_ngR S hjn
  have hsp := sp_pos' (S := S) j
  have h4 : cube4 S n k = cell (2 * (((1 + 4 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hnk k 4
  have h2 : cube2 S n k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hnk k 2
  rw [h4, mem_cell] at hy
  push Not at hy
  push_cast at hy
  -- the point `p` is within `4s` of the corner
  have hpc : ‖p - cornerPt S n k‖ ≤ 4 * stepSide S n := by
    rcases i with ⟨q, hq⟩ | ⟨z, hz⟩
    · have hq2 : p ∈ cube2 S n k := ((mem_nfPairs S hj n k q).1 hq).1.2 hp
      rw [h2, mem_cell] at hq2
      push_cast at hq2
      have : 0 ≤ stepSide S n := by rw [hs]; positivity
      linarith
    · have hz2 : S.ef z ∈ cube2 S n k := by
        classical
        unfold zBox at hz
        rw [Finset.mem_filter] at hz
        exact hz.2.2 z (by rw [hBase_self]; exact one_ne_zero)
      rw [h2, mem_cell] at hz2
      push_cast at hz2
      have hpz : ‖p - S.ef z‖ ≤ ((S.L : ℝ) ^ j + 2) * a0 S :=
        (pi_norm_le_iff_of_nonneg (by have := a0_pos S; positivity)).2 hp
      have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
      have h3 : ((S.L : ℝ) ^ j + 2) * a0 S ≤ stepSide S n := by
        rw [hs]
        have hspj : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := rfl
        have ha := a0_pos S
        nlinarith
      have htri : ‖p - cornerPt S n k‖ ≤ ‖p - S.ef z‖ + ‖S.ef z - cornerPt S n k‖ := by
        have e : p - cornerPt S n k = (p - S.ef z) + (S.ef z - cornerPt S n k) := by abel
        rw [e]; exact norm_add_le _ _
      linarith
  have htri : ‖y - cornerPt S n k‖ ≤ ‖p - y‖ + ‖p - cornerPt S n k‖ := by
    have e : y - cornerPt S n k = -(p - y) + (p - cornerPt S n k) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  rw [dist_eq_norm, ← hs]
  linarith

open Classical in
/-- **The cross terms** (see the module documentation). -/
theorem cross_term_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ c₂₀ C₂₀ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c : ZoneChart S Q (cube0 S n k) j hj), 3 ≤ ngR S n j →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → c₁₅ * min α₀ α₁ ≤ 1 / 32 → 0 ≤ E₀ →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ) (βj : ℝ)
      (a w : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG),
      (∀ cb, a cb ≠ 0 → cb.val.2.1 ∉ cube4 S n k) →
      ‖iteratedFDeriv ℂ 2 (Wsum (nfW c T.E βj)) 0 ![a, w]‖ ≤
        (C₂₀ / min α₀ α₁) ^ 2 * (∑ i : NFIdx S hj n k,
          nfPhi (S := S) E₀ κ (|βj| * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) i) *
          Real.exp (-(P₀.δ / 2) * ngR S n j) * (‖a‖ * ‖w‖) := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hNT⟩ := nf_terms G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn hj c hR3 α₀ α₁ E₀ κ hα₀ hα₁ hα₀6 hα₁6 hc32 hE₀ T βj a w ha
  have hnk : n ≤ S.k := by omega
  have hR2 : 2 ≤ ngR S n j := by linarith
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  set Φz := |βj| * (1600 * (c₁₅ * min α₀ α₁) ^ 2) with hΦz
  have hT := fun i => hNT S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c hR2 hα₀ hα₁ hα₀6 hα₁6 hc32 T βj i
  have hPhi0 : ∀ i : NFIdx S hj n k, 0 ≤ nfPhi E₀ κ Φz i := by
    intro i; rcases i with _ | _
    · exact mul_nonneg hE₀ (Real.exp_pos _).le
    · exact mul_nonneg (abs_nonneg _) (by positivity)
  have hRHS0 : 0 ≤ (C₂₀ / min α₀ α₁) ^ 2 * (∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ Φz i) *
      Real.exp (-(P₀.δ / 2) * ngR S n j) * (‖a‖ * ‖w‖) := by
    have := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (NFIdx S hj n k))) => hPhi0 i
    positivity
  -- the trivial case
  by_cases ha0 : a = 0
  · have h0 : iteratedFDeriv ℂ 2 (Wsum (nfW c T.E βj)) 0 ![a, w] = 0 := by
      rw [ha0]; exact (iteratedFDeriv ℂ 2 (Wsum (nfW c T.E βj)) 0).map_coord_zero (0 : Fin 2) rfl
    rw [h0, norm_zero]
    exact hRHS0
  have hne : ∃ cb, a cb ≠ 0 := by
    by_contra h; push Not at h; exact ha0 (funext h)
  obtain ⟨cb₀, hcb₀⟩ := hne
  -- the sum of the terms
  have hcd : ∀ i ∈ (Finset.univ : Finset (NFIdx S hj n k)), ContDiffAt ℂ 2 (nfW c T.E βj i) 0 := fun i _ =>
    ((hT i).2.1 0 (by rw [norm_zero]; positivity)).1.contDiffAt
  have hsum : iteratedFDeriv ℂ 2 (Wsum (nfW c T.E βj)) 0 =
      ∑ i, iteratedFDeriv ℂ 2 (nfW c T.E βj i) 0 := by
    have e : Wsum (nfW c T.E βj) = fun B => ∑ i ∈ Finset.univ, nfW c T.E βj i B := rfl
    rw [e, iteratedFDeriv_finsetSum_apply hcd]
  rw [hsum, sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  -- the bound of a term
  have hb := (hT i).2.2 2 (by norm_num) (by norm_num) 0 (by rw [norm_zero]; positivity) ![a, w] 0
  have hprod : ∏ l, ‖(![a, w] : Fin 2 → LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) l‖ =
      ‖a‖ * ‖w‖ := by rw [Fin.prod_univ_two]; rfl
  rw [hprod] at hb
  -- the distance of the set of the term from the support of `a`
  have hX0 : ∃ x : Site (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj)), S.ef x ∈ nfXt S i := by
    rcases i with ⟨q, hq⟩ | ⟨z, hz⟩
    · have hq' := (mem_nfPairs S hj n k q).1 hq
      have hy0 := SFBounds.T_zero_of_mem S hq'.2.1
      exact ⟨crd S 0 q.2, by
        show S.ef (crd S 0 q.2) ∈ q.1
        rw [BlockFormDirichlet.LayerBump.ef_crd0 S hy0]; exact hq'.2.2⟩
    · exact ⟨z, fun μ => by simp [a0_pos S, (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ j + 2)]⟩
  obtain ⟨x₀, hx₀⟩ := hX0
  have hsd : ngR S n j ≤ supportDist (zoneT S Q (cube0 S n k) j hj) (nfXt S i) j
      ((![a, w] : Fin 2 → LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) 0) := by
    refine supportDist_ge (zoneT S Q (cube0 S n k) j hj) (nfXt S i) j _ ⟨x₀, cb₀, hx₀, hcb₀⟩
      fun x cb hx hcb => ?_
    rw [dist_fine_bond]
    have h := nfXt_far S hnk k hjn hj hR3 i hx (ha cb hcb)
    have hsp : (0 : ℝ) < sp (zoneT S Q (cube0 S n k) j hj).L (zoneT S Q (cube0 S n k) j hj).k j := sp_pos' (S := S) j
    exact (le_div_iff₀ hsp).2 h
  have he : Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q (cube0 S n k) j hj) (nfXt S i) j
      ((![a, w] : Fin 2 → LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) 0)) ≤
      Real.exp (-(P₀.δ / 2) * ngR S n j) := by
    refine Real.exp_le_exp.2 ?_
    have := P₀.δ_pos
    nlinarith
  calc ‖iteratedFDeriv ℂ 2 (nfW c T.E βj i) 0 ![a, w]‖
      ≤ (C₂₀ / min α₀ α₁) ^ 2 * nfPhi E₀ κ Φz i * Real.exp (-(P₀.δ / 2) * supportDist
          (zoneT S Q (cube0 S n k) j hj) (nfXt S i) j
          ((![a, w] : Fin 2 → LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) 0)) * (‖a‖ * ‖w‖) := hb
    _ ≤ (C₂₀ / min α₀ α₁) ^ 2 * nfPhi E₀ κ Φz i * Real.exp (-(P₀.δ / 2) * ngR S n j) * (‖a‖ * ‖w‖) := by
        have := hPhi0 i
        gcongr

end RetainedSmallField
end CoreLean

end
