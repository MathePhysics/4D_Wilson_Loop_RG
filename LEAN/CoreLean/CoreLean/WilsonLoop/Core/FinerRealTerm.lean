module

public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.FinerTerm

/-!
# A term of a finer scale at a real configuration

Core (`BALABAN_CORE.tex`), `prop:finer-second-order` with the dichotomy in the proof of `lem:finer-sum`, as used in the step "The second family" of the proof of `prop:lower-scale-chain`: a function `f` of the pairs on the domain
`X^{∼3}`, `X` a connected union of cubes of `π_j`, which is holomorphic, bounded by `ϱ`, and invariant near the trivial pair, is read at the pair of a real configuration `U` with its current.  If `U` is regular on the cubes of `π_n`,
`n > j`, near the domain, then `|f(U, J(U)) - f(1, 0)| ≤ C ϱ (1 + d_j(X))⁴ L^{-4(n-j)}` (`TrivTerm.norm_real_sub_le`).  The gauge of the cubes and the bound of the current are asked only for a domain which is small
against the cubes of `π_n`; for the other domains the factor on the right side is at least `2`.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {hn : n ≤ S.k}

/-- **A term of a finer scale at a real configuration** (Core `prop:finer-second-order`, `lem:finer-sum`). -/
theorem TrivTerm.norm_real_sub_le {i : FinerIdx hn} (hi : Cubes.IsConn i.2) (h1i : 1 ≤ (i.1 : ℕ)) (hL : 3 ≤ S.L) (hjn : (i.1 : ℕ) < n) (hsimple : G.IsSimple) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {w₀ : QWeights} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hw₀ : w₀.Le N Λ) {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ} (hf : TrivTerm hG i.dom i.1 β w₀ 𝔇 f ϱ) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    {U : Config N (SequenceAverages.N0 S)}
    (hgauge : finerLam S * (1 + i.size) ≤ (S.L : ℝ) ^ S.mM / 2 * (S.L : ℝ) ^ (n - i.1) →
      (∀ q : (stepGrid S hn).Idx, (∃ x ∈ RetainedSmallField.fineSet S i.dom, (stepGrid S hn).cubeOf x ∈ octant q) → ∃ v A, GaugeOn G S (gset S n (octant q)) n T U v A) ∧
        ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S i.dom) μ x → sp S.L S.k n ^ 3 * ‖current (aC S) hG U μ x‖ ≤ T)
    (hmem : (U, current (aC S) hG U) ∈ 𝔇) (hb : ‖f (U, current (aC S) hG U)‖ ≤ ϱ) :
    ‖f (U, current (aC S) hG U) - f (1, 0)‖ ≤ ϱ * ((1 + i.size) ^ 4 / ((S.L : ℝ) ^ (n - i.1)) ^ 4 * finerConst Λ (finerLam S) T ((S.L : ℝ) ^ S.mM / 2)) := by
  have hϱ : 0 ≤ ϱ := (norm_nonneg _).trans hb
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ht : (1 : ℝ) ≤ (S.L : ℝ) ^ (n - i.1) := one_le_pow₀ hL1
  have hd := i.size_nonneg
  -- the pair of the vanishing move
  have hpair : movePair hG U (0 : Form1 N (SequenceAverages.N0 S)) = (U, current (aC S) hG U) := by
    rw [movePair, expMul_zero_left]
  have h1 : ‖f (1, 0)‖ ≤ ϱ := by
    have h2 := hf.bound 0 (by rw [map_zero]; exact one_pos)
    rwa [second_zero] at h2
  refine le_of_finer_conditions hΛ (finerLam_pos S).le hT.le (half_pos (zero_lt_one.trans_le (one_le_M S))) hd ht hϱ ((_root_.norm_sub_le _ _).trans (by linarith only [hb, h1])) fun k1 k2 k3 => ?_
  have hzero : FieldBounds S i.dom n U β 0 (0 : Form1 N (SequenceAverages.N0 S)) := by
    have h2 : FieldBounds S i.dom n U β (max (sp S.L S.k n * sup1On S i.dom (0 : Form1 N (SequenceAverages.N0 S))) (max (sp S.L S.k n ^ 2 * supGradOn S i.dom U (0 : Form1 N (SequenceAverages.N0 S)))
        (sp S.L S.k n ^ 2 * holderGradOn S i.dom n U β (0 : Form1 N (SequenceAverages.N0 S))))) 0 := ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    have h3 := h2.smul (norm_zero.le : ‖(0 : ℂ)‖ ≤ 0)
    rwa [zero_smul, zero_mul] at h3
  obtain ⟨hg, hJ⟩ := hgauge k3
  obtain ⟨δ, x₀, crd, v, A₀, hδ0, hδle, hbox, hv⟩ := i.exists_box hi h1i hL hjn k3 hg
  have hcond : FinerCond S i.1 n δ Λ T :=
    ⟨hT, hT1, (mul_le_mul_of_nonneg_right hδle (by positivity)).trans k1, (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδle (by positivity)) (by positivity)).trans k2⟩
  have h2 := hf.movePair_le hsimple hjn.le hn hβ0 hβ1 hw₀ hbox hv hJ le_rfl le_rfl (ts := 0) (by rw [mul_zero]; exact hT.le) hcond (ι := Fin 0) isOpen_univ convex_univ (fun _ _ => Set.mem_univ _)
    (𝒜 := fun _ => 0) (fun _ _ _ _ => analyticAt_const) (fun _ _ _ _ => (G.lieCSubmodule hG).zero_mem) (fun _ _ _ _ _ => G.zero_mem_lie) (fun _ _ => hzero) analyticOnNhd_const
    (fun _ _ _ => by rwa [hpair]) (Set.mem_univ (0 : Fin 0 → ℂ))
  rw [hpair] at h2
  refine h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) (by positivity))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδle hΛ) hT.le

end CoreLean.WilsonLoop

end
