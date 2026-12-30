module

public import CoreLean.LatticeExpCount
public import CoreLean.WilsonLoop.Core.PartialPolarisation

/-!
# The coefficients of the polarisation of the torus from the facts of its terms

Core (`BALABAN_CORE.tex`), `prop:polarisation`(i)–(iii), for a family of which only the facts of its single terms are known (`HasNearBounds`): the polarisation of the torus has coefficients which satisfy the Ward identity, are symmetric, and decay in the distance of the bonds.
In the proof of `lem:cell-energy` they are the coefficients `Π − β_j Π^a` of the family less its counterterm.

* `exists_torusCoefficients`: the coefficients.
-/

@[expose] public section

open Set Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedVariational Polarisation

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The polarisation of the torus at the fields of two single bonds** (Core `prop:polarisation`(i)): at most `A` times an exponential of the distance of the bonds, with the half of the rate `ρ`; the other half bounds the sum over the base points. -/
theorem HasNearBounds.norm_polForm_single_le {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} [DecidableEq (LBond (zoneT S Q univ j hj))] {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ} (h : HasNearBounds c E r A κ δ)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) {ρ : ℝ} (hρ : 0 < ρ) (hρδ : 2 * ρ ≤ δ) (hρM : 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1) (b b' : LBond (zoneT S Q univ j hj)) (Z Z' : G.lieCSubmodule hG) :
    ‖polForm S c E (Pi.single b Z) (Pi.single b' Z')‖ ≤ Real.exp 2 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 * A * Real.exp (-(ρ / 2) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) * (‖Z‖ * ‖Z'‖) := by
  have hA := h.nonneg
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have : NeZero (nn (hS S) S.mT S.k j) := ⟨by unfold nn; positivity⟩
  generalize hBd : (2 : ℝ) ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) = Bd
  have hBd0 : 0 ≤ Bd := hBd ▸ mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg (pow_nonneg zero_le_two _) zero_le_one)
  obtain ⟨⟨b₀, μ⟩, hb₀⟩ := (zoneBond_bijective S Q hj).2 b
  obtain ⟨d, hd⟩ : ∃ d, d = dist b.val.2.1 b'.val.2.1 / sp S.L S.k j := ⟨_, rfl⟩
  have hform : polForm S c E (Pi.single b Z) (Pi.single b' Z') = ∑ y, ∑ X ∈ polDomains S hj (levelPoint S j y), iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 ![Pi.single b Z, Pi.single b' Z'] := by
    rw [← h.partialForm_eq_sum (fun _ ↦ Finset.Subset.refl _), partialForm, partialPhi_polDomains, polForm]
  -- the terms of one base point
  have hy : ∀ y ∈ Finset.univ, ‖∑ X ∈ polDomains S hj (levelPoint S j y), iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 ![Pi.single b Z, Pi.single b' Z']‖ ≤
      Real.exp 2 * Bd * A * Real.exp (-(ρ / 2) * d) * (‖Z‖ * ‖Z'‖) * Real.exp (-(ρ / 2 * Blocks.dinf b₀ y)) := fun y _ ↦ by
    have h1 : dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j = Blocks.dinf b₀ y := by
      rw [← hb₀, Blocks.dinf_comm]
      exact (congrArg (· / sp S.L S.k j) (RetainedUnit.dist_levelPoint S hj y b₀)).trans (mul_div_cancel_right₀ _ hsp.ne')
    have h2 : d ≤ dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j + dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j := by
      rw [hd, ← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle_left _ _ _) hsp.le
    have h3 : 0 ≤ dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j := div_nonneg dist_nonneg hsp.le
    have hexp : Real.exp (-ρ * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j + dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j)) ≤ Real.exp (-(ρ / 2) * d) * Real.exp (-(ρ / 2 * Blocks.dinf b₀ y)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := mul_le_mul_of_nonneg_left h2 (half_pos hρ).le
      have h5 := mul_nonneg (half_pos hρ).le h3
      rw [← h1]
      linarith only [h4, h5]
    calc _ ≤ ∑ X ∈ polDomains S hj (levelPoint S j y), A * Real.exp 2 * Real.exp (-ρ * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j + dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j)) * Real.exp (-(κ - 1) * linearSize S j X) * (‖Z‖ * ‖Z'‖) :=
          norm_sum_le_of_le _ fun X hX ↦ h.norm_iteratedFDeriv_single_le hρ.le hρδ hρM hX b b' Z Z'
      _ = A * Real.exp 2 * Real.exp (-ρ * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j + dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j)) * (∑ X ∈ polDomains S hj (levelPoint S j y), Real.exp (-(κ - 1) * linearSize S j X)) * (‖Z‖ * ‖Z'‖) := by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ A * Real.exp 2 * (Real.exp (-(ρ / 2) * d) * Real.exp (-(ρ / 2 * Blocks.dinf b₀ y))) * Bd * (‖Z‖ * ‖Z'‖) := by
          gcongr
          exact (domain_sum_point S hj (by linarith only [hκ]) _).trans_eq hBd
      _ = _ := by ring
  rw [hform, ← hd]
  refine (norm_sum_le_of_le _ hy).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Blocks.sum_exp_dinf_le b₀ (half_pos hρ)) (by positivity)).trans_eq ?_
  ring

/-- **The coefficients of the polarisation of the torus** (Core `prop:polarisation`(i)–(iii)): for a simple group there is a number `C`, which depends on the group only, such that the polarisation of every family with the facts of its single terms is `∑_{b, b'} P(b, b') Tr B₁(b) B₂(b')` with unique coefficients, which are symmetric, satisfy the Ward identity, and decay in the distance of the bonds. -/
theorem exists_torusCoefficients (hG : G.LieInput) (hGc : IsClosed G.mats) (hsimple : SimpleLie hG) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ}, HasNearBounds c E r A κ δ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
      ∀ {ρ : ℝ}, 0 < ρ → 2 * ρ ≤ δ → 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1 → ∃ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        (∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) ∧
        (∀ P' : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ, (∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P' b b' * trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) → P' = P) ∧
        (∀ b b', P b b' = P b' b) ∧
        (∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℂ) b', ∑ b, P b b' * (lam (bondPlus _ b) - lam (bondMinus _ b)) = 0) ∧
        ∀ b b', ‖P b b'‖ ≤ C * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 * A * Real.exp (-(ρ / 2) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) := by
  classical
  obtain ⟨hirr, X₀, hX₀, Y₀, hY₀, hXY⟩ := hsimple
  have hstar : ∀ X ∈ G.lieCSubmodule hG, Xᴴ ∈ G.lieCSubmodule hG := fun X hX ↦ GaugeGroup.conjTranspose_mem_lieC hX
  obtain ⟨T, hT, hT0, hTh⟩ := exists_herm _ hstar hX₀ fun h ↦ hXY (by rw [h]; simp)
  have htr : trace (T * Tᴴ) ≠ 0 := fun h ↦ hT0 (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  have hTn : 0 < ‖T‖ := norm_pos_iff.2 hT0
  have htrn : 0 < ‖trace (T * Tᴴ)‖ := norm_pos_iff.2 htr
  refine ⟨Real.exp 2 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) * (‖T‖ ^ 2 / ‖trace (T * Tᴴ)‖), mul_pos (mul_pos (Real.exp_pos _) (mul_pos (pow_pos two_pos _) (add_pos (pow_pos two_pos _) one_pos))) (by positivity), ?_⟩
  intro S Q j hj c E r A κ δ h hκ ρ hρ hρδ hρM
  obtain ⟨W, hWmn, hWpl, hWgc, hWD⟩ := h.exists_wardData hGc (D := fun y ↦ polDomains S hj (levelPoint S j y)) fun _ ↦ Finset.Subset.refl _
  have hform : ∀ B₁ B₂, polForm S c E B₁ B₂ = W.D 2 ![dataL hG _ B₁, dataL hG _ B₂] := fun B₁ B₂ ↦ by
    rw [← dataL_two, hWD, partialPhi_polDomains]
    rfl
  have hperf : W.Perfect := W.perfect_of_simple (hWgc ▸ hirr) ⟨X₀, hWgc ▸ hX₀, Y₀, hWgc ▸ hY₀, hXY⟩
  have hstarW : ∀ X ∈ W.gc, Xᴴ ∈ W.gc := fun X hX ↦ hWgc ▸ hstar X (hWgc ▸ hX)
  obtain ⟨P, hP⟩ := W.D2_coefficients hperf hstarW (hWgc ▸ hirr)
  have hPL : ∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)) := fun B₁ B₂ ↦ by
    rw [hform, hP _ _ (fun b ↦ by rw [hWgc]; exact (B₁ b).2) fun b ↦ by rw [hWgc]; exact (B₂ b).2]
    rfl
  refine ⟨P, hPL, fun P' hP' ↦ eq_of_sum_mul_trace_eq hT hT0 fun B₁ B₂ ↦ (hP' B₁ B₂).symm.trans (hPL B₁ B₂), W.coefficients_symm hstarW (hWgc ▸ hT) hT0 hP, fun lam b' ↦ ?_, fun b b' ↦ ?_⟩
  · have := W.coefficients_ward hperf (hWgc ▸ hT) (by rwa [hTh] at htr) hP lam b'
    rwa [hWpl, hWmn] at this
  · have hdec := h.norm_polForm_single_le hκ hρ hρδ hρM b b' ⟨T, hT⟩ ⟨Tᴴ, hstar _ hT⟩
    have hn : ‖(⟨Tᴴ, hstar _ hT⟩ : G.lieCSubmodule hG)‖ = ‖T‖ := l2_opNorm_conjTranspose T
    rw [hPL, sum_sum_mul_trace_single, norm_mul, hn, show ‖(⟨T, hT⟩ : G.lieCSubmodule hG)‖ = ‖T‖ from rfl] at hdec
    generalize (2 : ℝ) ^ (6 * 2 ^ 10) = z at hdec ⊢
    refine ((le_div_iff₀ htrn).2 hdec).trans_eq ?_
    ring

end CoreLean.WilsonLoop

end
