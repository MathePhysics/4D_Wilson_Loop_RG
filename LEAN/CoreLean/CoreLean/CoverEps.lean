module

public import CoreLean.CoverKernel
public import CoreLean.CoverFibreSum
public import CoreLean.RetainedUnitLatticeInverse

@[expose] public section

/-! # The error of the covering identity for the kernels

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`: "On `𝕋'` the second derivative of `Φ'_l` is
the sum over `r₁, r₂ ∈ 𝒫` of the second derivatives in the directions `T𝟏_{r₁b̃}` and `T𝟏_{r₂b̃'}`, each of which is
bounded in the same way with the distance `|r₁b̃₋ − r₂b̃'₋|_∞` of `𝕋'`".

The lift of `T₀𝟏_b` is the sum of `T₀𝟏_c` over the bonds `c` over `b` (`liftDataL_single_sum`), so the second
derivative of `Φ'_l` at the two lifts is the double sum over the two fibres (`map_sum_two`). With a bound
`A e^{−r|b₋ − b'₋|/a}‖B₁‖‖B₂‖` of the second derivatives of `Φ_l` and of `Φ'_l` at data supported on single bonds,
the double sum is at most `D A‖T₀‖²(2/(1 − e^{−rn/8}))⁴` (`fibre_exp_sum`, `D` the number of the points of a fibre),
and the identity `kernel_cover` gives (`eps_bound`)
`|t₀||Π_{μν}(x) − Σ_{py' = x}Π'_{μν}(y')| ⩽ A‖T₀‖²(1 + (2/(1 − e^{−rn/8}))⁴)`.
* `map_sum_two`, `liftDataL_single_sum`, `eps_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Cover

open Lattices DomainGrid SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField PairConcrete Polarisation Matrix Blocks

/-- **A continuous bilinear map at two sums.** -/
lemma map_sum_two {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 => E) F)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (g : ι → E) (h : κ → E) :
    f ![∑ a ∈ s, g a, ∑ b ∈ t, h b] = ∑ a ∈ s, ∑ b ∈ t, f ![g a, h b] := by
  classical
  have hu : ∀ u v : E, (![u, v] : Fin 2 → E) = Function.update ![0, v] 0 u := fun u v => by
    funext i; fin_cases i <;> simp
  have hv : ∀ u v : E, (![u, v] : Fin 2 → E) = Function.update ![u, 0] 1 v := fun u v => by
    funext i; fin_cases i <;> simp
  have e1 := f.toMultilinearMap.map_update_sum s 0 g ![0, ∑ b ∈ t, h b]
  simp only [ContinuousMultilinearMap.coe_coe] at e1
  rw [hu, e1]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e2 := f.toMultilinearMap.map_update_sum t 1 h ![g a, 0]
  simp only [ContinuousMultilinearMap.coe_coe] at e2
  rw [← hu, hv, e2]
  exact Finset.sum_congr rfl fun b _ => by rw [← hv]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S S' : SeqDom} {d : ℕ} {hG : G.LieInput} (Q : PairSetting hG S) (Q' : PairSetting hG S') {j : ℕ}
  (hj : j ≤ S.k) (hj' : j ≤ S'.k)

open Classical in
/-- **The lift of a single bond** is the sum over the bonds above it. -/
lemma liftDataL_single_sum (hc : IsCover S S' d) (b : LBond (zoneT S Q univ j hj)) (X : G.lieCSubmodule hG) :
    liftDataL Q Q' hj hj' hc (Pi.single b X) =
      ∑ c ∈ Finset.univ.filter (fun c => coverBond Q Q' hj hj' hc c = b), Pi.single c X := by
  classical
  rw [liftDataL_single]
  funext c'
  rw [Finset.sum_apply]
  simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- **The error of the covering identity for the kernels** (see the module documentation). -/
theorem eps_bound (hc : IsCover S S' d) (c : ZoneChart S Q univ j hj) (c' : ZoneChart S' Q' univ j hj')
    (E : TermFamily (N := N) S) (E' : TermFamily (N := N) S') (ℓ₀ : ℝ)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (P' : LBond (zoneT S' Q' univ j hj') → LBond (zoneT S' Q' univ j hj') → ℂ)
    (hexp : ∀ B₁ B₂, polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hexp' : ∀ B₁ B₂, polForm S' c' E' B₁ B₂ = ∑ b, ∑ b', P' b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hT : ∀ (k y₁ y₂ : Site (nn (hS S') S'.mT S'.k j)) (μ ν : Fin 4),
      P' (zoneBond S' Q' hj' (y₁ + k) μ) (zoneBond S' Q' hj' (y₂ + k) ν) =
        P' (zoneBond S' Q' hj' y₁ μ) (zoneBond S' Q' hj' y₂ ν))
    (hD2 : ∀ B₁ B₂, iteratedFDeriv ℂ 2 (polPhiSm S' c' E' ℓ₀) 0
        ![liftDataL Q Q' hj hj' hc B₁, liftDataL Q Q' hj hj' hc B₂] =
      ((Finset.univ.filter fun y' : Site (nn (hS S') S'.mT S'.k j) =>
        criticalRegularPeriodReduction (coverDvd hc j) y' = 0).card : ℂ) *
        iteratedFDeriv ℂ 2 (polPhiSm S c E ℓ₀) 0 ![B₁, B₂])
    (hs : ContDiffAt ℂ 2 (polPhiSm S c E ℓ₀) 0) (hl : ContDiffAt ℂ 2 (polPhiLg S c E ℓ₀) 0)
    (hs' : ContDiffAt ℂ 2 (polPhiSm S' c' E' ℓ₀) 0) (hl' : ContDiffAt ℂ 2 (polPhiLg S' c' E' ℓ₀) 0)
    (T₀ : G.lieCSubmodule hG) {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r)
    (hdec : ∀ (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (b b' : LBond (zoneT S Q univ j hj)),
      (∀ cb, B₁ cb ≠ 0 → cb = b) → (∀ cb, B₂ cb ≠ 0 → cb = b') →
      ‖iteratedFDeriv ℂ 2 (polPhiLg S c E ℓ₀) 0 ![B₁, B₂]‖ ≤
        A * Real.exp (-r * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) * (‖B₁‖ * ‖B₂‖))
    (hdec' : ∀ (B₁ B₂ : LBond (zoneT S' Q' univ j hj') → G.lieCSubmodule hG)
      (b b' : LBond (zoneT S' Q' univ j hj')),
      (∀ cb, B₁ cb ≠ 0 → cb = b) → (∀ cb, B₂ cb ≠ 0 → cb = b') →
      ‖iteratedFDeriv ℂ 2 (polPhiLg S' c' E' ℓ₀) 0 ![B₁, B₂]‖ ≤
        A * Real.exp (-r * (dist b.val.2.1 b'.val.2.1 / sp S'.L S'.k j)) * (‖B₁‖ * ‖B₂‖))
    (μ ν : Fin 4) (x : Site (nn (hS S) S.mT S.k j)) :
    ‖trace ((T₀ : Mat) * (T₀ : Mat))‖ * ‖polK S Q hj P μ ν x -
      ∑ y' ∈ Finset.univ.filter (fun y' => criticalRegularPeriodReduction (coverDvd hc j) y' = x),
        polK S' Q' hj' P' μ ν y'‖ ≤
    A * ‖T₀‖ ^ 2 * (1 + (2 / (1 - Real.exp (-(r * (nn (hS S) S.mT S.k j : ℕ) / 8)))) ^ 4) := by
  rw [← norm_mul, kernel_cover Q Q' hj hj' hc c c' E E' ℓ₀ P P' hexp hexp' hT hD2 hs hl hs' hl' T₀ μ ν x]
  set fib0 := Finset.univ.filter fun y' : Site (nn (hS S') S'.mT S'.k j) =>
    criticalRegularPeriodReduction (coverDvd hc j) y' = 0 with hfib0
  set Λ₀ := (2 / (1 - Real.exp (-(r * (nn (hS S) S.mT S.k j : ℕ) / 8)))) ^ 4 with hΛ₀
  have hsupp : ∀ (B : Type _) [DecidableEq B] (b : B) (cb : B), (Pi.single b T₀ : B → G.lieCSubmodule hG) cb ≠ 0 →
      cb = b := fun B _ b cb h => by
    by_contra hne; exact h (Pi.single_eq_of_ne hne _)
  -- the part on `𝕋`
  have h1 : ‖iteratedFDeriv ℂ 2 (polPhiLg S c E ℓ₀) 0
      ![Pi.single (zoneBond S Q hj 0 μ) T₀, Pi.single (zoneBond S Q hj x ν) T₀]‖ ≤ A * ‖T₀‖ ^ 2 := by
    refine (hdec _ _ _ _ (hsupp _ _) (hsupp _ _)).trans ?_
    rw [Pi.norm_single, Pi.norm_single, ← sq]
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
    have hle : Real.exp (-r * (dist (zoneBond S Q hj 0 μ).val.2.1 (zoneBond S Q hj x ν).val.2.1 / sp S.L S.k j)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have := div_nonneg (dist_nonneg (x := (zoneBond S Q hj 0 μ).val.2.1) (y := (zoneBond S Q hj x ν).val.2.1)) hsp.le
        nlinarith)
    have := mul_le_mul_of_nonneg_left hle hA
    nlinarith [sq_nonneg ‖T₀‖]
  -- the part on `𝕋'`: the double sum over the fibres
  have hterm : ∀ y₁ y₂ : Site (nn (hS S') S'.mT S'.k j),
      ‖iteratedFDeriv ℂ 2 (polPhiLg S' c' E' ℓ₀) 0
        ![Pi.single (zoneBond S' Q' hj' y₁ μ) T₀, Pi.single (zoneBond S' Q' hj' y₂ ν) T₀]‖ ≤
        A * ‖T₀‖ ^ 2 * Real.exp (-(r * dinf y₁ y₂)) := fun y₁ y₂ => by
    refine (hdec' _ _ _ _ (hsupp _ _) (hsupp _ _)).trans (le_of_eq ?_)
    rw [Pi.norm_single, Pi.norm_single]
    have hsp := Lattices.sp_pos (k := S'.k) S'.Lpos j
    have hd : dist (zoneBond S' Q' hj' y₁ μ).val.2.1 (zoneBond S' Q' hj' y₂ ν).val.2.1 / sp S'.L S'.k j =
        (dinf y₁ y₂ : ℝ) := by
      show dist (levelPoint S' j y₁) (levelPoint S' j y₂) / sp S'.L S'.k j = _
      rw [RetainedUnit.dist_levelPoint S' hj', mul_div_assoc, div_self hsp.ne', mul_one]
    rw [hd, neg_mul]; ring
  have hD0 : (0 : ℝ) < fib0.card := by
    rw [Nat.cast_pos, Finset.card_pos]
    exact ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, red_zero _⟩⟩
  have h2 : ‖iteratedFDeriv ℂ 2 (polPhiLg S' c' E' ℓ₀) 0
      ![liftDataL Q Q' hj hj' hc (Pi.single (zoneBond S Q hj 0 μ) T₀),
        liftDataL Q Q' hj hj' hc (Pi.single (zoneBond S Q hj x ν) T₀)]‖ ≤ fib0.card * (A * ‖T₀‖ ^ 2 * Λ₀) := by
    rw [liftDataL_single_sum, liftDataL_single_sum, map_sum_two]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c₁ _ => norm_sum_le _ _).trans ?_
    rw [sum_fibre_bond Q Q' hj hj' hc _ 0 μ]
    simp only [sum_fibre_bond Q Q' hj hj' hc _ x ν]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y₁ _ => ?_
    calc _ ≤ ∑ y₂ ∈ Finset.univ.filter (fun y' => criticalRegularPeriodReduction (coverDvd hc j) y' = x),
          A * ‖T₀‖ ^ 2 * Real.exp (-(r * dinf y₁ y₂)) := Finset.sum_le_sum fun y₂ _ => hterm y₁ y₂
      _ = A * ‖T₀‖ ^ 2 * ∑ y₂ ∈ Finset.univ.filter (fun y' => criticalRegularPeriodReduction (coverDvd hc j) y' = x),
          Real.exp (-(r * dinf y₁ y₂)) := by rw [Finset.mul_sum]
      _ ≤ A * ‖T₀‖ ^ 2 * Λ₀ :=
          mul_le_mul_of_nonneg_left (fibre_exp_sum (coverDvd hc j) y₁ x hr) (by positivity)
  -- the two parts
  have hDn : ‖((fib0.card : ℂ))⁻¹‖ = (fib0.card : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  calc ‖iteratedFDeriv ℂ 2 (polPhiLg S c E ℓ₀) 0
        ![Pi.single (zoneBond S Q hj 0 μ) T₀, Pi.single (zoneBond S Q hj x ν) T₀] -
      ((fib0.card : ℂ))⁻¹ * iteratedFDeriv ℂ 2 (polPhiLg S' c' E' ℓ₀) 0
        ![liftDataL Q Q' hj hj' hc (Pi.single (zoneBond S Q hj 0 μ) T₀),
          liftDataL Q Q' hj hj' hc (Pi.single (zoneBond S Q hj x ν) T₀)]‖
      ≤ A * ‖T₀‖ ^ 2 + (fib0.card : ℝ)⁻¹ * (fib0.card * (A * ‖T₀‖ ^ 2 * Λ₀)) := by
        refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
        rw [norm_mul, hDn]
        exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hD0.le)
    _ = A * ‖T₀‖ ^ 2 * (1 + Λ₀) := by
        rw [← mul_assoc, inv_mul_cancel₀ hD0.ne', one_mul]; ring

end Cover
end CoreLean

end
