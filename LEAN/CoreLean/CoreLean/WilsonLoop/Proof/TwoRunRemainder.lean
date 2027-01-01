module

public import CoreLean.WilsonLoop.Core.TwoRunRows
public import CoreLean.WilsonLoop.Proof.TwoRunFineAction

/-!
# The remainder of the fluctuation of two runs

The functions `f_□(s; A) = Φ_□(𝓗_n(s; 𝔟(A)))` of the cubes of a step, as functions of the field `A`
of the unit lattice, in the two runs of a step at a common coupling `g`.

## Main statements

* `TwoRunStep.exists_norm_cubeAction_data_sub_le`: Supplement `prop:two-run-remainder`(ii).
* `TwoRunStep.exists_norm_cubeAction_data_sub_le_complex`: Supplement
  `prop:two-run-remainder`(iii).

Part (i) is in `Core/TwoRunUnitMaps.lean` and `Core/TwoRunRows.lean`: the maps `C`, `h`, `D̃`, the
fields `B`, `B'`, the data `𝔟` (`TwoRunStep.UnitFrame.rowMap_dataB`), the terms `G_y`, `J_c`, `J_b`
and `𝐕_J` (`TwoRunStep.UnitFrame.VJ_eq`) are the same in the two runs.

## Implementation notes

* The source takes `g‖A‖_∞ ≤ r'_* = min{r_*, c_rr}`, with the number `r_*` of Core
  `lem:remainder-local`.  Here the condition is `g‖A‖_∞ ≤ c_rr`, which is weaker, and `c_rr` depends
  on the radius `r_M` of the coordinate setting.
* The bound `ρ` of `r_M` depends on the numbers `ν` only.  The constants depend on `ν` and on
  `r_M ≤ ρ`.  Neither depends on the step.
  With `r_M = ρ`, and the numbers of `exists_twoRunNumbers`, which are chosen from `L`, `G`, `β`,
  `M_w` and `κ₁`, they depend on `L`, `G`, `β`, `M_w` and `κ₁` only.
* The numbers are assumed to satisfy `ν.IsLinearising hG`, as those of the source do; see
  `Proof/TwoRunFineAction.lean`.
* A cube of the step is given by its index `k` with values below any `q`.  The function of the cube
  depends on the numbers `k_ν` only, and `StepCubes.stepQ` is the number `q` of the step.
* Part (iv) of the proposition, on the difference of the terms `𝐕_g(Y; A)`, is not stated here.

## References

* Supplement `prop:two-run-remainder`.
* Core `lem:remainder-local`, `lem:unit-maps`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SequenceAverages MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (hG : G.LieInput) (ν : TwoRunNumbers)

/-- **Supplement `prop:two-run-remainder`(ii), the functions of the cubes of two runs at real
arguments**: at a common coupling `g`, for real `s` with `|s(Δ)| ≤ e^{κ₁}` and `A` with values in
`𝔤` and `g‖A‖_∞ ≤ c_rr`, `|f^B_□(s; A) - f^A_□(s; A)| ≤ C_rr M⁴ ε_n`. -/
theorem exists_norm_cubeAction_data_sub_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ ρ > 0, ∀ rM, 0 < rM → rM ≤ ρ → ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν)
      (F : T.UnitFrame rM), T.α + T.γ ≤ c → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ) (g : ℝ)
      (A : Form1 N (nn (hS T.A) T.A.mT T.A.k T.n)),
      T.IsParameter Yc σ s → (∀ i ∈ σ, (s i).im = 0) → (∀ μ x, A μ x ∈ G.lie) → 0 ≤ g →
      g * ‖A‖ ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k (F.dataB g A) -
          T.famA.cubeAction Yc σ s T.quadA k (F.dataA g A)‖ ≤
            C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε := by
  obtain ⟨ρ, hρ, H⟩ := exists_normData_dataB_le hG ν hGc
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_norm_cubeAction_sub_le hG ν hGc hν
  refine ⟨ρ, hρ, fun rM hrM hrM' ↦ ?_⟩
  obtain ⟨a, ha, C, hC, H⟩ := H rM hrM hrM'
  refine ⟨min c₁ (min a (c₁ / C)), by positivity, C₁, hC₁, ?_⟩
  intro T F hT Yc σ s g A hs hre hA hg hgA q k
  obtain ⟨-, h₂, h₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hgA
  have hn : ‖(g : ℂ) • A‖ = g * ‖A‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hg]
  obtain ⟨hd, -, hr⟩ := H T F g A (hn.trans_le h₂)
  rw [← F.rowMap_dataB g A]
  refine H₁ T (hT.trans (min_le_left _ _)) Yc σ s _ ⟨hs, hre, fun c _ ↦ hr hA c⟩
    ((hd Yc σ).trans ?_) k
  rw [hn, mul_comm]
  exact (le_div_iff₀ hC).1 h₃

/-- **Supplement `prop:two-run-remainder`(iii), the functions of the cubes of two runs at complex
arguments**: for `|s(Δ)| ≤ ¼ e^{κ₁}` and `A` with values in `𝔤ᶜ` and `g‖A(b)‖ ≤ ¼ c_rr` at every
bond, `|f^B_□(s; A) - f^A_□(s; A)| ≤ C_rr M⁴ ε_n^{θ_c}`. -/
theorem exists_norm_cubeAction_data_sub_le_complex (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ ρ > 0, ∀ rM, 0 < rM → rM ≤ ρ → ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν)
      (F : T.UnitFrame rM), T.α + T.γ ≤ c → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ) (g : ℝ)
      (A : Form1 N (nn (hS T.A) T.A.mT T.A.k T.n)),
      T.IsParameter Yc σ s → (∀ i ∈ σ, ‖s i‖ ≤ Real.exp ν.κ / 4) → (∀ μ x, A μ x ∈ G.lieC) →
      0 ≤ g → (∀ μ x, g * ‖A μ x‖ ≤ c / 4) → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k (F.dataB g A) -
          T.famA.cubeAction Yc σ s T.quadA k (F.dataA g A)‖ ≤
            C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε ^ Complex.twoConstantsExponent := by
  obtain ⟨ρ, hρ, H⟩ := exists_normData_dataB_le hG ν hGc
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_norm_cubeAction_sub_le_complex hG ν hGc hν
  refine ⟨ρ, hρ, fun rM hrM hrM' ↦ ?_⟩
  obtain ⟨a, ha, C, hC, H⟩ := H rM hrM hrM'
  have hc : 0 < min c₁ (min a (c₁ / C)) := by positivity
  refine ⟨_, hc, C₁, hC₁, ?_⟩
  intro T F hT Yc σ s g A hs hs' hA hg hgA q k
  have hn : ‖(g : ℂ) • A‖ ≤ min c₁ (min a (c₁ / C)) / 4 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hg]
    exact hgA μ x
  have h₂ : min c₁ (min a (c₁ / C)) ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : min c₁ (min a (c₁ / C)) ≤ c₁ / C := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hd, hl, -⟩ := H T F g A (hn.trans (by linarith))
  rw [← F.rowMap_dataB g A]
  refine H₁ T (hT.trans (min_le_left _ _)) Yc σ s _ hs hs' (fun c _ ↦ hl hA c)
    ((hd Yc σ).trans ?_) k
  calc C * ‖(g : ℂ) • A‖ ≤ C * (c₁ / C / 4) := by gcongr; linarith
    _ = c₁ / 4 := by field_simp

end CoreLean.WilsonLoop.TwoRunStep
