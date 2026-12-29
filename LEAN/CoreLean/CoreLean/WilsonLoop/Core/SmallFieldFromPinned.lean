module

public import CoreLean.SmallFieldStep

/-!
# `thm:small-field-step` at one block size, with the numbers pinned

Upstream's `WalkFamilies.SmallFieldFrom` gives, for every block size `M = L^{m_M} ≥ L^{m₀}`, the
radii `ᾱ₀`, `ᾱ₁`, a bound `E₀ ≥ E₀(κ, M)` and the constant `c_loc` of the theorem, numbers `𝔫`
of the step (before the threshold `ε^f`, the scale and the torus) and, for every scale, one system
`𝒱` of potentials for all thresholds `ε^f ≤ ε^f_0`. This file reads off the consequences which the
users of the theorem at the levels of a chain need: the numbers of the step carry the given
`F`, `r_M`, `c_A`, `C_A`, `γ`, `q`; every step has the radii `(ᾱ₀, ᾱ₁)`
(`eq:fluctuation-space-radii`) and the constant `E₀ = E₀(κ, M)` of its new family; every setting
with full old families (`OldFamily.IsFull`, the Core's families of regular terms) is a step; and on
the torus the conclusions of the theorem hold.

## Main statements

* `WalkFamilies.SmallFieldFrom.exists_pinned`: the statement above.

## References

* Core `thm:small-field-step`, `eq:fluctuation-space-radii`, `def:old-terms`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages RetainedUnit RetainedSmallField ActStep JacReal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom}
  {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {F : ActNums} {mF : ℕ} {cA CA rM : ℝ}
  {ρ : RefNumbers} {a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs : ℝ} {q : ℕ} {κ γ Br : ℝ} {m₀ : ℕ}

/-- **The constants of the activities**: `0 < c_A` and `2 ≤ C_A` (`ActConst`), read off the
theorem at the least block size `L^{m₀}`. -/
theorem SmallFieldFrom.cA_pos_two_le_CA
    (H : SmallFieldFrom hG R₀ P₀ F mF cA CA rM ρ a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs ν q κ γ Br m₀) :
    0 < cA ∧ 2 ≤ CA := by
  obtain ⟨𝔫, -, -, ⟨-, -, qcA, qCA, -⟩, -, -, -, -, hA, -⟩ :=
    H m₀ le_rfl _ _ _ _ rfl rfl le_rfl rfl
  exact ⟨qcA ▸ hA.1, qCA ▸ hA.2.2.1⟩

/-- **Core `thm:small-field-step` at one block size, with the numbers pinned**: at a block size
`M = L^{m_M} ≥ L^{m₀}`, for the radii `ᾱ₁ = stepα₁ …`, `ᾱ₀ = stepα₀ …`, the bound `E₀ = E₀(κ, M)`
and `c_loc` of the theorem, there are numbers `𝔫` of the step, which do not depend on `ε^f`, the
scale or the torus, with the given `F`, `r_M`, `c_A`, `C_A`, `γ`, `q` and `C₁₀ > 0`, a threshold
`ε^f_0 > 0` and, at every scale, potentials `𝒱` for all thresholds `ε^f ≤ ε^f_0`, such that for
each such `ε^f`:
* every step has the radii `(ᾱ₀, ᾱ₁)` and the constant `E₀` of its new family;
* every setting with full old families, a region in the interior and the two conditions on `ε^f`
  is a step, with any cut-off;
* on the torus, for full old families, data with `ε₁ = 0` and a cut-off which is the same function
  at every bond, the conclusions of the theorem hold (`StepTheorem`). -/
theorem SmallFieldFrom.exists_pinned
    (H : SmallFieldFrom hG R₀ P₀ F mF cA CA rM ρ a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs ν q κ γ Br m₀)
    (hL : 7 ≤ R₀.L) (hBr : 1 ≤ Br) {mM : ℕ} (hm : m₀ ≤ mM) {α₀ α₁ E₀ cloc : ℝ} (h₁ : 0 < α₁)
    (e₁ : α₁ = stepα₁ (gamF CA R₀.L ((R₀.L : ℝ) ^ mM) F.cGam' γ
      (cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ))) a₆ b)
    (e₀ : α₀ = stepα₀ α₁ C₁₈ ((R₀.L : ℝ) ^ mM) Br)
    (eE : E₀ = stepE₀ F (Module.finrank ℝ (VR hG)) R₀.L mM κ)
    (ecl : cloc = cs * min α₀ (min γ cΓ) / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ)) :
    ∃ (𝔫 : FluctNums) (εf₀ : ℝ), 0 < εf₀ ∧ 0 < 𝔫.C₁₀ ∧ 𝔫.F = F ∧ 𝔫.rM = rM ∧ 𝔫.cA = cA ∧
      𝔫.CA = CA ∧ 𝔫.γ = γ ∧ 𝔫.q = q ∧ ∀ k n : ℕ,
      ∃ 𝒱 : LAFamily 𝔫 εf₀ hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀,
      ∀ (εf : ℝ) (h0 : 0 < εf) (h1 : εf ≤ εf₀),
        (∀ {𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM}
            {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep (𝔫.withThreshold εf) 𝒢 𝒞),
          X.SpaceRadii Br α₀ α₁ ∧ ∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = E₀) ∧
        (∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM)
            (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀), (∀ j, (𝒞.T j).IsFull) →
          IsInner 𝒢.S n 𝒢.Λ → 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ → ∀ cut : StepCut (Bd 𝒢.S n) εf,
          c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.C₁₀ q * εf ≤
            PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) →
          Real.exp (-(εf / 𝒞.g) ^ (2 : ℕ) / c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.C₁₀ q) ≤ εf →
          ∃ X : FluctStep (𝔫.withThreshold εf) 𝒢 𝒞, X.cut = cut) ∧
        ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM)
          (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (X : FluctStep (𝔫.withThreshold εf) 𝒢 𝒞),
          (∀ j, (𝒞.T j).IsFull) → 𝒢.IsTorus → 𝒢.Q.Br = Br → 𝒢.D.ε₁ = 0 →
          (∃ χ₀ : ℝ → ℝ, ∀ b, X.cut.χ b = χ₀) → StepTheorem X (𝒱.pots h0 h1) := by
  obtain ⟨𝔫, εf₀, hε, ⟨qF, -, qcA, qCA, qrM, qγ, qC₁₈, qq, qcsp⟩, hC₁₀, -, -, -, -, H⟩ :=
    H mM hm α₀ α₁ E₀ cloc e₁ e₀ eE.ge ecl
  refine ⟨𝔫, εf₀, hε, hC₁₀, qF, qrM, qcA, qCA, qγ, qq, fun k n ↦ ?_⟩
  obtain ⟨𝒱, -, H⟩ := H k n
  refine ⟨𝒱, fun εf h0 h1 ↦ ?_⟩
  obtain ⟨Hex, Hthm⟩ := H εf h0 h1
  refine ⟨fun {𝒢 𝒞} X ↦ ⟨?_, fun {B} hB ↦ ?_⟩, fun 𝒢 𝒞 hful hin hbs cut t₁ t₂ ↦
    Hex 𝒢 𝒞 (bgArgs_of_isFull _ hful _) hin hbs cut t₁ t₂,
    fun 𝒢 𝒞 X hful hT hQ hε₁ hχ ↦ (Hthm 𝒢 𝒞 X hful hT hQ hε₁ hχ).2.1⟩
  · refine spaceRadii X hL (b := b) (a₆ := a₆) hBr h₁ ?_ ?_
    · change α₁ = stepα₁ (gamF 𝔫.CA R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.F.cGam' 𝔫.γ 𝔫.csp) a₆ b
      rw [qCA, qF, qγ, qcsp]
      exact e₁
    · change α₀ = stepα₀ α₁ 𝔫.C₁₈ ((R₀.L : ℝ) ^ mM) Br
      rw [qC₁₈]
      exact e₀
  · refine (X.E₀new_eq hB).trans ?_
    change stepE₀ 𝔫.F _ _ _ _ = E₀
    rw [qF, eE]

end WalkFamilies

end CoreLean
