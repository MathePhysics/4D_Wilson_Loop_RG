module

public import CoreLean.CurrentRemainder
public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The current of a moved configuration — locality and the remainder `𝐅(𝐔, 𝐀)`

The current `J(𝐔)` of a configuration at a bond reads the plaquettes which contain the bond
(Core `def:current`), so at the interior bonds of a set it reads the configuration on the bonds of
the set only.  The current of a configuration moved by a field, `J(e^{ia₀𝐀}𝐔)`, is the current of
`𝐔` plus the second differences of the field, up to the remainder `𝐅(𝐔, 𝐀)` of Core
`lem:current-expansion` (`eq:current-expansion`), which upstream's `CoreLean.current_remainder`
bounds (`eq:current-remainder`).

## Main definitions

* `CoreLean.WilsonLoop.currentRemainder a hG 𝐔 𝐀`: the remainder
  `𝐅(𝐔, 𝐀) = J(e^{ia𝐀}𝐔) - J(𝐔) - D^*_𝐔 D_𝐔 𝐀` of `eq:current-expansion`, at the spacing `a`.

## Main statements

* `CoreLean.WilsonLoop.current_congr_of_eqOnBondsIn`: the current at an interior bond of `D`
  reads the configuration on the bonds of `D` only.
* `CoreLean.WilsonLoop.current_expMul`: `eq:current-expansion`,
  `J(e^{ia𝐀}𝐔) = J(𝐔) + D^*_𝐔 D_𝐔 𝐀 + 𝐅(𝐔, 𝐀)`.
* `CoreLean.WilsonLoop.currentRemainder_zero_right`: `𝐅(𝐔, 0) = 0`.
* `CoreLean.WilsonLoop.norm_currentRemainder_le`: the bound `eq:current-remainder`
  (`lem:current-expansion`(i)), upstream's `CoreLean.current_remainder`.
* `CoreLean.WilsonLoop.norm_currentRemainder_one_le_of_le_on`,
  `CoreLean.WilsonLoop.pow_mul_norm_currentRemainder_one_le_of_mul_le_on`: at the trivial
  configuration and an interior bond of a set `D`, the bound from the values and the differences
  of the field on the bonds and the plaquettes of `D` only, also in the weights of a spacing `w`.

## Implementation notes

* The remainder is defined for every spacing `a`, configuration and form; upstream's
  `CoreLean.RetainedSmallField.Fcur S hG 𝐔 𝐀` is `currentRemainder (aC S) hG 𝐔 𝐀` by definition
  (`RetainedSmallField.Fcur_eq_currentRemainder`, `Core/MinimiserPairs.lean`), and upstream's
  `CoreLean.current_remainder` is the bound `eq:current-remainder` of the same expression
  (`norm_currentRemainder_le`).
* `expMul_zero_left` is upstream's `CoreLean.RetainedSmallField.expMul_zero'`, which lies in a
  module of a much larger import closure.

## References

* Core `def:current`, `lem:current-expansion`, `eq:current-expansion`, `eq:current-remainder`,
  `def:support`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

/-- **The current at an inner bond reads the configuration on the bonds of the set only**: if two
configurations agree on the bonds of `D` (`EqOnBondsIn`), their currents agree at the bonds of `D`
all of whose plaquettes lie in `D` (`innerBondsIn`, Core `def:support`(i)), since the current
`J(U)(μ, x)` reads the plaquettes `p_{νμ}(x)`, `p_{νμ}(x - e_ν)` and the bonds `(ν, x - e_ν)`
(`current_congr`). -/
theorem current_congr_of_eqOnBondsIn [NeZero n] (a : ℂ) (hG : G.LieInput) {D : Finset (Site n)}
    {U U' : Config N n} (h : EqOnBondsIn D U U') {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn D) :
    current a hG U b.1 b.2 = current a hG U' b.1 b.2 := by
  refine current_congr a hG fun ν hν ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_innerBondsIn.1 hb ν hν
  obtain ⟨hx, hxν, -, -⟩ := plaqCorners_subset_iff.1 h₂
  exact ⟨plaq_congr_of_bondsIn h h₁, plaq_congr_of_bondsIn h h₂,
    h (ν, b.2 - unit n ν) (mem_bondsIn.2 ⟨hx, hxν⟩)⟩

/-- A configuration moved by a field agrees with another moved by the same field on the bonds on
which the two configurations agree. -/
theorem EqOnBondsIn.expMul [NeZero n] (a : ℂ) {D : Finset (Site n)} {U U' : Config N n}
    (h : EqOnBondsIn D U U') (A : Form1 N n) : EqOnBondsIn D (expMul a A U) (expMul a A U') :=
  fun b hb ↦ by simp only [CoreLean.expMul, h b hb]

variable (a : ℂ) (hG : G.LieInput)

/-- **The remainder `𝐅(𝐔, 𝐀)` of the current of a moved configuration** (Core
`lem:current-expansion`, `eq:current-expansion`): `J(e^{ia𝐀}𝐔) - J(𝐔) - D^*_𝐔 D_𝐔 𝐀`, at the
spacing `a`.  Upstream's `CoreLean.current_remainder` bounds it by `eq:current-remainder`. -/
def currentRemainder (U : Config N n) (A : Form1 N n) : Form1 N n :=
  fun μ x ↦ current a hG (expMul a A U) μ x - current a hG U μ x - Ds2 a U (D1 a U A) μ x

/-- **The current of a moved configuration** (Core `eq:current-expansion`):
`J(e^{ia𝐀}𝐔) = J(𝐔) + D^*_𝐔 D_𝐔 𝐀 + 𝐅(𝐔, 𝐀)`. -/
theorem current_expMul (U : Config N n) (A : Form1 N n) :
    current a hG (expMul a A U) =
      current a hG U + Ds2 a U (D1 a U A) + currentRemainder a hG U A := by
  ext1 μ
  ext1 x
  simp only [currentRemainder, Pi.add_apply]
  abel

/-- The second differences and the remainder together are the change of the current. -/
theorem dStarD_add_currentRemainder (U : Config N n) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    Ds2 a U (D1 a U A) μ x + currentRemainder a hG U A μ x =
      current a hG (expMul a A U) μ x - current a hG U μ x := by
  simp only [currentRemainder]
  abel

/-- The configuration moved by the zero field is the configuration (upstream's
`CoreLean.RetainedSmallField.expMul_zero'`). -/
@[simp]
theorem expMul_zero_left (U : Config N n) : expMul a (0 : Form1 N n) U = U := by
  ext1 μ
  ext1 x
  simp [CoreLean.expMul]

/-- **`𝐅(𝐔, 0) = 0`.** -/
@[simp]
theorem currentRemainder_zero_right (U : Config N n) : currentRemainder a hG U 0 = 0 := by
  ext μ x : 2
  simp [currentRemainder, Ds2, D1, Dfw, Dbw, Ad]

/-- **The bound of the remainder** (Core `lem:current-expansion`(i), `eq:current-remainder`), for
`𝐔` with values in `G^c` and `𝐀` with values in `𝔤^c`: at a bond `b = (x, x + ae_μ)` whose
plaquettes `p_{νμ}(y)`, `y ∈ {x, x - ae_ν}`, have `|𝐔(∂p) - 1| ≤ h ≤ c₆ = (48√N)⁻¹`, whose
transports change the operator norm by a factor of at most `2`, at which `𝐀` has norms at most
`m₀` with `|a|m₀ ≤ c₆` and the differences `D_𝐔𝐀` norms at most `m₁`,
`‖𝐅(𝐔, 𝐀)(b)‖ ≤ 512N((m₀ + |a|m₁)(m₁ + |a|⁻²h) + m₀³)`, which is the bound with the Core's
`C₈ = 1024N` and better.  This is upstream's
`CoreLean.current_remainder`, stated for `currentRemainder`. -/
theorem norm_currentRemainder_le [NeZero N] [NeZero n] (ha : a ≠ 0) (U : Config N n)
    (hU : ∀ μ x, U μ x ∈ G.complexified) (A : Form1 N n) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (μ : Fin 4) (x : Site n) {m₀ m₁ h : ℝ} (hm0 : 0 ≤ m₀) (hm1 : 0 ≤ m₁)
    (hh : h ≤ 1 / (48 * Real.sqrt N)) (hηm : ‖a‖ * m₀ ≤ 1 / (48 * Real.sqrt N))
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ h)
    (hAm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ‖A ν y‖ ≤ m₀ ∧ ‖A μ y‖ ≤ m₀ ∧ ‖A μ (y + unit n ν)‖ ≤ m₀ ∧ ‖A ν (y + unit n μ)‖ ≤ m₀)
    (hTr : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (U ν y) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ y) Z‖ ≤ 2 * ‖Z‖)
    (hV : ∀ ν, ν ≠ μ → ∀ Z : Matrix (Fin N) (Fin N) ℂ,
      ‖Ad (U.val ⟨x, ν, false⟩) Z‖ ≤ 2 * ‖Z‖)
    (hDm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ‖Dfw a U ν (A μ) y‖ ≤ m₁ ∧ ‖Dfw a U μ (A ν) y‖ ≤ m₁)
    (hDν : ∀ ν, ν ≠ μ → ‖Dfw a U ν (A ν) (x - unit n ν)‖ ≤ m₁) :
    ‖currentRemainder a hG U A μ x‖ ≤
      512 * N * ((m₀ + ‖a‖ * m₁) * (m₁ + ‖a‖⁻¹ ^ 2 * h) + m₀ ^ 3) :=
  current_remainder a hG ha U hU A hA μ x hm0 hm1 hh hηm hP hAm hTr hV hDm hDν

/-! ### The remainder at the trivial configuration, from the bonds and plaquettes of a set -/

section One

variable [NeZero N] [NeZero n]

/-- The plaquettes `p_{νμ}(y)`, `y ∈ {x, x - e_ν}`, `ν ≠ μ`, of an interior bond `(μ, x)` of `D`
have their corners in `D`. -/
theorem plaqCorners_subset_of_mem_innerBondsIn {D : Finset (Site n)} {b : Fin 4 × Site n}
    (hb : b ∈ innerBondsIn D) {ν : Fin 4} (hν : ν ≠ b.1) {y : Site n}
    (hy : y ∈ ({b.2, b.2 - unit n ν} : Finset (Site n))) : plaqCorners y ν b.1 ⊆ D := by
  obtain ⟨h₁, h₂⟩ := mem_innerBondsIn.1 hb ν hν
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact h₁
  · rw [Finset.mem_singleton.1 hy]
    exact h₂

/-- **The remainder at the trivial configuration reads the field on the star of the bond**
(Core `lem:current-expansion`(i) at `𝐔 = 1`, `eq:current-remainder`; upstream's
`CoreLean.current_remainder`): at an interior bond `b` of `D`, for a form `𝐀` with values in
`𝔤^c` whose values at the bonds of `D` are at most `m₀`, with `|a| m₀ ≤ (48√N)⁻¹`, and whose
differences `D_ν 𝐀_μ` at the plaquettes of `D` are at most `m₁`,
`‖𝐅(1, 𝐀)(b)‖ ≤ 512N((m₀ + |a|m₁)m₁ + m₀³)`. -/
theorem norm_currentRemainder_one_le_of_le_on (ha : a ≠ 0) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) {D : Finset (Site n)} {m₀ m₁ : ℝ}
    (hm₀ : ∀ b ∈ bondsIn D, ‖A b.1 b.2‖ ≤ m₀)
    (hm₁ : ∀ y ν μ, plaqCorners y ν μ ⊆ D → ‖Dfw a 1 ν (A μ) y‖ ≤ m₁)
    (hsmall : ‖a‖ * m₀ ≤ 1 / (48 * Real.sqrt N)) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn D) :
    ‖currentRemainder a hG 1 A b.1 b.2‖ ≤ 512 * N * ((m₀ + ‖a‖ * m₁) * m₁ + m₀ ^ 3) := by
  obtain ⟨μ, x⟩ := b
  have hst := fun ν (hν : ν ≠ μ) y hy ↦ plaqCorners_subset_of_mem_innerBondsIn hb hν (y := y) hy
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hx := hst ν₀ hν₀ x (by simp)
  obtain ⟨hx₀, hxν₀, -, -⟩ := plaqCorners_subset_iff.1 hx
  have hm₀' : 0 ≤ m₀ := (norm_nonneg _).trans (hm₀ (ν₀, x) (mem_bondsIn.2 ⟨hx₀, hxν₀⟩))
  have hm₁' : 0 ≤ m₁ := (norm_nonneg _).trans (hm₁ x ν₀ μ hx)
  have hTr : ∀ Z : Matrix (Fin N) (Fin N) ℂ,
      ‖Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) Z‖ ≤ 2 * ‖Z‖ := fun Z ↦ by
    rw [Ad_one]
    linarith [norm_nonneg Z]
  have h := norm_currentRemainder_le a hG ha 1 (fun _ _ ↦ G.complexified.one_mem) A hA μ x hm₀'
    hm₁' (h := 0) (by positivity) hsmall
    (fun ν _ y _ ↦ by simp [hs, hs2, ntr])
    (fun ν hν y hy ↦ by
      obtain ⟨hy₀, hyν, hyμ, hyνμ⟩ := plaqCorners_subset_iff.1 (hst ν hν y hy)
      exact ⟨hm₀ (ν, y) (mem_bondsIn.2 ⟨hy₀, hyν⟩), hm₀ (μ, y) (mem_bondsIn.2 ⟨hy₀, hyμ⟩),
        hm₀ (μ, y + unit n ν) (mem_bondsIn.2 ⟨hyν, hyνμ⟩),
        hm₀ (ν, y + unit n μ) (mem_bondsIn.2 ⟨hyμ, by rwa [add_right_comm]⟩)⟩)
    (fun ν _ y _ Z ↦ ⟨hTr Z, hTr Z⟩)
    (fun ν _ Z ↦ by simpa [Config.val] using hTr Z)
    (fun ν hν y hy ↦ ⟨hm₁ y ν μ (hst ν hν y hy),
      hm₁ y μ ν (plaqCorners_comm y ν μ ▸ hst ν hν y hy)⟩)
    (fun ν hν ↦ hm₁ _ ν ν (by
      obtain ⟨h₀, h₁, -, -⟩ := plaqCorners_subset_iff.1 (hst ν hν (x - unit n ν) (by simp))
      obtain ⟨-, h₂, -, -⟩ := plaqCorners_subset_iff.1 (hst ν hν x (by simp))
      rw [sub_add_cancel] at h₁
      exact plaqCorners_subset_iff.2 ⟨h₀, by rwa [sub_add_cancel], by rwa [sub_add_cancel],
        by rwa [sub_add_cancel]⟩))
  simpa using h

/-- **The weighted remainder at the trivial configuration, on the star of the bond** (Core
`lem:current-expansion`(i), `eq:current-remainder`, in the weights of `def:regular-pairs`): at an
interior bond `b` of `D`, if `w ≥ |a|`, the values of `𝐀` at the bonds of `D` satisfy
`w‖𝐀‖ ≤ ε` and its differences at the plaquettes of `D` satisfy `w²‖D_ν 𝐀_μ‖ ≤ ε`, with
`ε ≤ (48√N)⁻¹`, then `w³‖𝐅(1, 𝐀)(b)‖ ≤ 512N(2ε² + ε³)`: the bound does not depend on the
spacing `w`. -/
theorem pow_mul_norm_currentRemainder_one_le_of_mul_le_on (ha : a ≠ 0) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) {D : Finset (Site n)} {w ε : ℝ} (hw : ‖a‖ ≤ w)
    (h₀ : ∀ b ∈ bondsIn D, w * ‖A b.1 b.2‖ ≤ ε)
    (h₁ : ∀ y ν μ, plaqCorners y ν μ ⊆ D → w ^ 2 * ‖Dfw a 1 ν (A μ) y‖ ≤ ε)
    (hε : ε ≤ 1 / (48 * Real.sqrt N)) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn D) :
    w ^ 3 * ‖currentRemainder a hG 1 A b.1 b.2‖ ≤ 512 * N * (2 * ε ^ 2 + ε ^ 3) := by
  have hw₀ : 0 < w := (norm_pos_iff.2 ha).trans_le hw
  have hbD := innerBondsIn_subset_bondsIn D hb
  have hε₀ : 0 ≤ ε := (mul_nonneg hw₀.le (norm_nonneg _)).trans (h₀ b hbD)
  have hm₀ : ∀ b ∈ bondsIn D, ‖A b.1 b.2‖ ≤ ε / w := fun b hb ↦ by
    rw [le_div_iff₀ hw₀, mul_comm]; exact h₀ b hb
  have hm₁ : ∀ y ν μ, plaqCorners y ν μ ⊆ D → ‖Dfw a 1 ν (A μ) y‖ ≤ ε / w ^ 2 :=
    fun y ν μ hp ↦ by rw [le_div_iff₀ (by positivity), mul_comm]; exact h₁ y ν μ hp
  have hsmall : ‖a‖ * (ε / w) ≤ 1 / (48 * Real.sqrt N) := by
    refine le_trans ?_ hε
    rw [mul_div_assoc']
    exact div_le_of_le_mul₀ hw₀.le hε₀ (by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_right hw hε₀)
  have h := norm_currentRemainder_one_le_of_le_on a hG ha hA hm₀ hm₁ hsmall hb
  -- `(ε/w + |a| ε/w²) ε/w² + (ε/w)³ ≤ (2ε² + ε³)/w³`
  have hbd : (ε / w + ‖a‖ * (ε / w ^ 2)) * (ε / w ^ 2) + (ε / w) ^ 3 ≤
      (2 * ε ^ 2 + ε ^ 3) / w ^ 3 := by
    have e : (2 * ε ^ 2 + ε ^ 3) / w ^ 3 - ((ε / w + ‖a‖ * (ε / w ^ 2)) * (ε / w ^ 2) +
        (ε / w) ^ 3) = (w - ‖a‖) * ε ^ 2 / w ^ 4 := by
      field_simp
      ring
    have : 0 ≤ (w - ‖a‖) * ε ^ 2 / w ^ 4 := by
      have := sub_nonneg.2 hw
      positivity
    linarith
  calc w ^ 3 * ‖currentRemainder a hG 1 A b.1 b.2‖
      ≤ w ^ 3 * (512 * N * ((ε / w + ‖a‖ * (ε / w ^ 2)) * (ε / w ^ 2) + (ε / w) ^ 3)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ w ^ 3 * (512 * N * ((2 * ε ^ 2 + ε ^ 3) / w ^ 3)) := by gcongr
    _ = 512 * N * (2 * ε ^ 2 + ε ^ 3) := by field_simp

end One

end CoreLean.WilsonLoop
