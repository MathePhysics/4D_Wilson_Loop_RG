module

public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible

/-!
# The remainder of the current for fields on the bonds of a set

The remainder `𝐅(𝐔, 𝐀) = J(e^{ia𝐀}𝐔) - J(𝐔) - D^*_𝐔 D_𝐔 𝐀` of the current of a moved configuration
(Core `lem:current-expansion`) at an interior bond of a set `D` of sites reads `𝐔` and `𝐀` on the
bonds of `D` only.  So its bound `eq:current-remainder` holds for fields which have their values in
`G^c` and `𝔤^c` on these bonds, as the Core has them in the estimates on a domain (`lem:two-moves`).

## Main statements

* `CoreLean.WilsonLoop.currentRemainder_congr_of_eqOnBondsIn`: the locality of the remainder.
* `CoreLean.WilsonLoop.norm_currentRemainder_le_on`: the bound for fields on the bonds of `D`.

## References

* Core `lem:current-expansion`, `eq:current-remainder`, `def:support`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N}

/-! ### The remainder of the current reads the bonds of a set -/

/-- The curl is additive: `D_U(A - A') = D_U A - D_U A'`. -/
theorem D1_sub (b : ℂ) (U : Config N n) (A A' : Form1 N n) :
    D1 b U (A - A') = D1 b U A - D1 b U A' := by
  ext1 μ; ext1 ν; ext1 x
  simp only [D1, Dfw, Pi.sub_apply, Ad_sub, smul_sub]
  abel

/-- The divergence of `2`-forms is additive: `D^*_U(K - K') = D^*_U K - D^*_U K'`. -/
theorem Ds2_sub (b : ℂ) (U : Config N n) (K K' : Form2 N n) :
    Ds2 b U (K - K') = Ds2 b U K - Ds2 b U K' := by
  ext1 μ; ext1 x
  simp only [Ds2, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · simp only [Dbw, Pi.sub_apply, Ad_sub, smul_sub]
    abel
  · simp

section On

variable [NeZero n] {D : Finset (Site n)} {U U' : Config N n} {A A' : Form1 N n}

/-- **The curl on a plaquette of `D` reads the bonds of `D` only.** -/
theorem D1_congr_of_eqOnBondsIn (a : ℂ) (hU : EqOnBondsIn D U U') (hA : EqOnBondsIn D A A')
    {x : Site n} {μ ν : Fin 4} (h : plaqCorners x μ ν ⊆ D) :
    D1 a U A μ ν x = D1 a U' A' μ ν x := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := plaqCorners_subset_iff.1 h
  simp only [D1, Dfw, hU (μ, x) (mem_bondsIn.2 ⟨h₀, h₁⟩), hU (ν, x) (mem_bondsIn.2 ⟨h₀, h₂⟩),
    hA (μ, x) (mem_bondsIn.2 ⟨h₀, h₁⟩), hA (ν, x) (mem_bondsIn.2 ⟨h₀, h₂⟩),
    hA (ν, x + unit n μ) (mem_bondsIn.2 ⟨h₁, h₃⟩),
    hA (μ, x + unit n ν) (mem_bondsIn.2 ⟨h₂, by rwa [add_right_comm]⟩)]

/-- **The remainder `𝐅(𝐔, 𝐀)` at an interior bond of `D` reads the bonds of `D` only.** -/
theorem currentRemainder_congr_of_eqOnBondsIn (a : ℂ) (hG : G.LieInput) (hU : EqOnBondsIn D U U')
    (hA : EqOnBondsIn D A A') {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn D) :
    currentRemainder a hG U A b.1 b.2 = currentRemainder a hG U' A' b.1 b.2 := by
  have h : EqOnBondsIn D (expMul a A U) (expMul a A' U') := fun b hb ↦ by
    simp only [CoreLean.expMul, hU b hb, hA b hb]
  simp only [currentRemainder]
  rw [current_congr_of_eqOnBondsIn a hG h hb, current_congr_of_eqOnBondsIn a hG hU hb,
    Ds2_congr a hU _ hb,
    SecondEntryForms.Ds2_congr_K a U'
      (fun x μ ν hx ↦ D1_congr_of_eqOnBondsIn a hU hA (μ := μ) (ν := ν) hx) hb]

/-- **The bound of the remainder for fields on the bonds of `D`** (Core `lem:current-expansion`(i),
`eq:current-remainder`): `norm_currentRemainder_le` at an interior bond of `D`, for a configuration
with values in `G^c` and a form with values in `𝔤^c` on the bonds of `D` only.  The other hypotheses
are those of that theorem; they read the bonds of `D` only. -/
theorem norm_currentRemainder_le_on [NeZero N] {a : ℂ} (hG : G.LieInput) (ha : a ≠ 0)
    (hU : ∀ b ∈ bondsIn D, U b.1 b.2 ∈ G.complexified) (hA : ∀ b ∈ bondsIn D, A b.1 b.2 ∈ G.lieC)
    {μ : Fin 4} {x : Site n} (hb : (μ, x) ∈ innerBondsIn D) {m₀ m₁ h : ℝ}
    (hm0 : 0 ≤ m₀) (hm1 : 0 ≤ m₁)
    (hh : h ≤ 1 / (48 * Real.sqrt N)) (hηm : ‖a‖ * m₀ ≤ 1 / (48 * Real.sqrt N))
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ h)
    (hAm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ‖A ν y‖ ≤ m₀ ∧ ‖A μ y‖ ≤ m₀ ∧ ‖A μ (y + unit n ν)‖ ≤ m₀ ∧ ‖A ν (y + unit n μ)‖ ≤ m₀)
    (hTr : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ∀ Z : Mat, ‖Ad (U ν y) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ y) Z‖ ≤ 2 * ‖Z‖)
    (hV : ∀ ν, ν ≠ μ → ∀ Z : Mat,
      ‖Ad (U.val ⟨x, ν, false⟩) Z‖ ≤ 2 * ‖Z‖)
    (hDm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ‖Dfw a U ν (A μ) y‖ ≤ m₁ ∧ ‖Dfw a U μ (A ν) y‖ ≤ m₁)
    (hDν : ∀ ν, ν ≠ μ → ‖Dfw a U ν (A ν) (x - unit n ν)‖ ≤ m₁) :
    ‖currentRemainder a hG U A μ x‖ ≤
      512 * N * ((m₀ + ‖a‖ * m₁) * (m₁ + ‖a‖⁻¹ ^ 2 * h) + m₀ ^ 3) := by
  classical
  -- the configuration and the form, continued by `1` and `0`
  set U' : Config N n := fun κ y ↦ if (κ, y) ∈ bondsIn D then U κ y else 1 with hU'
  set A' : Form1 N n := fun κ y ↦ if (κ, y) ∈ bondsIn D then A κ y else 0 with hA'
  have eU {κ : Fin 4} {y : Site n} (h : (κ, y) ∈ bondsIn D) : U' κ y = U κ y := by simp [hU', h]
  have eA {κ : Fin 4} {y : Site n} (h : (κ, y) ∈ bondsIn D) : A' κ y = A κ y := by simp [hA', h]
  have hUU : EqOnBondsIn D U U' := fun b hb ↦ (eU hb).symm
  have hst (ν : Fin 4) (hν : ν ≠ μ) (y : Site n)
      (hy : y ∈ ({x, x - unit n ν} : Finset (Site n))) :
      (ν, y) ∈ bondsIn D ∧ (μ, y) ∈ bondsIn D ∧ (μ, y + unit n ν) ∈ bondsIn D ∧
        (ν, y + unit n μ) ∈ bondsIn D := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ :=
      plaqCorners_subset_iff.1 (plaqCorners_subset_of_mem_innerBondsIn hb hν hy)
    exact ⟨mem_bondsIn.2 ⟨h₀, h₁⟩, mem_bondsIn.2 ⟨h₀, h₂⟩, mem_bondsIn.2 ⟨h₁, h₃⟩,
      mem_bondsIn.2 ⟨h₂, by rwa [add_right_comm]⟩⟩
  have hback (ν : Fin 4) (hν : ν ≠ μ) : (ν, x - unit n ν) ∈ bondsIn D :=
    (hst ν hν (x - unit n ν) (by simp)).1
  refine (congrArg norm (currentRemainder_congr_of_eqOnBondsIn a hG hUU
    (fun b hb ↦ (eA hb).symm : EqOnBondsIn D A A') hb)).trans_le
    (norm_currentRemainder_le a hG ha U' (fun κ y ↦ ?_) A' (fun κ y ↦ ?_) μ x hm0 hm1 hh hηm
      (fun ν hν y hy ↦ ?_) (fun ν hν y hy ↦ ?_) (fun ν hν y hy Z ↦ ?_) (fun ν hν Z ↦ ?_)
      (fun ν hν y hy ↦ ?_) fun ν hν ↦ ?_)
  · by_cases h : (κ, y) ∈ bondsIn D
    · rw [eU h]; exact hU _ h
    · simp only [hU', ite_eq_right h]; exact G.complexified.one_mem
  · by_cases h : (κ, y) ∈ bondsIn D
    · rw [eA h]; exact hA _ h
    · simp only [hA', ite_eq_right h]; exact (GaugeGroup.lieCSubmodule hG).zero_mem
  · rw [← plaq_congr_of_bondsIn hUU (plaqCorners_subset_of_mem_innerBondsIn hb hν hy)]
    exact hP ν hν y hy
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hst ν hν y hy
    rw [eA h₁, eA h₂, eA h₃, eA h₄]
    exact hAm ν hν y hy
  · obtain ⟨h₁, h₂, -, -⟩ := hst ν hν y hy
    rw [eU h₁, eU h₂]
    exact hTr ν hν y hy Z
  · have := hV ν hν Z
    simp only [Config.val] at this ⊢
    rwa [eU (hback ν hν)]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hst ν hν y hy
    simp only [Dfw, eU h₁, eU h₂, eA h₁, eA h₂, eA h₃, eA h₄]
    exact hDm ν hν y hy
  · have h₁ := (hst ν hν x (by simp)).1
    have h₂ := hDν ν hν
    simp only [Dfw, sub_add_cancel] at h₂ ⊢
    rwa [eU (hback ν hν), eA (hback ν hν), eA h₁]

end On

end CoreLean.WilsonLoop
