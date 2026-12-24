/-
The configurations which are small on a cube of the walks (BALABAN_CORE.tex, `def:walk-cubes`(iv)) and
`lem:cube-small-field`(i) on the whole cube, on the fine lattice of a sequence (`a₀ = 1`: the forms are `a₀A`, and
`a_j = L^j`).

* `tcube`: the sites of the cube `□̃ⁿ` with the centre `c` of a cube of `𝒟_j`, the side `(2 + 2n)Ma_j`;
* `SmallOn`: `𝐔 = e^{iA''}U` on the bonds of a set `Q`, `U^v = e^{iA}` there, `U`, `v` with values in `G`,
  `a_j‖A‖ ≤ α`, `a_j²‖∂A‖ ≤ α`, `a_j‖A''‖ ≤ α₁`, `a_j²‖∇_UA''‖ ≤ α₁` (`eq:cube-setting`, each term bounded
  separately, which the sum bound of the core implies);
* `fieldB`: `B = Ψ(Ad_vA'', A)` on the bonds of `Q` and `0` elsewhere;
* `small_field_B`: `𝐔 = (e^{iB})^{v⁻¹}` on the bonds of `Q`, `B` with values in `𝔤^c`, `a_j‖B‖ ≤ 9(α + α₁)`,
  `a_j²‖∂B‖ ≤ 18(α + α₁)` (`cube_small_field_i`, `exp_I_psi`, `norm_psi_le9`, `psi_mem`).
-/
module

public import CoreLean.WalkCubeSF
public import CoreLean.CubeSmallField

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox AverageHolo RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The cube `□̃ⁿ`**: the sites within the `ℓ^∞`-distance `(n + 1)Ma_j` of the centre `c`. -/
def tcube (S : SeqDom) (j : ℕ) (c : Tor (ellT S.L S.mT)) (n : ℕ) : Set (Site (SequenceAverages.N0 S)) :=
  {x | dist (S.ef x) c ≤ ((n : ℝ) + 1) * sM S j}

/-- **A configuration small on the bonds of `Q`** with the numbers `(α, α₁)` at the scale `j` (`def:walk-cubes`(iv)). -/
def SmallOn (G : GaugeGroup N) (S : SeqDom) (j : ℕ) (Q : Set (Site (SequenceAverages.N0 S)))
    (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ) : Prop :=
  ∃ (U0 : Config N (SequenceAverages.N0 S)) (A'' A : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    (v : Site (SequenceAverages.N0 S) → GLN),
    (∀ x, v x ∈ G.carrier) ∧ (∀ μ x, A μ x ∈ G.lie) ∧ (∀ μ x, A'' μ x ∈ G.lieC) ∧
    (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = expU (Complex.I • A'' μ x) * U0 μ x) ∧
    (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U0.gauge v μ x = expU (Complex.I • A μ x)) ∧
    (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q →
      (S.L : ℝ) ^ j * ‖A μ x‖ ≤ α ∧ (S.L : ℝ) ^ j * ‖A'' μ x‖ ≤ α₁) ∧
    (∀ μ ν x, x ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
      ((S.L : ℝ) ^ j) ^ 2 * ‖A ν (x + unit _ μ) - A ν x‖ ≤ α ∧
      ((S.L : ℝ) ^ j) ^ 2 * ‖Ad (U0 μ x) (A'' ν (x + unit _ μ)) - A'' ν x‖ ≤ α₁)

open Classical in
/-- **The field `B = Ψ(Ad_vA'', A)`** on the bonds of `Q`, `0` on the other bonds. -/
def fieldB {S : SeqDom} (Q : Set (Site (SequenceAverages.N0 S))) (A'' A : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    (v : Site (SequenceAverages.N0 S) → GLN) : Fin 4 → Site (SequenceAverages.N0 S) → Mat :=
  fun μ x => if x ∈ Q ∧ x + unit _ μ ∈ Q then psi (Ad (v x) (A'' μ x)) (A μ x) else 0

lemma fieldB_of_mem {S : SeqDom} {Q : Set (Site (SequenceAverages.N0 S))} {A'' A : Fin 4 → Site (SequenceAverages.N0 S) → Mat}
    {v : Site (SequenceAverages.N0 S) → GLN} {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ Q)
    (hx' : x + unit _ μ ∈ Q) : fieldB Q A'' A v μ x = psi (Ad (v x) (A'' μ x)) (A μ x) := by
  classical
  simp only [fieldB]; exact if_pos ⟨hx, hx'⟩

/-- **`lem:cube-small-field`(i)** on the bonds of `Q`. -/
theorem small_field_B [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) {S : SeqDom} {j : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ} (hα : 0 ≤ α)
    (hα₁ : 0 ≤ α₁) (hsum : α + α₁ ≤ 1 / 32) (hS : SmallOn G S j Q U α α₁) :
    ∃ (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN),
      (∀ x, u x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = (cfgX B).gauge u μ x) ∧
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (S.L : ℝ) ^ j * ‖B μ x‖ ≤ 9 * (α + α₁)) ∧
      (∀ μ ν x, x ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        ((S.L : ℝ) ^ j) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ 18 * (α + α₁)) := by
  classical
  obtain ⟨U0, A'', A, v, hvG, hA, hA'', hUe, hgauge, hval, hdiff⟩ := hS
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ j :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega))
  have hLpos : (0 : ℝ) < (S.L : ℝ) ^ j := lt_of_lt_of_le one_pos hL1
  have hvU : ∀ x, ((v x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (hvG x)
  have iso : ∀ x (X : Mat), ‖Ad (v x) X‖ = ‖X‖ := fun x X => SupportCont.opNorm_Ad_unitary (hvU x) X
  -- the norms on a bond of `Q`
  have hsmallA : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → ‖A μ x‖ ≤ α := fun μ x hx hx' => by
    have h := (hval μ x hx hx').1
    nlinarith [norm_nonneg (A μ x)]
  have hsmallA'' : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → ‖A'' μ x‖ ≤ α₁ := fun μ x hx hx' => by
    have h := (hval μ x hx hx').2
    nlinarith [norm_nonneg (A'' μ x)]
  refine ⟨fieldB Q A'' A v, fun x => (v x)⁻¹, fun x => G.carrier.inv_mem (hvG x), ?_, ?_, ?_, ?_⟩
  · intro μ x
    by_cases h : x ∈ Q ∧ x + unit _ μ ∈ Q
    · rw [fieldB_of_mem h.1 h.2]
      refine psi_mem hG (Ad_mem_lieC_of_mem G (hvG x) (hA'' μ x)) (CoreLean.GaugeGroup.lie_subset_lieC (hA μ x)) ?_
      rw [iso]
      have := hsmallA μ x h.1 h.2; have := hsmallA'' μ x h.1 h.2
      linarith
    · simp only [fieldB, if_neg h]
      exact (G.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)
  · intro μ x hx hx'
    have h1 := hsmallA μ x hx hx'
    have h2 := hsmallA'' μ x hx hx'
    have hexp : NormedSpace.exp (Complex.I • psi (Ad (v x) (A'' μ x)) (A μ x)) =
        NormedSpace.exp (Complex.I • Ad (v x) (A'' μ x)) * NormedSpace.exp (Complex.I • A μ x) :=
      exp_I_psi (by rw [iso]; linarith [Real.log_two_gt_d9])
    have hg := hgauge μ x hx hx'
    have hu := hUe μ x hx hx'
    show U μ x = (v x)⁻¹ * cfgX (fieldB Q A'' A v) μ x * ((v (x + unit _ μ))⁻¹)⁻¹
    ext1
    simp only [cfgX, fieldB_of_mem hx hx', Units.val_mul, expU_val, inv_inv]
    rw [hexp]
    have hAd : NormedSpace.exp (Complex.I • Ad (v x) (A'' μ x)) =
        (v x : Mat) * NormedSpace.exp (Complex.I • A'' μ x) * ((v x)⁻¹ : GLN) := by
      rw [← expU_val, ← Ad_smul, ← expU_conj, Units.val_mul, Units.val_mul, expU_val]
    have hgv : NormedSpace.exp (Complex.I • A μ x) =
        (v x : Mat) * (U0 μ x : Mat) * ((v (x + unit _ μ))⁻¹ : GLN) := by
      rw [← expU_val, ← hg]; rfl
    rw [hAd, hgv, hu, Units.val_mul, expU_val]
    simp only [← mul_assoc]
    rw [show ((v x)⁻¹ : GLN).val * (v x : Mat) = 1 from by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]]
    simp only [one_mul, mul_assoc]
    rw [show ((v x)⁻¹ : GLN).val * ((v x : Mat) * ((U0 μ x : Mat) * ((((v (x + unit _ μ))⁻¹ : GLN) : Mat) *
        (v (x + unit _ μ) : Mat)))) = (U0 μ x : Mat) by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one]]
  · intro μ x hx hx'
    rw [fieldB_of_mem hx hx']
    have h1 := (hval μ x hx hx').1
    have h2 := (hval μ x hx hx').2
    have hX' : ‖Ad (v x) (A'' μ x)‖ ≤ 1 / 32 := by rw [iso]; have := hsmallA'' μ x hx hx'; linarith
    have hY' : ‖A μ x‖ ≤ 1 / 32 := by have := hsmallA μ x hx hx'; linarith
    have hp := CubeSmallField.norm_psi_le9 hX' hY'
    rw [iso] at hp
    calc (S.L : ℝ) ^ j * ‖psi (Ad (v x) (A'' μ x)) (A μ x)‖ ≤ (S.L : ℝ) ^ j * (9 * ‖A'' μ x‖ + ‖A μ x‖) :=
          mul_le_mul_of_nonneg_left hp hLpos.le
      _ = 9 * ((S.L : ℝ) ^ j * ‖A'' μ x‖) + (S.L : ℝ) ^ j * ‖A μ x‖ := by ring
      _ ≤ 9 * (α + α₁) := by linarith
  · intro μ ν x hx hxν hxμ hxμν
    obtain ⟨hdA, hdA''⟩ := hdiff μ ν x hx hxν hxμ hxμν
    have hgμ := hgauge μ x hx hxμ
    have hU' : v x * U0 μ x * (v (x + unit _ μ))⁻¹ = expU (Complex.I • (((1 : ℝ) : ℂ) • A μ x)) := by
      rw [Complex.ofReal_one, one_smul]; exact hgμ
    have h := CubeSmallField.cube_small_field_i 1 ((S.L : ℝ) ^ j) α α₁ one_pos hL1 hα hα₁ hsum (v x)
      (v (x + unit _ μ)) (U0 μ x) (hvU x) (hvU _) (A μ x) (A'' ν x) (A'' ν (x + unit _ μ)) (A ν x)
      (A ν (x + unit _ μ)) (fieldB Q A'' A v ν x) (fieldB Q A'' A v ν (x + unit _ μ)) hU'
      (by rw [fieldB_of_mem hx hxν]; simp)
      (by rw [fieldB_of_mem hxμ hxμν]; simp)
      (hval ν x hx hxν).2 (hval ν _ hxμ hxμν).2 (hval ν x hx hxν).1 (hval ν _ hxμ hxμν).1 (hval μ x hx hxμ).1
      (by simpa using hdA'') (by simpa using hdA)
    simpa using h.2.2

end WalkLocal
end CoreLean

end
