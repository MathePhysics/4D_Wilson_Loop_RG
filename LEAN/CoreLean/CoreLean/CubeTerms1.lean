module

public import CoreLean.NearDataGeom
public import CoreLean.CubeField2
public import CoreLean.CubeField6
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # `lem:cube-terms`: the three fields

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`: "For complex `t` with `|t| ⩽ 1` let `𝐀_t ≔ Ad_Θ(tζ̃_□𝓗)`,
`𝐀'_t ≔ Ad_Θ(t𝓗)`, `δ𝐀 ≔ Ad_Θ(ζ_□𝓗)`, the first and the third on the bonds of `□₀`, as in Lemma `lem:cube-field`, and the
second on the bonds of `□^{∼4}`", and from its proof: "the maps `Ad_{Θ(x)}^{±1}` change the operator norm by a factor of
at most `3`, so that `a_n‖𝐀'_t‖_∞` and `a_n‖δ𝐀‖_∞` are at most `3η`".

Here `𝐀'_1 = cubeAp` (`Ad_Θ𝓗` on the bonds of `□^{∼4}`, `0` at the other bonds), `δ𝐀 = cubeFieldA Θ ζ_□ 𝓗`,
`𝐀_1 = cubeFieldA Θ ζ̃_□ 𝓗`. For `Θ` with values in `G^c` and `‖Ad_{Θ(x)}Z‖ ⩽ 3‖Z‖` at the sites of `□₀`, and `𝓗` with
values in `𝔤^c` and `a_n‖𝓗‖_{∞,□^{∼4}} ⩽ η`: the three fields have their values in `𝔤^c`, and in the unit `a_j`,
`j ⩽ n`, their bonds of `□^{∼4}` (for `𝐀'`) and of `□₀` (for the other two) are bounded by `3(a_j/a_n)η`
(`cube_fields`); the cut-offs vanish outside `□^{∼4}` (`CubeZetaHyp.deep`, `outerZeta_deep`).

The function `ζ_□` is any function with the properties which the lemma uses (`CubeZetaHyp`): values in `[0, 1]`, the
ball of the radius `2a_n` about a site where it does not vanish in `□^{∼4}`, the support in that of the function of
the cube of the step, and the bounds `ZetaBounds` at the scale
`n` on `□₀` with a number `c`; the function of the cube of the step has them (`stepZeta_cubeZetaHyp`), and so has the
function of a cube of `𝒢_{n+1}` of the partition of the sequence (`prop:localised-action`).
* `cubeAp`, `CubeZetaHyp`, `stepZeta_cubeZetaHyp`, `cube_fields`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

open Classical in
/-- **`𝐀'_1 = Ad_Θ𝓗`** on the bonds of `□^{∼4}` (`0` at the other bonds). -/
def cubeAp (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => if x ∈ bondsOf (fineSet S (cube4 S n k)) μ then Ad (Θ x) (H μ x) else 0

/-- **The properties of the function `ζ_□` of a cube at scale `n`** which `lem:cube-terms` uses. -/
structure CubeZetaHyp (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (c : ℝ) (ζ : Site (SequenceAverages.N0 S) → ℝ) :
    Prop where
  range : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1
  deep : ∀ x, ζ x ≠ 0 → ∀ p, dist p (S.ef x) ≤ 2 * sp S.L S.k n → p ∈ cube4 S n k
  /-- `ζ` vanishes where the function of the cube of the step does -/
  supp : ∀ x, ζ x ≠ 0 → stepZeta S n k x ≠ 0
  bounds : ZetaBounds S (cube0 S n k) n c ζ

variable {S}

/-- **The function of the cube of the step has the properties**, with the number of `stepZeta_bounds`. -/
theorem stepZeta_cubeZetaHyp : ∃ cζ : ℝ, 0 < cζ ∧ ∀ (S : SeqDom) {n : ℕ}, n ≤ S.k → 6 ≤ S.L ^ S.mM →
    ∀ (k : Fin 4 → Fin (stepQ S n)), CubeZetaHyp S n k cζ (stepZeta S n k) := by
  obtain ⟨cζ, hcζ, hB⟩ := stepZeta_bounds
  exact ⟨cζ, hcζ, fun S n hn hM k => ⟨fun x => ⟨stepZeta_nonneg S n k x, stepZeta_le_one S n k x⟩,
    fun x hz p hp => stepZeta_deep S hn k hz p hp, fun _ hz => hz, hB S hn hM k _⟩⟩

/-- **The three fields** (see the module documentation). -/
theorem cube_fields (hG : G.LieInput) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    {cζ : ℝ} {ζ : Site (SequenceAverages.N0 S) → ℝ} (hζ : CubeZetaHyp S n k cζ ζ)
    {Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hΘC : ∀ x ∈ fineSet S (cube0 S n k), Θ x ∈ G.complexified)
    (hΘK : ∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖)
    {H : Form1 N (SequenceAverages.N0 S)} (hHl : ∀ μ x, H μ x ∈ G.lieC) {η : ℝ}
    (hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η) (hM6 : 6 ≤ S.L ^ S.mM) {j : ℕ} (_hjn : j ≤ n) :
    (∀ μ x, cubeAp S n k Θ H μ x ∈ G.lieC) ∧
    (∀ μ x, cubeFieldA S Θ ζ H μ x ∈ G.lieC) ∧
    (∀ μ x, cubeFieldA S Θ (outerZeta S n k) H μ x ∈ G.lieC) ∧
    (∀ μ x, sp S.L S.k j * ‖cubeAp S n k Θ H μ x‖ ≤ 3 * (sp S.L S.k j / sp S.L S.k n) * η) ∧
    (∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ →
      sp S.L S.k j * ‖cubeFieldA S Θ ζ H μ x‖ ≤ 3 * (sp S.L S.k j / sp S.L S.k n) * η) ∧
    (∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ →
      sp S.L S.k j * ‖cubeFieldA S Θ (outerZeta S n k) H μ x‖ ≤ 3 * (sp S.L S.k j / sp S.L S.k n) * η) := by
  classical
  have hsub := cube4_sub_cube0 S hnk k
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hS1 : 0 ≤ sup1On S (cube4 S n k) H := supOn_nonneg fun _ => norm_nonneg _
  have hη : 0 ≤ η := (mul_nonneg hspn.le hS1).trans hHs
  have hzero : Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) (0 : Mat) = 0 := by simp [Ad]
  have hAd0 : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Mat) = 0 := fun W => by simp [Ad]
  -- `a_j‖𝓗(b)‖ ⩽ (a_j/a_n)η` at the bonds of `□^{∼4}`
  have hHb : ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ →
      sp S.L S.k j * ‖H μ x‖ ≤ sp S.L S.k j / sp S.L S.k n * η := fun μ x hx => by
    have h1 : ‖H μ x‖ ≤ sup1On S (cube4 S n k) H :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
        (f := fun q => ‖H q.1 q.2‖) (a := (μ, x)) hx
    have h2 : sp S.L S.k n * ‖H μ x‖ ≤ η := (mul_le_mul_of_nonneg_left h1 hspn.le).trans hHs
    rw [div_mul_eq_mul_div, le_div_iff₀ hspn]
    nlinarith only [h2, hspj]
  -- a cut-off field
  have hcut : ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ), (∀ x, ζ x ≠ 0 → S.ef x ∈ cube4 S n k) →
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) →
      (∀ μ x, cubeFieldA S Θ ζ H μ x ∈ G.lieC) ∧
      ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ →
        sp S.L S.k j * ‖cubeFieldA S Θ ζ H μ x‖ ≤ 3 * (sp S.L S.k j / sp S.L S.k n) * η := fun ζ hζ hζ1 => by
    refine ⟨fun μ x => ?_, fun μ x hx => ?_⟩
    · by_cases hz : ζ x = 0
      · show Ad (Θ x) (zetaField S ζ H μ x) ∈ G.lieC
        simp only [zetaField, hz, Complex.ofReal_zero, zero_smul, hAd0]
        exact (G.lieCSubmodule hG).zero_mem
      · exact GaugeGroup.Ad_mem_lieC hG (hΘC x (hsub (hζ x hz)))
          ((G.lieCSubmodule hG).smul_mem _ (hHl μ x))
    · have h1 := hΘK x (hsub hx.1) (zetaField S ζ H μ x)
      have h2 : ‖zetaField S ζ H μ x‖ ≤ ‖H μ x‖ := by
        show ‖((ζ x : ℝ) : ℂ) • H μ x‖ ≤ _
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hζ1 x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hζ1 x).2
      have h3 := hHb μ x hx
      show sp S.L S.k j * ‖Ad (Θ x) (zetaField S ζ H μ x)‖ ≤ _
      nlinarith only [h1, h2, h3, hspj]
  have hstep : ∀ x, ζ x ≠ 0 → S.ef x ∈ cube4 S n k := fun x hz =>
    hζ.deep x hz (S.ef x) (by rw [dist_self]; positivity)
  have houter : ∀ x, outerZeta S n k x ≠ 0 → S.ef x ∈ cube4 S n k := fun x hz =>
    outerZeta_deep S hnk hM6 k hz (S.ef x) (by rw [dist_self]; positivity)
  obtain ⟨hs1, hs2⟩ := hcut ζ hstep hζ.range
  obtain ⟨ho1, ho2⟩ := hcut (outerZeta S n k) houter fun x =>
    ⟨Finset.prod_nonneg fun _ _ => zeta0_nonneg _, Finset.prod_le_one₀ (fun _ _ => zeta0_nonneg _)
      fun _ _ => zeta0_le_one _⟩
  refine ⟨fun μ x => ?_, hs1, ho1, fun μ x => ?_, hs2, ho2⟩
  · unfold cubeAp
    split_ifs with hx
    · exact GaugeGroup.Ad_mem_lieC hG (hΘC x (hsub hx.1)) (hHl μ x)
    · exact (G.lieCSubmodule hG).zero_mem
  · unfold cubeAp
    split_ifs with hx
    · have h1 := hΘK x (hsub hx.1) (H μ x)
      have h3 := hHb μ x hx
      nlinarith only [h1, h3, hspj]
    · rw [norm_zero, mul_zero]; positivity

end RetainedSmallField
end CoreLean

end
