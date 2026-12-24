module

public import CoreLean.NearDataHolder

@[expose] public section

/-! # `lem:near-data-differences`: the bounds of a form at points

Proof of `lem:near-data-differences`, "Translations": the differences of `A` between parallel bonds are `a₀` times
components of `∇_{id}A`, and the differences of these between the points `x` and `x + e` are bounded by the Hölder
quotient.

For a `1`-form `A` and a set `X` of the torus (`sup1On`, `supGradOn`, `holderGradOn` with the trivial transports):
* `norm_le_sup1On`: `‖A_ρ(y)‖ ⩽ ‖A‖_{∞,X}` at a bond of `X`;
* `step_eq_grad`: `A_ρ(y + e_μ) − A_ρ(y) = a₀(∇A)_{μρ}(y)`;
* `step_le_supGrad`: `‖A_ρ(y + e_μ) − A_ρ(y)‖ ⩽ a₀‖∇A‖_{∞,X}` if the plaquette `(μ, ρ)` at `y` lies in `X`;
* `step_diff_le_holder`: `‖(A_ρ(y' + e_μ) − A_ρ(y')) − (A_ρ(y + e_μ) − A_ρ(y))‖ ⩽ a₀H(|y − y'|₁/a_j)^β` if the box of the
  pair lies in `X`, `|y − y'|₁ ⩽ a_j` and `‖∇A‖^{(j)}_{β,X} ⩽ H` (`holderGrad_pair_le`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages PairConcrete SequenceOperators LatticePaths

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem norm_le_sup1On (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} (A : Form1 N (SequenceAverages.N0 S))
    {ρ : Fin 4} {y : Site (SequenceAverages.N0 S)} (hy : y ∈ bondsOf (fineSet S X) ρ) :
    ‖A ρ y‖ ≤ sup1On S X A :=
  le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
    (f := fun q => ‖A q.1 q.2‖) (a := (ρ, y)) hy

theorem step_eq_grad (S : SeqDom) (A : Form1 N (SequenceAverages.N0 S)) (μ ρ : Fin 4)
    (y : Site (SequenceAverages.N0 S)) :
    A ρ (y + unit _ μ) - A ρ y = aC S • Transports.gradU (aC S) (fun _ _ => 1) A (μ, ρ) y := by
  have ha : aC S ≠ 0 := by
    show ((a0 S : ℝ) : ℂ) ≠ 0
    exact_mod_cast (a0_pos S).ne'
  show A ρ (y + unit _ μ) - A ρ y = aC S • ((aC S)⁻¹ • (Ad (1 : Matˣ) (A ρ (y + unit _ μ)) - A ρ y))
  rw [Ad_one, smul_smul, mul_inv_cancel₀ ha, one_smul]

theorem norm_aC_smul (S : SeqDom) (M : Mat) : ‖aC S • M‖ = a0 S * ‖M‖ := by
  rw [norm_smul]
  show ‖((a0 S : ℝ) : ℂ)‖ * ‖M‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]

theorem step_le_supGrad (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} (A : Form1 N (SequenceAverages.N0 S))
    {μ ρ : Fin 4} {y : Site (SequenceAverages.N0 S)} (hy : PlaqIn (fineSet S X) μ ρ y) :
    ‖A ρ (y + unit _ μ) - A ρ y‖ ≤ a0 S * supGradOn S X (fun _ _ => 1) A := by
  rw [step_eq_grad, norm_aC_smul]
  exact mul_le_mul_of_nonneg_left
    (le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) (fun _ _ => 1) A (q.1, q.2.1) q.2.2‖) (a := (μ, ρ, y)) hy)
    (a0_pos S).le

theorem step_diff_le_holder [NeZero N] (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {β H : ℝ} (hH0 : 0 ≤ H)
    (A : Form1 N (SequenceAverages.N0 S)) (hH : holderGradOn S X j (fun _ _ => 1) β A ≤ H) (μ ρ : Fin 4)
    (y y' : Site (SequenceAverages.N0 S))
    (hP : pairBox S (squareOffsets μ ρ) (squareOffsets_nonempty _ _) y y' ⊆ X) (hd : Blocks.d1 y y' ≤ S.L ^ j) :
    ‖(A ρ (y' + unit _ μ) - A ρ y') - (A ρ (y + unit _ μ) - A ρ y)‖ ≤
      a0 S * (H * ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ j) ^ β) := by
  rw [step_eq_grad, step_eq_grad, ← smul_sub, norm_aC_smul]
  exact mul_le_mul_of_nonneg_left (holderGrad_pair_le S hH0 A hH (μ, ρ) y y' hP hd) (a0_pos S).le

end RetainedSmallField
end CoreLean

end
