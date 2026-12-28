module

public import CoreLean.AA3b
public import CoreLean.SA2i

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA3c: the bounds of the representation

The four bounds which `smallWith_of_lift'` takes, each as a lemma: the gauge form `A` of the cover box from
`CoverGaugeBounds` in the unit `a_j = L^ja₀` (`coverA_value`, `coverA_diff`), and the form `B = a₀A'` at a site with
`a_j ≤ La(x)` from `a(x)‖A'(x)‖ + a(x)²‖∇A'(x)‖ ≤ n'` (`formB_value`, `formB_combined`). The components of the gradient are
bounded at the plaquettes inside the set only (`FormBoundOn`).
* `coverA_value`, `coverA_diff`, `FormBoundOn`, `formB_value`, `formB_combined`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

theorem coverA_value {P : Set CoverSite} {η a K L : ℝ} {j : ℕ} {A : Fin 4 → CoverSite → Mat} (hη : 0 < η)
    (ha : a = L ^ j * η) (hKb : CoverGaugeBounds P η a K A) (μ : Fin 4) {z : CoverSite} (hz : z ∈ P) :
    L ^ j * ‖(η : ℂ) • A μ z‖ ≤ K := by
  obtain ⟨h1, -, -, -⟩ := hKb μ z hz
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
  calc L ^ j * (η * ‖A μ z‖) = a * ‖A μ z‖ := by rw [ha]; ring
    _ ≤ K := h1

theorem coverA_diff {P : Set CoverSite} {η a K L : ℝ} {j : ℕ} {A : Fin 4 → CoverSite → Mat} (hη : 0 < η)
    (ha : a = L ^ j * η) (hKb : CoverGaugeBounds P η a K A) (μ ν : Fin 4) {z : CoverSite} (hz : z ∈ P) :
    (L ^ j) ^ 2 * ‖(η : ℂ) • A ν (z + coverUnit μ) - (η : ℂ) • A ν z‖ ≤ K := by
  obtain ⟨-, h2, -, -⟩ := hKb ν z hz
  have h := h2 μ
  rw [cover_Dfw, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη.le] at h
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
  have e : (L ^ j) ^ 2 * (η * ‖A ν (z + coverUnit μ) - A ν z‖) =
      a ^ 2 * (η⁻¹ * ‖A ν (z + coverUnit μ) - A ν z‖) := by
    rw [ha]; field_simp
  rw [e]; exact h

/-- **The bound `a(x)‖A'(x)‖ + a(x)²‖∇_UA'(x)‖ ≤ n'` of a form on a set `X` of sites**, with the components `(∇_UA')_{μν}(x)` of the gradient at the
plaquettes `p_{μν}(x)` of `X` only. -/
def FormBoundOn (S : SeqDom) (X : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S))
    (n' : ℝ) : Prop :=
  ∀ x ∈ X, vectorBlockSpacing S x * ‖fun μ => A' μ x‖ ≤ n' ∧ ∀ μ ν, PlaqIn X μ ν x →
    vectorBlockSpacing S x * ‖fun μ => A' μ x‖ + vectorBlockSpacing S x ^ 2 * ‖Transports.gradU (PairConcrete.aC S) U A' (μ, ν) x‖ ≤ n'

/-- The bound with all components of the gradient. -/
theorem FormBoundOn.of_norm {S : SeqDom} {X : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {A' : Form1 N (SequenceAverages.N0 S)} {n' : ℝ}
    (h : ∀ x ∈ X, vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ ≤ n') : FormBoundOn S X U A' n' :=
  fun x hx => ⟨(le_add_of_nonneg_right (by positivity)).trans (h x hx), fun μ ν _ => (add_le_add_right (mul_le_mul_of_nonneg_left
    (norm_le_pi_norm (fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x) (μ, ν)) (sq_nonneg _)) _).trans (h x hx)⟩

theorem FormBoundOn.mono {S : SeqDom} {X X' : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {A' : Form1 N (SequenceAverages.N0 S)} {n' m' : ℝ} (h : FormBoundOn S X U A' n') (hX : X' ⊆ X) (hn : n' ≤ m') : FormBoundOn S X' U A' m' :=
  fun x hx => ⟨(h x (hX hx)).1.trans hn, fun μ ν hP => ((h x (hX hx)).2 μ ν ⟨hX hP.1, hX hP.2.1, hX hP.2.2.1, hX hP.2.2.2⟩).trans hn⟩

theorem formB_value (S : SeqDom) (A' : Form1 N (SequenceAverages.N0 S))
    {j : ℕ} {n' : ℝ} (hn'0 : 0 ≤ n') {x : Site (SequenceAverages.N0 S)}
    (hsite : (S.L : ℝ) ^ j * SequenceAverages.a0 S ≤ (S.L : ℝ) * vectorBlockSpacing S x)
    (hn' : vectorBlockSpacing S x * ‖fun μ => A' μ x‖ ≤ n') (μ : Fin 4) :
    (S.L : ℝ) ^ j * ‖(PairConcrete.aC S • A') μ x‖ ≤ (S.L : ℝ) ^ 2 * n' := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hv := vectorBlockSpacing_pos S x
  have hA1 : ‖A' μ x‖ ≤ ‖fun μ => A' μ x‖ := norm_le_pi_norm (fun μ => A' μ x) μ
  have h2 : vectorBlockSpacing S x * ‖A' μ x‖ ≤ n' := (mul_le_mul_of_nonneg_left hA1 hv.le).trans hn'
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_aC]
  calc (S.L : ℝ) ^ j * (SequenceAverages.a0 S * ‖A' μ x‖) =
        ((S.L : ℝ) ^ j * SequenceAverages.a0 S) * ‖A' μ x‖ := by ring
    _ ≤ ((S.L : ℝ) * vectorBlockSpacing S x) * ‖A' μ x‖ := mul_le_mul_of_nonneg_right hsite (norm_nonneg _)
    _ = (S.L : ℝ) * (vectorBlockSpacing S x * ‖A' μ x‖) := by ring
    _ ≤ (S.L : ℝ) * n' := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ (S.L : ℝ) ^ 2 * n' := mul_le_mul_of_nonneg_right (by nlinarith) hn'0

theorem formB_combined (S : SeqDom) (A' : Form1 N (SequenceAverages.N0 S)) (U : Config N (SequenceAverages.N0 S))
    {j : ℕ} {n' : ℝ} {x : Site (SequenceAverages.N0 S)}
    (hsite : (S.L : ℝ) ^ j * SequenceAverages.a0 S ≤ (S.L : ℝ) * vectorBlockSpacing S x)
    (μ μ' ν : Fin 4)
    (hn' : vectorBlockSpacing S x * ‖fun μ => A' μ x‖ + vectorBlockSpacing S x ^ 2 * ‖Transports.gradU (PairConcrete.aC S) U A' (μ', ν) x‖ ≤ n') :
    (S.L : ℝ) ^ j * ‖(PairConcrete.aC S • A') μ x‖ + ((S.L : ℝ) ^ j) ^ 2 *
      ‖Ad (U μ' x) ((PairConcrete.aC S • A') ν (x + unit _ μ')) - (PairConcrete.aC S • A') ν x‖ ≤
      (S.L : ℝ) ^ 2 * n' := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hη := SequenceAverages.a0_pos S
  have hv := vectorBlockSpacing_pos S x
  have hA1 : ‖A' μ x‖ ≤ ‖fun μ => A' μ x‖ := norm_le_pi_norm (fun μ => A' μ x) μ
  have e1 : Ad (U μ' x) ((PairConcrete.aC S • A') ν (x + unit _ μ')) - (PairConcrete.aC S • A') ν x =
      PairConcrete.aC S • (PairConcrete.aC S • Transports.gradU (PairConcrete.aC S) U A' (μ', ν) x) := by
    simp only [Pi.smul_apply, Transports.gradU, Dfw, Ad_smul, ← smul_sub, smul_smul]
    rw [mul_inv_cancel₀ (by simpa [PairConcrete.aC] using hη.ne'), mul_one]
  rw [e1, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_aC]
  have hs0 : 0 ≤ (S.L : ℝ) ^ j * SequenceAverages.a0 S := by positivity
  have hs2 : ((S.L : ℝ) ^ j * SequenceAverages.a0 S) ^ 2 ≤ (S.L : ℝ) ^ 2 * vectorBlockSpacing S x ^ 2 := by
    have := pow_le_pow_left₀ hs0 hsite 2; nlinarith
  have hLL : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
  have t1 : ((S.L : ℝ) ^ j * SequenceAverages.a0 S) * ‖A' μ x‖ ≤
      (S.L : ℝ) ^ 2 * (vectorBlockSpacing S x * ‖fun μ => A' μ x‖) := by
    calc ((S.L : ℝ) ^ j * SequenceAverages.a0 S) * ‖A' μ x‖ ≤
          ((S.L : ℝ) * vectorBlockSpacing S x) * ‖fun μ => A' μ x‖ :=
        mul_le_mul hsite hA1 (norm_nonneg _) (by positivity)
      _ ≤ (S.L : ℝ) ^ 2 * (vectorBlockSpacing S x * ‖fun μ => A' μ x‖) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hLL (by positivity)
  have t2 : ((S.L : ℝ) ^ j * SequenceAverages.a0 S) ^ 2 * ‖Transports.gradU (PairConcrete.aC S) U A' (μ', ν) x‖ ≤
      (S.L : ℝ) ^ 2 * (vectorBlockSpacing S x ^ 2 * ‖Transports.gradU (PairConcrete.aC S) U A' (μ', ν) x‖) := by
    calc ((S.L : ℝ) ^ j * SequenceAverages.a0 S) ^ 2 * ‖Transports.gradU (PairConcrete.aC S) U A' (μ', ν) x‖ ≤
          ((S.L : ℝ) ^ 2 * vectorBlockSpacing S x ^ 2) * ‖Transports.gradU (PairConcrete.aC S) U A' (μ', ν) x‖ :=
        mul_le_mul_of_nonneg_right hs2 (norm_nonneg _)
      _ = _ := by ring
  calc (S.L : ℝ) ^ j * (SequenceAverages.a0 S * ‖A' μ x‖) + ((S.L : ℝ) ^ j) ^ 2 *
        (SequenceAverages.a0 S * (SequenceAverages.a0 S * ‖Transports.gradU (PairConcrete.aC S) U A' (μ', ν) x‖))
        = ((S.L : ℝ) ^ j * SequenceAverages.a0 S) * ‖A' μ x‖ +
          ((S.L : ℝ) ^ j * SequenceAverages.a0 S) ^ 2 * ‖Transports.gradU (PairConcrete.aC S) U A' (μ', ν) x‖ := by
        ring
    _ ≤ (S.L : ℝ) ^ 2 * (vectorBlockSpacing S x * ‖fun μ => A' μ x‖) + (S.L : ℝ) ^ 2 *
          (vectorBlockSpacing S x ^ 2 * ‖Transports.gradU (PairConcrete.aC S) U A' (μ', ν) x‖) := add_le_add t1 t2
    _ = (S.L : ℝ) ^ 2 * (vectorBlockSpacing S x * ‖fun μ => A' μ x‖ + vectorBlockSpacing S x ^ 2 *
          ‖Transports.gradU (PairConcrete.aC S) U A' (μ', ν) x‖) := by ring
    _ ≤ (S.L : ℝ) ^ 2 * n' := mul_le_mul_of_nonneg_left hn' (by positivity)

end WalkFamilies
end CoreLean

end
