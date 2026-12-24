module

public import CoreLean.CubeTerms5

@[expose] public section

/-! # `lem:cube-terms`(i): the fields are holomorphic in `𝓗` and `A'`

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`: "the fields are linear in `𝓗` and holomorphic in `A'`, as
`Θ` is (Lemma `lem:covariant-gauge`(i))."

For a family `Θ(A')` of gauge transformations whose matrices are complex differentiable in `A'` at `A'₀`, and a
family `𝔥(A')` of `1`-forms complex differentiable at `A'₀`, the map
`(𝓗, A') ↦ (𝔥(A'), Ad_{Θ(A')}𝓗 on □^{∼4}, Ad_{Θ(A')}(ζ𝓗))` is complex differentiable at `(𝓗₀, A'₀)`
(`cube_fields_differentiableAt`): `Ad_W Z = WZW⁻¹`, and `W ↦ W⁻¹` is the inverse of the ring, differentiable at the
units. Composed with `cube_box_holo`, `cube_box_holo_action` this is the holomorphy of `𝖼^Z_𝖥` in `𝓗` and `A'`.
* `differentiableAt_Ad`, `cube_fields_differentiableAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Ad_{W(p)}Z(p)` is differentiable** where the matrix of `W` and `Z` are. -/
theorem differentiableAt_Ad {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (W : D → (Matrix (Fin N) (Fin N) ℂ)ˣ) (Z : D → Mat) (p : D)
    (hW : DifferentiableAt ℂ (fun q => ((W q : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) p)
    (hZ : DifferentiableAt ℂ Z p) : DifferentiableAt ℂ (fun q => Ad (W q) (Z q)) p := by
  have hinv : DifferentiableAt ℂ (fun q => (((W q)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) p := by
    have e : (fun q => (((W q)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) =
        fun q => Ring.inverse ((W q : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) := by
      funext q; rw [Ring.inverse_unit]
    rw [e]
    exact (differentiableAt_inverse (𝕜 := ℂ) (W p).isUnit).comp p hW
  exact (hW.mul hZ).mul hinv

/-- **The three fields are holomorphic in `(𝓗, A')`** (see the module documentation). -/
theorem cube_fields_differentiableAt (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Θf : V → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hf : V → Form1 N (SequenceAverages.N0 S))
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (H₀ : Form1 N (SequenceAverages.N0 S)) (A'₀ : V)
    (hΘ : ∀ x, DifferentiableAt ℂ (fun A' => ((Θf A' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) A'₀)
    (hh : ∀ μ y, DifferentiableAt ℂ (fun A' => hf A' μ y) A'₀) :
    DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × V =>
      (hf p.2, cubeAp S n k (Θf p.2) p.1, cubeFieldA S (Θf p.2) ζ p.1)) (H₀, A'₀) := by
  classical
  have hΘ' : ∀ x, DifferentiableAt ℂ
      (fun p : Form1 N (SequenceAverages.N0 S) × V => ((Θf p.2 x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) (H₀, A'₀) :=
    fun x => DifferentiableAt.comp (g := fun A' => ((Θf A' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat))
      (f := fun p : Form1 N (SequenceAverages.N0 S) × V => p.2) (H₀, A'₀) (hΘ x) differentiableAt_snd
  have hH : ∀ μ y, DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × V => p.1 μ y) (H₀, A'₀) :=
    fun μ y => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) y).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) μ).comp
        (ContinuousLinearMap.fst ℂ (Form1 N (SequenceAverages.N0 S)) V))).differentiableAt
  refine DifferentiableAt.prodMk ?_ (DifferentiableAt.prodMk ?_ ?_)
  · refine differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun y => ?_
    exact DifferentiableAt.comp (g := fun A' => hf A' μ y)
      (f := fun p : Form1 N (SequenceAverages.N0 S) × V => p.2) (H₀, A'₀) (hh μ y) differentiableAt_snd
  · refine differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun y => ?_
    show DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × V =>
      if y ∈ bondsOf (fineSet S (cube4 S n k)) μ then Ad (Θf p.2 y) (p.1 μ y) else 0) (H₀, A'₀)
    split_ifs
    · exact differentiableAt_Ad _ _ _ (hΘ' y) (hH μ y)
    · exact differentiableAt_const _
  · refine differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun y => ?_
    show DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × V =>
      Ad (Θf p.2 y) (((ζ y : ℝ) : ℂ) • p.1 μ y)) (H₀, A'₀)
    exact differentiableAt_Ad _ _ _ (hΘ' y) ((differentiableAt_const (((ζ y : ℝ) : ℂ))).smul (hH μ y))

end RetainedSmallField
end CoreLean

end
