module

public import CoreLean.RetainedLandauGaugeRemainder

@[expose] public section

/-! A product-space representation of the weighted gauge correction norm. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- The value, weighted gradient and weighted Laplacian of a fine scalar field. -/
def correctionDiamondMap (S : SeqDom) (U₀ : Cfg[S]) :
    Scalars[S] →ₗ[ℂ] (Scalars[S] × (Forms[S] × Scalars[S])) :=
  let g : Forms[S] →ₗ[ℂ] Forms[S] :=
    LinearMap.pi fun μ => hmulL (vectorBlockSpacing S) ∘ₗ LinearMap.proj μ
  let ell := hmulL (fun x => vectorBlockSpacing S x ^ 2) ∘ₗ
    Ds1L (aC S) U₀ ∘ₗ D0L (aC S) U₀
  LinearMap.id.prod ((g ∘ₗ D0L (aC S) U₀).prod ell)

theorem correctionDiamondMap_injective (S : SeqDom) (U₀ : Cfg[S]) :
    Function.Injective (correctionDiamondMap S U₀) :=
  fun _ _ h => congrArg Prod.fst h

theorem correctionDiamondMap_norm_le_iff (S : SeqDom) (U₀ : Cfg[S]) (v : Scalars[S])
    {r : ℝ} (hr : 0 ≤ r) :
    ‖correctionDiamondMap S U₀ v‖ ≤ r ↔ GaugeCorrectionBound S U₀ v r := by
  change ‖(v, (fun μ x => (vectorBlockSpacing S x : ℂ) • D0 (aC S) U₀ v μ x),
    (fun x => ((vectorBlockSpacing S x ^ 2 : ℝ) : ℂ) • Lap (aC S) U₀ v x))‖ ≤ r ↔ _
  simp only [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hr, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (vectorBlockSpacing_pos S _).le,
    Real.norm_of_nonneg (sq_nonneg _), GaugeCorrectionBound]

end

end CoreLean.RetainedGauge
