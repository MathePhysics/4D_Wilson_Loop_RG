module

public import CoreLean.LCM1
public import CoreLean.LP4y

@[expose] public section

/-! # `lem:critical-membership`, LCM2: the plaquettes and the current of a real gauge transform on `X^{∼−2}`

Proof of `lem:critical-membership`: "the first assertion, with `eq:current-covariance` and Lemma `lem:norms`(iii), shows
that the norms of the plaquettes and of the current of `U_{m,Z}(U; U)` are those of `U` on `Z`." The exact form of
`gauge_bounds_tildeNeg` (LP4y) for a transformation with values in `G`: at a plaquette of `X^{∼−2}` the plaquette of
`W₀ = U^g` is `Ad_{g(x)}` of that of `U`, with the same Hilbert–Schmidt norm (`hs_Ad`); at a bond of `X^{∼−2}`,
`J(W₀) = Ad_g J(U)` (`current_local`, `current_gauge`), with the same operator norm (`opNorm_Ad`).
* `gauge_eq_tildeNeg_G`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  SupportCont

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The plaquettes and the current of a real gauge transform on `X^{∼−2}` are those of the field.** -/
theorem gauge_eq_tildeNeg_G (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) (S : SeqDom) {n : ℕ}
    (hnk : n ≤ S.k) (hmM : 1 ≤ S.mM) (X : Set (Tor (ellT S.L S.mT))) (W₀ UY : Config N (SequenceAverages.N0 S))
    (g : Site (SequenceAverages.N0 S) → Matˣ) (hgG : ∀ x, g x ∈ G.carrier)
    (hW : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → W₀ μ x = (UY.gauge g) μ x) :
    (∀ μ ν x, PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X)) μ ν x →
      PlaqIn (fineSet S X) μ ν x ∧ hs ((plaq W₀ μ ν x : Mat) - 1) = hs ((plaq UY μ ν x : Mat) - 1)) ∧
    (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X)) μ →
      x ∈ bondsOf (fineSet S X) μ ∧ ‖current (aC S) hG W₀ μ x‖ = ‖current (aC S) hG UY μ x‖) := by
  have hsM := gridSide_pos S S.mM n
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hsub : ∀ y : Site (SequenceAverages.N0 S), y ∈ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X) →
      y ∈ fineSet S X := fun y hy =>
    tildeNeg_subset S hsM hM0 hp X (tilde_tildeNeg_two S hsM hM0 hp X (Or.inl hy))
  refine ⟨fun μ ν x hP => ?_, fun μ x hx => ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hP
    have hPX : PlaqIn (fineSet S X) μ ν x := ⟨hsub _ h0, hsub _ h1, hsub _ h2, hsub _ h3⟩
    refine ⟨hPX, ?_⟩
    obtain ⟨k0, k1, k2, k3⟩ := hPX
    have hν3 : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
    have e : plaq W₀ μ ν x = plaq (UY.gauge g) μ ν x :=
      SmallPlaquettes.plaq_congr _ _ μ ν x (hW μ x ⟨k0, k1⟩) (hW ν _ ⟨k1, k3⟩) (hW μ _ ⟨k2, hν3⟩) (hW ν x ⟨k0, k2⟩)
    rw [e, plaq_gauge]
    have e2 : ((g x * plaq UY μ ν x * (g x)⁻¹ : Matˣ) : Mat) - 1 = Ad (g x) ((plaq UY μ ν x : Mat) - 1) := by
      simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one]
      rw [← Units.val_mul, Units.mul_inv]
    rw [e2, GaugeGroup.hs_Ad (hgG x)]
  · have hint := interior_of_tildeNeg_two S hnk hmM X μ x hx
    refine ⟨hint.1, ?_⟩
    have hsix := six_of_interior (U₁ := W₀) (U₂ := UY.gauge g) hW hint
    rw [current_local (aC S) hG W₀ (UY.gauge g) μ x hsix,
      current_gauge (aC S) hG UY (fun x => hComplex (hgG x))]
    exact GaugeGroup.opNorm_Ad (hgG x) _

end RetainedSmallField
end CoreLean

end
