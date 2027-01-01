module

public import CoreLean.WilsonLoop.Core.GradientProducts
public import CoreLean.WilsonLoop.Core.ParameterFamilyGradient

/-!
# Curvature products in the value entry of the gradient

## Main statements

* `norm_bondProduct_apply_le` bounds the six terms at a bond.
* `ParameterFamilies.gradientValue_eq_products` expresses `p` as two curvature products,
  the real part of the Hessian correction and two transposes, with their signs.
* `ParameterFamilies.norm_gradientValue_sub_transposes_le` bounds the part left after
  removing the two transpose terms, in units of a common scale `J`.

## Implementation notes

Both products read the planes `νμ` at the bond's base and one step back in direction `ν`.
Only the estimate uses unitarity and self-adjointness. The expansion itself applies to
the complexified fields on the given region.

## References

Supplement `prop:two-run-gradients`, `eq:gradient-representation`, `eq:gradient-products`,
`eq:two-run-gradients`, `lem:two-lattice-products`. Core `lem:cubic-gradient`, `lem:hessian`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

/-- Pointwise estimate for the six summands of Supplement `eq:local-form-product`
in `eq:gradient-products`. Only coefficients and values read by this bond are bounded. -/
theorem norm_bondProduct_apply_le {N n : ℕ}
    {c : Fin 4 → Fin 4 → Site n → Bool →
      (Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ)}
    {R : Form2 N n} (μ : Fin 4) (x : Site n) {C M : ℝ}
    (hc : ∀ ν b, ν ≠ μ → ‖c μ ν x b‖ ≤ C)
    (hR : ∀ ν, ν ≠ μ → ‖R ν μ x‖ ≤ M ∧ ‖R ν μ (x - unit n ν)‖ ≤ M) (hC : 0 ≤ C) :
    ‖bondProduct c R μ x‖ ≤ 6 * C * M := by
  rw [bondProduct, show 6 * C * M = 3 * (C * M + C * M) by ring]
  refine norm_sum_ne_le fun ν hν ↦ ?_
  have bound (b : Bool) {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : ‖Z‖ ≤ M) :
      ‖c μ ν x b Z‖ ≤ C * M :=
    ((c μ ν x b).le_of_opNorm_le (hc ν b hν) Z).trans (mul_le_mul_of_nonneg_left hZ hC)
  exact (norm_add_le _ _).trans
    (add_le_add (bound true (hR ν hν).2) (bound false (hR ν hν).1))

namespace ParameterFamilies

open Lattices SequenceAverages WalkLocal WalkFamilies PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {T : SeqDom} {m n : ℕ} {κ : ℝ} [NeZero (SequenceAverages.N0 T)]
  (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
  (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
  (A' : Form1 N (SequenceAverages.N0 T))
  {D : Finset (Site (SequenceAverages.N0 T))} {μ : Fin 4} {x : Site (SequenceAverages.N0 T)}

local notation "A" => E.unshift Yc σ s Φ A'
local notation "W" => E.movedConfig Yc σ s Φ A'
local notation "𝖣" => E.linearise Yc σ s Φ
local notation "𝖣₃" => (fun X ↦ 𝖣 X -
  retainedTripleSetQuadratic (S := T) (ZSigma E.hD m n Yc σ) Φ.U
    (Subtype.val (retainedLieProjection hG X)) (Subtype.val (retainedLieProjection hG X)))

/-- The entry `p` of Supplement `eq:gradient-representation` at an interior bond.
The first product uses `T(A')` and the moved curvature as in `eq:gradient-products`.
The second uses `A'` and the original curvature as in the local products of
`prop:two-run-gradients`. -/
theorem gradientValue_eq_products
    (hU : ∀ b ∈ bondsIn D, Φ.U b.1 b.2 ∈ G.lieCStabilizer)
    (hA : ∀ b ∈ bondsIn D, A' b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn D) :
    E.gradientValue Yc σ s Φ A' μ x =
      bondProduct (gradientCoeff (aC T) Φ.U A) (curv (aC T) hG W) μ x -
      bondProduct (hessCommCoeff Φ.U A') (curv (aC T) hG Φ.U) μ x -
      piProj hG (Ds2 (aC T) Φ.U (hessRealZ (aC T) Φ.U A') μ x) -
      E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣 A')
        (CoreLean.N0 (aC T) hG Φ.U A + hessOp (aC T) hG Φ.U A) μ x -
      E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣₃ A') Φ.J μ x := by
  rw [gradientValue, movedConfig, gradAction_sub_Ds2]
  simp only [Pi.sub_apply]
  rw [hessOp'_eq_products_on hG (aC_ne T) hU hA hb, sub_add_eq_sub_sub]

/-- The pointwise part of Supplement `eq:two-run-gradients` for `p`, with the two
subtracted transposes added back. Unitarity and the Lie conditions are local to `D`.
The real field and curvature bounds are assumed here (expected from the field estimates
in `prop:two-run-gradients`, using `lem:two-run-linearising` and `lem:moved-curvature`).
For `T(A')` only the bond itself and the incoming transverse bonds are needed.
The plaquette and curl bounds for the real remainder are assumed on the six incident
plaquettes, as in the local product calculation of `prop:two-run-gradients`. -/
theorem norm_gradientValue_sub_transposes_le
    (hU : ∀ b ∈ bondsIn D, Φ.U b.1 b.2 ∈ G.lieCStabilizer)
    (hA : ∀ b ∈ bondsIn D, A' b.1 b.2 ∈ G.lieC)
    (hu : ∀ b ∈ bondsIn D, IsU (Φ.U b.1 b.2)) (hb : (μ, x) ∈ innerBondsIn D)
    {J M F α r : ℝ} (hJ : 0 < J)
    (hx : IsSelfAdjoint (A μ x) ∧ ‖A μ x‖ ≤ M)
    (hy : ∀ ν, ν ≠ μ → IsSelfAdjoint (A ν (x - unit _ ν)) ∧ ‖A ν (x - unit _ ν)‖ ≤ M)
    (hM : ∀ ν, ν ≠ μ → ∀ y, y = x ∨ y = x - unit _ ν →
      ∀ ρ z, Contains ν μ y ρ z → ‖A' ρ z‖ ≤ M)
    (hW : ∀ ν, ν ≠ μ → ∀ y, y = x ∨ y = x - unit _ ν → ‖curv (aC T) hG W ν μ y‖ ≤ F)
    (hF : ∀ ν, ν ≠ μ → ∀ y, y = x ∨ y = x - unit _ ν → ‖curv (aC T) hG Φ.U ν μ y‖ ≤ F)
    (hp : ∀ ν, ν ≠ μ → ∀ y, y = x ∨ y = x - unit _ ν →
      hs ((plaq Φ.U ν μ y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (a0 T / J) ^ 2)
    (hd : ∀ ν, ν ≠ μ → ∀ y, y = x ∨ y = x - unit _ ν → ‖D1 (aC T) Φ.U A' ν μ y‖ ≤ r / J ^ 2) :
    J ^ 3 * ‖E.gradientValue Yc σ s Φ A' μ x +
      (E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣 A')
        (CoreLean.N0 (aC T) hG Φ.U A + hessOp (aC T) hG Φ.U A) μ x +
       E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣₃ A') Φ.J μ x)‖ ≤
      J ^ 3 * (6 * (6 * M) * F + 6 * (3 * M) * F) +
        3 * Real.sqrt N ^ 3 * α ^ 2 * r * (a0 T / J) ^ 3 := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hx.2
  have hbase (ν : Fin 4) (hν : ν ≠ μ) (y) (hy : y = x ∨ y = x - unit _ ν) :
      IsU (Φ.U μ y) ∧ IsU (Φ.U ν y) := by
    obtain ⟨h₀, h₁, h₂, _⟩ := plaqCorners_subset_iff.1
      (plaqCorners_subset_of_mem_innerBondsIn hb hν (y := y) (by simpa using hy))
    exact ⟨hu (μ, y) (mem_bondsIn.2 ⟨h₀, h₂⟩), hu (ν, y) (mem_bondsIn.2 ⟨h₀, h₁⟩)⟩
  have hq : ‖bondProduct (gradientCoeff (aC T) Φ.U A) (curv (aC T) hG W) μ x‖ ≤
      6 * (6 * M) * F := by
    refine norm_bondProduct_apply_le μ x ?_
      (fun ν hν ↦ ⟨hW ν hν _ (.inl rfl), hW ν hν _ (.inr rfl)⟩) (by positivity)
    intro ν b hν
    obtain ⟨hsa, hm⟩ := hy ν hν
    exact norm_gradientCoeff_le (a0_pos T) μ ν x b (hbase ν hν _ (.inr rfl)).2
      hx.1 hsa hx.2 hm
  have hh : ‖bondProduct (hessCommCoeff Φ.U A') (curv (aC T) hG Φ.U) μ x‖ ≤
      6 * (3 * M) * F := by
    refine norm_bondProduct_apply_le μ x ?_
      (fun ν hν ↦ ⟨hF ν hν _ (.inl rfl), hF ν hν _ (.inr rfl)⟩) (by positivity)
    intro ν b hν
    have hy' : (if b then x - unit _ ν else x) = x ∨
        (if b then x - unit _ ν else x) = x - unit _ ν := by cases b <;> simp
    obtain ⟨huμ, huν⟩ := hbase ν hν _ hy'
    have hm := hM ν hν _ hy'
    refine norm_hessCommCoeff_le μ ν x b huμ huν
      (hm _ _ (.inl ⟨rfl, .inl rfl⟩)) (hm _ _ (.inl ⟨rfl, .inr rfl⟩)) (hm _ _ ?_)
    cases b
    · exact .inr ⟨rfl, .inl rfl⟩
    · exact .inr ⟨rfl, .inr rfl⟩
  have hr := norm_hessRealRemainder_le_on hG (a0_pos T) hJ hu hb hp hd
  rw [E.gradientValue_eq_products Yc σ s Φ A' hU hA hb, ← sub_add_eq_sub_sub, sub_add_cancel]
  have hJ₃ := (pow_pos hJ 3).le
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hJ₃).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hq hh)) hJ₃) hr

end ParameterFamilies

end CoreLean.WilsonLoop
