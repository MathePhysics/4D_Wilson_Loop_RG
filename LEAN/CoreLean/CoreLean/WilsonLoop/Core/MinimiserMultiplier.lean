module

public import CoreLean.WilsonLoop.Core.FineMinimiserCritical

/-!
# The multiplier of the constrained minimum on the torus

## Main statements

* `Scales.curvatureEnergy_minimiserField_eq_symbolForm` reads the minimum of Core
  `eq:minimal-form` on the whole torus.
* `Scales.curvaturePairing_minimiserField_planeWaveField` identifies the multiplier of
  Supplement `S-eq:current-leg` by polarisation.
* `Scales.curvaturePairing_eq_sum_levelAverage_planeWaveField` gives the result for any
  critical lift of a real field with values in a finite-dimensional inner product space.

## Implementation notes

The unscaled curvature uses differences of spacing one. In the units of the coarse lattice
the volume element and the two derivatives together give the factor `L^{-2k}`. The pairing
on complex fields is the real part of the Hermitian pairing. Testing against arbitrary
complex variations therefore determines the whole multiplier.

## References

Core `prop:momentum-space`(iv), `eq:minimal-form`, Supplement `S-lem:alias-summability`(i)–(ii),
`S-prop:current-terms`(c), `S-eq:current-leg`, `S-sec:symbols`.
-/

@[expose] public section

open Finset Matrix CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.WilsonLoop

namespace Scales

variable (S : Scales) {k : ℕ}

/-- Core `eq:minimal-form` on the torus for complex data, in units of the coarse lattice.
The fibre over zero is constant and has zero energy. -/
theorem curvatureEnergy_minimiserField_eq_symbolForm (hk : k ≤ S.mT + S.k)
    (B : Fin 4 × Site (S.cellNum k) → ℂ) :
    (((S.L : ℝ) ^ k)⁻¹ ^ 2 * curvatureEnergy (S.minimiserField k B) : ℝ) =
      (symbolForm (fun θ ↦ minimalSymbol (Blocks.half S.L k) (momentum θ))
        (bondTransform B)).re := by
  have he := MomentumTorus.energy0_cast _ _ (S.nn_half_cellNum hk) (S.minimiserField k B)
  rw [Blocks.two_half_add_one S.odd_L, Nat.cast_pow, ← inv_pow] at he
  rw [← he, MomentumTorus.energy0_eq_sum_Fq, symbolForm, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum, sum_filter]
  congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  have hfam : MomentumTorus.fam (Blocks.half S.L k) (S.cellNum k)
      (fun ν z ↦ S.minimiserField k B (ν, Site.cast (S.nn_half_cellNum hk) z)) q =
        fun l : box _ ↦ ((S.cellNum k : ℂ) ^ 4) • aliasMinimiserAt (Blocks.half S.L k) q
          (((S.cellNum k : ℂ) ^ 4)⁻¹ • bondTransform B q) l :=
    funext fun l ↦ funext fun μ ↦ S.fam_sum_aliasField hk _ q l μ
  rw [hfam]
  change MomentumMinimal.Fq (aliasDsym _ (momentum q)) _ = _
  by_cases hq : q = 0
  · subst q
    simp only [aliasMinimiserAt, ite_true, momentum_eq_zero_iff.2 rfl, ne_eq, not_true_eq_false,
      ite_false]
    exact Fq_smul_single_zero _ _ _
  rw [ite_eq_left hq, re_minimalSymbol_form]
  simp only [aliasMinimiserAt_of_ne_zero _ hq]
  rw [Fq_smul_aliasMinimiser _ (abs_momentum_le q) (fun h ↦ hq (momentum_eq_zero_iff.1 h)),
    smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _))), one_smul]

/-- The first variation factors through the constraint (`S-prop:current-terms` (c)).
The difference of two lifts of the same field is in the kernel of `Q_k`. -/
theorem curvaturePairing_minimiserField_eq (hk : k ≤ S.mT + S.k)
    (B : Fin 4 × Site (S.cellNum k) → ℂ) {Y Z : Fin 4 × Site S.size → ℂ}
    (h : S.levelAverage ℂ k hk Y = S.levelAverage ℂ k hk Z) :
    curvaturePairing ℂ (S.minimiserField k B) Y =
      curvaturePairing ℂ (S.minimiserField k B) Z := by
  rw [← sub_eq_zero, ← map_sub]
  exact S.curvaturePairing_minimiserField_eq_zero hk B (by rw [map_sub, h, sub_self])

/-- The energy is quadratic in the coarse data, even if the choice of minimisers is not
known to be linear (`S-eq:current-leg`). -/
theorem curvatureEnergy_minimiserField_add (hk : k ≤ S.mT + S.k)
    (B D : Fin 4 × Site (S.cellNum k) → ℂ) :
    curvatureEnergy (S.minimiserField k (B + D)) =
      curvatureEnergy (S.minimiserField k B + S.minimiserField k D) := by
  have h : S.levelAverage ℂ k hk (S.minimiserField k (B + D)) =
      S.levelAverage ℂ k hk (S.minimiserField k B + S.minimiserField k D) := by
    rw [map_add, S.levelAverage_minimiserField hk, S.levelAverage_minimiserField hk,
      S.levelAverage_minimiserField hk]
  rw [← curvaturePairing_self, ← curvaturePairing_self,
    S.curvaturePairing_minimiserField_eq hk _ h, curvaturePairing_comm, map_add,
    LinearMap.add_apply, LinearMap.add_apply, S.curvaturePairing_minimiserField_eq hk B h,
    S.curvaturePairing_minimiserField_eq hk D h]

end Scales

/-- The mixed term of the Fourier sum against a plane wave selects its label, with the
normalisation cancelled by the transform of the plane wave (`S-eq:current-leg`). -/
theorem re_symbolForm_minimalSymbol_add_planeWaveField {K : ℕ} [NeZero K] (r : ℕ)
    {q : Site K} (hq : q ≠ 0) (c : Fin 4 → ℂ) (D : Fin 4 × Site K → ℂ) :
    (symbolForm (fun θ : Site K ↦ minimalSymbol r (momentum θ))
      (bondTransform (planeWaveField q c + D))).re -
    (symbolForm (fun θ : Site K ↦ minimalSymbol r (momentum θ))
      (bondTransform (planeWaveField q c))).re -
    (symbolForm (fun θ : Site K ↦ minimalSymbol r (momentum θ)) (bondTransform D)).re =
      2 * (star (bondTransform D q) ⬝ᵥ (minimalSymbol r (momentum q) *ᵥ c)).re := by
  simp only [symbolForm, bondTransform_add, Pi.add_apply, bondTransform_planeWaveField,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum, ← mul_sub, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem q (mem_filter.2 ⟨mem_univ _, hq⟩)]
  · have hs : (star c ⬝ᵥ (minimalSymbol r (momentum q) *ᵥ bondTransform D q)).re =
        (star (bondTransform D q) ⬝ᵥ (minimalSymbol r (momentum q) *ᵥ c)).re := by
      rw [← (isHermitian_minimalSymbol r _).star_dotProduct_mulVec_comm, Complex.star_def,
        Complex.conj_re]
    simp only [ite_true, star_add, star_smul, mulVec_add, mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_ofReal, hs]
    have hn : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    field_simp
    ring
  · intro t _ ht
    simp [ht]

namespace Scales

variable (S : Scales) {k : ℕ}

/-- **The Lagrange multiplier is the minimal symbol** (`S-prop:current-terms` (c),
`S-eq:current-leg`). The fine test field `Y` is arbitrary. Its average enters only through
the Fourier coefficient at `q`. -/
theorem curvaturePairing_minimiserField_planeWaveField (hk : k ≤ S.mT + S.k)
    {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) (Y : Fin 4 × Site S.size → ℂ) :
    ((S.L : ℝ) ^ k)⁻¹ ^ 2 *
        curvaturePairing ℂ (S.minimiserField k (planeWaveField q c)) Y =
      (star (bondTransform (S.levelAverage ℂ k hk Y) q) ⬝ᵥ
        (minimalSymbol (Blocks.half S.L k) (momentum q) *ᵥ c)).re := by
  set D := S.levelAverage ℂ k hk Y
  have h := re_symbolForm_minimalSymbol_add_planeWaveField (Blocks.half S.L k) hq c D
  simp only [← S.curvatureEnergy_minimiserField_eq_symbolForm hk] at h
  rw [S.curvatureEnergy_minimiserField_add hk] at h
  rw [S.curvaturePairing_minimiserField_eq hk _ (S.levelAverage_minimiserField hk D).symm,
    isSymm_curvaturePairing.polarization]
  simp only [curvaturePairing_self]
  linarith

end Scales

/-- The plane wave tests precisely one Fourier coefficient (`S-sec:symbols`), with the
real pairing on complex scalars. -/
theorem re_bondTransform_dotProduct {K : ℕ} [NeZero K] (q : Site K) (c : Fin 4 → ℂ)
    (D : Fin 4 × Site K → ℂ) :
    (star (bondTransform D q) ⬝ᵥ c).re =
      ∑ b, inner ℝ (D b) (planeWaveField q c b) := by
  simp only [Fintype.sum_prod_type, dotProduct, bondTransform, TorusFourier.hat, Pi.star_apply,
    Complex.star_def, map_sum, map_mul, TorusFourier.conj_ch, neg_neg, sum_mul, Complex.re_sum,
    planeWaveField, planeWave_apply_eq_ch]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun y _ ↦ ?_
  change _ = ((c μ * TorusFourier.ch q y) * starRingEnd ℂ (D (μ, y))).re
  congr 1
  ring

namespace Scales

variable (S : Scales) {k : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The multiplier for a real field obtained by applying `φ` to a complex plane wave
(`S-eq:current-leg`). This includes both quadratures in every Lie algebra direction.
Every critical lift with the prescribed average has the same curvature. -/
theorem curvaturePairing_eq_sum_levelAverage_planeWaveField (hk : k ≤ S.mT + S.k)
    {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) (φ : ℂ →ₗ[ℝ] E)
    {A : Fin 4 × Site S.size → E}
    (hQ : S.levelAverage E k hk A = φ ∘ planeWaveField q c)
    (hcrit : ∀ δ, S.levelAverage E k hk δ = 0 → curvaturePairing E A δ = 0)
    (Y : Fin 4 × Site S.size → E) :
    ((S.L : ℝ) ^ k)⁻¹ ^ 2 * curvaturePairing E A Y =
      ∑ b, inner ℝ (S.levelAverage E k hk Y b)
        (φ (planeWaveField q (minimalSymbol (Blocks.half S.L k) (momentum q) *ᵥ c) b)) := by
  set M := S.minimiserField k (planeWaveField q c)
  have hM : S.levelAverage E k hk (φ ∘ M) = S.levelAverage E k hk A := by
    rw [← comp_levelAverage, hQ, S.levelAverage_minimiserField hk]
  have hpair (Z : Fin 4 × Site S.size → E) :
      curvaturePairing E (φ ∘ M) Z = curvaturePairing ℂ M (LinearMap.adjoint φ ∘ Z) := by
    simp only [Function.comp_def, curvaturePairing_apply, bondCurvature_comp,
      LinearMap.adjoint_inner_right]
  have hc : bondCurvature A = bondCurvature (φ ∘ M) :=
    bondCurvature_eq_of_forall_curvaturePairing_eq_zero _ hM.symm hcrit fun δ hδ ↦ by
      rw [hpair]
      exact S.curvaturePairing_minimiserField_eq_zero hk _ (by
        rw [← comp_levelAverage, hδ]
        exact funext fun _ ↦ map_zero _)
  have he : curvaturePairing E A Y = curvaturePairing E (φ ∘ M) Y := by
    rw [curvaturePairing_apply, hc, curvaturePairing_apply]
  rw [he, hpair, S.curvaturePairing_minimiserField_planeWaveField hk hq,
    ← comp_levelAverage, re_bondTransform_dotProduct]
  exact sum_congr rfl fun b _ ↦ LinearMap.adjoint_inner_left _ _ _

end Scales

end CoreLean.WilsonLoop
