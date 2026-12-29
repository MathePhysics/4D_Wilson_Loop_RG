module

public import CoreLean.WilsonLoop.Core.SequenceOperatorsStar
public import CoreLean.WilsonLoop.Core.SequenceTranslation
public import CoreLean.WilsonLoop.Core.StepOperators

/-!
# The regular gauge parameter `(D^*D + Σ)⁻¹ D^*`

The operators `h_φ`, `K_φ(U, j)`, `G₁(U, j)⁻¹` and `G₁(U, j)` of a step for a gauge parameter `φ`
(`Core/StepOperators.lean`, `PairConcrete.Data.stepG1With`) satisfy `G₁(U, J(U)) = G₁` for every
`φ` with values in `𝔤^c` (`Data.stepG1With_current`).  The source's gauge parameter
`φ = (D^*D)ᴰ D^*` (`Data.gaugeParameter`) jumps at `U = 1`: there the kernel of `D` consists of
the constant `0`-forms (Supplement `S-sec:symbols`, "Cosets"), and the source inverts `D^*D` only
on the cosets `𝒪 ≠ ℤp`, on which the constants have no component.  The regular gauge parameter
`φ̃ = (D^*D + Σ)⁻¹ D^*` (`Data.gaugeParameterReg`) adds to `D^*D` the operator
`Σ λ = (Σ_x λ(x))_y` (`SequenceOperators.sumConst`), `|Λ|` times the projection onto the
constants.  At `U = 1` the compressed `D^*D + Σ` is invertible
(`isUnit_ckern_lap_add_sumConst_one`): its form on `(λ^*, λ)` is
`⟨(Dλ)^*, Dλ⟩ + a⁴ tr((Σλ)^* Σλ)`, which vanishes only for a constant `λ` of sum `0`.  So `φ̃`
is upstream's compressed inverse of an operator invertible near `U = 1`, holomorphic there; and
`Σ` vanishes on the `0`-forms of the cosets `𝒪 ≠ ℤp`, on which `φ̃` is the source's `φ`
(`Data.gaugeParameterReg_apply_eq_gaugeParameter_apply`).  The regularisation is a device of the
formalisation; the source works on the coset spaces directly.

## Main definitions

* `CoreLean.SequenceOperators.sumConst`: `Σ λ`, the constant `0`-form with the sum of `λ`.
* `CoreLean.PairConcrete.Data.gaugeParameterReg`: `φ̃ = (D^*D + Σ)⁻¹ D^*`, with upstream's
  compressed inverse.
* `CoreLean.PairConcrete.Data.RegInvertible`: the compressed `D^*D + Σ`, `G₁(U, c)⁻¹` and
  `Q G₁(U, c) Q^*` built with `φ̃` are invertible.

## Main statements

* `CoreLean.SequenceOperators.sumConst_translateForm0`, `sumConst_translateForm0_eq`: `Σ` commutes
  with the translations of the `0`-forms and is invariant under them.
* `CoreLean.SequenceOperators.pairForm0_star_lap_add_sumConst_one`,
  `eq_zero_of_pairForm0_star_lap_add_sumConst_one`, `isUnit_ckern_lap_add_sumConst_one`: at
  `U = 1` the compressed `D^*D + Σ` is definite, hence invertible.
* `CoreLean.PairConcrete.Data.gaugeParameterReg_mem_lieC`,
  `Data.ckern_stepG1InvWith_gaugeParameterReg_current`: `φ̃` has its values in `𝔤^c`, so that
  `G₁(U, J(U)) = G₁` holds with it.
* `CoreLean.PairConcrete.Data.gaugeParameterReg_apply_eq_gaugeParameter_apply`: `φ̃ = φ` on the
  `1`-forms whose image by `D^*` lies in an invariant subspace on which `Σ` vanishes.

## References

* Supplement `S-prop:current-terms`, `S-eq:g-one-inverse`, `S-eq:gauge-invariant-hessian`,
  `S-eq:hessian-defect`, `S-eq:hessian-difference`, `S-sec:symbols` ("Cosets").
* Core `def:landau-operators`, `def:operators`.
-/

@[expose] public section

open LinearMap (BilinForm)
open scoped ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The sum of a `0`-form and the definiteness of `D^*D + Σ` at `U = 1` -/

namespace SequenceOperators

open ConcretePairing CompressedInverse

variable {n : ℕ} [NeZero n]

/-- **The constant `0`-form with the sum of a `0`-form**: `(Σ λ)(y) = Σ_x λ(x)`, `|Λ|` times the
projection onto the constant `0`-forms.  It is invariant under the translations
(`sumConst_translateForm0_eq`), hence vanishes on the `0`-forms of zero average under a finite
group of translations (`Representation.map_eq_zero_of_mem_ker_averageMap`). -/
def sumConst : Module.End ℂ (Form0 N n) where
  toFun l _ := ∑ x, l x
  map_add' l l' := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' c l := funext fun _ ↦ by simp [Finset.smul_sum]

@[simp]
theorem sumConst_apply (l : Form0 N n) (y : Site n) : sumConst l y = ∑ x, l x :=
  rfl

open StraightExtension in
/-- **`Σ` commutes with the translations of the `0`-forms**: the sum is invariant. -/
theorem sumConst_translateForm0 (t : Site n) (l : Form0 N n) :
    sumConst (translateForm0 t l) = translateForm0 t (sumConst l) := by
  funext y
  simp only [sumConst_apply, translateForm0_apply]
  exact Equiv.sum_comp (Equiv.subRight t) l

open StraightExtension in
/-- **`Σ` is invariant under the translations of the `0`-forms.** -/
theorem sumConst_translateForm0_eq (t : Site n) (l : Form0 N n) :
    sumConst (translateForm0 t l) = sumConst l := by
  funext y
  simp only [sumConst_apply, translateForm0_apply]
  exact Equiv.sum_comp (Equiv.subRight t) l

/-- **The form of `Σ` on `(λ^*, λ)`**: `⟨λ^*, Σ λ⟩ = a⁴ tr((Σ_x λ(x))^* Σ_x λ(x))`. -/
theorem pairForm0_star_sumConst (a : ℂ) (l : Form0 N n) :
    pairForm0 a (star l) (sumConst l) = a ^ 4 * ntr (star (∑ x, l x) * ∑ x, l x) := by
  simp only [pairForm0, wpair_apply, Pi.star_apply, sumConst_apply, star_sum, Finset.sum_mul,
    ntr, Matrix.trace_sum, Finset.mul_sum]
  exact Finset.sum_comm

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The form of `D_1^*D_1 + Σ` on `(λ^*, λ)`**, at a real spacing:
`⟨λ^*, (D_1^*D_1 + Σ)λ⟩ = ⟨(D_1λ)^*, D_1λ⟩ + a⁴ tr((Σλ)^* Σλ)`. -/
theorem pairForm0_star_lap_add_sumConst_one (a : ℝ) (l : Form0 N n) :
    pairForm0 (a : ℂ) (star l)
        ((Ds1L (a : ℂ) 1 ∘ₗ D0L (a : ℂ) 1 + sumConst : Module.End ℂ (Form0 N n)) l) =
      pairForm1 (a : ℂ) (star (D0L (a : ℂ) 1 l)) (D0L (a : ℂ) 1 l) +
        (a : ℂ) ^ 4 * ntr (star (∑ x, l x) * ∑ x, l x) := by
  rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, ← D0L_transpose, D0L_one_star,
    pairForm0_star_sumConst]

/-- **`D_1^*D_1 + Σ` is definite**, at a spacing `a > 0`: `⟨λ^*, (D_1^*D_1 + Σ)λ⟩ = 0` only for
`λ = 0`.  Both parts of `pairForm0_star_lap_add_sumConst_one` vanish: `D_1λ = 0` makes `λ`
constant (`periodic_of_D0_one_eq_zero`), and a constant with sum `0` vanishes. -/
theorem eq_zero_of_pairForm0_star_lap_add_sumConst_one {a : ℝ} (ha : 0 < a) {l : Form0 N n}
    (h : pairForm0 (a : ℂ) (star l)
      ((Ds1L (a : ℂ) 1 ∘ₗ D0L (a : ℂ) 1 + sumConst : Module.End ℂ (Form0 N n)) l) = 0) :
    l = 0 := by
  rw [pairForm0_star_lap_add_sumConst_one] at h
  have ha4 : (0 : ℂ) < (a : ℂ) ^ 4 := by exact_mod_cast pow_pos ha 4
  obtain ⟨hD, hs⟩ := (add_eq_zero_iff_of_nonneg (pairForm1_star_self_nonneg _ _)
    (mul_nonneg ha4.le (ntr_star_mul_self_nonneg _))).1 h
  have hD := (pairForm1_star_self_eq_zero_iff ha).1 hD
  have hs := ntr_star_mul_self_eq_zero_iff.1 ((mul_eq_zero.1 hs).resolve_left ha4.ne')
  have hc : l = fun _ ↦ l 0 := funext fun x ↦ by
    have := periodic_of_periodic_unit
      (periodic_of_D0_one_eq_zero (Complex.ofReal_ne_zero.2 ha.ne') hD) x 0
    rwa [zero_add] at this
  rw [hc, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hs
  rw [hc, (smul_eq_zero.1 hs).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rfl

/-- **The compressed `D_1^*D_1 + Σ` is invertible** at a spacing `a > 0`, on every Dirichlet
domain (`eq_zero_of_pairForm0_star_lap_add_sumConst_one`,
`CompressedInverse.isUnit_ckern_of_star`). -/
theorem isUnit_ckern_lap_add_sumConst_one [NeZero N] {a : ℝ} (ha : 0 < a) (ΩD : Set (Site n)) :
    IsUnit (ckern (piF0 hG ΩD) (Ds1L (a : ℂ) 1 ∘ₗ D0L (a : ℂ) 1 + sumConst (N := N))) :=
  isUnit_ckern_of_star (pairForm0 (a : ℂ)) (piF0_idem hG _) (SequenceSymmetry.piF0_symm hG _ _)
    (piF0_star hG _) fun _ _ h ↦ eq_zero_of_pairForm0_star_lap_add_sumConst_one ha h

end SequenceOperators

/-! ### The regular gauge parameter -/

namespace PairConcrete

namespace Data

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages SequenceOperators
  CompressedInverse

variable {S : SeqDom} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

/-- **The regular gauge parameter** `φ̃ = (D^*D + Σ)⁻¹ D^*`, with upstream's compressed inverse on
the compressed `0`-forms and `Σ λ = (Σ_x λ(x))_y` (`SequenceOperators.sumConst`).  The compressed
`D^*D + Σ` is invertible at `U = 1` on the torus (`isUnit_ckern_lap_add_sumConst_one`), so that
`φ̃` is holomorphic near `U = 1`, where `φ = (D^*D)ᴰ D^*` jumps; `Σ` vanishes on the `0`-forms of
the cosets `𝒪 ≠ ℤp` of Supplement `S-sec:symbols` ("Cosets"), on which `φ̃` is `φ`. -/
def gaugeParameterReg : F1 →ₗ[ℂ] F0 :=
  cinv (piF0 hG d.ΩD) (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U + sumConst) ∘ₗ Ds1L (aC S) d.U

variable {hG d}

omit [NeZero N] in
/-- `φ̃` takes its values in the `𝔤^c`-valued `0`-forms. -/
theorem gaugeParameterReg_mem_lieC (A : F1) (x : Site (SequenceAverages.N0 S)) :
    d.gaugeParameterReg hG A x ∈ G.lieC := by
  change (piF0 hG d.ΩD * _) _ x ∈ G.lieC
  exact QLieC.piF0_mem hG d.ΩD _ x

omit [NeZero N] in
/-- **`φ̃` is `φ` on the `1`-forms whose image by `D^*` lies where `Σ` vanishes** (Supplement
`S-sec:symbols`, "Cosets"): on a subspace `W` of the `0`-forms invariant under the compression and
under `D^*D`, on which `Σ` vanishes, `D^*D + Σ = D^*D`; where the compressed `D^*D + Σ` is
invertible, its compressed inverse is the compressed Drazin inverse of `D^*D` on `W`
(`CompressedInverse.cinv_apply_eq_cdrazin_apply_of_eqOn`), so that `φ̃ A = φ A` when
`D^* A ∈ W`.  On the torus, with a configuration invariant under a group of translations, the
`0`-forms whose average over the group is `0` are such a subspace. -/
theorem gaugeParameterReg_apply_eq_gaugeParameter_apply {W : Submodule ℂ F0}
    (hPW : ∀ l ∈ W, piF0 hG d.ΩD l ∈ W)
    (hTW : ∀ l ∈ W, Ds1L (aC S) d.U (D0L (aC S) d.U l) ∈ W)
    (hsum : ∀ l ∈ W, SequenceOperators.sumConst l = 0)
    (hK : IsUnit (ckern (piF0 hG d.ΩD)
      (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U + SequenceOperators.sumConst)))
    {A : F1} (hA : Ds1L (aC S) d.U A ∈ W) :
    d.gaugeParameterReg hG A = d.gaugeParameter hG A :=
  cinv_apply_eq_cdrazin_apply_of_eqOn (piF0_idem hG d.ΩD) hK hPW
    (fun l hl ↦ by simpa [hsum l hl] using hTW l hl) (fun l hl ↦ by simpa using hTW l hl)
    (fun l hl _ ↦ by simp [hsum l hl]) hA

/-- **`G₁(U, J(U)) = G₁` with the regular gauge parameter** (Supplement `S-eq:g-one-inverse`):
at a configuration in `G^c` and its current, the compressed `G₁(U, J(U))⁻¹` built with `φ̃` is
the compressed `Δ_𝖺 - Δ'_π - Δ^{(2)}_π`. -/
theorem ckern_stepG1InvWith_gaugeParameterReg_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (aC S) hG d.U) :
    ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG (d.gaugeParameterReg hG) d.J) =
      ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d) :=
  ckern_stepG1InvWith_current hU gaugeParameterReg_mem_lieC hJ

variable (hG d) in
/-- **The compressed operators of a step built with the regular gauge parameter are invertible**
at a current `c`: `D^*D + Σ` on the compressed `0`-forms, `G₁(U, c)⁻¹` built with `φ̃` on the
compressed `1`-forms, and `Q G₁(U, c) Q^*` on the compressed functions on the bonds of the
layers.  Then `φ̃`, `G₁(U, c)` and `(Q G₁(U, c) Q^*)ᴰ - 𝖺` built with `φ̃` are compressed inverses,
analytic in the pair; this holds near `(U, c) = (1, 0)` (Supplement `S-prop:current-terms`(c)). -/
structure RegInvertible (c : F1) : Prop where
  /-- The compressed `D^*D + Σ` is invertible. -/
  isUnit_lap_add_sumConst :
    IsUnit (ckern (piF0 hG d.ΩD) (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U + sumConst))
  /-- The compressed `G₁(U, c)⁻¹` built with `φ̃` is invertible. -/
  isUnit_stepG1InvWith :
    IsUnit (ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG (d.gaugeParameterReg hG) c))
  /-- The compressed `Q G₁(U, c) Q^*` built with `φ̃` is invertible. -/
  isUnit_qseq_stepG1With_qseqStar : IsUnit (ckern (piFun hG (LBond S))
    (Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG (d.gaugeParameterReg hG) c ∘ₗ
      QseqStar S d.inN d.log d.U))

end Data

end PairConcrete

end CoreLean
