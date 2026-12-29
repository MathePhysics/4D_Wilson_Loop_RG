module

public import CoreLean.WilsonLoop.Core.HessianDifference
public import CoreLean.WilsonLoop.Core.StepOperators
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The gauge parameter of the step is the pseudo-inverse of `D` on the `𝔤`-valued forms

The gauge parameter `φ_A = (D^T D)⁻¹ D^T A` of Supplement `S-eq:hessian-difference` has two
constructions:

* the real one, `WilsonLoop.gaugeParameter hG U = D⁺`, the Moore–Penrose pseudo-inverse of the
  covariant derivative of the `𝔤`-valued forms at the spacing `1` (`Core/HessianDifference.lean`);
* the complex one of the concrete layer, `PairConcrete.Data.gaugeParameter hG d`, built from
  upstream's `D_U` and its bilinear transpose `D^*_U` at the spacing `a₀`, with the compressed
  Drazin inverse of `D^*_U D_U` (`Core/StepOperators.lean`).

On a pair whose `Ω_D` is the whole lattice and whose configuration has values in `G`, the second
restricted to the `𝔤`-valued `1`-forms is `a₀` times the first, and `Π_D = D φ` is the orthogonal
projection onto the range of `D` there (`PairConcrete.Data.gaugeParameter_valForm1L2`,
`PairConcrete.Data.gaugeProjection_valForm1L2`).  Neither needs `D` to be injective: the Drazin
inverse is natural under every intertwiner (`Module.End.drazinInverse_comp_of_comp_eq`), so that
the Drazin inverse of the complex `D^*_U D_U` read on the `𝔤`-valued forms is that of the real
`D^* D`, and `D⁺ = (D^* D)ᴰ D^*` for every `D` (`LinearMap.pinv_eq_drazinInverse_comp_adjoint`).

The inputs are that the bilinear transpose `D^*_U` of upstream, compressed to the `𝔤`-valued
forms, is the adjoint of `D` (`WilsonLoop.adjoint_covariantDerivative`: the real part of the
bilinear pairing with a Hermitian matrix is the scalar product), and that `D_U` and `D^*_U` keep
the `𝔤`-valued forms at a configuration with values in `G` (`WilsonLoop.Ds1L_mem_lie`), so that
there the compressions are the restrictions.

## Main definitions

* `WilsonLoop.covariantDivergence hG a U`: `D^*_U` on the `𝔤`-valued forms, the compression of
  upstream's `Ds1L`.

## Main statements

* `GaugeGroup.LieSpace.inner_projL2_eq_re_pair0`: `⟨f, proj λ⟩ = Re ⟨val f, λ⟩` on `0`-forms.
* `WilsonLoop.Ds1L_mem_lie`: `D^*_U` keeps the `𝔤`-valued forms at a configuration in `G`.
* `WilsonLoop.adjoint_covariantDerivative`: `D^* = D^*_U` on the `𝔤`-valued forms.
* `PairConcrete.Data.gaugeParameter_valForm1L2`: **the complex `φ` is `a₀ D⁺`** on the
  `𝔤`-valued forms.
* `PairConcrete.Data.gaugeProjection_valForm1L2`: **`Π_D` is the orthogonal projection onto
  `ran D`** on the `𝔤`-valued forms.

## References

* Supplement `S-eq:hessian-difference`, `S-sec:symbols` ("The operators", "Symbols").
* Core `def:differences`, `lem:covariance`(i), `eq:pairing`.
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

namespace GaugeGroup.LieSpace

/-- **The scalar product with a projection of a `0`-form** is the real part of upstream's pairing
at the spacing `1`: `⟨f, proj λ⟩ = Re ⟨val f, λ⟩` (`pair0`), the values of `f` being Hermitian; the
`0`-form version of `inner_projForm1L2`. -/
theorem inner_projL2_eq_re_pair0 [NeZero n] (f : L2 hG (Site n)) (l : Form0 N n) :
    inner ℝ f (projL2 hG (Site n) l) = (pair0 1 (valL2 hG (Site n) f) l).re := by
  rw [inner_projL2]
  simp only [pair0, one_pow, one_mul, Complex.re_sum, traceForm_apply, valL2_apply,
    (isHermitian_val _).eq]

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup SequenceOperators

variable [NeZero n] {U : Config N n}

include hG in
/-- **`D^*_U` keeps the `𝔤`-valued forms** at a configuration with values in `G` and a real
spacing: `(D^*_U A)(x) = a⁻¹ Σ_μ (Ad_{U(x, x - e_μ)} A_μ(x - e_μ) - A_μ(x))`, and `𝔤` is closed
under `Ad(G)`, sums and real multiples.  It generalises upstream's
`BlockFormDirichlet.LayerBump.divergence_mem_lie` (at the spacing of a sequence) to every lattice
and every real spacing. -/
theorem Ds1L_mem_lie (hU : LatticeKappa.IsGField G U) (a : ℝ) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lie) (x : Site n) : Ds1L (a : ℂ) U A x ∈ G.lie := by
  rw [Ds1L_apply]
  refine (lieSubmodule hG).sum_mem fun μ _ ↦ ?_
  change (a : ℂ)⁻¹ • (Ad (U.val ⟨x, μ, false⟩) (A μ (x - unit n μ)) - A μ x) ∈ G.lie
  rw [← Complex.ofReal_inv]
  exact G.smul_mem_lie (hG.sub_mem (G.Ad_mem_lie (hU.val_mem _) (hA _ _)) (hA μ x)) _

variable (U) in
/-- **The covariant divergence `D^*_U` of the `𝔤`-valued forms** (Core `def:differences`(i)):
upstream's `D^*_U` (`SequenceOperators.Ds1L`) at the spacing `a`, compressed to the `𝔤`-valued
`ℓ²` forms.  It is the adjoint of `D_U` (`adjoint_covariantDerivative`), and at a configuration
with values in `G` and a real spacing the restriction of `D^*_U` (`valL2_covariantDivergence`). -/
def covariantDivergence (a : ℂ) :
    LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n) :=
  LieSpace.projL2 hG (Site n) ∘ₗ (Ds1L a U).restrictScalars ℝ ∘ₗ LieSpace.valForm1L2 hG n

/-- **`D^*_U` on the `𝔤`-valued forms is upstream's `D^*_U`** at a configuration with values in
`G` and a real spacing. -/
theorem valL2_covariantDivergence (hU : LatticeKappa.IsGField G U) (a : ℝ)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    LieSpace.valL2 hG (Site n) (covariantDivergence hG U a f) =
      Ds1L (a : ℂ) U (LieSpace.valForm1L2 hG n f) :=
  LieSpace.valL2_projL2_of_mem (Ds1L_mem_lie hG hU a (LieSpace.valForm1L2_apply_mem f))

/-- **`D_U` on the `𝔤`-valued forms is upstream's `D_U`** at a configuration with values in `G`
and a real spacing. -/
theorem valForm1L2_covariantDerivative (hU : LatticeKappa.IsGField G U) (a : ℝ)
    (l : LieSpace.L2 hG (Site n)) :
    LieSpace.valForm1L2 hG n (covariantDerivative hG (a : ℂ) U l) =
      D0L (a : ℂ) U (LieSpace.valL2 hG (Site n) l) :=
  LieSpace.valForm1L2_projForm1L2_of_mem
    (MultiscaleAverages.D0L_mem_lie hG hU a (LieSpace.valL2_apply_mem l))

/-- **`D^*_U` is the adjoint of `D_U` on the `𝔤`-valued forms** (Core `lem:covariance`(i)), at
every configuration and spacing: the compressions by the orthogonal projections onto `𝔤` of
upstream's `D_U` and of its bilinear transpose `D^*_U` (`SequenceOperators.D0L_transpose`) are
adjoint, since the real part of the bilinear pairing with a Hermitian matrix is the scalar product
(`LieSpace.inner_projForm1L2`, `LieSpace.inner_projL2_eq_re_pair0`).  Both sides are of degree `-1`
in the spacing (`D0L_mul_spacing`, `Ds1L_mul_spacing`), which reduces it to the spacing `1` of the
pairings. -/
theorem adjoint_covariantDerivative (a : ℂ) :
    adjoint (covariantDerivative hG a U) = covariantDivergence hG U a := by
  refine ((eq_adjoint_iff _ _).2 fun f l ↦ ?_).symm
  rw [real_inner_comm, covariantDivergence, comp_apply, comp_apply,
    LieSpace.inner_projL2_eq_re_pair0, covariantDerivative, LieSpace.compressForm01L2,
    comp_apply, comp_apply, LieSpace.inner_projForm1L2]
  have hD : D0L a U = a⁻¹ • D0L 1 U := by simpa using D0L_mul_spacing a 1 U
  have hDs : Ds1L a U = a⁻¹ • Ds1L 1 U := by simpa using Ds1L_mul_spacing a 1 U
  rw [restrictScalars_apply, restrictScalars_apply, hD, hDs, LinearMap.smul_apply,
    LinearMap.smul_apply, ← ConcretePairing.pairForm1_apply, map_smul,
    ConcretePairing.pairForm1_symm, ConcretePairing.pairForm1_apply, D0L_apply, pair1_D0]
  change (pairForm0 1 _ (_ • _)).re = _
  rw [map_smul]
  rfl

/-- **The values of `D_U` on the `𝔤`-valued forms** at a configuration with values in `G` and a
real spacing (Core `def:differences`(i)): `(D_U λ)_μ(x) = a⁻¹ (Ad_{U_μ(x)} λ(x + e_μ) - λ(x))`,
with the adjoint action of `G` on `𝔤` (`LieSpace.adIsometry`). -/
theorem ofLp_covariantDerivative_apply (hU : LatticeKappa.IsGField G U) (a : ℝ)
    (l : LieSpace.L2 hG (Site n)) (μ : Fin 4) (x : Site n) :
    (covariantDerivative hG (a : ℂ) U l).ofLp (μ, x) =
      a⁻¹ • (LieSpace.adIsometry hG (hU μ x) (l.ofLp (x + unit n μ)) - l.ofLp x) := by
  apply LieSpace.ext
  rw [← LieSpace.valForm1L2_apply, valForm1L2_covariantDerivative hG hU, D0L_apply]
  simp [D0, Dfw, ← Complex.ofReal_inv, Complex.coe_smul]

/-- **The values of `D^*_U` on the `𝔤`-valued forms** at a configuration with values in `G` and a
real spacing (Core `def:differences`(i)):
`(D^*_U A)(x) = a⁻¹ Σ_μ (Ad_{U_μ(x - e_μ)}⁻¹ A_μ(x - e_μ) - A_μ(x))`. -/
theorem ofLp_covariantDivergence_apply (hU : LatticeKappa.IsGField G U) (a : ℝ)
    (A : LieSpace.L2 hG (Fin 4 × Site n)) (x : Site n) :
    (covariantDivergence hG U a A).ofLp x = a⁻¹ • ∑ μ,
      ((LieSpace.adIsometry hG (hU μ (x - unit n μ))).symm (A.ofLp (μ, x - unit n μ)) -
        A.ofLp (μ, x)) := by
  apply LieSpace.ext
  rw [← LieSpace.valL2_apply, valL2_covariantDivergence hG hU, Ds1L_apply]
  simp [Ds1, Dbw, Config.val, ← Complex.ofReal_inv, Complex.coe_smul, ← Finset.smul_sum,
    Finset.sum_sub_distrib]

end WilsonLoop

namespace PairConcrete.Data

open Lattices SequenceAverages GaugeGroup SequenceOperators CompressedInverse WilsonLoop

variable {S : SeqDom}

local notation "n₀" => SequenceAverages.N0 S

/-- The compression `π` onto the `𝔤^c`-valued forms on the whole lattice fixes the `𝔤`-valued
forms. -/
theorem piF0_univ_valL2 (l : LieSpace.L2 hG (Site n)) :
    piF0 hG Set.univ (LieSpace.valL2 hG (Site n) l) = LieSpace.valL2 hG (Site n) l :=
  funext fun x ↦ by
    simpa [piF0] using
      RelativeAverage.piProj_self hG (G.lie_subset_lieC (LieSpace.valL2_apply_mem l x))

variable {d : Data S N}

/-- **The gauge parameter of the step is `a₀ D⁺` on the `𝔤`-valued forms** (Supplement
`S-eq:hessian-difference`: `φ_A = (D^T D)⁻¹ D^T A`): on a pair whose `Ω_D` is the whole lattice
and whose configuration has values in `G`, the complex `φ` (`gaugeParameter`, with upstream's
`D_U`, `D^*_U` at the spacing `a₀` and the compressed Drazin inverse of `D^*_U D_U`) of a
`𝔤`-valued `1`-form `A` is `a₀` times the pseudo-inverse `D⁺ A` of the covariant derivative of the
`𝔤`-valued forms at the spacing `1` (`WilsonLoop.gaugeParameter`).  `D` need not be injective. -/
theorem gaugeParameter_valForm1L2 (hΩ : d.ΩD = Set.univ) (hU : LatticeKappa.IsGField G d.U)
    (A : LieSpace.L2 hG (Fin 4 × Site n₀)) :
    d.gaugeParameter hG (LieSpace.valForm1L2 hG _ A) =
      aC S • LieSpace.valL2 hG _ (WilsonLoop.gaugeParameter hG d.U A) := by
  set D := covariantDerivative hG 1 d.U
  set g := LieSpace.valL2 hG (Site n₀)
  have hD : D0L (aC S) d.U = (aC S)⁻¹ • D0L 1 d.U := by
    simpa using D0L_mul_spacing (aC S) 1 d.U
  have hDs : Ds1L (aC S) d.U = (aC S)⁻¹ • Ds1L 1 d.U := by
    simpa using Ds1L_mul_spacing (aC S) 1 d.U
  have hgD (l) : LieSpace.valForm1L2 hG _ (D l) = D0L 1 d.U (g l) := by
    simpa using valForm1L2_covariantDerivative hG hU 1 l
  have hgDs (f) : g (adjoint D f) = Ds1L 1 d.U (LieSpace.valForm1L2 hG _ f) := by
    rw [adjoint_covariantDerivative]
    simpa using valL2_covariantDivergence hG hU 1 f
  have hP (l) : piF0 hG d.ΩD (g l) = g l := hΩ ▸ piF0_univ_valL2 hG l
  -- the compressed `D^*_U D_U` read on the `𝔤`-valued forms is `a₀⁻² D^* D`
  have hK : (ckern (piF0 hG d.ΩD) (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U)).restrictScalars ℝ ∘ₗ g =
      g ∘ₗ ((a0 S ^ 2)⁻¹ • (adjoint D ∘ₗ D)) := by
    refine LinearMap.ext fun l ↦ ?_
    have hT : (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U) (g l) =
        (aC S ^ 2)⁻¹ • g (adjoint D (D l)) := by
      rw [comp_apply, hD, hDs, LinearMap.smul_apply, LinearMap.smul_apply, ← hgD, map_smul,
        ← hgDs, smul_smul, ← mul_inv, sq]
    rw [comp_apply, restrictScalars_apply, ckern, LinearMap.add_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, hP, hT, map_smul, hP, LinearMap.sub_apply, one_apply_eq_self, hP,
      sub_self, add_zero, comp_apply, LinearMap.smul_apply, map_smul, ← Complex.coe_smul, aC]
    push_cast
    rw [Function.comp_apply]
  have hdz := Module.End.drazinInverse_apply_of_comp_eq hK
  rw [Module.End.drazinInverse_restrictScalars, Module.End.drazinInverse_smul, inv_inv] at hdz
  have hdz' := hdz (adjoint D A)
  rw [restrictScalars_apply, LinearMap.smul_apply, map_smul] at hdz'
  have hDsA : Ds1L (aC S) d.U (LieSpace.valForm1L2 hG _ A) = (aC S)⁻¹ • g (adjoint D A) := by
    rw [hDs, LinearMap.smul_apply, hgDs]
  -- `φ(val A) = π (ckern)ᴰ (a₀⁻¹ val (D^* A)) = a₀⁻¹ a₀² val ((D^* D)ᴰ D^* A) = a₀ val (D⁺ A)`
  rw [gaugeParameter, comp_apply, cdrazin_apply, hDsA, map_smul, hdz', ← Complex.coe_smul,
    map_smul, map_smul, hP, WilsonLoop.gaugeParameter, pinv_eq_drazinInverse_comp_adjoint,
    comp_apply, smul_smul, aC]
  congr 1
  have ha : (a0 S : ℂ) ≠ 0 := aC_ne S
  push_cast
  field_simp

/-- **`Π_D = D φ` is the orthogonal projection onto `ran D` on the `𝔤`-valued forms**
(Supplement `S-sec:symbols`, "The operators": `Π_D = D (D^T D)⁻¹ D^T`): on a pair whose `Ω_D` is
the whole lattice and whose configuration has values in `G`, the complex `Π_D`
(`gaugeProjection`) of a `𝔤`-valued `1`-form `A` is the orthogonal projection of `A` onto the
range of the covariant derivative of the `𝔤`-valued forms.  It does not depend on the spacing. -/
theorem gaugeProjection_valForm1L2 (hΩ : d.ΩD = Set.univ) (hU : LatticeKappa.IsGField G d.U)
    (A : LieSpace.L2 hG (Fin 4 × Site n₀)) :
    d.gaugeProjection hG (LieSpace.valForm1L2 hG _ A) = LieSpace.valForm1L2 hG _
      ((LinearMap.range (covariantDerivative hG 1 d.U)).starProjection A) := by
  have hD : D0L (aC S) d.U = (aC S)⁻¹ • D0L 1 d.U := by
    simpa using D0L_mul_spacing (aC S) 1 d.U
  rw [gaugeProjection_apply, gaugeParameter_valForm1L2 hG hΩ hU, map_smul, hD,
    LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ (aC_ne S), one_smul]
  have hP := LinearMap.congr_fun (covariantDerivative_comp_gaugeParameter hG d.U) A
  rw [comp_apply] at hP
  change _ = LieSpace.valForm1L2 hG _
    (((LinearMap.range (covariantDerivative hG 1 d.U)).starProjection :
      LieSpace.L2 hG (Fin 4 × Site n₀) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n₀)) A)
  rw [← hP]
  simpa using (valForm1L2_covariantDerivative hG hU 1 _).symm

end PairConcrete.Data

end CoreLean
