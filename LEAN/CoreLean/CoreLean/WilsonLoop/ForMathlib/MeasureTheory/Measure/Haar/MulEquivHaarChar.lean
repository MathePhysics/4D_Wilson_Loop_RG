module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.ContinuousMonoidHom

@[expose] public section

/-!
# The Haar scalar factor of a continuous isomorphism between two groups

A continuous isomorphism `e : G ≃ₜ* H` of locally compact groups carries a Haar measure `μ` on
`G` to a Haar measure on `H`, so to a constant multiple of a given Haar measure `ν` there
(uniqueness of Haar measure).  The constant is the *Haar scalar factor* of `e` relative to `μ` and
`ν`: `ν (e '' s) = c μ s`.  For `G = H` and `ν = μ` it is Mathlib's `mulEquivHaarChar e`
(`ContinuousMulEquiv.haarScalarFactor_self_eq_mulEquivHaarChar`), which does not depend on `μ`;
between two different groups it depends on the two measures.  It is what a change of variables
`x = Φ(x', y)` from a product `E' × F` to a space `E` needs, and it is the modulus `|det e|` of a
linear equivalence of real vector spaces
(`ContinuousLinearEquiv.coe_addHaarScalarFactor_self_eq_abs_det`).

## Main definitions

* `ContinuousMulEquiv.haarScalarFactor e μ ν`: the factor `c` with `ν.map e.symm = c • μ`, i.e.
  `ν (e '' s) = c μ s`.  The measures default to `volume`.  The additive version is
  `ContinuousAddEquiv.addHaarScalarFactor`.

## Main statements

* `ContinuousMulEquiv.map_symm_eq_haarScalarFactor_smul`,
  `ContinuousMulEquiv.map_eq_inv_haarScalarFactor_smul`,
  `ContinuousMulEquiv.measure_image_eq_haarScalarFactor_mul`: the defining identities, and
  `ContinuousMulEquiv.haarScalarFactor_eq_of_map_symm`, the characterisation by them.
* `ContinuousMulEquiv.integral_comp_eq_inv_haarScalarFactor_smul`: the change of variables
  `∫ f(e x) dμ(x) = c⁻¹ ∫ f dν`; `ContinuousMulEquiv.integrable_comp_iff`.
* `ContinuousMulEquiv.haarScalarFactor_trans`, `ContinuousMulEquiv.haarScalarFactor_symm`,
  `ContinuousMulEquiv.haarScalarFactor_refl`, `ContinuousMulEquiv.haarScalarFactor_prodCongr`,
  `MeasureTheory.MeasurePreserving.haarScalarFactor_eq_one`: the factor is multiplicative and is
  `1` on measure-preserving isomorphisms.
* `ContinuousMulEquiv.haarScalarFactor_self_eq_mulEquivHaarChar`: the bridge to
  `MeasureTheory.mulEquivHaarChar`.

## Implementation notes

As in Mathlib's `mulEquivHaarChar`, the measures are assumed regular, so that a Haar measure is
determined by the scalar factor (`MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular`);
on second-countable locally compact groups, for instance finite-dimensional real vector spaces and
their subspaces, every Haar measure is regular.  The name overloads
`MeasureTheory.Measure.haarScalarFactor μ' μ`, the scalar between two Haar measures on one group:
`e.haarScalarFactor μ ν` is `Measure.haarScalarFactor (ν.map e.symm) μ`.  A Mathlib candidate, for
`Mathlib/MeasureTheory/Measure/Haar/MulEquivHaarChar.lean`.  The name *Jacobian* is avoided:
Mathlib reserves it for the derivative matrix.

## References

* [WL] `lem:zero-coupling-family` (proof): the factor `∏_c |det(L q_c)|` of the map
  `B ↦ (B̃, μ)`.
-/

open MeasureTheory Measure
open scoped ENNReal NNReal

noncomputable section

namespace ContinuousMulEquiv

variable {G H K : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]

/-- **The Haar scalar factor of a continuous isomorphism** `e : G ≃ₜ* H`, relative to Haar
measures `μ` on `G` and `ν` on `H`: the factor `c` with `ν.map e.symm = c • μ`, that is
`ν (e '' s) = c μ s` (`ContinuousMulEquiv.measure_image_eq_haarScalarFactor_mul`).  For `G = H`
and `ν = μ` it is `mulEquivHaarChar e`.  The measures default to `volume`.  It overloads
`MeasureTheory.Measure.haarScalarFactor`, the scalar between two Haar measures on one group: it is
`Measure.haarScalarFactor (ν.map e.symm) μ`. -/
@[to_additive /-- **The Haar scalar factor of a continuous additive isomorphism** `e : G ≃ₜ+ H`,
relative to additive Haar measures `μ` on `G` and `ν` on `H`: the factor `c` with
`ν.map e.symm = c • μ`, that is `ν (e '' s) = c μ s`
(`ContinuousAddEquiv.measure_image_eq_addHaarScalarFactor_mul`).  For `G = H` and `ν = μ` it is
`addEquivAddHaarChar e`; for a linear equivalence of real vector spaces, `|det e|`.  The measures
default to `volume`. -/]
def haarScalarFactor (e : G ≃ₜ* H) (μ : Measure G := by volume_tac)
    (ν : Measure H := by volume_tac) [μ.IsHaarMeasure] [ν.IsHaarMeasure] : ℝ≥0 :=
  Measure.haarScalarFactor (ν.map e.symm) μ

variable (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure]

/-- The Haar scalar factor is positive. -/
@[to_additive /-- The Haar scalar factor is positive. -/]
theorem haarScalarFactor_pos : 0 < e.haarScalarFactor μ ν :=
  haarScalarFactor_pos_of_isHaarMeasure _ _

/-- The Haar scalar factor is nonzero. -/
@[to_additive /-- The Haar scalar factor is nonzero. -/]
theorem haarScalarFactor_ne_zero : e.haarScalarFactor μ ν ≠ 0 :=
  (e.haarScalarFactor_pos μ ν).ne'

variable [LocallyCompactSpace G]

/-- **The defining identity of the Haar scalar factor**: `ν.map e.symm = c • μ`. -/
@[to_additive map_symm_eq_addHaarScalarFactor_smul
/-- **The defining identity of the Haar scalar factor**: `ν.map e.symm = c • μ`. -/]
theorem map_symm_eq_haarScalarFactor_smul [μ.Regular] [ν.Regular] :
    ν.map e.symm = e.haarScalarFactor μ ν • μ :=
  haveI : (ν.map e.symm).Regular := Regular.map e.symm.toHomeomorph
  isMulLeftInvariant_eq_smul_of_regular _ _

/-- **The Haar scalar factor is characterised by its defining identity**: if
`ν.map e.symm = c • μ`, then `c` is the factor. -/
@[to_additive /-- **The Haar scalar factor is characterised by its defining identity**: if
`ν.map e.symm = c • μ`, then `c` is the factor. -/]
theorem haarScalarFactor_eq_of_map_symm {c : ℝ≥0} (h : ν.map e.symm = c • μ) :
    e.haarScalarFactor μ ν = c := by
  simp only [haarScalarFactor, h, haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul,
    mul_one]

/-- **The Haar scalar factor is the factor by which `e` scales measures**:
`ν (e '' s) = c μ s`. -/
@[to_additive measure_image_eq_addHaarScalarFactor_mul
/-- **The Haar scalar factor is the factor by which `e` scales measures**:
`ν (e '' s) = c μ s`. -/]
theorem measure_image_eq_haarScalarFactor_mul [μ.Regular] [ν.Regular] (s : Set G) :
    ν (e '' s) = e.haarScalarFactor μ ν * μ s := by
  rw [← nnreal_smul_coe_apply, ← smul_apply, ← e.map_symm_eq_haarScalarFactor_smul μ ν]
  change ν (e '' s) = Measure.map e.toHomeomorph.toMeasurableEquiv.symm ν s
  rw [MeasurableEquiv.map_apply]
  exact congrArg ν (e.toHomeomorph.image_eq_preimage_symm s)

/-- **The image of `μ` under `e`** is `c⁻¹ • ν`. -/
@[to_additive map_eq_inv_addHaarScalarFactor_smul
/-- **The image of `μ` under `e`** is `c⁻¹ • ν`. -/]
theorem map_eq_inv_haarScalarFactor_smul [μ.Regular] [ν.Regular] :
    μ.map e = (e.haarScalarFactor μ ν)⁻¹ • ν := by
  have h := congrArg (Measure.map e) (e.map_symm_eq_haarScalarFactor_smul μ ν)
  rw [Measure.map_smul _ (map_continuous e).measurable.aemeasurable,
    Measure.map_map (map_continuous e).measurable (map_continuous e.symm).measurable,
    e.self_comp_symm, Measure.map_id] at h
  calc μ.map e = (e.haarScalarFactor μ ν)⁻¹ • (e.haarScalarFactor μ ν • μ.map e) := by
        rw [smul_smul, inv_mul_cancel₀ (e.haarScalarFactor_ne_zero μ ν), one_smul]
    _ = (e.haarScalarFactor μ ν)⁻¹ • ν := by rw [← h]

/-- **The change of variables** `∫ f(e x) dμ(x) = c⁻¹ ∫ f dν`. -/
@[to_additive integral_comp_eq_inv_addHaarScalarFactor_smul
/-- **The change of variables** `∫ f(e x) dμ(x) = c⁻¹ ∫ f dν`. -/]
theorem integral_comp_eq_inv_haarScalarFactor_smul [μ.Regular] [ν.Regular] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : H → E) :
    ∫ x, f (e x) ∂μ = ((e.haarScalarFactor μ ν : ℝ))⁻¹ • ∫ y, f y ∂ν := by
  rw [show (fun x ↦ f (e x)) = fun x ↦ f (e.toHomeomorph.toMeasurableEquiv x) from rfl,
    ← integral_map_equiv,
    show (e.toHomeomorph.toMeasurableEquiv : G → H) = e from rfl,
    e.map_eq_inv_haarScalarFactor_smul μ ν, integral_smul_nnreal_measure, NNReal.smul_def,
    NNReal.coe_inv]

/-- `f ∘ e` is `μ`-integrable if and only if `f` is `ν`-integrable. -/
@[to_additive /-- `f ∘ e` is `μ`-integrable if and only if `f` is `ν`-integrable. -/]
theorem integrable_comp_iff [μ.Regular] [ν.Regular] {E : Type*} [NormedAddCommGroup E]
    {f : H → E} :
    Integrable (fun x ↦ f (e x)) μ ↔ Integrable f ν := by
  rw [show (fun x ↦ f (e x)) = f ∘ e.toHomeomorph.toMeasurableEquiv from rfl,
    ← integrable_map_equiv, show (e.toHomeomorph.toMeasurableEquiv : G → H) = e from rfl,
    e.map_eq_inv_haarScalarFactor_smul μ ν, ENNReal.smul_def,
    integrable_smul_measure (by simp [e.haarScalarFactor_ne_zero μ ν]) (by simp)]

/-- The Haar scalar factor of the identity is `1`. -/
@[to_additive (attr := simp) /-- The Haar scalar factor of the identity is `1`. -/]
theorem haarScalarFactor_refl : (ContinuousMulEquiv.refl G).haarScalarFactor μ μ = 1 :=
  haarScalarFactor_eq_of_map_symm _ _ _ (by rw [one_smul]; exact Measure.map_id)

/-- **The Haar scalar factor is multiplicative**: `c(e₁ ≫ e₂) = c(e₁) c(e₂)`. -/
@[to_additive /-- **The Haar scalar factor is multiplicative**: `c(e₁ ≫ e₂) = c(e₁) c(e₂)`. -/]
theorem haarScalarFactor_trans [μ.Regular] [ν.Regular] (e₁ : K ≃ₜ* G) (e₂ : G ≃ₜ* H)
    (ρ : Measure K) [ρ.IsHaarMeasure] [ρ.Regular] [LocallyCompactSpace K] :
    (e₁.trans e₂).haarScalarFactor ρ ν = e₁.haarScalarFactor ρ μ * e₂.haarScalarFactor μ ν := by
  refine haarScalarFactor_eq_of_map_symm _ _ _ ?_
  rw [show ((e₁.trans e₂).symm : H → K) = e₁.symm ∘ e₂.symm from rfl,
    ← Measure.map_map (map_continuous e₁.symm).measurable (map_continuous e₂.symm).measurable,
    map_symm_eq_haarScalarFactor_smul e₂ μ,
    Measure.map_smul _ (map_continuous e₁.symm).measurable.aemeasurable,
    map_symm_eq_haarScalarFactor_smul e₁ ρ,
    smul_smul, mul_comm]

/-- The Haar scalar factor of the inverse is the inverse of the Haar scalar factor. -/
@[to_additive /-- The Haar scalar factor of the inverse is the inverse of the Haar scalar
factor. -/]
theorem haarScalarFactor_symm [LocallyCompactSpace H] [μ.Regular] [ν.Regular] :
    e.symm.haarScalarFactor ν μ = (e.haarScalarFactor μ ν)⁻¹ := by
  have h := haarScalarFactor_trans μ ν e.symm e ν
  rw [symm_trans_self, haarScalarFactor_refl] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- **The Haar scalar factor of a product of isomorphisms** is the product of the factors. -/
@[to_additive addHaarScalarFactor_prodCongr
/-- **The Haar scalar factor of a product of isomorphisms** is the product of the
factors. -/]
theorem haarScalarFactor_prodCongr [SecondCountableTopology G] {G' H' : Type*} [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] [MeasurableSpace G'] [BorelSpace G']
    [LocallyCompactSpace G'] [SecondCountableTopology G'] [Group H'] [TopologicalSpace H']
    [IsTopologicalGroup H'] [MeasurableSpace H'] [BorelSpace H'] (e' : G' ≃ₜ* H')
    [LocallyCompactSpace H'] [SecondCountableTopology H'] (μ' : Measure G') (ν' : Measure H')
    [μ'.IsHaarMeasure] [ν'.IsHaarMeasure] [LocallyCompactSpace H] [SecondCountableTopology H] :
    (e.prodCongr e').haarScalarFactor (μ.prod μ') (ν.prod ν') =
      e.haarScalarFactor μ ν * e'.haarScalarFactor μ' ν' := by
  refine haarScalarFactor_eq_of_map_symm _ _ _ ?_
  rw [prodCongr_symm, coe_prodCongr,
    ← map_prod_map _ _ (map_continuous e.symm).measurable (map_continuous e'.symm).measurable,
    map_symm_eq_haarScalarFactor_smul e μ, map_symm_eq_haarScalarFactor_smul e' μ',
    prod_smul_left, prod_smul_right, smul_smul, mul_comm]

/-- **For an automorphism, the Haar scalar factor is `mulEquivHaarChar`**, whatever the Haar
measure `μ`. -/
@[to_additive /-- **For an automorphism, the Haar scalar factor is `addEquivAddHaarChar`**,
whatever the additive Haar measure `μ`. -/]
theorem haarScalarFactor_self_eq_mulEquivHaarChar (e : G ≃ₜ* G) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] : e.haarScalarFactor μ μ = mulEquivHaarChar e := by
  refine haarScalarFactor_eq_of_map_symm _ _ _ ?_
  have h := congrArg (Measure.map e.symm) (mulEquivHaarChar_smul_map μ e)
  rw [Measure.map_smul _ (map_continuous e.symm).measurable.aemeasurable,
    Measure.map_map (map_continuous e.symm).measurable (map_continuous e).measurable,
    e.symm_comp_self, Measure.map_id] at h
  exact h.symm

end ContinuousMulEquiv

namespace MeasureTheory.MeasurePreserving

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {e : G ≃ₜ* H} {μ : Measure G} {ν : Measure H} [μ.IsHaarMeasure] [ν.IsHaarMeasure]

/-- A measure-preserving continuous isomorphism has Haar scalar factor `1`. -/
@[to_additive addHaarScalarFactor_eq_one
/-- A measure-preserving continuous additive isomorphism has Haar scalar
factor `1`. -/]
theorem haarScalarFactor_eq_one (he : MeasurePreserving e μ ν) : e.haarScalarFactor μ ν = 1 := by
  refine e.haarScalarFactor_eq_of_map_symm _ _ ?_
  rw [one_smul]
  exact (he.symm e.toHomeomorph.toMeasurableEquiv).map_eq

end MeasureTheory.MeasurePreserving
