module

public import CoreLean.RetainedPotentialGradient
public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# `prop:parameter-field`(vi): covariant operators and gradients

For a complex gauge transformation `u` with values in `G^c`: the projections `π` commute with `Ad_u`
(`piF1_AdF1_site`); `Ad_u` is a linear equivalence of the `𝔤^c`-valued forms (`lieAdEquiv`); the symmetrised operator of a
bilinear form is equivariant under a linear equivalence which preserves the pairing and the form (`symOp_equivariant`);
and the trace gradient of a potential which is invariant near a point is covariant there (`potentialGradient_gauge`):
the steps "the potential, its gradient, and `Δ^{(2)}` of the triple are covariant" of the proof of
`prop:parameter-field`(vi).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **`π` commutes with `Ad_u`** for a gauge transformation with values in `G^c`. -/
theorem piF1_AdF1_site (hG : G.LieInput) {n : ℕ} [NeZero n] (D : Set (Site n)) {u : Site n → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (A : Form1 N n) : piF1 hG D (AdF1 u A) = AdF1 u (piF1 hG D A) := by
  funext μ x
  by_cases hx : x ∈ bondsOf D μ
  · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, AdF1, Set.indicator_of_mem hx]
    exact proj_Ad hG (hu x) _
  · simp [piF1, AdF1, hx, Ad]

/-- **The pairing of `1`-forms is invariant under `Ad_u`.** -/
theorem pairForm1_AdF1_site {n : ℕ} [NeZero n] (a : ℂ) (u : Site n → GLN) (A B : Form1 N n) :
    pairForm1 a (AdF1 u A) (AdF1 u B) = pairForm1 a A B := by
  simp only [pairForm1_apply']
  exact Finset.sum_congr rfl fun μ _ => SFCov.wpair_Ad _ u (A μ) (B μ)

/-- `Ad_u` as a linear equivalence of the `𝔤^c`-valued forms. -/
def lieAdLinear (hG : G.LieInput) {n : ℕ} [NeZero n] {u : Site n → GLN} (hu : ∀ x, u x ∈ G.complexified) :
    lieForms (n := n) hG ≃ₗ[ℂ] lieForms (n := n) hG where
  toFun W := ⟨AdF1 u W.val, fun μ x => GaugeGroup.Ad_mem_lieC hG (hu x) (W.2 μ x)⟩
  invFun W := ⟨AdF1 (fun x => (u x)⁻¹) W.val,
    fun μ x => GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hu x)) (W.2 μ x)⟩
  map_add' W W' := by
    apply Subtype.ext; funext μ x
    simp only [Submodule.coe_add, AdF1, Pi.add_apply, Ad_add]
  map_smul' c W := by
    apply Subtype.ext; funext μ x
    simp only [Submodule.coe_smul, AdF1, Pi.smul_apply, Ad_smul, RingHom.id_apply]
  left_inv W := by
    apply Subtype.ext; funext μ x
    simp only [AdF1, ← Ad_mul, inv_mul_cancel, Ad_one]
  right_inv W := by
    apply Subtype.ext; funext μ x
    simp only [AdF1, ← Ad_mul, mul_inv_cancel, Ad_one]

/-- `Ad_u` as a continuous linear equivalence of the `𝔤^c`-valued forms. -/
def lieAdEquiv (hG : G.LieInput) {n : ℕ} [NeZero n] {u : Site n → GLN} (hu : ∀ x, u x ∈ G.complexified) :
    lieForms (n := n) hG ≃L[ℂ] lieForms (n := n) hG :=
  (lieAdLinear hG hu).toContinuousLinearEquiv

theorem lieAdEquiv_val (hG : G.LieInput) {n : ℕ} [NeZero n] {u : Site n → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (W : lieForms (n := n) hG) : (lieAdEquiv hG hu W).val = AdF1 u W.val := rfl

theorem lieAdEquiv_symm_val (hG : G.LieInput) {n : ℕ} [NeZero n] {u : Site n → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (W : lieForms (n := n) hG) :
    ((lieAdEquiv hG hu).symm W).val = AdF1 (fun x => (u x)⁻¹) W.val := rfl

/-- **The symmetrised operator is equivariant** under a linear equivalence which preserves the pairing and carries the
one form to the other. -/
theorem symOp_equivariant {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {BE : LinearMap.BilinForm ℂ E}
    (hE : BE.Nondegenerate) {β β' : LinearMap.BilinForm ℂ E} (T : E ≃ₗ[ℂ] E) (hT : ∀ x y, BE (T x) (T y) = BE x y)
    (hβ : ∀ x y, β' (T x) (T y) = β x y) (x : E) : symOp BE hE β' (T x) = T (symOp BE hE β x) := by
  have h : symOp BE hE β' (T x) - T (symOp BE hE β x) = 0 := by
    refine hE.1 _ fun y => ?_
    obtain ⟨z, rfl⟩ := T.surjective y
    rw [LinearMap.map_sub₂, symOp_spec, hT, symOp_spec, hβ, hβ, sub_self]
  exact sub_eq_zero.1 h

/-- The values of the trace representative lie in `𝔤^c`. -/
theorem gradRep_mem (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℂ) (μ : Fin 4) (x : Site n)
    (Λ : Form1 N n →L[ℂ] ℂ) : gradRep a hG μ x Λ ∈ G.lieC := by
  simp only [gradRep, LinearMap.coe_mk, AddHom.coe_mk]
  exact (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.smul_mem _ _ (Submodule.coe_mem _))

/-- **The trace gradient of an invariant potential is covariant**: if `f'(Ad_uW) = f(W)` near `A`, then
`∇f'(Ad_uA) = Ad_u∇f(A)`. -/
theorem potentialGradient_gauge (hG : G.LieInput) {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (f f' : lieForms (n := SequenceAverages.N0 S) hG → ℂ)
    (A : lieForms (n := SequenceAverages.N0 S) hG)
    (hff : ∀ᶠ W in 𝓝 A, f' (lieAdEquiv hG hu W) = f W) :
    retainedPotentialGradient hG f' (lieAdEquiv hG hu A) = AdF1 u (retainedPotentialGradient hG f A) := by
  let T := lieAdEquiv hG hu
  -- `f' = f ∘ T⁻¹` near `TA`
  have hev : f' =ᶠ[𝓝 (T A)] f ∘ T.symm := by
    have ht : Tendsto T.symm (𝓝 (T A)) (𝓝 A) := by
      have := T.symm.continuous.tendsto (T A)
      rwa [T.symm_apply_apply] at this
    filter_upwards [ht.eventually hff] with W hW
    rw [Function.comp_apply, ← hW, T.apply_symm_apply]
  have hd : fderiv ℂ f' (T A) = (fderiv ℂ f A).comp (T.symm : _ →L[ℂ] _) := by
    rw [hev.fderiv_eq, T.symm.comp_right_fderiv, T.symm_apply_apply]
  funext i x
  set Y := retainedPotentialGradient hG f A
  have hYmem : ∀ μ z, Y μ z ∈ G.lieC := fun μ z => gradRep_mem hG (aC S) μ z _
  refine gradRep_spec (aC S) hG (aC_ne S) i x _ (fun μ z => GaugeGroup.Ad_mem_lieC hG (hu z) (hYmem μ z))
    fun δ hδ => ?_
  -- the functional at `δ`
  have hpδ : retainedLieProjection hG δ = ⟨δ, hδ⟩ := by
    apply Subtype.ext
    funext μ z
    show (bondsOf Set.univ μ).indicator (fun y => piProj hG (δ μ y)) z = δ μ z
    rw [Set.indicator_of_mem (show z ∈ bondsOf Set.univ μ from ⟨trivial, trivial⟩)]
    exact RelativeAverage.piProj_self hG (hδ μ z)
  rw [ContinuousLinearMap.comp_apply, hpδ, hd, ContinuousLinearMap.comp_apply]
  set δ' : lieForms (n := SequenceAverages.N0 S) hG := T.symm ⟨δ, hδ⟩
  have hδ'p : retainedLieProjection hG δ'.val = δ' := by
    apply Subtype.ext
    funext μ z
    show (bondsOf Set.univ μ).indicator (fun y => piProj hG (δ'.val μ y)) z = δ'.val μ z
    rw [Set.indicator_of_mem (show z ∈ bondsOf Set.univ μ from ⟨trivial, trivial⟩)]
    exact RelativeAverage.piProj_self hG (δ'.2 μ z)
  have h1 := retainedPotential_gradRep_pair hG ((fderiv ℂ f A).comp (retainedLieProjection hG)) δ'
  rw [ContinuousLinearMap.comp_apply, hδ'p] at h1
  change (fderiv ℂ f A) δ' = _
  rw [← h1]
  have hδδ : AdF1 u δ'.val = δ := by
    rw [lieAdEquiv_symm_val]
    funext μ z
    simp only [AdF1, ← Ad_mul, mul_inv_cancel, Ad_one]
  calc pairForm1 (aC S) δ'.val (fun i x => gradRep (aC S) hG i x
        ((fderiv ℂ f A).comp (retainedLieProjection hG)))
      = pairForm1 (aC S) (AdF1 u δ'.val) (AdF1 u Y) := (pairForm1_AdF1_site (aC S) u _ _).symm
    _ = pair1 (aC S) δ (AdF1 u Y) := by rw [hδδ, pairForm1_apply]

end WalkFamilies
end CoreLean
