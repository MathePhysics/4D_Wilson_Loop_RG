module

public import CoreLean.PairDirichletMinimiser
public import CoreLean.WilsonLoop.Core.CompressedInverseRetract

/-!
# Upstream's retained layer inverse is the compressed inverse on the retained bonds

The operators of `def:landau-operators` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) invert
the layer kernel `Q F Q^*` on the functions on the bonds of the layers with values in `𝔤^c`
(`(Q G_π Q^*)^{-1}` of `def:landau-operators`(ii), `(Q G_1 Q^*)^{-1}` of (iv)).  Upstream's Lean
has two versions of this inverse:

* `CompressedInverse.cinv (piFun hG (LBond S)) (Q F Q^*)`, the inverse compressed by the
  projection `π` onto `𝔤^c` at every bond, used by the concrete layer (`PairConcrete.H1`,
  `PairConcrete.Hpi`, our `PairConcrete.blockFormInverse`);
* `WalkLocal.retainedLayerInverseL hG Ω_D U F`, used by the Dirichlet operators on a domain `Ω_D`
  (`WalkLocal.dirichletH1`, `WalkLocal.dirichletHpi`) and by all of upstream's analytic bounds:
  the data are restricted to the bonds with both ends in `Ω_D` (`retainedLayerBonds`), rescaled
  into the Hilbert space `L²(retained bonds; 𝔤^c)`, inverted there by the kernel
  `retainedLayerGreenKernel`, rescaled back and extended by zero.

This file proves that they are the same operator.  For every `Ω_D` the retained layer inverse is
the compressed inverse for the projection `piFunOn hG (retainedLayerBonds S Ω_D)` (the indicator of
the retained bonds times `π`), and the kernel is invertible exactly when that compressed inverse
exists.  On the torus `Ω_D = 𝕋` every bond is retained and the projection is `piFun`, so the two
versions of upstream agree.  The proof goes through the general identity
`CompressedInverse.cinv_eq_comp_ringInverse_comp` (`Core/CompressedInverseRetract.lean`).

## Main definitions

* `CoreLean.SequenceOperators.piFunOn hG s`: the compression of functions on a type onto those
  supported in `s` with values in `𝔤^c`, the indicator of `s` times `π`; `piFun` is the case
  `s = univ` (`piFunOn_univ`), `piF0` the case of sites (`piF0_eq_piFunOn`) and `SFBounds.piB`
  the case of the sites of the determining blocks inside `Ω_D` (`piB_eq_piFunOn`); it is symmetric
  for every weighted pairing (`piFunOn_symm`).

## Main statements

* `CoreLean.WalkLocal.kerLin_retainedLayerGreenKernel`: the kernel operator is `Q F Q^*` read
  through the rescalings of the retained bonds.
* `CoreLean.WalkLocal.isUnit_kerLin_retainedLayerGreenKernel_iff`: the kernel is invertible if and
  only if `Q F Q^*` is invertible on the compressed functions of the retained bonds.
* `CoreLean.WalkLocal.retainedLayerInverseL_eq_cinv`: the retained layer inverse is
  `cinv (piFunOn hG (retainedLayerBonds S Ω_D)) (Q F Q^*)`, for every `Ω_D` and every `F`.
* `CoreLean.WalkLocal.retainedLayerInverseL_univ`,
  `isUnit_kerLin_retainedLayerGreenKernel_univ_iff`: on the torus it is
  `cinv (piFun hG (LBond S)) (Q F Q^*)`, and the kernel is invertible exactly when that inverse
  exists.

## Implementation notes

The rescalings of upstream's layer problem (`retainedLayerScale`: `a_c` and the projection onto
`𝔤^c`; `retainedLayerUnscale`: `a_c^{-3}`) do not present `L²(retained bonds; 𝔤^c)` exactly as the
range of the compression: their composite is the multiplication by `a_c^{-2}`.  The multiplication
by `a_c²` (a private unit) corrects this, which is the form in which
`CompressedInverse.cinv_eq_comp_ringInverse_comp` is stated.

## References

* Core, `def:dirichlet-domain`(i), `def:landau-operators`(ii), (iv).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The compression onto the functions supported in a set -/

namespace SequenceOperators

variable {G : GaugeGroup N} (hG : G.LieInput) {ι : Type*}

/-- **The compression onto the functions supported in `s` with values in `𝔤^c`** (Core,
`def:dirichlet-domain`(i), for functions on any type): the indicator of `s` times the projection
`π` onto `𝔤^c`.  Upstream's `piFun` is the case `s = univ` (`piFunOn_univ`), its `piF0` the case
of the sites of a lattice (`piF0_eq_piFunOn`). -/
def piFunOn (s : Set ι) : Module.End ℂ (ι → Mat) where
  toFun f := s.indicator fun i ↦ piProj hG (f i)
  map_add' f g := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi, proj_add]
  map_smul' c f := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi, proj_smul]

variable {hG}

theorem piFunOn_apply (s : Set ι) (f : ι → Mat) (i : ι) :
    piFunOn hG s f i = s.indicator (fun i ↦ piProj hG (f i)) i :=
  rfl

@[simp]
theorem piFunOn_apply_of_mem {s : Set ι} (f : ι → Mat) {i : ι} (hi : i ∈ s) :
    piFunOn hG s f i = piProj hG (f i) :=
  Set.indicator_of_mem hi (fun i ↦ piProj hG (f i))

@[simp]
theorem piFunOn_apply_of_notMem {s : Set ι} (f : ι → Mat) {i : ι} (hi : i ∉ s) :
    piFunOn hG s f i = 0 :=
  Set.indicator_of_notMem hi (fun i ↦ piProj hG (f i))

theorem piFunOn_idem (s : Set ι) (f : ι → Mat) :
    piFunOn hG s (piFunOn hG s f) = piFunOn hG s f := by
  funext i
  by_cases hi : i ∈ s <;> simp [hi, piProj_idem]

variable (hG ι) in
/-- On the whole type the compression is upstream's `piFun`. -/
@[simp]
theorem piFunOn_univ : piFunOn hG (Set.univ : Set ι) = piFun hG ι := by
  ext f i
  simp [piFun]

variable (hG) in
/-- Upstream's compression of `0`-forms on `Ω_D` is the compression of the functions on the
sites supported in `Ω_D`. -/
theorem piF0_eq_piFunOn {n : ℕ} [NeZero n] (ΩD : Set (Site n)) :
    piF0 hG ΩD = piFunOn hG ΩD :=
  rfl

/-- The compression is symmetric for every weighted pairing `Σ_i w_i tr f(i) g(i)`. -/
theorem piFunOn_symm [NeZero N] [Fintype ι] (s : Set ι) (w : ι → ℂ) (f g : ι → Mat) :
    ConcretePairing.wpair w (piFunOn hG s f) g = ConcretePairing.wpair w f (piFunOn hG s g) := by
  simp only [ConcretePairing.wpair_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s
  · rw [piFunOn_apply_of_mem _ hi, piFunOn_apply_of_mem _ hi, CriticalSequence.ntr_proj_symm hG]
  · simp [hi, ntr]

end SequenceOperators

namespace SFBounds

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)

open scoped Classical in
/-- Upstream's compression of the functions on the sites of the determining blocks is the
compression onto the functions supported in the sites whose blocks lie in `Ω_D`. -/
theorem piB_eq_piFunOn (ΩD : Set (Site (SequenceAverages.N0 S))) :
    piB S hG ΩD = SequenceOperators.piFunOn hG {y | ptOfBP S y ∈ BD S ΩD} := by
  refine LinearMap.ext fun f ↦ funext fun y ↦ ?_
  by_cases hy : ptOfBP S y ∈ BD S ΩD <;> simp [piB, hy]

end SFBounds

/-! ### The retained bonds -/

namespace BlockFormDirichlet

variable (S : SeqDom)

/-- On the torus every bond of the layers is retained. -/
@[simp]
theorem retainedLayerBonds_univ : retainedLayerBonds S Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩

end BlockFormDirichlet

/-! ### The retained layer inverse -/

namespace WalkLocal

open BlockFormDirichlet SequenceOperators ConcretePairing

variable [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
  (ΩD : Set (Tor (ellT S.L S.mT)))

local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U

omit [NeZero N] in
/-- Upstream's linear extension by zero from the retained bonds is `extendLayerData`. -/
theorem retainedLayerExtendL_eq_extendLayerData (ν : retainedLayerBonds S ΩD → Mat) :
    retainedLayerExtendL ΩD ν = extendLayerData S ν := by
  classical
  funext c
  by_cases hc : c ∈ retainedLayerBonds S ΩD <;>
    simp [retainedLayerExtendL, extendLayerData, hc]

/-- The multiplication of `L²(retained bonds; 𝔤^c)` by the square of the spacing `a_c²` of each
bond, which converts the two rescalings of the retained layer problem into a model of the range of
the compression. -/
def spacingSqUnit : (Module.End ℂ (L2 (retainedLayerBonds S ΩD) (lieCE hG)))ˣ where
  val :=
    { toFun := fun μ ↦ WithLp.toLp 2 fun c ↦ (((c.val.ac ^ 2 : ℝ)) : ℂ) • μ.ofLp c
      map_add' := fun μ ν ↦ by ext c; simp [smul_add]
      map_smul' := fun t μ ↦ by ext c; simp [smul_comm t] }
  inv :=
    { toFun := fun μ ↦ WithLp.toLp 2 fun c ↦ (((c.val.ac ^ 2)⁻¹ : ℝ) : ℂ) • μ.ofLp c
      map_add' := fun μ ν ↦ by ext c; simp [smul_add]
      map_smul' := fun t μ ↦ by ext c; simp [smul_comm t] }
  val_inv := LinearMap.ext fun μ ↦ PiLp.ext fun c ↦ by
    change (((c.val.ac ^ 2 : ℝ)) : ℂ) • (((c.val.ac ^ 2)⁻¹ : ℝ) : ℂ) • μ.ofLp c = μ.ofLp c
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ c.val.ac_pos.ne'),
      Complex.ofReal_one, one_smul]
  inv_val := LinearMap.ext fun μ ↦ PiLp.ext fun c ↦ by
    change (((c.val.ac ^ 2)⁻¹ : ℝ) : ℂ) • (((c.val.ac ^ 2 : ℝ)) : ℂ) • μ.ofLp c = μ.ofLp c
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ c.val.ac_pos.ne'),
      Complex.ofReal_one, one_smul]

omit [NeZero N] in
variable {hG ΩD} in
/-- The value of the rescaled layer data, in `ℂ^{N×N}`: `π(a_c ν(c))`, flattened. -/
theorem coe_retainedLayerScale_apply (ν : retainedLayerBonds S ΩD → Mat)
    (c : retainedLayerBonds S ΩD) :
    ((retainedLayerScale hG ν).ofLp c : EN) = flat (piProj hG ((c.val.ac : ℂ) • ν c)) :=
  rfl

omit [NeZero N] in
/-- `r i u = 1` for `r` the rescaled restriction to the retained bonds, `i` the rescaled extension
by zero and `u` the multiplication by `a_c²`. -/
private theorem scale_comp_extend_comp_spacingSq :
    (retainedLayerScaleL hG ∘ₗ retainedLayerRestrictL ΩD) ∘ₗ
        (retainedLayerExtendL ΩD ∘ₗ retainedLayerUnscaleL hG) ∘ₗ
        (spacingSqUnit hG ΩD : Module.End ℂ (L2 (retainedLayerBonds S ΩD) (lieCE hG))) =
      LinearMap.id := by
  refine LinearMap.ext fun μ ↦ PiLp.ext fun c ↦ Subtype.ext ?_
  have hc : (c.val.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c.val.ac_pos.ne'
  have hμ : flat.symm (μ.ofLp c : EN) ∈ G.lieC := (mem_lieCE' hG).1 (μ.ofLp c).property
  change ((retainedLayerScale hG fun p ↦ retainedLayerExtendL ΩD (retainedLayerUnscale hG
    (WithLp.toLp 2 fun c ↦ (((c.val.ac ^ 2 : ℝ)) : ℂ) • μ.ofLp c)) p.val).ofLp c : EN) = μ.ofLp c
  rw [coe_retainedLayerScale_apply, retainedLayerExtendL_eq_extendLayerData]
  simp only [extendLayerData, c.property, ↓reduceDIte, retainedLayerUnscale, Submodule.coe_smul,
    map_smul, smul_smul]
  rw [show (c.val.ac : ℂ) * ((((c.val.ac ^ 3)⁻¹ : ℝ) : ℂ) * (((c.val.ac ^ 2 : ℝ)) : ℂ)) = 1 by
      push_cast; field_simp,
    one_smul, RelativeAverage.piProj_self hG hμ, LinearEquiv.apply_symm_apply]

omit [NeZero N] in
/-- `i u r = Π` for `r`, `i`, `u` as in `scale_comp_extend_comp_spacingSq` and `Π` the compression
onto the functions on the retained bonds with values in `𝔤^c`. -/
private theorem extend_comp_spacingSq_comp_scale :
    (retainedLayerExtendL ΩD ∘ₗ retainedLayerUnscaleL hG) ∘ₗ
        (spacingSqUnit hG ΩD : Module.End ℂ (L2 (retainedLayerBonds S ΩD) (lieCE hG))) ∘ₗ
        (retainedLayerScaleL hG ∘ₗ retainedLayerRestrictL ΩD) =
      piFunOn hG (retainedLayerBonds S ΩD) := by
  classical
  refine LinearMap.ext fun ν ↦ funext fun c ↦ ?_
  change retainedLayerExtendL ΩD (retainedLayerUnscale hG (WithLp.toLp 2 fun p ↦
    (((p.val.ac ^ 2 : ℝ)) : ℂ) • (retainedLayerScale hG fun q ↦ ν q.val).ofLp p)) c = _
  rw [retainedLayerExtendL_eq_extendLayerData]
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · have ha : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c.ac_pos.ne'
    rw [piFunOn_apply_of_mem _ hc]
    simp only [extendLayerData, hc, ↓reduceDIte, retainedLayerUnscale, Submodule.coe_smul,
      coe_retainedLayerScale_apply, map_smul, LinearEquiv.symm_apply_apply, proj_smul, smul_smul]
    rw [show (((c.ac ^ 3)⁻¹ : ℝ) : ℂ) * ((((c.ac ^ 2 : ℝ)) : ℂ) * (c.ac : ℂ)) = 1 by
      push_cast; field_simp, one_smul]
  · rw [piFunOn_apply_of_notMem _ hc, extendLayerData_zero S _ hc]

/-- **The kernel operator of the retained layer problem** is `Q F Q^*` read through the rescalings
of the retained bonds: `μ ↦ π(a_c (Q F Q^* (ext a^{-3}μ))(c))` at the retained bonds `c`. -/
theorem kerLin_retainedLayerGreenKernel (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) :
    kerLin (retainedLayerGreenKernel hG U F (ΩD := ΩD)) =
      (retainedLayerScaleL hG ∘ₗ retainedLayerRestrictL ΩD) ∘ₗ (Q[U] ∘ₗ F ∘ₗ Qs[U]) ∘ₗ
        (retainedLayerExtendL ΩD ∘ₗ retainedLayerUnscaleL hG) := by
  refine LinearMap.ext fun μ ↦ PiLp.ext fun c ↦ ?_
  change (kerApply _ μ).ofLp c = _
  rw [retainedLayerGreenKernel_apply]
  simp only [LinearMap.comp_apply, retainedLayerExtendL_eq_extendLayerData]
  rfl

/-- **The retained layer kernel is invertible if and only if `Q F Q^*` is invertible on the
compressed functions of the retained bonds**, those supported in the retained bonds with values in
`𝔤^c`. -/
theorem isUnit_kerLin_retainedLayerGreenKernel_iff (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) :
    IsUnit (kerLin (retainedLayerGreenKernel hG U F (ΩD := ΩD))) ↔
      IsUnit (ckern (piFunOn hG (retainedLayerBonds S ΩD)) (Q[U] ∘ₗ F ∘ₗ Qs[U])) := by
  rw [kerLin_retainedLayerGreenKernel, isUnit_ckern_iff_isUnit_comp (spacingSqUnit hG ΩD)
    (scale_comp_extend_comp_spacingSq hG ΩD) (extend_comp_spacingSq_comp_scale hG ΩD)]

/-- **Upstream's retained layer inverse is the compressed inverse on the retained bonds**: for every
Dirichlet domain `Ω_D`, background `U` and fine operator `F`, `retainedLayerInverseL hG Ω_D U F` is
`cinv Π (Q F Q^*)` for the compression `Π = piFunOn hG (retainedLayerBonds S Ω_D)` onto the
functions supported in the bonds with both ends in `Ω_D`, with values in `𝔤^c` (both sides are `0`
when the inverse does not exist, `isUnit_kerLin_retainedLayerGreenKernel_iff`). -/
theorem retainedLayerInverseL_eq_cinv (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) :
    retainedLayerInverseL hG ΩD U F =
      cinv (piFunOn hG (retainedLayerBonds S ΩD)) (Q[U] ∘ₗ F ∘ₗ Qs[U]) := by
  rw [cinv_eq_comp_ringInverse_comp (spacingSqUnit hG ΩD) (scale_comp_extend_comp_spacingSq hG ΩD)
    (extend_comp_spacingSq_comp_scale hG ΩD), ← kerLin_retainedLayerGreenKernel]
  rfl

/-- **On the torus the retained layer inverse is the concrete layer's compressed inverse**
`cinv (piFun hG (LBond S)) (Q F Q^*)`, the compressed inverse in which `PairConcrete.Hpi`,
`PairConcrete.H1` and `PairConcrete.blockFormInverse` are written. -/
theorem retainedLayerInverseL_univ (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) :
    retainedLayerInverseL hG Set.univ U F = cinv (piFun hG (LBond S)) (Q[U] ∘ₗ F ∘ₗ Qs[U]) := by
  rw [retainedLayerInverseL_eq_cinv, retainedLayerBonds_univ, piFunOn_univ]

/-- On the torus the retained layer kernel is invertible if and only if `Q F Q^*` is invertible on
the functions on the bonds of the layers with values in `𝔤^c`. -/
theorem isUnit_kerLin_retainedLayerGreenKernel_univ_iff (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) :
    IsUnit (kerLin (retainedLayerGreenKernel hG U F (ΩD := Set.univ))) ↔
      IsUnit (ckern (piFun hG (LBond S)) (Q[U] ∘ₗ F ∘ₗ Qs[U])) := by
  rw [isUnit_kerLin_retainedLayerGreenKernel_iff, retainedLayerBonds_univ, piFunOn_univ]

end WalkLocal

end CoreLean
