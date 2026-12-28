module

public import CoreLean.WilsonLoop.Core.UnitCovariance
public import CoreLean.WilsonLoop.Core.UnitFormBridge
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.NonsingularInverse
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity

/-!
# Our covariance of the unit lattice and upstream's matrices

Two formalisations of the covariance of the unit lattice and of its Gaussian measure (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`(iii)) meet in the step of the Core:

* ours, coordinate-free (`Core/UnitCovariance.lean`): the real quadratic form
  `unitRealForm hG d T : B̃ ↦ Re ⟨C B̃, Δ^{(n)} C B̃⟩` on the functions `T → 𝔤` on a finite set `T`
  of bonds, its operator `unitGamma` (`Γ_T`), its inverse `unitCovariance` (`C^{(n)}`) and its
  Gaussian measure `unitGaussian` (`μ_{C^{(n)}}`), `C = d.proj` the map of `def:unit-average`(iii);
* upstream's, in coordinates (`RetainedUnitCovariance.lean`): on the index type
  `Idx hG S n σ Λ = 𝖻^*(Λ) × {orthonormal basis of 𝔤}`, the complex matrix `GamC` of the form at
  the fields `fld i = δ_{b_i}(e_{a_i})`, its real part `GamR`, the inverse `covU = GamC⁻¹`, and
  the Gaussian measure `gaussU` of `GamR`, built from upstream's `unitBil` and its map
  `CoordSetting.Cmap` of `def:unit-average`(iii).

This file identifies them.  Upstream's `𝖻^*(Λ)`, transported to the unit lattice of `T^{(n+1)}`, is
the set `bStarLUnit` of bonds, and upstream's coordinates are orthonormal coordinates
`unitCoords` of the functions on it with values in `𝔤`, those of upstream's orthonormal basis
`RetainedUnit.hsBasis hG` (`LieSpace.hsOrthonormalBasis`).  In these coordinates, at the data
`UnitFormData.ofSeqDom` of a step and a coordinate setting `σ` of these data
(`CoordSetting.IsUnitFormSetting`):

* upstream's `C` is our `d.proj` (`CoordSetting.IsUnitFormSetting.cast_Cmap_eq_proj`);
* `GamC` is the matrix of our complex form `unitForm` at `C B̃` (`GamC_eq_unitForm`), and
  `GamR` that of `unitRealForm`, which is the matrix of `Γ_T` (`GamR_eq_toMatrix'`,
  `GamR_eq_toMatrix'_unitGamma`);
* `GamR⁻¹` is the matrix of `C^{(n)}` (`toMatrix'_unitCovariance_eq_inv_GamR`), `covU` its
  complexification where `GamC` is real (`covU_eq_map_toMatrix'_unitCovariance`), and, where the
  form is positive definite, **upstream's Gaussian measure `gaussU` is the image of ours**
  (`map_unitGaussian_eq_gaussU`).

## Main definitions

* `CoreLean.RetainedUnit.bStarLUnit S n hn σ Λ`: upstream's `𝖻^*(Λ)` as a set of bonds of
  the unit lattice of `T^{(n+1)}`; `bStarLEquiv` the bijection of the two.
* `CoreLean.RetainedUnit.unitCoords hG S n hn σ Λ`: upstream's coordinates of the functions on
  `bStarLUnit` with values in `𝔤`, a real linear equivalence with `Idx hG S n σ Λ → ℝ`.

## Main statements

* `CoreLean.RetainedUnit.cast_Cmap_eq_unitProj`: upstream's `C` is our `unitProj` at the reference
  configuration of `σ`, where its loops at the coarse bonds lie in the ball;
  `CoordSetting.IsUnitFormSetting.cast_Cmap_eq_proj`: it is `d.proj` of the data of a step;
  `CoordSetting.IsUnitFormSetting.unitQ_config_apply_eq_Qt`: upstream's `Q̃` is `Q̃` of the data.
* `CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.Cmap_fld_apply_of_notMem_bO`: where
  upstream's `𝖻^*(Λ)` lies in `𝖻(𝒪)`, `C δ_{b_i}(e_{a_i})` vanishes off `𝖻(𝒪)`;
  `mem_bO_of_mem_bStarL_of_bset`, `mem_bO_of_mem_bStarL_of_subset`: this holds where
  `σ.bset ⊆ 𝖻(𝒪)` (in a step) and where `Λ ⊆ 𝒪` (the Core's `Λ`).
* `CoreLean.RetainedUnit.isOrthonormalCoords_unitCoords`, `lieForm_unitCoords_symm`: the
  coordinates are orthonormal, and the field of the coordinates `x` is upstream's `Bfld x`;
  `toMatrix'_unitCoords_conj_apply`: the entries of the matrix of an operator in the coordinates
  are the entries of its kernels in upstream's orthonormal basis of `𝔤`;
  `norm_blockKernel_le_of_abs_toMatrix'_unitCoords_le`: a bound on these entries bounds the
  kernel; `toMatrix'_unitCovariance_eq_inv`: the matrix of `C^{(n)}` is the inverse of that of
  `Γ`; `dinf_bStarLEquiv_symm`: the transport of the bonds preserves the distance.
* `CoreLean.RetainedUnit.GamC_eq_unitForm`, `GamR_eq_toMatrix'`, `GamR_eq_toMatrix'_unitGamma`,
  `posDef_GamR_iff`, `toMatrix'_unitCovariance_eq_inv_GamR`,
  `covU_eq_map_toMatrix'_unitCovariance`, `map_unitGaussian_eq_gaussU`: the matrices and the
  Gaussian measure, under the hypotheses of `WilsonLoop.unitForm_ofSeqDom`; the same in
  `CoreLean.PairConcrete.Data.AgreesWithHolomorphic`.

## Implementation notes

* **Hypotheses.**  The bridge holds under the hypotheses of the bridge of the forms
  (`WilsonLoop.unitForm_ofSeqDom`: the operators `(Q G_1 Q^*)^{-1} - 𝖺`, `H_1` of our pair are
  those of upstream's pair of the torus, and `σ` is a coordinate setting of the data), at
  upstream's `Ω_D = 𝕋`, and under `bStarL S n σ Λ ⊆ 𝖻(𝒪)` (`hΛ`): the bridge of the forms
  compares them on the forms supported on `𝖻(𝒪)`, and `C δ_{b_i}(e_{a_i})` is supported on
  `{b_i} ∪ {b_0(c)}`, the central bonds lying in `𝖻(𝒪)` (`IsUnitFormSetting.central_mem`).  `hΛ`
  holds in a step, where `σ.bset = 𝖻(𝒪)` (`retained_unit_linearising_step`,
  `mem_bO_of_mem_bStarL_of_bset`), and for the Core's `Λ ⊂ 𝒪` (`mem_bO_of_mem_bStarL_of_subset`).
* **Total definitions.**  `formCovariance` and Mathlib's matrix inverse are both `Ring.inverse`,
  zero where the operator is not invertible, so the matrix of `C^{(n)}` is `GamR⁻¹` for every
  form; only the Gaussian measures need the positivity.
* **Symmetrisation.**  `GamC` is the symmetrisation of upstream's `unitBil`, which is our
  `unitForm` (`WilsonLoop.unitForm_ofSeqDom`), so the matrices agree entrywise, with no symmetry of
  `unitBil` needed.
* **Real pairs.**  `GamR` is the real part of `GamC`, and our `unitRealForm` the real part of our
  form; they agree at every pair.  `covU` is the inverse of the complex matrix; it is the
  complexification of the matrix of `C^{(n)}` where `GamC` is real.

## References

* Core, `def:unit-average`(iii), `def:coordinate-setting`, `def:step-setting`, `def:unit-form`(iii),
  `def:unit-walks`(iii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge GaugeGroup

namespace RetainedUnit

open WilsonLoop

/-! ### Upstream's `C` and ours -/

section Cmap

variable {G : GaugeGroup N} {r₀ : ℝ} {h m k j : ℕ} (σ : CoordSetting G r₀ h m k j)

/-- The restriction to `𝖻'^*` fixes the forms supported on `𝖻'^*`. -/
theorem CoordSetting.restrictStar_eq_self {X : Form1 N (nn h m k j)}
    (hX : ∀ b ∉ σ.bStar, X b.1 b.2 = 0) : σ.restrictStar X = X := by
  classical
  funext ν z
  by_cases hb : (ν, z) ∈ σ.bStar
  · simp [CoordSetting.restrictStar, hb]
  · simp [CoordSetting.restrictStar, hb, hX _ hb]

end Cmap

section Step

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {r₀ r : ℝ}
  (e : nn (hS S) S.mT S.k n = S.L * nn (hS S) S.mT S.k (n + 1))

/-- **Upstream's `Q̃` at a coarse bond is ours** (Core, `def:unit-average`(i)): where the loops of
`σ.Vref` at `c` lie strictly inside the ball of radius `r`, `(Q̃ X)(c)` of the configuration
`σ.Vref`, transported to the unit lattice, is upstream's `σ.Qt X c`. -/
theorem unitQ_cast_apply_eq_Qt (hn : n < S.k) (σ : CoordSetting G r₀ (hS S) S.mT S.k n)
    {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))}
    (hV : (σ.Vref.cast e).AvgLoopsLtAt r S.L c.1 c.2) (X : Form1 N (nn (hS S) S.mT S.k n)) :
    unitQ r S.L (σ.Vref.cast e) (Form1.cast e X) c.1 c.2 = σ.Qt X c := by
  rw [unitQ_apply_eq_Qpl S.L_odd hV, scaleSite_eq_cast_up hn e, ← hS_eq_div_two,
    RelativeAverage.Qpl_cast]
  rfl

/-- **Upstream's `C` is our `unitProj`** (Core, `def:unit-average`(iii)): where the loops of
`σ.Vref` at the coarse bonds of `σ` lie strictly inside the ball of radius `r`, `σ.Cmap X`,
transported to the unit lattice, is `C = 1 - h L Q̃` of the configuration `σ.Vref` and the coarse
bonds of `σ`, at the restriction of `X` to `𝖻'^*`. -/
theorem cast_Cmap_eq_unitProj (hn : n < S.k) (σ : CoordSetting G r₀ (hS S) S.mT S.k n)
    (hV : ∀ c ∈ σ.cset, (σ.Vref.cast e).AvgLoopsLtAt r S.L c.1 c.2)
    (X : Form1 N (nn (hS S) S.mT S.k n)) :
    Form1.cast e (σ.Cmap X) =
      unitProj r S.L (σ.Vref.cast e) σ.cset (Form1.cast e (σ.restrictStar X)) := by
  rw [CoordSetting.Cmap, ← Form1.castₗ_apply, map_sub, Form1.castₗ_apply, Form1.castₗ_apply,
    cast_hmap_eq_unitH e hn σ hV, unitProj_apply]
  refine congrArg (_ - ·) (unitH_congr fun c hc ↦ ?_)
  rw [Pi.smul_apply, Pi.smul_apply, unitQ_cast_apply_eq_Qt e hn σ (hV c hc),
    show ((S.L : ℕ) : ℂ) = ((2 * hS S + 1 : ℕ) : ℂ) from congrArg _ (L_eq S)]

/-- **Upstream's `C` is the map `C` of our data of a step** (Core, `def:unit-average`(iii),
`def:unit-form`): if `σ` is a coordinate setting of the data `ofSeqDom S n hn r U J sets`, then
`σ.Cmap X`, transported to the unit lattice, is `d.proj` at the restriction of `X` to `𝖻'^*`. -/
theorem CoordSetting.IsUnitFormSetting.cast_Cmap_eq_proj {hn : n < S.k}
    {U : Config N (SequenceAverages.N0 (oldSeq S n))}
    {sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))}
    {σ : CoordSetting G r₀ (hS S) S.mT S.k n} (hσ : σ.IsUnitFormSetting hn r U sets)
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (X : Form1 N (nn (hS S) S.mT S.k n)) :
    Form1.cast (S.nn_eq_L_mul hn) (σ.Cmap X) =
      (UnitFormData.ofSeqDom S n hn r U J sets).proj
        (Form1.cast (S.nn_eq_L_mul hn) (σ.restrictStar X)) := by
  rw [cast_Cmap_eq_unitProj _ hn σ hσ.loops, UnitFormData.proj, UnitFormData.config_ofSeqDom,
    UnitFormData.ofSeqDom_r, UnitFormData.ofSeqDom_sets, ← hσ.cset_eq,
    unitProj_congr_config S.L_odd (two_le_nn (hS S) S.mT S.k (n + 1))
      fun c hc ↦ cast_apply_eq_of_inBc_cm _ hn (hσ.Vref_eqOn_coarse c hc)]
  rfl

/-- **Upstream's `Q̃` is the `Q̃` of our data of a step** (Core, `def:unit-average`(i),
`def:unit-form`): if `σ` is a coordinate setting of the data `ofSeqDom S n hn r U J sets`, then at
every coarse bond `c` of `σ`, `(Q̃ X)(c)` of the average `V^{(n)}` of the data, at `X` transported
to the unit lattice, is upstream's `σ.Qt X c`.  The two configurations agree on `B¹(c)`
(`IsUnitFormSetting.Vref_eqOn_coarse`), which is all that `(Q̃ X)(c)` reads. -/
theorem CoordSetting.IsUnitFormSetting.unitQ_config_apply_eq_Qt {hn : n < S.k}
    {U : Config N (SequenceAverages.N0 (oldSeq S n))}
    {sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))}
    {σ : CoordSetting G r₀ (hS S) S.mT S.k n} (hσ : σ.IsUnitFormSetting hn r U sets)
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (X : Form1 N (nn (hS S) S.mT S.k n))
    {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ σ.cset) :
    unitQ r S.L (UnitFormData.ofSeqDom S n hn r U J sets).config
        (Form1.cast (S.nn_eq_L_mul hn) X) c.1 c.2 = σ.Qt X c := by
  rw [UnitFormData.config_ofSeqDom,
    unitQ_congr_config S.L_odd (two_le_nn (hS S) S.mT S.k (n + 1)) fun ν w hw hw' ↦
      (cast_apply_eq_of_inBc_cm _ hn (hσ.Vref_eqOn_coarse c hc) ν w hw hw').symm]
  exact unitQ_cast_apply_eq_Qt _ hn σ (hσ.loops c hc) X

end Step

/-! ### Upstream's coordinates -/

section Coordinates

variable {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ) (hn : n < S.k) {rM : ℝ}
  (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT)))

/-- **Upstream's `𝖻^*(Λ)` on the unit lattice of `T^{(n+1)}`**: the image of `bStarL S n σ Λ` under
the transport of bonds `Site.bondCastEquiv` from upstream's `T^{(n)}`. -/
def bStarLUnit : Finset (Fin 4 × Site (S.L * nn (hS S) S.mT S.k (n + 1))) :=
  (bStarL S n σ Λ).map (Site.bondCastEquiv (S.nn_eq_L_mul hn)).toEmbedding

variable {S n hn σ Λ} in
@[simp]
theorem mem_bStarLUnit {b : Fin 4 × Site (S.L * nn (hS S) S.mT S.k (n + 1))} :
    b ∈ bStarLUnit S n hn σ Λ ↔ (b.1, b.2.cast (S.nn_eq_L_mul hn).symm) ∈ bStarL S n σ Λ := by
  rw [bStarLUnit, Finset.mem_map_equiv, Site.bondCastEquiv_symm, Site.bondCastEquiv_apply]

/-- **The bijection of upstream's `𝖻^*(Λ)` with `bStarLUnit`**: the transport of the bonds
`Site.bondCastEquiv`, restricted. -/
def bStarLEquiv : {b // b ∈ bStarL S n σ Λ} ≃ {b // b ∈ bStarLUnit S n hn σ Λ} :=
  (Site.bondCastEquiv (S.nn_eq_L_mul hn)).subtypeEquiv fun _ ↦ (Finset.mem_map' _).symm

variable {S n hn σ Λ} in
@[simp]
theorem coe_bStarLEquiv_apply (b : {b // b ∈ bStarL S n σ Λ}) :
    (bStarLEquiv S n hn σ Λ b : Fin 4 × Site (S.L * nn (hS S) S.mT S.k (n + 1))) =
      (b.1.1, b.1.2.cast (S.nn_eq_L_mul hn)) :=
  rfl

variable {S n hn σ Λ} in
/-- The inverse transport of the bonds, `Site.bondCastEquiv` backwards. -/
@[simp]
theorem coe_bStarLEquiv_symm_apply (b : {b // b ∈ bStarLUnit S n hn σ Λ}) :
    ((bStarLEquiv S n hn σ Λ).symm b : Fin 4 × Site (nn (hS S) S.mT S.k n)) =
      (b.1.1, b.1.2.cast (S.nn_eq_L_mul hn).symm) :=
  rfl

variable [NeZero N]

/-- **Upstream's coordinates of the functions on `𝖻^*(Λ)` with values in `𝔤`**: the function
`B̃` on `bStarLUnit` has the coordinate `⟨e_a, B̃(b)⟩` at the index `(b, a)`, `e_a` upstream's
orthonormal basis of `𝔤` (`unitCoords_apply`); upstream's field of the coordinates `x` is
`Bfld x` (`lieForm_unitCoords_symm`). -/
def unitCoords :
    (bStarLUnit S n hn σ Λ → LieSpace hG) ≃ₗ[ℝ] (Idx hG S n σ Λ → ℝ) :=
  (piOrthonormalCoords _ (LieSpace.hsOrthonormalBasis hG)).trans
    (LinearEquiv.funCongrLeft ℝ ℝ
      (((bStarLEquiv S n hn σ Λ).prodCongr (Equiv.refl _)).trans (Equiv.sigmaEquivProd _ _).symm))

variable {hG S n hn σ Λ}

@[simp]
theorem unitCoords_apply (B : bStarLUnit S n hn σ Λ → LieSpace hG) (i : Idx hG S n σ Λ) :
    unitCoords hG S n hn σ Λ B i =
      (LieSpace.hsOrthonormalBasis hG).repr (B (bStarLEquiv S n hn σ Λ i.1)) i.2 := by
  simp [unitCoords, LinearEquiv.funCongrLeft_apply]

/-- **Upstream's coordinates are orthonormal**: the pairing `Σ_b tr B̃(b) B̃'(b)` is the dot
product of the coordinates. -/
theorem isOrthonormalCoords_unitCoords :
    IsOrthonormalCoords (unitCoords hG S n hn σ Λ) :=
  (isOrthonormalCoords_piOrthonormalCoords _).trans_funCongrLeft _

/-- The function of the coordinate vector `δ_i` is `δ_{b_i}(e_{a_i})`. -/
theorem unitCoords_symm_single (i : Idx hG S n σ Λ) :
    (unitCoords hG S n hn σ Λ).symm (Pi.single i 1) =
      Pi.single (bStarLEquiv S n hn σ Λ i.1) (LieSpace.hsOrthonormalBasis hG i.2) := by
  rw [LinearEquiv.symm_apply_eq]
  funext j
  rw [unitCoords_apply, OrthonormalBasis.repr_apply_apply]
  by_cases hj : j.1 = i.1
  · obtain ⟨j1, j2⟩ := j
    obtain ⟨i1, i2⟩ := i
    obtain rfl : j1 = i1 := hj
    simp [(LieSpace.hsOrthonormalBasis hG).inner_eq_ite, Pi.single_apply]
  · have hne : bStarLEquiv S n hn σ Λ j.1 ≠ bStarLEquiv S n hn σ Λ i.1 :=
      (bStarLEquiv S n hn σ Λ).injective.ne hj
    rw [Pi.single_eq_of_ne hne, inner_zero_right, Pi.single_eq_of_ne fun h ↦ hj (by rw [h])]

/-- **The matrix of an operator in upstream's coordinates is the matrix of its kernels**: the entry
`(i, j)` is `⟨e_{a_i}, 𝒦(b_i, b_j) e_{a_j}⟩`, `e` upstream's orthonormal basis of `𝔤`. -/
theorem toMatrix'_unitCoords_conj_apply (K : Module.End ℝ (bStarLUnit S n hn σ Λ → LieSpace hG))
    (i j : Idx hG S n σ Λ) :
    LinearMap.toMatrix' ((unitCoords hG S n hn σ Λ).toLinearMap ∘ₗ K ∘ₗ
        (unitCoords hG S n hn σ Λ).symm.toLinearMap) i j =
      inner ℝ (LieSpace.hsOrthonormalBasis hG i.2)
        (blockKernel K (bStarLEquiv S n hn σ Λ i.1) (bStarLEquiv S n hn σ Λ j.1)
          (LieSpace.hsOrthonormalBasis hG j.2)) := by
  rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, unitCoords_symm_single, unitCoords_apply,
    OrthonormalBasis.repr_apply_apply, blockKernel_apply]

/-- **A bound on the matrix entries in upstream's coordinates bounds the kernel**: if the entries
`(i, j)` of the matrix of `K` in upstream's coordinates with `b_i = c`, `b_j = c'` are at most `κ`
in absolute value, then `‖𝒦(c, c')‖ ≤ (dim 𝔤) κ` (`toMatrix'_unitCoords_conj_apply`,
`norm_blockKernel_le_of_inner_le`). -/
theorem norm_blockKernel_le_of_abs_toMatrix'_unitCoords_le
    (K : Module.End ℝ (bStarLUnit S n hn σ Λ → LieSpace hG)) (c c' : bStarLUnit S n hn σ Λ)
    {κ : ℝ} (h : ∀ a a', |LinearMap.toMatrix' ((unitCoords hG S n hn σ Λ).toLinearMap ∘ₗ K ∘ₗ
      (unitCoords hG S n hn σ Λ).symm.toLinearMap) ((bStarLEquiv S n hn σ Λ).symm c, a)
        ((bStarLEquiv S n hn σ Λ).symm c', a')| ≤ κ) :
    ‖(blockKernel K c c').toContinuousLinearMap‖ ≤ Module.finrank ℝ (LieSpace hG) * κ := by
  refine norm_blockKernel_le_of_inner_le (LieSpace.hsOrthonormalBasis hG) K c c' fun a a' ↦ ?_
  have := h a a'
  rwa [toMatrix'_unitCoords_conj_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- **The matrix of the covariance in upstream's coordinates is the inverse of that of `Γ`**: for
all data `d`, `C^{(n)} = Γ_T⁻¹` on `T = 𝖻^*(Λ)` in orthonormal coordinates
(`IsOrthonormalCoords.toMatrix'_formCovariance`). -/
theorem toMatrix'_unitCovariance_eq_inv (d : UnitFormData N S.L (nn (hS S) S.mT S.k (n + 1))) :
    LinearMap.toMatrix' ((unitCoords hG S n hn σ Λ).toLinearMap ∘ₗ
        unitCovariance hG d (bStarLUnit S n hn σ Λ) ∘ₗ
          (unitCoords hG S n hn σ Λ).symm.toLinearMap) =
      (LinearMap.toMatrix' ((unitCoords hG S n hn σ Λ).toLinearMap ∘ₗ
        unitGamma hG d (bStarLUnit S n hn σ Λ) ∘ₗ
          (unitCoords hG S n hn σ Λ).symm.toLinearMap))⁻¹ := by
  rw [unitCovariance, isOrthonormalCoords_unitCoords.toMatrix'_formCovariance,
    isOrthonormalCoords_unitCoords.toMatrix'_comp_symm, unitGamma]

omit [NeZero N] in
/-- The transport of upstream's bonds to `bStarLUnit` preserves the distance of their points. -/
theorem dinf_bStarLEquiv_symm (c c' : bStarLUnit S n hn σ Λ) :
    Blocks.dinf ((bStarLEquiv S n hn σ Λ).symm c).1.2 ((bStarLEquiv S n hn σ Λ).symm c').1.2 =
      Blocks.dinf c.1.2 c'.1.2 :=
  Blocks.dinf_cast _ _ _

/-- **The field of a coordinate is upstream's `fld`**: the function of the coordinate vector
`δ_i`, as a form, is upstream's `δ_{b_i}(e_{a_i})`, transported to the unit lattice. -/
theorem lieForm_unitCoords_symm_single (i : Idx hG S n σ Λ) :
    lieForm hG _ ((unitCoords hG S n hn σ Λ).symm (Pi.single i 1)) =
      Form1.cast (S.nn_eq_L_mul hn) (fld hG S n σ Λ i) := by
  rw [unitCoords_symm_single, lieForm_single, fld, deltaB_eq_single, Form1.cast_single,
    LieSpace.val_hsOrthonormalBasis, coe_bStarLEquiv_apply]

/-- **The field of the coordinates is upstream's `Bfld`**: the function `B̃(x)` of the coordinates
`x`, as a form, is upstream's `Σ_i x_i δ_{b_i}(e_{a_i})`, transported to the unit lattice. -/
theorem lieForm_unitCoords_symm (x : Idx hG S n σ Λ → ℝ) :
    lieForm hG _ ((unitCoords hG S n hn σ Λ).symm x) =
      Form1.cast (S.nn_eq_L_mul hn) (Bfld hG S n σ Λ x) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  simp only [map_sum, Bfld, ← Form1.castₗ_apply, Complex.coe_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Pi.single i (x i) = x i • Pi.single i (1 : ℝ) by rw [← Pi.single_smul, smul_eq_mul,
    mul_one], map_smul, map_smul, lieForm_unitCoords_symm_single]
  exact ((Form1.castₗ _).toLinearMap.map_smul_of_tower (x i) _).symm

/-- The field `δ_{b_i}(e_{a_i})` is supported on `𝖻'^*`. -/
theorem fld_apply_of_notMem_bStar (i : Idx hG S n σ Λ) {b : Fin 4 × Site (nn (hS S) S.mT S.k n)}
    (hb : b ∉ σ.bStar) : fld hG S n σ Λ i b.1 b.2 = 0 := by
  refine Form1.single_apply_of_ne _ fun he ↦ hb ?_
  have hi := i.1.2
  simp only [bStarL, Finset.mem_filter] at hi
  rw [← Prod.mk.eta (p := b), he]
  exact hi.2.1

omit [NeZero N] in
/-- **Upstream's `𝖻^*(Λ)` lies in `𝖻(𝒪)` where `σ.bset` does**, as in a step
(`retained_unit_linearising_step`: `σ.bset = 𝖻(𝒪)`). -/
theorem mem_bO_of_mem_bStarL_of_bset (hbset : ∀ b ∈ σ.bset, b ∈ bO S n) :
    ∀ b ∈ bStarL S n σ Λ, b ∈ bO S n := by
  intro b hb
  simp only [bStarL, Finset.mem_filter] at hb
  exact hbset b hb.2.1.1

omit [NeZero N] in
/-- **Upstream's `𝖻^*(Λ)` lies in `𝖻(𝒪)` for `Λ ⊆ 𝒪`** (Core, `def:unit-form`(iii): `Λ ⊂ 𝒪`): its
bonds have both ends in `Λ`. -/
theorem mem_bO_of_mem_bStarL_of_subset (hΛO : Λ ⊆ stepO S n) :
    ∀ b ∈ bStarL S n σ Λ, b ∈ bO S n := by
  intro b hb
  simp only [bStarL, Finset.mem_filter] at hb
  exact Or.inl (hΛO hb.2.2.1)

end Coordinates

/-! ### The matrices and the Gaussian measure -/

section Matrices

open UnitFormData

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {r : ℝ}
  {hn : n < S.k}
  {U : Config N (SequenceAverages.N0 (oldSeq S n))}
  {J : Form1 N (SequenceAverages.N0 (oldSeq S n))}
  {sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))} {rM : ℝ}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} {Λ : Set (Tor (ellT S.L S.mT))}

/-- **`C δ_{b_i}(e_{a_i})` is our `C` of the coordinate field**: upstream's `σ.Cmap (fld i)`,
transported to the unit lattice, is `d.proj` of the field of the coordinate vector `δ_i`, at a
coordinate setting of the data of a step. -/
theorem CoordSetting.IsUnitFormSetting.cast_Cmap_fld (hσ : σ.IsUnitFormSetting hn r U sets)
    (i : Idx hG S n σ Λ) :
    Form1.cast (S.nn_eq_L_mul hn) (σ.Cmap (fld hG S n σ Λ i)) =
      (ofSeqDom S n hn r U J sets).proj
        (lieForm hG _ ((unitCoords hG S n hn σ Λ).symm (Pi.single i 1))) := by
  rw [hσ.cast_Cmap_eq_proj, CoordSetting.restrictStar_eq_self σ
    fun b hb ↦ fld_apply_of_notMem_bStar i hb, lieForm_unitCoords_symm_single]

/-- **`C δ_{b_i}(e_{a_i})` vanishes off `𝖻(𝒪)`** (Core, `def:unit-average`(iii)) where upstream's
`𝖻^*(Λ)` lies in `𝖻(𝒪)`: it is `δ_{b_i}(e_{a_i})` minus a form carried by the central bonds, which
lie in `𝖻(𝒪)` at a coordinate setting of the data of a step. -/
theorem CoordSetting.IsUnitFormSetting.Cmap_fld_apply_of_notMem_bO
    (hσ : σ.IsUnitFormSetting hn r U sets) (hΛ : ∀ b ∈ bStarL S n σ Λ, b ∈ bO S n)
    (i : Idx hG S n σ Λ) {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∉ bO S n) :
    σ.Cmap (fld hG S n σ Λ i) b.1 b.2 = 0 := by
  have hc : b ∉ σ.central := by
    rintro ⟨c, hc, he⟩
    exact hb (he ▸ hσ.central_mem c hc)
  rw [CoordSetting.Cmap, CoordSetting.restrictStar_eq_self σ
    fun b hb ↦ fld_apply_of_notMem_bStar i hb, Pi.sub_apply, Pi.sub_apply,
    hmap_apply_not_central σ _ hc, sub_zero]
  refine Form1.single_apply_of_ne _ fun he ↦ hb ?_
  rw [← Prod.mk.eta (p := b), he]
  exact hΛ _ i.1.2

variable (hblock : PairConcrete.blockOperator hG (oldSeq S n) (pairData (oldSeq S n) r U J 1) =
      PairConcrete.blockOperator hG (oldSeq S n) (WalkLocal.retainedFunctionalData Set.univ U J))
  (hH1 : PairConcrete.H1 (oldSeq S n) hG (pairData (oldSeq S n) r U J 1) =
      PairConcrete.H1 (oldSeq S n) hG (WalkLocal.retainedFunctionalData Set.univ U J))
  (hσ : σ.IsUnitFormSetting hn r U sets) (hΛ : ∀ b ∈ bStarL S n σ Λ, b ∈ bO S n)

include hblock hH1 hσ hΛ

/-- **`GamC` is the matrix of our form of the unit lattice at `C B̃`** (Core, `def:unit-form`(iii)):
at upstream's `Ω_D = 𝕋`, the entry `(i, j)` of upstream's complex matrix is
`⟨C B̃_i, Δ^{(n)} C B̃_j⟩` for our symmetric form `unitForm` and our `C`, `B̃_i` the function of the
coordinate vector `δ_i` (`unitCoords`), under the hypotheses of `WilsonLoop.unitForm_ofSeqDom` and
`𝖻^*(Λ) ⊆ 𝖻(𝒪)`. -/
theorem GamC_eq_unitForm (i j : Idx hG S n σ Λ) :
    GamC hG S n Set.univ U J σ Λ i j =
      WilsonLoop.unitForm hG (ofSeqDom S n hn r U J sets)
        ((ofSeqDom S n hn r U J sets).proj
          (lieForm hG _ ((unitCoords hG S n hn σ Λ).symm (Pi.single i 1))))
        ((ofSeqDom S n hn r U J sets).proj
          (lieForm hG _ ((unitCoords hG S n hn σ Λ).symm (Pi.single j 1)))) := by
  rw [← hσ.cast_Cmap_fld (J := J), ← hσ.cast_Cmap_fld (J := J),
    WilsonLoop.unitForm_ofSeqDom hG hblock hH1 hσ (fun _ ↦ hσ.Cmap_fld_apply_of_notMem_bO hΛ i)
      (fun _ ↦ hσ.Cmap_fld_apply_of_notMem_bO hΛ j), GamC, div_eq_inv_mul]

/-- **`GamR` is the matrix of our real form `unitRealForm`** (Core, `def:unit-form`(iii)) in
upstream's coordinates, under the hypotheses of `GamC_eq_unitForm`. -/
theorem GamR_eq_toMatrix' :
    GamR hG S n Set.univ U J σ Λ =
      QuadraticForm.toMatrix' ((unitRealForm hG (ofSeqDom S n hn r U J sets)
        (bStarLUnit S n hn σ Λ)).comp (unitCoords hG S n hn σ Λ).symm.toLinearMap) := by
  ext i j
  rw [GamR, Matrix.map_apply, GamC_eq_unitForm hblock hH1 hσ hΛ, QuadraticForm.toMatrix',
    LinearMap.toMatrix₂'_apply, QuadraticMap.associated_comp, LinearMap.compl₁₂_apply,
    unitRealForm, associated_lieQuadForm (UnitFormData.forms hG _).isSymm]
  rfl

/-- **`GamR` is the matrix of `Γ_T`** (Core, `def:unit-walks`(iii)) in upstream's coordinates,
under the hypotheses of `GamC_eq_unitForm`. -/
theorem GamR_eq_toMatrix'_unitGamma :
    GamR hG S n Set.univ U J σ Λ =
      LinearMap.toMatrix' ((unitCoords hG S n hn σ Λ).toLinearMap ∘ₗ
        unitGamma hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ) ∘ₗ
          (unitCoords hG S n hn σ Λ).symm.toLinearMap) :=
  (GamR_eq_toMatrix' hblock hH1 hσ hΛ).trans
    (isOrthonormalCoords_unitCoords.toMatrix'_comp_symm _)

/-- **`GamR` is positive definite exactly where our form is**, under the hypotheses of
`GamC_eq_unitForm`. -/
theorem posDef_GamR_iff :
    (GamR hG S n Set.univ U J σ Λ).PosDef ↔
      (unitRealForm hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ)).PosDef := by
  rw [GamR_eq_toMatrix' hblock hH1 hσ hΛ]
  set φ := unitCoords hG S n hn σ Λ
  refine ⟨fun h ↦ ?_, fun h ↦ QuadraticForm.posDef_toMatrix'
    (h.comp_of_injective φ.symm.injective)⟩
  have h' := (QuadraticForm.posDef_of_toMatrix' h).comp_of_injective (f := φ.toLinearMap)
    φ.injective
  convert h'
  ext B
  simp

/-- **The matrix of `C^{(n)}` is `GamR⁻¹`** (Core, `def:unit-form`(iii)): the matrix of the
covariance in upstream's coordinates is the inverse of upstream's real matrix (both are zero where
the form is degenerate), under the hypotheses of `GamC_eq_unitForm`. -/
theorem toMatrix'_unitCovariance_eq_inv_GamR :
    LinearMap.toMatrix' ((unitCoords hG S n hn σ Λ).toLinearMap ∘ₗ
        unitCovariance hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ) ∘ₗ
          (unitCoords hG S n hn σ Λ).symm.toLinearMap) =
      (GamR hG S n Set.univ U J σ Λ)⁻¹ := by
  rw [GamR_eq_toMatrix' hblock hH1 hσ hΛ]
  exact isOrthonormalCoords_unitCoords.toMatrix'_formCovariance _

/-- **`covU` is the matrix of `C^{(n)}` where `GamC` is real** (Core, `def:unit-form`(iii)): where
upstream's complex matrix is real, upstream's covariance `covU = GamC⁻¹` is the complexification of
the matrix of our covariance in upstream's coordinates, under the hypotheses of
`GamC_eq_unitForm`. -/
theorem covU_eq_map_toMatrix'_unitCovariance
    (hreal : ∀ i j, (GamC hG S n Set.univ U J σ Λ i j).im = 0) :
    covU hG S n Set.univ U J σ Λ =
      (LinearMap.toMatrix' ((unitCoords hG S n hn σ Λ).toLinearMap ∘ₗ
        unitCovariance hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ) ∘ₗ
          (unitCoords hG S n hn σ Λ).symm.toLinearMap)).map Complex.ofReal := by
  rw [toMatrix'_unitCovariance_eq_inv_GamR hblock hH1 hσ hΛ, covU,
    GamC_eq_map_GamR hG S n Set.univ U J σ Λ hreal]
  exact (Matrix.map_nonsing_inv₀ Complex.ofRealHom _).symm

/-- **Upstream's Gaussian measure `gaussU` is the image of ours** (Core, `def:unit-form`(iii)):
where the form is positive definite, the image of `μ_{C^{(n)}}` under upstream's coordinates is
upstream's `gaussU`, under the hypotheses of `GamC_eq_unitForm`. -/
theorem map_unitGaussian_eq_gaussU
    (hQ : (unitRealForm hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ)).PosDef) :
    (unitGaussian hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ)).map
        (unitCoords hG S n hn σ Λ) =
      gaussU hG S n Set.univ U J σ Λ := by
  set φ := unitCoords hG S n hn σ Λ
  have hQ' := hQ.comp_of_injective (f := φ.symm.toLinearMap) φ.symm.injective
  rw [unitGaussian, gaussU, GamR_eq_toMatrix' hblock hH1 hσ hΛ, ← gaussianOfForm_eq_gaussM hQ']
  exact map_gaussianOfForm _ φ.toContinuousLinearEquiv

end Matrices

end RetainedUnit

/-! ### At a pair whose averages agree with the holomorphic ones -/

namespace PairConcrete.Data.AgreesWithHolomorphic

open WilsonLoop RetainedUnit UnitFormData

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {hn : n < S.k}
  {r : ℝ} {U : Config N (SequenceAverages.N0 (oldSeq S n))}
  {J : Form1 N (SequenceAverages.N0 (oldSeq S n))}
  {sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))} {rM : ℝ}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} {Λ : Set (Tor (ellT S.L S.mT))}
  (h : (pairData (oldSeq S n) r U J 1).AgreesWithHolomorphic)
  (hσ : σ.IsUnitFormSetting hn r U sets) (hΛ : ∀ b ∈ bStarL S n σ Λ, b ∈ bO S n)

include h hσ hΛ

/-- **`GamC` is the matrix of our form** at a pair whose averages agree with the holomorphic ones
on the cones of the layers (`RetainedUnit.GamC_eq_unitForm`). -/
theorem GamC_eq_unitForm (i j : Idx hG S n σ Λ) :
    GamC hG S n Set.univ U J σ Λ i j =
      WilsonLoop.unitForm hG (ofSeqDom S n hn r U J sets)
        ((ofSeqDom S n hn r U J sets).proj
          (lieForm hG _ ((unitCoords hG S n hn σ Λ).symm (Pi.single i 1))))
        ((ofSeqDom S n hn r U J sets).proj
          (lieForm hG _ ((unitCoords hG S n hn σ Λ).symm (Pi.single j 1)))) :=
  RetainedUnit.GamC_eq_unitForm (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hΛ i j

/-- **`GamR` is the matrix of our real form** at a pair whose averages agree with the holomorphic
ones on the cones of the layers (`RetainedUnit.GamR_eq_toMatrix'`). -/
theorem GamR_eq_toMatrix' :
    GamR hG S n Set.univ U J σ Λ =
      QuadraticForm.toMatrix' ((unitRealForm hG (ofSeqDom S n hn r U J sets)
        (bStarLUnit S n hn σ Λ)).comp (unitCoords hG S n hn σ Λ).symm.toLinearMap) :=
  RetainedUnit.GamR_eq_toMatrix' (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hΛ

/-- **`GamR` is the matrix of `Γ_T`** at a pair whose averages agree with the holomorphic ones on
the cones of the layers (`RetainedUnit.GamR_eq_toMatrix'_unitGamma`). -/
theorem GamR_eq_toMatrix'_unitGamma :
    GamR hG S n Set.univ U J σ Λ =
      LinearMap.toMatrix' ((unitCoords hG S n hn σ Λ).toLinearMap ∘ₗ
        unitGamma hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ) ∘ₗ
          (unitCoords hG S n hn σ Λ).symm.toLinearMap) :=
  RetainedUnit.GamR_eq_toMatrix'_unitGamma (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hΛ

/-- **`GamR` is positive definite exactly where our form is**, at a pair whose averages agree with
the holomorphic ones on the cones of the layers (`RetainedUnit.posDef_GamR_iff`). -/
theorem posDef_GamR_iff :
    (GamR hG S n Set.univ U J σ Λ).PosDef ↔
      (unitRealForm hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ)).PosDef :=
  RetainedUnit.posDef_GamR_iff (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hΛ

/-- **The matrix of `C^{(n)}` is `GamR⁻¹`** at a pair whose averages agree with the holomorphic
ones on the cones of the layers (`RetainedUnit.toMatrix'_unitCovariance_eq_inv_GamR`). -/
theorem toMatrix'_unitCovariance_eq_inv_GamR :
    LinearMap.toMatrix' ((unitCoords hG S n hn σ Λ).toLinearMap ∘ₗ
        unitCovariance hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ) ∘ₗ
          (unitCoords hG S n hn σ Λ).symm.toLinearMap) =
      (GamR hG S n Set.univ U J σ Λ)⁻¹ :=
  RetainedUnit.toMatrix'_unitCovariance_eq_inv_GamR (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hΛ

/-- **`covU` is the matrix of `C^{(n)}` where `GamC` is real**, at a pair whose averages agree with
the holomorphic ones on the cones of the layers
(`RetainedUnit.covU_eq_map_toMatrix'_unitCovariance`). -/
theorem covU_eq_map_toMatrix'_unitCovariance
    (hreal : ∀ i j, (GamC hG S n Set.univ U J σ Λ i j).im = 0) :
    covU hG S n Set.univ U J σ Λ =
      (LinearMap.toMatrix' ((unitCoords hG S n hn σ Λ).toLinearMap ∘ₗ
        unitCovariance hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ) ∘ₗ
          (unitCoords hG S n hn σ Λ).symm.toLinearMap)).map Complex.ofReal :=
  RetainedUnit.covU_eq_map_toMatrix'_unitCovariance (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hΛ hreal

/-- **Upstream's `gaussU` is the image of our `μ_{C^{(n)}}`** at a pair whose averages agree with
the holomorphic ones on the cones of the layers (`RetainedUnit.map_unitGaussian_eq_gaussU`). -/
theorem map_unitGaussian_eq_gaussU
    (hQ : (unitRealForm hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ)).PosDef) :
    (unitGaussian hG (ofSeqDom S n hn r U J sets) (bStarLUnit S n hn σ Λ)).map
        (unitCoords hG S n hn σ Λ) =
      gaussU hG S n Set.univ U J σ Λ :=
  RetainedUnit.map_unitGaussian_eq_gaussU (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hΛ hQ

end PairConcrete.Data.AgreesWithHolomorphic

end CoreLean
