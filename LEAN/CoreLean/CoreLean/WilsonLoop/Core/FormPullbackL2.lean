module

public import CoreLean.WilsonLoop.Core.FormPullback
public import CoreLean.WilsonLoop.Core.HessianLatticeSymmStabilizer
public import CoreLean.WilsonLoop.Core.LatticeSymmSignedPerm
public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.Core.PlaneWaveSymbolSymmetry
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CompressionIsometry
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.PiLpCongr

/-!
# The covariance of `D` and `𝐇` under the symmetries of the lattice

A symmetry `h : x ↦ R x + t` of the torus acts on the `𝔤`-valued `ℓ²` forms by the pull-backs of
Core `def:grid-maps`(iii): on the `0`-forms by `λ ↦ λ ∘ h` (`LatticeSymm.sitePullbackL2`), and on
the `1`-forms, at a configuration `V` with values in `G`, by `B ↦ h^*_V B`
(`LatticeSymm.formPullbackL2`), `(h^*_V B)(b) = B(h_* b)` where `h` keeps the orientation of the
bond `b` and `-Ad_{V(h_* b)}⁻¹ B(h_* b)` where it reverses it.  Both are linear isometries (Core
`lem:norms`(iii)).  They carry the covariant derivative and the Hessian at `V` to those at the
pulled-back configuration `hV` (Core `lem:permuted-grid-maps`):

* `D_{hV} (λ ∘ h) = h^*_V (D_V λ)` (`covariantDerivative_act_sitePullbackL2`; upstream's
  `SignedPerm.D0_config`), hence `D_{hV}ᵀ h^*_V = (· ∘ h) D_Vᵀ`;
* `𝐇(hV) h^*_V = h^*_V 𝐇(V)` (`levelHessian_act_formPullbackL2`): the difference
  `Δ(hV) h^*_V B - h^*_V Δ(V) B` is orthogonal to the forms with values in `𝔤^c`
  (`SignedPerm.pair1_hessOp_config_isoForm_of_mem_lieCStabilizer`), so that its compression to `𝔤`
  vanishes.

The pull-backs carry the translations `T_{R s}` to `T_s` (`sitePullbackL2_siteTranslationRep`, and
`formPullbackL2_bondTranslationRep` when `V` is invariant under `T_{R s}`): `h (s + y) = R s + h y`.
The pull-backs along `h⁻¹` carry `T_s` to `T_{R s}` (`sitePullbackL2_inv_siteTranslationRep`,
`formPullbackL2_inv_bondTranslationRep`).

## Main definitions

* `LatticeSymm.sitePullbackL2 hG h`: `λ ↦ λ ∘ h` on the `𝔤`-valued `ℓ²` `0`-forms.
* `LatticeSymm.formPullbackL2 hG h hV`: `B ↦ h^*_V B` on the `𝔤`-valued `ℓ²` `1`-forms.

## Main statements

* `LatticeSymm.valForm1L2_formPullbackL2`, `LatticeSymm.projForm1L2_formPullback`: the pull-back of
  the `ℓ²` forms is that of upstream's forms (`LatticeSymm.formPullback`), and it commutes with the
  projection onto `𝔤`.
* `LatticeSymm.covariantDerivative_act_sitePullbackL2`,
  `LatticeSymm.adjoint_covariantDerivative_act_formPullbackL2`: the covariance of `D` and of `Dᵀ`.
* `LatticeSymm.levelHessian_act_formPullbackL2`: the covariance of `𝐇`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:grid-maps`(iii), `lem:norms`(iii),
  `lem:permuted-grid-maps`, `def:hessian`, `def:differences`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup
open scoped LieSpace

variable {N n : ℕ} [NeZero n]

namespace LatticeSymm

/-! ### The translations along a symmetry -/

section Translation

variable (h : LatticeSymm n)

omit [NeZero n] in
/-- **A symmetry conjugates the translations of the sites**: `h(s + x) = R s + h x`, `R` the
linear part of `h` (`site_eq_piLinearEquiv_add`). -/
theorem site_add (s x : Site n) :
    h.site (s + x) = h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s + h.site x := by
  rw [site_eq_piLinearEquiv_add, site_eq_piLinearEquiv_add, map_add, add_assoc]

omit [NeZero n] in
/-- **A symmetry conjugates the translations of the positive bonds**: `h_*(μ, s + x)` is `h_*(μ, x)`
translated by `R s`. -/
theorem imageBond_add (μ : Fin 4) (s x : Site n) :
    h.imageBond (μ, s + x) = ((h.imageBond (μ, x)).1,
      h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s + (h.imageBond (μ, x)).2) := by
  unfold imageBond
  split_ifs
  · rw [site_add]
  · rw [add_assoc, site_add]

omit [NeZero n] in
/-- The linear part of `h⁻¹` undoes that of `h`: `R_{h⁻¹} (R_h s) = s`. -/
@[simp]
theorem piLinearEquiv_linearPart_inv_apply (s : Site n) :
    h⁻¹.linearPart.piLinearEquiv (ZMod n) (ZMod n)
      (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s) = s := by
  rw [linearPart_inv, ← SignedPerm.piLinearEquiv_symm, LinearEquiv.symm_apply_apply]

end Translation

/-! ### The pull-back of the `0`-forms -/

section Sites

variable {G : GaugeGroup N} (hG : G.LieInput) (h : LatticeSymm n)

/-- **The pull-back `λ ↦ λ ∘ h` of the `𝔤`-valued `ℓ²` `0`-forms along a symmetry of the lattice**
(Core `def:grid-maps`(iii), on the `0`-forms), a linear isometry: the permutation of the sites
along `h` (`LinearIsometryEquiv.piLpCongrLeft`).  It is upstream's transport `SignedPerm.iso0` of
the inverse of `h` (`valL2_sitePullbackL2`). -/
def sitePullbackL2 : LieSpace.L2 hG (Site n) ≃ₗᵢ[ℝ] LieSpace.L2 hG (Site n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ (LieSpace hG) h.siteEquiv.symm

variable {hG h}

@[simp]
theorem ofLp_sitePullbackL2_apply (l : LieSpace.L2 hG (Site n)) (x : Site n) :
    (h.sitePullbackL2 hG l).ofLp x = l.ofLp (h.site x) :=
  rfl

variable (hG h)

/-- The pull-back along `h⁻¹` undoes the pull-back along `h`. -/
theorem sitePullbackL2_inv : h⁻¹.sitePullbackL2 hG = (h.sitePullbackL2 hG).symm := by
  refine LinearIsometryEquiv.ext fun l ↦ ?_
  rw [LinearIsometryEquiv.eq_symm_apply]
  refine WithLp.ofLp_injective 2 (funext fun x ↦ ?_)
  rw [ofLp_sitePullbackL2_apply, ofLp_sitePullbackL2_apply, site_inv, invSite_site]

/-- **The pull-back of the `0`-forms is upstream's transport `iso0` along the inverse**:
`λ ∘ h = (h⁻¹)_* λ`, `(P, t)` the signed permutation and the shift of `h⁻¹`. -/
theorem valL2_sitePullbackL2 (l : LieSpace.L2 hG (Site n)) :
    LieSpace.valL2 hG _ (h.sitePullbackL2 hG l) =
      h⁻¹.retainedPerm.iso0 h⁻¹.shift (LieSpace.valL2 hG _ l) := by
  funext x
  rw [RetainedSmallField.SignedPerm.iso0, retainedPerm_inv_sub_shift, ← site_inv, inv_inv]
  rfl

/-- **The pull-back of the `0`-forms carries the translations `T_{R s}` to `T_s`**: `(T_{R s} λ) ∘ h
= T_s (λ ∘ h)`, as `h(s + x) = R s + h x` (`site_add`). -/
theorem sitePullbackL2_siteTranslationRep (s : Site n) (l : LieSpace.L2 hG (Site n)) :
    h.sitePullbackL2 hG (siteTranslationRep (AddMonoidHom.id (Site n)) hG
        (.ofAdd (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s)) l) =
      siteTranslationRep (AddMonoidHom.id (Site n)) hG (.ofAdd s) (h.sitePullbackL2 hG l) := by
  refine WithLp.ofLp_injective 2 (funext fun x ↦ ?_)
  simp only [ofLp_sitePullbackL2_apply, ofLp_siteTranslationRep_apply, AddMonoidHom.id_apply,
    toAdd_ofAdd, site_add]

/-- **The inverse pull-back of the `0`-forms carries the translations `T_s` to `T_{R s}`**
(`sitePullbackL2_siteTranslationRep`). -/
theorem sitePullbackL2_symm_siteTranslationRep (s : Site n) (l : LieSpace.L2 hG (Site n)) :
    (h.sitePullbackL2 hG).symm (siteTranslationRep (AddMonoidHom.id (Site n)) hG (.ofAdd s) l) =
      siteTranslationRep (AddMonoidHom.id (Site n)) hG
        (.ofAdd (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s))
        ((h.sitePullbackL2 hG).symm l) := by
  rw [LinearIsometryEquiv.symm_apply_eq, sitePullbackL2_siteTranslationRep,
    LinearIsometryEquiv.apply_symm_apply]

/-- **The pull-back of the `0`-forms along `h⁻¹` carries the translations `T_s` to `T_{R s}`**,
`R` the linear part of `h` (`sitePullbackL2_symm_siteTranslationRep`, `sitePullbackL2_inv`). -/
theorem sitePullbackL2_inv_siteTranslationRep (s : Site n) (l : LieSpace.L2 hG (Site n)) :
    h⁻¹.sitePullbackL2 hG (siteTranslationRep (AddMonoidHom.id (Site n)) hG (.ofAdd s) l) =
      siteTranslationRep (AddMonoidHom.id (Site n)) hG
        (.ofAdd (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s)) (h⁻¹.sitePullbackL2 hG l) := by
  rw [sitePullbackL2_inv, sitePullbackL2_symm_siteTranslationRep]

end Sites

/-! ### The pull-back of the `1`-forms -/

section Forms

variable {G : GaugeGroup N} (hG : G.LieInput) (h : LatticeSymm n) {V : Config N n}
  (hV : LatticeKappa.IsGField G V)

/-- **The pull-back `B ↦ h^*_V B` of the `𝔤`-valued `ℓ²` `1`-forms along a symmetry of the
lattice**, at a configuration `V` with values in `G` (Core `def:grid-maps`(iii)), a linear isometry
(Core `lem:norms`(iii)): `(h^*_V B)(b) = B(h_* b)` where `h` keeps the orientation of the bond `b`,
and `-Ad_{V(h_* b)}⁻¹ B(h_* b)` where it reverses it.  It is the permutation of the bonds along
`h_* = imageBond` with the weights `LatticeSymm.pullbackWeight`
(`LinearIsometryEquiv.piLpCongr`), and the pull-back of upstream's `1`-forms
`LatticeSymm.formPullback` (`valForm1L2_formPullbackL2`). -/
def formPullbackL2 :
    LieSpace.L2 hG (Fin 4 × Site n) ≃ₗᵢ[ℝ] LieSpace.L2 hG (Fin 4 × Site n) :=
  LinearIsometryEquiv.piLpCongr 2 h.bondPerm.symm fun b ↦ h.pullbackWeight hG hV b

variable {hG h hV}

@[simp]
theorem ofLp_formPullbackL2_apply (f : LieSpace.L2 hG (Fin 4 × Site n)) (b : Fin 4 × Site n) :
    (h.formPullbackL2 hG hV f).ofLp b = h.pullbackWeight hG hV b (f.ofLp (h.imageBond b)) :=
  rfl

/-- **The pull-back of the `ℓ²` `1`-forms is that of the functions with values in `𝔤` on the
bonds** (`LatticeSymm.lieFormPullback`), read on any set `T` of positive bonds and its pre-image
`T'`. -/
theorem ofLp_formPullbackL2_eq_lieFormPullback (T T' : Finset (Fin 4 × Site n))
    (hT : ∀ b, h.imageBond b ∈ T ↔ b ∈ T') (f : LieSpace.L2 hG (Fin 4 × Site n)) (b : T') :
    (h.formPullbackL2 hG hV f).ofLp b = h.lieFormPullback hG hV T T' hT (fun c ↦ f.ofLp c) b :=
  rfl

variable (hG h hV)

/-- **The pull-back of the `ℓ²` `1`-forms is that of upstream's `1`-forms**:
`val (h^*_V B) = h^*_V (val B)` (`LatticeSymm.formPullback_apply`). -/
theorem valForm1L2_formPullbackL2 (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    LieSpace.valForm1L2 hG n (h.formPullbackL2 hG hV f) =
      h.formPullback V (LieSpace.valForm1L2 hG n f) := by
  funext μ x
  rw [h.formPullback_apply V _ (μ, x), LieSpace.valForm1L2_apply, ofLp_formPullbackL2_apply,
    val_pullbackWeight]
  rfl

/-- **The pull-back along `h⁻¹` at `hV` undoes the pull-back along `h` at `V`**
(`LatticeSymm.formPullback_formPullback_inv`). -/
theorem formPullbackL2_inv (hV' : LatticeKappa.IsGField G (AverageHolo.act h.bond V)) :
    h⁻¹.formPullbackL2 hG hV' = (h.formPullbackL2 hG hV).symm := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [LinearIsometryEquiv.eq_symm_apply,
    ← LieSpace.projForm1L2_valForm1L2 (h.formPullbackL2 hG hV _), valForm1L2_formPullbackL2,
    valForm1L2_formPullbackL2, formPullback_formPullback_inv, LieSpace.projForm1L2_valForm1L2]

/-- **The pull-back commutes with the projection onto `𝔤`**: `proj (h^*_V B) = h^*_V (proj B)` for
every `1`-form `B` (`LatticeSymm.pullbackWeight_proj`). -/
theorem projForm1L2_formPullback (B : Form1 N n) :
    LieSpace.projForm1L2 hG n (h.formPullback V B) =
      h.formPullbackL2 hG hV (LieSpace.projForm1L2 hG n B) := by
  refine WithLp.ofLp_injective 2 (funext fun b ↦ ?_)
  rw [LieSpace.ofLp_projForm1L2_apply, ofLp_formPullbackL2_apply, LieSpace.ofLp_projForm1L2_apply,
    pullbackWeight_proj, h.formPullback_apply V B b]

/-- **The pull-back of the `1`-forms carries the translations `T_{R s}` to `T_s`** when `V` is
invariant under `T_{R s}`: `h^*_V (T_{R s} B) = T_s (h^*_V B)`, as `h_*(μ, s + x)` is `h_*(μ, x)`
translated by `R s` (`imageBond_add`), and the weights at the two bonds agree. -/
theorem formPullbackL2_bondTranslationRep {s : Site n}
    (hs : StraightExtension.translate V (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s) = V)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    h.formPullbackL2 hG hV (bondTranslationRep (AddMonoidHom.id (Site n)) hG
        (.ofAdd (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s)) f) =
      bondTranslationRep (AddMonoidHom.id (Site n)) hG (.ofAdd s) (h.formPullbackL2 hG hV f) := by
  have hV' : ∀ (μ : Fin 4) (y : Site n),
      V μ (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s + y) = V μ y := fun μ y ↦ by
    simpa [StraightExtension.translate] using (congrFun (congrFun hs μ)
      (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s + y)).symm
  refine WithLp.ofLp_injective 2 (funext fun ⟨μ, x⟩ ↦ LieSpace.val_injective ?_)
  simp only [ofLp_formPullbackL2_apply, ofLp_bondTranslationRep_apply, AddMonoidHom.id_apply,
    toAdd_ofAdd, val_pullbackWeight, imageBond_add, hV']

/-- **The pull-back of the `1`-forms along `h⁻¹` carries the translations `T_s` to `T_{R s}`** when
`V` is invariant under `T_s`, `R` the linear part of `h` (`formPullbackL2_bondTranslationRep`). -/
theorem formPullbackL2_inv_bondTranslationRep {s : Site n}
    (hs : StraightExtension.translate V s = V) (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    h⁻¹.formPullbackL2 hG hV (bondTranslationRep (AddMonoidHom.id (Site n)) hG (.ofAdd s) f) =
      bondTranslationRep (AddMonoidHom.id (Site n)) hG
        (.ofAdd (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s)) (h⁻¹.formPullbackL2 hG hV f) := by
  have e := h⁻¹.formPullbackL2_bondTranslationRep hG hV
    (s := h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s)
    (by rwa [piLinearEquiv_linearPart_inv_apply]) f
  rwa [piLinearEquiv_linearPart_inv_apply] at e

end Forms

/-! ### The covariance of the operators -/

section Covariance

variable {G : GaugeGroup N} (hG : G.LieInput) (h : LatticeSymm n) {V : Config N n}
  (hV : LatticeKappa.IsGField G V)

/-- **The covariant derivative is covariant under the symmetries of the lattice** (Core
`lem:permuted-grid-maps`, `def:grid-maps`(iii); upstream's `SignedPerm.D0_config`):
`D_{hV} (λ ∘ h) = h^*_V (D_V λ)` for the `𝔤`-valued `0`-forms `λ`, at a configuration `V` with
values in `G` and at every spacing `a`, `hV` the pulled-back configuration. -/
theorem covariantDerivative_act_sitePullbackL2 (a : ℂ) (l : LieSpace.L2 hG (Site n)) :
    covariantDerivative hG a (AverageHolo.act h.bond V) (h.sitePullbackL2 hG l) =
      h.formPullbackL2 hG hV (covariantDerivative hG a V l) := by
  simp only [covariantDerivative, LieSpace.compressForm01L2, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]
  rw [valL2_sitePullbackL2, act_bond_eq_config]
  change LieSpace.projForm1L2 hG n (D0 a _ _) = _
  rw [RetainedSmallField.SignedPerm.D0_config, ← formPullback_eq_isoForm,
    projForm1L2_formPullback hG h hV]
  rfl

/-- **`D_{hV} ∘ (· ∘ h) = h^*_V ∘ D_V`**, the covariance of `D` as an identity of linear maps
(`covariantDerivative_act_sitePullbackL2`). -/
theorem covariantDerivative_act_comp_sitePullbackL2 (a : ℂ) :
    covariantDerivative hG a (AverageHolo.act h.bond V) ∘ₗ
        ((h.sitePullbackL2 hG).toLinearEquiv : LieSpace.L2 hG (Site n) →ₗ[ℝ] _) =
      ((h.formPullbackL2 hG hV).toLinearEquiv : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] _) ∘ₗ
        covariantDerivative hG a V :=
  LinearMap.ext (h.covariantDerivative_act_sitePullbackL2 hG hV a)

/-- **The adjoint of the covariant derivative is covariant under the symmetries of the lattice**:
`D_{hV}ᵀ (h^*_V B) = (D_Vᵀ B) ∘ h`, the pull-backs being isometries
(`covariantDerivative_act_sitePullbackL2`, `LinearMap.adjoint_comp_eq_of_comp_eq`). -/
theorem adjoint_covariantDerivative_act_formPullbackL2 (a : ℂ)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    (covariantDerivative hG a (AverageHolo.act h.bond V)).adjoint (h.formPullbackL2 hG hV f) =
      h.sitePullbackL2 hG ((covariantDerivative hG a V).adjoint f) :=
  LinearMap.congr_fun (LinearMap.adjoint_comp_eq_of_comp_eq (h.formPullbackL2 hG hV)
    (h.sitePullbackL2 hG) (h.covariantDerivative_act_comp_sitePullbackL2 hG hV a)) f

/-- **The Hessian is covariant under the symmetries of the lattice** (Core `def:hessian`,
`lem:permuted-grid-maps`, `def:grid-maps`(iii)): `𝐇(hV) (h^*_V B) = h^*_V (𝐇(V) B)` for the
`𝔤`-valued `1`-forms `B`, at a configuration `V` with values in `G`.  The difference
`Δ(hV) h^*_V B - h^*_V Δ(V) B` is orthogonal to the forms with values in `𝔤^c`
(`SignedPerm.pair1_hessOp_config_isoForm_of_mem_lieCStabilizer`, `G` lying in the stabiliser of
`𝔤^c`), so that its projection onto `𝔤` vanishes (`LieSpace.inner_projForm1L2`). -/
theorem levelHessian_act_formPullbackL2 [NeZero N] (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    levelHessian hG (AverageHolo.act h.bond V) (h.formPullbackL2 hG hV f) =
      h.formPullbackL2 hG hV (levelHessian hG V f) := by
  simp only [levelHessian, LieSpace.compressForm1L2, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]
  rw [valForm1L2_formPullbackL2, ← projForm1L2_formPullback hG h hV, ← sub_eq_zero, ← map_sub]
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [LieSpace.inner_projForm1L2, inner_zero_right, pair1_sub_right]
  change (pair1 1 _ (hessOp 1 hG _ (h.formPullback V _)) -
    pair1 1 _ (h.formPullback V (hessOp 1 hG V _))).re = 0
  rw [act_bond_eq_config, formPullback_eq_isoForm, formPullback_eq_isoForm,
    h⁻¹.retainedPerm.pair1_hessOp_config_isoForm_of_mem_lieCStabilizer hG one_ne_zero _ V
      (fun μ x ↦ carrier_le_lieCStabilizer (hV μ x))
      (fun μ x ↦ G.lie_subset_lieC (LieSpace.valForm1L2_apply_mem f μ x))
      (fun μ x ↦ G.lie_subset_lieC (LieSpace.valForm1L2_apply_mem g μ x)),
    sub_self, Complex.zero_re]

end Covariance

end LatticeSymm

end CoreLean.WilsonLoop
