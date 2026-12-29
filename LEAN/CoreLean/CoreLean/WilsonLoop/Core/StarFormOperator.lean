module

public import CoreLean.WilsonLoop.Core.ReFormL2OperatorLinear
public import CoreLean.WilsonLoop.Core.StarGammaFactor
public import CoreLean.WilsonLoop.Core.TranslatedDataOperators

/-!
# The operator of a bilinear form on the star bonds

The operator `Γ_β = Cᵀ ½(M_β + M_βᵀ) C` of `Core/StarGammaFactor.lean` is that of the quadratic
form `Re β(C B̃, C B̃)`.  The products of two insertions of the current (Supplement
`S-prop:current-terms`(d)) are forms which are not symmetric: exchanging the two fields exchanges
the order of the insertions.  Their operator is `O_β = Cᵀ M_β C`, not symmetrised.

## Main definitions

* `UnitFormData.starFormOperator`: `O_β`.

## Main statements

* `UnitFormData.starFormOperator_add`, `UnitFormData.starFormOperator_ofReal_smul`,
  `UnitFormData.starFormOperator_flip`: `O_β` is real linear in `β`, and `O_{βᵀ} = O_βᵀ`.
* `UnitFormData.starGammaOf_eq_half_starFormOperator_add_adjoint`: `Γ_β = ½(O_β + O_βᵀ)`, and
  `UnitFormData.starGammaOf_eq_starFormOperator_of_isSymm`: `Γ_β = O_β` for a symmetric `β`, at data
  with a real invertible average.
* `UnitFormData.inner_starFormOperator`: `⟪O_β x, y⟫ = Re β(C x, C y)`.
* `UnitFormData.starFormOperator_starRep`: the operator of a translated form is the translated
  operator.

## Implementation notes

The covariance of `O_β` needs no real average: it is that of its factors `C` and `M_β`
(`lieFormProj_comp_starRep`, `reFormL2Operator_comp_bondTranslationRep`).  Nor does that of `Γ_β`
(`UnitFormData.starGammaOf_commute_starRep`), which does not follow from it at data without a real
average, where `Γ_β` is not `½(O_β + O_βᵀ)`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(d); Core `def:unit-walks`(iii).
-/

@[expose] public section

open LinearMap (BilinForm)
open Finset
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup StraightExtension Lattices MultiscaleAverages

namespace UnitFormData

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)

/-- **The operator `Cᵀ M_β C` on the star bonds** of a complex bilinear form `β` of the unit
lattice, not symmetrised: `⟪O_β x, y⟫ = Re β(C x, C y)` (`inner_starFormOperator`).  For a
symmetric `β` it is `Γ_β` (`starGammaOf_eq_adjoint_comp_of_isSymm`); for the ordered insertions
of two currents it keeps the two orders apart. -/
def starFormOperator (β : BilinForm ℂ (Form1 N (L * m))) :
    Module.End ℝ (PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :=
  (lieFormProj hG d.proj d.sets.starBonds).adjoint ∘ₗ reFormL2Operator hG β ∘ₗ
    lieFormProj hG d.proj d.sets.starBonds

variable {hG d}

/-- `O_{β + β'} = O_β + O_{β'}`. -/
theorem starFormOperator_add (β β' : BilinForm ℂ (Form1 N (L * m))) :
    d.starFormOperator hG (β + β') = d.starFormOperator hG β + d.starFormOperator hG β' := by
  simp only [starFormOperator, reFormL2Operator_add, LinearMap.add_comp, LinearMap.comp_add]

/-- `O_{r β} = r O_β` for a real `r`. -/
theorem starFormOperator_ofReal_smul (r : ℝ) (β : BilinForm ℂ (Form1 N (L * m))) :
    d.starFormOperator hG ((r : ℂ) • β) = r • d.starFormOperator hG β := by
  simp only [starFormOperator, reFormL2Operator_ofReal_smul, LinearMap.smul_comp,
    LinearMap.comp_smul]

/-- **The operator of the transposed form is the transpose**: `O_{βᵀ} = O_βᵀ`. -/
theorem starFormOperator_flip (β : BilinForm ℂ (Form1 N (L * m))) :
    d.starFormOperator hG β.flip = (d.starFormOperator hG β).adjoint := by
  simp only [starFormOperator, reFormL2Operator_flip, LinearMap.adjoint_comp,
    LinearMap.adjoint_adjoint, LinearMap.comp_assoc]

/-- **`Γ_β = ½(O_β + O_βᵀ)`**: the operator of the quadratic form `Re β(C B̃, C B̃)` is the
symmetric part of `O_β`, at data with a real invertible average (Core `def:unit-walks`(iii);
`starGammaOf_eq_adjoint_comp`). -/
theorem starGammaOf_eq_half_starFormOperator_add_adjoint
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) (β : BilinForm ℂ (Form1 N (L * m))) :
    d.starGammaOf hG β =
      (2 : ℝ)⁻¹ • (d.starFormOperator hG β + (d.starFormOperator hG β).adjoint) := by
  rw [d.starGammaOf_eq_adjoint_comp hG β hV, ← starFormOperator_flip, ← starFormOperator_add,
    ← reFormL2Operator_flip, ← reFormL2Operator_add, starFormOperator, LinearMap.smul_comp,
    LinearMap.comp_smul]

/-- **`Γ_β = O_β` for a symmetric `β`**, at data with a real invertible average
(`starGammaOf_eq_adjoint_comp_of_isSymm`). -/
theorem starGammaOf_eq_starFormOperator_of_isSymm
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) {β : BilinForm ℂ (Form1 N (L * m))}
    (hβ : β.IsSymm) : d.starGammaOf hG β = d.starFormOperator hG β :=
  d.starGammaOf_eq_adjoint_comp_of_isSymm hG hβ hV

/-- `⟪O_β x, y⟫ = ⟪M_β C x, C y⟫`, for the map `C` of the star bonds (`lieFormProj`). -/
private theorem inner_starFormOperator_eq (β : BilinForm ℂ (Form1 N (L * m)))
    (x y : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    ⟪d.starFormOperator hG β x, y⟫ = ⟪reFormL2Operator hG β
      (lieFormProj hG d.proj d.sets.starBonds x), lieFormProj hG d.proj d.sets.starBonds y⟫ := by
  rw [starFormOperator, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.comp_apply]

/-- `⟪O_β x, y⟫ = Re β(C x, C y)`, at data with a real invertible average. -/
theorem inner_starFormOperator (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
    (β : BilinForm ℂ (Form1 N (L * m)))
    (x y : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    ⟪d.starFormOperator hG β x, y⟫ =
      (β (d.proj (lieForm hG _ x.ofLp)) (d.proj (lieForm hG _ y.ofLp))).re := by
  have hP (B : d.sets.starBonds → LieSpace hG) (μ : Fin 4) (z : Site (L * m)) :
      d.proj (lieForm hG d.sets.starBonds B) μ z ∈ G.lie :=
    hV.unitProj_apply_mem_lie hG (lieForm_apply_mem B) μ z
  rw [inner_starFormOperator_eq, inner_reFormL2Operator_apply, valForm1L2_lieFormProj hP,
    valForm1L2_lieFormProj hP]

variable [NeZero N] [NeZero m]

/-- **The operator of a translated form is the translated operator** (Supplement
`S-sec:symbols`): `O_{β'} T = T O_β` for the translation `T` of the star bonds, if the pull-back
of the forms along the translation carries `β'` to `β` and leaves the data invariant.  Both factors
of `O_β` are covariant (`lieFormProj_comp_starRep`, `reFormL2Operator_comp_bondTranslationRep`) and
the translations preserve the scalar products. -/
theorem starFormOperator_starRep (hS : d.sets.IsTranslationInvariant) {a : Site m}
    (ha : d.IsInvariant hG (LatticeSymm.translation a)) (hL : Odd L)
    {β β' : BilinForm ℂ (Form1 N (L * m))}
    (hβ : ∀ X X' : Form1 N (L * m),
      β' (((LatticeSymm.translation a).scale L).formPullback d.config X)
        (((LatticeSymm.translation a).scale L).formPullback d.config X') = β X X')
    {H : Type*} [AddCommGroup H] (φ : H →+ Site m) {g : Multiplicative H} (hg : φ g.toAdd = a)
    (f : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    d.starFormOperator hG β' (d.sets.starRep hS φ _ g f) =
      d.sets.starRep hS φ _ g (d.starFormOperator hG β f) := by
  subst hg
  have hu := d.sets.isUnitary_starRep hS φ (E := LieSpace hG)
  have hv := isUnitary_bondTranslationRep (φ := (scaleSiteHom L).comp φ) (hG := hG)
  have hC := lieFormProj_comp_starRep hG d.sets hS φ (C := d.proj) (C' := d.proj) g fun B ↦ by
    simpa only [LatticeSymm.formPullback_scale_translation_apply] using
      IsInvariant.proj_formPullback hS hL ha B
  have hM := reFormL2Operator_comp_bondTranslationRep hG ((scaleSiteHom L).comp φ) (β := β)
    (β' := β') g fun B B' ↦ by
      have h := hβ B B'
      simp only [LatticeSymm.formPullback_scale_translation_apply] at h
      exact h
  refine ext_inner_right ℝ fun y ↦ ?_
  obtain ⟨y, rfl⟩ : ∃ y', d.sets.starRep hS φ (LieSpace hG) g y' = y :=
    ⟨d.sets.starRep hS φ _ g⁻¹ y, by rw [Representation.self_inv_apply]⟩
  simp only [LinearMap.ext_iff, LinearMap.comp_apply] at hC hM
  rw [hu.inner_map_map, inner_starFormOperator_eq, inner_starFormOperator_eq, hC, hC, hM,
    hv.inner_map_map]

end UnitFormData

end CoreLean.WilsonLoop
