module

public import CoreLean.WilsonLoop.Core.ChainLiftSource
public import CoreLean.WilsonLoop.Core.ExpansionFixedPoint
public import CoreLean.WilsonLoop.Core.ThirdLinkIdentity

/-!
# The third field of the chain at the new background — `lem:cut-source`, the last sentence

The third field of the chain (Core, `eq:chain-fields`) is `𝓗^{(0)}_𝔧(s₁; 𝔟)`: the function `𝓗` of
the sequence of the label at the pair `(U_{1,2}, J(U_{1,2}))`, with the source `G̃(s₁)𝔧` of the
fixed-point map in the place of `G̃(s₁)J`, for the source `𝔧` of `eq:cut-source`.  The lemma says
that at the new background and at the parameters `s₁ = (1, …, 1)` it is the field
`𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})` of `lem:third-link-identity`.  This file proves the identity of the
two functions, `𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2}) = 𝓗(𝔟^{(0)}_{1,2}; G̃𝔧)` at the pair
`(U_{1,2}, J(U_{1,2}))`.  The third field of `eq:chain-fields` itself, at a general pair, has no
definition here: see the first of the implementation notes for what is left.

## Main statements

In the namespace `CoreLean.WilsonLoop.Label.RChoice.ChainHyp`:
* `exists_isFixedPointPair_chainCutField`: the linearising map and the fixed point at the pair
  exist.
* `thirdLinkForm_eq_solution_chainLiftSource`: **the identity in the last sentence of
  `lem:cut-source`**, for every such pair of maps.

## Implementation notes

* **What is not stated here.**  The right side is the third field of `eq:chain-fields` at the new
  background by three facts of the Core.  (a) The pair of the third field, `c_2` on `𝒴` and `U_2`
  elsewhere on `𝒲₂`, with the second entry `θJ_C + (1 - θ)𝕁_2`, is there `(U_{1,2}, J(U_{1,2}))`
  (`prop:chain-real`).  (b) The constraint field of the third field, cut to the bonds with both ends
  in a set `X^{∼-1}`, is there `𝔟^{(0)}_{1,2}` (the remark after `def:chain-fields`).  (c) The
  transform by `𝗄_2` is trivial there.
* **The field with a source.**  `retainedNestedDirichletSolution hG Ω U J C F μ f` is `𝓗(μ; f)`,
  formed from the linearising map `C` and the fixed point `F B f` of the map `Φ₀` with the source
  `f` (`IsFixedPointPair`).  It does not depend on the choice of `C` and `F`.
* **The parameters** `s₁ = (1, …, 1)`: the field is stated with the operators of the support `W`, as
  the identity of `lem:third-link-identity` is.  That the operators with parameters are these at the
  parameters one belongs to `lem:walk-expansion-parameters`(iii).
* **The constraint field** `𝔟^{(0)}_{1,2} = 𝖻(𝖵^{(0)}, 𝖵^{(0)}_{1,2})` is that of
  `principalConstraintField_label_eq_zero` (`Core/ThirdLinkBase.lean`), with the data `𝖵^{(0)}`
  continued by the averages of `U_{1,2}` off `W⁺`, as in `Label.thirdLinkForm`.

## References

* Core, `lem:cut-source`, `eq:chain-fields`, `eq:cut-source`, `eq:fixed-point-maps`,
  `lem:third-link-identity`, `lem:label-data-background`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceIndex SequenceOperators RetainedVariational WalkLocal RetainedGauge
  LatticePaths PairConcrete BlockFormDirichlet

namespace Label

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {a c₀ : ℝ}
  {PN : PropagatorNumbers C.L K'.R₂}

/-- The conclusion of `HasExpansionFixedPoint` at `U_{1,2}`, for the sequence of the label and its
support `W`. -/
private theorem RChoice.ChainHyp.exists_expansionField_chainCutField
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hE : HasExpansionFixedPoint K' 𝔟.hr 𝔟.hG PN K a) :
    ∃ C' F, IsFixedPointPair (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
        (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) a C' F ∧
      landauFieldNorm ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
        (fun _ ↦ 1)
        (retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
          (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
          (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))) ≤ a / 4 ∧
      ∀ B ∈ rowPolydiscC G (LBond ℓ.toDomainSeq.toSeqDom) (2 * α₁),
        landauFieldNorm ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
          (fun _ ↦ 1)
          (dirichletH0 (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
            (retainedBackgroundConstraint ((Data.averages 𝔟.hr
              (hρ.chainCutField 𝔟 hL V W₀)).toLayer ℓ.toDomainSeq) B)) ≤ a ∧
        expansionFieldOn ℓ.toDomainSeq.toSeqDom 𝔟.hG (C.toTorus ℓ.support)
            ((Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)).toLayer ℓ.toDomainSeq)
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0) (2 * α₁) K.a₅ B =
          retainedNestedDirichletSolution (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
            (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
              ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) C' F
            (retainedBackgroundConstraint ((Data.averages 𝔟.hr
              (hρ.chainCutField 𝔟 hL V W₀)).toLayer ℓ.toDomainSeq) B)
            (retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
              ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
              (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
                ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
              (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
                ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))) := by
  have h𝔟 := H.isOfMinimiser
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  have h := hE ℓ.toDomainSeq (ℓ.fitsBlock_toDomainSeq_of_isOfMinimiser h𝔟) _ W _ α₀ α₁ hα₀ hα₁
    (h𝔟.M₁_eq ▸ H.isSmall) (hρ.chainCutField 𝔟 hL V W₀) _
    (ℓ.retainedBaseNeighbourhood_supportPlus le_rfl ℓ.toDomainSeq (fun _ ↦ Subset.rfl) PN
      (h𝔟.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) hW.subset)
    (H.retainedBaseFieldBounds_chainCutField hα₀.le _ hρ.Ω_subset_chainOldΩ)
  rwa [hW] at h

/-- **The linearising map and the fixed point at the pair `(U_{1,2}, J(U_{1,2}))` exist** (Core,
`prop:linearising`, `prop:fixed-points`), for the sequence of the label and its support `W`. -/
theorem RChoice.ChainHyp.exists_isFixedPointPair_chainCutField
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hE : HasExpansionFixedPoint K' 𝔟.hr 𝔟.hG PN K a) :
    ∃ C' F, IsFixedPointPair (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) a C' F :=
  (H.exists_expansionField_chainCutField hα₀ hα₁ hE).imp fun _ ↦ .imp fun _ h ↦ h.1

/-- **The identity in the last sentence of `lem:cut-source`** (Core): the field
`𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})` of `lem:third-link-identity` is `𝓗(𝔟^{(0)}_{1,2}; G̃𝔧)`, the function
`𝓗` of the sequence of the label at the pair `(U_{1,2}, J(U_{1,2}))`, with the source `G̃𝔧` in the
fixed-point map, `𝔧` of `eq:cut-source`.  It is formed from any linearising map and fixed point of
the pair (`exists_isFixedPointPair_chainCutField`).

At the new background and at the parameters one, where the pair of the third field of
`eq:chain-fields` is `(U_{1,2}, J(U_{1,2}))` by `prop:chain-real`, its constraint field is
`𝔟^{(0)}_{1,2}` by the remark after `def:chain-fields`, and the transform by `𝗄_2` is trivial, the
right side is the third field.  These identifications are not stated here. -/
theorem RChoice.ChainHyp.thirdLinkForm_eq_solution_chainLiftSource
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hKm : K.IsMoveSmall G C.L) (hCpf : 0 ≤ K.Cpf)
    (hE : HasExpansionFixedPoint K' 𝔟.hr 𝔟.hG PN K a)
    (hP : HasPairData 𝔟.hG C.L K'.eM₁ K'.R₂ PN.R₁ c₀) (hQ : HasLieValuedAverages 𝔟.hG C.L c₀)
    (hI : HasBondLift G C.L c₀) (hI' : HasLieValuedBondLift G C.L c₀) (hα₀c : α₀ ≤ c₀)
    {θ θ₁ : Site C.size → ℝ} (hθ : ℓ.IsChainCut P ρ.treated 𝔟.eMc θ θ₁)
    {C' : Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) →
      (retainedLayerBonds ℓ.toDomainSeq.toSeqDom (C.toTorus ℓ.support) → Matrix (Fin N) (Fin N) ℂ)}
    {F : Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) →
      Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) →
        Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom)}
    (hF : IsFixedPointPair (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) a C' F) :
    Form1.cast ℓ.toDomainSeq.size_eq_N0
        (ℓ.thirdLinkForm 𝔟 V₀ (hρ.chainCutField 𝔟 hL V W₀) (2 * α₁) K.a₅) =
      retainedNestedDirichletSolution (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
        (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) C' F
        (principalConstraintField ℓ.toDomainSeq.toSeqDom
          ((Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀
            (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀))).toLayer ℓ.toDomainSeq)
          ((Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)).toLayer ℓ.toDomainSeq))
        (retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
          (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
          (hρ.chainLiftSource 𝔟 hL V W₀ θ θ₁)) := by
  obtain ⟨C₁, F₁, hF₁, hf, hB⟩ := H.exists_expansionField_chainCutField hα₀ hα₁ hE
  set V₁ := Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)
  set V₀' := Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀ V₁
  -- the rows of the data of the label against the averages of `U_{1,2}`
  have hdev := DomainSeq.norm_toLayer_piecewise_mul_inv_sub_one_le hα₁ H₀.norm_sub_one_le
  have hc₅ := H.isSmall.α₁_le_c₅ hCpf hα₀.le
  have hα₁' : α₁ ≤ 1 / 2 := hc₅.trans hKm.c₅_le_half
  have hrows := DomainSeq.dataRows_mem_rowPolydisc G.isLogRadius_logRadius
    (mul_nonneg zero_le_two hα₁)
    (fun c ↦ (hdev c).trans (hc₅.trans hKm.c₅_le_logRadius)) fun c ↦
      (DomainSeq.norm_dataRows_le ((hdev c).trans hα₁')).trans
        (mul_le_mul_of_nonneg_left (hdev c) zero_le_two)
  obtain ⟨hB₁, hB₂⟩ := hB _ (rowPolydisc_subset_rowPolydiscC hrows)
  have hμ : retainedBackgroundConstraint (V₁.toLayer ℓ.toDomainSeq)
      (ℓ.toDomainSeq.dataRows V₀' V₁) = principalConstraintField ℓ.toDomainSeq.toSeqDom
        (V₀'.toLayer ℓ.toDomainSeq) (V₁.toLayer ℓ.toDomainSeq) :=
    congrArg (principalConstraintField _ · _) (funext fun c ↦
      DomainSeq.retainedBackgroundMovedData_dataRows ((hdev c).trans_lt (by linarith)))
  rw [hμ] at hB₁ hB₂
  rw [thirdLinkForm, DomainSeq.expansionFormOn, DomainSeq.cast_expansionForm,
    ← H.retainedSecondProjectedGreen_chainLiftSource hP hQ hI hI' hα₀.le hα₀c hK hθ]
  exact hB₂.trans (hF₁.solution_eq hF hB₁
    (retained_nested_projected_green_supported 𝔟.hG _ _ _ _) hf)

end Label

end WilsonLoop

end CoreLean
