module

public import CoreLean.WilsonLoop.Core.ChainThirdField
public import CoreLean.WilsonLoop.Core.CubeFieldOnSupport
public import CoreLean.WilsonLoop.Core.NestedSourceSolution

/-!
# The form of the third link on a smaller Dirichlet domain

The form `𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})` of `lem:third-link-identity` is formed with the support `W` of
the label, the third field of the chain with a Dirichlet domain `A ⊆ W` around which the walks stay
in `W` (Core, `def:chain-fields`).  The two agree, with the same source (Core, the last sentences of
the proof of `lem:cut-source`): the constraint field `𝔟^{(0)}_{1,2}` vanishes at the bonds of the
layer zero, where the data `𝖵^{(0)}` and the configuration `U_{1,2}` are both the field `V` of the
layer zero, and the bonds of `W` which are not bonds of `A` are of this layer.

## Main statements

* `Label.RChoice.ThirdLinkHyp.apply_zero_eq_averages`: `𝖵^{(0)} = 𝖵^{(0)}_{1,2}` at the layer zero.
* `Label.RChoice.ThirdLinkHyp.principalConstraintField_eq_zero_of_scale_eq_zero`: the constraint
  field `𝔟^{(0)}_{1,2}` vanishes there.
* `Label.RChoice.ChainHyp.thirdLinkForm_eq_solution_of_support`: the form of the third link as the
  function `𝓗` of the domain `A`.

## References

* Core, `lem:third-link-identity`, `lem:cut-source`, `def:chain-fields`, `lem:nested-dirichlet`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceIndex SequenceOperators RetainedVariational WalkLocal RetainedGauge
  LatticePaths PairConcrete BlockFormDirichlet

open scoped Label

namespace Label

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {a c₀ : ℝ}
  {PN : PropagatorNumbers C.L K'.R₂}

/-- **The data `𝖵^{(0)}` of the label and the averages of `U_{1,2}` agree at the layer zero** (Core,
`lem:third-link-identity`, `def:chain-fields`): both are the field of the layer zero of `V`. -/
theorem RChoice.ThirdLinkHyp.apply_zero_eq_averages {B₃' : ℝ}
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀)
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) (hn : n ≠ 0)
    (HUc : cutSeq[hρ, hL, 𝔟].MinimiserUniquenessHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃')
    {b : Fin 4 × Site (C.cellNum 0)} (hb : b ∈ ℓ.toDomainSeq.layerBonds 0 (Nat.zero_le _))
    (hbW : b ∈ C.bondsWithin 0 (Nat.zero_le _) ℓ.supportPlus) :
    V₀ 0 b.1 b.2 = Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) 0 b.1 b.2 := by
  obtain ⟨μ, y⟩ := b
  obtain ⟨x, hx⟩ : ∃ x : Site C.size, x.cast C.cellNum_zero.symm = y :=
    ⟨y.cast C.cellNum_zero, (Site.castEquiv C.cellNum_zero).symm_apply_apply y⟩
  cases hx
  obtain ⟨h₀, h₁⟩ := DomainSeq.mem_layerBonds_zero_cast_iff.1 hb
  have hsub := hρ.chainCutSeq_Ω_one_subset hL 𝔟.M₁_le 𝔟.eMc_add_two_le
  have hold : (μ, x.cast C.cellNum_zero.symm) ∈ (hρ.chainOldSeq hL).layerBonds 0 (Nat.zero_le _) := by
    refine DomainSeq.mem_layerBonds_zero_cast_iff.2 ?_
    rw [AreSmallOld.chainOldSeq_Ω, hρ.chainOldΩ_one]
    exact ⟨h₀, h₁⟩
  have hav : Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) 0 μ (x.cast C.cellNum_zero.symm) =
      hρ.chainCutField 𝔟 hL V W₀ μ x := by
    rw [Data.averages, dite_eq_left (Nat.zero_le _), C.toScales.fieldAverage_zero_apply 𝔟.hr (Nat.zero_le _)
      C.cellNum_zero]
    exact congrArg (hρ.chainCutField 𝔟 hL V W₀ μ) ((Site.castEquiv C.cellNum_zero).apply_symm_apply x)
  refine (H₀.data_eq 0 (Nat.zero_le _) _ hb hold hbW).trans (Eq.trans ?_ hav.symm)
  rw [AreSmallOld.chainCutField,
    extend_background_apply_of_notMem_Ω_one (H.isMinimal_chainCutMember HUc).1.2
      (fun h ↦ h₀ (hsub h)) (fun h ↦ h₁ (hsub h)),
    hρ.background_chainCutData_apply hn V W₀ (b := (μ, x)) h₀ h₁, Data.background_apply]

/-- **The constraint field `𝔟^{(0)}_{1,2} = 𝖻(𝖵^{(0)}, 𝖵^{(0)}_{1,2})` vanishes at the bonds of the
layer zero** (Core, `lem:third-link-identity`, `def:chain-fields`), for the data `𝖵^{(0)}` continued
off `W⁺` by the averages of `U_{1,2}`. -/
theorem RChoice.ThirdLinkHyp.principalConstraintField_eq_zero_of_scale_eq_zero {B₃' : ℝ}
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀)
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) (hn : n ≠ 0)
    (HUc : cutSeq[hρ, hL, 𝔟].MinimiserUniquenessHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃')
    (c : LBond ℓ.toDomainSeq.toSeqDom) (hc : c.scale = 0) :
    principalConstraintField ℓ.toDomainSeq.toSeqDom
      ((Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀
        (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀))).toLayer ℓ.toDomainSeq)
      ((Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)).toLayer ℓ.toDomainSeq) c = 0 := by
  have key : ∀ (j : ℕ) (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j))
      (hb : b ∈ ℓ.toDomainSeq.layerBonds j hj), j = 0 →
      principalConstraintField ℓ.toDomainSeq.toSeqDom
        ((Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀
          (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀))).toLayer ℓ.toDomainSeq)
        ((Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)).toLayer ℓ.toDomainSeq)
        (ℓ.toDomainSeq.toLBond hj b hb) = 0 := by
    intro j hj b hb hj0
    subst hj0
    refine DomainSeq.principalConstraintField_toLayer_eq_zero hj hb ?_
      fun i hi ↦ absurd hi (Nat.succ_ne_zero i)
    by_cases hbW : b ∈ C.bondsWithin 0 hj ℓ.supportPlus
    · exact (Data.piecewise_apply_of_mem hj hbW).trans (H₀.apply_zero_eq_averages H hn HUc hb hbW)
    · exact Data.piecewise_apply_of_notMem hj hbW
  have hceq : ℓ.toDomainSeq.toLBond c.2.1 _ (ℓ.toDomainSeq.mem_layerBonds_lbondSite c) = c :=
    ℓ.toDomainSeq.layerBondEquiv.right_inv c
  exact (congrArg _ hceq.symm).trans
    (key c.scale c.2.1 _ (ℓ.toDomainSeq.mem_layerBonds_lbondSite c) hc)

/-- **The form of the third link is the function `𝓗` of a smaller domain** (Core, `lem:cut-source`,
the last sentences of its proof, with `lem:nested-dirichlet`(ii), (iv)), for a support `A` of the
sequence of the label which lies in `W`, and for any linearising map and fixed point of the pair
`(U_{1,2}, J(U_{1,2}))` on `A`. -/
theorem RChoice.ChainHyp.thirdLinkForm_eq_solution_of_support
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hKm : K.IsMoveSmall G C.L) (hCpf : 0 ≤ K.Cpf) (ha : 0 < a)
    (hE : HasExpansionFixedPoint K' 𝔟.hr 𝔟.hG PN K a)
    (hP : HasPairData 𝔟.hG C.L K'.eM₁ K'.R₂ PN.R₁ c₀) (hQ : HasLieValuedAverages 𝔟.hG C.L c₀)
    (hI : HasBondLift G C.L c₀) (hI' : HasLieValuedBondLift G C.L c₀) (hα₀c : α₀ ≤ c₀)
    {θ θ₁ : Site C.size → ℝ} (hθ : ℓ.IsChainCut P ρ.treated 𝔟.eMc θ θ₁)
    (T : ℓ.toDomainSeq.Support K'.eM₁ H.isOfMinimiser.eM₁_le K'.R₂) (hT : T.sites ⊆ ℓ.support)
    (hT₀ : n = 0 → T.sites = univ) :
    (∃ C' F, IsFixedPointPair (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus T.sites)
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) a C' F) ∧
    retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus T.sites)
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) =
    retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus T.sites)
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
      (hρ.chainLiftSource 𝔟 hL V W₀ θ θ₁) ∧
    ∀ {C' : Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) →
        (retainedLayerBonds ℓ.toDomainSeq.toSeqDom (C.toTorus T.sites) → Matrix (Fin N) (Fin N) ℂ)}
      {F : Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) →
        Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) →
          Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom)},
      IsFixedPointPair (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus T.sites)
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
        (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) a C' F →
      Form1.cast ℓ.toDomainSeq.size_eq_N0
          (ℓ.thirdLinkForm 𝔟 V₀ (hρ.chainCutField 𝔟 hL V W₀) (2 * α₁) K.a₅) =
        retainedNestedDirichletSolution (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus T.sites)
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
          (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) C' F
          (principalConstraintField ℓ.toDomainSeq.toSeqDom
            ((Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀
              (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀))).toLayer ℓ.toDomainSeq)
            ((Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)).toLayer ℓ.toDomainSeq))
          (retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus T.sites)
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
            (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
              ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
            (hρ.chainLiftSource 𝔟 hL V W₀ θ θ₁)) := by
  have h𝔟 := H.isOfMinimiser
  have hR₂ : 5 < K'.R₂ := by
    have h₁ := K'.twentyOne_mul_le_R₂
    have h₂ := C.three_le_L
    omega
  have hRM : 2 * ℓ.toDomainSeq.toSeqDom.L ≤
      ℓ.toDomainSeq.toSeqDom.R * ℓ.toDomainSeq.toSeqDom.L ^ ℓ.toDomainSeq.toSeqDom.mM :=
    C.two_mul_L_le_mul_pow_eM
  have h𝒩 : RetainedBaseNeighbourhood ℓ.toDomainSeq.toSeqDom K'.eM₁ PN.R₁ (C.toTorus T.sites)
      (Site.cast ℓ.toDomainSeq.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size))) := ℓ.retainedBaseNeighbourhood_supportPlus le_rfl ℓ.toDomainSeq (fun _ ↦ Subset.rfl) PN
    (h𝔟.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) hT
  have hbd : RetainedBaseFieldBounds (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG
      (Site.cast ℓ.toDomainSeq.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0) α₀ := H.retainedBaseFieldBounds_chainCutField hα₀.le ℓ.toDomainSeq hρ.Ω_subset_chainOldΩ
  -- the two domains
  obtain ⟨Wₛ, hWₛ⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  have hΩ : C.toTorus T.sites ⊆ C.toTorus ℓ.support := Scales.toTorus_mono hT
  have hWide : ℓ.toDomainSeq.toSeqDom.IsWide (C.toTorus T.sites) := T.isWide hR₂
  have hWide' : ℓ.toDomainSeq.toSeqDom.IsWide (C.toTorus ℓ.support) := hWₛ ▸ Wₛ.isWide hR₂
  have hPair : RetainedNestedDirichletPairData (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG
      (C.toTorus T.sites) ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) := hP.of_sites_eq (ℓ.fitsBlock_toDomainSeq_of_isOfMinimiser h𝔟) T rfl hα₀.le hα₀c h𝒩 hbd
  have hPair' := H.retainedNestedDirichletPairData_label hP hα₀.le hα₀c
  have hGt : retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus ℓ.support)
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) =
      retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus T.sites)
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) :=
    retainedSecondProjectedGreen_eq_of_subset hΩ hWide hRM hPair hPair'
  -- the fixed points on the two domains
  obtain ⟨C₁, F₁, h₁⟩ := H.exists_isFixedPointPair_chainCutField hα₀ hα₁ hE
  obtain ⟨C₂, F₂, h₂⟩ := hE ℓ.toDomainSeq (ℓ.fitsBlock_toDomainSeq_of_isOfMinimiser h𝔟) _ T _ α₀ α₁ hα₀
    hα₁ (h𝔟.M₁_eq ▸ H.isSmall) (hρ.chainCutField 𝔟 hL V W₀) _ h𝒩 hbd
  have hJ := H.retainedSecondProjectedGreen_chainLiftSource hP hQ hI hI' hα₀.le hα₀c hK hθ
  refine ⟨⟨C₂, F₂, h₂.isFixedPointPair⟩, by rw [← hGt, hJ], fun {C' F} hF ↦ ?_⟩
  set V₁ := Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) with hV₁
  set V₀' := Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀ V₁ with hV₀'
  -- the constraint field in the rows of the data
  have hdev := DomainSeq.norm_toLayer_piecewise_mul_inv_sub_one_le hα₁ H₀.norm_sub_one_le
  have hc₅ := H.isSmall.α₁_le_c₅ hCpf hα₀.le
  have hα₁' : α₁ ≤ 1 / 2 := hc₅.trans hKm.c₅_le_half
  have hrows := DomainSeq.dataRows_mem_rowPolydisc G.isLogRadius_logRadius
    (mul_nonneg zero_le_two hα₁)
    (fun c ↦ (hdev c).trans (hc₅.trans hKm.c₅_le_logRadius)) fun c ↦
      (DomainSeq.norm_dataRows_le ((hdev c).trans hα₁')).trans
        (mul_le_mul_of_nonneg_left (hdev c) zero_le_two)
  have hB := h₂.lift_le _ (rowPolydisc_subset_rowPolydiscC hrows)
  have hμ : retainedBackgroundConstraint (V₁.toLayer ℓ.toDomainSeq)
      (ℓ.toDomainSeq.dataRows V₀' V₁) = principalConstraintField ℓ.toDomainSeq.toSeqDom
        (V₀'.toLayer ℓ.toDomainSeq) (V₁.toLayer ℓ.toDomainSeq) :=
    congrArg (principalConstraintField _ · _) (funext fun c ↦
      DomainSeq.retainedBackgroundMovedData_dataRows ((hdev c).trans_lt (by linarith)))
  rw [hμ] at hB
  -- it vanishes at the bonds which are not bonds of the smaller domain
  have hsupp : RetainedDirichletLayerSupport (S := ℓ.toDomainSeq.toSeqDom) (C.toTorus T.sites)
      (principalConstraintField ℓ.toDomainSeq.toSeqDom (V₀'.toLayer ℓ.toDomainSeq)
        (V₁.toLayer ℓ.toDomainSeq)) := by
    intro c hc
    have hc0 : c.scale = 0 := scale_eq_zero_of_notMem_retainedLayerBonds
      (S := ℓ.toDomainSeq.toSeqDom) (Ω := C.toTorus T.sites) hWide hRM hc
    have hn : n ≠ 0 := fun h ↦ hc (by
      rw [hT₀ h]
      exact DomainSeq.mem_retainedLayerBonds_toTorus_iff.2
        (Scales.mem_bondsWithin.2 ⟨mem_univ _, mem_univ _⟩))
    exact H₀.principalConstraintField_eq_zero_of_scale_eq_zero H hn
      (h𝔟.minimiserUniquenessHyp_chainCutSeq hK hρ hL) c hc0
  have hsol := h₂.isFixedPointPair.solution_eq_of_subset (S := ℓ.toDomainSeq.toSeqDom)
    (Ω := C.toTorus T.sites) (Ω' := C.toTorus ℓ.support) hΩ hWide hWide' hRM hPair hPair' ha h₁ hsupp
    (retained_nested_projected_green_supported (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus T.sites)
      _ _ _) hB h₂.source_le
  refine (H.thirdLinkForm_eq_solution_chainLiftSource H₀ hα₀ hα₁ hK hKm hCpf hE hP hQ hI hI' hα₀c hθ
    h₁).trans ?_
  rw [← hJ, hGt, hsol]
  refine (h₂.isFixedPointPair.solution_eq hF hB
    (retained_nested_projected_green_supported (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG (C.toTorus T.sites)
      _ _ _) h₂.source_le).trans ?_
  rw [← hGt, hJ]

end Label

end WilsonLoop

end CoreLean

end
