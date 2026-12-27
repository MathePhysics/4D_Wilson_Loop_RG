module

public import CoreLean.WilsonLoop.Core.ChainLabelData
public import CoreLean.WilsonLoop.Core.ChainRealThird

/-!
# The chain at the new background is the chain of the members

`prop:chain-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): at the pair of the new
background `U_n`, and with the forms `𝓗_n(𝔟_Λ)`, `𝓗_𝒴(𝔟_1)` and `𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})` of
the identities of the chain, the configurations `c₃, c₂, c₁` of `def:chain-pair` are the
restrictions of `U_{n,Λ}`, `U_1` and `U^{(0)}_n`.  The three statements are proved in
`Core/ChainReal.lean` and `Core/ChainRealThird.lean`, each under the hypotheses of `thm:minimiser`
on its supports.  Here they are joined: these hypotheses hold at the numbers of the theorem, for all
domains of `def:chain-pair` (`Core/ChainMinimiserSetting.lean`), the second configuration enters the
third, and the data of the label in the components are those of `def:label-data`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsChainDomains`: the domains `Y₁, Y₂, Y₃` of `def:chain-pair`.
* `CoreLean.WilsonLoop.Label.RChoice.IsNewBackgroundArguments`: the arguments of the chain at the
  pair of the new background, with the forms of the identities.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_chainConfig_eq`: `prop:chain-real`.

## Implementation notes

* **The gauge of the boxes.**  The hypotheses ask, in every component, that the field `B'` of
  `def:label-data`(i) is defined at the pair of `U_n`
  (`Label.IsSmallOld.LabelDataHyp.norm_sub_one_lt`), without which `𝖵^{(0)}_X[U_n]` has no meaning.
  This is weaker than the gauge of `def:box-fluctuation`(iv), and given by it through `Π^Θ_X ≠ 0`.
  It is not a consequence of `Π^Θ_X ≠ 0` alone.  The Core takes the fields of the term in this
  gauge where it gives the hypotheses of the proposition (the proof of `prop:chain-regular`).
* **The field of the label.**  `F = V₀` on the bonds with an end in `W_h^{∼1}` is the field
  `oldField_eq` of `LabelDataHyp`, in every component.

## References

* Core, `prop:chain-real`, `def:chain-pair`, `def:label-data`, `lem:label-data-background`,
  `lem:third-link-identity`, `prop:chain-identities`, `thm:minimiser`, `thm:background-field`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open SupportField

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-- **The domains of the chain at a pair** (Core, `def:chain-pair`) for the treated components `𝒳`:
`Y₂` and `Y₃` are unions of cubes of `π_n`, and `Y₁` one of cubes of `π_n` or of the grid of the
side `(M/L)a_n`, here of any grid whose side is a multiple of `L M_c a_n`, as both are by
`M ≥ L² M_c`.  `Y₁` contains the components
which it meets.  Of the conditions `Y₁^∼ ⊂ Y₂`, `Y₂^∼ ⊂ Y₃` the inclusions are enough here, and the
connectedness is not used. -/
structure IsChainDomains (ℓ : Label C n) (𝔟 : BoundaryParams C G)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (Y₁ Y₂ Y₃ : Finset (Site C.size)) : Prop where
  /-- `Y₁` is a union of cubes of the side `L M_c a_n`. -/
  isUnion₁ : (C.grid (𝔟.eMc + 1 + n) (by
    have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; have := ℓ.ord_le; omega)).IsUnion Y₁
  /-- `Y₂` is a union of cubes of `π_n`. -/
  isUnion₂ : (C.pi n ℓ.ord_le).IsUnion Y₂
  /-- `Y₃` is a union of cubes of `π_n`. -/
  isUnion₃ : (C.pi n ℓ.ord_le).IsUnion Y₃
  /-- `Y₁` contains the treated components which it meets. -/
  unionSites_subset : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
    (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁
  /-- `Y₁ ⊆ Y₂`. -/
  subset₁₂ : Y₁ ⊆ Y₂
  /-- `Y₂ ⊆ Y₃`. -/
  subset₂₃ : Y₂ ⊆ Y₃

variable [CompactSpace G.carrier] [NeZero N]

/-- **The arguments of the chain at the new background** (Core, `prop:chain-real`): the pair is that
of the gauge field `U`, a continuation of `U_n`, the objects of the boxes are those of the members,
and the forms are `𝐇₃ = 𝓗_n(𝔟_Λ)`, `𝐇₂ = 𝓗_𝒴(𝔟_1)` and `𝐇₁ = 𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})`. -/
structure RChoice.IsNewBackgroundArguments {P : OperationParams} (ρ : ℓ.RChoice)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (hρ : ρ.TreatsSmallOld P)
    (Kd : BackgroundFieldNumbers) (K : CriticalExpansionNumbers) (ε₁ α₁ : ℝ)
    (V W₀ V₀ : Data G C.toScales) (VΛ Vn : GField G (C.cellNum n)) (U : GField G C.size)
    (A : ℓ.ChainArguments N) : Prop where
  /-- The configuration of the pair is `U_n`. -/
  config_eq : A.config = U.toConfig
  /-- The fields of the boxes are `V^r_Λ`. -/
  boxField_eq : A.boxField = VΛ.toConfig
  /-- The reference data of the boxes are `V_0`. -/
  cutReference_eq : A.cutReference = W₀.toComplex
  /-- `𝐇₃ = 𝓗_n(𝔟_Λ)`. -/
  form₃_eq : A.form₃ = (hρ.chainNewSeq hL).complexAxialForm 𝔟.hG
    (ℓ.support ∪ ℓ.treatedRegion ρ.treated) (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆
    ((ℓ.chainBoxData P ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL))
  /-- `𝐇₂ = 𝓗_𝒴(𝔟_1)`. -/
  form₂_eq : A.form₂ = (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).complexAxialForm 𝔟.hG
    (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (hρ.chainOuterAverages 𝔟 hL V VΛ)
    (hρ.chainBoxField 𝔟 hL V VΛ) (Kd.Cd * ε₁) Kd.B₆ ((ℓ.chainCutData P ρ.treated V W₀).toLayer
      (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le))
  /-- `𝐇₁ = 𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})`. -/
  form₁_eq : A.form₁ = ℓ.thirdLinkForm 𝔟 V₀ (hρ.chainCutField 𝔟 hL V W₀) (2 * α₁) K.a₅

/-- **The chain at the new background** (Core, `prop:chain-real`): there is `c > 0`, depending on
`G`, `r` and `L`, with the following property.  Let the hypotheses of `lem:third-link-identity` hold
(`ChainHyp`, `ThirdLinkHyp`), with `thm:minimiser`, `thm:background-field` and
`lem:critical-expansion` at the numbers, let the domains be as in `def:chain-pair`, and let `Π^Θ_X`
not vanish in the components `X ⊆ Y₁`, with the hypotheses of `lem:label-data-background`
(`LabelDataHyp`).  Let the averages of `U_{n,Λ}`, `U_1` and `U^{(0)}_n` on the layers of the
localised sequences be regular with constants `ε₃, ε₂, ε`, at regular centres of the links in whose
polydiscs they lie (`DomainSeq.IsCentreFor`).  At the arguments of the new background, with the data
of `def:label-data` in the components, `c₃`, `c₂` and `c₁` are the restrictions of `U_{n,Λ}`, `U_1`
and `U^{(0)}_n`, to `Y₃ ∩ (W⁺ ∪ 𝒵)`, `Y₂ ∩ (𝒴 ∩ W⁺)` and `Y₁ ∩ (W⁺ ∪ 𝒵)`. -/
theorem RChoice.ChainHyp.exists_chainConfig_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ c' : ℝ} {V W₀ V₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {eMc : ℕ}
      -- the hypotheses of `lem:third-link-identity`
      (_ : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : ThirdLinkHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀ α₁ V W₀ V₀), 0 < α₀ → 0 ≤ α₁ → n ≠ 0 →
      -- the theorems at the numbers
      K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      HasSupportBackgroundField K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd →
      HasCriticalExpansion K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN K →
      K.c₄' ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L → K.IsMoveSmall G C.L →
      K'.IsStageFieldConstant 𝔫.cubeTest.hr 𝔫.cubeTest.hG c' →
      K'.IsLabelPairConstant 𝔫.cubeTest.hr 𝔫.cubeTest.hG c' →
      𝔫.MinimiserSetting K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc → 𝔫.UsesMeanTransports →
      -- the numbers of the operation
      0 < 𝔫.κs → 𝔫.κs ≤ 1 / 4 → 2 * P.aStar ≤ c' →
      (∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c') →
      -- the domains, and the averages of the members
      ∀ {Y₁ Y₂ Y₃ : Finset (Site C.size)},
      ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ Y₂ Y₃ →
      ∀ {ε ε₂ ε₃ : ℝ}, K'.B₃ * ε₁ ≤ c → K'.B₃ * ε ≤ c → K'.B₃ * ε₂ ≤ c → K'.B₃ * ε₃ ≤ c →
      ∀ {Z : ℓ.ChainCentre G},
      (hρ.newSeqOn 𝔫.toBoundaryParams hL Y₃).IsCentreFor 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
        (hρ.firstLink 𝔫.toBoundaryParams hL Z) (hρ.chainBoxField 𝔫.toBoundaryParams hL V VΛ) ε₃ →
      (hρ.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreFor 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus))
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (hρ.secondLink 𝔫.toBoundaryParams hL Z)
        (hρ.chainCutField 𝔫.toBoundaryParams hL V W₀) ε₂ →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreFor 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
        (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z)
        (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀) ε →
      -- the fields of the term in the components
      ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn →
      ∀ {R : SignedPerm (Fin 4)} {s : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
        {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
        {ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      (∀ X ∈ ℓ.componentsIn ρ.treated Y₁,
        ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X),
            ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth n b.1 b.2 =
              V n b.1 b.2) →
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
        (hρ X (mem_componentsIn.1 hX).1).LabelDataHyp hL 𝔫 R s V₀ Z.oldField (Θ X)
          (ℓ.boxPairReferenceAt P X 𝔫 R s (z X) (C.complexAverages U.toConfig n))) →
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
        (hρ X (mem_componentsIn.1 hX).1).IsLabelDataCentre hL 𝔫 V₀ Z.oldField
          (C.complexAverages U.toConfig n)
          (ℓ.boxPairReferenceAt P X 𝔫 R s (z X) (C.complexAverages U.toConfig n)) (ZX X)) →
      -- the arguments
      ∀ {A : ℓ.ChainArguments N},
      ρ.IsNewBackgroundArguments 𝔫.toBoundaryParams hL hρ Kd K ε₁ α₁ V W₀ V₀ VΛ Vn U A →
      A.HasLabelData (𝒳 := ℓ.componentsIn ρ.treated Y₁) (fun X hX ↦ hρ X (mem_componentsIn.1 hX).1)
        hL 𝔫 ZX (fun X ↦ (ZX X).data.toComplex) (fun X ↦ (ZX X).coord.toForms) →
      (∀ b ∈ bondsIn (Y₃ ∩ ℓ.chainNewSupport ρ.treated),
        hρ.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₃ Z A b.1 b.2 =
          hρ.chainBoxField 𝔫.toBoundaryParams hL V VΛ b.1 b.2) ∧
      (∀ b ∈ bondsIn (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus)),
        hρ.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₂ Y₃ Z A b.1 b.2 =
          hρ.chainCutField 𝔫.toBoundaryParams hL V W₀ b.1 b.2) ∧
      ∀ b ∈ bondsIn (Y₁ ∩ ℓ.chainNewSupport ρ.treated),
        hρ.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A b.1 b.2 =
          ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀ b.1 b.2 := by
  obtain ⟨c₁, hc₁, h₁⟩ := RChoice.ChainHyp.exists_firstConfig_eq hr L
  obtain ⟨c₂, hc₂, h₂⟩ := RChoice.ChainHyp.exists_secondConfig_eq hr L
  obtain ⟨c₃, hc₃, h₃⟩ := RChoice.ChainHyp.exists_thirdConfig_eq hr L
  obtain ⟨c₄, hc₄, h₄⟩ := RChoice.ChainHyp.exists_labelData_apply_eq hr L
  refine ⟨min (min c₁ c₂) (min c₃ c₄), lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄),
    fun {C} hCL {n ℓ P 𝔫} h𝔫 {hL ρ hρ K' Kd K ε₁ α₀ α₁ c' V W₀ V₀ VΛ Vn eMc} H H₀ hα₀ hα₁ hn hK'
      {PN} hS hE hK hKm hc' hp hM h𝔱 hκ hκ' hP hδ {Y₁ Y₂ Y₃} hY {ε ε₂ ε₃} hε₁c hεc hε₂c hε₃c {Z}
      hZ₃ hZ₂ hZ₁ {U} hU {R s z Θ ZX} hV hD hZX {A} hA hAX ↦ ?_⟩
  simp only [le_min_iff] at hε₁c hεc hε₂c hε₃c
  have hsec := h₂ hCL h𝔫 H hK' hS h𝔱 hY.isUnion₂ hY.isUnion₃ hY.subset₂₃ hε₁c.1.2 hε₃c.1.2 hε₂c.1.2
    hU hZ₃ hZ₂ hA.config_eq hA.boxField_eq hA.cutReference_eq hA.form₃_eq hA.form₂_eq
  have hF : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn ρ.treated Y₁) 1) →
        Z.oldField i b.1 b.2 = V₀ i b.1 b.2 := fun i hi b hb hbW ↦ by
    rcases Scales.mem_bondsMeeting.1 hbW with h | h <;>
      obtain ⟨X, hX, hx⟩ := mem_chainNbhd.1 h
    · exact (hD X hX).oldField_eq i hi b hb (Scales.mem_bondsMeeting.2 (.inl hx))
    · exact (hD X hX).oldField_eq i hi b hb (Scales.mem_bondsMeeting.2 (.inr hx))
  refine ⟨h₁ hCL h𝔫 H hK' hS h𝔱 hY.isUnion₃ hε₁c.1.1 hε₃c.1.1 hU hZ₃ hA.config_eq hA.boxField_eq
    hA.form₃_eq, hsec, h₃ hCL h𝔫 H H₀ ⟨hn, hα₀, hα₁, hK', hE, hK⟩ hKm h𝔱 hY.isUnion₁
    hY.unionSites_subset hY.subset₁₂ hε₁c.2.1 hεc.2.1 hU hZ₁ hF hA.config_eq
    (fun X hXY i hi b hb hbX ↦ ?_) hsec hA.form₁_eq⟩
  -- the data of the label in a component
  rw [hAX X hXY]
  exact h₄ hCL h𝔫 H hc' hp hM h𝔱 hκ hκ' hP hδ hε₁c.2.2 hU (mem_componentsIn.1 hXY).1 (hV X hXY)
    (hD X hXY) (hZX X hXY) i hi b hb hbX

end CoreLean.WilsonLoop.Label
