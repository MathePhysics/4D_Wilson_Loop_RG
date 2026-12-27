module

public import CoreLean.WilsonLoop.Core.ChainAtGaugedBackground
public import CoreLean.WilsonLoop.Core.ChainOperationField
public import CoreLean.WilsonLoop.Core.ChainRealThird

/-!
# The chain at the new background of a term

`prop:chain-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is a statement on fields
which satisfy (H1)–(H3).  `prop:chain-regular` gives these at the fields of a term on which an
operation acts, in the gauge of the boxes and but for the bound `α₁` of the third link
(`Label.RChoice.IsChainRegularTerm`).  Here the first is applied to the second, so that that bound
is the one hypothesis on the fields which is left.

## Main definitions

* `CoreLean.WilsonLoop.Label.RChoice.IsChainRealTerm`: the conclusion of `prop:chain-real` at the
  fields of a term.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.exists_isChainRealTerm`: it holds where
  `prop:chain-regular` does, for the bound `α₁` of the third link
  (`Label.RChoice.HasThirdLinkBound`).

## Implementation notes

* **The data in the components.**  `prop:chain-real` asks that the new background have the averages
  `V^{(N)}` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`
  (`ChainHyp.exists_complexAverages_eq_stageData`), and that the hypotheses of
  `lem:label-data-background` hold there.  The transformation into the gauge of the boxes gives the
  second from the first (`IsGaugeOfBoxes.labelDataHyp`).
* **The field `F`** of `def:label-data`(i) is any field which is that of the label next to `W_h`.
  It is transformed with the data of the label.

## References

* Core, `prop:chain-real`, `prop:chain-regular`, `lem:third-link-identity`,
  `lem:label-data-background`, `def:box-fluctuation`(iv), `eq:chain-constants`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.RChoice

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **`prop:chain-real` at the fields of a term** (Core), for the data `V` of the label, the block
field `Vt`, centres `z` of the boxes, a transformation `v` into the gauge of the boxes and reference
data `W₀`.  Let `V_n` be a field after the operation (`IsOperationField`), `Y₁, Y₂, Y₃, Y` domains
of the chain with `Y ⊆ W⁺ ∪ 𝒵`, `U` a continuation of the new background `U_n`, and `F` a field
which is `V` next to `W_h`.  Then there is a centre of the chain, formed at `U` for the data in the
gauge of the boxes, at which the three configurations of the chain are the restrictions of `U_{n,Λ}`
(that of the term itself), of `U_1`, and of the transform of the background `U^{(0)}_n` of the term
by `v` at the centres of the blocks.  Its links have the radius `C_dε`. -/
def IsChainRealTerm {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Vt : GField G (C.cellNum n))
    (V : Data G C.toScales) (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
    (ε₁ α₁ ε : ℝ) (v : Site C.size → G.carrier) (W₀ : Data G C.toScales) : Prop :=
  ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
  ∀ {Y₁ Y₂ Y₃ Y : Finset (Site C.size)},
    ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ Y₂ Y₃ Y → Y ⊆ ℓ.chainNewSupport ρ.treated →
  ∀ {U : GField G C.size}, restrict (ℓ.chainNewSupport ρ.treated) U =
    ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
  ∀ {F : Data G C.toScales},
    (∀ X ∈ ℓ.componentsIn ρ.treated Y₁, ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = V i b.1 b.2) →
  ∃ (ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (Z : ℓ.ChainCentre G),
    ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd ε
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
      (F.gauge v) (ρ.boxesBackground 𝔫 R s P Vt) Vn U R s z Y₁ Y₂ Y₃ ZX Z ∧
    ∀ {A : ℓ.ChainArguments N},
      ρ.IsNewBackgroundArguments 𝔫.toBoundaryParams hL hρ Kd Kc ε₁ α₁
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        (ρ.boxesBackground 𝔫 R s P Vt) Vn U A →
      A.HasLabelData (𝒳 := ℓ.componentsIn ρ.treated Y₁)
        (fun X hX ↦ hρ X (mem_componentsIn.1 hX).1) hL 𝔫 ZX (fun X ↦ (ZX X).data.toComplex)
          (fun X ↦ (ZX X).coord.toForms) →
      hρ.IsChainOf 𝔫.toBoundaryParams hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A
        (hρ.chainBoxField 𝔫.toBoundaryParams hL
          (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V)
          (ρ.boxesBackground 𝔫 R s P Vt))
        (hρ.chainCutField 𝔫.toBoundaryParams hL
          ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀)
        ((ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).gauge (ℓ.toDomainSeq.cellGauge v))

/-- **`prop:chain-real` where `prop:chain-regular` holds** (Core): there are `c > 0` and `A ≥ 1`,
depending on `G`, `r_G` and `L`, with the following property.  Let `prop:chain-regular` hold at the
fields of a term (`IsChainRegularTerm`), with a constant `a > 0` of the data such that `a ≤ ε₁` and
`B₃a ≤ α₀`, let the data of the label be within `α₁` of the averages of `U_{1,2}` in the gauge of
the boxes (`HasThirdLinkBound`), and let the constants `ε₁`, `α₀`, `α₁`, `ε` have the bounds of the
chain at its numbers.  Then the conclusion of `prop:chain-real` holds at the term
(`IsChainRealTerm`). -/
theorem exists_isChainRealTerm {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
      {Kc : CriticalExpansionNumbers} {eMc : ℕ} {ε₁ α₀ α₁ a c' : ℝ}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      n ≠ 0 → 0 < a → a ≤ ε₁ → K'.B₃ * a ≤ α₀ → 0 ≤ α₁ →
      IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀ →
      HasThirdLinkBound hρ 𝔫.toBoundaryParams hL
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        α₁ →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd Kc c c' → 15 * N ≤ Kd.Cd' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁ →
      ∀ {ε : ℝ}, A * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
        Kc.B₂ * (Kc.Cpf * α₀ + α₁) + (K'.B₃ + 4) * c') ≤ ε → Kd.Cd' * ε ≤ K'.a₁v →
      IsChainRealTerm hρ hL 𝔫 R s z Vt V Kd Kc ε₁ α₁ ε v W₀ := by
  obtain ⟨c₁, A, hc₁, hA, Hchain⟩ := exists_chainConfig_gauge_eq hr L
  obtain ⟨c₂, hc₂, Havg⟩ := ChainHyp.exists_complexAverages_eq_stageData hr L
  refine ⟨min c₁ c₂, A, lt_min hc₁ hc₂, hA, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc eMc ε₁ α₀ α₁ a c' R s B₃ ϑ εp εb α z Vt V W₀ v Θ hn ha haε
    haα hα₁ H hthird PN hN hCd hO hK ε hAε hε Vn hVn Y₁ Y₂ Y₃ Y hY hYW U hU F hF
  have hv := H.isGaugeOfBoxes.eq_one_of_notMem
  have Hinv := H.chainInvariantHyp Vn hVn
  have ha₁v : 𝔫.cubeTest.a₁v = K'.a₁v := Hinv.isOfMinimiser.a₁v_eq
  have hM₁ : 𝔫.toBoundaryParams.M₁ = K'.M₁ := Hinv.isOfMinimiser.M₁_eq
  rw [← hM₁] at hK
  have Hc := ChainHyp.mk (Hinv.gauge v hv) H.chainCutHyp hK
  have hεa := Hc.ε₁_le_a₁v
  have hB₃ : 0 ≤ K'.B₃ := K'.B₃_pos.le
  have hB₃ε : K'.B₃ * ε₁ ≤ min c₁ c₂ :=
    (mul_le_mul_of_nonneg_left (hεa.trans_eq ha₁v) hB₃).trans hN.B₃_mul_a₁v_le
  -- the data of the label satisfy the hypotheses of the third link, with the trivial bound `2`
  have H₀ := thirdLinkHyp_chainOldData (W₀ := W₀) (α₁ := 2) hρ hL hO.minimiserSetting hn ha.le
    (haε.trans hεa) haε haα H.isRegularData fun i _ b _ _ ↦ by
      refine (norm_sub_le _ _).trans ?_
      rw [CStarRing.norm_of_mem_unitary (G.unitary _ (Subtype.prop _)), norm_one]
      norm_num
  -- off the boxes the data `V^{(N)}` of a component are those of the term, in both gauges
  have hold {W : Data G C.toScales} {X} (hX : X ∈ ρ.treated) {b} (hb : b ∈ C.outerBonds n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) :
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr W P.depth n b.1 b.2 =
        ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr W n b.1 b.2 :=
    (AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX ℓ.ord_le
      (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_outerBonds.1 hb).1)).symm
  refine Hchain hCL h𝔫 hv Hinv H₀ H.chainCutHyp hthird hK
    ((mul_pos K'.B₃_pos ha).trans_le haα) hα₁ hn
    (hN.of_B₃_mul_a₁v_le (hN.B₃_mul_a₁v_le.trans (min_le_left _ _))) hCd hO hY hYW hAε
    (hε.trans_eq ha₁v.symm) hU (Θ := Θ) (fun X hX b hb ↦ hold (mem_componentsIn.1 hX).1 hb)
    fun X hX ↦ ?_
  have hX' := (mem_componentsIn.1 hX).1
  refine H.isGaugeOfBoxes.labelDataHyp X hX' _ (fun b hb ↦ ?_) F (hF X hX)
  have h := Havg hCL h𝔫 Hc hO.minimiserSetting.isMinimalOrbit (hB₃ε.trans (min_le_right _ _))
    (hU.trans (chainNewMember_gauge 𝔫.toBoundaryParams hL hρ (fun x hx ↦ hv x fun hx' ↦
      hx (hρ.treatedBoxRegion_subset_treatedRegion hx')) _ Vn).symm) hX' (V₀ := V.gauge v)
    (fun b hb ↦ (hold hX' hb).trans (by rw [chainOldData_gauge])) b hb
  rwa [stageData_gauge, Data.gauge_apply_of_notMem_bondsMeeting hv _
    (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX' hb)] at h

end CoreLean.WilsonLoop.Label.RChoice
