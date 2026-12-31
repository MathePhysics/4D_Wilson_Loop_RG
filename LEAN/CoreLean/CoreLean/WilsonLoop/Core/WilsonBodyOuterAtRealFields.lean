module

public import CoreLean.WilsonLoop.Core.RealBodyFields
public import CoreLean.WilsonLoop.Core.WilsonBodyOuterAtConstructionPairs

/-!
# The bound of `ω'_T` with the constructed frames — `prop:lumped-real`

`MinimiserConstants.exists_hasWilsonBodyOuterBound_of_isWilsonTailBound` bounds the terms of the
cubes of (K4) of the body of a component `X` outside its inner part (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:lumped-real`) at a real pair at which the fields of
the chain of the body are as `Label.AreSmallOld.AreRealBodyFields` asks.  Here the first two fields
are constructed, at the restriction to `𝖻_X^{∼3}` of a pair of the constructions
(`MinimiserConstants.exists_areRealBodyFields`), and the hypothesis is on the frame of the third
field only (`Label.AreSmallOld.IsRealThirdField`).

## Main statements

* `HasScaledConditions.restrict_moved`: the explicit conditions with the radii `θρ` hold for the
  restriction of a pair.
* `Label.AreSmallOld.IsWilsonTailCentreAt.isBoxArgument`: the box of the body at the gauge field of
  the base satisfies the hypotheses of `prop:first-configuration`.
* `MinimiserConstants.exists_hasWilsonBodyOuterBound_of_isRealThirdField`: the bound of `ω'_T`.

## Implementation notes

The chain of the body reads a pair on `𝖻_X^{∼3}` only, and its fields are formed at the restriction
of the pair to this set.  So the gauge field `F` of the statements is that of the restriction,
continued by `1`.

## References

* Core, `prop:lumped-real`, `lem:component-hypotheses`, `prop:membership-operation`,
  `def:evaluation-pairs`, `prop:first-configuration`, `lem:label-data-real`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The conditions of `𝔈_j(Y; θρ)` for a restriction** (Core `def:evaluation-pairs`,
`lem:restriction`): the restriction of a pair with the explicit conditions to a smaller set has the
explicit conditions with the same radii, over the restricted gauge field.  It is a moved pair, the
move by zero, and so no condition on the current of its base is asked. -/
theorem HasScaledConditions.restrict_moved {C : CubeSystem} {P : PairSpaceParams N C G}
    {Ω : ℕ → Finset (Site C.size)} {R : EvaluationRadii} {κ : ConstructionKind} {j : ℕ}
    {X Y : Finset (Site C.size)} {q : PairOn N Y} {U : SupportField G Y} {𝔄 : Form1 N C.size}
    (h : HasScaledConditions P Ω R κ j q U 𝔄) (hXY : X ⊆ Y) (hj : j ≤ C.k) :
    HasScaledConditions P Ω R .moved j (q.restrict hXY) (SupportField.restrict X (U.extend 1)) 𝔄 :=
  have ⟨A', F, hA⟩ := h.1
  ⟨⟨A', F, hA.restrict hXY hj⟩, fun hκ ↦ by simp [ConstructionKind.ReadsBaseCurrent] at hκ⟩

variable [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The box of the body at the gauge field of the base** (Core, `prop:first-configuration`,
`lem:label-data-real`): with the centres of `Label.AreSmallOld.IsWilsonTailCentreAt` the hypotheses
on the box of `X` hold at `U` and the form `0`, for every number `C'₃`. -/
theorem Label.AreSmallOld.IsWilsonTailCentreAt.isBoxArgument {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {ν : FlowNumbers}
    {c₉ B₈ ϑ₁ aᵥ ε εs t tΛ : ℝ} {Zr Zr₂ : MinimiserCentre G C.toScales} {U : GField G C.size}
    (h : h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr₂ U)
    (hε : 0 ≤ ε) {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (C₃ : ℝ) :
    ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ ε (ℓ.bodyCubes X 2) U 0
      𝒵.box := by
  have hav : Data.averages 𝔫.cubeTest.hr U n = fieldAverage C.toScales hr n ℓ.ord_le U := by
    rw [Data.averages_apply_of_le _ _ ℓ.ord_le, h𝔫.cubeTest_eq]
    rfl
  have heq {X'} (hX' : X' ∈ 𝒳) (hs : X' ⊆ ℓ.bodyCubes X 2) : X' = X :=
    h𝒳.eq_of_subset_bodyCubes hX (by norm_num) hX' hs
  refine ⟨fun X' hX' hs ↦ ?_, fun _ _ _ _ _ ↦ by simp [hε], fun X' hX' hs ↦ ?_⟩
  · obtain rfl := heq hX' hs
    exact hav ▸ h.isRealFields.plaqSmallOn
  · obtain rfl := heq hX' hs
    exact hav ▸ h.isWilsonPartCentreAt.label.box_eq

namespace MinimiserConstants

/-- **The bound of `ω'_T` at the real pairs of the constructions, with the frames of the first two
fields constructed** (Core, `prop:lumped-real`, `lem:component-hypotheses`(ii),
`prop:membership-operation`).  The numbers are those of
`MinimiserConstants.exists_hasWilsonBodyOuterBound_of_isWilsonTailBound`, those of the first two
fields (`MinimiserConstants.IsBodyFieldsBound`), a bound `κ₀` of `κ₁`, and the size `c_E` of the
arguments of the families.  They give `c₀ > 0`, before `a_⋆`, the constants of the admissible
system, the block size and the couplings.

Let `q` be a pair on `Y ⊇ 𝖻_X^{∼3}` over the restriction `U` of a gauge field `U₀`, with the
explicit conditions of `𝔈_n(Y; θρ)`, radii `ρ_{0,i} ≤ α_{0,i}`, `ρ_{1,i} ≤ α_{1,i}` and a Hölder
exponent `β_d ≥ ½`, let the restriction of `q` to `𝖻_X^{∼3}` have the gauge field `F`, and let the
centres of the body be formed at `U₀`, with a constant `t ≤ c₀` of the reference field.  Then there
are forms `(K, ψ, p)` of `𝐉` over `U`, which give the frame `𝔓 = (𝐔, K, ψ, p''; 1)` and, for all
parameters of the chain, the field `𝐇₃`; if `𝐇₃` satisfies `Label.AreSmallOld.IsRealFirstArgument`
with `Mς ≤ c₀`, there is the gauge field `F₃` of the first configuration, which gives the frame
`(F₃, 0, 0, J(F₃); 1)` and the field `𝐇₂`.  For every frame of the third field with
`Label.AreSmallOld.IsRealThirdField`, if the pair with the three fields satisfies
`Label.AreSmallOld.IsWilsonTailArgumentAt`, the terms of the cubes of (K4) outside `X^{∼1}` have the
bound `Label.AreSmallOld.HasWilsonBodyOuterBound`, with `t = 2L²B₃a_⋆`.

The families use Hölder exponent `1/2`, so the construction must
choose the Core's `β_d ∈ (0, 1)` in `[1/2, 1)`.

The hypotheses on the arguments are `lem:argument-admissible`.  The condition on `𝐇₃` alone is a
part of the last one, up to the numbers `C'₃`, `ϑ₁` and the bound of `Mς`; it is asked first since
the frames of the other two fields are formed after it. -/
theorem exists_hasWilsonBodyOuterBound_of_isRealThirdField (hr : G.IsLogRadius r)
    (hG : G.LieInput) (W : LocalisationWalkConstants L) :
    ∃ cd : ℝ, 0 < cd ∧ ∀ K : MinimiserConstants G r L, ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {Q : LocalisedBackgroundConstants} {cA : ℝ}, Cs ≤ Q.Cs → 0 < cA → ∃ A : ℝ, 0 ≤ A ∧
    ∀ {eMc : ℕ} {Kd' : BackgroundFieldNumbers}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.TwoMinimisersComparison hr hG eMc Kd' Q → K.TwoAveragesComparison hr hG eMc Kd' Q cA →
    ∃ a₀ > (0 : ℝ), ∀ {Kd : BackgroundFieldNumbers} {ν : FlowNumbers} {c₉ B₈ C₂₄ : ℝ}
      {A₀ : ArgumentNumbers} {a ϑ₁' C₃' C₂₉ : ℝ},
      K.IsBodyFieldsBound hr hG Kd eMc ν c₉ B₈ C₂₄ A₀ a ϑ₁' C₃' C₂₉ →
    ∀ (κ₀ : ℝ) {cE : ℝ}, 0 < cE → ∃ c₀ > (0 : ℝ), ∀ {aStar : ℝ}, 0 < aStar → aStar ≤ a₀ →
    ∀ (aₛ : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ), ∀ {C₃ ϑ₁ aᵥ c γ₁ : ℝ}, aᵥ ≤ cd →
      K.IsWilsonTailBound hr hG Kd eMc ν c₉ B₈ C₂₄ C₃ ϑ₁ aᵥ aStar c aₛ M γ₁ →
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible aₛ ĝ → S.M = M → ĝ S.k ≤ min γ₀ γ₁ →
      2 ≤ W.rates.δ₅ * S.M →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
      P.depth = S.depth aₛ ĝ n → (∀ i ≤ n, P.δ' i = aₛ.opThreshold ĝ i) →
    ∀ {κ γ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, κ ≤ κ₀ → E.IsSupplied W γ →
      E.AdmitsSmallArguments A₀ cE →
    ∀ {Y : Finset (Site S.size)} (hY : ℓ.bodyDomain X 3 ⊆ Y) {U₀ : GField G S.size}
      {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {εs t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G S.toScales}, t ≤ c₀ →
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
    ∃ (y₃ : FlowBase N S.toScales → Form1 N S.size → Form1 N S.size → Form1 N S.size)
      (k₃ : FlowBase N S.toScales → Form1 N S.size → Form1 N S.size → Site S.size →
        (Matrix (Fin N) (Fin N) ℂ)ˣ),
      h𝒳.IsFirstConfigMap hL 𝔫 (ℓ.bodyCubes X 2) (h𝒳.IsFirstAdmissible hL 𝔫 R
        (c₉ * (S.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) hr c₉ B₈
          (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t √(ĝ n) ϑ₁) y₃ k₃ ∧
      ∀ {Ps : PairSpaceParams N S.toCubeSystem G} {Rρ : EvaluationRadii} {κ' : ConstructionKind}
        {q : PairOn N Y} {𝔄₀ : Form1 N S.size}, 1 / 2 ≤ Ps.βd →
        HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ' n q U 𝔄₀ →
        (∀ i ≤ n, Rρ.ρ₀ i ≤ S.α₀ i) → (∀ i ≤ n, Rρ.ρ₁ i ≤ S.α₁ i) →
      ∀ {F : GField G S.size}, (q.restrict hY).toConfig = F.toConfig →
      ∃ Φ : SecondEntryForms N S.size,
        Φ.IsFormOf G (S.spacing 0) (U.extend 1).toConfig Y q.J ∧
        ∀ {𝔓 : PairFrame N S.size}, 𝔓 =
            (q.restrict hY).frame (S.spacing 0) Φ (ℓ.bodyFieldSites X) →
        ∀ {τ : ℓ.ChainParameters}, ℓ.IsChainParameters P.toOperationParams 𝒳 κ (ℓ.bodyCubes X 3)
          (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) τ.s₃ τ.s₂ τ.s₁ →
        ∀ {H₃ : Form1 N S.size},
          H₃ = h𝒳.bodyFirstField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 τ →
        ∀ {ς : ℝ}, h𝒳.IsRealFirstArgument hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ (Kd.trivialRadius K.a₁v)
          Kd.B₆ a ϑ₁' C₃' t √(ĝ n) ς F.toConfig H₃ → S.M * ς ≤ c₀ →
        ∃ F₃ : GField G S.size,
          EqOnBondsIn (ℓ.bodyDomain X 2)
            (h𝒳.bodyFirstConfig hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ) F₃.toConfig ∧
          SupportField.restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
            (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
              𝔫.cubeTest.hG (C₂₉ * ς) ∧
          ∀ {𝔣 : Label.ChainFrames N S.size}, 𝔣.first =
              .ofPair F₃.toConfig (current (S.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig) →
            h𝒳.IsRealThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
          ∀ {H₁ H₂ : Form1 N S.size},
            H₁ = h𝒳.bodyThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
            H₂ = h𝒳.bodySecondField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
            h𝒳.IsWilsonTailArgumentAt hL 𝔫 R (X := X) 𝒵 f K Kd ν c₉ B₈ hr C₂₄ C₃ ϑ₁ c √(ĝ n) t tΛ
              Zr Zr₂ k₃ F.toConfig H₁ H₂ H₃ →
            h𝒳.HasWilsonBodyOuterBound hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 F.toConfig f H₁ H₂ H₃ A
              Q.δ₂ W.rates.δ₅ aStar (2 * (L : ℝ) ^ 2 * K.B₃ * aStar) := by
  obtain ⟨cd, hcd, H⟩ := exists_hasWilsonBodyOuterBound_of_isWilsonTailBound (N := N) hr hG W
  refine ⟨cd, hcd, fun K ↦ ?_⟩
  obtain ⟨Cs, hCs, H⟩ := H K
  refine ⟨Cs, hCs, fun hCsQ hcA ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H hCsQ hcA
  refine ⟨A, hA, fun hMc hmin hav ↦ ?_⟩
  obtain ⟨a₀, ha₀, H⟩ := H hMc hmin hav
  refine ⟨a₀, ha₀, fun {Kd ν c₉ B₈ C₂₄ A₀ a ϑ₁' C₃' C₂₉} hfields κ₀ {cE} hcE ↦ ?_⟩
  obtain ⟨c₀, hc₀, Hf⟩ := exists_areRealBodyFields hfields W κ₀ hcE
  refine ⟨c₀, hc₀, fun {aStar} ha hale aₛ M ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, H⟩ := H ha hale aₛ
  obtain ⟨γ₃, hγ₃, Hf⟩ := Hf aₛ M
  refine ⟨min γ₂ γ₃, lt_min hγ₂ hγ₃, ?_⟩
  intro C₃ ϑ₁ aᵥ c γ₁ haᵥ hbd S ĝ hS hSM hg hδM hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hdep hδ' κ γ E hκ hE
    hEA Y hY U₀ U hU R f 𝒵 εs t tΛ Zr Zr₂ htc hZ
  obtain ⟨hg₀, hg₁⟩ := le_min_iff.1 hg
  obtain ⟨hg₂, hg₃⟩ := le_min_iff.1 hg₀
  have hY₂ : ℓ.bodyDomain X 2 ⊆ ℓ.bodyDomain X 3 := Label.bodyDomain_mono (by norm_num)
  have hX₃ : SupportField.restrict (ℓ.bodyDomain X 3) (U.extend 1) =
      SupportField.restrict (ℓ.bodyDomain X 3) U₀ := by
    rw [← hU, SupportField.restrict_extend_restrict hY]
  obtain ⟨y₃, k₃, hmap, H⟩ := H haᵥ hbd hS hSM (le_min hg₂ hg₁) h𝔫 h𝔱 (hX := hX) hPa hdep hδ' hY₂
    hX₃.symm hZ hE
  refine ⟨y₃, k₃, hmap, ?_⟩
  intro Ps Rρ κ' q 𝔄₀ hβd hq hρ₀ hρ₁ F hF
  -- the reference field and the box are those of the centres
  have hbase := hZ.isWilsonPartCentreAt.chain_base
  have hreg := hZ.isFirstCentre.isReferenceField.mem_regularFields
  change SupportField.restrict _ 𝒵.chain.base ∈ _ at hreg
  rw [hbase] at hreg
  obtain ⟨Φ, hΦ, Hf⟩ := Hf hS hSM hg₃ hδM h𝔫 h𝔱 hX hκ hE hEA hY hU
    hZ.isFirstCentre.nonneg htc
      (restrict_mem_regularFields_of_subset
        (subset_inter (Label.enlargeSites_bodyDomain (ℓ := ℓ) (X := X) (k := 2) (l := 1)).ge
          (h𝒳.bodyDomain_subset_chainNewSupport hX (k := 3) le_rfl)) hreg)
      (hZ.isBoxArgument (Real.sqrt_nonneg _) h𝔫.toUsesMinimiserConstants 0) hβd hq hρ₀ hρ₁ hF
  refine ⟨Φ, hΦ, ?_⟩
  rintro 𝔓 rfl τ hτ H₃ rfl ς harg hς
  obtain ⟨F₃, hF₃, hreg₃, Hf⟩ := Hf hτ harg hς
  exact ⟨F₃, hF₃, hreg₃, fun h𝔣 h𝔣' _ _ e₁ e₂ hA ↦
    H (hq.restrict_moved hY ℓ.ord_le) hρ₀ hρ₁ hF (Hf h𝔣 h𝔣') e₁ e₂ rfl hA⟩

end MinimiserConstants

end CoreLean.WilsonLoop
