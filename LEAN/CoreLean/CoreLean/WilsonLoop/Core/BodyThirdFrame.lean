module

public import CoreLean.WilsonLoop.Core.LabelFamilies
public import CoreLean.WilsonLoop.Core.PairFrameGauge
public import CoreLean.WilsonLoop.Core.RealBodyFields

/-!
# The frame of the third field of the body at a real pair — `lem:glued-admissible`

The third field `𝐇₁` of the chain of the body is formed at the pair `𝒫₂` which consists of the
second configuration `c₂` on the bonds of `𝒴` and of `U₂` on the other bonds, with its current
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-fields`).  At a real pair this
configuration is on `𝖻_X^{∼1}` a gauge field `V`.  This file constructs the frame of `𝒫₂` from `V`,
for every real gauge transformation `k`, and shows that the field is defined in it if `V` is regular
for the sequence of the label.  So the property `Label.AreSmallOld.IsRealThirdField` follows from
its two parts on the constraint field and on the source.

## Main statements

* `Label.AreSmallOld.isCubeFieldDefined_bodyThird`: the third field is defined at a regular gauge
  field with its current, in the gauge `k`.
* `Label.AreSmallOld.pairEntry_ofPairGauge_eq_cutPairEntry`: the current of `V` is the second entry
  of `𝒫₂`.
* `Label.AreSmallOld.isRealThirdField_of_mem_regularFields`: `IsRealThirdField` from the regularity
  of `V` and the two smallness conditions.

## Implementation notes

* **The frame.**  The Core takes the frame `(𝖢'₂, K''', ψ''', p''''; 𝗄₂)` of
  `lem:second-pair-frame`, since its pairs are complex.  At a real pair the forms `K` and `ψ` can
  vanish, and the regularity of `V` replaces that of the reference field and the bounds of the
  forms.  The transformation is any real one, so that it can be the `𝗄₂` with which the source is
  estimated (`lem:cut-source-size`).
* **The localisation.**  `V` is asked to be regular for the sequence of the label localised to
  `𝖻_X^{∼1}`, which is weaker than for the sequence itself, and it is what the configuration of the
  pair satisfies (`Core/GluedFieldRegular.lean`).  The two agree on the cubes of the field.
* **`lem:argument-admissible`(ii)** is used through its numbers, `ArgumentNumbers.Supplies`, for the
  sequence of the label with the block size `M_c` (`Core/LabelFamilies.lean`).

## References

* Core `lem:glued-admissible`(iii), `lem:argument-admissible`(ii), `def:chain-fields`,
  `def:chain-entries`, `def:regular-fields`, `prop:membership-operation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {X : Finset (C.pi n ℓ.ord_le).Idx} {κ : ℝ}
  {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {V : GField G C.size}

/-- **The third field of the body is defined at a regular gauge field with its current** (Core,
`lem:glued-admissible`(iii), at a real pair), in the gauge of any transformation `k` with values in
`G` and for all parameters which live on the cubes of `(𝖻_X^{∼1})⁻`: if `V` is regular on `𝖻_X^{∼1}`
for the sequence of the label localised there, with a constant `t` which is small for the families
of the field.  This is the condition `third` of `Label.AreSmallOld.IsRealThirdField`. -/
theorem isCubeFieldDefined_bodyThird [ConnectedSpace G.carrier] (hX : X ∈ 𝒳)
    {K : ArgumentNumbers} (hK : K.Supplies 𝔫.toBoundaryParams.hG C.L) {βd t : ℝ}
    (hE : K.AdmitsArguments (ℓ.toDomainSeq.reblock 𝔫.toBoundaryParams.eMc
      𝔫.toBoundaryParams.eMc_le_eM) E.labelReblock βd t 0 ((C.L : ℝ) ^ 3 * t))
    {s₁ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1))
      (Cubes.shrink 1 (ℓ.bodyCubes X 1)) s₁)
    (hV : SupportField.restrict (ℓ.bodyDomain X 1) V ∈
      regularFields (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 1)) (ℓ.bodyDomain X 1)
        𝔫.toBoundaryParams.hG t)
    (k : Site C.size → G.carrier) :
    (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label
      (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) s₁
        (.ofPairGauge V.toConfig (current (C.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG V.toConfig)
          fun x ↦ k x) (Cubes.shrink 1 (ℓ.bodyCubes X 1)) := by
  have hen : 𝔫.toBoundaryParams.eMc + n ≤ C.mT + C.k :=
    CubeSystem.le_of_le_k ℓ.ord_le 𝔫.toBoundaryParams.eMc_le_eM
  obtain ⟨h₁, h₂⟩ := ℓ.toDomainSeq.Ω_inter_enlargeSites_grid_subset hL 𝔫.toBoundaryParams.M₁_le
    𝔫.toBoundaryParams.eMc_add_two_le (ℓ.Ω_of_lt _ n.lt_succ_self)
    (heMc := 𝔫.toBoundaryParams.heMc) 𝔫.toBoundaryParams.eMc_le_eM le_rfl
    (CubeGrid.enlargeSites_unionSites_subset_iff.2 (subset_refl
      (Cubes.shrink 1 (ℓ.bodyCubes X 1)))) hen
  refine (DomainSeq.isCubeFieldDefined_cast_iff
    (DomainSeq.reblock_separation_eq _ _ 𝔫.toBoundaryParams.eMc_le_eM E.eW_le).symm rfl
    (ℓ.toDomainSeq.toSeqDom_reblock_reblock _ E.eW_le).symm).1
      (hK.isCubeFieldDefined_ofPairGauge hen hE 𝔫.toBoundaryParams.eMc_le_eM hs
        (labelFieldCentre_subset_shrink (h𝒳.subset_bodyCubes hX (by norm_num))) subset_rfl
          (restrict_mem_regularFields_of_inter_subset h₁ h₂ hV) k)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The second entry of the pair of the third field is the current of its gauge field** (Core
`def:chain-fields`: "this second entry is the current `J_𝖢`"), in the frame of the gauge field with
its current: if `V` agrees on the bonds of `𝖻_X^{∼1}` with the configuration `c₂` on `𝒴`, continued
by `U₂`. -/
theorem pairEntry_ofPairGauge_eq_cutPairEntry {hG : G.LieInput} {Y : Finset (Site C.size)}
    {eMc : ℕ} {θ θ₁ : Site C.size → ℝ} (hθ : ℓ.IsChainCut P.toOperationParams 𝒳 eMc θ θ₁)
    {c₂ U₂ : Config N C.size}
    (hV : EqOnBondsIn Y V.toConfig (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂))
    (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) {b : Fin 4 × Site C.size}
    (hb : b ∈ innerBondsIn Y) :
    (PairFrame.ofPairGauge V.toConfig (current (C.spacing 0 : ℂ) hG V.toConfig) k).pairEntry
        (C.spacing 0 : ℂ) b.1 b.2 =
      ℓ.cutPairEntry P.toOperationParams 𝒳 hG θ c₂ U₂
        (current (C.spacing 0 : ℂ) hG c₂) b.1 b.2 := by
  rw [PairFrame.pairEntry_ofPairGauge, cutPairEntry_apply_eq_current hθ fun _ ↦ rfl]
  exact current_congr_of_eqOnBondsIn _ hG hV hb

variable {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {𝔓 : PairFrame N C.size}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {τ : ℓ.ChainParameters} {𝔣 : ChainFrames N C.size}

/-- **The third field of the body at a real pair, from a regular gauge field** (Core
`prop:membership-operation`, its third field; `lem:glued-admissible`): let `V` be a gauge field
which on the bonds of `𝖻_X^{∼1}` is the second configuration `c₂` on `𝒴`, continued by `U₂`, and
regular there for the sequence of the label, localised to `𝖻_X^{∼1}`, with a constant `t` which is
small for the families.
Let the frame of the third field be `(V^{k⁻¹}, 0, 0, J(V^{k⁻¹}); k)` for a transformation `k` with
values in `G`.  Then `Label.AreSmallOld.IsRealThirdField` holds, if

* the constraint field and the source are small, `lem:boundary-field-third`;
* the source term decays from the cut with a number `ρ` with `e^{112κ₁}ρ ≤ c₁₂`,
  `lem:cut-source-size`.

At the trivial pair all hypotheses hold, with `V = 1` and `t = 0`. -/
theorem isRealThirdField_of_mem_regularFields [ConnectedSpace G.carrier] (hX : X ∈ 𝒳)
    {K : ArgumentNumbers} (hK : K.Supplies 𝔫.toBoundaryParams.hG C.L) {βd t : ℝ}
    (hE : K.AdmitsArguments (ℓ.toDomainSeq.reblock 𝔫.toBoundaryParams.eMc
      𝔫.toBoundaryParams.eMc_le_eM) E.labelReblock βd t 0 ((C.L : ℝ) ^ 3 * t))
    (hτ : CubeSystem.IsCubeParameters κ (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1))
      (Cubes.shrink 1 (ℓ.bodyCubes X 1)) τ.s₁)
    (hV : SupportField.restrict (ℓ.bodyDomain X 1) V ∈
      regularFields (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 1)) (ℓ.bodyDomain X 1)
        𝔫.toBoundaryParams.hG t)
    (hVc : EqOnBondsIn (ℓ.bodyDomain X 1) V.toConfig (ℓ.cutPairConfig P.toOperationParams 𝒳
      (h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣) 𝔣.inner))
    {k : Site C.size → G.carrier} (h𝔣 : 𝔣.second = .ofPairGauge V.toConfig
      (current (C.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG V.toConfig) fun x ↦ k x)
    (hsmall : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsSmallCubeSource E.label
      (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) τ.s₁ 𝔣.second 1
        (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣.second.pairConfig
          (𝔣.second.pairEntry (C.spacing 0 : ℂ)))
        (ℓ.thirdFieldRows E.eW_le_eM 𝒳 (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 𝔓 f) 𝔣.second.pairConfig))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρc : Real.exp (112 * κ) * ρ ≤ E.label.c₁₂)
    (hdec : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).DecaysFrom
      (ℓ.cutSourceNbhd P.toOperationParams 𝒳)
      (𝔣.second.config.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0) E.label.β
        (E.label.θ / 2) ρ
      ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).cubeForce E.label
        (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) τ.s₁ 𝔣.second
        (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣.second.pairConfig
          (𝔣.second.pairEntry (C.spacing 0 : ℂ))))) :
    h𝒳.IsRealThirdField hL 𝔫 R s X 𝒵 E 𝔓 f τ 𝔣 where
  second_config := by
    rw [h𝔣, PairFrame.pairConfig_ofPairGauge]
    exact hVc
  second_entry _ hb := by
    rw [h𝔣]
    exact pairEntry_ofPairGauge_eq_cutPairEntry isChainCut_chainCutoff hVc _ hb
  second_gauge_mem x _ := by
    rw [h𝔣]
    exact (k x).2
  third := h𝔣 ▸ isCubeFieldDefined_bodyThird hX hK hE hτ hV k
  third_small := hsmall
  exists_source_decaysFrom := ⟨ρ, hρ, hρc, hdec⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop
