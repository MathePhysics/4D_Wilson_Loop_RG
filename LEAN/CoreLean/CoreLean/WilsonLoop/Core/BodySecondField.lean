module

public import CoreLean.WilsonLoop.Core.BodyFirstConfigReal
public import CoreLean.WilsonLoop.Core.RegularFieldFrame

/-!
# The second field of the chain of the body is defined — `prop:membership-operation`

At a real pair the first configuration `c₃` of the chain of the body is a regular gauge field.  This
file constructs the frame `(c₃, 0, 0, J(c₃))` and shows that in it the field `𝐇₂` of the chain is
defined, with a small constraint field (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`prop:membership-operation`, `lem:boundary-field-second`).

## Main definitions and statements

* `MinimiserConstants.IsBodySecondBound`: the conditions `second` and `second_small` of
  `Label.AreSmallOld.IsBodyDefined`, as a property of the numbers.
* `MinimiserConstants.exists_isBodySecondDefined`: there are numbers with this property; and
  `MinimiserConstants.exists_isBodySecondBound`, the same for given numbers of
  `lem:argument-admissible`.
* `Label.AreSmallOld.ofPair_current_isBodyFrame`: the frame is one of the first pair, as
  `Label.AreSmallOld.AreBodyFrames` asks.

## Implementation notes

* **The regularity of `c₃`** is a conclusion: it is a regular minimiser, so `thm:minimiser`(i)
  bounds its plaquettes and its current.
* **The order of the constants.**  The numbers of `lem:argument-admissible` are chosen first.  The
  constant `t' = C₂₉ς` has to be small against the families, thus against the block size of the
  walks; this is the hypothesis `ArgumentNumbers.AdmitsArguments`, which is met for `t' ≤ c` by
  `ArgumentNumbers.exists_chainFamilies_admitsArguments`.

## References

* Core `prop:membership-operation`, `lem:boundary-field-second`, `lem:first-frame-admissible`,
  `lem:argument-admissible`, `thm:minimiser`, `def:chain-fields`, `def:chain-entries`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField

open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The frame `(F₃, 0, 0, J(F₃))` is a frame of the first pair of the chain** (Core,
`def:chain-entries`(i)): if the first configuration of the body is on `𝖻_X^{∼2}` the configuration
`F₃`, then the two conditions of `Label.AreSmallOld.AreBodyFrames` on the first frame hold. -/
theorem Label.AreSmallOld.ofPair_current_isBodyFrame {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {κ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {F : PairFrame N C.size}
    {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
    {τ : ℓ.ChainParameters} {F₃ : Config N C.size}
    (h : EqOnBondsIn (ℓ.bodyDomain X 2) (h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E F f τ) F₃) :
    EqOnBondsIn (ℓ.bodyDomain X 2)
        (PairFrame.ofPair F₃ (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃)).pairConfig
          (h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E F f τ) ∧
      ∀ b ∈ innerBondsIn (ℓ.bodyDomain X 2),
        (PairFrame.ofPair F₃ (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃)).pairEntry
          (C.spacing 0 : ℂ) b.1 b.2 = current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
            (h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E F f τ) b.1 b.2 := by
  rw [PairFrame.pairConfig_ofPair, PairFrame.pairEntry_ofPair]
  exact ⟨h.symm, fun b hb ↦ current_congr_of_eqOnBondsIn _ _ h.symm hb⟩

/-- **The field `𝐇₂` of the chain of the body is defined, with small data, at a real pair** (Core
`prop:membership-operation`, its second field; `lem:boundary-field-second`): the conditions `second`
and `second_small` of `Label.AreSmallOld.IsBodyDefined`, as a property of the numbers `K` of
`thm:minimiser`, `Kd` of `thm:background-field`, `ν` of the centres, `c₉` and `B₈` of
`prop:free-data`, `C₂₄` of `prop:box-pair`, `A` of `lem:argument-admissible`, and of the numbers
`a`, `ϑ₁`, `c`, `C'₃`, `C₂₉` and `K_𝔟`.

Let the pair `𝐔 = V`, with a form `𝐇₃`, satisfy `Label.AreSmallOld.IsRealFirstArgument` with the
number `ς`, and let `Mς ≤ c`.  Then the first configuration `c₃` is on `𝖻_X^{∼2}` a gauge field
`F₃`, and `F₃` is regular on `𝖻_X^{∼2}`, with its current, with the constant `t' = C₂₉ς`, in the
units of the new sequence localised to `𝖻_X^{∼2}` (`a_i` on the layer `i`, for the blocks of the
side `M_c`).  Here

* `ς ≥ t + τ₀ + t_Λ + sup_x (n_𝔄(x) + n^∂_{𝐇₃}(x)) + (C₂₄ + 32000B₈)M⁷ε`: so `t'` is linear in the
  constant `t` of the reference field and in the size of `𝐇₃` near the boundary of `𝖻_X^{∼2}`;
* in the proof `C₂₉ = max(1, 2B₃L²Λ)`, by `thm:minimiser`(i), with the number `B₃` of the regular
  minimisers and the number `Λ` of the plaquettes of `c₃`
  (`MinimiserConstants.exists_isRealMinimiser_and_isFirstConfigNearBoxes`), which does not depend on
  `M`.

If this `t'` is small for the families of the field (`ArgumentNumbers.AdmitsArguments`; it has to be
small against the block size of the walks, as `t`), then in the frame `(F₃, 0, 0, J(F₃))` the field
`𝐇₂` is defined for all parameters which live on the cubes of `(𝖻_X^{∼2})⁻`; and its constraint
field is small, `b e^{112κ}‖𝔟‖ ≤ c₁₂`, if `16 b e^{112κ}K_𝔟Mς ≤ c₁₂`. -/
def MinimiserConstants.IsBodySecondBound (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (Kd : BackgroundFieldNumbers) (eMc : ℕ) (ν : FlowNumbers)
    (c₉ B₈ C₂₄ : ℝ) (A : ArgumentNumbers) (a ϑ₁ c C₃ C₂₉ K𝔟 : ℝ) : Prop :=
  ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
      eMc ≤ C.eM₂ → ∀ {𝔱 : RetainedGauge.TransportRule},
      𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
      {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
    ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
      {Zr : MinimiserCentre G C.toScales} {t ς : ℝ} {V : Config N C.size} {H₃ : Form1 N C.size},
      h𝒳.IsRealFirstArgument hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ (Kd.trivialRadius K.a₁v) Kd.B₆ a ϑ₁
        C₃ t ε ς V H₃ → C.M * ς ≤ c →
    ∃ F₃ : GField G C.size,
      EqOnBondsIn (ℓ.bodyDomain X 2) (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus
        (ℓ.bodyDomain X 2) (𝒵.chainAt (f X))
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f 0 0 H₃)) F₃.toConfig ∧
      restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
        (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
          𝔫.cubeTest.hG (C₂₉ * ς) ∧
      ∀ {κ βd : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ},
        A.AdmitsArguments outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] E.outer βd (C₂₉ * ς) 0
          ((C.L : ℝ) ^ 3 * (C₂₉ * ς)) →
        0 ≤ E.outer.C₁₉ → 2 ≤ E.outer.θ / 2 * C.M →
      ∀ {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ},
        CubeSystem.IsCubeParameters κ
          (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2))
            (Cubes.shrink 1 (ℓ.bodyCubes X 2)) s₂ →
        outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsCubeFieldDefined E.outer
          (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) s₂
            (.ofPair F₃.toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig))
              (Cubes.shrink 1 (ℓ.bodyCubes X 2)) ∧
        ∀ {b : ℝ}, 1 ≤ b → 16 * b * Real.exp (112 * κ) * (K𝔟 * (C.M * ς)) ≤ E.outer.c₁₂ →
        outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsSmallCubeData E.outer
          (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) s₂
            (.ofPair F₃.toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig)) b
              (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams E.eW_le
                (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f 0 0 0).cutReference V
                  (PairFrame.ofPair F₃.toConfig
                    (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig)).pairConfig)

/-- **The field `𝐇₂` of the chain of the body is defined, with small data, at a real pair**, for
given numbers `A` of `lem:argument-admissible`(ii): there is `a > 0`, which depends on `G`, `r_G`
and `L` only, such that for all numbers of `thm:minimiser`, `prop:free-data`, `prop:box-pair`,
`lem:collar-flow` and `lem:chain-link` there are `ϑ₁, c > 0`, `C'₃, C₂₉ ≥ 1` and `K_𝔟 ≥ 0` with the
property `MinimiserConstants.IsBodySecondBound`. -/
theorem MinimiserConstants.exists_isBodySecondBound [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL₀ : 0 < L) {A : ArgumentNumbers}
    (hA : A.Supplies hG L) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ →
      0 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ ≥ (1 : ℝ), ∃ K𝔟 ≥ (0 : ℝ),
        K.IsBodySecondBound hr hG Kd eMc ν c₉ B₈ C₂₄ A a ϑ₁ c C₃ C₂₉ K𝔟 := by
  obtain ⟨a₁, ha₁, Hconf⟩ :=
    MinimiserConstants.exists_isRealMinimiser_and_isFirstConfigNearBoxes (G := G) hr hG L
  obtain ⟨a₂, ha₂, Hreg⟩ :=
    MinimiserConstants.exists_restrict_mem_regularFields_of_isRealMinimiser_body (G := G) hr hG L
  refine ⟨min a₁ a₂, by positivity, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hc hc₁₀ hc₁₄
    hC₂₄ hbox hfl hl
  obtain ⟨ϑ₁, hϑ₁, c₁, hc₁, C₃, hC₃, Λ, hΛ, Hconf⟩ :=
    Hconf hK hMc hν₀ hν₁ hδ hBd hc hc₁₀ hc₁₄ hC₂₄ hbox hfl hl
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨c₂, hc₂, K𝔟, hK𝔟, Hfield⟩ := exists_secondField_boundary G hG L
    (K := (9 / 4) ^ 2) (by norm_num) hΛ₀.le
  have hB₃ := K.B₃_pos
  have ha₁v := K.a₁v_pos
  have hL₀' : (0 : ℝ) < L := Nat.cast_pos.2 hL₀
  refine ⟨ϑ₁, hϑ₁, min (min c₁ c₂) (min (a₂ / ((L : ℝ) ^ 2 * Λ)) (K.a₁v / (2 * ((L : ℝ) ^ 2 * Λ)))),
    by positivity, C₃, hC₃, max 1 (K.B₃ * (2 * ((L : ℝ) ^ 2 * Λ))), le_max_left _ _, K𝔟, hK𝔟, ?_⟩
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL X hX ε hε h16 h5 R 𝒵 f Zr t ς V H₃ harg hς
  simp only [le_min_iff] at h16 h5 hς
  obtain ⟨⟨hς₁, hς₂⟩, hς₃, hς₄⟩ := hς
  obtain ⟨hς₀, F₃, hF₃, hnear⟩ := Hconf h𝔫 hM₂ h𝔱 hX hε h16.1.1 h5.1.1
    (harg.mono (min_le_left _ _)) hς₁
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ hM
  rw [le_div_iff₀ (by positivity)] at hς₃ hς₄
  have hreg : restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
        𝔫.cubeTest.hG (max 1 (K.B₃ * (2 * ((L : ℝ) ^ 2 * Λ))) * ς) := by
    have hLΛ : (L : ℝ) ^ 2 * (Λ * ς) ≤ C.M * ς * ((L : ℝ) ^ 2 * Λ) := by
      calc (L : ℝ) ^ 2 * (Λ * ς) = ς * ((L : ℝ) ^ 2 * Λ) := by ring
        _ ≤ _ := by gcongr
    have hsm : (𝒵.chainAt (f X)).HasSmallPolydisc ν.a₀v a₂ :=
      ⟨harg.numbers.a₀v_le.trans (min_le_right _ _), harg.numbers.radius_le.trans
        (min_le_right _ _), harg.numbers.bound_mul_radius_le.trans (min_le_right _ _)⟩
    refine regularFields_mono ?_ (Hreg hK hMc hν₀ hν₁ hBd h𝔫 harg.centre hsm hF₃ (by positivity)
      (hLΛ.trans hς₃) (by linarith))
    calc K.B₃ * (2 * ((L : ℝ) ^ 2 * (Λ * ς))) = K.B₃ * (2 * ((L : ℝ) ^ 2 * Λ)) * ς := by ring
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _
  refine ⟨F₃, Label.AreSmallOld.eqOnBondsIn_firstConfig_of_isRealMinimiser hX hF₃, hreg,
    fun {κ βd E} hE hC₁₉ hθ {s₂} hs ↦ ?_⟩
  obtain rfl := h𝔫.L_eq
  have hdef := h𝒳.isCubeFieldDefined_bodySecond hX hA hE hs hreg
  refine ⟨hdef, fun {b} hb hc₁₂ ↦ ?_⟩
  have hD := h𝒳.areConfigDomains_bodyCubes hX
  have heq : (PairFrame.ofPair F₃.toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
      F₃.toConfig)).pairConfig = F₃.toConfig := PairFrame.pairConfig_ofPair _ _
  obtain ⟨C₃₇, -, Hf⟩ := Hfield _ E.outer.θ hC₁₉
  exact (Hf C rfl n ℓ P 𝒳 h𝒳 hL 𝔫.toBoundaryParams (ℓ.bodyCubes X 1) (ℓ.bodyCubes X 2)
    hD.second.subset_of_nonempty_inter hD.first.subset_of_nonempty_inter _ E.eW_le κ E.outer rfl rfl
      (hE.β_le.trans hE.βd_lt_one.le) hθ V _ _ ς hς₀ hς₂ (heq.symm ▸ hnear)
        (.of_gauge_eq_one _ rfl) s₂ hdef b hb hc₁₂).1

/-- **The field `𝐇₂` of the chain of the body is defined, with small data, at a real pair** (Core
`prop:membership-operation`, its second field), for a compact connected `G` and an odd `L ≥ 28`.
There are numbers `A` of `lem:argument-admissible`(ii), which depend on `G` and `L` only, with the
property of `MinimiserConstants.exists_isBodySecondBound`.  For these `A` the numerical hypotheses
on the families of the chain can be met, together with those of the first field, by
`ArgumentNumbers.exists_chainFamilies_admitsArguments`.  For one choice of `A` in both fields use
the statements for given `A`. -/
theorem MinimiserConstants.exists_isBodySecondDefined [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ A : ArgumentNumbers, A.Supplies hG L ∧
      ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
        {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
        K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
        0 ≤ ν.rate → 0 ≤ ν.bound → K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ →
        0 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
        K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
        K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
        ∃ ϑ₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ ≥ (1 : ℝ), ∃ K𝔟 ≥ (0 : ℝ),
          K.IsBodySecondBound hr hG Kd eMc ν c₉ B₈ C₂₄ A a ϑ₁ c C₃ C₂₉ K𝔟 :=
  (ArgumentNumbers.exists_supplies hG hodd hL).imp fun _ hA ↦
    ⟨hA, exists_isBodySecondBound hr hG (by omega) hA⟩

end CoreLean.WilsonLoop
