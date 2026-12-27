module

public import CoreLean.WilsonLoop.Core.BoundaryFieldSecond
public import CoreLean.WilsonLoop.Core.ChainFirstNearBoxes
public import CoreLean.WilsonLoop.Core.ChainLabelField
public import CoreLean.WilsonLoop.Core.CurrentLocality

/-!
# The second field of the chain at the first configuration, near the boundary of its domain

`lem:boundary-field-second` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is about the
second field `𝐇₂` of the chain at the first configuration `c₃` of `prop:first-configuration`, in its
frame `(W₃, 𝕁_{W₃}, k₃)`, `W₃ = e^{ia₀𝔶₃}W₀`.  `exists_secondField_boundary` proves its bounds for
any frame, with the properties of the frame as hypotheses.  Here these are derived for the frame of
the first configuration: the bound of `Ad_{k₃}⁻¹`, that `W₃` is a small move of the reference field
near the boundary of `Y₂`, and that `c₃` is near the trivial configuration in the boxes.

## Main definitions

* `FlowBase.pairFrame`: the frame `(e^{ia₀𝔶}W₀, k)` over a base with a second entry in divergence
  form (`def:chain-entries`(i)).

## Main statements

* `PairFrame.pairEntry_eq_current`: the second entry of the pair of a frame is the current of its
  configuration, if that of the frame is (`eq:first-entry`).
* `Label.AreSmallOld.exists_secondField_boundary_firstConfig`: `lem:boundary-field-second` for the
  first configuration of `prop:first-configuration`.

## References

* Core, `lem:boundary-field-second` and its proof, `eq:first-link-smallness`,
  `eq:boundary-field-second`, `def:chain-entries`, `eq:first-entry`, `eq:chain-fields`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid Lattices SequenceIndex Transports WalkLocal

open scoped Label

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The frame of a configuration over a base -/

/-- **The second entry of the pair of a frame is the current of its configuration** (Core
`def:chain-entries`(iii), `eq:first-entry`: `𝕁_{W} = J(W) = Ad_k⁻¹J(c)`), at the interior bonds of a
set `D`, for a configuration `c` which is `W^k` on `D`, if the second entry of the frame is the
current of `W` there and `Ad_k` maps `𝔤^c` to itself on `D`. -/
theorem PairFrame.pairEntry_eq_current {G : GaugeGroup N} {m : ℕ} [NeZero m] {D : Finset (Site m)}
    {F : PairFrame N m} {c : Config N m} (a : ℂ) (hG : G.LieInput)
    (hk : ∀ x ∈ D, F.gauge x ∈ G.lieCStabilizer)
    (hJ : ∀ b ∈ innerBondsIn D, SecondEntryForms.secondEntry ⟨F.K, F.ψ, F.p⟩ a F.config b.1 b.2 =
      current a hG F.config b.1 b.2)
    (hc : EqOnBondsIn D c F.pairConfig) {b : Fin 4 × Site m} (hb : b ∈ innerBondsIn D) :
    F.pairEntry a b.1 b.2 = current a hG c b.1 b.2 := by
  classical
  -- continue `k` by `1` outside `D`
  set k : Site m → GLN := fun x ↦ if x ∈ D then F.gauge x else 1
  have hk' (x) : k x ∈ G.lieCStabilizer := by
    simp only [k]
    split_ifs with hx
    exacts [hk x hx, one_mem _]
  have hbD := mem_bondsIn.1 (innerBondsIn_subset_bondsIn D hb)
  have h : EqOnBondsIn D c (F.config.gauge k) := fun b' hb' ↦ by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb'
    rw [hc b' hb']
    simp only [PairFrame.pairConfig, Config.gauge, k, ite_eq_left h₁, ite_eq_left h₂]
  rw [current_congr_of_eqOnBondsIn a hG h hb, current_gauge_of_mem_lieCStabilizer a hG _ hk']
  simp only [PairFrame.pairEntry, AdF1, hJ b hb, k, ite_eq_left hbD.1]

/-- **The frame `(W, k)` with `W = e^{ia₀𝔶}W₀` over the base `W₀`** (Core `def:chain-entries`(i)),
with a second entry `D^*K + Dψ + p` in divergence form.  In the Core the second entry is the current
of `W` (`PairFrame.pairEntry_eq_current`), with the forms of `lem:first-frame-admissible`(i). -/
@[simps]
def FlowBase.pairFrame {S : Scales} (B : FlowBase N S) (y : Form1 N S.size) (k : Site S.size → GLN)
    (J : SecondEntryForms N S.size) : PairFrame N S.size where
  config := expMul (S.spacing 0 : ℂ) y B.config
  K := J.K
  ψ := J.ψ
  p := J.p
  gauge := k

namespace Label.AreSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}

omit [CompactSpace G.carrier] in
/-- That a configuration is near the trivial one in the boxes in `Y` depends on its values on the
bonds of `Y` only. -/
theorem IsFirstConfigNearBoxes.congr {𝔟 : BoundaryParams C G} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {W₀ : ComplexData N C.toScales} {c c' : Config N C.size} {K p t ϑ : ℝ}
    (h : h𝒳.IsFirstConfigNearBoxes hL 𝔟 Y W₀ c K p t ϑ)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) c' c) :
    h𝒳.IsFirstConfigNearBoxes hL 𝔟 Y W₀ c' K p t ϑ where
  exists_gauge X hX hXY := by
    obtain ⟨P', 𝔞, h₁, h₂, h₃⟩ := h.exists_gauge X hX hXY
    exact ⟨P', 𝔞, h₁, h₂, (hc.mono ((h𝒳 X hX).treatedBox_subset_unionSites.trans
      (CubeGrid.unionSites_mono hXY))).trans h₃⟩
  exists_datum X hX hXY := by
    obtain ⟨u, h₁, h₂⟩ := h.exists_datum X hX hXY
    refine ⟨u, h₁, fun b hb hbX ↦ ?_⟩
    rw [Scales.complexAverages_congr (isUnion_cells_unionSites ℓ Y) hc le_rfl
      (Scales.bondsWithin_mono (CubeGrid.unionSites_mono hXY)
        ((h𝒳 X hX).treatedBoxBonds_subset_bondsWithin hbX))]
    exact h₂ b hb hbX

variable [NeZero N] {𝔫 : StageNumbers C G} {ν : FlowNumbers}
  {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G} {K τ₀ s : ℝ}
  {B : FlowBase N C.toScales} {y₃ : Form1 N C.size}
  {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The configuration `W₃ = e^{ia₀𝔶₃}W₀` is `e^{ia₀A₃}U` on `Y₃`, with `N(A₃; ·)` small in the
units of the outer part of the cut sequence** (Core, "The bound" in the proof of
`lem:boundary-field-second`), which are at most those of the new sequence. -/
theorem IsFirstFrame.exists_isOverOn (hK : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃)
    {eW : ℕ} (hw : eW ≤ 𝔫.toBoundaryParams.eMc) (J : SecondEntryForms N C.size) :
    ∃ A : Form1 N C.size, (B.pairFrame y₃ k₃ J).IsOverOn
      outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw] Z.base.toConfig (K * (τ₀ + s)) A
        ((C.pi n ℓ.ord_le).unionSites Y) := by
  obtain ⟨A, -, hAe, hAb⟩ := hK.exists_form
  have hYX : (C.pi n ℓ.ord_le).unionSites Y ⊆ (C.pi n ℓ.ord_le).enlargeSites 1
    ((C.pi n ℓ.ord_le).unionSites Y) := (C.pi n ℓ.ord_le).subset_enlargeSites 1 _
  have hU := SupportField.eqOnBondsIn_toConfig_extend_restrict
    ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)) Z.base 1
  have hnext {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) (μ : Fin 4) :
      x + unit _ μ ∈ (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y) := by
    refine (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨x, hx, ?_⟩)
    rw [mul_one]
    exact (dinf_add_unit x μ).trans (C.pi n ℓ.ord_le).side_pos
  have hbd {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) :
      unitNorm Z.base.toConfig A
        (outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].spacingAt x) x ≤ K * (τ₀ + s) := by
    refine (unitNorm_mono_unit (DomainSeq.spacingAt_pos _ _).le
      (DomainSeq.spacingAt_le_of_Ω_subset (D := h𝒳.chainNewSeq hL)
        (h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔫.toBoundaryParams.M₁_le
          𝔫.toBoundaryParams.eMc_add_two_le) x)).trans ?_
    rw [← unitNorm_congr hU (hYX hx) (hnext hx)]
    exact (hAb x hx).1
  refine ⟨A, fun x hx μ ↦ ?_, fun x hx μ ↦ ?_, fun x hx i ↦ ?_⟩
  · have hb : (μ, x) ∈ bondsIn ((C.pi n ℓ.ord_le).enlargeSites 1
        ((C.pi n ℓ.ord_le).unionSites Y)) := mem_bondsIn.2 ⟨hYX hx, hnext hx μ⟩
    exact (hAe _ hb).trans (hU.expMul _ A _ hb)
  · exact (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ _).le μ).trans (hbd hx)
  · exact (sq_mul_norm_gradU_le_unitNorm (DomainSeq.spacingAt_pos _ _).le i).trans (hbd hx)

variable {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s₀ : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
  {Wp : Finset (Site C.size)} {Cfl Cl e ϑ ς : ℝ} {𝔄 : Form1 N C.size} {A : ℓ.ChainArguments N}

/-- **The frame of the first configuration is bounded** (Core, "The first configuration in the
boxes" and "The covariance" in the proof of `lem:boundary-field-second`): `‖Ad_{k₃}⁻¹‖ ≤ 16` on the
cubes of `Y₃` which touch no cube outside `Y₃`, and `Ad_{k₃}` maps `𝔤^c` to itself. -/
theorem IsFirstOutput.isBoundedOn
    (hF : h𝒳.IsFirstOutput hL 𝔫 R s₀ ν Y Y₂ z Zr Z Wp Cfl Cl e K ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃)
    (hς : K * (ς + K * ς) ≤ 1 / 4) (J : SecondEntryForms N C.size) :
    (B.pairFrame y₃ k₃ J).IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) := by
  have hsub := CubeGrid.unionSites_mono (g := C.pi n ℓ.ord_le) (Cubes.shrink_subset 1 Y)
  refine ⟨fun x hx ↦ ?_, fun x hx X ↦ ?_⟩
  · exact sup_le GaugeGroup.carrier_le_lieCStabilizer
      (GaugeGroup.complexified_le_lieCStabilizer 𝔫.cubeTest.hG)
      (hF.isFirstConfig.gauge_mem x (hsub hx))
  · refine (hF.isFirstFrame.norm_Ad_le hx (hF.norm_gauge_sub_one_le x (hsub hx)) hς X).2.trans ?_
    gcongr
    norm_num

/-- **`lem:boundary-field-second` for the first configuration** (Core): the second field `𝐇₂` of the
chain, formed at the first configuration `c₃` of `prop:first-configuration` in its frame
`(W₃, 𝕁_{W₃}, k₃)`, is defined, and near the boundary of `Y₂` the field `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` is at
most `C₃₇ e^{112κ₁ - δ₅M} Mς₃ 4^{-(n-m)}`.

There is `a₁ > 0`, depending on `G`, `r` and `L` only.  For the constant `K₁` of the first link
there are `c₀ > 0` and `K_𝔟`, and for the numbers `C₁₉` and `δ₅ = θ/2` of `prop:parameter-field` a
number `C₃₇`, all chosen before the block size, the label and the fields, with the following
property.  Let the domains `Y₂`, `Y₃` be as in `def:chain-pair`, let `U`, `W₀` and the centres be as
in `prop:first-configuration`, with `a^v_0` and the polydiscs small in terms of `a₁`, and let the
first link have the properties `IsFirstOutput`.  Let `ς₃` be a number with `t`, `ϑ = C₂₄M⁷ε`, `τ₀`,
`t_Λ ≤ ς₃` and `Mς₃ ≤ c₀`.  The sum `eq:first-link-smallness` is such a number: it bounds each of
its terms, and also `τ₀ + sup(n_𝔄 + n^∂_{𝐇₃}) + C₂₅M⁷ε`, which is what
`MinimiserConstants.exists_isFirstOutput` asks of the number of `IsFirstOutput`.  Let the forms `J`
of the second entry `𝕁_{W₃}` make the frame admissible on the cubes of the field, which is
`lem:first-frame-admissible`(iii), and let `2⁴ a e^{112κ₁} K_𝔟 Mς₃ ≤ c₁₂`, with a room `a ≥ 1`, in
the Core `16`.  Then

* `𝐇₂` is defined, with the room `a`;
* at the sites within `7M_c a_n` of `Y₂` and of its complement, in the layer `m` of the old
  sequence, `N(𝐇'₂; y) + [𝐇'₂]_β(y) ≤ C₃₇ e^{112κ₁ - δ₅M} Mς₃ 4^{-(n-m)}`
  (`eq:boundary-field-second`);
* if `C₃₇Me^{112κ₁ - δ₅M} ≤ 1`, this is at most `ς₃`, so that the number `ς` of
  `eq:second-smallness` is at most `2ς₃`;
* `eq:boundary-field-condition` holds for `𝐇'₂` with a number `b` if
  `C₃₇Me^{112κ₁ - δ₅M}ς₃ ≤ bρ_{0,n}` (`eq:boundary-room-second`).

The gauges of `U` in the boxes, with the constant `t_Λ`, are a part of the base for the chain, asked
in every component in `Y₃` (`def:chain-base`(ii), the hypothesis (b) of
`prop:second-configuration`).  The reference data in the boxes are those of the components in `Y₃`,
and the outer fields of the centres of the boxes are `M^n(U)`, as in
`exists_isFirstConfigNearBoxes`.  That the forms `J` give the current of `W₃` is not used here; it
makes the pair of the frame `(c₃, J(c₃))` (`PairFrame.pairEntry_eq_current`). -/
theorem exists_secondField_boundary_firstConfig {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) : ∃ a₁ > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ →
    ∃ c₀ > (0 : ℝ), ∃ K𝔟 ≥ (0 : ℝ), ∀ C₁₉ θ : ℝ, 0 ≤ C₁₉ → ∃ C₃₇ ≥ (0 : ℝ),
      ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
      {Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)},
      𝔫.cubeTest.r = r → ℓ.AreConfigDomains 𝒳 Wp Y₂ Y₃ →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y₃) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a₁ →
      ∀ {Cfl Cl e ϑ t τ₀ β tΛ ς₃ : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ : Site C.size → GLN}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y₃ z Zr Z t →
      h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς₃ B 𝔄 A h₀ y₃ k₃ →
      (∀ X ∈ 𝒳, X ⊆ Y₃ → (z X).outer = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base) →
      (∀ X ∈ 𝒳, X ⊆ Y₃ → ∃ v A₀, IsBoxFrame C.toScales G n β tΛ
        (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig v A₀) →
      (∀ X ∈ 𝒳, X ⊆ Y₃ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
        ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2) →
      0 ≤ ϑ → 0 ≤ τ₀ → 0 ≤ tΛ → t ≤ ς₃ → ϑ ≤ ς₃ → τ₀ ≤ ς₃ → tΛ ≤ ς₃ → C.M * ς₃ ≤ c₀ →
      ∀ {eW : ℕ} {hw : eW ≤ 𝔫.toBoundaryParams.eMc} {κ : ℝ}
        (E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom hG C.eM n κ),
      E.C₁₉ = C₁₉ → E.θ = θ → E.β ≤ 1 → 2 ≤ θ / 2 * C.M →
      ∀ (J : SecondEntryForms N C.size) (s₂ : (C.pi n ℓ.ord_le).Idx → ℂ),
      outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsCubeFieldDefined E
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ (B.pairFrame y₃ k₃ J)
          (Cubes.shrink 1 Y₃) →
      ∀ a : ℝ, 1 ≤ a → 16 * a * Real.exp (112 * κ) * (K𝔟 * (C.M * ς₃)) ≤ E.c₁₂ →
      outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsSmallCubeData E
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ (B.pairFrame y₃ k₃ J) a
        (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams hw A.cutReference A.config
          (B.pairFrame y₃ k₃ J).pairConfig) ∧
      ∀ (e' R' : ℕ) (he' : e' ≤ C.mT)
        (𝔖 : LocalisedSetting (hw.trans (by
          have := 𝔫.toBoundaryParams.eMc_add_two_le; have := C.eM_le_mT; omega))
          (27 * C.L ^ (𝔫.toBoundaryParams.eMc - eW)) he' R'),
      𝔖.D = outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw] →
      𝔖.DecaysNearBoundary E.β Z.base.toConfig
        (AdF1 k₃⁻¹ (h𝒳.secondField hL 𝔫.toBoundaryParams Y₃ s₂ E A.cutReference A.config
          (B.pairFrame y₃ k₃ J)))
        ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n
        (C₃₇ * Real.exp (112 * κ - θ / 2 * C.M) * C.M * ς₃) ∧
      (C₃₇ * C.M * Real.exp (112 * κ - θ / 2 * C.M) ≤ 1 →
        ∀ y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)
          (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)),
        y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ
          (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) →
        unitNorm Z.base.toConfig (AdF1 k₃⁻¹ (h𝒳.secondField hL 𝔫.toBoundaryParams Y₃ s₂ E
            A.cutReference A.config (B.pairFrame y₃ k₃ J))) (𝔖.D.spacingAt y) y +
          𝔖.unitHolder E.β Z.base.toConfig (AdF1 k₃⁻¹ (h𝒳.secondField hL 𝔫.toBoundaryParams Y₃ s₂ E
            A.cutReference A.config (B.pairFrame y₃ k₃ J))) y ≤ ς₃) ∧
      ∀ (st : StepNumbers) (D : ThresholdData), st.IsAdmissible D C → D.γ < 1 →
      ∀ c q b : ℝ, 0 ≤ c → 0 ≤ q → 0 ≤ b →
      C₃₇ * C.M * Real.exp (112 * κ - θ / 2 * C.M) * ς₃ ≤ b * (c * st.ĝ n * logInv (st.ĝ n) ^ q) →
      𝔖.IsBoundarySmall E.β Z.base.toConfig
        (AdF1 k₃⁻¹ (h𝒳.secondField hL 𝔫.toBoundaryParams Y₃ s₂ E A.cutReference A.config
          (B.pairFrame y₃ k₃ J)))
        ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n b
        fun i ↦ c * st.ĝ i * logInv (st.ĝ i) ^ q := by
  obtain ⟨a₁, ha₁, hnear⟩ := exists_isFirstConfigNearBoxes (G := G) hr hG L
  refine ⟨a₁, ha₁, fun {K₁} hK₁ ↦ ?_⟩
  obtain ⟨c, hc, K₀, hK₀, hnear⟩ := hnear hK₁
  obtain ⟨c', hc', K𝔟, hK𝔟, hfield⟩ := exists_secondField_boundary G hG L
    (K := (9 / 4) ^ 2) (by norm_num) (zero_le_one.trans hK₀)
  refine ⟨min (min c c') (1 / (8 * K₁ ^ 2)), by positivity, K𝔟, hK𝔟, fun C₁₉ θ hC₁₉ ↦ ?_⟩
  obtain ⟨C₃₇, hC₃₇, hfield⟩ := hfield C₁₉ θ hC₁₉
  refine ⟨C₃₇, hC₃₇, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp hr𝔫 hY hcol ha₀ hBd hsm Cfl Cl e ϑ t τ₀ β
    tΛ ς₃ B 𝔄 y₃ A k₃ h₀ hZ hF hout hb hW₀ hϑ hτ₀ htΛ htς hϑς hτς htΛς hς eW hw κ E hE₁₉ hEθ hEβ
    hθM J s₂ hdef a ha hc₁₂
  simp only [le_min_iff] at hς
  obtain ⟨⟨hς₁, hς₂⟩, hς₃⟩ := hς
  rw [le_div_iff₀ (by positivity)] at hς₃
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hς₀ : 0 ≤ ς₃ := hϑ.trans hϑς
  have hς₄ : ς₃ * (8 * K₁ ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hς₀ hM) (by positivity)).trans hς₃
  have hK₁ς : K₁ * ς₃ ≤ K₁ ^ 2 * ς₃ :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hK₁ two_ne_zero) hς₀
  have hbdd : K₁ * (ς₃ + K₁ * ς₃) ≤ 1 / 4 := by linarith
  have hmove : K₁ * (τ₀ + ς₃) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hτς (zero_le_one.trans hK₁)
    linarith
  have hN := (hnear hCL hmT hr𝔫 hY.subset_union_treatedRegion hcol ha₀ hBd hsm hZ hF hout hb hW₀ hϑ
    hτ₀ htΛ htς hϑς hτς htΛς hς₁).congr (hF.isFirstConfig.eq_gauge.symm :
      EqOnBondsIn _ (B.pairFrame y₃ k₃ J).pairConfig _)
  obtain ⟨h₁, h₂⟩ := hfield C hCL n ℓ P 𝒳 h𝒳 hL 𝔫.toBoundaryParams Y₂ Y₃
    hY.second.subset_of_nonempty_inter hY.first.subset_of_nonempty_inter eW hw κ E hE₁₉ hEθ hEβ hθM
      A.config A.cutReference (B.pairFrame y₃ k₃ J) ς₃ hς₀ hς₂ hN (hF.isBoundedOn hbdd J)
        s₂ hdef a ha hc₁₂
  obtain ⟨A₃, hA₃⟩ := hF.isFirstFrame.exists_isOverOn hw J
  refine ⟨h₁, h₂ Z.base _ A₃ hmove (hA₃.mono ?_)⟩
  -- the neighbourhood of `Y₂` lies in `Y₃`
  refine (inter_subset_left.trans (siteNbhd_mono subset_rfl ?_)).trans
    (((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _).trans hY.enlargeSites_subset)
  have h := C.pow_eMc_le_M hL 𝔫.toBoundaryParams.eMc_add_two_le
  rw [mul_one, C.pi_side ℓ.ord_le, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end Label.AreSmallOld

end CoreLean.WilsonLoop
