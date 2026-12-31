module

public import CoreLean.WilsonLoop.Core.BodyDataNear
public import CoreLean.WilsonLoop.Core.WilsonBodyOuterData

/-!
# The links of the body at a real pair — `def:chain-pair`

The bound of the number `ω'_T` over a component (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
the proof of `prop:lumped-real`) is in `Core/WilsonBodyOuterData.lean` for links which satisfy
`Label.AreSmallOld.IsRealBodyChain`.  Here these conditions are derived for the chain of the body at
a real pair: the configurations `c₃`, `c₂`, `c₁` of `def:chain-pair`(iii)–(v), formed at a gauge
field `F` and at forms `𝐇₃`, `𝐇₂`, `𝐇₁` with values in `𝔤`, and the configuration `c₃^full` of
`def:wilson-part`.

What is asked of `c₃` and `c₂` is that they are on their supports gauge fields with small
plaquettes (`DomainSeq.IsRealMinimiser`), as `prop:first-configuration` and
`prop:second-configuration` give it at a real pair.  Then

* they are regular minimisers for the averages of these fields, and these averages are the data of
  the link on the bonds of its layers;
* off `X^{∼-2}` the data of the order `n` are the averages of `F`, since the boxes and the set
  `𝒵''` lie in the sets `X^{∼-2}`;
* on the outer bonds off `X^{∼-2}`, those of the layers `i < n`, the data of a link are the averages
  of a gauged move of the configuration from which it starts, and are within `K₁h` of its averages,
  where `h` is a bound of `a_n‖𝐇_i‖` off `X^{∼1}`, as these bonds lie there
  (`Label.IsBodySeq.mem_bondsWithin_sdiff`).

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.AreBodyCentresRegular`, `AreBodyLinksReal`: the hypotheses
  on the centres and on the links.
* `CoreLean.WilsonLoop.Label.AreBodyFormsSmall`: the bounds of the forms on the outer bonds of the
  links.
* `CoreLean.WilsonLoop.Label.AreSmallOld.HasRealBodyLinks`: the hypotheses on the centres and on the
  links hold at a pair.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_isRegularMinimiser_of_isRealMinimiser`: a real
  minimiser is a regular minimiser for its averages.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonTailAt.isRegularMinimiser_fullConfig`: the full
  configuration of the Wilson tail is in the axial gauge of the mean transports.
  `IsWilsonTailAt.exists_isRegularMinimiser_fullConfig_of_plaqDev_le` deduces this from the
  plaquettes on the body.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_isRealBodyChain`: the chain at a real pair
  satisfies `Label.AreSmallOld.IsRealBodyChain` with `η = K₁h`.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_areBodyLinksReal`: the
  bound of `ω'_T` over the chain.

The hypotheses are met at the trivial pair (`Label.AreSmallOld.exists_areBodyLinksReal_one`,
`Label.areBodyFormsSmall_zero`).

## References

* Core, `def:chain-pair`(ii)–(v), `def:wilson-part`, `prop:lumped-real`, `lem:gauged-bound`,
  `prop:relative-average-order`(vi), `prop:first-configuration`, `prop:second-configuration`.
-/

@[expose] public section

open Finset

open scoped CoreLean.WilsonLoop.Label Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### Real minimisers are regular -/

namespace MinimiserConstants

/-- A regular minimiser with a larger constant. -/
theorem IsRegularMinimiser.mono {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a a' : ℝ} {V : Data G S}
    {U : GField G S.size} (h : K.IsRegularMinimiser hr hG D W a V U) (ha : a ≤ a') :
    K.IsRegularMinimiser hr hG D W a' V U :=
  ⟨h.isRegularData.mono (by linarith), h.isMinimal, h.isAxialGaugeOn⟩

/-- **A real minimiser is a regular minimiser for its averages** (Core, `def:chain-pair`(ii),
`thm:minimiser`(i), `prop:regular-averages`(ii)): there is `c > 0`, depending on `G`, `r_G` and `L`
only, such that for a regular centre with a small polydisc, a real minimiser `F` with the constant
`α`, `L²α ≤ c` and `2L²α ≤ a^v_1`, is a regular minimiser with the constant `L²α`, for all data
which are its averages on the bonds of the layers in `W`.  There the complex data from which it is
formed are its averages too. -/
theorem exists_isRegularMinimiser_of_isRealMinimiser {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT →
      ∀ {K : MinimiserConstants G r L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq C.toScales e he R} {W : Finset (Site C.size)} {a₀v a₁v B₃ : ℝ}, a₀v = K.a₀v →
      D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃ → D.HasCollar W → a₀v ≤ c →
      ∀ {n : ℕ}, n ≤ C.k → D.Ω (n + 1) = ∅ → ∀ {Z : MinimiserCentre G C.toScales},
      D.IsRegularCentre hr hG W a₀v a₁v Z → 0 ≤ Z.bound → Z.radius ≤ c →
      Z.bound * Z.radius ≤ c → ∀ {V : ComplexData N C.toScales} {F : GField G C.size} {α : ℝ},
      D.IsRealMinimiser hG W a₀v Z V F α → 0 ≤ α → (C.L : ℝ) ^ 2 * α ≤ c →
      2 * ((C.L : ℝ) ^ 2 * α) ≤ a₁v →
      (∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ C.bondsWithin i hi W →
          V i b.1 b.2 = Data.averages hr F i b.1 b.2) ∧
        ∀ {V' : Data G C.toScales}, (Data.averages hr F).EqOnLayers D W V' →
          K.IsRegularMinimiser hr hG D W ((C.L : ℝ) ^ 2 * α) V' F := by
  obtain ⟨c, hc, Hreg⟩ :=
    DomainSeq.IsRegularCentre.exists_regular_of_centredMinimiser_eq (N := N) hr hG L
  refine ⟨c, hc, ?_⟩
  rintro C hCL hmT K e he R _ D W _ a₁v B₃ rfl H hW ha₀ n hnk hn Z hZ hB₆ hρ hBρ V F α h hα hαc hαa
  obtain ⟨hreg, hV, -⟩ := Hreg hCL hmT H hW ha₀ hn hZ hB₆ hρ hBρ h.defined h.eq hα hαc hαa
    fun i hi ↦ h.plaqDev_le i (hi.trans hnk)
  refine ⟨hV, fun {V'} hV' ↦ ?_⟩
  have hreg' := (hV'.isRegularData_iff_of_containsPlaquetteBlocks H.two_mul_L_le
    (hW.containsPlaquetteBlocks H.two_mul_L_le)).1 hreg
  refine .of_restrict_eq H hαa hreg' (hZ.restrict_eq_axialMinimiser H hW (fun i hi b hb hbW ↦ ?_)
    (hreg'.mono hαa) h.defined h.eq)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
  rw [hV i hi b hb hbW, hV'.layer i hi b hb h₁ h₂]

/-- **The data of a real link** (Core, `def:chain-pair`(ii)–(v)): the case of the theorem
`exists_isRegularMinimiser_of_isRealMinimiser` for the data of a link of a chain sequence `D₀`,
which are the given data on the layers of `D₀` and the averages of a gauged move elsewhere.  Let `T`
lie in the last domain of `D₀` and in the support, and let the given data have on the bonds of
`T^{(n)}` in `T` the values of data `Vₙ` with values in `G`.  Then the configuration `F'` of the
link is a regular minimiser for data `V'` with values in `G` which are `Vₙ` on these bonds, also on
those which are not in a layer of `D`, and which are those of the link on the bonds of the lower
layers. -/
theorem exists_isRegularMinimiser_linkData {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT →
      ∀ {K : MinimiserConstants G r L} {e e' : ℕ} {he : e ≤ C.mT} {he' : e' ≤ C.mT} {R R' : ℕ}
      [NeZero R] [NeZero R'] {D₀ : DomainSeq C.toScales e' he' R'} {D : DomainSeq C.toScales e he R}
      {W : Finset (Site C.size)} {a₀v a₁v B₃ : ℝ}, a₀v = K.a₀v →
      D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃ → D.HasCollar W → a₀v ≤ c →
      ∀ {n : ℕ} (hnk : n ≤ C.k), D.Ω (n + 1) = ∅ → D₀.Ω (n + 1) = ∅ →
      ∀ {Z : MinimiserCentre G C.toScales}, D.IsRegularCentre hr hG W a₀v a₁v Z → 0 ≤ Z.bound →
      Z.radius ≤ c → Z.bound * Z.radius ≤ c →
      ∀ {V : ComplexData N C.toScales} {A : Form1 N C.size} {c₀ : Config N C.size}
        {F : GField G C.size} {α : ℝ},
      D.IsRealMinimiser hG W a₀v Z (D₀.linkData V A c₀) F α → 0 ≤ α → (C.L : ℝ) ^ 2 * α ≤ c →
      2 * ((C.L : ℝ) ^ 2 * α) ≤ a₁v →
      ∀ {T : Finset (Site C.size)}, T ⊆ D₀.Ω n → T ⊆ W → ∀ {Vₙ : GField G (C.cellNum n)},
      (∀ b ∈ C.bondsWithin n hnk T, V n b.1 b.2 = Vₙ b.1 b.2) →
      ∃ V' : Data G C.toScales, K.IsRegularMinimiser hr hG D W ((C.L : ℝ) ^ 2 * α) V' F ∧
        (∀ b ∈ C.bondsWithin n hnk T, V' n b.1 b.2 = Vₙ b.1 b.2) ∧
        ∀ i (hi : i ≤ C.k), i < n → ∀ b ∈ D.layerBonds i hi, b ∈ C.bondsWithin i hi T →
          D₀.linkData V A c₀ i b.1 b.2 = V' i b.1 b.2 := by
  classical
  obtain ⟨c, hc, H⟩ := exists_isRegularMinimiser_of_isRealMinimiser (N := N) hr hG L
  refine ⟨c, hc, ?_⟩
  intro C hCL hmT K e e' he he' R R' _ _ D₀ D W a₀v a₁v B₃ ha HU hW ha₀ n hnk hn hn₀ Z hZ hB₆ hρ hBρ
    V A c₀ F α h hα hαc hαa T hTΩ hTW Vₙ hVₙ
  obtain ⟨hV, hmin⟩ := H hCL hmT ha HU hW ha₀ hnk hn hZ hB₆ hρ hBρ h hα hαc hαa
  let V' : Data G C.toScales := Data.piecewise
    (fun i hi ↦ if i = n then C.bondsWithin i hi T else ∅) (Data.ofLayer n Vₙ) (Data.averages hr F)
  have htop (b) (hb : b ∈ C.bondsWithin n hnk T) : V' n b.1 b.2 = Vₙ b.1 b.2 := by
    refine (Data.piecewise_apply_of_mem hnk (by simpa using hb)).trans ?_
    simp [Data.ofLayer]
  have hlow {i} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
      (hb : i = n → b ∉ C.bondsWithin i hi T) : V' i b.1 b.2 = Data.averages hr F i b.1 b.2 :=
    Data.piecewise_apply_of_notMem hi (by split_ifs with h <;> simp [hb, h])
  refine ⟨V', hmin ⟨fun i hi b hb h₁ h₂ ↦ ?_⟩, htop, fun i hi hin b hb hbT ↦ ?_⟩
  · by_cases hT : i = n ∧ b ∈ C.bondsWithin i hi T
    · obtain ⟨rfl, hT⟩ := hT
      refine Subtype.ext ?_
      rw [htop b hT, ← hVₙ b hT, ← hV i hi b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩),
        DomainSeq.linkData_of_mem hi (DomainSeq.mem_layerBonds_of_mem_bondsWithin_Ω hn₀
          (Scales.bondsWithin_mono hTΩ hT))]
    · exact (hlow hi fun h h' ↦ hT ⟨h, h'⟩).symm
  · rw [hV i hi b hb (Scales.bondsWithin_mono hTW hbT), hlow hi fun h ↦ absurd h hin.ne]

end MinimiserConstants

/-! ### The hypotheses on the centres and on the links -/

/-- **The forms of the links of the body are small** (Core, `def:chain-pair`(iii)–(v),
`prop:lumped-real`): `a_n‖𝐇_i‖ ≤ h` on the bonds of the domains off `X^{∼1}`, for `𝐇₃` on
`𝖻_X^{∼2}`, `𝐇₂` on `𝖻_X^{∼1}` and `𝐇₁` on `𝖻_X`.  There the outer bonds of the links lie, at the
distance `M R_n a_n` from the treated components.  For the fields of the chain this comes from their
decay (`Label.AreSmallOld.AreRealBodyFields.areBodyFormsSmall`); the forms `0` are small with
`h = 0`.  The indices are those of the Core, which counts from the last configuration: `form₃` is
about `𝐇₃`, the form of the first link. -/
structure Label.AreBodyFormsSmall {C : CubeSystem} {n : ℕ} (ℓ : Label C n)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (H₁ H₂ H₃ : Form1 N C.size) (h : ℝ) : Prop where
  /-- The form of the first link. -/
  form₃ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 2 \ ℓ.componentNbhd X 1), C.spacing n * ‖H₃ b.1 b.2‖ ≤ h
  /-- The form of the second link. -/
  form₂ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 1 \ ℓ.componentNbhd X 1), C.spacing n * ‖H₂ b.1 b.2‖ ≤ h
  /-- The form of the third link. -/
  form₁ : ∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1), C.spacing n * ‖H₁ b.1 b.2‖ ≤ h

namespace Label.AreSmallOld

section Data

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (H₁ H₂ H₃ : Form1 N C.size)

/-- **The centres of the four configurations of the body are regular** (Core, `def:chain-pair`(ii),
the last sentence, `def:wilson-part`), with polydiscs which are small for the number `c`: the
centres of `c₃`, `c₂`, `c₁` and of `c₃^full`. -/
structure AreBodyCentresRegular (c : ℝ) : Prop where
  /-- The centre of `c₃`. -/
  first : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRegularCentre 𝔫.cubeTest.hr
    𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
      (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
  /-- The centre of `c₂`. -/
  second : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRegularCentre 𝔫.cubeTest.hr
    𝔫.cubeTest.hG
      (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
  /-- The centre of `c₁`. -/
  third : (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).IsRegularCentre 𝔫.cubeTest.hr
    𝔫.cubeTest.hG (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
      (bodyCentre 𝒳 𝔫 X 𝒵 f)
  /-- The centre of `c₃^full`. -/
  full : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRegularCentre 𝔫.cubeTest.hr
    𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v 𝒵.full
  /-- The bound of the background field is not negative. -/
  bound_nonneg : 0 ≤ 𝒵.chain.bound
  /-- The polydiscs of the centre of the chain are small. -/
  small : (𝒵.chainAt (f X)).HasSmallPolydisc 𝔫.cubeTest.a₀v c

/-- **The links of the body at a real pair** (Core, `def:chain-pair`(iii)–(v),
`def:wilson-part`, `prop:first-configuration`, `prop:second-configuration`).  At the gauge field `F`
of the pair and at the forms `𝐇₁`, `𝐇₂`, `𝐇₃`,

* `F` has small plaquettes on `𝖻_X^{∼2}`, in the units of the new sequence;
* `c₃` and `c₂` are on their supports gauge fields `F₃` and `F₂` with small plaquettes, all with the
  constant `α`;
* `c₁` and `c₃^full` are defined;
* the forms have values in `𝔤` on the bonds of the domains off `X^{∼1}`: `𝐇₃` on `𝖻_X^{∼2}`, `𝐇₂` on
  `𝖻_X^{∼1}` and `𝐇₁` on `𝖻_X`.

The size of the forms there is a condition of its own (`Label.AreBodyFormsSmall`). -/
structure AreBodyLinksReal (F F₃ F₂ : GField G C.size) (α : ℝ) : Prop
    extends h𝒳.AreBodyConfigsReal hL 𝔫 R s X 𝒵 f F.toConfig H₁ H₂ H₃ F₃ F₂ α where
  /-- The plaquettes of the pair. -/
  plaqDev_le : (h𝒳.chainNewSeq hL).PlaqDevLE (ℓ.bodyDomain X 2) α F
  /-- The third configuration is defined. -/
  third : h𝒳.IsBodyConfigDefined hL 𝔫 R s X 𝒵 f F.toConfig H₁ H₂ H₃
  /-- The full configuration is defined. -/
  full : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCentredMinimiserDefined
    𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝒵.full
      (C.complexAverages F.toConfig)
  /-- The form of the first link is real. -/
  form₃_mem : ∀ b ∈ bondsIn (ℓ.bodyDomain X 2 \ ℓ.componentNbhd X 1), H₃ b.1 b.2 ∈ G.lie
  /-- The form of the second link is real. -/
  form₂_mem : ∀ b ∈ bondsIn (ℓ.bodyDomain X 1 \ ℓ.componentNbhd X 1), H₂ b.1 b.2 ∈ G.lie
  /-- The form of the third link is real. -/
  form₁_mem : ∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1), H₁ b.1 b.2 ∈ G.lie

/-- **The centres and the links of the body at a real pair** (Core, `lem:component-hypotheses`(ii),
`prop:lumped-real`), at the gauge field `F` of the pair and at the forms `𝐇₁`, `𝐇₂`, `𝐇₃`: the
centres are regular with polydiscs of the size `c`, and there are gauge fields `F₃` and `F₂` for the
first two links, with which the links are real with the constant `α`.  No bound of the forms is a
part of this: it comes from their decay. -/
structure HasRealBodyLinks (F : GField G C.size) (c α : ℝ) : Prop where
  /-- The centres are regular. -/
  centres : h𝒳.AreBodyCentresRegular hL 𝔫 X 𝒵 f c
  /-- The links are real. -/
  exists_areBodyLinksReal : ∃ F₃ F₂ : GField G C.size,
    h𝒳.AreBodyLinksReal hL 𝔫 R s X 𝒵 f H₁ H₂ H₃ F F₃ F₂ α

variable {h𝒳 hL 𝔫 R s X 𝒵 f H₁ H₂ H₃}

/-- The centres are regular with polydiscs of a larger size. -/
theorem AreBodyCentresRegular.mono {c c' : ℝ} (h : h𝒳.AreBodyCentresRegular hL 𝔫 X 𝒵 f c)
    (hc : c ≤ c') : h𝒳.AreBodyCentresRegular hL 𝔫 X 𝒵 f c' :=
  { h with small := h.small.mono hc }

/-- The links are real with a larger bound of the plaquettes. -/
theorem AreBodyLinksReal.mono {F F₃ F₂ : GField G C.size} {α α' : ℝ}
    (H : h𝒳.AreBodyLinksReal hL 𝔫 R s X 𝒵 f H₁ H₂ H₃ F F₃ F₂ α) (hα : α ≤ α') :
    h𝒳.AreBodyLinksReal hL 𝔫 R s X 𝒵 f H₁ H₂ H₃ F F₃ F₂ α' :=
  { H with
    first := H.first.mono hα
    second := H.second.mono hα
    plaqDev_le := fun i hi p hp ↦ (H.plaqDev_le i hi p hp).trans (by gcongr) }

end Data

end Label.AreSmallOld

/-! ### The chain -/

open Label

/-- **The full configuration of the Wilson tail is a regular minimiser** (Core, `def:wilson-part`,
`def:chain-pair`(ii), the remark after it): the theorem `IsWilsonTailAt.isRegularMinimiser_full` at
the configuration `c₃^full` of `def:wilson-part`, for a regular centre at which it is defined.
It is then in the axial gauge of the mean transports, which the Wilson tail does not say.  The
averages of `F` are asked to be the holomorphic ones on the bonds which it reads. -/
theorem Label.AreSmallOld.IsWilsonTailAt.isRegularMinimiser_fullConfig {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {K : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {aStar b t : ℝ}
    {F c₁ cFull c₀ U₀ Uₙ : GField G C.size} {V₁ V₀ : Data G C.toScales}
    {V : GField G (C.cellNum n)} {body box free : Config N C.size}
    (h : h𝒳.IsWilsonTailAt hL 𝔫.toBoundaryParams X aStar b t F c₁ cFull c₀ U₀ Uₙ V₁ V₀ V body
      (h𝒳.fullConfig hL 𝔫 X 𝒵 F.toConfig) box free)
    (h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K)
    (hK : K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
    (hZ : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRegularCentre 𝔫.cubeTest.hr
      𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v 𝒵.full)
    (hdef : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCentredMinimiserDefined
      𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝒵.full
        (C.complexAverages F.toConfig))
    (hav : ∀ i hi, ∀ b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) →
        C.complexAverages F.toConfig i b.1 b.2 = Data.averages 𝔫.cubeTest.hr F i b.1 b.2)
    (haStar : 2 * aStar ≤ 𝔫.cubeTest.a₁v) {a : ℝ} (ha : aStar ≤ a) :
    K.IsRegularMinimiser 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2))
      (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) a (Data.averages 𝔫.cubeTest.hr F) cFull := by
  have H := h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))
  have hreg := h.freeData.regular_left.mono haStar
  have hmin := hZ.restrict_eq_axialMinimiser H.toMinimiserUniquenessHyp H.hasCollar hav hreg hdef
    (h.full_eq.mono inter_subset_left)
  refine h.isRegularMinimiser_full h𝔟.a₀v_eq ?_ ha
  rw [hmin]
  exact H.toMinimiserUniquenessHyp.isAxialGaugeOn_axialMinimiser _ hreg

/-- **The full configuration is a regular minimiser from the plaquette bound alone** (Core,
`def:chain-pair`(ii), `lem:average-domain`(ii), `def:wilson-part`). For `L²α` sufficiently
small in terms of `G`, `r` and `L`, the bound on the twice enlarged body supplies the equality
of holomorphic and group averages in `isRegularMinimiser_fullConfig`. -/
theorem Label.AreSmallOld.IsWilsonTailAt.exists_isRegularMinimiser_fullConfig_of_plaqDev_le
    {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
        {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
        {K : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {aStar b t : ℝ}
        {F c₁ cFull c₀ U₀ Uₙ : GField G C.size} {V₁ V₀ : Data G C.toScales}
        {V : GField G (C.cellNum n)} {body box free : Config N C.size},
      h𝒳.IsWilsonTailAt hL 𝔫.toBoundaryParams X aStar b t F c₁ cFull c₀ U₀ Uₙ V₁ V₀ V body
        (h𝒳.fullConfig hL 𝔫 X 𝒵 F.toConfig) box free →
      𝔫.toBoundaryParams.IsOfMinimiser K → K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRegularCentre 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v 𝒵.full →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCentredMinimiserDefined
        𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝒵.full
          (C.complexAverages F.toConfig) →
      ∀ {α : ℝ}, 0 ≤ α → (C.L : ℝ) ^ 2 * α ≤ c →
      (h𝒳.chainNewSeq hL).PlaqDevLE (ℓ.bodyDomain X 2) α F →
      2 * aStar ≤ 𝔫.cubeTest.a₁v → ∀ {a : ℝ}, aStar ≤ a →
      K.IsRegularMinimiser 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) a (Data.averages 𝔫.cubeTest.hr F) cFull := by
  obtain ⟨c, hc, hav⟩ := DomainSeq.HasSmallPlaquettesOn.exists_complexAverages_eq_averages hr L
  refine ⟨c, hc, ?_⟩
  intro C hCL 𝔫 hr' n ℓ P 𝒳 h𝒳 hL K X 𝒵 aStar b t F c₁ cFull c₀ U₀ Uₙ V₁ V₀ V body box free
    h h𝔟 hK hZ hdef α hα hαc hp haStar a ha
  subst hr'
  have H := h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))
  refine h.isRegularMinimiser_fullConfig h𝔟 hK hZ hdef (fun i hi b hb hbW ↦ ?_) haStar ha
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
  have hpl := (DomainSeq.hasSmallPlaquettesOn_iff_plaqDevLE hα).2 hp
  exact hav hCL H.two_mul_L_le hα (by rwa [mul_comm])
    (hpl.mono DomainSeq.localisedSeq_Ω_subset subset_rfl) i hi b hb
    ((H.containsLayerBlocks i hi b hb h₁ h₂).trans inter_subset_left)

/-- **The chain of the body at a real pair** (Core, `def:chain-pair`(ii)–(v), `def:wilson-part`, the
bound of `ω'_T` in the proof of `prop:lumped-real`): there are `c > 0` and `K₁ ≥ 1`, depending on
`G`, `r_G` and `L` only, such that the links of the body of `X` at a real pair satisfy
`Label.AreSmallOld.IsRealBodyChain` with the number `η = K₁ h`, where `h` bounds the `a_n‖𝐇_i‖` off
`X^{∼1}`, and with every number `a ≥ L²α, a_⋆`.

The hypotheses: the numbers `𝔫` are those of `thm:minimiser`; the centres are regular
(`Label.AreSmallOld.AreBodyCentresRegular`); the links are real with the constant `α`
(`Label.AreSmallOld.AreBodyLinksReal`), `L²α ≤ c` and `2L²α ≤ a^v_1`, and their forms have the size
`h ≤ c` (`Label.AreBodyFormsSmall`); and `c₁` and `c₃^full` are the configurations of the Wilson
tail (`Label.AreSmallOld.IsWilsonTailAt`), whose data are regular with `2a_⋆ ≤ a^v_1`, with
`2L²B₃a_⋆ ≤ c`. -/
theorem MinimiserConstants.exists_isRealBodyChain {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c K₁ : ℝ, 0 < c ∧ 1 ≤ K₁ ∧ ∀ {K : MinimiserConstants G r L} {C : CubeSystem}
      {𝔫 : StageNumbers C G} {eMc : ℕ}, 𝔫.MinimiserSetting K hr hG eMc →
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G},
      h𝒳.AreBodyCentresRegular hL 𝔫 X 𝒵 f c →
      ∀ {F F₃ F₂ : GField G C.size} {H₁ H₂ H₃ : Form1 N C.size} {α h : ℝ},
      h𝒳.AreBodyLinksReal hL 𝔫 R s X 𝒵 f H₁ H₂ H₃ F F₃ F₂ α →
      ℓ.AreBodyFormsSmall X H₁ H₂ H₃ h → 0 ≤ α →
      (L : ℝ) ^ 2 * α ≤ c → 2 * ((L : ℝ) ^ 2 * α) ≤ K.a₁v → 0 ≤ h → h ≤ c →
      ∀ {aStar b t : ℝ} {c₁ cFull c₀ U₀ Uₙ : GField G C.size} {V₁ V₀ : Data G C.toScales}
        {V : GField G (C.cellNum n)} {box free : Config N C.size},
      h𝒳.IsWilsonTailAt hL 𝔫.toBoundaryParams X aStar b t F c₁ cFull c₀ U₀ Uₙ V₁ V₀ V
        (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 F.toConfig f H₁ H₂ H₃)
        (h𝒳.fullConfig hL 𝔫 X 𝒵 F.toConfig) box free →
      0 ≤ aStar → 2 * aStar ≤ K.a₁v → (L : ℝ) ^ 2 * (K.B₃ * (2 * aStar)) ≤ c →
      ∀ {a : ℝ}, (L : ℝ) ^ 2 * α ≤ a → aStar ≤ a →
      ∃ V₃ V₂ : Data G C.toScales,
        h𝒳.IsRealBodyChain K hr hG 𝔫.toBoundaryParams hL X a (K₁ * h) F cFull F₃ F₂ V₃ V₂ V₁ := by
  obtain ⟨d₁, hd₁, Hlink⟩ := exists_isRegularMinimiser_linkData (N := N) hr hG L
  obtain ⟨d₂, hd₂, Heq⟩ :=
    DomainSeq.IsRegularCentre.exists_eq_averages_of_centredMinimiser_eq (N := N) hr hG L
  obtain ⟨d₃, K₁, hd₃, hK₁, Hout⟩ := DomainSeq.exists_bondDeviation_linkData_le (N := N) hr hG L
  obtain ⟨d₄, hd₄, Havg⟩ := DomainSeq.exists_complexAverages_eq_averages_of_mem_Ω (N := N) hr L
  obtain ⟨d₅, hd₅, Hfull⟩ :=
    AreSmallOld.IsWilsonTailAt.exists_isRegularMinimiser_fullConfig_of_plaqDev_le hr L
  refine ⟨min (min d₁ d₂) (min d₃ (min d₄ d₅)), K₁, by positivity, hK₁, ?_⟩
  intro K C 𝔫 eMc hS hMc n ℓ P 𝒳 h𝒳 hL X R s 𝒵 f hZ F F₃ F₂ H₁ H₂ H₃ α h hl hfm hα hαc hαa hh
    hhc aStar b t c₁ cFull c₀ U₀ Uₙ V₁ V₀ V box free hW haStar₀ haStar hac a hαa' haa
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨hS.cubeTest_eq, hMc⟩
  have hK := hS.isMinimalOrbit
  have ha₀v : 𝔫.cubeTest.a₀v = K.a₀v := h𝔟.a₀v_eq
  have ha₁v : 𝔫.cubeTest.a₁v = K.a₁v := h𝔟.a₁v_eq
  rw [← ha₁v] at hαa haStar
  have hX := hW.mem
  have hsm := hZ.small
  have hs₁ := hsm.a₀v_le
  have hs₂ : 𝒵.chain.radius ≤ _ := hsm.radius_le
  have hs₃ : 𝒵.chain.bound * 𝒵.chain.radius ≤ _ := hsm.bound_mul_radius_le
  simp only [le_min_iff] at hs₁ hs₂ hs₃ hαc hhc hac
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hα₃ : α ≤ d₃ := (le_mul_of_one_le_left hα hL₁).trans hαc.2.1
  have hmT : 2 ≤ C.mT := by
    have := 𝔫.toBoundaryParams.eMc_add_two_le
    have := C.eM_le_mT
    omega
  -- the hypotheses of `thm:minimiser` on the domains of the links
  have E₃ := h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 3))
  have E₂ := h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))
  have E₁ := h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 1))
  have E₀ := h𝔟.minimiserHyp_labelSeqOn hK (ℓ := ℓ)
    (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi
      (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0)))
  -- the sets `𝖻_X^{∼k} ∖ X^{∼-2}` lie in the last domains
  have hT (k : ℕ) : (C.cells n ℓ.ord_le).IsUnion (ℓ.bodyDomain X k \ ℓ.componentInterior X 2) :=
    isUnion_cells_bodyDomain.sdiff (isUnion_cells_componentInterior X 2)
  have hWnew {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ 3) : ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆
      ℓ.bodyDomain X l ∩ ℓ.chainNewSupport 𝒳 := sdiff_subset.trans (subset_inter
    (bodyDomain_mono hkl) (h𝒳.bodyDomain_subset_chainNewSupport hX (hkl.trans hl)))
  have hWout {k : ℕ} (hk : k ≤ 1) :=
    h𝒳.bodyDomain_sdiff_subset_secondSupport hX hk (by norm_num : 1 ≤ 3)
  have hΩ₃ := (h𝒳.isBodySeq_newSeqOn hX 𝔫.toBoundaryParams hL (k := 3)
    le_rfl).bodyDomain_sdiff_subset_Ω hL
  have hΩ₂ := (h𝒳.isBodySeq_newSeqOn hX 𝔫.toBoundaryParams hL (k := 2)
    (by norm_num)).bodyDomain_sdiff_subset_Ω hL
  have hΩ₁ := (h𝒳.isBodySeq_outerSeqOn hX 𝔫.toBoundaryParams hL (k := 1)
    (by norm_num)).bodyDomain_sdiff_subset_Ω hL
  have hnew := hΩ₃.trans (DomainSeq.localisedSeq_Ω_subset (D := h𝒳.chainNewSeq hL) n)
  have hcut := ((h𝒳.isBodySeq_outerSeqOn hX 𝔫.toBoundaryParams hL (k := 2)
    (by norm_num)).bodyDomain_sdiff_subset_Ω hL).trans (DomainSeq.localisedSeq_Ω_subset n)
  have hempty₃ : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 3)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  have hempty₂ : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  have hempty₁ : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  have hempty₀ : (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  have hcut' : outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (n + 1) = ∅ :=
    AreSmallOld.chainOuterSeq_Ω_succ _ _
  -- the averages of the pair are the holomorphic ones
  have havg (i) (hi : i ≤ C.k) (b)
      (hb : b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 3)).layerBonds i hi)
      (hbY : C.bondCells hi b ⊆ ℓ.bodyDomain X 2) :
      C.complexAverages F.toConfig i b.1 b.2 = Data.averages 𝔫.cubeTest.hr F i b.1 b.2 :=
    Havg rfl E₃.two_mul_L_le (DomainSeq.localisedSeq_Ω_subset) h𝒳.chainNewSeq_Ω_succ hα
      (by rw [mul_comm]; exact hαc.2.2.1) (fun i hi ↦ hl.plaqDev_le i (hi.trans ℓ.ord_le))
        i hi b hb hbY
  have htop (b) (hb : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 2 \ ℓ.componentInterior X 2)) :
      C.complexAverages F.toConfig n b.1 b.2 = Data.averages 𝔫.cubeTest.hr F n b.1 b.2 := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    exact havg n ℓ.ord_le b (DomainSeq.mem_layerBonds_of_mem_bondsWithin_Ω hempty₃
      (Scales.bondsWithin_mono hΩ₃ hb)) ((C.bondCells_subset ℓ.ord_le (hT 2) h₁ h₂).trans
        sdiff_subset)
  -- the outer bonds lie off `X^{∼1}`
  have hT' (k : ℕ) : (C.cells n ℓ.ord_le).IsUnion (ℓ.bodyDomain X k \ ℓ.componentNbhd X 1) :=
    isUnion_cells_bodyDomain.sdiff ((CubeGrid.isUnion_enlargeSites _ 1 _).of_dvd
      ((C.cells_side_dvd_pi ℓ.ord_le).trans (C.pi_side_dvd_r ℓ.ord_le)))
  have hTT (k : ℕ) : ℓ.bodyDomain X k \ ℓ.componentNbhd X 1 ⊆
      ℓ.bodyDomain X k \ ℓ.componentInterior X 2 :=
    sdiff_subset_sdiff subset_rfl
      ((componentInterior_subset X).trans (ℓ.unionSites_subset_componentNbhd X))
  -- the first two links
  obtain ⟨V₃, m₃, t₃, l₃⟩ := Hlink rfl hmT ha₀v E₂.toMinimiserUniquenessHyp E₂.hasCollar hs₁.1.1
    ℓ.ord_le hempty₂ h𝒳.chainNewSeq_Ω_succ hZ.first hZ.bound_nonneg hs₂.1.1 hs₃.1.1 hl.first hα
    hαc.1.1 hαa hnew (hWnew le_rfl (by norm_num)) (Vₙ := Data.averages 𝔫.cubeTest.hr F n)
    fun b hb ↦ (h𝒳.pairBoxData_apply_of_mem_bodyDomain_sdiff hX (by norm_num) hb).trans (htop b hb)
  obtain ⟨V₂, m₂, t₂, l₂⟩ := Hlink rfl hmT ha₀v E₁.toMinimiserUniquenessHyp E₁.hasCollar hs₁.1.1
    ℓ.ord_le hempty₁ hcut' hZ.second hZ.bound_nonneg hs₂.1.1 hs₃.1.1 hl.second hα hαc.1.1 hαa hcut
    (hWout le_rfl) (Vₙ := Data.averages 𝔫.cubeTest.hr F n)
    fun b hb ↦ (h𝒳.pairCutData_apply_of_mem_bodyDomain_sdiff hX (by norm_num) hb).trans
      (htop b (Scales.bondsWithin_mono (sdiff_subset_sdiff (bodyDomain_mono one_le_two) subset_rfl)
        hb))
  -- the data of the third link, by the minimality of `c₁`
  have hreg₁ := (restrict_mem_regularFields_iff c₁ |>.1
    (E₀.minimalOrbit.mem_regularFields_of_isMinimal (by positivity) haStar
      hW.innerData.regular_left hW.body_min)).1
  have l₁ (i) (hi : i ≤ C.k) (b)
      (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi)
      (hbT : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2)) :
      h𝒳.bodyData hL 𝔫 R s X 𝒵 f F.toConfig H₁ H₂ H₃ i b.1 b.2 = V₁ i b.1 b.2 := by
    have hbW := Scales.bondsWithin_mono (subset_inter sdiff_subset
      (((h𝒳 X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3)).trans
        ((ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt)).trans
          ℓ.hasCollar_supportPlus.Ω_one_subset))) hbT
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
    exact (Heq rfl hmT E₀.toMinimiserUniquenessHyp E₀.hasCollar hs₁.1.2 hempty₀ hZ.third
      hZ.bound_nonneg hs₂.1.2 hs₃.1.2 hl.third (hW.body_eq.mono inter_subset_left)
      (mul_nonneg K.B₃_nonneg (by positivity)) hac.1.2 (fun i hi ↦ hreg₁ i (hi.trans ℓ.ord_le))
      i hi b hb hbW).trans (congrArg Subtype.val
        ((E₀.containsLayerBlocks.averages_eqOnLayers_of_restrict_mem hW.body_min.1.2).layer
          i hi b hb h₁ h₂))
  refine ⟨V₃, V₂, ⟨hX, Hfull rfl rfl hW h𝔟 hK hZ.full hl.full
    hα hαc.2.2.2 hl.plaqDev_le haStar haa, m₃.mono hαa', m₂.mono hαa', t₃, t₂,
    fun i hi hin b hb hbT ↦ ?_, fun i hi hin b hb hbT ↦ ?_, fun i hi hin b hb hbT ↦ ?_⟩⟩
  · -- the first link starts from the pair
    exact Hout rfl hmT ℓ.ord_le h𝒳.chainNewSeq_Ω_succ (hT' 2) ((hTT 2).trans hnew) hα hα₃
      (fun p hp ↦ hl.plaqDev_le n ℓ.ord_le p
        (plaquettesIn_mono (subset_inter sdiff_subset ((hTT 2).trans hnew)) hp))
      (fun _ _ ↦ rfl) hh hhc.2.1 (fun b hb ↦ ⟨hl.form₃_mem b hb, hfm.form₃ b hb⟩) hin
      ((h𝒳.isBodySeq_newSeqOn hX 𝔫.toBoundaryParams hL (by norm_num)).mem_bondsWithin_sdiff hL hin
        hb hbT) (l₃ i hi hin b hb hbT)
  · -- the second link starts from the first configuration
    exact Hout rfl hmT ℓ.ord_le hcut' (hT' 1) ((hTT 1).trans hcut) hα hα₃
      (fun p hp ↦ hl.first.plaqDev_le n ℓ.ord_le p (plaquettesIn_mono
        ((hTT 1).trans (subset_inter (hWnew one_le_two (by norm_num)) hΩ₂)) hp))
      (hl.first.eq.mono ((hTT 1).trans (hWnew one_le_two (by norm_num)))) hh hhc.2.1
      (fun b hb ↦ ⟨hl.form₂_mem b hb, hfm.form₂ b hb⟩) hin
      ((h𝒳.isBodySeq_outerSeqOn hX 𝔫.toBoundaryParams hL (by norm_num)).mem_bondsWithin_sdiff hL hin
        hb hbT) (l₂ i hi hin b hb hbT)
  · -- the third link starts from the second configuration
    exact Hout rfl hmT ℓ.ord_le (ℓ.Ω_of_lt _ n.lt_succ_self) (hT' 0)
      ((hTT 0).trans ((h𝒳 X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3))) hα hα₃
      (fun p hp ↦ hl.second.plaqDev_le n ℓ.ord_le p (plaquettesIn_mono
        ((hTT 0).trans (subset_inter (hWout (Nat.zero_le 1)) hΩ₁)) hp))
      (hl.second.eq.mono ((hTT 0).trans (hWout (Nat.zero_le 1)))) hh hhc.2.1
      (fun b hb ↦ ⟨hl.form₁_mem b hb, hfm.form₁ b hb⟩) hin
      (((h𝒳 X hX).isBodySeq_labelSeqOn 𝔫.toBoundaryParams (Nat.zero_le 3)).mem_bondsWithin_sdiff hL
        hin hb hbT) (l₁ i hi b hb hbT)

/-- **The terms of the cubes outside the inner part of a component, at a real pair** (Core,
`prop:lumped-real`, the bound of `ω'_T` in its proof): the theorem
`exists_norm_wilsonBodyOuter_le_of_isRealBodyChain` for the chain of the body at a real pair, with
`exists_isRealBodyChain` in the place of its hypothesis on the links, so that

`b_out = K_o (K₁ h + a e^{-δ₂MR_n/8})`

for forms with `a_n‖𝐇_i‖ ≤ h` off `X^{∼1}` and links with the constant `α`, `L²α ≤ a`.

The order of the constants: the number `c` of the polydiscs and `K₁`, which depend on `G`, `r_G` and
`L` only, so that the numbers `K` of `thm:minimiser` can be chosen with `a^v_0 ≤ c`; then `C_s`,
`c_s`, from `K`; then, for the numbers `Q` and `c_A` of the comparisons, `A`, `K_o` and the
threshold `c₀` of `a` and `K₁h`.  The cube system, the label and the fields come after them. -/
theorem MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_areBodyLinksReal {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ K : MinimiserConstants G r L,
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧
    ∀ (Q : LocalisedBackgroundConstants) {cA : ℝ}, 0 < cA →
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Ko : ℝ, 1 ≤ Ko ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.TwoMinimisersComparison hr hG eMc Kd Q → K.TwoAveragesComparison hr hG eMc Kd Q cA →
    ∀ {n : ℕ} {aStar a α h : ℝ}
      (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs aStar
        (Ko * (K₁ * h + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8))))),
      K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs a 0 → a ≤ c₀ → aStar ≤ a →
      0 ≤ α → (L : ℝ) ^ 2 * α ≤ a → 0 ≤ h → K₁ * h ≤ c₀ →
    ∀ {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {g : ℕ → ℝ} {β : ℝ} {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → |(g (n - 1) ^ 2)⁻¹ - (g n ^ 2)⁻¹| ≤ β →
    ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {s : ℝ} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G},
      h𝒳.AreBodyCentresRegular hnum.le_L 𝔫 X 𝒵 f c →
    ∀ {F F₃ F₂ : GField G C.size} {H₁ H₂ H₃ : Form1 N C.size},
      h𝒳.AreBodyLinksReal hnum.le_L 𝔫 R s X 𝒵 f H₁ H₂ H₃ F F₃ F₂ α →
      ℓ.AreBodyFormsSmall X H₁ H₂ H₃ h →
    ∀ {b t t₁ : ℝ} {c₁ cFull c₀ U₀ Uₙ : GField G C.size} {V₁ V₀ : Data G C.toScales}
      {V : GField G (C.cellNum n)} {box free : Config N C.size},
      h𝒳.IsWilsonTailAt hnum.le_L 𝔫.toBoundaryParams X aStar b t F c₁ cFull c₀ U₀ Uₙ V₁ V₀ V
        (h𝒳.bodyConfig hnum.le_L 𝔫 R s X 𝒵 F.toConfig f H₁ H₂ H₃)
        (h𝒳.fullConfig hnum.le_L 𝔫 X 𝒵 F.toConfig) box free →
    ∀ {Y : Finset (Site C.size)}, (C.pi n ℓ.ord_le).enlargeSites 1 Y ⊆ ℓ.bodyDomain X 0 →
      Disjoint Y ((C.pi n ℓ.ord_le).unionSites X) →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ},
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ Y ∧ w p ∈ Set.Icc (0 : ℝ) 1 ∧
        (plaqDev c₁ p : ℝ) ≤ t₁ * (C.spacing 0 / C.spacing n) ^ 2) →
      ‖-plaquetteAction (fun p ↦ invCouplingSq g φ n p.1 * w p)
            (h𝒳.bodyConfig hnum.le_L 𝔫 R s X 𝒵 F.toConfig f H₁ H₂ H₃) +
          ((g n ^ 2)⁻¹ : ℝ) * plaquetteAction w (h𝒳.fullConfig hnum.le_L 𝔫 X 𝒵 F.toConfig)‖ ≤
        A * ((g n ^ 2)⁻¹ * (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) *
          (aStar ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
            aStar * (Ko * (K₁ * h + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)))))) +
        3 * β * (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) * t₁ ^ 2 := by
  obtain ⟨c, K₁, hc, hK₁, Hchain⟩ := MinimiserConstants.exists_isRealBodyChain (N := N) hr hG L
  refine ⟨c, hc, K₁, hK₁, fun K ↦ ?_⟩
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := K.exists_norm_wilsonBodyOuter_le_of_isRealBodyChain hr hG
  refine ⟨Cs, hCs, cs, hcs, fun Q cA hcA ↦ ?_⟩
  obtain ⟨A, hA, Ko, hKo, d, hd, H⟩ := H Q hcA
  have hB₃ := K.B₃_nonneg
  refine ⟨A, hA, Ko, hKo, min d (min c (c / (2 * (L : ℝ) ^ 2 * K.B₃ + 1))), by positivity, ?_⟩
  intro C 𝔫 eMc Kd hS hMc hmin hav n aStar a α h hnum hnum₂ hac haa hα hαa hh hhc ℓ P 𝒳 h𝒳 g β φ
    hsep hφ hβ X R s 𝒵 f hZ F F₃ F₂ H₁ H₂ H₃ hl hfm b t t₁ c₁ cFull c₀ U₀ Uₙ V₁ V₀ V box free hW Y
    hY hYX w hw
  simp only [le_min_iff] at hac hhc
  have haStar := (le_div_iff₀ (by positivity)).1 (haa.trans hac.2.2)
  have ha := hnum₂.two_mul_le_a₁v
  obtain ⟨V₃, V₂, hchain⟩ := Hchain hS hMc hZ hl hfm hα (hαa.trans hac.2.1) (by linarith) hh
    ((le_mul_of_one_le_left hh hK₁).trans hhc.2.1) hW hnum.aStar_nonneg hnum.two_mul_le_a₁v
    (by linarith [hnum.aStar_nonneg]) hαa haa
  exact H 𝔫 hS hMc hmin hav hnum hnum₂ hac.1 (by positivity) hhc.1 h𝒳 hsep hφ hβ hW hchain hY hYX hw

end CoreLean.WilsonLoop
