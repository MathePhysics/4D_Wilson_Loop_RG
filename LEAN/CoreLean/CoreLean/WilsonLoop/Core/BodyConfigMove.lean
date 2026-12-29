module

public import CoreLean.WilsonLoop.Core.BodyConfigRows
public import CoreLean.WilsonLoop.Core.CentreComparison
public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.MinimiserComparisonDefs

/-!
# The third configuration of the body at a pair — `lem:wilson-configurations`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:wilson-configurations`: the
configuration `c₁[P; f; s]` of the Wilson part of a component `X` at a pair, on the domain `𝖻_X`,
against the configuration of its regular data.

The outer bonds of the localisation to `𝖻_X` carry the averages of the gauged move `𝒢(𝐇₁; c₂)`.  Of
these only the bound `C_dε_⋆` is known, which belongs to the statement that `c₁` is defined.  So
`c₁` is a move on its whole domain, of the size `C(b₀ + C_dε_⋆e^{-δMR_n/16})` at the sites within
`(7/4)MR_na_n` of `X`, and of the size `C C_dε_⋆` at the others.
Nothing is assumed on `c₂`, `c₃` and the forms but that `c₁` is defined.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.bodyCentre`, `.bodyData`: the centre and the data of `c₁`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsBodyConfigDefined`: `c₁` is defined.

## Main statements

* `CoreLean.WilsonLoop.BoundaryParams.IsOfMinimiser.exists_support_labelSeqOn_supportPlus`: the
  support `𝖻_X ∩ W⁺` of `c₁`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isSmoothLayerMove_bodyConfig`: the move.

## References

* Core, `lem:wilson-configurations`, `def:wilson-part`, `def:chain-pair`(ii), (v),
  `prop:comparison`(ii), `eq:summation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The support `Y ∩ W⁺` of the sequence of the label localised to a domain `Y`** (Core,
`def:chain-pair`(v), `def:support`), in the numbers of `thm:minimiser`: the part in `Y` of the
support `W⁺` of the label (`BoundaryParams.IsOfMinimiser.minimiserHyp_labelSeqOn`). -/
theorem BoundaryParams.IsOfMinimiser.exists_support_labelSeqOn_supportPlus {C : CubeSystem}
    {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K) {n : ℕ}
    (ℓ : Label C n) {Y : Finset (Site C.size)} {hg : 𝔟.eMc + 1 ≤ C.mT + C.k}
    (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y) :
    ∃ W : (ℓ.labelSeqOn 𝔟 Y).Support K.eM₁ h.eM₁_le K.R₂, W.sites = Y ∩ ℓ.supportPlus := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_supportPlus ℓ
  exact ⟨W.localisedInter hY (h.eM₁_le_eMc.trans (Nat.le_succ _)) (h.M₁_eq.symm ▸ K.M₁_pos)
    h.R₂_mul_M₁_le, congrArg (Y ∩ ·) hW⟩

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size)

omit [NeZero N] in
variable (𝒳) in
/-- **The centre of `c₁`** (Core, `def:wilson-part`, `def:chain-pair`(v)): that of the third link on
`𝖻_X`, at the fields `f` of the component. -/
def bodyCentre : MinimiserCentre G C.toScales :=
  ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams (ℓ.bodyDomain X 0) (𝒵.chainAt (f X))

/-- **The data of `c₁` at a configuration `𝐔`** (Core, `def:wilson-part`, `def:chain-pair`(v)):
`𝖵^{(0)}[𝐔]` on the inner bonds and the averages of `𝒢(𝐇₁; c₂)` on the outer ones. -/
def bodyData : ComplexData N C.toScales :=
  ℓ.toDomainSeq.linkData ((𝒵.chainAt (f X)).pairLabelData P.toOperationParams 𝒳
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) (ℓ.bodyDomain X 0)) H₁
    (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2)
      (𝒵.chainAt (f X)) (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃))

/-- `c₁` is the minimiser about its centre at its data. -/
theorem bodyConfig_eq_centredMinimiser : h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃ =
    (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).centredMinimiser 𝔫.cubeTest.hG
      (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (bodyCentre 𝒳 𝔫 X 𝒵 f)
        (h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃) :=
  rfl

/-- **`c₁` is defined at `𝐔` and the forms** (Core, `def:chain-pair`(ii), the last sentence): the
functions which enter it are defined at their arguments.  At the pairs of the sets `𝔈_n` the Core
has this from `prop:membership-operation` (`lem:component-hypotheses`(i)). -/
def IsBodyConfigDefined : Prop :=
  (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).IsCentredMinimiserDefined 𝔫.cubeTest.hG
    (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) 𝔫.cubeTest.a₀v (bodyCentre 𝒳 𝔫 X 𝒵 f)
      (h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃)

end Label.AreSmallOld

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **The configuration `c₁` at a pair is a move of its centre** (Core,
`lem:wilson-configurations`): there are `δ > 0`, `C ≥ 0`, `ϱ` and `c₀ > 0`, depending on the numbers
of `thm:minimiser` and `thm:background-field` only, with the following property for `M_c ≥ ϱ`.  Let
the data of the centre of `c₁` be regular with a constant `ε_⋆ ≤ c₀`, and let `c₁` be defined at `𝐔`
and the forms.  Let the data of the label in `X` at `𝐔`, and the averages of `𝐔` on the bonds of the
layers of the new sequence in `𝖻_X`, be moves of those of the centre of the size `β < log 2`, and
let `C_dε_⋆e^{-δMR_n/16} ≤ β`.  Then `c₁` is a smooth move of the field of the centre on its domain,
in the units of the layers of the size `Cβ` at the sites within `(7/4)MR_na_n` of `X`, and of the
size `C C_dε_⋆` at the others.

The size does not depend on `𝐇₁`, `𝐇₂`, `𝐇₃`, and nothing is assumed on `c₂` and `c₃`. -/
theorem HasSupportMovedMinimiser.exists_isSmoothLayerMove_bodyConfig [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ Cb ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ Cb ∧ 0 < c₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {εs : ℝ}, 0 ≤ εs → εs ≤ c₀ →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (Label.AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f).data εs →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd εs
          (Label.AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f).data (Label.AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f) →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {U : Config N C.size}
        {H₁ H₂ H₃ : Form1 N C.size}, h𝒳.IsBodyConfigDefined hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ →
      ∀ {β : ℝ}, 0 ≤ β → β < Real.log 2 →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
        ((𝒵.chain.labelData X).toComplex i) β
          ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.chainNewSeq hL).layerBonds i hi ∩
        C.bondsWithin i hi (ℓ.bodyDomain X 0))
          ((Data.averages 𝔫.cubeTest.hr 𝒵.chain.base).toComplex i) β (C.complexAverages U i)) →
      Kd.Cd * εs * Real.exp (-(δ * (C.M * C.R n) / 16)) ≤ β →
      ∃ H w, (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).IsSmoothLayerMove G
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) 𝒵.chain.field₁.toConfig
          (fun x ↦ Cb * ℓ.nearSize X β (Kd.Cd * εs) x) H w
          (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃) := by
  obtain ⟨δ, Cb, ϱ, c₀, hδ, hCb, hc₀, H⟩ := hS.exists_isSmoothLayerMove_centre hK
  refine ⟨δ, Cb, ϱ, c₀, hδ, hCb, hc₀, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 X hX 𝒵 f εs hεs hεs₀ hreg hcentre R s U H₁ H₂ H₃ hdef β hβ
    hβ2 hlab havg htail
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  -- the support `𝖻_X ∩ W⁺` of `c₁`
  obtain ⟨W₀, hW₀⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  let W : (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).Support K.eM₁ h𝔟.eM₁_le K.R₂ :=
    W₀.localisedInter
      (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (Label.isUnion_bodyDomain (X := X) (k := 0)))
      (h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)) (h𝔟.M₁_eq.symm ▸ K.M₁_pos) h𝔟.R₂_mul_M₁_le
  have hW : W.sites = ℓ.bodyDomain X 0 ∩ ℓ.supportPlus := congrArg (ℓ.bodyDomain X 0 ∩ ·) hW₀
  have hrad := hcentre.radius_eq
  have hρ₀ : 0 ≤ Kd.Cd * εs := mul_nonneg (zero_le_one.trans Kd.one_le_Cd) hεs
  have hrows (c) := (norm_le_pi_norm _ c).trans (hdef.layerRows_mem.2.trans hrad.le)
  obtain ⟨H', w, h⟩ := H (K.fits_of_le rfl 𝔫.cubeTest.heMc h𝔟.R₂_mul_M₁_le (by norm_num) le_rfl
    (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)))
    (hϱ.trans (by push_cast; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) C.L) 𝔫.cubeTest.eMc]))
    hMc le_rfl W hεs hεs₀ (hW ▸ hreg)
    (by rw [hW, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq]; exact hcentre.restrict_field) hrad
    (by rw [hW, ← h𝔫.a₀v_eq]; exact hdef)
    (β := ℓ.nearSize X β (Kd.Cd * εs))
    (fun x _ ↦ by unfold Label.nearSize; split_ifs <;> assumption) fun x _ ↦ by
      unfold Label.nearSize
      split_ifs with hx
      · exact h𝒳.rowGrowthLE_thirdLink (Z := 𝒵.chainAt (f X))
          (A := h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) hX hβ hβ2 hlab havg hδ.le hrows htail hx
      · exact fun c ↦ (hrows c).trans (le_mul_of_one_le_right hρ₀
          (Real.one_le_exp (mul_nonneg hδ.le (DomainSeq.siteDist_nonneg _ _ _))))
  rw [hW] at h
  exact ⟨H', w, h⟩

end CoreLean.WilsonLoop
