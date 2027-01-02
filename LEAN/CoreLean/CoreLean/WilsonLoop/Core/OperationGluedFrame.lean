module

public import CoreLean.WilsonLoop.Core.ChainCutoffBounds
public import CoreLean.WilsonLoop.Core.GluedPairArgument
public import CoreLean.WilsonLoop.Core.GluedPairFrame
public import CoreLean.WilsonLoop.Core.GluedPairSource
public import CoreLean.WilsonLoop.Core.InnerConfigOfRegular
public import CoreLean.WilsonLoop.Core.OperationBaseCurrent
public import CoreLean.WilsonLoop.Core.OperationFirstArgument
public import CoreLean.WilsonLoop.Core.OperationLayerRatio
public import CoreLean.WilsonLoop.Core.OperationMember
public import CoreLean.WilsonLoop.Core.OperationSecondField
public import CoreLean.WilsonLoop.Core.OperationSizes
public import CoreLean.WilsonLoop.Core.OperationSources
public import CoreLean.WilsonLoop.Core.OuterNearSource
public import CoreLean.WilsonLoop.Core.SecondGaugeBound
public import CoreLean.WilsonLoop.Core.SurfaceMoveOfFrame

/-!
# The frame of the glued pair of an operation

Core, `lem:glued-admissible`, `lem:cut-source-size`: for small couplings the pair which is the second configuration of an operation outside `𝒲₂` and the configuration of the inner problem in `𝒲₂` has a frame in which the third field is defined, and its source decays with the distance from the surface of `𝒲₂`.

## Main statements

* `forSmall_gluedFrame`: **the frame of the glued pair, with the decay of its source**.

## References

* Core, `lem:glued-admissible`, `lem:cut-source-size`, `eq:second-pair-frame`, `lem:second-pair-frame`.
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator Topology CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain Label.AreSmallOld Lattices SeqDom PairConcrete SequenceAverages Blocks Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The second configuration has its values in `G^c`** (Core, `prop:second-configuration`, `lem:minimiser-function`), at every pair at which it is defined, for a small number `ε` of the bases and a large block size `M_c`. -/
theorem OperationSetting.secondConfig_mem_complexified [ConnectedSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n)
    {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G} (hgeo : S.A.IsPieceGeometry) {D : S.t.1.label.ChainDomains} (hst : S.A.IsPieceStage D) (hcent : S.A.IsRealCentre K.nb.Kd K.nb.ε D (S.A.centre.chainOf S.ξ.treated fc)) (hMc : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc)
    (hε : (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) * K.nb.ε ≤ secondLinkRadius B.hr B.hG B.L) (hne : S.A.D.Nonempty) {Cfl Cl e : ℝ} {𝔄 : Form1 N C.size} {A : S.t.1.label.ChainArguments N} {J : LinkArgument N C.toScales} {y₂ : Form1 N C.size} {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : S.A.h𝒳.IsSecondConfig S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport Cfl Cl e 𝔄 A J y₂ k) (μ : Fin 4) (x : Site C.size) :
    S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A μ x ∈ G.complexified := by
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = secondLinkRadius B.hr B.hG B.L := ⟨_, rfl⟩
  rw [← hr₀] at hε
  have hcx : (G.carrier ≤ G.complexified → ∀ {S : Scales}, S.L = B.L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (a₀v : ℝ) (Z : MinimiserCentre G S), 0 ≤ a₀v → a₀v ≤ (DomainSeq.exists_minimiserAt_mem_complexified (G := G) B.hr B.hG B.L).choose → 0 ≤ Z.bound → Z.bound * Z.radius ≤ (DomainSeq.exists_minimiserAt_mem_complexified (G := G) B.hr B.hG B.L).choose → ∀ V : ComplexData N S, D.IsMinimiserAtDefined B.hG W a₀v Z V → ∀ (μ : Fin 4) (x : Site S.size), D.minimiserAt B.hG W Z V μ x ∈ G.complexified) :=
    (DomainSeq.exists_minimiserAt_mem_complexified (G := G) B.hr B.hG B.L).choose_spec.2
  have hr₂ : r₀ ≤ (DomainSeq.exists_minimiserAt_mem_complexified (G := G) B.hr B.hG B.L).choose := hr₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hpst : S.A.IsPieceStage D := hst
  obtain ⟨-, hY₂, -, -, hu₂, -, -⟩ : D.Y₁ = S.A.Y₁ ∧ S.A.Y₁ ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∧ (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y₃ ∧ (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y ∧ IsUnionOfComponents S.ξ.treated D.Y₂ ∧ IsUnionOfComponents S.ξ.treated D.Y₃ ∧ IsUnionOfComponents S.ξ.treated D.Y :=
    hgeo.outerStageDomains (D := D) hpst
  have hY₂₀ : D.Y₂.Nonempty := by
    obtain ⟨d, hd⟩ : ∃ d, d ∈ S.A.D := hne
    obtain ⟨x, hx⟩ : ((C.pi n S.t.1.label.ord_le).unionSites (pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)).Nonempty := CubeGrid.unionSites_nonempty.2 ⟨d, subset_pieceBase hd⟩
    have hx₁ : x ∈ S.A.Y₁ := by
      rw [S.hY₁]
      exact CubeGrid.subset_enlargeSites _ 1 _ hx
    exact CubeGrid.unionSites_nonempty.1 ⟨x, hY₂ hx₁⟩
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have hmT : 2 ≤ C.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
  have hmin : (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).D'.MinimiserHyp S.A.𝔫.cubeTest.hr (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y S.A.𝔫.cubeTest.hG B.Kₘ.a₀v B.Kₘ.a₁v B.Kₘ.B₃ := B.hKₘ.minimiserHyp_secondSetting huse hMc S.A.h𝒳 S.A.hL S.one_le S.lt hY₂₀ hu₂
  have hcen : (S.A.h𝒳.newSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsCentreAt S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃ ∩ (S.t.1.label.linkSupport ∪ S.t.1.label.treatedRegion S.ξ.treated)) S.A.𝔫.cubeTest.a₀v S.A.𝔫.cubeTest.a₁v K.nb.Kd K.nb.ε (S.A.h𝒳.firstLink S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc)).data (S.A.h𝒳.firstLink S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc)) :=
    hcent.centre₃
  have hZr : (S.A.centre.chainOf S.ξ.treated fc).radius = B.Kd.Cd * K.nb.ε := K.hKd ▸ hcen.radius_eq
  have hZb : (S.A.centre.chainOf S.ξ.treated fc).bound = B.Kd.B₆ := K.hKd ▸ hcen.bound_eq
  have hb₀ : 0 ≤ B.Kd.B₆ := by
    have e₁ : K.ν.bound = B.Kd.B₆ := K.hKd ▸ K.hνZ.2.2
    exact e₁ ▸ K.hν.2.2.2.1
  have hZb₀ : 0 ≤ (S.A.centre.chainOf S.ξ.treated fc).bound := hZb ▸ hb₀
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have ha₀v : K.ν.a₀v ≤ r₀ := by rw [K.hν.1, hr₀]; exact B.ha₀''
  have hν₀ : 0 ≤ K.ν.a₀v := by rw [K.hν.1]; exact B.Kₘ.a₀v_pos.le
  have hprod : (S.A.centre.chainOf S.ξ.treated fc).bound * (S.A.centre.chainOf S.ξ.treated fc).radius ≤ r₀ := by
    have e₁ : B.Kd.Cd * K.nb.ε ≤ (|B.Kd.Cd| + 1) * K.nb.ε := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hε₀.le
    have e₂ : 0 ≤ (|B.Kd.Cd| + 1) * K.nb.ε := by positivity
    have e₃ : B.Kd.B₆ * (B.Kd.Cd * K.nb.ε) ≤ |B.Kd.B₆| * ((|B.Kd.Cd| + 1) * K.nb.ε) := (mul_le_mul_of_nonneg_left e₁ hb₀).trans (mul_le_mul_of_nonneg_right (le_abs_self _) e₂)
    rw [hZr, hZb]
    linarith only [e₂, e₃, hε]
  have hWY : (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport) = (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y := by
    change _ = ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂ \ S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2) ∩ S.t.1.label.linkSupport
    ext z
    simp only [Label.chainOuterRegion, mem_inter, mem_sdiff, mem_compl, and_assoc]
  exact hcx G.carrier_le_complexified (S := C.toScales) S.hCL hmT (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).D' hmin.toMinimiserUniquenessHyp.two_mul_L_le ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)) (hWY.symm ▸ hmin.hasCollar) K.ν.a₀v (S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc)) hν₀ (ha₀v.trans hr₂) hZb₀ (hprod.trans hr₂) _
    h.isDefined μ x

/-- **The second configuration of an operation has its values in `G^c`** (Core, `prop:second-configuration`, `lem:minimiser-function`), at the members of the family near a point of the segment, for a small number `ε` of the bases and a large block size `M_c`. -/
theorem OperationFamily.SecondLink.eventually_config₂_mem_complexified [ConnectedSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) (hMc : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc)
    (hε : (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) * K.nb.ε ≤ secondLinkRadius B.hr B.hG B.L) (hne : S.A.D.Nonempty) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ (μ : Fin 4) (x : Site C.size), S.config₂ z μ x ∈ G.complexified := by
  exact (L.near y hy).mono fun z hz ↦ S.toOperationSetting.secondConfig_mem_complexified S.hv.geometry (D := S.D) (S.h𝒟 S.D S.hD).1 (S.hcentre S.D S.hD).1 hMc hε hne hz.1.secondConfig

/-- **The second configuration of an operation has its values in `G^c`** (Core, `prop:second-configuration`, `lem:minimiser-function`), for a small number `ε` of the bases and a large block size `M_c`. -/
theorem OperationFamily.SecondLink.config₂_mem_complexified [ConnectedSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) (hMc : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc)
    (hε : (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) * K.nb.ε ≤ secondLinkRadius B.hr B.hG B.L) (hne : S.A.D.Nonempty) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site C.size) : S.config₂ ((y : ℂ) * Complex.I) μ x ∈ G.complexified :=
  (L.eventually_config₂_mem_complexified hMc hε hne hy).self_of_nhds μ x

/-- **The forms of the current of the base on the domain of the second link** (Core, `lem:first-frame-admissible`(i), `lem:second-pair-frame`(iii)), with numbers of at most `10ρ_{0,n} + τ₀` in the units of the new sequence. The base is given on the bonds of the first link only, and the current is read there. -/
theorem OperationFamily.SecondLink.exists_secondCurrentForms [ConnectedSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) {Cb : ℝ}
    (hA : S.toOperationSetting.IsArgumentFamily Cb S.𝒟 S.Yp (S.v Complex.I).f S.p S.Pz S.Fz) (hmono : ∀ i j, i ≤ j → S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ j) (hsm : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ F₀ : SecondEntryForms N C.size, F₀.IsFormOf G (C.spacing 0 : ℂ) S.centre.base.toConfig S.setting₂.Y (fun b ↦ current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (L.Bf ((y : ℂ) * Complex.I)).config b.1.1 b.1.2) ∧
      F₀.IsOfUnitSizeOn (S.A.h𝒳.chainNewSeq S.A.hL) S.centre.base.toConfig S.setting₂.Y K.ν.βd (10 * S.Φ.ρ.ρ₀ n + S.τ₀) := by
  have hI : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς (L.Bf ((y : ℂ) * Complex.I)) (L.𝔄 ((y : ℂ) * Complex.I)) (S.args ((y : ℂ) * Complex.I)) (L.y₃ ((y : ℂ) * Complex.I)) (L.k₃ ((y : ℂ) * Complex.I)) (L.J ((y : ℂ) * Complex.I)) := (L.near y hy).self_of_nhds.2.1
  have hc : 0 ≤ c := by
    have h₁ : S.Φ.ρ.c = c := by rw [S.hρ]; rfl
    exact h₁ ▸ S.hΦ.valid.c_nonneg
  have hMem : S.toOperationSetting.IsMember .strict Cb S.𝒟 S.Yp (S.v Complex.I).f (S.Pz ((y : ℂ) * Complex.I)) (S.Fz ((y : ℂ) * Complex.I)) := hA.isMember hc hsm hy
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨-, -, hD₂₃, hD₃, -, -, -⟩ : S.D.Y₁ = S.A.Y₁ ∧ S.A.Y₁ ⊆ (C.pi n S.t.1.label.ord_le).unionSites S.D.Y₂ ∧ (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₂) ⊆ (C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃ ∧ (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃) ⊆ (C.pi n S.t.1.label.ord_le).unionSites S.D.Y ∧ IsUnionOfComponents S.ξ.treated S.D.Y₂ ∧ IsUnionOfComponents S.ξ.treated S.D.Y₃ ∧ IsUnionOfComponents S.ξ.treated S.D.Y :=
    S.hv.geometry.outerStageDomains (D := S.D) hpst
  rw [(S.h𝒟 S.D S.hD).2] at hD₃
  obtain ⟨W, hW⟩ : ∃ W : Config N C.size, W = (L.Bf ((y : ℂ) * Complex.I)).config := ⟨_, rfl⟩
  obtain ⟨A, hAf⟩ : ∃ A : Form1 N C.size, A = (L.Bf ((y : ℂ) * Complex.I)).form := ⟨_, rfl⟩
  have hB : IsBaseRep (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)) S.A.𝔫.cubeTest.hG K.ν.βd S.τ₀ ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X S.centre.base).extend 1).toConfig A W := by rw [hW, hAf]; exact hI.isBaseRep
  have hform : A = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (S.Pz ((y : ℂ) * Complex.I)).X) (S.Fz ((y : ℂ) * Complex.I)).base) := by
    rw [(hA.fixed ((y : ℂ) * Complex.I)).2.2.1, hAf, ← hI.form_eq]
    exact L.form_eq y hy
  -- the base on all bonds
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Config N C.size, W₀ = expMul (C.spacing 0 : ℂ) A S.centre.base.toConfig := ⟨_, rfl⟩
  have hU : EqOnBondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X S.centre.base).extend 1).toConfig S.centre.base.toConfig := SupportField.eqOnBondsIn_toConfig_extend_restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X S.centre.base 1
  have hWW : EqOnBondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X W₀ W := fun b hb ↦ by
    rw [hB.eq b hb, hW₀, expMul, expMul, hU b hb]
  have hnb (x : Site C.size) (hx : x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).Y) : siteNbhd ({x} : Finset (Site C.size)) 1 ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X := fun z hz ↦ by
    obtain ⟨v, hv, hzv⟩ : ∃ v ∈ ({x} : Finset (Site C.size)), dinf z v ≤ 1 := mem_siteNbhd.1 hz
    rw [mem_singleton.1 hv] at hzv
    exact (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).unitCube_subset x hx (DomainSeq.mem_unitCube_of_dinf_le_succ (hzv.trans (Nat.le_add_left 1 _)))
  have hB₀ : IsBaseRep (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)) B.hG K.ν.βd S.τ₀ ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).X S.centre.base).extend 1).toConfig A W₀ :=
    { hB with
      eq := fun b hb ↦ (hWW b hb).trans (hB.eq b hb)
      current_le := fun x hx ↦ by
        have h₁ : (fun μ ↦ current (C.toScales.spacing 0 : ℂ) B.hG W₀ μ x) = fun μ ↦ current (C.toScales.spacing 0 : ℂ) B.hG W μ x := funext fun μ ↦
          current_congr_of_eqOnBondsIn (C.toScales.spacing 0 : ℂ) B.hG hWW (b := (μ, x)) (innerBondsIn_mono (hnb x hx) (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ))
        rw [h₁]
        exact hB.current_le x hx }
  obtain ⟨F₀, hF₀, hs₀⟩ : ∃ F₀ : SecondEntryForms N C.size, F₀.IsFormOf G (C.spacing 0 : ℂ) S.centre.base.toConfig S.setting₂.Y (fun b ↦ current (C.spacing 0 : ℂ) B.hG W₀ b.1.1 b.1.2) ∧
      F₀.IsOfUnitSizeOn (S.A.h𝒳.chainNewSeq S.A.hL) S.centre.base.toConfig S.setting₂.Y K.ν.βd (10 * S.Φ.ρ.ρ₀ n + S.τ₀) :=
    hMem.exists_baseCurrentForms_of_subset (fun i hi ↦ hmono i n hi) (D := S.D) hD₃ (W₀ := W₀) (form₀ := A) hform hW₀ (τ₀ := S.τ₀) hI.base_nonneg hB₀ (Y₀ := S.setting₂.Y) (secondSetting_Y_subset_firstSetting_Y hD₂₃)
  refine ⟨F₀, SecondEntryForms.IsFormOf.congr_interior (fun b hb ↦ ?_) hF₀, hs₀⟩
  rw [← hW]
  exact current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) B.hG hWW (b := b.1) (innerBondsIn_mono ((secondSetting_Y_subset_firstSetting_Y hD₂₃).trans (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃)).Y_subset_X) hb)

/-- **The frame of the glued pair of an operation, with the decay of its source** (Core, `lem:glued-admissible`, `lem:cut-source-size`): let the data `D_h` of the field of the chain be regular with the constant `a_⋆` in every treated component, let `v₀` and `A₀` be the gauges and the forms of the boxes, and let the pairs be those of an argument. For small couplings the glued pair has a frame with the transformation `k₂ṽ⁻¹` and with values in `G^c`, which is bounded on `Y₂`, and its configuration is off the boxes a small move `e^{ia₀A'}` of the base and near the surface of `𝒲₂` a move `e^{ia₀A}` of the trivial configuration, with `a_h‖A‖ ≤ r_s` for a given `r_s > 0`; the third field is defined in it for all parameters of the polydisc, also for the smaller local domains; and its source decays with the distance from the surface of `𝒲₂`, with a number of at most `D(a_⋆ + ε_n + ρ_{0,n})`. -/
theorem forSmall_gluedFrame [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) {rs : ℝ} (hrs : 0 < rs) :
    ∃ (w₀ : ℕ) (D : OperationConstants G B → ℝ), (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ K.AreWalkNumbers w₀ → S.A.E.label.ReadsCurrent → ∀ L : S.SecondLink,
      (∀ X ∈ S.ξ.treated, S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField) →
      (∃ tΛ : ℝ, S.ℓ.IsSecondBoxes (S.op n) S.ξ.treated S.D.Y₂ ((1 + K.ν.βd) / 2) tΛ S.centre.base.toConfig L.h₀ L.v₀ L.A₀) →
      (∃ Cb : ℝ, S.toOperationSetting.IsArgumentFamily Cb S.𝒟 S.Yp (S.v Complex.I).f S.p S.Pz S.Fz) → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      let U₂ : Config N C.size := (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig
      let c₂ : Config N C.size := S.config₂ ((y : ℂ) * Complex.I)
      ∃ F : PairFrame N C.size, F.gauge = S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams S.D.Y₂ L.v₀ (L.k₂ ((y : ℂ) * Complex.I)) ∧ F.pairConfig = S.ℓ.cutPairConfig S.ops S.ξ.treated c₂ U₂ ∧
        (∀ μ x, F.pairEntry (C.spacing 0 : ℂ) μ x = S.ℓ.cutPairEntry S.ops S.ξ.treated S.A.𝔫.cubeTest.hG (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2)) c₂ U₂ (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG c₂) μ x) ∧
        (∀ μ x, F.config μ x ∈ G.complexified) ∧ F.IsBoundedOn G ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₂) ∧ (∀ x ∈ S.setting₂.Y, ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖Ad (F.gauge x) X‖ ≤ 16 * ‖X‖) ∧
        (∃ A' : Form1 N C.size, ∀ x ∈ S.setting₂.Y, (∀ μ, x + unit C.size μ ∈ S.setting₂.Y) → (∀ X ∈ S.ξ.treated, x ∉ S.ℓ.treatedBox (S.op n).toOperationParams X ∧ ∀ μ, x + unit C.size μ ∉ S.ℓ.treatedBox (S.op n).toOperationParams X) →
          (∀ μ, F.config μ x = expMul (C.spacing 0 : ℂ) A' S.centre.base.toConfig μ x ∧ S.setting₂.D.spacingAt x * ‖A' μ x‖ ≤ 1) ∧ ∀ i, S.setting₂.D.spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) S.centre.base.toConfig A' i x‖ ≤ 1) ∧
        (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (S.ℓ.surfaceSites S.ops S.ξ.treated S.D.Y₂ S.A.𝔫.toBoundaryParams.eMc \ S.ℓ.chainNbhd S.ops S.ξ.treated 2), F.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing ((S.op n).oldOrder n) * ‖A b.1 b.2‖ ≤ rs) ∧
        ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
          (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (Cubes.shrink 1 S.D.Y₂) ∧
          (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).DecaysFrom (S.ℓ.cutSourceNbhd S.ops S.ξ.treated) (F.config.cast (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).size_eq_N0) S.A.E.label.β (S.A.E.label.θ / 2) (D K * (S.aStar + a.ε n + S.Φ.ρ.ρ₀ n))
            ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).cubeForce S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))) := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hLr : (0 : ℝ) < B.L := Nat.cast_pos.2 hL₀
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  obtain ⟨Kθ, hKθ, hcut⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (eMc : ℕ) (m : ℝ) (x z : Site C.size), |ℓ.chainCutoff P 𝒳 eMc m x - ℓ.chainCutoff P 𝒳 eMc m z| ≤ (Blocks.d1 x z : ℝ) * (K / ((C.L : ℝ) ^ eMc * (C.L : ℝ) ^ P.oldOrder n)) := Label.exists_abs_chainCutoff_sub_le
  obtain ⟨Cu, hCu, hinner⟩ : ∃ Cu : ℝ, 0 ≤ Cu ∧ ForSmallOperations B fun {_ _ _ _ _ _ _ n} S ↦ (∀ X ∈ S.ξ.treated, S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField) → S.A.h𝒳.IsInnerRegular S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField (Cu * S.aStar) ∧ S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig := forSmall_innerConfig B
  obtain ⟨C₃₉, r₁, hC₃₉, hr₁, hdec⟩ : ∃ C₃₉ r₁ : ℝ, 0 ≤ C₃₉ ∧ 0 < r₁ ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} (_ : C.L = B.L) {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} (_ : 1 ≤ 𝔟.eMc)
      (_ : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) {κ : ℝ} {E : ChainFamilies h𝒳 hL 𝔟 κ} (_ : E.label.ReadsCurrent) (_ : E.label.ΩD = ℓ.supportDomain) (_ : 1 ≤ E.label.RW) (_ : (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L ≤ C.L ^ C.eM) (_ : E.label.β ≤ 1)
      {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size} (_ : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label (ℓ.labelFieldCentre 𝒳 Y₂) s F (Cubes.shrink 1 Y₂)) (_ : F.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂))
      {θ θ₁ : Site C.size → ℝ} {V : Config N C.size} {A J₂ : Form1 N C.size} {F₂ : SecondEntryForms N C.size} {α r γ : ℝ} (_ : 0 ≤ α) (_ : 0 ≤ r) (_ : 0 ≤ γ) (_ : r ≤ r₁) (_ : h𝒳.IsCutSourceData 𝔟 hL Y₂ θ θ₁ V A J₂ F₂ E.label.β α r γ)
      (_ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)) F.config (expMul (C.spacing 0 : ℂ) A V))
      (_ : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport), F.pairEntry (C.spacing 0 : ℂ) b.1 b.2 = Ad (F.gauge b.2) ((θ b.2 : ℂ) • current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) b.1 b.2 + (1 - θ b.2 : ℂ) • J₂ b.1 b.2)),
      (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).DecaysFrom (ℓ.cutSourceNbhd P 𝒳) (F.config.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0) E.label.β (E.label.θ / 2) (E.label.sourceConst * Real.exp (16 * κ) * (9 * (C₃₉ * (α + r + γ))))
      ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).cubeForce E.label (ℓ.labelFieldCentre 𝒳 Y₂) s F (h𝒳.pairSource 𝔟 hL θ θ₁ F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))) :=
    exists_decaysFrom_pairSource G (L := B.L) ((by norm_num : 3 ≤ 28).trans B.hL)
  have HS (K : OperationConstants G B) : ∃ c > (0 : ℝ), ∀ t α γ₀ : ℝ, t ≤ c → α ≤ c → γ₀ ≤ c → A₀.IsSmall B.L (200 * B.L) K.Wc.w (min K.Wc.cE (1 / 256)) (K.γw / 16) t α γ₀ :=
    A₀.exists_isSmall hL₀ (200 * B.L) K.Wc.w (lt_min K.Wc.cE_pos (by norm_num)) (div_pos K.hγw (by norm_num : (0 : ℝ) < 16))
  choose c₂ hc₂ H₂ using HS
  -- the factors of the numbers, for the sum `a_⋆ + ε_n + ρ_{0,n}`
  obtain ⟨s, hs⟩ : ∃ s : OperationConstants G B → ℝ, ∀ K, s K = K.sourceFactor * K.cb + K.boxFactor := ⟨_, fun _ ↦ rfl⟩
  have hs₀ (K : OperationConstants G B) : 0 ≤ s K := by
    rw [hs]
    exact add_nonneg (mul_pos K.sourceFactor_pos K.hcb).le K.boxFactor_nonneg
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : OperationConstants G B → ℝ, ∀ K, e₂ K = 2 * (K.m.C₄₀ * (s K + K.Cς)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ e₃ : OperationConstants G B → ℝ, ∀ K, e₃ K = K.m.C₄₀ * (2 * K.Cς) + Cu := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e₄, he₄⟩ : ∃ e₄ : OperationConstants G B → ℝ, ∀ K, e₄ K = K.m.C₄₀ * (2 * K.Cς + s K) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e₅, he₅⟩ : ∃ e₅ : OperationConstants G B → ℝ, ∀ K, e₅ K = K.m.C₄₀ * (10 + K.Cς + s K) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e₆, he₆⟩ : ∃ e₆ : OperationConstants G B → ℝ, ∀ K, e₆ K = 9 * (1029 * N * e₂ K + (B.L : ℝ) ^ 3 * Cu + e₅ K) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e₇, he₇⟩ : ∃ e₇ : OperationConstants G B → ℝ, ∀ K, e₇ K = K.m.Cl * (K.cb + K.m.C₂₈ * K.Cς + K.Cς) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e₈, he₈⟩ : ∃ e₈ : OperationConstants G B → ℝ, ∀ K, e₈ K = K.m.C₂₈ * K.Cς := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e₉, he₉⟩ : ∃ e₉ : OperationConstants G B → ℝ, ∀ K, e₉ K = 2 * K.Cς + K.m.C₄₀ * s K := ⟨_, fun _ ↦ rfl⟩
  have h₂₀ (K : OperationConstants G B) : 0 ≤ e₂ K := by rw [he₂]; exact mul_nonneg two_pos.le (mul_nonneg K.hC₄₀ (add_nonneg (hs₀ K) K.hCς))
  have h₃₀ (K : OperationConstants G B) : 0 ≤ e₃ K := by rw [he₃]; exact add_nonneg (mul_nonneg K.hC₄₀ (mul_nonneg two_pos.le K.hCς)) hCu
  have h₄₀ (K : OperationConstants G B) : 0 ≤ e₄ K := by rw [he₄]; exact mul_nonneg K.hC₄₀ (add_nonneg (mul_nonneg two_pos.le K.hCς) (hs₀ K))
  have h₅₀ (K : OperationConstants G B) : 0 ≤ e₅ K := by rw [he₅]; exact mul_nonneg K.hC₄₀ (add_nonneg (add_nonneg (by norm_num) K.hCς) (hs₀ K))
  have h₆₀ (K : OperationConstants G B) : 0 ≤ e₆ K := by
    rw [he₆]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) (h₂₀ K)) (mul_nonneg (pow_pos hLr 3).le hCu)) (h₅₀ K))
  have h₈₀ (K : OperationConstants G B) : 0 ≤ e₈ K := by rw [he₈]; exact mul_nonneg K.hm.2.2 K.hCς
  have h₇₀ (K : OperationConstants G B) : 0 ≤ e₇ K := by
    rw [he₇]
    exact mul_nonneg K.hlink.nonneg (add_nonneg (add_nonneg K.hcb.le (mul_nonneg K.hm.2.2 K.hCς)) K.hCς)
  have h₉₀ (K : OperationConstants G B) : 0 ≤ e₉ K := by rw [he₉]; exact add_nonneg (mul_nonneg two_pos.le K.hCς) (mul_nonneg K.hC₄₀ (hs₀ K))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : OperationConstants G B → ℝ, ∀ K, Λ K = 1 + Cu + e₂ K + e₃ K + e₄ K + e₆ K + e₇ K + e₈ K + e₉ K := ⟨_, fun _ ↦ rfl⟩
  have hΛ₀ (K : OperationConstants G B) : 0 < Λ K := by linarith only [hΛ K, hCu, h₂₀ K, h₃₀ K, h₄₀ K, h₆₀ K, h₇₀ K, h₈₀ K, h₉₀ K]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 512 * (B.L : ℝ) ^ 2 * √(N : ℝ) := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by rw [hQ]; positivity
  obtain ⟨m, hm⟩ : ∃ m : OperationConstants G B → ℝ, ∀ K, m K = min (min (c₂ K) (1 / 16)) (min (min r₁ rs) (min (1 / (48 * √(N : ℝ))) (1 / Q))) := ⟨_, fun _ ↦ rfl⟩
  have hm₀ (K : OperationConstants G B) : 0 < m K := by
    rw [hm]
    exact lt_min (lt_min (hc₂ K) (by norm_num)) (lt_min (lt_min hr₁ hrs) (lt_min (by positivity) (one_div_pos.2 hQ₀)))
  have hδ (K : OperationConstants G B) : 0 < m K / (3 * Λ K) := div_pos (hm₀ K) (mul_pos (by norm_num) (hΛ₀ K))
  -- the number of the decay
  obtain ⟨SC, hSC⟩ : ∃ SC : OperationConstants G B → ℝ, ∀ K, SC K = K.Wc.C₁₉ * ((5 + 2 * Real.exp (16 * (B.L : ℝ) ^ 2 * K.Wc.ccube)) * (B.L : ℝ) ^ 2 * (B.L : ℝ) ^ (1 / 2 : ℝ)) := ⟨_, fun _ ↦ rfl⟩
  have hSC₀ (K : OperationConstants G B) : 0 ≤ SC K := by
    rw [hSC]
    exact mul_nonneg K.Wc.C₁₉_nonneg (by positivity)
  obtain ⟨D, hD⟩ : ∃ D : OperationConstants G B → ℝ, ∀ K, D K = SC K * Real.exp (16 * K.κ₁) * (9 * (C₃₉ * (Cu + e₂ K + e₅ K))) + 1 := ⟨_, fun _ ↦ rfl⟩
  have hD₀ (K : OperationConstants G B) : 0 < D K := by
    have h₁ : 0 ≤ SC K * Real.exp (16 * K.κ₁) * (9 * (C₃₉ * (Cu + e₂ K + e₅ K))) := mul_nonneg (mul_nonneg (hSC₀ K) (Real.exp_pos _).le) (mul_nonneg (by norm_num) (mul_nonneg hC₃₉ (add_nonneg (add_nonneg hCu (h₂₀ K)) (h₅₀ K))))
    linarith only [hD K, h₁]
  have hd₀ : 0 < (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) := by positivity
  have haStar : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ S.aStar ≤ m K / (3 * Λ K) :=
    ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, m K / (3 * Λ K), le_rfl, one_pos, hδ K, fun T f c ϖ _ _ _ _ _ _ _ ↦ ⟨1 / 2, by norm_num, by norm_num, fun γ _ _ {a C} _ n S _ _ h ↦ h⟩⟩⟩
  have hcOne : ForSmallOperations B fun {_ _ _ c _ a _ n} _ ↦ c ≤ 1 ∧ 0 ≤ a.ε n :=
    ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ _ _ hc _ h₁ h₂ h₃ ↦
      (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C h n S _ _ _ ↦ ⟨hc, (h.1 n S.t.1.label.ord_le).2.2.1.le⟩⟩⟩
  refine ⟨A₀.m₁ + 4, D, hD₀, ((((OperationFamily.forSmall_constants B Kθ (c₀ := secondLinkRadius B.hr B.hG B.L / ((|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1))) (div_pos (secondLinkRadius_pos B.hr B.hG B.L) hd₀)).and (forSmall_sizes B hδ)).and ((forSmall_radiusMono B).and (forSmall_secondSource B))).and (hinner.and (haStar.and hcOne))).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨⟨hM, hMθ, hε⟩, _, hεn, hρn⟩, hmono, hsrc⟩, hin, haS, hc₁, hε₀⟩ hW hread L hreg ⟨tΛ, hbox⟩ ⟨Cb, hA⟩ y hy U₂ c₂'
  have hn : n ≤ C.k := S.ℓ.ord_le
  have hCL : C.L = B.L := S.hCL
  have hCLr : (C.L : ℝ) = B.L := congrArg Nat.cast S.hCL
  have hLC : 0 < C.L := C.L_pos
  have O : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς (L.Bf ((y : ℂ) * Complex.I)) (L.𝔄 ((y : ℂ) * Complex.I)) (S.args ((y : ℂ) * Complex.I)) L.h₀ L.v₀ L.A₀ L.θ (L.u₀ ((y : ℂ) * Complex.I)) (L.y₃ ((y : ℂ) * Complex.I)) (L.k₃ ((y : ℂ) * Complex.I)) L.χ₂ (L.J ((y : ℂ) * Complex.I)) (L.h ((y : ℂ) * Complex.I)) (L.𝒜 ((y : ℂ) * Complex.I)) (L.E ((y : ℂ) * Complex.I)) (L.υ ((y : ℂ) * Complex.I)) (L.y₂ ((y : ℂ) * Complex.I)) (L.g₂ ((y : ℂ) * Complex.I)) (L.k₂ ((y : ℂ) * Complex.I)) := L.output y hy
  have I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς (L.Bf ((y : ℂ) * Complex.I)) (L.𝔄 ((y : ℂ) * Complex.I)) (S.args ((y : ℂ) * Complex.I)) (L.y₃ ((y : ℂ) * Complex.I)) (L.k₃ ((y : ℂ) * Complex.I)) (L.J ((y : ℂ) * Complex.I)) := (L.near y hy).self_of_nhds.2.1
  have hFr : S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν S.D.Y₂ S.centre.base K.m.C₄₀ S.t₀ S.τ₀ S.ς L.v₀ L.A₀ (L.Bf ((y : ℂ) * Complex.I)) (L.𝒜 ((y : ℂ) * Complex.I)) (L.E ((y : ℂ) * Complex.I)) (L.y₂ ((y : ℂ) * Complex.I)) (L.h ((y : ℂ) * Complex.I)) := L.frame y hy
  have hPr : S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd S.D.Y₃ S.D.Y₂ S.centre S.Φ.ρ.ρ₀ K.cb (L.𝔄 ((y : ℂ) * Complex.I)) (S.args ((y : ℂ) * Complex.I)) (L.J ((y : ℂ) * Complex.I)) L.χ₂ (L.𝒜 ((y : ℂ) * Complex.I)) := L.profile y hy
  have hinR : S.A.h𝒳.IsInnerRegular S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField (Cu * S.aStar) := (hin hreg).1
  -- the numbers
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := hρ ▸ (hρn n le_rfl).1.1
  have hρδ : ρ ≤ m K / (3 * Λ K) := hρ ▸ (hρn n le_rfl).1.2
  have ha₀ : 0 ≤ S.aStar := S.hop.aStar_eq n ▸ (S.op n).aStar_pos.le
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = S.aStar + a.ε n + S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hρq : ρ ≤ q := by rw [hq, ← hρ]; linarith only [hε₀, ha₀]
  have haq : S.aStar ≤ q := by rw [hq, ← hρ]; linarith only [hε₀, hρ₀]
  have hq₀ : 0 ≤ q := hρ₀.le.trans hρq
  have hqΛ : Λ K * q ≤ m K := by
    have h₁ : q ≤ m K / Λ K := by
      have h₂ : m K / Λ K = 3 * (m K / (3 * Λ K)) := by field_simp
      rw [h₂, hq, ← hρ]
      linarith only [haS, hεn, hρδ]
    exact (mul_le_mul_of_nonneg_left h₁ (hΛ₀ K).le).trans_eq (mul_div_cancel₀ (m K) (hΛ₀ K).ne')
  have hsm (e : ℝ) (he : e ≤ Λ K) : e * q ≤ m K := (mul_le_mul_of_nonneg_right he hq₀).trans hqΛ
  have hmc : m K ≤ c₂ K := by rw [hm]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hm16 : m K ≤ 1 / 16 := by rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hmr : m K ≤ r₁ := by rw [hm]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmrs : m K ≤ rs := by rw [hm]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmN : m K ≤ 1 / (48 * √(N : ℝ)) := by rw [hm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmQ : m K ≤ 1 / Q := by rw [hm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hk : 0 ≤ K.m.C₄₀ := K.hC₄₀
  have hςρ : S.ς ≤ K.Cς * ρ := hρ ▸ S.hς
  have hτ₀ : 0 ≤ S.τ₀ := I.base_nonneg
  have ht₀ : 0 ≤ S.t₀ := S.ht₀
  obtain ⟨hς₀, hτς, htς⟩ : 0 ≤ S.ς ∧ S.τ₀ ≤ S.ς ∧ S.t₀ ≤ S.ς := by
    obtain ⟨m₃, m₂, h₃, h₂, hle⟩ : ∃ m₃ m₂ : ℝ, 0 ≤ m₃ ∧ 0 ≤ m₂ ∧ S.t₀ + S.τ₀ + m₃ + m₂ ≤ S.ς := I.exists_le.imp fun _ ↦ Exists.imp fun _ h ↦ ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩
    exact ⟨by linarith only [h₃, h₂, hle, ht₀, hτ₀], by linarith only [h₃, h₂, hle, ht₀], by linarith only [h₃, h₂, hle, hτ₀]⟩
  have hςq : S.ς ≤ K.Cς * q := hςρ.trans (mul_le_mul_of_nonneg_left hρq K.hCς)
  obtain ⟨s₂, hs₂⟩ : ∃ s₂ : ℝ, s₂ = s K * ρ := ⟨_, rfl⟩
  have hs₂₀ : 0 ≤ s₂ := hs₂ ▸ mul_nonneg (hs₀ K) hρ₀.le
  have hs₂q : s₂ ≤ s K * q := hs₂ ▸ mul_le_mul_of_nonneg_left hρq (hs₀ K)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Cu * S.aStar := ⟨_, rfl⟩
  have hα₀ : 0 ≤ α := hα ▸ mul_nonneg hCu ha₀
  have hαq : α ≤ Cu * q := hα ▸ mul_le_mul_of_nonneg_left haq hCu
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = C.spacing ((S.op n).oldOrder n) / C.spacing n := ⟨_, rfl⟩
  have hw₀ : 0 ≤ w := hw ▸ (div_pos (C.spacing_pos _) (C.spacing_pos n)).le
  have hw₁ : w ≤ 1 := hw ▸ (div_le_one (C.spacing_pos n)).2 (C.toScales.spacing_monotone S.lt.le)
  have hςw : S.ς * w ≤ S.ς := mul_le_of_le_one_right hς₀ hw₁
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * (K.m.C₄₀ * (s₂ + S.ς * w)) := ⟨_, rfl⟩
  have hr₀' : 0 ≤ K.m.C₄₀ * (s₂ + S.ς * w) := mul_nonneg hk (add_nonneg hs₂₀ (mul_nonneg hς₀ hw₀))
  have hr₀ : 0 ≤ r := hr ▸ mul_nonneg two_pos.le hr₀'
  have hrq : r ≤ e₂ K * q := by
    have h₁ : K.m.C₄₀ * (s₂ + S.ς * w) ≤ K.m.C₄₀ * ((s K + K.Cς) * q) := mul_le_mul_of_nonneg_left (by linarith only [hs₂q, hςw, hςq]) hk
    rw [hr, he₂]
    linarith only [h₁]
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = K.m.C₄₀ * (S.t₀ + S.ς) + α := ⟨_, rfl⟩
  have hkt : 0 ≤ K.m.C₄₀ * (S.t₀ + S.ς) := mul_nonneg hk (add_nonneg ht₀ hς₀)
  have htq : t' ≤ e₃ K * q := by
    have h₁ : K.m.C₄₀ * (S.t₀ + S.ς) ≤ K.m.C₄₀ * (2 * K.Cς * q) := mul_le_mul_of_nonneg_left (by linarith only [htς, hςq]) hk
    rw [ht', he₃]
    linarith only [h₁, hαq]
  obtain ⟨n', hn'⟩ : ∃ n' : ℝ, n' = K.m.C₄₀ * (S.τ₀ + S.ς + s₂) := ⟨_, rfl⟩
  have hn₀ : 0 ≤ n' := hn' ▸ mul_nonneg hk (add_nonneg (add_nonneg hτ₀ hς₀) hs₂₀)
  have hnq : n' ≤ e₄ K * q := by
    have h₁ : K.m.C₄₀ * (S.τ₀ + S.ς + s₂) ≤ K.m.C₄₀ * ((2 * K.Cς + s K) * q) := mul_le_mul_of_nonneg_left (by linarith only [hτς, hςq, hs₂q]) hk
    rw [hn', he₄]
    linarith only [h₁]
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : ℝ, γ₀ = 10 * S.Φ.ρ.ρ₀ n + S.τ₀ := ⟨_, rfl⟩
  have hγ : 0 ≤ K.m.C₄₀ * (γ₀ + s₂) := by
    rw [hγ₀, ← hρ]
    exact mul_nonneg hk (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hρ₀.le) hτ₀) hs₂₀)
  have hγq : K.m.C₄₀ * (γ₀ + s₂) ≤ e₅ K * q := by
    have h₁ : K.m.C₄₀ * (γ₀ + s₂) ≤ K.m.C₄₀ * ((10 + K.Cς + s K) * q) := mul_le_mul_of_nonneg_left (by rw [hγ₀, ← hρ]; linarith only [hρq, hτς, hςq, hs₂q]) hk
    rw [he₅]
    linarith only [h₁]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 9 * (1029 * N * r + (C.L : ℝ) ^ 3 * α + K.m.C₄₀ * (γ₀ + s₂)) := ⟨_, rfl⟩
  have hg₀ : 0 ≤ g := hg ▸ mul_nonneg (by norm_num) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) hr₀) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hα₀)) hγ)
  have hgq : g ≤ e₆ K * q := by
    have h₁ : 1029 * (N : ℝ) * r ≤ 1029 * (N : ℝ) * (e₂ K * q) := mul_le_mul_of_nonneg_left hrq (mul_nonneg (by norm_num) (Nat.cast_nonneg N))
    have h₂ : (B.L : ℝ) ^ 3 * α ≤ (B.L : ℝ) ^ 3 * (Cu * q) := mul_le_mul_of_nonneg_left hαq (pow_pos hLr 3).le
    rw [hg, he₆, hCLr]
    linarith only [h₁, h₂, hγq]
  have hsum : ∀ e ∈ ({Cu, e₂ K, e₃ K, e₄ K, e₆ K, e₇ K, e₈ K, e₉ K} : Set ℝ), e ≤ Λ K := by
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [hΛ K, hCu, h₂₀ K, h₃₀ K, h₄₀ K, h₆₀ K, h₇₀ K, h₈₀ K, h₉₀ K]
  have hC₂₈q : K.m.C₂₈ * S.ς ≤ e₈ K * q := by
    have h₁ : K.m.C₂₈ * S.ς ≤ K.m.C₂₈ * (K.Cς * q) := mul_le_mul_of_nonneg_left hςq K.hm.2.2
    rw [he₈]
    linarith only [h₁]
  have hC₂₈ : K.m.C₂₈ * S.ς ≤ 1 / 4 := by linarith only [hC₂₈q, hsm (e₈ K) (hsum _ (by simp)), hm16]
  -- the domains
  have hβν : K.ν.βd = 1 / 2 := K.hν.2.2.2.2.trans hβ
  have hMc : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := le_trans (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hL₀) hM
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have heMc : S.A.𝔫.toBoundaryParams.eMc = K.eMc := huse.eMc_eq
  have hM₁ : 10 ≤ S.A.𝔫.toBoundaryParams.M₁ := by
    have h₁ : S.A.𝔫.toBoundaryParams.M₁ = B.Kₘ.M₁ := huse.M₁_eq
    rw [h₁]
    exact B.Kₘ.ten_le_M₁
  have he₁ : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := by
    by_contra h
    have h₁ : S.A.𝔫.toBoundaryParams.eMc = 0 := by omega
    have h₂ : S.A.𝔫.toBoundaryParams.M₁ ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.toBoundaryParams.M₁_le
    rw [h₁, pow_zero] at h₂
    omega
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨-, -, hD₂₃, -, hYu, -, -⟩ : S.D.Y₁ = S.A.Y₁ ∧ S.A.Y₁ ⊆ (C.pi n S.t.1.label.ord_le).unionSites S.D.Y₂ ∧ (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₂) ⊆ (C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃ ∧ (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₃) ⊆ (C.pi n S.t.1.label.ord_le).unionSites S.D.Y ∧ IsUnionOfComponents S.ξ.treated S.D.Y₂ ∧ IsUnionOfComponents S.ξ.treated S.D.Y₃ ∧ IsUnionOfComponents S.ξ.treated S.D.Y :=
    S.hv.geometry.outerStageDomains (D := S.D) hpst
  have hY : ∀ X ∈ S.ξ.treated, (X ∩ S.D.Y₂).Nonempty → X ⊆ S.D.Y₂ := hYu
  -- the transformation `k₂` and the second configuration
  have hc₂m : ∀ μ x, c₂' μ x ∈ G.complexified := fun μ x ↦ L.config₂_mem_complexified hMc ((le_div_iff₀' hd₀).1 hε) hA.nonempty hy μ x
  have hkm : ∀ x ∈ S.setting₂.Y, L.k₂ ((y : ℂ) * Complex.I) x ∈ G.complexified := fun x hx ↦ (sup_le G.carrier_le_complexified le_rfl) (O.secondConfig.gauge_mem x hx)
  have hk₂ : ∀ x, L.k₂ ((y : ℂ) * Complex.I) x = L.h ((y : ℂ) * Complex.I) (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * L.υ ((y : ℂ) * Complex.I) (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * (L.g₂ ((y : ℂ) * Complex.I) x)⁻¹ := fun x ↦ congrFun (L.gauge_eq ((y : ℂ) * Complex.I)) x
  have hρi : ∀ i ≤ n, S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ n := fun i hi ↦ hmono i n hi
  have hυ : ∀ x ∈ S.setting₂.Y, ‖(L.υ ((y : ℂ) * Complex.I) (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4 := fun x hx ↦ by
    have h₁ : ‖(L.υ ((y : ℂ) * Complex.I) (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K.m.Cl * (K.cb * ρ + K.m.C₂₈ * S.ς + S.τ₀) := O.norm_boundaryFactor_sub_one_le K.hlink.nonneg (mul_nonneg K.hm.2.2 hς₀) hτ₀ K.hν.2.2.1 I.fluctuation_eq he₁ hY hD₂₃ (m := K.cb * ρ) (mul_nonneg K.hcb.le hρ₀.le) (fun z hz hz' ↦ by
      have h₂ : unitNorm S.realField (L.J ((y : ℂ) * Complex.I)).outer (S.setting₂.D.spacingAt z) z + S.setting₂.unitHolder K.ν.βd S.realField (L.J ((y : ℂ) * Complex.I)).outer z ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z := hPr.second_le z hz hz'
      have h₃ : 0 ≤ S.setting₂.unitHolder K.ν.βd S.realField (L.J ((y : ℂ) * Complex.I)).outer z := LocalisedSetting.unitHolder_nonneg
      have h₄ : K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z ≤ K.cb * ρ := mul_le_mul_of_nonneg_left (hρ ▸ S.toOperationSetting.layerProfile_le hρi z) K.hcb.le
      exact (le_add_of_nonneg_right h₃).trans (h₂.trans h₄)) hx
    have h₅ : K.m.Cl * (K.cb * ρ + K.m.C₂₈ * S.ς + S.τ₀) ≤ K.m.Cl * ((K.cb + K.m.C₂₈ * K.Cς + K.Cς) * q) := by
      refine mul_le_mul_of_nonneg_left ?_ K.hlink.nonneg
      have h₆ : K.cb * ρ ≤ K.cb * q := mul_le_mul_of_nonneg_left hρq K.hcb.le
      rw [he₈] at hC₂₈q
      linarith only [h₆, hC₂₈q, hτς, hςq]
    have h₇ : e₇ K * q ≤ m K := hsm (e₇ K) (hsum _ (by simp))
    rw [he₇] at h₇
    linarith only [h₁, h₅, h₇, hm16]
  have hkb : ∀ x ∈ S.setting₂.Y, ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖Ad (L.k₂ ((y : ℂ) * Complex.I) x)⁻¹ X‖ ≤ 16 * ‖X‖ := fun x hx X ↦ (O.norm_Ad_gauge_le hk₂ hC₂₈ hx (hυ x hx) X).2
  have hkv : ∀ x ∈ S.setting₂.Y, x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) 1 → L.k₂ ((y : ℂ) * Complex.I) x = S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀ x := fun x hx hxW ↦
    O.gauge_eq_secondFrameGauge hk₂ ((by norm_num : 0 < 10).trans_le hM₁) hY hFr.gauge_eq hx hxW
  have hconf : EqOnBondsIn S.setting₂.Y c₂' ((expMul (C.spacing 0 : ℂ) (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).config).gauge (L.k₂ ((y : ℂ) * Complex.I))) := I.config_eq ▸ O.secondConfig.eq_gauge
  -- the source of the second link
  have hsrc₂ : ∀ x, S.setting₂.linkSource K.ν.rate K.ν.βd S.realField (L.𝒜 ((y : ℂ) * Complex.I)) (L.E ((y : ℂ) * Complex.I)) x ≤ s₂ := fun x ↦ by
    have h₁ : S.setting₂.linkSource K.ν.rate K.ν.βd S.realField (L.𝒜 ((y : ℂ) * Complex.I)) (L.E ((y : ℂ) * Complex.I)) x ≤ S.secondProfile x := (hsrc L x).1 y hy
    have h₂ : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x ≤ ρ := hρ ▸ S.toOperationSetting.layerProfile_le hρi x
    have h₃ : 0 ≤ S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x := S.A.h𝒳.layerProfile_nonneg S.A.hL S.hΦ.valid.ρ₀_nonneg x
    have h₄ : S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x ≤ 1 := boxDecay_le_one (by linarith only [B.hrate])
    have h₅ : 0 ≤ S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x := boxDecay_nonneg
    have h₆ : K.boxFactor * S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x ≤ K.boxFactor := mul_le_of_le_one_right K.boxFactor_nonneg h₄
    have h₇ : 0 ≤ K.sourceFactor * K.cb + K.boxFactor * S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x := add_nonneg (mul_pos K.sourceFactor_pos K.hcb).le (mul_nonneg K.boxFactor_nonneg h₅)
    have h₈ : K.sourceFactor * K.cb + K.boxFactor * S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x ≤ s K := by rw [hs]; linarith only [h₆]
    have h₉ : S.secondProfile x ≤ s K * ρ := mul_le_mul ((mul_le_of_le_one_right h₇ (S.A.h𝒳.spacing_ratio_mem S.A.hL x).2).trans h₈) h₂ h₃ (hs₀ K)
    exact h₁.trans (h₉.trans_eq hs₂.symm)
  -- the second configuration near the old region
  obtain ⟨θ', hθ'⟩ : ∃ θ' : Site C.size → ℝ, IsSiteCutoff C.toScales ((S.op n).oldOrder n) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ (S.op n).oldOrder n) (10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ (S.op n).oldOrder n) (S.ℓ.chainNbhd S.ops S.ξ.treated 2) θ' := by
    refine exists_isSiteCutoff C.toScales ((S.op n).oldOrder n) (S.ℓ.chainNbhd S.ops S.ξ.treated 2) ?_
    have h₁ : 4 ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc := ((by norm_num : 4 ≤ 28).trans S.A.hL).trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 he₁) C.L)
    have h₂ : 4 * C.L ^ (S.op n).oldOrder n ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ (S.op n).oldOrder n := Nat.mul_le_mul_right _ h₁
    change 9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ (S.op n).oldOrder n + 4 * C.L ^ (S.op n).oldOrder n ≤ 10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ (S.op n).oldOrder n
    rw [mul_assoc, mul_assoc]
    omega
  have hQ₁ : 512 * (C.L : ℝ) ^ 2 * √(N : ℝ) * (S.t₀ + S.τ₀ + K.m.C₄₀ * s₂) ≤ 1 := by
    have h₁ : K.m.C₄₀ * s₂ ≤ K.m.C₄₀ * (s K * q) := mul_le_mul_of_nonneg_left hs₂q hk
    have h₂ : e₉ K * q ≤ m K := hsm (e₉ K) (hsum _ (by simp))
    have h₃ : S.t₀ + S.τ₀ + K.m.C₄₀ * s₂ ≤ 1 / Q := by
      rw [he₉] at h₂
      linarith only [h₁, h₂, hmQ, htς, hτς, hςq]
    rw [hCLr, ← hQ]
    exact (mul_le_mul_of_nonneg_left h₃ hQ₀.le).trans_eq (mul_one_div_cancel hQ₀.ne')
  have H : S.A.h𝒳.IsSecondPairFrame S.A.hL S.A.𝔫 S.D.Y₂ S.centre.base L.v₀ L.A₀ θ' (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)) K.ν.βd K.m.C₄₀ S.t₀ S.τ₀ S.ς s₂ s₂ := hFr.frame θ' hθ' s₂ s₂ hQ₁ (fun x _ ↦ hsrc₂ x) (fun x _ _ ↦ hsrc₂ x)
  obtain ⟨F₀, hF₀, hsz₀⟩ : ∃ F₀ : SecondEntryForms N C.size, F₀.IsFormOf G (C.spacing 0 : ℂ) S.centre.base.toConfig S.setting₂.Y (fun b ↦ current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (L.Bf ((y : ℂ) * Complex.I)).config b.1.1 b.1.2) ∧
      F₀.IsOfUnitSizeOn (S.A.h𝒳.chainNewSeq S.A.hL) S.centre.base.toConfig S.setting₂.Y K.ν.βd (10 * S.Φ.ρ.ρ₀ n + S.τ₀) := L.exists_secondCurrentForms hA hmono (by
    have h₁ : c * S.Φ.ρ.ρ₀ n ≤ ρ := hρ ▸ mul_le_of_le_one_left (hρ ▸ hρ₀.le) hc₁
    have h₂ : 1 * q ≤ m K := hsm 1 (by linarith only [hΛ K, hCu, h₂₀ K, h₃₀ K, h₄₀ K, h₆₀ K, h₇₀ K, h₈₀ K, h₉₀ K])
    linarith only [h₁, h₂, hρq, hm16]) hy
  rw [← hγ₀] at hsz₀
  -- the cut-off
  have hθI (k : ℝ) (x : Site C.size) : S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc k x ∈ Set.Icc (0 : ℝ) 1 := Label.chainCutoff_mem_Icc S.ℓ S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc k x
  have hθd : ∀ x z, |S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (11 / 2) x - S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (11 / 2) z| ≤ (d1 x z : ℝ) / (C.L : ℝ) ^ (S.op n).oldOrder n := fun x z ↦ by
    have h₁ : (0 : ℝ) < (C.L : ℝ) ^ S.A.𝔫.toBoundaryParams.eMc := pow_pos (Nat.cast_pos.2 hLC) _
    have h₂ : (0 : ℝ) < (C.L : ℝ) ^ (S.op n).oldOrder n := pow_pos (Nat.cast_pos.2 hLC) _
    have h₃ : Kθ ≤ (C.L : ℝ) ^ S.A.𝔫.toBoundaryParams.eMc := by rw [hCLr, heMc]; exact hMθ
    have h₄ : Kθ / ((C.L : ℝ) ^ S.A.𝔫.toBoundaryParams.eMc * (C.L : ℝ) ^ (S.op n).oldOrder n) ≤ 1 / (C.L : ℝ) ^ (S.op n).oldOrder n := by
      rw [div_le_div_iff₀ (mul_pos h₁ h₂) h₂, one_mul]
      exact mul_le_mul_of_nonneg_right h₃ h₂.le
    refine (hcut S.ℓ S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (11 / 2) x z).trans ((mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)).trans_eq ?_)
    rw [mul_one_div]
  have hcutθ : S.ℓ.IsChainCut S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (11 / 2)) (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (15 / 2)) := Label.isChainCut_chainCutoff
  have hβ₀ : 0 ≤ K.ν.βd := by rw [hβν]; norm_num
  have hβ₁ : K.ν.βd ≤ 1 := by rw [hβν]; norm_num
  have hr' : r ≤ 1 / (48 * √(N : ℝ)) := (hrq.trans (hsm (e₂ K) (hsum _ (by simp)))).trans hmN
  rw [hw] at hr
  rw [← hα] at hinR
  obtain ⟨F, hFg, hFc, hFe, hFm, hFB, hFs, hFen, hdef⟩ : ∃ F₂ : PairFrame N C.size, F₂.gauge = (S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams S.D.Y₂ L.v₀ (L.k₂ ((y : ℂ) * Complex.I))) ∧ F₂.pairConfig = (S.ℓ.cutPairConfig (S.op n).toOperationParams S.ξ.treated c₂' (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig) ∧ (∀ μ x, F₂.pairEntry (C.spacing 0 : ℂ) μ x = (S.ℓ.cutPairEntry (S.op n).toOperationParams S.ξ.treated S.A.𝔫.cubeTest.hG (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (11 / 2)) c₂' (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG c₂')) μ x) ∧ (∀ μ x, F₂.config μ x ∈ G.complexified) ∧ F₂.IsBoundedOn G ((C.pi n S.ℓ.ord_le).unionSites S.D.Y₂) ∧
      EqOnBondsIn ((C.pi n S.ℓ.ord_le).unionSites S.D.Y₂ ∩ (S.ℓ.linkSupport ∪ S.ℓ.chainNbhd (S.op n).toOperationParams S.ξ.treated 2)) F₂.config (expMul (C.spacing 0 : ℂ) (S.ℓ.surfaceForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀) (S.ℓ.surfaceField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig)) ∧
      (∀ b ∈ innerBondsIn ((C.pi n S.ℓ.ord_le).unionSites S.D.Y₂ ∩ S.ℓ.linkSupport), F₂.pairEntry (C.spacing 0 : ℂ) b.1 b.2 = Ad (F₂.gauge b.2) (((S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (11 / 2)) b.2 : ℂ) • current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) (S.ℓ.surfaceForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀) (S.ℓ.surfaceField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig)) b.1 b.2 +
      (1 - (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (11 / 2)) b.2 : ℂ) • AdF1 (S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀) (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).config)) b.1 b.2)) ∧
      ∀ {Kn : ArgumentNumbers}, Kn.Supplies S.A.𝔫.toBoundaryParams.hG C.L → ∀ {κ : ℝ} {E : ChainFamilies S.A.h𝒳 S.A.hL S.A.𝔫.toBoundaryParams κ}, Kn.AdmitsArguments (S.ℓ.toDomainSeq.reblock S.A.𝔫.toBoundaryParams.eMc S.A.𝔫.toBoundaryParams.eMc_le_eM) E.labelReblock K.ν.βd t' n' (9 * (1029 * N * r + (C.L : ℝ) ^ 3 * α + K.m.C₄₀ * (γ₀ + s₂))) →
      E.label.ΩD = S.ℓ.supportDomain → (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc → ∀ s : (C.pi n S.ℓ.ord_le).Idx → ℂ, CubeSystem.IsCubeParameters κ (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (Cubes.shrink 1 S.D.Y₂) s →
      (S.ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) s F₂ (Cubes.shrink 1 S.D.Y₂) :=
    H.exists_gluedPairFrame hinR hbox ((by norm_num : 5 ≤ 10).trans hM₁) hY hcutθ (hθI (11 / 2)) hθd hβ₀ hβ₁ hr hr₀ hr' hα₀ hkt (t' := t') (by linarith only [ht', hα₀]) (by linarith only [ht', hkt]) (n' := n') hn₀ hn'.ge hγ hF₀ hsz₀ hc₂m hkm hkb hkv hconf
  -- the operators admit the pair
  have hsup : S.A.E.IsSupplied K.Wc K.γw := S.hE
  have hwb : K.Wc.walkBlock * B.L ≤ B.L ^ K.eMc := K.Wc.walkBlock_mul_le hW.blockSize
  have hcm : C.L ^ S.A.𝔫.toBoundaryParams.eMc ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos S.A.𝔫.toBoundaryParams.eMc_le_eM
  have hcast {T T' : SeqDom} (h : T = T') (E : ParameterFamilies T S.A.𝔫.toBoundaryParams.hG C.eM n S.A.κ) : (E.cast h).shrink = E.shrink.cast h := by
    subst h
    rfl
  have hE'r : (⟨S.A.E.eW, S.A.E.eW_le, S.A.E.new, S.A.E.outer, S.A.E.label.shrink⟩ : ChainFamilies S.A.h𝒳 S.A.hL S.A.𝔫.toBoundaryParams S.A.κ).labelReblock = S.A.E.labelReblock.shrink :=
    (hcast (S.ℓ.toDomainSeq.toSeqDom_reblock_reblock S.A.𝔫.toBoundaryParams.eMc_le_eM S.A.E.eW_le).symm S.A.E.label).symm
  have hadm : A₀.AdmitsArguments (S.ℓ.toDomainSeq.reblock S.A.𝔫.toBoundaryParams.eMc S.A.𝔫.toBoundaryParams.eMc_le_eM) S.A.E.labelReblock.shrink K.ν.βd t' n' g := by
    refine A₀.admitsArguments_shrink (W := K.Wc) (γ := K.γw) (hsup.label.cast _) (hsup.eW_eq ▸ A₀.isWalkFor K.Wc (eMc := 0) (κ := 1) hCL hW.cutoff (by rw [heMc]; exact hW.blockSize) hn (S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self) ((Nat.mul_le_mul_left 10 hcm).trans_lt hA.torus)) K.hγw hβν.ge (by rw [hβν]; norm_num) (ht' ▸ add_nonneg hkt hα₀) hg₀ ?_
    rw [hsup.eW_eq, show C.toScales.L = B.L from hCL]
    exact H₂ K t' n' g ((htq.trans (hsm (e₃ K) (hsum _ (by simp)))).trans hmc) ((hnq.trans (hsm (e₄ K) (hsum _ (by simp)))).trans hmc) ((hgq.trans (hsm (e₆ K) (hsum _ (by simp)))).trans hmc)
  have hroom : (24 + 2 * S.A.E.label.RW) * C.L ^ S.A.E.eW * C.L ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc := by
    rw [hsup.label.RW_eq, hsup.eW_eq, heMc, S.hCL]
    refine le_trans (Nat.mul_le_mul_right _ ?_) hwb
    rw [LocalisationWalkConstants.walkBlock]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (le_max_left _ _))
    calc 24 + 2 * (200 * B.L) ≤ (20 + 2 * (200 * B.L)) * 2 := by omega
      _ ≤ (20 + 2 * (200 * B.L)) * B.L := Nat.mul_le_mul_left _ ((by norm_num : 2 ≤ 28).trans B.hL)
  -- the transformation of the frame
  have hFA : ∀ x ∈ S.setting₂.Y, ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖Ad (F.gauge x) X‖ ≤ 16 * ‖X‖ := fun x hx X ↦ by
    have h₁ : F.gauge x = L.k₂ ((y : ℂ) * Complex.I) x * (S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀ x)⁻¹ := (congrFun hFg x).trans (ite_eq_left hx)
    have h₂ : ‖Ad (S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀ x)⁻¹ X‖ = ‖X‖ := G.opNorm_Ad (G.carrier.inv_mem (secondFrameGauge_mem hbox.gauge_mem x)) X
    rw [h₁, Ad_mul, ← h₂]
    exact (O.norm_Ad_gauge_le hk₂ hC₂₈ hx (hυ x hx) (Ad (S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀ x)⁻¹ X)).1
  -- off the boxes the configuration of the frame is a move of the base
  have hFO : ∃ A' : Form1 N C.size, ∀ x ∈ S.setting₂.Y, (∀ μ, x + unit C.size μ ∈ S.setting₂.Y) → (∀ X ∈ S.ξ.treated, x ∉ S.ℓ.treatedBox (S.op n).toOperationParams X ∧ ∀ μ, x + unit C.size μ ∉ S.ℓ.treatedBox (S.op n).toOperationParams X) →
      (∀ μ, F.config μ x = expMul (C.spacing 0 : ℂ) A' S.centre.base.toConfig μ x ∧ S.setting₂.D.spacingAt x * ‖A' μ x‖ ≤ 1) ∧ ∀ i, S.setting₂.D.spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) S.centre.base.toConfig A' i x‖ ≤ 1 := by
    refine ⟨(S.ℓ.secondFrameForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀), fun x hx hxμ hxb ↦ ?_⟩
    have hU' (μ : Fin 4) : (S.ℓ.secondFrameField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig) μ x = S.centre.base.toConfig μ x := by
      have h₁ : S.ℓ.secondBoxForm (S.op n) S.ξ.treated S.D.Y₂ L.A₀ μ x = 0 := ite_eq_right fun ⟨X, hX, _, hb⟩ ↦ (hxb X hX).1 (mem_bondsIn.1 hb).1
      have h₂ : S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀ x = 1 := Label.secondFrameGauge_eq_one fun X hX _ ↦ (hxb X hX).1
      have h₃ : S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀ (x + unit C.size μ) = 1 := Label.secondFrameGauge_eq_one fun X hX _ ↦ (hxb X hX).2 μ
      rw [Label.secondFrameField, trivialisedField_of_eq_zero (by rw [scaleForm_apply, h₁, smul_zero]), Config.gauge, h₂, h₃, one_mul, inv_one, mul_one]
    have hxT : x ∈ (S.Y₂ \ S.ℓ.chainNbhd S.ops S.ξ.treated 2) ∩ S.ℓ.linkSupport := hx
    have hN : unitNorm (S.ℓ.secondFrameField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig) (S.ℓ.secondFrameForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀) (S.setting₂.D.spacingAt x) x ≤ 1 := by
      have h₁ : unitNorm (S.ℓ.secondFrameField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig) (S.ℓ.secondFrameForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀) (S.setting₂.D.spacingAt x) x ≤ K.m.C₄₀ * (S.τ₀ + S.ς + s₂) := H.unitNorm_le x hx
      linarith only [h₁, hn', hnq, hsm (e₄ K) (hsum _ (by simp)), hm16]
    have hsp : 0 ≤ S.setting₂.D.spacingAt x := (C.spacing_pos _).le
    refine ⟨fun μ ↦ ⟨?_, (mul_norm_le_unitNorm hsp μ).trans hN⟩, fun i ↦ ?_⟩
    · have hxT' : x + unit C.size μ ∈ (S.Y₂ \ S.ℓ.chainNbhd S.ops S.ξ.treated 2) ∩ S.ℓ.linkSupport := hxμ μ
      have h₁ : F.config μ x = expMul (C.spacing 0 : ℂ) (S.ℓ.surfaceForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀) (S.ℓ.surfaceField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig U₂) μ x :=
        hFs (μ, x) (mem_bondsIn.2 ⟨mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 hxT).1).1, mem_union_left _ (mem_inter.1 hxT).2⟩, mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 hxT').1).1, mem_union_left _ (mem_inter.1 hxT').2⟩⟩)
      have h₂ : S.ℓ.surfaceForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀ μ x = (S.ℓ.secondFrameForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀) μ x := Form1.ofBondsIn_of_mem _ (b := (μ, x)) (mem_bondsIn.2 ⟨hxT, hxT'⟩)
      have h₃ : S.ℓ.surfaceField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig U₂ μ x = (S.ℓ.secondFrameField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig) μ x := ite_eq_left (mem_bondsIn.2 ⟨mem_compl.2 (mem_sdiff.1 (mem_inter.1 hxT).1).2, mem_compl.2 (mem_sdiff.1 (mem_inter.1 hxT').1).2⟩)
      rw [h₁, expMul, expMul, h₂, h₃, hU' μ]
    · have h₁ : gradU (C.spacing 0 : ℂ) S.centre.base.toConfig (S.ℓ.secondFrameForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀) i x = gradU (C.spacing 0 : ℂ) (S.ℓ.secondFrameField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig) (S.ℓ.secondFrameForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀) i x := by
        rw [gradU, gradU, Dfw, Dfw, hU' i.1]
      rw [h₁]
      exact (sq_mul_norm_gradU_le_unitNorm hsp i).trans hN
  -- near the surface the configuration is a small move of the trivial one
  have hU₂ : ∀ b ∉ bondsIn (S.ℓ.chainNbhd S.ops S.ξ.treated 2), U₂ b.1 b.2 = 1 := fun b hb ↦ congrArg Subtype.val (S.A.h𝒳.chainInnerField_of_notMem S.A.hL (𝔟 := S.A.𝔫.toBoundaryParams) (F := S.centre.oldField) hb)
  have hββ : S.A.E.label.β = K.ν.βd := hsup.label.β_eq.trans hβν.symm
  have hcs : S.A.h𝒳.IsCutSourceData S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₂ (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (11 / 2)) (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.eMc (15 / 2)) (S.ℓ.surfaceField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig U₂) (S.ℓ.surfaceForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀) (AdF1 (S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀) (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).config))) (S.ℓ.secondFrameEntry (S.op n) S.ξ.treated S.A.𝔫.cubeTest.hG (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.ℓ.ord_le).unionSites S.D.Y₂)).Y S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig (L.Bf ((y : ℂ) * Complex.I)).config (L.y₂ ((y : ℂ) * Complex.I)) F₀) S.A.E.label.β α r (K.m.C₄₀ * (γ₀ + s₂)) := by
    rw [hββ, hr]
    exact H.isCutSourceData ((by norm_num : 5 ≤ 10).trans hM₁) hY (isGField_surfaceField hbox (GField.isGField_toConfig _)) hU₂ hβ₀ (hw ▸ hr₀') hcutθ (hθI (11 / 2)) (hθI (15 / 2)) hθd (α := α) (fun j b hb hbW ↦ hinR.spacing_pow_mul_norm_current_le j b hb hbW) hF₀ hsz₀
  have hFS : (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (S.ℓ.surfaceSites S.ops S.ξ.treated S.D.Y₂ S.A.𝔫.toBoundaryParams.eMc \ S.ℓ.chainNbhd S.ops S.ξ.treated 2), F.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing ((S.op n).oldOrder n) * ‖A b.1 b.2‖ ≤ rs) := by
    refine ⟨S.ℓ.surfaceForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀, fun b hb ↦ ?_⟩
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    have hsub : ∀ z ∈ S.ℓ.surfaceSites S.ops S.ξ.treated S.D.Y₂ S.A.𝔫.toBoundaryParams.eMc \ S.ℓ.chainNbhd S.ops S.ξ.treated 2, z ∈ (C.pi n S.ℓ.ord_le).unionSites S.D.Y₂ ∩ (S.ℓ.linkSupport ∪ S.ℓ.chainNbhd (S.op n).toOperationParams S.ξ.treated 2) := fun z hz ↦ by
      obtain ⟨h₁, h₂⟩ := mem_sdiff.1 hz
      exact mem_inter.2 ⟨(mem_inter.1 h₁).1, mem_union_left _ (S.A.h𝒳.mem_linkSupport_of_near_surfaceSites S.A.𝔫.toBoundaryParams S.A.hL (x := z) (z := z) h₁ (subset_siteNbhd _ _ (mem_singleton_self z)) h₂)⟩
    have h₁ : F.config b.1 b.2 = expMul (C.spacing 0 : ℂ) (S.ℓ.surfaceForm (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ (L.y₂ ((y : ℂ) * Complex.I)) (L.Bf ((y : ℂ) * Complex.I)).form L.A₀) (S.ℓ.surfaceField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig U₂) b.1 b.2 :=
      hFs b (mem_bondsIn.2 ⟨hsub _ hb₁, hsub _ hb₂⟩)
    have h₂ : S.ℓ.surfaceField (S.op n) S.ξ.treated S.D.Y₂ θ' L.v₀ L.A₀ S.centre.base.toConfig U₂ b.1 b.2 = 1 := hcs.isSurfaceMove.eq_one b (fun h ↦ (mem_sdiff.1 hb₁).2 (mem_bondsIn.1 h).1) (mem_sdiff.1 hb₁).1
    refine ⟨?_, (hcs.isSurfaceMove.mul_norm_le hr₀ (mem_sdiff.1 hb₁).1 b.1).trans ((hrq.trans (hsm (e₂ K) (hsum _ (by simp)))).trans hmrs)⟩
    rw [h₁, expMul, expMul, h₂]
    rfl
  refine ⟨F, hFg, hFc, hFe, hFm, hFB, hFA, hFO, hFS, fun σ hσ ↦ ?_⟩
  have hpar : CubeSystem.IsCubeParameters S.A.κ (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (Cubes.shrink 1 S.D.Y₂) (pieceParameters S.D σ).s₁ := by
    refine ⟨fun i hi _ ↦ Finset.piecewise_eq_of_notMem _ _ _ hi, fun i _ ↦ ?_⟩
    rw [S.hκ]
    by_cases hi : i ∈ Cubes.shrink 1 S.D.Y₂
    · rw [show (pieceParameters S.D σ).s₁ i = σ 0 i from Finset.piecewise_eq_of_mem _ _ _ hi]
      exact ((norm_le_pi_norm (σ 0) i).trans (norm_le_pi_norm σ 0)).trans_lt (mem_ball_zero_iff.1 hσ)
    · rw [show (pieceParameters S.D σ).s₁ i = 0 from Finset.piecewise_eq_of_notMem _ _ _ hi, norm_zero]
      exact Real.exp_pos _
  have hdef' : (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D σ).s₁ F (Cubes.shrink 1 S.D.Y₂) :=
    hdef (Kn := A₀) (by rw [S.hCL]; exact hA₀) (E := ⟨S.A.E.eW, S.A.E.eW_le, S.A.E.new, S.A.E.outer, S.A.E.label.shrink⟩) (by rw [hE'r]; exact hg ▸ hadm) hsup.label_domain hroom (pieceParameters S.D σ).s₁ hpar
  have hdefσ : (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D σ).s₁ F (Cubes.shrink 1 S.D.Y₂) := hdef'.of_shrink
  refine ⟨hdef', ?_⟩
  -- the decay of the source
  have hRW : 1 ≤ S.A.E.label.RW := by rw [hsup.label.RW_eq]; omega
  have hβl : S.A.E.label.β ≤ 1 := by rw [hββ]; exact hβ₁
  have hsc : S.A.E.label.sourceConst = SC K := by
    rw [hSC, ParameterFamilies.sourceConst, hsup.label.C₁₉_eq, hsup.label.ccube_eq, hsup.label.β_eq, show ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom.L : ℝ) = B.L from hCLr]
  have hdecσ : (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).DecaysFrom (S.ℓ.cutSourceNbhd S.ops S.ξ.treated) (F.config.cast (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).size_eq_N0) S.A.E.label.β (S.A.E.label.θ / 2) (S.A.E.label.sourceConst * Real.exp (16 * S.A.κ) * (9 * (C₃₉ * (α + r + K.m.C₄₀ * (γ₀ + s₂)))))
      ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).cubeForce S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D σ).s₁ F (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))) :=
    hdec hCL he₁ hY hread hsup.label_domain hRW (hroom.trans hcm) hβl hdefσ hFB hα₀ hr₀ hγ ((hrq.trans (hsm (e₂ K) (hsum _ (by simp)))).trans hmr) hcs hFs hFen
  have hle : S.A.E.label.sourceConst * Real.exp (16 * S.A.κ) * (9 * (C₃₉ * (α + r + K.m.C₄₀ * (γ₀ + s₂)))) ≤ D K * (S.aStar + a.ε n + S.Φ.ρ.ρ₀ n) := by
    have h₁ : C₃₉ * (α + r + K.m.C₄₀ * (γ₀ + s₂)) ≤ C₃₉ * ((Cu + e₂ K + e₅ K) * q) := mul_le_mul_of_nonneg_left (by linarith only [hαq, hrq, hγq]) hC₃₉
    have h₂ : SC K * Real.exp (16 * K.κ₁) * (9 * (C₃₉ * (α + r + K.m.C₄₀ * (γ₀ + s₂)))) ≤ SC K * Real.exp (16 * K.κ₁) * (9 * (C₃₉ * ((Cu + e₂ K + e₅ K) * q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (mul_nonneg (hSC₀ K) (Real.exp_pos _).le)
    have h₃ : (SC K * Real.exp (16 * K.κ₁) * (9 * (C₃₉ * (Cu + e₂ K + e₅ K))) + 1) * q = SC K * Real.exp (16 * K.κ₁) * (9 * (C₃₉ * ((Cu + e₂ K + e₅ K) * q))) + q := by ring
    rw [hsc, S.hκ, ← hq, hD, h₃]
    exact h₂.trans (le_add_of_nonneg_right hq₀)
  exact fun z u hu ↦ (hdecσ z u hu).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)

end CoreLean.WilsonLoop

end
