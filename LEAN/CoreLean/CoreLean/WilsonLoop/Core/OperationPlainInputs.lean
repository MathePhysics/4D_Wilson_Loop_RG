module

public import CoreLean.WilsonLoop.Core.ChainFirstInput
public import CoreLean.WilsonLoop.Core.ChainOuterInputs
public import CoreLean.WilsonLoop.Core.OperationPlainChain

/-!
# The links of an operation and of its plain chain as inputs of their comparison

Core, `def:chain-pair`, `def:plain-chain`, `lem:chain-far`, "The domain of the third link": along the family the data of the three links of the chain and of its plain chain are small moves of those of the centres, and the averages of the fields of the centres are near those of the base.

* `forSmall_chainInputs`: **the three links of the chain**.
* `forSmall_plainInputs`: **the three links of the plain chain**.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label ParamExp Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] in
/-- An input of the comparison with larger bounds of the moves. -/
theorem DomainSeq.IsPlainInput.mono [NeZero N] {r : ℝ} {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D D' : DomainSeq S e he R} {hr : G.IsLogRadius r} {hG : G.LieInput} {W W' : Finset (Site S.size)} {a₀ a₁ : ℝ} {Kd : BackgroundFieldNumbers} {ε η η₁ η' η₁' : ℝ} {U : GField G S.size} {Z : MinimiserCentre G S} {V : ComplexData N S} {h₀ : Site S.size → G.carrier}
    (h : D.IsPlainInput D' hr hG W W' a₀ a₁ Kd ε η η' U Z V h₀) (hη : η ≤ η₁) (hη' : η' ≤ η₁') : D.IsPlainInput D' hr hG W W' a₀ a₁ Kd ε η₁ η₁' U Z V h₀ :=
  ⟨h.regular, h.centre, fun i hi ↦ (h.averages i hi).mono Finset.Subset.rfl hη', fun i hi ↦ (h.move i hi).mono Finset.Subset.rfl hη⟩

/-- **The links of the chain as inputs of the comparison** (Core, `def:chain-pair`(iii)–(v), `lem:chain-far`, "The domain of the third link"): there is a number `A₀`, which depends on the base of the operation only, such that for small couplings and a base with small constants the data of the three links along the family are moves of those of the centres of at most a number `η ≤ ε`, which is as small as one likes, and the averages of the fields of the centres are moves of those of the base of at most `A₀ε`, in the gauges of the boxes for the first two links and on the domain without the interiors of the components for the third. These gauges are `1` outside the boxes. -/
theorem forSmall_chainInputs [ConnectedSpace G.carrier] (B : OperationBase G) {η : OperationConstants G B → ℝ} (hη : ∀ K, 0 < η K ∧ η K ≤ K.nb.ε) : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → S.HasThirdField →
    letI 𝔟 := S.A.𝔫.toBoundaryParams
    letI D₃ := S.A.h𝒳.newSeqOn 𝔟 S.A.hL S.Y₃
    letI D₂ := S.A.h𝒳.outerSeqOn 𝔟 S.A.hL S.Y₂
    letI W₃ := S.Y₃ ∩ (S.ℓ.linkSupport ∪ S.ξ.region)
    letI W₂ := S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)
    letI W₁ := S.ℓ.plainCut S.ξ.treated S.D.Y₁ ∩ S.ℓ.linkSupport
    letI Λ := S.ℓ.treatedBoxRegion S.ops S.ξ.treated
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, letI I := S.args (y * Complex.I)
      ∃ h₃ h₂ : Site C.size → G.carrier,
        D₃.IsPlainInput D₃ 𝔟.hr 𝔟.hG W₃ W₃ B.Kₘ.a₀v B.Kₘ.a₁v K.nb.Kd K.nb.ε (η K) (A₀ * K.nb.ε) S.centre.base (S.A.h𝒳.firstLink 𝔟 S.A.hL S.centre)
          ((S.A.h𝒳.chainNewSeq S.A.hL).linkData (S.ℓ.pairBoxData S.ops S.ξ.treated I.boxField I.config) I.form₃ I.config) h₃ ∧
        D₂.IsPlainInput D₂ 𝔟.hr 𝔟.hG W₂ W₂ B.Kₘ.a₀v B.Kₘ.a₁v K.nb.Kd K.nb.ε (η K) (A₀ * K.nb.ε) S.centre.base (S.A.h𝒳.secondLink 𝔟 S.A.hL S.centre)
          (outerSeq[S.A.h𝒳, S.A.hL, 𝔟].linkData (S.ℓ.pairCutData S.ops S.ξ.treated I.cutReference I.config) I.form₂ (S.A.h𝒳.firstConfig 𝔟 S.A.hL S.ℓ.linkSupport S.Y₃ S.centre I)) h₂ ∧
        S.seq.IsPlainInput (S.ℓ.labelSeqOn 𝔟 (S.ℓ.plainCut S.ξ.treated S.D.Y₁)) 𝔟.hr 𝔟.hG S.sites W₁ B.Kₘ.a₀v B.Kₘ.a₁v K.nb.Kd K.nb.ε (η K) (A₀ * K.nb.ε) S.centre.base S.link
          (S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated I S.D.Y₁) I.form₁ (S.config₂ (y * Complex.I))) 1 ∧
      (∀ x ∈ S.Y₃ \ Λ, D₃.cellGauge (fun x ↦ (h₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) x = 1) ∧ ∀ x ∈ S.Y₂ \ Λ, D₂.cellGauge (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) x = 1 := by
  obtain ⟨c₁, A₁, hc₁, hA₁, H₁⟩ := B.hKₘ.exists_chainInput_first (Kd := B.Kd)
  obtain ⟨c₂, A₂, hc₂, hA₂, H₂⟩ := B.hKₘ.exists_chainInputs_outer B.moved
  obtain ⟨Q⟩ : Nonempty OperationFamily.OuterConstants := ⟨⟨1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, by simp⟩⟩
  have hA₁₀ : 0 < A₁ := one_pos.trans_le hA₁
  have hA₂₀ : 0 < A₂ := one_pos.trans_le hA₂
  have hB₃ : 0 < B.Kₘ.B₃ := B.Kₘ.B₃_pos
  have ha₁ : 0 < B.Kₘ.a₁v := B.Kₘ.a₁v_pos
  obtain ⟨ρ, hρe⟩ : ∃ ρ : OperationConstants G B → ℝ, ∀ K, ρ K = min c₁ (η K / (2 * A₁)) := ⟨_, fun _ ↦ rfl⟩
  have hρ (K : OperationConstants G B) : 0 < ρ K := by
    have h : 0 < η K := (hη K).1
    rw [hρe]
    positivity
  obtain ⟨ϑ₁, hϑ₁, hfam⟩ := forSmall_firstFamily B (ρ := ρ) hρ
  refine ⟨6 + A₂ * (B.Kₘ.B₃ + 2), by positivity, fun K ↦ min (ϑ₁ K) (min (η K / 2) (1 / 64)), fun K ↦ lt_min (hϑ₁ K) (lt_min (half_pos (hη K).1) (by norm_num)),
    ((((OperationFamily.forSmall_constants B 0 (c₀ := min B.Kₘ.a₁v (min c₁ c₂ / (B.Kₘ.B₃ + 2))) (by positivity)).and hfam).and (forSmall_thirdNumber B hρ)).and (forSmall_outerCharts B Q (ϑ := η) fun K ↦ (hη K).1)).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨⟨hMc, _, hε⟩, hfm⟩, ht₁⟩, hcha⟩ hfc hthird
  have h𝔫 := S.minimiserSetting hMc
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hη₀ : 0 < η K := (hη K).1
  have hηε : η K ≤ K.nb.ε := (hη K).2
  obtain ⟨hεa, hεc⟩ := le_min_iff.1 hε
  have hεc' : (B.Kₘ.B₃ + 2) * K.nb.ε ≤ min c₁ c₂ := (le_div_iff₀' (by linarith only [hB₃])).1 hεc
  obtain ⟨hεc₁, hεc₂⟩ := le_min_iff.1 hεc'
  have hBe : (B.Kₘ.B₃ + 2) * K.nb.ε = B.Kₘ.B₃ * K.nb.ε + 2 * K.nb.ε := by ring
  obtain ⟨U₀, A₀, hU₀, hmv⟩ := hfm (hfc.mono (min_le_left _ _))
  obtain ⟨L⟩ := OperationFamily.HasThirdField.nonempty_thirdLink (S := S) hthird
  obtain ⟨-, -, hm₁, hm₂, -⟩ := hcha L (fun i ↦ C.toScales.toTorus (S.ℓ.Ω i)) (fun _ ↦ rfl) (C.toScales.toTorus S.pairSites₂) rfl
  obtain ⟨Zr, t, ht, hZr, ⟨Y₀, h₀, hbox⟩, hmove, h₂, hlink, hone⟩ := hfc.mono (min_le_right (ϑ₁ K) (min (η K / 2) (1 / 64)))
  obtain ⟨ϑf, hϑfe⟩ : ∃ ϑf : ℝ, ϑf = min (η K / 2) (1 / 64) := ⟨_, rfl⟩
  rw [← hϑfe] at ht hbox hmove hlink
  have hϑf₀ : 0 ≤ ϑf := by rw [hϑfe]; positivity
  have hϑfη : ϑf ≤ η K / 2 := by rw [hϑfe]; exact min_le_left _ _
  have hϑfε : ϑf ≤ K.nb.ε / 2 := by linarith only [hϑfη, hηε]
  have hϑf₁ : ϑf ≤ 1 / 64 := by rw [hϑfe]; exact min_le_right _ _
  have ht₀ : 0 ≤ t := hZr.nonneg
  have hρc : ρ K ≤ c₁ := by rw [hρe]; exact min_le_left _ _
  have hρε : A₁ * ρ K ≤ η K / 2 := by
    have h : ρ K ≤ η K / (2 * A₁) := by rw [hρe]; exact min_le_right _ _
    have h' : 2 * A₁ * ρ K ≤ η K := (le_div_iff₀' (by positivity)).1 h
    linarith only [h', show 2 * A₁ * ρ K = 2 * (A₁ * ρ K) by ring]
  -- the domains and the centres
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, -, -, -, -, hu₃, -⟩ := hg.outerStageDomains (D := S.D) hpst
  obtain ⟨hdom, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  rw [← hD₁] at hdom hgr
  have hcen : S.A.IsRealCentre K.nb.Kd K.nb.ε S.D S.centre := (S.hcentre S.D S.hD).1
  have q₃ := hcen.centre₃
  have q₂ := hcen.centre₂
  have q₁ := hcen.centre₁
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at q₃ q₂ q₁
  rw [← K.hKd] at H₁ H₂
  have hav {r' : ℝ} (hr' : G.IsLogRadius r') (e : r' = B.r) : fieldAverage C.toScales hr' S.n S.ℓ.ord_le S.centre.base = fieldAverage C.toScales B.hr S.n S.ℓ.ord_le S.centre.base := by
    subst e
    rfl
  -- the field of the base on the domain of the first link
  have hX₃ : S.Y₃ ∩ (S.ℓ.linkSupport ∪ S.ξ.region) ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X :=
    Finset.inter_subset_inter (CubeGrid.subset_enlargeSites _ 1 _) (Finset.union_subset_union_left S.ℓ.linkSupport_subset_supportPlus)
  obtain ⟨U', hU'⟩ : ∃ U' : GField G C.size, U' = (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1 := ⟨_, rfl⟩
  have hUU : SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X U' = SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base := by
    rw [hU']
    exact SupportField.restrict_restrict_extend Finset.Subset.rfl S.centre.base
  have hplaq : (S.A.h𝒳.chainNewSeq S.A.hL).PlaqDevLE (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X t U' := by
    have h : SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X U' ∈ regularFields (S.A.h𝒳.chainNewSeq S.A.hL) (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.A.𝔫.cubeTest.hG t := by
      rw [hUU]
      exact hZr.isReferenceField.mem_regularFields
    exact ((restrict_mem_regularFields_iff U').1 h).1
  have hax : ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X, ∀ m < (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x, (TransportRule.mean C.toScales S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG).chainStep S.A.𝔫.cubeTest.hr U' m x = 1 := by
    rw [hU']
    exact hZr.chainStep_eq_one
  -- the second and the third link
  have h₂₁ (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := H₂ hMc h𝔫 S.A.h𝒳 S.A.hL hdom ⟨he₁, hgr⟩ (ε := K.nb.ε) (η := η K) (ϑf := ϑf) (t := t) (ν := K.ν) (Z := S.centre) (U' := U') (h₂ := h₂) hε₀.le hεa hϑf₀ hϑf₁ ht₀
    (by linarith only [hεc₂, hBe, ht, hϑfε, hε₀]) hUU hplaq hax hlink hone hcen.regular₂ q₂ (hm₂ y hy) hcen.regular₁ q₁ (hm₁ y hy)
  -- the first link, whose transformation does not depend on the member
  have h₃₀ (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := H₁ hMc h𝔫 S.A.h𝒳 S.A.hL hgr hu₃ (ε := K.nb.ε) (ϑf := ϑf) (t := ρ K) (ν := K.ν) (Z := S.centre) (U₀ := U₀) (A₀ := A₀ (y * Complex.I)) (I := S.args (y * Complex.I)) (V₀ := Y₀) (h₀ := h₀)
    hε₀.le hεa (by linarith only [hεc₁, hBe, hε₀]) hϑf₀ hϑf₁ (hρ K).le hρc hcen.regular₃ q₃ hZr.isRegularCentre hZr.radius_le hZr.bound_eq (fun X hX hXY ↦ (hbox X hX hXY).1)
    (fun X hX hXY ↦ by exact (hav S.A.𝔫.cubeTest.hr h𝔫.r_eq) ▸ (hbox X hX hXY).2.1) (fun X hX hXY ↦ (hbox X hX hXY).2.2) hU₀ (hmv.isComplexMoveOn y hy).self_of_nhds
    (fun X hX hXY b hb ↦ by
      obtain ⟨F, hF, hFn, hFe⟩ := hmove y hy X hX hXY b hb
      exact ⟨F, hF, hFn, (S.A.h𝒳.glueBoxes_of_mem (W := fun X ↦ S.ℓ.boxPairBackgroundAt (S.op S.n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v (y * Complex.I)).F.pairConfig S.n)) (V := C.complexAverages (S.v (y * Complex.I)).F.pairConfig S.n) hX hb).trans hFe⟩)
    (fun b hb ↦ ⟨((S.hv.form_decay S.D S.hD S.s S.hs_mem y hy).1 b hb).1, ((S.hv.form_decay S.D S.hD S.s S.hs_mem y hy).1.le hb).trans ht₁⟩)
  have h₆ : 6 * ϑf ≤ (6 + A₂ * (B.Kₘ.B₃ + 2)) * K.nb.ε := by
    have h : 0 ≤ A₂ * (B.Kₘ.B₃ + 2) * K.nb.ε := by positivity
    linarith only [hϑfε, h, hε₀, show (6 + A₂ * (B.Kₘ.B₃ + 2)) * K.nb.ε = 6 * K.nb.ε + A₂ * (B.Kₘ.B₃ + 2) * K.nb.ε by ring]
  have h₁ : A₂ * (B.Kₘ.B₃ * K.nb.ε + t + ϑf) ≤ (6 + A₂ * (B.Kₘ.B₃ + 2)) * K.nb.ε := by
    have h : A₂ * (B.Kₘ.B₃ * K.nb.ε + t + ϑf) ≤ A₂ * ((B.Kₘ.B₃ + 2) * K.nb.ε) := mul_le_mul_of_nonneg_left (by linarith only [hBe, ht, hϑfε, hε₀]) hA₂₀.le
    linarith only [h, hε₀, show (6 + A₂ * (B.Kₘ.B₃ + 2)) * K.nb.ε = 6 * K.nb.ε + A₂ * ((B.Kₘ.B₃ + 2) * K.nb.ε) by ring]
  intro y hy
  obtain ⟨h₃, hi₃, hone₃⟩ := h₃₀ y hy
  obtain ⟨hi₂, hi₁⟩ := h₂₁ y hy
  exact ⟨h₃, h₂, hi₃.mono (by linarith only [hρε, hϑfη]) h₆, hi₂.mono le_rfl h₆, hi₁.mono le_rfl h₁, hone₃, hone⟩

/-- **The links of the plain chain as inputs of the comparison** (Core, `def:plain-chain`, `lem:chain-far`, "The domain of the third link"): there is a number `A₀`, which depends on the base of the operation only, such that for small couplings and a base with small constants the data of the three links of the plain chain along the family are moves of those of its centres of at most `ε`, and the averages of the fields of the centres are moves of those of the base of at most `A₀ε`, for the third link on the domain without the interiors of the components. -/
theorem forSmall_plainInputs [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) →
    letI 𝔟 := S.A.𝔫.toBoundaryParams
    letI Zp := S.plainCentre
    letI D₃ := S.A.h𝒳.newSeqOn 𝔟 S.A.hL S.Y₃
    letI D₂ := S.A.h𝒳.outerSeqOn 𝔟 S.A.hL S.Y₂
    letI W₃ := S.Y₃ ∩ (S.ℓ.linkSupport ∪ S.ξ.region)
    letI W₂ := S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)
    letI W₁ := S.ℓ.plainCut S.ξ.treated S.D.Y₁ ∩ S.ℓ.linkSupport
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, letI U := (S.v (y * Complex.I)).F.pairConfig
      D₃.IsPlainInput D₃ 𝔟.hr 𝔟.hG W₃ W₃ B.Kₘ.a₀v B.Kₘ.a₁v K.nb.Kd K.nb.ε K.nb.ε (A₀ * K.nb.ε) S.centre.base ((S.A.h𝒳.chainNewSeq S.A.hL).plainCentre 𝔟.hr Zp.base Zp.base Zp.field₃ Zp.radius Zp.bound)
        ((S.A.h𝒳.chainNewSeq S.A.hL).linkData (C.complexAverages U) 0 U) 1 ∧
      D₂.IsPlainInput D₂ 𝔟.hr 𝔟.hG W₂ W₂ B.Kₘ.a₀v B.Kₘ.a₁v K.nb.Kd K.nb.ε K.nb.ε (A₀ * K.nb.ε) S.centre.base (outerSeq[S.A.h𝒳, S.A.hL, 𝔟].plainCentre 𝔟.hr Zp.base Zp.field₃ Zp.field₂ Zp.radius Zp.bound)
        (outerSeq[S.A.h𝒳, S.A.hL, 𝔟].linkData (C.complexAverages U) 0 (S.A.h𝒳.plainFirst S.A.hL 𝔟 S.D Zp U)) 1 ∧
      S.seq.IsPlainInput (S.ℓ.labelSeqOn 𝔟 (S.ℓ.plainCut S.ξ.treated S.D.Y₁)) 𝔟.hr 𝔟.hG S.sites W₁ B.Kₘ.a₀v B.Kₘ.a₁v K.nb.Kd K.nb.ε K.nb.ε (A₀ * K.nb.ε) S.centre.base (S.ℓ.toDomainSeq.plainCentre 𝔟.hr Zp.base Zp.field₂ Zp.field₁ Zp.radius Zp.bound)
        (S.ℓ.toDomainSeq.linkData (C.complexAverages U) 0 (S.A.h𝒳.plainSecond S.A.hL 𝔟 S.D Zp U)) 1 := by
  obtain ⟨c₀, ϱ, A, hc₀, hA, H⟩ := B.hKₘ.exists_plainChain_members B.moved
  obtain ⟨c₁, A₁, hc₁, hA₁, H₁⟩ := B.hKₘ.exists_plainInput_cut_of_averages (Kd := B.Kd)
  have hA₀ : 0 < A := one_pos.trans_le hA
  have hA₁₀ : 0 < A₁ := one_pos.trans_le hA₁
  have hB₃ : 0 < B.Kₘ.B₃ := B.Kₘ.B₃_pos
  have ha₁ : 0 < B.Kₘ.a₁v := B.Kₘ.a₁v_pos
  obtain ⟨ϑ₁, hϑ₁, hcenF⟩ := forSmall_plainCentres B (ϑ := fun K ↦ min K.nb.ε 1) fun K ↦ lt_min K.hε.1 one_pos
  obtain ⟨ϑ₂, hϑ₂, hfamF⟩ := forSmall_firstFamily B (ρ := fun K ↦ K.nb.ε / A) fun K ↦ div_pos K.hε.1 hA₀
  refine ⟨1 + A₁ * (B.Kₘ.B₃ + 2), by positivity, fun K ↦ min (min (ϑ₁ K) (ϑ₂ K)) K.nb.ε, fun K ↦ lt_min (lt_min (hϑ₁ K) (hϑ₂ K)) K.hε.1,
    (((OperationFamily.forSmall_constants B ϱ (c₀ := min c₀ (min B.Kₘ.a₁v (c₁ / (B.Kₘ.B₃ + 2)))) (by positivity)).and hcenF).and hfamF).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨hMc, hϱ, hε⟩, hcen⟩, hfam⟩ hfc
  have h𝔫 := S.minimiserSetting hMc
  have hε₀ : 0 < K.nb.ε := K.hε.1
  obtain ⟨hε₁, hε'⟩ := le_min_iff.1 hε
  obtain ⟨hεa, hεc⟩ := le_min_iff.1 hε'
  have hεc' : (B.Kₘ.B₃ + 2) * K.nb.ε ≤ c₁ := (le_div_iff₀' (by linarith only [hB₃])).1 hεc
  have hBe : (B.Kₘ.B₃ + 2) * K.nb.ε = B.Kₘ.B₃ * K.nb.ε + 2 * K.nb.ε := by ring
  obtain ⟨⟨d₃, m₃⟩, ⟨d₂, m₂⟩, d₁, m₁⟩ := hcen (hfc.mono ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨U₀, A₀, hU₀, hmv⟩ := hfam (hfc.mono ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨Zr, t, ht, hZr, -⟩ := hfc.mono (min_le_right (min (ϑ₁ K) (ϑ₂ K)) K.nb.ε)
  have hAρ : A * (K.nb.ε / A) = K.nb.ε := mul_div_cancel₀ K.nb.ε hA₀.ne'
  have hϑε : min K.nb.ε 1 ≤ K.nb.ε := min_le_left _ _
  have hϑ₀ : 0 ≤ min K.nb.ε 1 := (lt_min hε₀ one_pos).le
  -- the domains
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  obtain ⟨hdom, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  rw [← hD₁] at hdom hgr
  rw [← K.hKd] at H H₁
  obtain ⟨-, -, -, v₃, v₂, v₁⟩ := H hMc hϱ h𝔫 S.A.h𝒳 S.A.hL hdom ⟨he₁, hgr⟩ (Z := S.centre) (ε := K.nb.ε) hε₀ hε₁ d₃ d₂ d₁ (U := fun z ↦ (S.v z).F.pairConfig) (U₀ := U₀) (A₀ := A₀) (ρ := K.nb.ε / A) (div_pos hε₀ hA₀).le hAρ.le hU₀ hmv
  -- the centres
  have e₀ : S.A.𝔫.toBoundaryParams.a₀v = B.Kₘ.a₀v := h𝔫.a₀v_eq
  have e₁ : S.A.𝔫.toBoundaryParams.a₁v = B.Kₘ.a₁v := h𝔫.a₁v_eq
  have q₃ := S.A.h𝒳.isCentreAt_plainFirst S.A.hL S.A.𝔫.toBoundaryParams K.nb.Kd K.nb.ε S.D S.centre
  have q₂ := S.A.h𝒳.isCentreAt_plainSecond S.A.hL S.A.𝔫.toBoundaryParams K.nb.Kd K.nb.ε S.D S.centre
  have q₁ := S.A.h𝒳.isCentreAt_plainThird S.A.hL S.A.𝔫.toBoundaryParams K.nb.Kd K.nb.ε S.D S.centre
  rw [e₀, e₁] at q₃ q₂ q₁
  -- a move in the trivial gauge
  have hone {i : ℕ} (hi : i ≤ C.k) {D' : Site C.size → G.carrier} (hD' : D' = 1) {E : Finset (Fin 4 × Site (C.cellNum i))} {V : Config N (C.cellNum i)} (h : G.IsMoveOn E ((Data.averages S.A.𝔫.cubeTest.hr S.centre.base).toComplex i) (min K.nb.ε 1) V) :
      G.IsMoveOn E (((Data.averages S.A.𝔫.cubeTest.hr S.centre.base).gauge D').toComplex i) ((1 + A₁ * (B.Kₘ.B₃ + 2)) * K.nb.ε) V := by
    intro b hb
    obtain ⟨Q, hQ, hQn, hQe⟩ := h b hb
    have hb₁ : 0 ≤ A₁ * (B.Kₘ.B₃ + 2) * K.nb.ε := by positivity
    refine ⟨Q, hQ, hQn.trans (by linarith only [hϑε, hb₁, show (1 + A₁ * (B.Kₘ.B₃ + 2)) * K.nb.ε = K.nb.ε + A₁ * (B.Kₘ.B₃ + 2) * K.nb.ε by ring]), hQe.trans ?_⟩
    have hgauge : (Data.averages S.A.𝔫.cubeTest.hr S.centre.base).gauge D' i b.1 b.2 = Data.averages S.A.𝔫.cubeTest.hr S.centre.base i b.1 b.2 := Data.gauge_apply_eq_self _ hi (by rw [hD']; rfl) (by rw [hD']; rfl)
    exact congrArg (fun g : G.carrier ↦ expU (Complex.I • Q) * (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) hgauge.symm
  -- the base on the cut domain
  have hX₃ : S.ℓ.plainCut S.ξ.treated S.D.Y₁ ∩ S.ℓ.linkSupport ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X :=
    Finset.inter_subset_inter ((Finset.sdiff_subset.trans (hdom.subset₁₂.trans ((CubeGrid.subset_enlargeSites _ 1 _).trans hdom.second))).trans (CubeGrid.subset_enlargeSites _ 1 _)) (S.ℓ.linkSupport_subset_supportPlus.trans Finset.subset_union_left)
  obtain ⟨U', hU'⟩ : ∃ U' : GField G C.size, U' = (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1 := ⟨_, rfl⟩
  have hplaq : (S.A.h𝒳.chainNewSeq S.A.hL).PlaqDevLE (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X t U' := by
    have h : SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X U' ∈ regularFields (S.A.h𝒳.chainNewSeq S.A.hL) (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.A.𝔫.cubeTest.hG t := by
      rw [hU', SupportField.restrict_restrict_extend Finset.Subset.rfl S.centre.base]
      exact hZr.isReferenceField.mem_regularFields
    exact ((restrict_mem_regularFields_iff U').1 h).1
  have hΩ (j : ℕ) : S.ℓ.toDomainSeq.Ω j ⊆ (S.A.h𝒳.chainNewSeq S.A.hL).Ω j := fun x hx ↦ by
    rw [AreSmallOld.chainNewSeq_Ω]
    exact chainOldΩ_subset_chainNewΩ j (S.A.h𝒳.Ω_subset_chainOldΩ j hx)
  have hΩ₁ (j : ℕ) : S.seq.Ω j ⊆ (S.A.h𝒳.chainNewSeq S.A.hL).Ω j := (DomainSeq.localisedSeq_Ω_subset j).trans (hΩ j)
  have hsc (x : Site C.size) : S.seq.toDomSeq.sc x ≤ (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x :=
    ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff x _).1 ((S.A.h𝒳.chainNewSeq S.A.hL).mem_toDomSeq_Ω.2 (hΩ₁ _ (S.seq.mem_toDomSeq_Ω.1 ((S.seq.toDomSeq.mem_iff x _).2 le_rfl))))
  have hax : ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X, ∀ m < (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x, (TransportRule.mean C.toScales S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG).chainStep S.A.𝔫.cubeTest.hr U' m x = 1 := by
    rw [hU']
    exact hZr.chainStep_eq_one
  have hUU : SupportField.restrict (S.ℓ.plainCut S.ξ.treated S.D.Y₁ ∩ S.ℓ.linkSupport) U' = SupportField.restrict (S.ℓ.plainCut S.ξ.treated S.D.Y₁ ∩ S.ℓ.linkSupport) S.centre.base := by
    rw [hU']
    exact SupportField.restrict_restrict_extend hX₃ S.centre.base
  intro y hy
  refine ⟨⟨d₃, q₃, fun i hi ↦ hone hi rfl (m₃ i hi), fun i hi ↦ (v₃ y hy i hi).mono Finset.Subset.rfl hAρ.le⟩, ⟨d₂, q₂, fun i hi ↦ hone hi rfl (m₂ i hi), fun i hi ↦ (v₂ y hy i hi).mono Finset.Subset.rfl hAρ.le⟩, ?_⟩
  have h₁ := H₁ hMc h𝔫 S.A.h𝒳 S.A.hL hdom ⟨he₁, hgr⟩ (ε := K.nb.ε) (η := K.nb.ε) (t := t) (ϑ := min K.nb.ε 1) (U := S.centre.base) (U' := U') hε₀.le hεa hZr.nonneg hϑ₀ (min_le_right _ _) (by linarith only [hεc', hBe, ht, hϑε])
    d₁ q₁ (fun i hi ↦ (v₁ y hy i hi).mono Finset.Subset.rfl hAρ.le) hUU (hplaq.mono hΩ hX₃ le_rfl) (fun x hx m hm ↦ hax x (hX₃ hx) m (hm.trans_le (hsc x))) m₁
  refine h₁.mono le_rfl ?_
  have h : A₁ * (B.Kₘ.B₃ * K.nb.ε + t + min K.nb.ε 1) ≤ A₁ * ((B.Kₘ.B₃ + 2) * K.nb.ε) := mul_le_mul_of_nonneg_left (by linarith only [hBe, ht, hϑε]) hA₁₀.le
  linarith only [h, hε₀, show (1 + A₁ * (B.Kₘ.B₃ + 2)) * K.nb.ε = K.nb.ε + A₁ * ((B.Kₘ.B₃ + 2) * K.nb.ε) by ring]

end CoreLean.WilsonLoop

end
