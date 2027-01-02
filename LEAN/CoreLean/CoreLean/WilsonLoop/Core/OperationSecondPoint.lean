module

public import CoreLean.WilsonLoop.Core.OperationArgumentLinks

/-!
# The second link at an argument of an operation

Core, `prop:second-configuration`, `lem:second-pair-frame`, `lem:chain-link`: the maps of the first two links, which are chosen once for a stage, give at every argument of the two links the second configuration with its input and its frame near the old region. The argument is a pair of the family or the gauge field itself.

* `OperationSetting.IsArgumentChain.areConfigDomains`: the domains of the two links.
* `Label.AreSmallOld.IsSecondPairFrame.mono`: the frame with a larger constant.
* `exists_secondPoint`: **the clauses of the second link at an argument**.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom Cubes Label Label.TermPieceChain PairConcrete SequenceAverages SequenceIndex RetainedSmallField Transports Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The domains of the two links of a stage** (Core, `def:chain-pair`, `lem:reduced-regions`): `Y₂` and `Y₃` are unions of components with the cubes around them, and the cubes which touch `Y₂` lie in `Y₃`. -/
theorem OperationSetting.IsArgumentChain.areConfigDomains {S : OperationSetting G K T f c ϖ a C n} {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G}
    (hA : S.IsArgumentChain Cb 𝒟 Yp fc) (hR : 8 ≤ C.R n) {D : S.t.1.label.ChainDomains} (hD : D ∈ 𝒟) : S.t.1.label.AreConfigDomains S.ξ.treated S.t.1.label.linkSupport D.Y₂ D.Y₃ := by
  obtain ⟨-, hY₂, hY₃, hY₄, hu₂, hu₃, -⟩ := (S.isPieceGeometry hR).outerStageDomains (D := D) (hA.stage D hD).1
  have hY₂₀ : D.Y₂.Nonempty := by
    obtain ⟨d, hd⟩ := hA.nonempty
    obtain ⟨x, hx⟩ : ((C.pi n S.t.1.label.ord_le).unionSites (pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)).Nonempty := CubeGrid.unionSites_nonempty.2 ⟨d, subset_pieceBase hd⟩
    have hx₁ : x ∈ S.A.Y₁ := by
      rw [S.hY₁]
      exact CubeGrid.subset_enlargeSites _ 1 _ hx
    exact CubeGrid.unionSites_nonempty.1 ⟨x, hY₂ hx₁⟩
  have hY₂₃ : D.Y₂ ⊆ D.Y₃ := fun d hd ↦ by
    have hc : (C.pi n S.t.1.label.ord_le).centre d ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ := CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
    have hc' : (C.pi n S.t.1.label.ord_le).cubeOf ((C.pi n S.t.1.label.ord_le).centre d) ∈ D.Y₃ := CubeGrid.mem_unionSites.1 (hY₃ (CubeGrid.subset_enlargeSites _ 1 _ hc))
    rwa [CubeGrid.cubeOf_centre] at hc'
  exact ⟨⟨hY₂₀, hu₂⟩, ⟨hY₂₀.mono hY₂₃, hu₃⟩, hY₃, rfl⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The frame of the second configuration near the old region with a larger constant** (Core, `lem:second-pair-frame`), and with another bound `s₂'` of the sources, which matters only if the domain of the link is not empty. -/
theorem Label.AreSmallOld.IsSecondPairFrame.mono {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {U : GField G C.size}
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A y : Form1 N C.size} {θ : Site C.size → ℝ} {B₀ : FlowBase N C.toScales} {β k k' t τ₀ ς s₂ s₂' sh : ℝ} (H : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ y B₀ β k t τ₀ ς s₂ sh) (hk : k ≤ k') (ht : 0 ≤ t) (hτ₀ : 0 ≤ τ₀) (hς : 0 ≤ ς)
    (hs₂ : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, s₂ = s₂' ∧ 0 ≤ s₂')
    (hsh : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) → 0 ≤ sh) :
    h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ y B₀ β k' t τ₀ ς s₂' sh := by
  have hr : 0 ≤ C.spacing (P.oldOrder n) / C.spacing n := (div_pos (C.spacing_pos _) (C.spacing_pos _)).le
  have hnear : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
      k * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)) ≤ k' * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)) := fun x hx hx' ↦
    mul_le_mul_of_nonneg_right hk (add_nonneg (hsh x hx hx') (mul_nonneg hς hr))
  have htς : k * (t + ς) ≤ k' * (t + ς) := mul_le_mul_of_nonneg_right hk (add_nonneg ht hς)
  exact {
    gauge_eq := H.gauge_eq
    form_mem := H.form_mem
    field_eq_one := H.field_eq_one
    form_eq_zero := H.form_eq_zero
    isUnitBoundAt := fun x hx hx' ↦ (H.isUnitBoundAt x hx hx').mono (hnear x hx hx') (hnear x hx hx')
    unitNorm_add_unitHolder_le := fun x hx hx' ↦ (H.unitNorm_add_unitHolder_le x hx hx').trans (hnear x hx hx')
    hs_plaq_sub_one_le := fun x μ ν hx z hz ↦ (H.hs_plaq_sub_one_le x μ ν hx z hz).trans (mul_le_mul_of_nonneg_right htς (sq_nonneg _))
    norm_current_le := fun b hb z hz ↦ (H.norm_current_le b hb z hz).trans (div_le_div_of_nonneg_right htς (pow_pos (DomainSeq.spacingAt_pos _ z) 3).le)
    entry := fun F₀ γ₀ hF₀ hγ₀ ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := H.entry F₀ γ₀ hF₀ hγ₀
      have hle : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, k * (γ₀ + s₂) ≤ k' * (γ₀ + s₂') := fun x hx ↦ by
        obtain ⟨e₁, e₂⟩ := hs₂ x hx
        rw [← e₁] at e₂ ⊢
        have hγ : 0 ≤ γ₀ := (hγ₀ x hx).nonneg (mem_singleton_self x) hx
        exact mul_le_mul_of_nonneg_right hk (add_nonneg hγ e₂)
      exact ⟨h₁, fun x hx ↦ (h₂ x hx).mono_const (hle x hx), fun x hx ↦ (h₃ x hx).mono_const (hle x hx)⟩
    unitNorm_le := fun x hx ↦ by
      obtain ⟨h₁, h₂⟩ := hs₂ x hx
      rw [← h₁] at h₂ ⊢
      exact (H.unitNorm_le x hx).trans (mul_le_mul_of_nonneg_right hk (add_nonneg (add_nonneg hτ₀ hς) h₂)) }

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The logarithm of a product of three exponentials at a bond** (Core, `lem:product`, `lem:chain-link`): if `e^{ia₀A} = e^{ia₀A₁}e^{ia₀A₂}e^{ia₀A₃}`, the three fields are small, and `A` is at most four times their sum, then `A` is the form of the product. -/
theorem eq_movedForm_movedForm {S : Scales} {A A₁ A₂ A₃ : Form1 N S.size} {μ : Fin 4} {x : Site S.size} (h₁ : S.spacing 0 * ‖A₁ μ x‖ ≤ 1 / 10000) (h₂ : S.spacing 0 * ‖A₂ μ x‖ ≤ 1 / 10000) (h₃ : S.spacing 0 * ‖A₃ μ x‖ ≤ 1 / 10000)
    (hA : S.spacing 0 * ‖A μ x‖ ≤ 4 * (S.spacing 0 * (‖A₁ μ x‖ + ‖A₂ μ x‖ + ‖A₃ μ x‖)))
    (h : expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x) = expU ((Complex.I * (S.spacing 0 : ℂ)) • A₁ μ x) * expU ((Complex.I * (S.spacing 0 : ℂ)) • A₂ μ x) * expU ((Complex.I * (S.spacing 0 : ℂ)) • A₃ μ x)) :
    A μ x = movedForm (S.spacing 0) A₁ (movedForm (S.spacing 0) A₂ A₃) μ x := by
  have ha : 0 < S.spacing 0 := S.spacing_pos 0
  have hp : S.spacing 0 * ‖movedForm (S.spacing 0) A₂ A₃ μ x‖ ≤ 2 * (1 / 10000 + 1 / 10000) :=
    mul_norm_movedForm_le (S := S) (a := S.spacing 0) le_rfl h₂ h₃ (by norm_num) (by norm_num)
  have hq : S.spacing 0 * ‖movedForm (S.spacing 0) A₁ (movedForm (S.spacing 0) A₂ A₃) μ x‖ ≤ 2 * (1 / 10000 + 2 * (1 / 10000 + 1 / 10000)) :=
    mul_norm_movedForm_le (S := S) (a := S.spacing 0) le_rfl h₁ hp (by norm_num) (by norm_num)
  have hl : S.spacing 0 * ‖A μ x‖ ≤ 4 * (3 / 10000) := by
    rw [mul_add, mul_add] at hA
    linarith only [hA, h₁, h₂, h₃]
  have hlog : ∀ X : Matrix (Fin N) (Fin N) ℂ, S.spacing 0 * ‖X‖ ≤ 4 * (3 / 10000) →
      (-Complex.I) • LogM ((expU ((Complex.I * (S.spacing 0 : ℂ)) • X) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = (S.spacing 0 : ℂ) • X := fun X hX ↦ by
    rw [mul_smul]
    refine neg_I_smul_LogM_expU ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    linarith only [hX, Real.log_two_gt_d9]
  have hexp : expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x) = expU ((Complex.I * (S.spacing 0 : ℂ)) • movedForm (S.spacing 0) A₁ (movedForm (S.spacing 0) A₂ A₃) μ x) := by
    rw [h, expU_movedForm (S := S) (h₁.trans_lt (by norm_num)) (hp.trans_lt (by norm_num)), expU_movedForm (S := S) (h₂.trans_lt (by norm_num)) (h₃.trans_lt (by norm_num)), mul_assoc]
  have hkey : (S.spacing 0 : ℂ) • A μ x = (S.spacing 0 : ℂ) • movedForm (S.spacing 0) A₁ (movedForm (S.spacing 0) A₂ A₃) μ x :=
    (hlog (A μ x) hl).symm.trans ((congrArg (fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ (-Complex.I) • LogM (u : Matrix (Fin N) (Fin N) ℂ)) hexp).trans (hlog (movedForm (S.spacing 0) A₁ (movedForm (S.spacing 0) A₂ A₃) μ x) (hq.trans (by norm_num))))
  exact smul_right_injective (Matrix (Fin N) (Fin N) ℂ) (Complex.ofReal_ne_zero.2 ha.ne') hkey

/-- **The second link at an argument of an operation** (Core, `prop:second-configuration`, `lem:second-pair-frame`, `lem:chain-link`): let `m` be maps of the first two links, and let `(B₀, 𝔄, A)` be an argument of both links with the transformation `g` of the base for the refinement and with the number `ς`. Then the maps give the conclusions of the second link with its input, the frame of the second configuration near the old region, and the field `𝒜` is the logarithm of the product of the three exponentials on every bond. The constants `C₂₈` and `C₄₀` of the operation are at least numbers which depend on the other constants only. -/
theorem exists_secondPoint [ConnectedSpace G.carrier] (B : OperationBase G) (ν : OperationConstants G B → LinkNumbers (N := N)) :
    ∃ C₄₀ : OperationConstants G B → ℝ, ∀ K : OperationConstants G B, (ν K.sizeFree).C₂₈ ≤ K.m.C₂₈ → C₄₀ K.sourceFree ≤ K.m.C₄₀ →
      ∀ ⦃T : ThresholdData⦄ ⦃f c ϖ : ℝ⦄ ⦃a : StepNumbers⦄ ⦃C : CubeSystem⦄ ⦃n : ℕ⦄ (S : OperationSetting G K T f c ϖ a C n) {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G}, S.IsArgumentChain Cb 𝒟 Yp fc → 8 ≤ C.R n →
      ∀ D ∈ 𝒟, ∀ {ε t tΛ τ₀ ς : ℝ} {m : S.LinkMaps}, 0 ≤ ε → 0 ≤ tΛ → S.IsLinkMaps fc D (ν K.sizeFree) ε t tΛ m →
        S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) t →
        S.A.h𝒳.IsSecondCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₂ S.A.centre.box m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t tΛ → C.M * ς ≤ (ν K.sizeFree).ϑ₄ →
      ∀ {B₀ : FlowBase N C.toScales} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 A' : Form1 N C.size} {A : S.t.1.label.ChainArguments N},
        S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (ν K.sizeFree).C₃ t τ₀ ε (ν K.sizeFree).ϑ₁ B₀ 𝔄 A' A →
        S.A.h𝒳.IsSecondArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ tΛ ((ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ς B₀ g 𝔄 A (m.firstGauge D B₀ 𝔄 A.form₃) →
        (∀ x, ‖(B₀.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀ ∧ ‖(g x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀) →
        0 ≤ ς ∧
        S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ t τ₀ ς B₀ 𝔄 A m.h₀ m.v m.A₀ m.θ
          (S.t.1.label.referenceTransform (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size S.A.centre.box A.config) (m.firstForm B₀ 𝔄 A.form₃) (m.firstGauge D B₀ 𝔄 A.form₃) m.χ₂ (m.secondData D B₀ g 𝔄 A) (m.secondTransform D B₀ 𝔄 A)
          (m.𝒜₂ (m.secondData D B₀ g 𝔄 A)) (m.E₂ (m.secondData D B₀ g 𝔄 A)) (m.υ₂ (m.secondData D B₀ g 𝔄 A)) (m.y₂ (m.secondFlow (m.secondData D B₀ g 𝔄 A))) (m.g₂ (m.secondFlow (m.secondData D B₀ g 𝔄 A)))
          (S.A.h𝒳.secondGauge S.A.hL S.A.𝔫 D.Y₂ m.𝒜₂ m.E₂ m.υ₂ m.g₂ (m.secondData D B₀ g 𝔄 A) (m.secondTransform D B₀ 𝔄 A)) ∧
        S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ ς B₀ 𝔄 A (m.firstForm B₀ 𝔄 A.form₃) (m.firstGauge D B₀ 𝔄 A.form₃) (m.secondData D B₀ g 𝔄 A) ∧
        S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν D.Y₂ (S.A.centre.chainOf S.ξ.treated fc).base K.m.C₄₀ t τ₀ ς m.v m.A₀ B₀ (m.𝒜₂ (m.secondData D B₀ g 𝔄 A)) (m.E₂ (m.secondData D B₀ g 𝔄 A)) (m.y₂ (m.secondFlow (m.secondData D B₀ g 𝔄 A))) (m.secondTransform D B₀ 𝔄 A) ∧
        (∀ b ∈ bondsIn (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X, m.𝒜₂ (m.secondData D B₀ g 𝔄 A) b.1 b.2 =
          movedForm (C.spacing 0) (scaleForm (fun x ↦ (m.χ₂ x : ℂ)) (m.secondData D B₀ g 𝔄 A).outer) (movedForm (C.spacing 0) (m.secondData D B₀ g 𝔄 A).inner (m.secondData D B₀ g 𝔄 A).fluctuation) b.1 b.2) ∧
        S.A.h𝒳.IsNearOneOutside S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) K.m.C₄₀ 𝔄 A.form₃ (m.secondTransform D B₀ 𝔄 A) := by
  have hδ (K : OperationConstants G B) : 0 ≤ K.ν.rate := K.hν.2.2.1
  have hβ₀ (K : OperationConstants G B) : 0 < K.ν.βd := by rw [K.hν.2.2.2.2]; exact B.hβd.1
  have hβ₁ (K : OperationConstants G B) : K.ν.βd ≤ 1 := by rw [K.hν.2.2.2.2]; exact B.hβd.2.le
  have H (K : OperationConstants G B) := exists_isSecondPairFrame (G := G) B.L (ν := K.ν) (hδ K) (hβ₁ K) (β := K.ν.βd) (hβ₀ K) le_rfl (Cfl := K.m.Cfl) K.hcol.nonneg K.m.Cβ (ϑ₄ := (ν K.sizeFree).ϑ₄) (C₂₈ := (ν K.sizeFree).C₂₈) (ν K.sizeFree).one_le.2.2.1 (ν K.sizeFree).small
  refine ⟨fun K ↦ max (H K).choose (ν K.sizeFree).K₁, fun K hC₂₈ hC₄₀ T f c ϖ a C n S Cb 𝒟 Yp fc hA hR D hD ε t tΛ τ₀ ς m hε htΛ hm hZ hZ₂ hMς B₀ g 𝔄 A' A hA₁ hA₂ hg ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℝ, k₀ = (H K.sourceFree).choose := ⟨_, rfl⟩
  have hk₁ : 1 ≤ k₀ := hk₀ ▸ (H K.sourceFree).choose_spec.1
  have hC₄₀' : k₀ ≤ K.m.C₄₀ := hk₀ ▸ (le_max_left _ _).trans hC₄₀
  have hK₁ : (ν K.sizeFree).K₁ ≤ K.m.C₄₀ := (le_max_right (H K.sourceFree).choose (ν K.sizeFree).K₁).trans hC₄₀
  have hdom : S.t.1.label.AreConfigDomains S.ξ.treated S.t.1.label.linkSupport D.Y₂ D.Y₃ := hA.areConfigDomains hR hD
  -- the numbers
  have hM : (1 : ℝ) ≤ C.M := C.one_le_cast_M
  have hM₀ : (0 : ℝ) < C.M := one_pos.trans_le hM
  have ht : 0 ≤ t := hZ.nonneg
  have hτ₀ : 0 ≤ τ₀ := hA₁.nonneg
  have hB₈ : 0 ≤ K.B₈ := zero_le_one.trans K.hfree.one_le
  have hC₂₄ : 0 ≤ (ν K.sizeFree).C₂₄ := zero_le_one.trans (ν K.sizeFree).one_le.2.1
  have hC₂₈' : 1 ≤ (ν K.sizeFree).C₂₈ := (ν K.sizeFree).one_le.2.2.1
  have he₁ : 0 ≤ (ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * ε := mul_nonneg (mul_nonneg hC₂₄ (pow_nonneg hM₀.le 7)) hε
  have he₂ : 0 ≤ 32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB₈) (pow_nonneg hM₀.le 7)) hε
  obtain ⟨m₃, m₂, hm₃, hm₃₀, hm₂₀, hm₂, hle⟩ := hA₂.exists_le
  have hς : 0 ≤ ς := by linarith only [hle, ht, hτ₀, htΛ, hm₃₀, hm₂₀, he₁, he₂]
  have hτς : τ₀ ≤ ς := by linarith only [hle, ht, htΛ, hm₃₀, hm₂₀, he₁, he₂]
  have hO := hm.secondOutput τ₀ ς B₀ g 𝔄 A' A hA₁ hA₂ hMς
  have hMς₀ : 0 ≤ C.M * ς := mul_nonneg hM₀.le hς
  refine ⟨hς, ?_, ?_, ?_, ?_, ?_⟩
  · -- the output with the constant `C₂₈` of the operation
    exact { hO with
      source := hO.source.mono hC₂₈ hς
      frame := hO.frame.mono (mul_le_mul_of_nonneg_right hC₂₈ hς) (mul_le_mul_of_nonneg_right hC₂₈ hMς₀)
      firstFrame := hO.firstFrame.mono hC₂₈ hς hτ₀
      unitNorm_le := fun X hX hXY x hx ↦ (hO.unitNorm_le X hX hXY x hx).trans (mul_le_mul_of_nonneg_right hC₂₈ hς) }
  · -- the input
    exact {
      base_nonneg := hτ₀
      isReferenceField := hZ₂.isReferenceField
      isBaseRep := hA₁.isFlowBase.isBaseRep
      config_eq := rfl
      form_eq := rfl
      fluctuation_eq := rfl
      outer_eq := rfl
      norm_gauge_le := fun x _ ↦ (hg x).1.trans hτς
      norm_second_gauge_le := fun x _ ↦ (hg x).2.trans hτς
      move_mem := hA₁.fluctuation_mem
      exists_le := ⟨m₃, m₂, hm₃, hm₃₀, hm₂₀, hm₂, by linarith only [hle, htΛ, he₁, he₂]⟩ }
  · -- the frame near the old region
    refine ⟨hm.boxes.gauge_mem, fun x hx ↦ secondTransform_of_mem hx, fun θ' hθ' s₂ sh h512 hs₂ hsh ↦ ?_⟩
    have hk₀' : 0 < k₀ := one_pos.trans_le hk₁
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, k₀ * s ≤ K.m.C₄₀ * s₂ ∧ ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y, s = s₂ ∧ 0 ≤ s₂ := by
      rcases (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y.eq_empty_or_nonempty with h₀ | ⟨x, hx⟩
      · refine ⟨K.m.C₄₀ * s₂ / k₀, (mul_div_cancel₀ (K.m.C₄₀ * s₂) hk₀'.ne').le, fun x hx ↦ ?_⟩
        rw [h₀] at hx
        exact absurd hx (notMem_empty x)
      · have h₂ : 0 ≤ s₂ := LocalisedSetting.linkSource_nonneg.trans (hs₂ x hx)
        exact ⟨s₂, mul_le_mul_of_nonneg_right hC₄₀' h₂, fun _ _ ↦ ⟨rfl, h₂⟩⟩
    have hQ : 0 ≤ 512 * (C.L : ℝ) ^ 2 * √N := by positivity
    have h512' : 512 * (C.L : ℝ) ^ 2 * √N * (t + τ₀ + k₀ * s) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith only [hs]) hQ).trans h512
    have hF : S.A.h𝒳.IsSecondPairFrame S.A.hL S.A.𝔫 D.Y₂ (S.A.centre.chainOf S.ξ.treated fc).base m.v m.A₀ θ' (m.y₂ (m.secondFlow (m.secondData D B₀ g 𝔄 A))) B₀ K.ν.βd k₀ t τ₀ ς s sh := by
      rw [hk₀] at h512' ⊢
      exact (H K.sourceFree).choose_spec.2 (C := C) S.hCL (n := n) (ℓ := S.t.1.label) (P := S.op n) (𝒳 := S.ξ.treated) (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (𝔫 := S.A.𝔫) (Y := D.Y₃) (Y₂ := D.Y₂) (Wp := S.t.1.label.linkSupport) S.one_le S.lt hdom htΛ (add_nonneg he₁ he₂) hZ₂ hm.boundary_cutoff hm.boxes hm.hole hA₁ hA₂ hMς rfl
        hO.linkArgument hO.chainLink hO.collarFlow hO.firstFrame hθ' h512' (fun x hx ↦ (hs₂ x hx).trans (hs' x hx).1.ge) hsh
    exact hF.mono hC₄₀' ht hτ₀ hς hs' fun x hx hx' ↦ LocalisedSetting.linkSource_nonneg.trans (hsh x hx (siteNbhd_mono (Finset.Subset.refl (S.t.1.label.chainNbhd (S.op n).toOperationParams S.ξ.treated 2)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hx'))
  · -- the field `𝒜` is the logarithm of the product
    intro b hb
    have ha := C.spacing_pos 0
    have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.pos N)
    have hCς : (ν K.sizeFree).C₂₈ * ς ≤ 1 / 200000 := by
      have h₁ : (ν K.sizeFree).C₂₈ * ς ≤ (ν K.sizeFree).C₂₈ * (ν K.sizeFree).ϑ₄ := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hς hM).trans hMς) (zero_le_one.trans hC₂₈')
      have h₂ : (ν K.sizeFree).C₂₈ * (ν K.sizeFree).ϑ₄ ≤ N * ((ν K.sizeFree).C₂₈ * (ν K.sizeFree).ϑ₄) := le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hC₂₈') (ν K.sizeFree).pos.2.le) hN
      linarith only [h₁, h₂, (ν K.sizeFree).small]
    have hςs : ς ≤ 1 / 200000 := (le_mul_of_one_le_left hς hC₂₈').trans hCς
    have hsmall := hA₂.norm_le b hb
    have n₁ : 0 ≤ C.spacing 0 * ‖B₀.form b.1 b.2‖ := mul_nonneg ha.le (norm_nonneg _)
    have n₂ : 0 ≤ C.spacing 0 * ‖𝔄 b.1 b.2‖ := mul_nonneg ha.le (norm_nonneg _)
    have n₃ : 0 ≤ C.spacing 0 * ‖A.form₃ b.1 b.2‖ := mul_nonneg ha.le (norm_nonneg _)
    have n₄ : 0 ≤ C.spacing 0 * ‖(m.secondData D B₀ g 𝔄 A).outer b.1 b.2‖ := mul_nonneg ha.le (norm_nonneg _)
    have hsum : C.spacing 0 * ‖B₀.form b.1 b.2‖ + C.spacing 0 * ‖𝔄 b.1 b.2‖ + C.spacing 0 * ‖A.form₃ b.1 b.2‖ + C.spacing 0 * ‖(m.secondData D B₀ g 𝔄 A).outer b.1 b.2‖ ≤ ς := by
      rw [← mul_add, ← mul_add, ← mul_add]
      exact hsmall
    -- the three fields on the bond
    have hy : C.spacing 0 * ‖(m.secondData D B₀ g 𝔄 A).fluctuation b.1 b.2‖ ≤ 1 / 10000 := by
      by_cases hbY : b ∈ bondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).Y
      · refine ((mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ b.2).le b.1)).trans ((hO.firstFrame.isFormBoundAt b.2 (mem_bondsIn.1 hbY).1).1.trans ?_)
        linarith only [hCς]
      · have h₃ := hO.firstConfig.norm_form_le b (bondsIn_mono (secondSetting_X_subset_firstSetting_X hdom.enlargeSites_subset) hb) hbY
        rw [mul_add] at h₃
        change C.spacing 0 * ‖m.firstForm B₀ 𝔄 A.form₃ b.1 b.2‖ ≤ 1 / 10000
        linarith only [h₃, hsum, n₁, n₂, n₃, n₄, hςs]
    have hi : C.spacing 0 * ‖(m.secondData D B₀ g 𝔄 A).inner b.1 b.2‖ ≤ 1 / 10000 :=
      ((mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le n)) (norm_nonneg _)).trans
        (hO.frame.mul_norm_innerForm_le (mul_nonneg (zero_le_one.trans hC₂₈') hς) (fun x hx ↦ secondForm_eq_zero hx) b.1 b.2)).trans (by linarith only [hCς])
    have hχ : ‖(m.χ₂ b.2 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hm.cutoff.mem_Icc b.2).1]
      exact (hm.cutoff.mem_Icc b.2).2
    have ho : C.spacing 0 * ‖(m.χ₂ b.2 : ℂ) • (m.secondData D B₀ g 𝔄 A).outer b.1 b.2‖ ≤ 1 / 10000 := by
      rw [norm_smul]
      have h₁ : C.spacing 0 * (‖(m.χ₂ b.2 : ℂ)‖ * ‖(m.secondData D B₀ g 𝔄 A).outer b.1 b.2‖) ≤ C.spacing 0 * ‖(m.secondData D B₀ g 𝔄 A).outer b.1 b.2‖ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hχ) ha.le
      linarith only [h₁, hsum, n₁, n₂, n₃, hςs]
    have hmove : C.spacing 0 * ‖m.𝒜₂ (m.secondData D B₀ g 𝔄 A) b.1 b.2‖ ≤ 4 * (C.spacing 0 * (‖(m.χ₂ b.2 : ℂ) • (m.secondData D B₀ g 𝔄 A).outer b.1 b.2‖ + ‖(m.secondData D B₀ g 𝔄 A).inner b.1 b.2‖ + ‖(m.secondData D B₀ g 𝔄 A).fluctuation b.1 b.2‖)) := hO.chainLink.norm_move_le b hb
    exact eq_movedForm_movedForm (S := C.toScales) (A₁ := scaleForm (fun x ↦ (m.χ₂ x : ℂ)) (m.secondData D B₀ g 𝔄 A).outer) (A₂ := (m.secondData D B₀ g 𝔄 A).inner) (A₃ := (m.secondData D B₀ g 𝔄 A).fluctuation) (A := m.𝒜₂ (m.secondData D B₀ g 𝔄 A)) (μ := b.1) (x := b.2) ho hi hy hmove (hO.chainLink.expU_move b hb)
  · -- the transformation `h` away from the components
    obtain ⟨m₄, hm₄, hs₄, hle₄⟩ := hA₁.exists_le
    have hF : S.A.h𝒳.IsFirstOutput S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) (ν K.sizeFree).K₁ ((ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * ε) τ₀ (τ₀ + m₄ + 32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε) B₀ 𝔄 A m.h₀
        (m.firstForm B₀ 𝔄 A.form₃) (m.firstGauge D B₀ 𝔄 A.form₃) := hm.firstOutput τ₀ (τ₀ + m₄ + 32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε) B₀ 𝔄 A' A hA₁ hA₂.cutReference_eq m₄ hm₄ hs₄ le_rfl (by linarith only [hle₄, ht])
    intro x hx hxZ hbx m₀ hxm hKm
    obtain ⟨hx₂, hxW⟩ := Finset.mem_inter.1 hx
    have hxΛ : x ∉ S.t.1.label.treatedBoxRegion (S.op n).toOperationParams S.ξ.treated := fun h ↦ hxZ (S.A.h𝒳.treatedBoxRegion_subset_treatedRegion h)
    have hxR : x ∉ S.t.1.label.chainReducedRegion (S.op n).toOperationParams S.ξ.treated := fun h ↦ hxΛ (S.A.h𝒳.chainReducedRegion_subset_treatedBoxRegion h)
    have hh : m.secondTransform D B₀ 𝔄 A x = m.firstGauge D B₀ 𝔄 A.form₃ x := by
      change secondTransform S.t.1.label (S.op n).toOperationParams S.ξ.treated (S.t.1.label.referenceTransform (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size S.A.centre.box A.config) (m.firstGauge D B₀ 𝔄 A.form₃) m.v x = _
      rw [secondTransform, ite_eq_right hxR, hO.frame.frame_eq_one x hx₂ hxΛ, one_mul]
    have hm₀ : 0 ≤ m₀ := by
      have hxY : x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).Y := Finset.mem_inter.2 ⟨hdom.enlargeSites_subset ((C.pi n S.t.1.label.ord_le).subset_enlargeSites 1 _ hx₂), Finset.mem_union_left _ hxW⟩
      exact (firstBound_nonneg K.hcol.nonneg K.hlink.nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB₈) (pow_nonneg hM₀.le 7)) hε) x).trans (hxm x hxY hbx)
    have hKm' : (ν K.sizeFree).K₁ * m₀ ≤ K.m.C₄₀ * m₀ := mul_le_mul_of_nonneg_right hK₁ hm₀
    have h := hF.norm_sub_one_le x (Finset.mem_inter.2 ⟨(CubeGrid.unionSites_subset_unionSites (g := C.pi n S.t.1.label.ord_le)).2 (CubeGrid.enlargeSites_unionSites_subset_iff.1 hdom.enlargeSites_subset) hx₂, Finset.mem_union_left _ hxW⟩) hbx (fun X hX h ↦ hxZ (mem_treatedRegion.2 ⟨X, hX, h⟩)) m₀ hxm (hKm'.trans hKm)
    rw [hh]
    exact ⟨h.1, h.2.trans hKm'⟩

end CoreLean.WilsonLoop
