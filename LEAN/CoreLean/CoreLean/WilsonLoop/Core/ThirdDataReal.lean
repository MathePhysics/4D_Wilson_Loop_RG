module

public import CoreLean.WilsonLoop.Core.LinkFamily
public import CoreLean.WilsonLoop.Core.MinimiserJoint
public import CoreLean.WilsonLoop.Core.OperationFields
public import CoreLean.WilsonLoop.Core.OuterOperationCharts
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains
public import CoreLean.WilsonLoop.Core.ThirdLinkSupport

@[expose] public section

/-!
# The data of the third link are real at the real members

Core, `prop:chain-membership`(iii), for the data of the third link: at the real members near zero, and for real parameters, the data of the third link have values in the gauge group, on the bonds of the layers of the sequence of the link.

* `forSmall_eventually_thirdData_mem_carrier`: this, jointly in the parameters and the member.
-/

open Finset Metric Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Label ParamExp Label.TermPieceChain Lattices SeqDom Blocks OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The support of the third link contains the blocks of its bonds** (Core, `def:support`): a bond of a layer of the sequence localised to `Y₁` whose ends lie in `Y₁ ∩ W'` has its two cells in this set. -/
theorem Label.containsLayerBlocks_labelSeqOn {r : ℝ} {L : ℕ} {Kₘ : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hMc : L * Kₘ.R₂ * Kₘ.M₁ ≤ L ^ eMc) {C : CubeSystem} {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting Kₘ hr hG eMc) {n : ℕ} (ℓ : Label C n)
    {Y₁ : Finset (Site C.size)} (hY₁ : ∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).ContainsLayerBlocks (Y₁ ∩ ℓ.linkSupport) := by
  have hK : Kₘ.IsMinimalOrbit hr hG := h𝔫.isMinimalOrbit
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser Kₘ := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  have hfit : Kₘ.Fits (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) := h𝔫.fits le_rfl (by norm_num) (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
  have h := (hK.minimiserHyp hfit W₁).containsLayerBlocks
  rwa [hW₁] at h

/-- **The data of the third link are real at the real members** (Core, `prop:chain-membership`(iii), `prop:parameter-field`(i)), jointly near the parameters of the operation and the member zero. On the bonds of the layers of the label they are the data of the pair; on the other bonds they are averages of the gauged move of the second configuration. -/
theorem forSmall_eventually_thirdData_mem_carrier [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C n} S ↦ S.HasThirdField →
    ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), ∀ i (hi : i ≤ C.k), ∀ b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites, (S.v q.2).thirdData S.centre S.D (pieceParameterLine q.1 q.2) i b.1 b.2 ∈ G.carrier := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨r, hr⟩ : ∃ r : ℝ, G.IsLogRadius r := G.exists_isLogRadius
  obtain ⟨c₂, K₂, hc₂, _, hreal⟩ := DomainSeq.exists_complexAverage_gaugedMove_real (G := G) hr hG B.L
  obtain ⟨Q, hQ⟩ : ∃ Q : OperationFamily.OuterConstants, Q.rF = c₂ := ⟨⟨1, 0, 0, 0, 1, 1, 0, c₂, 1, 1, 1, by simp [hc₂]⟩, rfl⟩
  refine ((forSmall_constants B 0 one_pos).and (forSmall_outerCharts B Q (ϑ := fun _ ↦ 1) fun _ ↦ one_pos).atStages).mono ?_
  intro K T f c ϖ a C n S ⟨⟨hM, _, _⟩, hst⟩ hthird
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  have hYu : (C.cells n S.ℓ.ord_le).IsUnion S.D.Y₁ := by rw [hD₁]; exact hg.cells
  have hYX : ∀ X ∈ S.ξ.treated, ((C.pi n S.ℓ.ord_le).unionSites X ∩ S.D.Y₁).Nonempty → (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ := by rw [hD₁]; exact hg.outerPieceSaturated
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by rw [hD₁]; exact ⟨he₁, hgr⟩
  have hcontains : S.seq.ContainsLayerBlocks S.sites := S.ℓ.containsLayerBlocks_labelSeqOn hM (S.minimiserSetting hM) hY₁
  have hLe : 2 * C.L ≤ 27 * C.L ^ C.eM := C.two_mul_L_le_mul_pow_eM
  have hT : S.ℓ.toDomainSeq.IsBlockUnion S.outerSites :=
    (DomainSeq.isBlockUnion_of_isUnion S.ℓ.ord_le hYu fun x _ ↦ DomainSeq.sc_le_of_notMem (D := S.ℓ.toDomainSeq) (Finset.eq_empty_iff_forall_notMem.1 (S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self) x)).inter
      ((S.A.h𝒳.isBlockUnion_chainNbhd (by norm_num)).compl.inter (DomainSeq.isBlockUnion_of_Ω_one_subset (S.ℓ.hasCollar_linkSupport S.A.hL).Ω_one_subset))
  have hcells (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) : C.bondCells hi b ⊆ S.sites := by
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
    exact hcontains i hi b hb₁ (Scales.mem_bondsWithin.1 hb₂).1 (Scales.mem_bondsWithin.1 hb₂).2
  -- the blocks of the bonds which are not bonds of the layers of the label
  have hout (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) (hb₀ : b ∉ S.ℓ.toDomainSeq.layerBonds i hi) :
      C.bondCells hi b ⊆ S.outerSites ∧ C.bondCells hi b ⊆ S.ℓ.toDomainSeq.Ω i := by
    have hb₁ : b ∈ S.seq.layerBonds i hi := (Finset.mem_inter.1 hb).1
    have hc : C.bondCells hi b ⊆ S.sites := hcells i hi b hb
    have hcY : C.bondCells hi b ⊆ S.D.Y₁ := hc.trans Finset.inter_subset_left
    refine ⟨Finset.subset_inter hcY (Finset.subset_inter ((S.A.h𝒳.bondCells_subset_compl_chainNbhd_of_mem_layerBonds_labelSeqOn S.A.hL hYX hb₁ hb₀ hcY).trans (Finset.compl_subset_compl.2 (chainNbhd_mono (by norm_num)))) (hc.trans Finset.inter_subset_right)), ?_⟩
    obtain ⟨-, y, hy, hyΩ, -⟩ := DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds (S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb₁ hb₀
    refine DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting hLe hi (Nat.le_succ i) (Scales.mem_bondsMeeting.2 ?_)
    rcases hy with rfl | rfl
    exacts [.inl hyΩ, .inr hyΩ]
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), ∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i) := ⟨_, fun _ ↦ rfl⟩
  -- one value of the parameters
  have hstage (s : Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) (Real.exp K.κ₁)) :
      ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C.k), ∀ b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites, (S.v x).thirdData S.centre S.D (pieceParameterLine s x) i b.1 b.2 ∈ G.carrier := by
    obtain ⟨L⟩ := OperationFamily.HasThirdField.nonempty_thirdLink (S := S.atStage S.D S.hD s hs) hthird
    obtain ⟨U₀, Bf, -, -, -, fr, fmv, -⟩ := hst S.D S.hD s hs L Ω hΩ (C.toScales.toTorus (S.atStage S.D S.hD s hs).pairSites₂) rfl
    rw [hQ] at fmv
    filter_upwards [fr, fmv.real, fmv.form_mem] with x h₁ ⟨U', hU', hp⟩ hH i hi b hb
    by_cases hb₀ : b ∈ S.ℓ.toDomainSeq.layerBonds i hi
    · have e := DomainSeq.linkData_of_mem (D := S.ℓ.toDomainSeq) (V := S.centre.pairLabelData S.ops S.ξ.treated ((S.v x).outerPieceArguments S.D (pieceParameterLine s x)) S.D.Y₁)
        (H := ((S.v x).outerPieceArguments S.D (pieceParameterLine s x)).form₁) (U := (S.atStage S.D S.hD s hs).config₂ x) hi hb₀
      exact Set.mem_of_eq_of_mem e (h₁ i hi b hb hb₀)
    · have e := DomainSeq.linkData_of_notMem (D := S.ℓ.toDomainSeq) (V := S.centre.pairLabelData S.ops S.ξ.treated ((S.v x).outerPieceArguments S.D (pieceParameterLine s x)) S.D.Y₁)
        (H := ((S.v x).outerPieceArguments S.D (pieceParameterLine s x)).form₁) (U := (S.atStage S.D S.hD s hs).config₂ x) hi hb₀
      obtain ⟨g, hg', -⟩ := hreal S.hCL C.two_le_mT hT hc₂.le le_rfl hp hU' hc₂.le le_rfl hH (hj := hi) (hout i hi b hb hb₀).1 (hout i hi b hb hb₀).2
      exact Set.mem_of_eq_of_mem (e.trans hg') g.2
  -- the line of the parameters
  obtain ⟨l, hl⟩ : ∃ l : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ → (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ, ∀ q, l q = (pieceParameterLine q.1 q.2, (q.2 : ℂ)) := ⟨_, fun _ ↦ rfl⟩
  have hlc : Continuous l := by
    rw [funext hl]
    refine Continuous.prodMk (continuous_pi fun j ↦ continuous_pi fun a ↦ ?_) (Complex.continuous_ofReal.comp continuous_snd)
    change Continuous fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ ↦ ((q.1 j a).re : ℂ) + ((q.1 j a).im : ℂ) * (q.2 : ℂ)
    fun_prop
  have hla (s : Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) (x : ℝ) : AnalyticAt ℝ (fun x ↦ l (s, x)) x := by
    have h : AnalyticAt ℂ (fun z : ℂ ↦ (pieceParameterLine s z, z)) (x : ℂ) := (AnalyticAt.pi fun j ↦ AnalyticAt.pi fun a ↦ analyticAt_pieceParameterLine s _ j a).prod analyticAt_id
    refine ((h.restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt x) rfl).congr (.of_forall fun x ↦ ?_)
    exact (hl (s, x)).symm
  have h0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  have hl₀ : l (S.s, 0) = (pieceParameterLine S.s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I) := by rw [hl, h0, Complex.ofReal_zero]
  have h00 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key (i : Fin (C.k + 1)) (b : Fin 4 × Site (C.cellNum i)) : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0),
      b ∈ S.seq.layerBonds i (Nat.le_of_lt_succ i.2) ∩ C.bondsWithin i (Nat.le_of_lt_succ i.2) S.sites → (S.v q.2).thirdData S.centre S.D (pieceParameterLine q.1 q.2) i b.1 b.2 ∈ G.carrier := by
    by_cases hb : b ∈ S.seq.layerBonds i (Nat.le_of_lt_succ i.2) ∩ C.bondsWithin i (Nat.le_of_lt_succ i.2) S.sites
    · obtain ⟨g, hg'⟩ : ∃ g : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ q, g q = (S.v q.2).thirdData S.centre S.D q.1 i b.1 b.2 := ⟨_, fun _ ↦ rfl⟩
      have hga : AnalyticAt ℂ (fun q ↦ (g q : Matrix (Fin N) (Fin N) ℂ)) (l (S.s, 0)) := by
        rw [hl₀]
        exact (hthird.joint S.D S.hD S.s S.hs_mem 0 h00 i (Nat.le_of_lt_succ i.2) b hb).1.congr (.of_forall fun q ↦ congrArg Units.val (hg' q).symm)
      have hline : ∀ᶠ s in 𝓝 S.s, ∀ᶠ x : ℝ in 𝓝 0, g (l (s, x)) ∈ G.carrier := by
        filter_upwards [isOpen_ball.mem_nhds S.hs_mem] with s hs
        refine (hstage s hs).mono fun x hx ↦ ?_
        have e : g (l (s, x)) = (S.v x).thirdData S.centre S.D (pieceParameterLine s x) i b.1 b.2 := by rw [hg', hl]
        rw [e]
        exact hx i (Nat.le_of_lt_succ i.2) b hb
      refine (eventually_mem_carrier_of_lines (G := G) (g := g) (l := l) (s₀ := S.s) hlc hla hga hline).mono fun q hq _ ↦ ?_
      have e : g (l q) = (S.v q.2).thirdData S.centre S.D (pieceParameterLine q.1 q.2) i b.1 b.2 := by rw [hg', hl]
      rw [← e]
      exact hq
    · exact .of_forall fun q h ↦ absurd h hb
  exact (eventually_all.2 fun i ↦ eventually_all.2 fun b ↦ key i b).mono fun q hq i hi b hb ↦ hq ⟨i, Nat.lt_succ_of_le hi⟩ b hb

end CoreLean.WilsonLoop

end
