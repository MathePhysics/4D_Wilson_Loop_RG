module

public import CoreLean.WilsonLoop.Core.ExplicitNearSegment
public import CoreLean.WilsonLoop.Core.FlowHolomorphicInputs
public import CoreLean.WilsonLoop.Core.FormedPairMove
public import CoreLean.WilsonLoop.Core.OperationArgumentFamily
public import CoreLean.WilsonLoop.Core.StepBackgroundIn

/-!
# One pair of the family of an argument of an operation

Core, `prop:membership-operation`, `prop:chain-membership`(iii): the links and the fields of a chain read a pair through its bounds only, and not through its formation. The pairs of the family of an argument have these bounds on the segment from `-i` to `i`, with the radii `θρ`, and at all points near the segment, with the radii `ρ⁺`.

* `OperationSetting.IsMember`: a pair with the bounds.
* `OperationSetting.IsArgumentFamily.isMember`: the points of the segment.
* `OperationSetting.IsArgumentFamily.eventually_isMember`: the points near the segment.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages SequenceOperators RetainedSmallField RetainedVariational Transports Blocks LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- The configuration `e^{ia₀𝐒}U` of the base of a pair, for the form `𝐒` which the pair carries on its domain (Core, `def:chain-base`(iii)). -/
def PairData.baseConfig {S : SeqDom} (P : PairData S N) (A : Form1 N (SequenceAverages.N0 S)) : Config N (SequenceAverages.N0 S) := expMul (aC S) (Form1.restrictOn (· ∈ fineSet S P.X) A) P.U

namespace OperationSetting

variable (S : OperationSetting G K T f c ϖ a C n)

/-- **A pair of an argument of an operation** (Core, `prop:membership-operation`, `def:chain-base`(iii)): the chain of the argument, and a pair `P` on the domain `Y ∩ (W ∪ 𝒵)` over the gauge field at which the chain is centred, with its forms `F`. The pair satisfies the explicit conditions with the radii of the size `q`, the form of its base has the bounds of these radii, the current of its base has a form with them,
the gauge field is regular in the layers, and the pair is a move of its base with a logarithm `𝔄` with `a_n‖𝔄‖, a_n²‖∇_U𝔄‖ ≤ 5cρ_{0,n}`. -/
structure IsMember (q : PairSize) (Cb : ℝ) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
    (P : PairData S.Φ.D₀.toSeqDom N) (F : BaseForms N S.Φ.D₀.toSeqDom) : Prop extends S.IsArgumentChain Cb 𝒟 Yp fc where
  order : P.j = n
  domains : ∀ i, P.Ω i = C.toScales.toTorus ((S.A.h𝒳.chainNewSeq S.A.hL).Ω i)
  set : P.X = C.toScales.toTorus ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated))
  off : ∀ b ∉ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)), P.Ub b.1 (b.2.cast S.Φ.D₀.size_eq_N0) = (S.A.centre.chainOf S.ξ.treated fc).base.toConfig b.1 b.2
  gauge : P.U = (S.A.centre.chainOf S.ξ.treated fc).base.toConfig.cast S.Φ.D₀.size_eq_N0
  gauges : LayerGauges S.Φ.D₀.toSeqDom G S.Φ.Q₀.Br P.Ω P.j P.X (fun i ↦ S.Φ.ρ.gaugeFactor q * S.Φ.ρ.ρ₀ i) P.U
  explicit : ExplicitConditions S.Φ.D₀.toSeqDom G S.Φ.Q₀.βd P.Ω P.j P.X (S.Φ.ρ.factor q P.j) S.Φ.ρ.ρ₀ S.Φ.ρ.ρ₁ S.Φ.ρ.CJ P.Ub P.J P.U F.A F.K F.ψ F.p
  /-- The form of the base. -/
  base : IsBaseForm G ((1 + S.Φ.Q₀.βd) / 2) P.Ω P.j P.X (fun i ↦ S.Φ.ρ.factor q P.j i * S.Φ.ρ.ρ₁ i) (expMul (aC S.Φ.D₀.toSeqDom) F.base P.U) P.U F.base
  /-- The current of the base. -/
  baseCurrent : BaseCurrent B.hG S.Φ.Q₀ S.Φ.ρ q P (P.baseConfig F.base)
  layerRegular : IsLayerRegular B.hG S.Φ.D₀.toSeqDom S.Φ.ρ.Kreg (fun i ↦ S.Φ.ρ.factor q P.j i * S.Φ.ρ.reg i) P
  /-- The move over the base. -/
  move_le : ∀ (W₀ : Config N C.size) (𝔄₀ : Form1 N C.size), W₀ = expMul (C.spacing 0 : ℂ) (Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom P.X) F.base)) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig →
    𝔄₀ = logForm (S := C.toScales) W₀ (P.Ub.cast S.Φ.D₀.size_eq_N0.symm) →
      P.Ub.cast S.Φ.D₀.size_eq_N0.symm = expMul (C.spacing 0 : ℂ) 𝔄₀ W₀ ∧
      (∀ b : Fin 4 × Site C.size, 𝔄₀ b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖𝔄₀ b.1 b.2‖ ≤ 5 * (c * S.Φ.ρ.ρ₀ n) ∧ ‖((P.Ub.cast S.Φ.D₀.size_eq_N0.symm b.1 b.2 * (W₀ b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) ∧
      (∀ b ∉ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)), 𝔄₀ b.1 b.2 = 0) ∧
      ∀ (μ ν : Fin 4) (x : Site C.size), plaqCorners x μ ν ⊆ (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) →
        C.spacing n ^ 2 * ‖gradU (C.spacing 0 : ℂ) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig 𝔄₀ (μ, ν) x‖ ≤ 5 * (c * S.Φ.ρ.ρ₀ n)

namespace IsArgumentFamily

variable {S : OperationSetting G K T f c ϖ a C n} {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G}
  {p : PairData S.Φ.D₀.toSeqDom N} {Pz : ℂ → PairData S.Φ.D₀.toSeqDom N} {Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom}

/-- **The move of the pairs of the family on the segment over their bases** (Core, `def:evaluation-pairs`, `lem:factor-field`(ii)), with the constant `4`. -/
theorem move_segment (hA : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz) (hsm : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) {W₀ : Config N C.size} {𝔄₀ : Form1 N C.size}
    (hW : W₀ = expMul (C.spacing 0 : ℂ) (Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig) (h𝔄 : 𝔄₀ = logForm (S := C.toScales) W₀ ((Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm)) :
    (Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm = expMul (C.spacing 0 : ℂ) 𝔄₀ W₀ ∧
      (∀ b : Fin 4 × Site C.size, 𝔄₀ b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖𝔄₀ b.1 b.2‖ ≤ 4 * (c * S.Φ.ρ.ρ₀ n) ∧ ‖(((Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm b.1 b.2 * (W₀ b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) ∧
      (∀ b ∉ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)), 𝔄₀ b.1 b.2 = 0) ∧
      ∀ (μ ν : Fin 4) (x : Site C.size), plaqCorners x μ ν ⊆ (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) →
        C.spacing n ^ 2 * ‖gradU (C.spacing 0 : ℂ) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig 𝔄₀ (μ, ν) x‖ ≤ 4 * (c * S.Φ.ρ.ρ₀ n) := by
  obtain ⟨hPj, -, hPX, hPU⟩ := hA.fixed (y * Complex.I)
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hρc : S.Φ.ρ.c = c := by rw [S.hρ]; rfl
  have hj : (Pz (y * Complex.I)).j = n := hPj.trans hA.order
  have hρ₂ : S.Φ.ρ.ρ₂ (Pz (y * Complex.I)).j = c * S.Φ.ρ.ρ₀ n := by rw [hj, StepRadii.ρ₂, hρc]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := logForm_of_mem_formedSet S.A.hL S.Φ.D₀ (Q := S.Φ.Q₀) (ρ := S.Φ.ρ) (α := S.Φ.αr) (𝔅 := rootBases S.Φ.c.minimiser S.Φ.c.hr S.Φ.c.hG S.Φ.nb S.Φ.ρ.Kreg S.Φ.ρ.reg S.Φ.D₀) (s := .strict) (p := (Pz (y * Complex.I), Fz (y * Complex.I))) hv (hA.mem y hy)
    (X₀ := (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)) (hPX.trans hA.set) (V := (S.A.centre.chainOf S.ξ.treated fc).base) (hPU.trans hA.gauge) (fun b hb ↦ hA.off (y * Complex.I) b hb) (by dsimp only; rw [hρ₂]; exact hsm) (W := W₀) hW (𝔄 := 𝔄₀) h𝔄
  dsimp only at h₂ h₄
  rw [hρ₂, hj] at h₂ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- **The pairs of the family on the segment** have the bounds with the radii `θρ`. -/
theorem isMember (hA : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz) (hc : 0 ≤ c) (hsm : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : S.IsMember .strict Cb 𝒟 Yp fc (Pz (y * Complex.I)) (Fz (y * Complex.I)) := by
  obtain ⟨hPj, hPΩ, hPX, hPU⟩ := hA.fixed (y * Complex.I)
  obtain ⟨⟨ro, tw, Ro, hin, hbase⟩, hE⟩ := hA.mem y hy
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hj : (Pz (y * Complex.I)).j = n := hPj.trans hA.order
  have hq₀ : 0 ≤ c * S.Φ.ρ.ρ₀ n := mul_nonneg hc (hv.ρ₀_nonneg n)
  exact {
    toIsArgumentChain := hA.toIsArgumentChain
    order := hj
    domains := fun i ↦ (congrFun hPΩ i).trans (hA.domains i)
    set := hPX.trans hA.set
    off := hA.off _
    gauge := hPU.trans hA.gauge
    gauges := hin.explicit.1
    explicit := hE
    base := ⟨fun _ _ _ ↦ rfl, hbase.form.form_mem, hbase.form.form_sup, hbase.form.form_grad, hbase.form.form_holder⟩
    baseCurrent := by
      obtain ⟨K₀, ψ₀, p₀, h⟩ := hin.base
      refine ⟨K₀, ψ₀, p₀, { h with second := fun μ x hx ↦ ?_ }⟩
      rw [← h.second μ x hx]
      refine (current_congr_interior B.hG (fun ν w hw ↦ ?_) hx).symm
      refine (hbase.form.rep ν w hw).trans ?_
      rw [PairData.baseConfig, expMul, expMul, Form1.restrictOn_apply_of_mem _ hw]
    layerRegular := hbase.regular
    move_le := fun W₀ 𝔄₀ hW h𝔄 ↦ by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hA.move_segment hsm hy hW h𝔄
      exact ⟨h₁, fun b ↦ ⟨(h₂ b).1, (h₂ b).2.1.trans (by linarith only [hq₀]), (h₂ b).2.2⟩, h₃, fun μ ν x hx ↦ (h₄ μ ν x hx).trans (by linarith only [hq₀])⟩ }

/-- **The pairs of the family near the segment** (Core, `prop:chain-membership`(iii)) have the bounds with the radii `ρ⁺`. -/
theorem eventually_isMember [ConnectedSpace G.carrier] (hA : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz) (hc : 0 < c) (hsm : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4) (hρ₀ : ∀ i ≤ n, 0 < S.Φ.ρ.ρ₀ i) (hρ₁ : ∀ i ≤ n, 0 < S.Φ.ρ.ρ₁ i) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), S.IsMember .large Cb 𝒟 Yp fc (Pz z) (Fz z) := by
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset (Site C.size), T₀ = (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : GField G C.size, U₀ = (S.A.centre.chainOf S.ξ.treated fc).base := ⟨_, rfl⟩
  have hmem {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) := hA.isMember hc.le hsm ht
  have hmv {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) := hA.move_segment hsm ht rfl rfl
  have hj := hA.order
  obtain ⟨Ub, J, hP⟩ : ∃ (Ub : ℂ → Config N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) (J : ℂ → Form1 N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)), Pz = fun z ↦ ⟨p.j, p.Ω, p.X, Ub z, J z, p.U⟩ := ⟨fun z ↦ (Pz z).Ub, fun z ↦ (Pz z).J, funext fun z ↦ by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hA.fixed z
    rw [← h₁, ← h₂, ← h₃, ← h₄]⟩
  subst hP
  obtain ⟨haU, haJ, haF⟩ := hA.analytic y hy
  have hβ₀ : 0 < S.Φ.ρ.β := by rw [S.hρ]; norm_num [StepNumbers.radii]
  have hfac (i : ℕ) : S.Φ.ρ.factor .strict p.j i < S.Φ.ρ.factor .large p.j i := mul_layerFactor_lt_layerFactorPlus hβ₀ (by linarith only [hv.β_le]) (by linarith only [hv.half_le]) hv.lt_one _ _
  have h₀ (i : ℕ) (hi : i ≤ p.j) : S.Φ.ρ.factor .strict p.j i * S.Φ.ρ.ρ₀ i < S.Φ.ρ.factor .large p.j i * S.Φ.ρ.ρ₀ i := mul_lt_mul_of_pos_right (hfac i) (hρ₀ i (hi.trans hj.le))
  have h₁ (i : ℕ) (hi : i ≤ p.j) : S.Φ.ρ.factor .strict p.j i * S.Φ.ρ.ρ₁ i < S.Φ.ρ.factor .large p.j i * S.Φ.ρ.ρ₁ i := mul_lt_mul_of_pos_right (hfac i) (hρ₁ i (hi.trans hj.le))
  have hCJ : 0 < S.Φ.ρ.CJ := one_pos.trans_le hv.one_le_CJ
  have hy₀ := hmem hy
  have hUG (μ x) : p.U μ x ∈ G.complexified := G.carrier_le_complexified (hy₀.explicit.real_mem μ x)
  have hexp {A : Matrix (Fin N) (Fin N) ℂ} (hA : A ∈ G.lieC) (r : ℝ) : expU ((Complex.I * (r : ℂ)) • A) ∈ G.complexified := by
    rw [mul_smul]
    exact GaugeGroup.expU_I_smul_mem_complexified ((G.lieCSubmodule B.hG).smul_mem (r : ℂ) hA)
  -- the configuration of the pair has its values in the complex group
  have e₁ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, Ub z μ x ∈ G.complexified := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_
    by_cases hx : x ∈ bondsOf (fineSet S.Φ.D₀.toSeqDom p.X) μ
    · have k₁ := eventually_eq_of_segment (g := fun z ↦ ((expU ((Complex.I * aC S.Φ.D₀.toSeqDom) • (Fz z).A μ x) * p.U μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) hy (haU μ x) ((analyticAt_expU (haF.A μ x hx) (Complex.I * aC S.Φ.D₀.toSeqDom)).fun_mul (analyticAt_const (v := (p.U μ x : Matrix (Fin N) (Fin N) ℂ))))
        fun t ht ↦ congrArg Units.val ((hmem ht).explicit.rep μ x hx)
      filter_upwards [k₁, eventually_mem_lieC B.hG hy (haF.A μ x hx) fun t ht ↦ (hmem ht).explicit.form_mem μ x hx] with z k₁ k₂
      rw [Units.ext k₁]
      exact G.complexified.mul_mem (hexp k₂ _) (hUG μ x)
    · refine .of_forall fun z ↦ ?_
      have hx' : (μ, x.cast S.Φ.D₀.size_eq_N0.symm) ∉ bondsIn T₀ := fun h ↦ hx (by
        rw [hA.set, ← hT₀]
        have := (cast_mem_bondsOf_fineSet_iff (S.Φ.D₀.ef_preimage_toTorus T₀)).2 h
        rwa [Site.cast_cast, Site.cast_rfl] at this)
      have k := hA.off z _ (hT₀ ▸ hx')
      rw [Site.cast_cast, Site.cast_rfl] at k
      exact (congrArg (· ∈ G.complexified) k).mpr (G.carrier_le_complexified ((S.A.centre.chainOf S.ξ.treated fc).base _ _).2)
  have e₂ := ExplicitConditions.eventually_of_segment B.hG hCJ h₀ h₁ (Ub := Ub) (J := J) (F := Fz) (U := p.U) (fun t ht ↦ (hmem ht).explicit) hy haU e₁ haJ haF
  have e₃ := IsBaseForm.eventually_of_segment B.hG h₁ (W := fun z ↦ expMul (aC S.Φ.D₀.toSeqDom) (Fz z).base p.U) (U := p.U) (B := fun z ↦ (Fz z).base) (fun t ht ↦ (hmem ht).base) hy haF.base
  -- the base
  have hWa (μ x) : AnalyticAt ℂ (fun z ↦ (PairData.baseConfig ⟨p.j, p.Ω, p.X, Ub z, J z, p.U⟩ (Fz z).base μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    refine (analyticAt_expU ?_ (Complex.I * aC S.Φ.D₀.toSeqDom)).fun_mul (analyticAt_const (v := (p.U μ x : Matrix (Fin N) (Fin N) ℂ)))
    by_cases hx : x ∈ bondsOf (fineSet S.Φ.D₀.toSeqDom p.X) μ
    · exact (haF.base μ x hx).congr (.of_forall fun z ↦ (Form1.restrictOn_apply_of_mem (Fz z).base hx).symm)
    · exact (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun z ↦ (Form1.restrictOn_apply_of_notMem (Fz z).base hx).symm)
  have e₄ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), BaseCurrent B.hG S.Φ.Q₀ S.Φ.ρ .large ⟨p.j, p.Ω, p.X, Ub z, J z, p.U⟩ (PairData.baseConfig ⟨p.j, p.Ω, p.X, Ub z, J z, p.U⟩ (Fz z).base) := by
    obtain ⟨K₀, ψ₀, p₀, h⟩ := hy₀.baseCurrent
    dsimp only at h
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℂ → Form1 N (SequenceAverages.N0 S.Φ.D₀.toSeqDom), j₀ = fun z ↦ CoreLean.current (aC S.Φ.D₀.toSeqDom) B.hG (PairData.baseConfig ⟨p.j, p.Ω, p.X, Ub z, J z, p.U⟩ (Fz z).base) := ⟨_, rfl⟩
    have hja (μ x) : AnalyticAt ℂ (fun z ↦ j₀ z μ x) (y * Complex.I) := by
      rw [hj₀]
      exact RetainedSmallField.current_family_analyticAt (aC S.Φ.D₀.toSeqDom) B.hG _ hWa μ x
    have hjm : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, j₀ z μ x ∈ G.lieC := by
      filter_upwards [e₃] with z hz μ x
      rw [hj₀]
      refine current_mem_lieC (aC S.Φ.D₀.toSeqDom) B.hG (fun μ x ↦ ?_) μ x
      refine G.complexified.mul_mem (hexp ?_ _) (hUG μ x)
      by_cases hx : x ∈ bondsOf (fineSet S.Φ.D₀.toSeqDom p.X) μ
      · rw [Form1.restrictOn_apply_of_mem _ hx]
        exact hz.form_mem μ x hx
      · rw [Form1.restrictOn_apply_of_notMem _ hx]
        exact (G.lieCSubmodule B.hG).zero_mem
    have hjy : CoreLean.current (aC S.Φ.D₀.toSeqDom) B.hG (PairData.baseConfig ⟨p.j, p.Ω, p.X, Ub (y * Complex.I), J (y * Complex.I), p.U⟩ (Fz (y * Complex.I)).base) = j₀ (y * Complex.I) := by rw [hj₀]
    rw [hjy] at h
    have hE := ExplicitConditions.eventually_of_family (a₀ := (y : ℂ) * Complex.I) hCJ h₀ h₁ (Ub := fun _ ↦ p.U) (J := j₀) (A := fun _ ↦ 0) (p := fun z μ x ↦ p₀ μ x + (j₀ z μ x - j₀ (y * Complex.I) μ x)) (K := fun _ ↦ K₀) (ψ := fun _ ↦ ψ₀) (U := p.U) h (fun _ _ _ ↦ rfl) (fun μ x _ ↦ by rw [sub_self, add_zero])
      (.of_forall fun _ ↦ ⟨_, _, _, _, h⟩) continuousAt_const (fun _ _ _ ↦ continuousAt_const) (fun μ x _ ↦ continuousAt_const.add ((hja μ x).continuousAt.sub continuousAt_const)) (.of_forall fun _ μ x hx ↦ ⟨h.rep μ x hx, h.form_mem μ x hx⟩) (.of_forall fun _ ↦ h.pair_mem) (by
        filter_upwards [hjm] with z hz μ x hx
        refine ⟨(G.lieCSubmodule B.hG).add_mem (h.p_mem μ x hx) ((G.lieCSubmodule B.hG).sub_mem (hz μ x) (hjm.self_of_nhds μ x)), ?_⟩
        rw [← add_assoc, ← h.second μ x hx]
        abel)
    filter_upwards [hE] with z hz
    exact ⟨_, _, _, by rw [hj₀] at hz; exact hz⟩
  -- the move
  obtain ⟨W, hW⟩ : ∃ W : ℂ → Config N C.size, W = fun z ↦ expMul (C.spacing 0 : ℂ) (Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom p.X) (Fz z).base)) U₀.toConfig := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℂ → Config N C.size, V = fun z ↦ (Ub z).cast S.Φ.D₀.size_eq_N0.symm := ⟨_, rfl⟩
  obtain ⟨𝔄, h𝔄⟩ : ∃ 𝔄 : ℂ → Form1 N C.size, 𝔄 = fun z ↦ logForm (S := C.toScales) (W z) (V z) := ⟨_, rfl⟩
  have hseg {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : V (t * Complex.I) = expMul (C.spacing 0 : ℂ) (𝔄 (t * Complex.I)) (W (t * Complex.I)) ∧
      (∀ b : Fin 4 × Site C.size, 𝔄 (t * Complex.I) b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖𝔄 (t * Complex.I) b.1 b.2‖ ≤ 4 * (c * S.Φ.ρ.ρ₀ n) ∧ ‖((V (t * Complex.I) b.1 b.2 * (W (t * Complex.I) b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) ∧
      (∀ b ∉ bondsIn T₀, 𝔄 (t * Complex.I) b.1 b.2 = 0) ∧ ∀ (μ ν : Fin 4) (x : Site C.size), plaqCorners x μ ν ⊆ T₀ → C.spacing n ^ 2 * ‖gradU (C.spacing 0 : ℂ) U₀.toConfig (𝔄 (t * Complex.I)) (μ, ν) x‖ ≤ 4 * (c * S.Φ.ρ.ρ₀ n) := by
    rw [h𝔄, hW, hV, hT₀, hU₀]
    exact hmv ht
  have hVa (μ x) : AnalyticAt ℂ (fun z ↦ (V z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    rw [hV]
    exact (haU μ (x.cast S.Φ.D₀.size_eq_N0)).congr (.of_forall fun z ↦ by dsimp only; rw [Config.cast_apply_eq])
  have hWa' (μ x) : AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    rw [hW]
    refine (analyticAt_expU ?_ (Complex.I * (C.spacing 0 : ℂ))).fun_mul (analyticAt_const (v := (U₀.toConfig μ x : Matrix (Fin N) (Fin N) ℂ)))
    by_cases hx : x.cast S.Φ.D₀.size_eq_N0 ∈ bondsOf (fineSet S.Φ.D₀.toSeqDom p.X) μ
    · exact (haF.base μ _ hx).congr (.of_forall fun z ↦ by dsimp only; rw [Form1.cast_apply_eq]; exact (Form1.restrictOn_apply_of_mem (Fz z).base hx).symm)
    · exact (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun z ↦ by dsimp only; rw [Form1.cast_apply_eq]; exact (Form1.restrictOn_apply_of_notMem (Fz z).base hx).symm)
  have h𝔄a (μ x) : AnalyticAt ℂ (fun z ↦ 𝔄 z μ x) (y * Complex.I) := by
    rw [h𝔄]
    exact analyticAt_logForm (S := C.toScales) (hWa' μ x) (hVa μ x) ((hseg hy).2.1 (μ, x)).2.2
  have hq : 4 * (c * S.Φ.ρ.ρ₀ n) < 5 * (c * S.Φ.ρ.ρ₀ n) := by linarith only [mul_pos hc (hρ₀ n le_rfl)]
  have m₁ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, V z μ x = expMul (C.spacing 0 : ℂ) (𝔄 z) (W z) μ x := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_
    exact (eventually_eq_of_segment hy (hVa μ x) ((analyticAt_expU (h𝔄a μ x) (Complex.I * (C.spacing 0 : ℂ))).fun_mul (hWa' μ x)) fun t ht ↦ congrArg Units.val (congrFun (congrFun (hseg ht).1 μ) x)).mono fun z hz ↦ Units.ext hz
  have m₂ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b : Fin 4 × Site C.size, 𝔄 z b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖𝔄 z b.1 b.2‖ ≤ 5 * (c * S.Φ.ρ.ρ₀ n) ∧ ‖((V z b.1 b.2 * (W z b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
    refine eventually_all.2 fun b ↦ (eventually_mem_lieC B.hG hy (h𝔄a b.1 b.2) fun t ht ↦ ((hseg ht).2.1 b).1).and ((eventually_le_of_lt ((h𝔄a b.1 b.2).continuousAt.norm.const_mul (C.spacing n)) ((hseg hy).2.1 b).2.1 hq).and ?_)
    exact (((hVa b.1 b.2).continuousAt.mul (AnalyticAt.val_units_inv (hWa' b.1 b.2)).continuousAt).sub continuousAt_const).norm.eventually_lt_const ((hseg hy).2.1 b).2.2
  have m₃ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b : Fin 4 × Site C.size, b ∉ bondsIn T₀ → 𝔄 z b.1 b.2 = 0 :=
    eventually_all.2 fun b ↦ eventually_imp_distrib_left.2 fun hb ↦ eventually_eq_of_segment (g := fun _ ↦ 0) hy (h𝔄a b.1 b.2) analyticAt_const fun t ht ↦ (hseg ht).2.2.1 b hb
  have m₄ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ (μ ν : Fin 4) (x : Site C.size), plaqCorners x μ ν ⊆ T₀ → C.spacing n ^ 2 * ‖gradU (C.spacing 0 : ℂ) U₀.toConfig (𝔄 z) (μ, ν) x‖ ≤ 5 * (c * S.Φ.ρ.ρ₀ n) := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ ?_
    have k : ContinuousAt (fun z ↦ gradU (C.spacing 0 : ℂ) U₀.toConfig (𝔄 z) (μ, ν) x) (y * Complex.I) :=
      ((((continuousAt_const (y := (U₀.toConfig μ x : Matrix (Fin N) (Fin N) ℂ))).mul (h𝔄a ν (x + unit _ μ)).continuousAt).mul (continuousAt_const (y := ((U₀.toConfig μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val))).sub (h𝔄a ν x).continuousAt).const_smul (C.spacing 0 : ℂ)⁻¹
    exact eventually_le_of_lt (k.norm.const_mul (C.spacing n ^ 2)) ((hseg hy).2.2.2 μ ν x hx) hq
  filter_upwards [e₂, e₃, e₄, m₁, m₂, m₃, m₄] with z e₂ e₃ e₄ m₁ m₂ m₃ m₄
  exact {
    toIsArgumentChain := hA.toIsArgumentChain
    order := hj
    domains := hA.domains
    set := hA.set
    off := hA.off z
    gauge := hA.gauge
    gauges := hy₀.gauges.mono_radii (zero_le_one.trans S.Φ.Q₀.one_le_Br) fun i _ ↦ mul_le_mul_of_nonneg_right hv.lt_one.le (hv.ρ₀_nonneg i)
    explicit := e₂
    base := e₃
    baseCurrent := e₄
    layerRegular := by
      have k := hy₀.layerRegular.mono (β := fun i ↦ S.Φ.ρ.factor .large p.j i * S.Φ.ρ.reg i) fun i _ ↦ mul_le_mul_of_nonneg_right (hfac i).le (hv.reg_nonneg i)
      exact ⟨k.one_le, k.real, k.plaq, k.current, k.plaqIn, k.currentIn⟩
    move_le := fun W₀ 𝔄₀ hW₀ h𝔄₀ ↦ by
      have k₁ : W₀ = W z := by rw [hW₀, hW, hU₀]
      have k₂ : 𝔄₀ = 𝔄 z := by rw [h𝔄₀, k₁, h𝔄, hV]
      rw [k₁, k₂, ← hT₀, ← hU₀]
      rw [hV] at m₁ m₂
      exact ⟨funext fun μ ↦ funext fun x ↦ m₁ μ x, m₂, m₃, m₄⟩ }

end IsArgumentFamily

end OperationSetting

end CoreLean.WilsonLoop

end
