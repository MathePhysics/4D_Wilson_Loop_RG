module

public import CoreLean.WilsonLoop.Core.InnerRegionBonds
public import CoreLean.WilsonLoop.Core.InnerRegionField
public import CoreLean.WilsonLoop.Core.OperationFieldDecay
public import CoreLean.WilsonLoop.Core.OperationFieldRoom
public import CoreLean.WilsonLoop.Core.OperationPlainComparison
public import CoreLean.WilsonLoop.Core.OperationThirdAverages
public import CoreLean.WilsonLoop.Core.OperationReadRotation
public import CoreLean.WilsonLoop.Core.OuterRegionBonds
public import CoreLean.WilsonLoop.Core.QuotientLog
public import CoreLean.WilsonLoop.Core.ThirdAnalytic
public import CoreLean.WilsonLoop.Core.ThirdDataReal

/-!
# The boundary fields of a reading

Core, `def:term-pieces`(iii), `eq:read-boundary-field`, `lem:chain-boundary-fields`, `lem:chain-far`, `lem:argument-gauge`: the boundary fields with which the terms of the old action read the third configuration, before the transformation `t`, continue from the real members to the segment and are small there.

* `forSmall_argGauge_ad`: the gauge of the argument changes norms by a bounded factor.
* `forSmall_innerReadField`: **the boundary field of the third configuration in a treated component**.
* `forSmall_outerReadField`: **the boundary field outside of the treated components**.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Label ParamExp Label.TermPieceChain Lattices SeqDom

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- What holds near every point of the segment, uniformly in a parameter near `e₀`. -/
theorem eventually_segment {E : Type*} [TopologicalSpace E] {e₀ : E} {p : E × ℂ → Prop} (h : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ q in 𝓝 (e₀, (y : ℂ) * Complex.I), p q) :
    ∀ᶠ e in 𝓝 e₀, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), p (e, z) := by
  refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually fun y hy ↦ ?_
  have h₁ : ContinuousAt (fun q : E × ℝ ↦ (q.1, (q.2 : ℂ) * Complex.I)) (e₀, y) := by fun_prop
  have h₂ := h₁.eventually (h y hy).eventually_nhds
  exact h₂.mono fun q hq ↦ hq.curry_nhds.self_of_nhds

omit [NeZero N] [CompactSpace G.carrier] in
/-- **Values in `𝔤` at the real members continue to values in `𝔤^c` near the segment**, for a function which depends on a further parameter in an arbitrary way: the function is holomorphic in the member on a ball which does not depend on the parameter. -/
theorem eventually_mem_lieC_line {E : Type*} [TopologicalSpace E] (hG : G.LieInput) {F : E × ℂ → Matrix (Fin N) (Fin N) ℂ} {e₀ : E} (ha : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), AnalyticAt ℂ (fun z ↦ F (q.1, z)) q.2)
    (hr : ∀ᶠ q : E × ℝ in 𝓝 (e₀, 0), F (q.1, (q.2 : ℂ)) ∈ G.lieC) : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), F q ∈ G.lieC := by
  intro y hy
  obtain ⟨Q, hQ⟩ : ∃ Q : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ), IsCompl (GaugeGroup.lieCSubmodule hG) Q := (GaugeGroup.lieCSubmodule hG).exists_isCompl
  obtain ⟨p, hp⟩ : ∃ p : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Q, ∀ X, p X = 0 ↔ X ∈ G.lieC := by
    refine ⟨LinearMap.toContinuousLinearMap (Submodule.projectionOnto Q (GaugeGroup.lieCSubmodule hG) hQ.symm), fun X ↦ ?_⟩
    rw [LinearMap.coe_toContinuousLinearMap', ← LinearMap.mem_ker, Submodule.ker_projectionOnto]
    exact Iff.rfl
  obtain ⟨U, hU, V, hV, hUV⟩ : ∃ U ∈ 𝓝 e₀, ∃ V ∈ 𝓝 ((y : ℂ) * Complex.I), U ×ˢ V ⊆ {q : E × ℂ | AnalyticAt ℂ (fun z ↦ F (q.1, z)) q.2} := mem_nhds_prod_iff.1 (ha y hy)
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, Metric.ball ((y : ℂ) * Complex.I) ε ⊆ V := Metric.mem_nhds_iff.1 hV
  have hseg : ∀ᶠ e in 𝓝 e₀, ∀ y' ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun z ↦ F (e, z)) ((y' : ℂ) * Complex.I) := (eventually_segment ha).mono fun e he y' hy' ↦ (he y' hy').self_of_nhds
  have hmem : ∀ᶠ e in 𝓝 e₀, ∀ z ∈ Metric.ball ((y : ℂ) * Complex.I) ε, F (e, z) ∈ G.lieC := by
    filter_upwards [hseg, hU, hr.curry_nhds] with e h₁ h₂ h₃ z hz
    -- zero near the origin, then on the segment, then on the ball
    obtain ⟨s, hs⟩ : ∃ s : Set ℂ, s = (fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (-1 : ℝ) 1 := ⟨_, rfl⟩
    have hsc : IsPreconnected s := by
      rw [hs]
      exact isPreconnected_Icc.image _ (by fun_prop)
    have hs₀ : (0 : ℂ) ∈ s := by
      rw [hs]
      exact ⟨0, ⟨by norm_num, by norm_num⟩, (congrArg (fun z : ℂ ↦ z * Complex.I) Complex.ofReal_zero).trans (zero_mul _)⟩
    have hsy : (y : ℂ) * Complex.I ∈ s := by
      rw [hs]
      exact ⟨y, hy, rfl⟩
    have hsa : AnalyticOnNhd ℂ (fun z ↦ p (F (e, z))) s := by
      rw [hs]
      rintro _ ⟨t, ht, rfl⟩
      exact (p.analyticAt _).comp_of_eq (h₁ t ht) rfl
    have htend : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((Complex.continuous_ofReal.tendsto' (0 : ℝ) (0 : ℂ) Complex.ofReal_zero).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx ↦ Complex.ofReal_ne_zero.2 hx)
    have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), p (F (e, z)) = 0 := htend.frequently ((h₃.filter_mono nhdsWithin_le_nhds).mono fun x hx ↦ (hp _).2 hx).frequently
    have hz₁ : Set.EqOn (fun z ↦ p (F (e, z))) 0 s := hsa.eqOn_zero_of_preconnected_of_frequently_eq_zero hsc hs₀ hfr
    have hz₂ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), F (e, z) ∈ G.lieC := eventually_mem_lieC (G := G) hG (f := fun z ↦ F (e, z)) hy (h₁ y hy) fun t ht ↦ (hp _).1 (hz₁ (by rw [hs]; exact ⟨t, ht, rfl⟩))
    have hba : AnalyticOnNhd ℂ (fun z ↦ p (F (e, z))) (Metric.ball ((y : ℂ) * Complex.I) ε) := fun z hz ↦ (p.analyticAt _).comp_of_eq (hUV (a := (e, z)) ⟨h₂, hεV hz⟩) rfl
    exact (hp _).1 (hba.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected (Metric.mem_ball_self hε) (hz₂.mono fun z hz ↦ (hp _).2 hz) hz)
  have h := hmem.prod_nhds (Metric.ball_mem_nhds ((y : ℂ) * Complex.I) hε)
  exact h.mono fun q hq ↦ hq.1 q.2 hq.2

/-- **The gauge of the argument changes norms by a bounded factor** (Core, `lem:argument-gauge`) at the sites of the reading set outside of the treated components. -/
theorem forSmall_argGauge_ad (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ S.HasThirdField → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.gaugeSites, AdBound (S.argGauge (y * Complex.I) x) 4 := by
  refine (OperationFamily.forSmall_argGauge B).mono ?_
  intro K T f c ϖ a C n S h hthird y hy x hx
  exact (h hthird x hx).2.2 y hy

/-- **The boundary field of the third configuration in a treated component** (Core, `lem:chain-boundary-fields`(i), `eq:chain-boundary-field`): at a bond of the reading set in a treated component the boundary field of the third configuration continues from the real members to a holomorphic function of the parameters and the member; it is smaller than any part of the radius `𝔡_i`, since the bond is far from the boundary of the neighbourhood of the step. -/
theorem forSmall_innerReadField [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C n} S ↦ S.HasThirdField → S.IsFreshTerm → ∀ i, 1 ≤ i → i ≤ n → ∀ μ x, (μ, x) ∈ S.t.1.readBonds S.A.readSites i → x ∈ S.ξ.region →
    ∃ H : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → Matrix (Fin N) (Fin N) ℂ, (∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) ∧ H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) ∈ G.lieC ∧ ‖H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)‖ ≤ 1 / 8 * S.Φ.c.boundaryFieldRadius i) ∧
      ∀ (η : ℝ → ScaleForms N C.size) (Wp : ℝ → Config N C.size), ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), H (pieceParameterLine q.1 q.2, q.2) ∈ G.lie ∧ H (pieceParameterLine q.1 q.2, q.2) = S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) i μ x := by
  obtain ⟨c₀, C₀, δ, ϱ, hc₀, hC₀, hδ, H⟩ := B.hKₘ.exists_innerRegion_field B.moved
  obtain ⟨Q₁, -⟩ : ∃ Q : OperationFamily.OuterConstants, Q.rF = 1 := ⟨⟨1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, by simp⟩, rfl⟩
  have hϑ (K : OperationConstants G B) : 0 < K.nb.ε / 18 := div_pos K.hε.1 (by norm_num)
  refine (((OperationFamily.forSmall_constants B ϱ (lt_min hc₀ (by norm_num : (0 : ℝ) < 1 / 1024))).and (forSmall_outerCharts B Q₁ hϑ)).and (((OperationFamily.forSmall_thirdAnalytic B).and (forSmall_eventually_thirdData_mem_carrier B)).and (forSmall_fieldDecay B (C₀ := fun _ ↦ C₀) (δ := fun _ ↦ δ) (fun _ ↦ hC₀) (fun _ ↦ hδ)))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨hMc, hϱ, hε₁⟩, hcha⟩, ⟨⟨han, hreal⟩, hdec⟩⟩ hthird _ i hi hin μ x hx hxξ
  have han := han hthird
  have hreal := hreal hthird
  have hε : 0 < K.nb.ε := K.hε.1
  have hkd : K.nb.Kd = B.Kd := K.hKd
  have hL : 28 ≤ C.L := S.A.hL
  have hM : (C.L + 9) * C.M₂ ≤ C.M := (Nat.mul_le_mul_right C.M₂ (by nlinarith only [hL] : C.L + 9 ≤ C.L ^ 2)).trans (((pow_add C.L C.eM₂ 2).trans (mul_comm _ _)).symm.trans_le (Nat.pow_le_pow_right C.L_pos C.eM₂_add_two_le))
  have h𝔫 := S.minimiserSetting hMc
  have h𝔱 : S.A.𝔫.UsesMeanTransports := by
    rw [S.h𝔫]
    exact S.hmean
  -- the geometry of the piece
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  have hYu : (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.ℓ.ord_le)).IsUnion S.D.Y₁ := by
    rw [hD₁, S.hY₁]
    exact CubeGrid.isUnion_enlargeSites _ 1 _
  have hYX : ∀ X ∈ S.ξ.treated, ((C.pi n S.ℓ.ord_le).unionSites X ∩ S.D.Y₁).Nonempty → (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ := by rw [hD₁]; exact hg.outerPieceSaturated
  have hYd : DistGE (C.L ^ (C.eM - 1 + n)) (S.ξ.region ∩ S.D.Y₁) S.D.Y₁ᶜ := by rw [hD₁]; exact hg.distGE_compl_outerPiece
  -- the bond
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have hm : m + 1 ≤ C.k := hin.trans S.ℓ.ord_le
  have hxb : (μ, x) ∈ S.t.1.formation.boundaryBonds (m + 1) := hx.1
  have hxr : x ∈ S.A.readSites := hx.2.1
  obtain ⟨b, hb, hxm, hxl⟩ := S.t.1.formation.exists_fineBond_of_mem_boundaryBonds hL hM hin hm hxb
  have hb₁ : b.1 = μ := congrArg Prod.fst hb
  have hb₂ : (C.cells m (Nat.le_of_succ_le hm)).centre b.2 = x := congrArg Prod.snd hb
  have hxY : x ∈ S.A.Y₁ := by
    rw [S.hY₁]
    exact (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.ℓ.ord_le)).subset_enlargeSites 1 S.A.readSites hxr
  have hxI : x ∈ S.innerRegion m := Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hxm, hxξ⟩, Finset.mem_inter.2 ⟨hxY, hxl⟩⟩
  -- the centre and the moves
  obtain ⟨L⟩ := OperationFamily.HasThirdField.nonempty_thirdLink (S := S) hthird
  have cV₁ : IsRegularData S.A.𝔫.cubeTest.hr S.seq S.sites S.link.data K.nb.ε := (S.hcentre S.D S.hD).1.regular₁
  have cZ₁ : S.seq.IsCentreAt S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG S.sites S.A.𝔫.cubeTest.a₀v S.A.𝔫.cubeTest.a₁v K.nb.Kd K.nb.ε S.link.data S.link := (S.hcentre S.D S.hD).1.centre₁
  rw [hkd] at cZ₁
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), ∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨-, -, fm₁, -⟩ := hcha L Ω hΩ (C.toScales.toTorus S.pairSites₂) rfl
  obtain ⟨h, hh⟩ := H hMc hϱ hL hM h𝔫 h𝔱 S.t.1.formation S.ξ hYu hYX hYd hε.le (hε₁.trans (min_le_left _ _)) (V₀ := S.link.data) (Z := S.link) cV₁ cZ₁ hin hm (Y := S.innerRegion m) (by rw [hD₁]; rfl) (b := b) (hb ▸ hxb) (hb₂ ▸ hxI)
  have hmove (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ j (hj : j ≤ C.k), G.IsMoveOn (S.seq.layerBonds j hj ∩ C.bondsWithin j hj S.sites) (S.link.data.toComplex j) K.nb.ε ((S.v ((y : ℂ) * Complex.I)).thirdData S.centre S.D (pieceParameterLine S.s ((y : ℂ) * Complex.I)) j) :=
    fun j hj ↦ GaugeGroup.IsMoveOn.mono (fm₁ y hy j hj) subset_rfl (by linarith only [hε])
  have hseg (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := hh (V := (S.v ((y : ℂ) * Complex.I)).thirdData S.centre S.D (pieceParameterLine S.s ((y : ℂ) * Complex.I))) (hmove y hy)
    (Q := (S.v ((y : ℂ) * Complex.I)).pieceThird S.D (pieceParameterLine S.s ((y : ℂ) * Complex.I))) (S.third_eq (pieceParameterLine S.s ((y : ℂ) * Complex.I)) ((y : ℂ) * Complex.I))
  have hana (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ h ((S.v q.2).pieceThird S.D q.1)) (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) :=
    (hseg y hy).2.1 (P := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (S.v q.2).pieceThird S.D q.1) (x := (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)) rfl fun a _ ↦ (han.1 y hy a.1 a.2).1
  -- the line of the parameters
  obtain ⟨l, hl⟩ : ∃ l : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ, ∀ q, l q = (pieceParameterLine q.1 q.2, q.2) := ⟨_, fun _ ↦ rfl⟩
  have hlc : Continuous l := by
    rw [funext hl]
    refine Continuous.prodMk (continuous_pi fun j ↦ continuous_pi fun a ↦ ?_) continuous_snd
    change Continuous fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ ((q.1 j a).re : ℂ) + ((q.1 j a).im : ℂ) * q.2
    fun_prop
  have h00 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  have hl₀ : l (S.s, ((0 : ℝ) : ℂ)) = (pieceParameterLine S.s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I) := by rw [hl, h0, Complex.ofReal_zero]
  have hlr : Tendsto (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ ↦ l (q.1, (q.2 : ℂ))) (𝓝 (S.s, 0)) (𝓝 (pieceParameterLine S.s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [← hl₀]
    exact (hlc.comp (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))).tendsto (S.s, 0)
  -- the data near the real members
  have hmv : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (pieceParameterLine S.s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I),
      ∀ j ∈ Set.Iic C.k, ∀ hj : j ≤ C.k, G.IsMoveOn (S.seq.layerBonds j hj ∩ C.bondsWithin j hj S.sites) (S.link.data.toComplex j) K.nb.ε ((S.v q.2).thirdData S.centre S.D q.1 j) := by
    refine (eventually_all_finite (Set.finite_Iic C.k)).2 fun j hj ↦ eventually_all.2 fun hj ↦ ?_
    have hε₂ : K.nb.ε ≤ 1 / 1024 := hε₁.trans (min_le_right _ _)
    exact GaugeGroup.IsMoveOn.eventually (G := G) (T := S.seq.layerBonds j hj ∩ C.bondsWithin j hj S.sites) (V₀ := S.link.data.toComplex j) (V := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (S.v q.2).thirdData S.centre S.D q.1 j)
      (η := K.nb.ε / 18) (η' := K.nb.ε) (by linarith only [hε]) (by linarith only [hε, hε₂]) (fun a _ ↦ (S.link.data j a.1 a.2).2) (fm₁ 0 h00 j hj) (fun a ha ↦ (hthird.joint S.D S.hD S.s S.hs_mem 0 h00 j hj a ha).1.continuousAt) fun a ha ↦ (hthird.joint S.D S.hD S.s S.hs_mem 0 h00 j hj a ha).2
  have hfinal (η : ℝ → ScaleForms N C.size) (Wp : ℝ → Config N C.size) : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0),
      h ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) ∈ G.lie ∧ h ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) = S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) (m + 1) μ x := by
    filter_upwards [hlr.eventually hmv, hreal] with q hq hr
    rw [hl] at hq
    obtain ⟨V', hV'⟩ : ∃ V' : Data G C.toScales, ∀ j (a : Fin 4 × Site (C.cellNum j)), (S.v q.2).thirdData S.centre S.D (pieceParameterLine q.1 q.2) j a.1 a.2 ∈ G.carrier → (V' j a.1 a.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = (S.v q.2).thirdData S.centre S.D (pieceParameterLine q.1 q.2) j a.1 a.2 := by
      classical
      exact ⟨fun j ν y ↦ if h : (S.v q.2).thirdData S.centre S.D (pieceParameterLine q.1 q.2) j ν y ∈ G.carrier then ⟨_, h⟩ else 1, fun j a ha ↦ congrArg Subtype.val (dite_eq_left ha)⟩
    obtain ⟨F, hF, hlie, hval⟩ := (hh (V := (S.v q.2).thirdData S.centre S.D (pieceParameterLine q.1 q.2)) (fun j hj ↦ hq j hj hj) (Q := (S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) (S.third_eq (pieceParameterLine q.1 q.2) q.2)).2.2
      V' fun j hj a ha ↦ (hV' j a (hr j hj a ha)).symm
    refine ⟨hlie, hval.trans ?_⟩
    have hisG : LatticeKappa.IsGField G ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) := fun ν y ↦ by rw [hF]; exact (F ν y).2
    have hFe : (fun ν y ↦ ⟨(S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2) ν y, hisG ν y⟩ : GField G C.size) = F := funext fun ν ↦ funext fun y ↦ Subtype.ext (congrFun (congrFun hF ν) y)
    have hbe : ((μ, (C.cells m (Nat.le_of_succ_le hm)).cubeOf x) : Fin 4 × Site (C.cellNum m)) = b := Prod.ext hb₁.symm (by rw [← hb₂]; exact CubeGrid.cubeOf_centre (g := C.cells m (Nat.le_of_succ_le hm)) b.2)
    have hread : S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) (m + 1) μ x = S.innerField F m hm b := by
      have e₁ : S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) (m + 1) μ x = S.innerField (fun ν y ↦ ⟨(S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2) ν y, hisG ν y⟩) m hm (μ, (C.cells m (Nat.le_of_succ_le hm)).cubeOf x) :=
        (ite_eq_left hxξ).trans (dite_eq_left (⟨hisG, hm⟩ : LatticeKappa.IsGField G ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) ∧ m + 1 - 1 + 1 ≤ C.k))
      rw [e₁, hFe, hbe]
    rw [hread]
    have hcast : ∀ 𝔫 : StageNumbers C G, 𝔫 = S.Φ.c.stageNumbers S.Φ.s.g → boundaryValue 1 1 (fieldAverage C.toScales 𝔫.toBoundaryParams.hr m (Nat.le_of_succ_le hm) F b.1 b.2)
        (S.ℓ.toDomainSeq.localisedField 𝔫.toBoundaryParams.toBoundaryNumbers (S.innerRegion m) m hm (fieldAverage C.toScales 𝔫.toBoundaryParams.hr (m + 1) hm F) (fieldAverage C.toScales 𝔫.toBoundaryParams.hr m (Nat.le_of_succ_le hm) F) b.1 b.2) = S.innerField F m hm b := by
      rintro _ rfl
      rfl
    exact hcast S.A.𝔫 S.h𝔫
  refine ⟨fun q ↦ h ((S.v q.2).pieceThird S.D q.1), fun y hy ↦ ⟨hana y hy, ?_, ?_⟩, hfinal⟩
  · -- the values in `𝔤^c`
    have hline := eventually_mem_lieC_line (G := G) B.hG (F := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ h ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2))) (e₀ := S.s) (fun t ht ↦ ?_)
      ((hfinal (fun _ ↦ 0) fun _ ↦ 1).mono fun q hq ↦ GaugeGroup.lie_subset_lieC hq.1) y hy
    · exact hline.self_of_nhds
    have h₁ : Tendsto l (𝓝 (S.s, (t : ℂ) * Complex.I)) (𝓝 (pieceParameterLine S.s ((t : ℂ) * Complex.I), (t : ℂ) * Complex.I)) := by
      have e : l (S.s, (t : ℂ) * Complex.I) = (pieceParameterLine S.s ((t : ℂ) * Complex.I), (t : ℂ) * Complex.I) := hl _
      rw [← e]
      exact hlc.tendsto _
    refine (h₁.eventually (hana t ht).eventually_analyticAt).mono fun q hq ↦ ?_
    rw [hl] at hq
    have h₂ : AnalyticAt ℂ (fun z : ℂ ↦ (pieceParameterLine q.1 z, z)) q.2 := (AnalyticAt.pi fun j ↦ AnalyticAt.pi fun a ↦ analyticAt_pieceParameterLine q.1 _ j a).prod analyticAt_id
    exact AnalyticAt.comp_of_eq (g := fun p : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ h ((S.v p.2).pieceThird S.D p.1)) (f := fun z : ℂ ↦ (pieceParameterLine q.1 z, z)) (x := q.2) hq h₂ rfl
  · -- the bound
    have hε₂ : K.nb.ε ≤ 1 / 1024 := hε₁.trans (min_le_right _ _)
    calc ‖h ((S.v ((y : ℂ) * Complex.I)).pieceThird S.D (pieceParameterLine S.s ((y : ℂ) * Complex.I)))‖ ≤ C₀ * K.nb.ε * Real.exp (-(δ * (C.M₂ * C.R (m + 1)))) := (hseg y hy).1
      _ ≤ C₀ * Real.exp (-(δ * (C.M₂ * C.R (m + 1)))) := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₀ (hε₂.trans (by norm_num))) (Real.exp_pos _).le
      _ ≤ 1 / 8 * S.Φ.c.boundaryFieldRadius (m + 1) := hdec (m + 1) (Nat.succ_pos m) hm

/-- **The boundary field outside of the treated components** (Core, `eq:read-boundary-field`, `lem:chain-boundary-fields`(iii), `lem:chain-far`): at a bond of the reading set outside of the treated components the field `h^c` with `e^{ih^c} = M(W)M(W^p)⁻¹e^{iAd_κη}` continues from the real members to a holomorphic function of the parameters and the member, and it differs from `Ad_κη` by a small part of the room, since the bond is far from the components. -/
theorem forSmall_outerReadField [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ (e₁ : OperationConstants G B → ℕ) (ϑc : OperationConstants G B → ℝ), (∀ K, e₁ K = e₁ K.sizeFree) ∧ (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ e₁ K ≤ K.e → S.HasFirstCentre S.D (ϑc K) → S.HasThirdField →
    ∀ (g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (η : ℂ → ScaleForms N C.size) (Wp : ℝ → Config N C.size), S.IsArgumentRotation g η → S.IsPlain (S.v Complex.I).f (fun x ↦ (S.v x).F.pairConfig) S.D Wp →
    ∀ i, 1 ≤ i → i ≤ n → ∀ μ x, (μ, x) ∈ S.t.1.readBonds S.A.readSites i → x ∉ S.ξ.region →
    ∃ H : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → Matrix (Fin N) (Fin N) ℂ, (∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) ∧ H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) ∈ G.lieC ∧
        ‖H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) - Ad (S.argGauge (y * Complex.I) x) (η (y * Complex.I) i μ x)‖ ≤ 1 / 1024 * (S.Φ.c.boundaryFieldRadius i * 2⁻¹ ^ (n - i))) ∧
      ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), H (pieceParameterLine q.1 q.2, q.2) ∈ G.lie ∧ H (pieceParameterLine q.1 q.2, q.2) = S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) i μ x := by
  obtain ⟨q₀, Kf, hq₀, hKf, ϑc, hϑc, hplain⟩ := forSmall_plainAverages B
  have hδf (K : OperationConstants G B) : 0 < q₀ * min 1 K.Wc.δ := mul_pos hq₀ (lt_min one_pos K.Wc.δ_pos)
  obtain ⟨Kl, hKl, Hlog⟩ := exists_norm_logU_mul_expU_sub_le (N := N)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (1 / 16) (B.r / 8) := ⟨_, rfl⟩
  have ht₀ : 0 < t := by rw [ht]; exact lt_min (by norm_num) (div_pos B.hr.pos (by norm_num))
  have ht₁ : t ≤ 1 / 16 := ht.trans_le (min_le_left _ _)
  have ht₂ : t ≤ B.r / 8 := ht.trans_le (min_le_right _ _)
  refine ⟨fun K ↦ ⌈Real.log 12 / (26 * (q₀ * min 1 K.Wc.δ))⌉₊, ϑc, fun _ ↦ rfl, hϑc, ?_⟩
  refine (((hplain.and (forSmall_thirdAverages B)).and ((OperationFamily.forSmall_argGauge B).and (forSmall_fieldRadius_small B (τ := t / 4) (by positivity)))).and
    ((forSmall_fieldRoom B (C₀ := Kf) (δ := fun K ↦ q₀ * min 1 K.Wc.δ) (κ := 1) hKf hδf one_pos).and (forSmall_fieldRoom B (C₀ := fun K ↦ Kl * Kf K) (δ := fun K ↦ q₀ * min 1 K.Wc.δ) (κ := 1 / 1024) (fun K ↦ mul_nonneg hKl (hKf K)) hδf (by norm_num)))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨hpl, hth⟩, ⟨hgau, hrad⟩⟩, ⟨hroom₁, hroom₂⟩⟩ he hfc hthird g η Wp hη hWp i hi hin μ x hx hxξ
  have hroom₁ := hroom₁ (Nat.ceil_le.1 he)
  have hroom₂ := hroom₂ (Nat.ceil_le.1 he)
  have hL : 28 ≤ C.L := S.A.hL
  have hM : (C.L + 9) * C.M₂ ≤ C.M := (Nat.mul_le_mul_right C.M₂ (by nlinarith only [hL] : C.L + 9 ≤ C.L ^ 2)).trans (((pow_add C.L C.eM₂ 2).trans (mul_comm _ _)).symm.trans_le (Nat.pow_le_pow_right C.L_pos C.eM₂_add_two_le))
  -- the bond
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have hm : m + 1 ≤ C.k := hin.trans S.ℓ.ord_le
  have hmk : m ≤ C.k := Nat.le_of_succ_le hm
  have hmn : m ≤ n := Nat.le_of_succ_le hin
  have hxb : (μ, x) ∈ S.t.1.formation.boundaryBonds (m + 1) := hx.1
  have hxr : x ∈ S.A.readSites := hx.2.1
  have hxr' : x + C.L ^ m • unit C.size μ ∈ S.A.readSites := hx.2.2
  obtain ⟨b, hb, -, -⟩ := S.t.1.formation.exists_fineBond_of_mem_boundaryBonds hL hM hin hm hxb
  have hb₁ : b.1 = μ := congrArg Prod.fst hb
  have hb₂ : (C.cells m hmk).centre b.2 = x := congrArg Prod.snd hb
  have hbb : C.fineBond m hmk b ∈ S.t.1.formation.boundaryBonds (m + 1) := hb ▸ hxb
  have hbe : ((μ, (C.cells m hmk).cubeOf x) : Fin 4 × Site (C.cellNum m)) = b := Prod.ext hb₁.symm (by rw [← hb₂]; exact CubeGrid.cubeOf_centre (g := C.cells m hmk) b.2)
  obtain ⟨hbΩ, hbW, hbs⟩ := S.t.1.formation.bondCells_subset_linkSupport_of_mem_boundaryBonds hL hM hin hm hbb
  have hxs : x ∈ S.ℓ.support := hb₂ ▸ hbs
  have hun (j : ℕ) (hj : j ≤ C.k) (hjn : j ≤ n) : (C.cells j hj).IsUnion S.A.readSites :=
    (CubeGrid.isUnion_unionSites (g := C.pi n S.ℓ.ord_le) _).of_dvd ((by rw [C.cells_side j hj, C.cells_side n S.ℓ.ord_le]; exact pow_dvd_pow C.L hjn : (C.cells j hj).side ∣ (C.cells n S.ℓ.ord_le).side).trans (C.cells_side_dvd_pi S.ℓ.ord_le))
  have hbr : b ∈ C.bondsWithin m hmk S.A.readSites := by
    refine Scales.mem_bondsWithin.2 ⟨by rw [hb₂]; exact hxr, ?_⟩
    have e : (C.cells m hmk).centre (b.2 + unit (C.cellNum m) b.1) = (C.cells m hmk).centre b.2 + (C.cells m hmk).side • unit C.size b.1 := centre_add_unit_eq (C.cells m hmk) b.2 b.1
    have e' : (C.cells m hmk).centre b.2 + (C.cells m hmk).side • unit C.size b.1 = x + C.L ^ m • unit C.size μ := by rw [hb₂, hb₁, C.cells_side m hmk]
    exact (congrArg (fun u : Site C.size ↦ u ∈ S.A.readSites) (e.trans e')).mpr hxr'
  have hbc : C.bondCells hmk b ⊆ S.A.readSites := Scales.bondCells_subset (S := C.toScales) hmk (hun m hmk hmn) (Scales.mem_bondsWithin.1 hbr).1 (Scales.mem_bondsWithin.1 hbr).2
  have hdist (u : Site C.size) (hu : u ∈ C.bondCells hmk b) := S.t.1.formation.le_siteDist_region_of_mem_boundaryBonds hL hM S.ξ S.A.h𝒳 hin hm hbb (by rw [hb₂]; exact hxξ) hu
  have hdisj : Disjoint (C.bondCells hmk b) S.ξ.region := Finset.disjoint_left.2 fun u hu ↦ (hdist u hu).1
  obtain ⟨hpa, hpr⟩ := hpl hfc hthird m hmk b hbΩ (Finset.subset_inter hbc hbW) hdisj
  obtain ⟨hta, htr⟩ := hth hthird m hmk b hbΩ (Finset.subset_inter hbc hbW)
  have hxg : x ∈ S.gaugeSites := Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨hxr, hxs⟩, hxξ⟩
  obtain ⟨hga, hgr, hgb⟩ := hgau hthird x hxg
  have hrm : S.Φ.c.boundaryFieldRadius (m + 1) ≤ t / 4 := hrad (m + 1)
  have hpow₀ : (0 : ℝ) < 2⁻¹ ^ (n - (m + 1)) := by positivity
  have hpow₁ : (2⁻¹ : ℝ) ^ (n - (m + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- the factor and the exponent
  obtain ⟨W, hW⟩ : ∃ W : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ q, W q = C.complexAverages ((S.v q.2).pieceThird S.D q.1) m b.1 b.2 * (C.complexAverages (S.plainConfig q.2) m b.1 b.2)⁻¹ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → Matrix (Fin N) (Fin N) ℂ, ∀ q, X q = Ad (S.argGauge q.2 x) (η q.2 (m + 1) μ x) := ⟨_, fun _ ↦ rfl⟩
  have hWa (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : AnalyticAt ℂ (fun q ↦ (W q : Matrix (Fin N) (Fin N) ℂ)) (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) := by
    have h₁ : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (C.complexAverages (S.plainConfig q.2) m b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) :=
      AnalyticAt.comp_of_eq (g := fun z : ℂ ↦ (C.complexAverages (S.plainConfig z) m b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (f := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ q.2) (x := (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)) (hpa y hy).1 analyticAt_snd rfl
    have h₂ := (hta y hy).mul h₁.val_units_inv
    refine h₂.congr (.of_forall fun q ↦ ?_)
    beta_reduce
    rw [hW, Units.val_mul]
    rfl
  have hXa (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : AnalyticAt ℂ X (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) := by
    have h₁ : AnalyticAt ℂ (fun z : ℂ ↦ Ad (S.argGauge z x) (η z (m + 1) μ x)) ((y : ℂ) * Complex.I) := ((hga y hy).mul ((hη.analytic y hy).2 (m + 1) μ x)).mul (hga y hy).val_units_inv
    rw [funext hX]
    exact AnalyticAt.comp_of_eq (g := fun z : ℂ ↦ Ad (S.argGauge z x) (η z (m + 1) μ x)) (f := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ q.2) (x := (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)) h₁ analyticAt_snd rfl
  have hWb (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ‖(W (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ Kf K * Real.exp (-((q₀ * min 1 K.Wc.δ) * ((C.M * C.R n : ℝ) - 2 + 26 * (C.M * ((n - m - 2 : ℕ) : ℝ))))) := by
    rw [hW]
    exact (hpa y hy).2 _ fun u hu v hv ↦ (hdist u hu).2 v hv
  have hWt (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ‖(W (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t := by
    have h₁ : S.Φ.c.boundaryFieldRadius (m + 1) * 2⁻¹ ^ (n - (m + 1)) ≤ t / 4 * 1 := mul_le_mul hrm hpow₁ hpow₀.le (by positivity)
    linarith only [hWb y hy, hroom₁ m hin, h₁, ht₀]
  have hXt (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ‖X (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)‖ ≤ t := by
    rw [hX]
    have h₁ : ‖η ((y : ℂ) * Complex.I) (m + 1) μ x‖ < S.Φ.c.boundaryFieldRadius (m + 1) * (1 + 7 / 8 * 2⁻¹ ^ (n - (m + 1))) / 2 := (hη.field y hy (m + 1) hi hin μ x hx hxξ).2
    have h₂ : 0 < S.Φ.c.boundaryFieldRadius (m + 1) := by
      by_contra h
      have h₃ : S.Φ.c.boundaryFieldRadius (m + 1) * (1 + 7 / 8 * 2⁻¹ ^ (n - (m + 1))) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
      linarith only [h₁, h₃, norm_nonneg (η ((y : ℂ) * Complex.I) (m + 1) μ x)]
    have h₃ : S.Φ.c.boundaryFieldRadius (m + 1) * (1 + 7 / 8 * 2⁻¹ ^ (n - (m + 1))) ≤ S.Φ.c.boundaryFieldRadius (m + 1) * 2 := mul_le_mul_of_nonneg_left (by linarith only [hpow₁]) h₂.le
    linarith only [(hgb y hy (η ((y : ℂ) * Complex.I) (m + 1) μ x)).1, h₁, h₃, hrm]
  have hbd (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := Hlog (W := W (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)) (X := X (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)) (t := t) (ht₁.trans (by norm_num)) (hWt y hy) (hXt y hy)
  have hana (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : AnalyticAt ℂ (fun q ↦ (-Complex.I) • Average.logU (W q * expU (Complex.I • X q))) (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) :=
    analyticAt_logU_mul_expU (W := W) (X := X) (e := (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)) (hWa y hy) (hXa y hy) ((hbd y hy).1.trans_lt (by linarith only [ht₁]))
  -- the line of the parameters
  obtain ⟨l, hl⟩ : ∃ l : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ, ∀ q, l q = (pieceParameterLine q.1 q.2, q.2) := ⟨_, fun _ ↦ rfl⟩
  have hlc : Continuous l := by
    rw [funext hl]
    refine Continuous.prodMk (continuous_pi fun j ↦ continuous_pi fun a ↦ ?_) continuous_snd
    change Continuous fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ ((q.1 j a).re : ℂ) + ((q.1 j a).im : ℂ) * q.2
    fun_prop
  have h00 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  have hl₀ : l (S.s, ((0 : ℝ) : ℂ)) = (pieceParameterLine S.s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I) := by rw [hl, h0, Complex.ofReal_zero]
  have hlr : Tendsto (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ ↦ l (q.1, (q.2 : ℂ))) (𝓝 (S.s, 0)) (𝓝 (pieceParameterLine S.s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [← hl₀]
    exact (hlc.comp (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))).tendsto (S.s, 0)
  have hsnd : Tendsto (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ ↦ q.2) (𝓝 (S.s, 0)) (𝓝 0) := continuous_snd.tendsto (S.s, (0 : ℝ))
  -- the factor is near one at the real members
  have hnear : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), ‖((W (l (q.1, (q.2 : ℂ))) * expU (Complex.I • X (l (q.1, (q.2 : ℂ)))) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < B.r := by
    have h₁ : ContinuousAt (fun q ↦ ‖((W q * expU (Complex.I • X q) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖) (pieceParameterLine S.s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I) :=
      (((hWa 0 h00).mul (analyticAt_expU_I_smul (hXa 0 h00))).continuousAt.sub continuousAt_const).norm
    exact hlr.eventually (h₁.eventually_lt continuousAt_const ((hbd 0 h00).1.trans_lt (by linarith only [ht₂, B.hr.pos])))
  have hfinal : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), (-Complex.I) • Average.logU (W (pieceParameterLine q.1 q.2, (q.2 : ℂ)) * expU (Complex.I • X (pieceParameterLine q.1 q.2, (q.2 : ℂ)))) ∈ G.lie ∧
      (-Complex.I) • Average.logU (W (pieceParameterLine q.1 q.2, (q.2 : ℂ)) * expU (Complex.I • X (pieceParameterLine q.1 q.2, (q.2 : ℂ)))) = S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) (m + 1) μ x := by
    filter_upwards [hnear, htr, hsnd.eventually hpr, hsnd.eventually hgr, hsnd.eventually hη.real, hsnd.eventually hWp] with q h₁ h₂ h₃ h₄ h₅ h₆
    rw [hl] at h₁
    constructor
    · have hmem : W (pieceParameterLine q.1 q.2, (q.2 : ℂ)) * expU (Complex.I • X (pieceParameterLine q.1 q.2, (q.2 : ℂ))) ∈ G.carrier := by
        rw [hW, hX]
        exact G.carrier.mul_mem (G.carrier.mul_mem h₂ (G.carrier.inv_mem h₃)) (RetainedSmallField.expU_mem_of_lie (GaugeGroup.Ad_mem_lie h₄ (h₅.2 (m + 1) μ x)))
      obtain ⟨A, hA, -, -, hlog, -⟩ := B.hr.chart _ hmem h₁.le
      have e : (-Complex.I) • Average.logU (W (pieceParameterLine q.1 q.2, (q.2 : ℂ)) * expU (Complex.I • X (pieceParameterLine q.1 q.2, (q.2 : ℂ)))) = A := by
        rw [Average.logU, hlog, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      rw [e]
      exact hA
    · have hav : C.complexAverages (Wp q.2) m b.1 b.2 = C.complexAverages (S.plainConfig q.2) m b.1 b.2 := Scales.complexAverages_congr (S := C.toScales) (hn := S.ℓ.ord_le) (Y := S.A.readSites) (hun n S.ℓ.ord_le le_rfl) h₆ hmn (hi := hmk) hbr
      have e₁ : S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) (m + 1) μ x = (-Complex.I) • Average.logU (C.complexAverages ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) m μ ((C.cells m hmk).cubeOf x) * (C.complexAverages (Wp q.2) m μ ((C.cells m hmk).cubeOf x))⁻¹ * expU (Complex.I • Ad (S.argGauge q.2 x) (η q.2 (m + 1) μ x))) :=
        (ite_eq_right hxξ).trans (dite_eq_left (hmk : m + 1 - 1 ≤ C.k))
      have hbc₂ : (C.cells m hmk).cubeOf x = b.2 := congrArg Prod.snd hbe
      rw [e₁, hW, hX, hbc₂, ← hb₁, hav]
  refine ⟨fun q ↦ (-Complex.I) • Average.logU (W q * expU (Complex.I • X q)), fun y hy ↦ ⟨hana y hy, ?_, ?_⟩, hfinal⟩
  · -- the values in `𝔤^c`
    have hline := eventually_mem_lieC_line (G := G) B.hG (F := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (-Complex.I) • Average.logU (W (pieceParameterLine q.1 q.2, q.2) * expU (Complex.I • X (pieceParameterLine q.1 q.2, q.2)))) (e₀ := S.s) (fun t' ht' ↦ ?_)
      (hfinal.mono fun q hq ↦ GaugeGroup.lie_subset_lieC hq.1) y hy
    · exact hline.self_of_nhds
    have h₁ : Tendsto l (𝓝 (S.s, (t' : ℂ) * Complex.I)) (𝓝 (pieceParameterLine S.s ((t' : ℂ) * Complex.I), (t' : ℂ) * Complex.I)) := by
      have e : l (S.s, (t' : ℂ) * Complex.I) = (pieceParameterLine S.s ((t' : ℂ) * Complex.I), (t' : ℂ) * Complex.I) := hl _
      rw [← e]
      exact hlc.tendsto _
    refine (h₁.eventually (hana t' ht').eventually_analyticAt).mono fun q hq ↦ ?_
    rw [hl] at hq
    have h₂ : AnalyticAt ℂ (fun z : ℂ ↦ (pieceParameterLine q.1 z, z)) q.2 := (AnalyticAt.pi fun j ↦ AnalyticAt.pi fun a ↦ analyticAt_pieceParameterLine q.1 _ j a).prod analyticAt_id
    exact AnalyticAt.comp_of_eq (g := fun p : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (-Complex.I) • Average.logU (W p * expU (Complex.I • X p))) (f := fun z : ℂ ↦ (pieceParameterLine q.1 z, z)) (x := q.2) hq h₂ rfl
  · -- the distance from the rotated field
    have h₁ : ‖(-Complex.I) • Average.logU (W (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) * expU (Complex.I • X (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I))) - X (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)‖ ≤ Kl * (Kf K * Real.exp (-((q₀ * min 1 K.Wc.δ) * ((C.M * C.R n : ℝ) - 2 + 26 * (C.M * ((n - m - 2 : ℕ) : ℝ)))))) := (hbd y hy).2.trans (mul_le_mul_of_nonneg_left (hWb y hy) hKl)
    rw [← mul_assoc] at h₁
    exact (congrArg norm (congrArg (HSub.hSub ((-Complex.I) • Average.logU (W (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) * expU (Complex.I • X (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I))))) (hX (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)).symm)).trans_le (h₁.trans (hroom₂ m hin))

end CoreLean.WilsonLoop

end
