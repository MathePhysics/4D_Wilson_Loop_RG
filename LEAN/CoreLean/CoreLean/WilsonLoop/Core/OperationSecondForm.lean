module

public import CoreLean.WilsonLoop.Core.DecayingForm
public import CoreLean.WilsonLoop.Core.FieldDecayAtSites
public import CoreLean.WilsonLoop.Core.OperationSecondPoint
public import CoreLean.WilsonLoop.Core.FramedSourceFieldBounds
public import CoreLean.WilsonLoop.Core.SmallSystems

/-!
# The fields of the first two links on every bond

Core, `prop:parameter-field`(iii), `prop:boundary-fields`, `prop:membership-operation`: the constraint fields of the first two fields are small with a factor which is chosen before the thresholds, and so the fields themselves are small, and decay from the treated components, in the unit of each site, on all of `Y₂` and not only near its boundary.

* `DomainSeq.spacingAt_mul_norm_AdF1_paramCubeField_le`: the bound of a field with parameters on every bond, in the gauge of its frame.
* `forSmall_formDecay`: **the clause `form_decay` of a family of points** at an argument of the first two links.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational Transports Lattices SeqDom SequenceAverages PairConcrete SequenceIndex WalkFamilies WalkLocal Blocks Cubes Label Label.TermPieceChain Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A field with parameters on every bond in the gauge of its frame** (Core, `prop:parameter-field`(iii), (v), `eq:summation`): `a_i‖Ad_k⁻¹𝓗(b)‖ ≤ 8C₁₉c₁(½, δ₅)c₁₂/q`, for a constraint field which is small with the factor `q ≥ 1`. -/
theorem DomainSeq.spacingAt_mul_norm_AdF1_paramCubeField_le {hG : G.LieInput} {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R} {n : ℕ} {hn : n ≤ C.k} {κ : ℝ}
    {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {q : ℝ}
    (h : D.IsCubeFieldDefined E A₀ s F B) (hq : 1 ≤ q) (h𝔟 : D.IsSmallCubeData E A₀ s F q 𝔟) (μ : Fin 4) (x : Site C.size) :
    D.spacingAt x * ‖AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟) μ x‖ ≤ E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (E.c₁₂ / q)) := by
  obtain ⟨H, hH⟩ : ∃ H : Form1 N C.size, H = AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟) := ⟨_, rfl⟩
  have h₁ : yNorm (F.config.cast D.size_eq_N0) E.β (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeField E A₀ s F 𝔟))) (blkPt (x.cast D.size_eq_N0)) ≤
      E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (E.c₁₂ / q)) * Real.exp (-(E.θ / 4 * 0)) :=
    DomainSeq.decaysFrom_paramCubeField_of_le (D := D) (E := E) (A₀ := A₀) (s := s) (F := F) (B := B) (𝔟 := 𝔟) (y := blkPt (x.cast D.size_eq_N0)) (t := 0) (r := E.c₁₂) h hq h𝔟 h𝔟.le fun c _ _ ↦ SeqDom.dF_nonneg _ _ _
  rw [← PairFrame.cast_AdF1_gauge_inv, ← hH, mul_zero, neg_zero, Real.exp_zero, mul_one] at h₁
  rw [← hH]
  have h₃ : D.spacingAt x * ‖fun i ↦ Form1.cast D.size_eq_N0 H i (x.cast D.size_eq_N0)‖ ≤ yNorm (F.config.cast D.size_eq_N0) E.β (Form1.cast D.size_eq_N0 H) (blkPt (x.cast D.size_eq_N0)) := by
    rw [DomainSeq.spacingAt_eq_vectorBlockSpacing]
    exact (site_le_yNorm (F.config.cast D.size_eq_N0) E.β (Form1.cast D.size_eq_N0 H) (x.cast D.size_eq_N0)).1
  have h₄ : ‖H μ x‖ ≤ ‖fun i ↦ Form1.cast D.size_eq_N0 H i (x.cast D.size_eq_N0)‖ := by
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm (fun i ↦ Form1.cast D.size_eq_N0 H i (x.cast D.size_eq_N0)) μ)
    rw [Form1.cast_apply_cast]
  exact (mul_le_mul_of_nonneg_left h₄ (C.toScales.spacing_pos _).le).trans (h₃.trans h₁)

variable [CompactSpace G.carrier]

/-- **The fields of the first two links are small and decay from the treated components** (Core, `prop:parameter-field`(iii), `lem:kept-anchors`(i), `prop:membership-operation`): for every bound `ϑ` there is a factor `b₀`, which depends on `ϑ` and the numbers of the walks, such that for small couplings at every argument of the first two links whose constraint fields are small with the factor `b₀`, the two fields have their values in `𝔤^c` and are at most `ϑ e^{-½δ₅d}` in the unit of the site, for the weighted distance `d` of the new sequence from the treated components. The transformation of the first frame is `1`, and that of the second frame is close to a real one on `Y₂`. -/
theorem forSmall_formDecay (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) :
    ∃ b₀ : OperationConstants G B → ℝ, (∀ K, 16 ≤ b₀ K) ∧ ∀ (ν : OperationConstants G B → LinkNumbers (N := N)) (Cs : OperationConstants G B → ℝ → ℝ) (K : OperationConstants G B) (Cb : ℝ) (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (D : S.t.1.label.ChainDomains) (m : S.LinkMaps) (ε t tΛ τ₀ : ℝ)
        (B₀ : FlowBase N C.toScales) (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔄 : Form1 N C.size) (u : S.A.TermPiecePoint) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ), S.A.IsPieceStage D → 0 ≤ ε → 0 ≤ t → 0 ≤ tΛ →
        S.IsLinkMaps fc D (ν K.sizeFree) ε t tΛ m → S.IsLinkPoint fc D (ν K.sizeFree) m (b₀ K) ε t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) B₀ g 𝔄 u s → u.F.gauge = 1 →
        (S.A.h𝒳.chainNewSeq S.A.hL).IsDecayingForm G (S.A.h𝒳.chainNewSeq S.A.hL) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃ ∩ (S.t.1.label.linkSupport ∪ S.t.1.label.treatedRegion S.ξ.treated)) (S.t.1.label.treatedRegion S.ξ.treated) (ϑ K) (S.A.E.label.θ / 4) (u.outerPieceArguments D s).form₃ ∧
          outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].IsDecayingForm G (S.A.h𝒳.chainNewSeq S.A.hL) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∩ (S.t.1.label.linkSupport ∪ S.t.1.label.treatedRegion S.ξ.treated)) (S.t.1.label.treatedRegion S.ξ.treated) (ϑ K) (S.A.E.label.θ / 4) (u.outerPieceArguments D s).form₂ := by
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : OperationConstants G B → ℝ, X₀ = fun K ↦ 2 * (siteDecayConst B.L K.Wc.C₁₉ (K.Wc.δ / 4) * K.Wc.c₁₂) := ⟨_, rfl⟩
  have hX₀₀ (K : OperationConstants G B) : 0 ≤ X₀ K := by
    rw [hX₀]
    exact mul_nonneg (by norm_num) (mul_nonneg (siteDecayConst_nonneg B.L K.Wc.C₁₉_nonneg (K.Wc.δ / 4)) K.Wc.c₁₂_pos.le)
  refine ⟨fun K ↦ max 16 (X₀ K / ϑ K), fun K ↦ le_max_left _ _, fun ν Cs K Cb T f c ϖ hf h₁ h₂ h₃ ↦ ?_⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = max 16 (X₀ K / ϑ K) := ⟨_, rfl⟩
  have hb₁ : 1 ≤ b₀ := hb₀ ▸ (by norm_num : (1 : ℝ) ≤ 16).trans (le_max_left _ _)
  have hb₂ : X₀ K / b₀ ≤ ϑ K := by
    have q₁ : X₀ K / ϑ K ≤ b₀ := hb₀ ▸ le_max_right _ _
    have q₂ : X₀ K ≤ b₀ * ϑ K := (div_le_iff₀ (hϑ K)).1 q₁
    exact (div_le_iff₀ (one_pos.trans_le hb₁)).2 (by rwa [mul_comm (ϑ K) b₀])
  -- the smallness of the number `ς`
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (ν K.sizeFree).K₁ := ⟨_, rfl⟩
  have hK₁₁ : 1 ≤ K₁ := hK₁ ▸ (ν K.sizeFree).one_le.2.2.2
  have hP : 0 < 4 * (K₁ * (1 + K₁)) := by positivity
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min (ν K.sizeFree).ϑ₁ (1 / (4 * (K₁ * (1 + K₁)))) := ⟨_, rfl⟩
  have hq₀ : 0 < q := hq ▸ lt_min (ν K.sizeFree).pos.1 (one_div_pos.2 hP)
  have hq₁ : q ≤ (ν K.sizeFree).ϑ₁ := hq ▸ min_le_left _ _
  have hq₂ : K₁ * (1 + K₁) * q ≤ 1 / 4 := by
    have r₁ : q ≤ 1 / (4 * (K₁ * (1 + K₁))) := hq ▸ min_le_right _ _
    have r₂ : q * (4 * (K₁ * (1 + K₁))) ≤ 1 := (le_div_iff₀ hP).1 r₁
    linarith only [r₂]
  have hCs : 0 < |Cs K.sourceFree Cb| + 1 := by positivity
  have hf₀ : 0 < f := one_pos.trans_le hf
  refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ (div_pos hq₀ hCs) 8).mono fun a C hnum n S fc D m ε t tΛ τ₀ B₀ g 𝔄 u s hst hε ht htΛ hm L hgF ↦ ?_
  obtain ⟨hpos, hsm, -, -, hR⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  obtain ⟨ς, hς⟩ : ∃ ς : ℝ, ς = Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hςq : ς ≤ q := by
    have e₁ : S.Φ.ρ.ρ₀ n = a.α₀ n / f := by
      rw [S.hρ]
      change a.α₀ (min n C.k) / f = a.α₀ n / f
      rw [min_eq_left hn]
    have e₂ : 0 < a.α₀ n := (hpos n hn).2.2.2.2.1
    have e₃ : a.α₀ n ≤ q / (|Cs K.sourceFree Cb| + 1) := (hsm n hn).2.2.2.1
    have e₄ : 0 ≤ S.Φ.ρ.ρ₀ n := e₁ ▸ (div_pos e₂ hf₀).le
    have e₅ : S.Φ.ρ.ρ₀ n ≤ q / (|Cs K.sourceFree Cb| + 1) := (e₁ ▸ div_le_self e₂.le hf : S.Φ.ρ.ρ₀ n ≤ a.α₀ n).trans e₃
    have e₆ : S.Φ.ρ.ρ₀ n * (|Cs K.sourceFree Cb| + 1) ≤ q := (le_div_iff₀ hCs).1 e₅
    have e₇ : Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n ≤ |Cs K.sourceFree Cb| * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_right (le_abs_self _) e₄
    rw [hς]
    linarith only [e₄, e₆, e₇]
  beta_reduce at L
  rw [← hς, ← hb₀] at L
  -- the conclusions of the first link, with the transformation of the first frame
  obtain ⟨A', hA'⟩ : ∃ A' : Form1 N C.size, S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (ν K.sizeFree).C₃ t τ₀ ε (ν K.sizeFree).ϑ₁ B₀ 𝔄 A' (u.outerPieceArguments D s) := L.firstArgument
  obtain ⟨m₃, m₂, hsrc, hm₃, hm₂, -, hle⟩ := L.secondArgument.exists_le
  have hC₂₄ : 0 ≤ (ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * ε := mul_nonneg (mul_nonneg (zero_le_one.trans (ν K.sizeFree).one_le.2.1) (by positivity)) hε
  have hout := hm.firstOutput τ₀ ς B₀ 𝔄 A' (u.outerPieceArguments D s) hA' (fun X hX hXY b' hb' ↦ L.secondArgument.cutReference_eq X hX hXY b' hb') m₃ hm₃ hsrc (by linarith only [hle, hm₂, ht, htΛ, hC₂₄]) (hςq.trans hq₁)
  have hsK : K₁ * (ς + K₁ * ς) ≤ 1 / 4 := by
    have r₁ : K₁ * (1 + K₁) * ς ≤ K₁ * (1 + K₁) * q := mul_le_mul_of_nonneg_left hςq (by positivity)
    linarith only [r₁, hq₂, show K₁ * (ς + K₁ * ς) = K₁ * (1 + K₁) * ς by ring]
  rw [hK₁] at hsK
  have hsup : S.A.E.IsSupplied K.Wc K.γw := S.hE
  have hX : 2 * (siteDecayConst B.L K.Wc.C₁₉ (K.Wc.δ / 4) * (K.Wc.c₁₂ / b₀)) = X₀ K / b₀ := by
    rw [hX₀]
    ring
  have hY₀ : 0 ≤ siteDecayConst B.L K.Wc.C₁₉ (K.Wc.δ / 4) * (K.Wc.c₁₂ / b₀) := mul_nonneg (siteDecayConst_nonneg B.L K.Wc.C₁₉_nonneg (K.Wc.δ / 4)) (div_nonneg K.Wc.c₁₂_pos.le (zero_le_one.trans hb₁))
  refine ⟨fun b hb ↦ ⟨L.first_mem b.1 b.2, fun r hr ↦ ?_⟩, fun b hb ↦ ⟨L.second_mem b.1 b.2, fun r hr ↦ ?_⟩⟩
  · -- the first field, whose frame has the transformation `1`
    obtain ⟨hdef, hdata⟩ := L.first b₀ hb₁ le_rfl
    have hfield : (S.A.h𝒳.chainNewSeq S.A.hL).spacingAt b.2 * ‖AdF1 u.F.gauge⁻¹ (u.outerPieceArguments D s).form₃ b.1 b.2‖ ≤ siteDecayConst C.L S.A.E.new.C₁₉ S.A.E.new.θ * (S.A.E.new.c₁₂ / b₀) * Real.exp (-(S.A.E.new.θ / 4 * r)) :=
      AreSmallOld.spacingAt_mul_norm_firstField_le (h𝒳 := S.A.h𝒳) (hL := S.A.hL) hdef.of_shrink hb₁ hdata b.1 b.2 hr
    have hAd : AdF1 u.F.gauge⁻¹ (u.outerPieceArguments D s).form₃ b.1 b.2 = (u.outerPieceArguments D s).form₃ b.1 b.2 := by
      rw [hgF, inv_one, AdF1, Pi.one_apply, Ad_one]
    rw [hAd, hsup.new.C₁₉_eq, hsup.new.θ_eq, hsup.new.c₁₂_eq, S.hCL] at hfield
    rw [hsup.label.θ_eq]
    exact hfield.trans (mul_le_mul_of_nonneg_right (by linarith only [hX, hb₂, hY₀]) (Real.exp_nonneg _))
  · -- the second field
    obtain ⟨-, -, hY₃, -, -, -, -⟩ := (S.isPieceGeometry (hR n hn)).outerStageDomains (D := D) hst
    obtain ⟨hx₂, hxW⟩ : b.2 ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ ∧ b.2 ∈ S.t.1.label.linkSupport ∪ S.t.1.label.treatedRegion S.ξ.treated := mem_inter.1 (mem_bondsIn.1 hb).1
    have hxs : b.2 ∈ (C.pi n S.t.1.label.ord_le).unionSites (Cubes.shrink 1 D.Y₃) ∩ (S.t.1.label.linkSupport ∪ S.t.1.label.treatedRegion S.ξ.treated) := mem_inter.2 ⟨CubeGrid.unionSites_mono (CubeGrid.enlargeSites_unionSites_subset_iff.1 hY₃) hx₂, hxW⟩
    have hxY : b.2 ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).Y := mem_inter.2 ⟨hY₃ (CubeGrid.subset_enlargeSites _ 1 _ hx₂), hxW⟩
    obtain ⟨F, hF⟩ : ∃ F : PairFrame N C.size, F = (u.pieceFrames D s).first := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H : Form1 N C.size, H = (u.outerPieceArguments D s).form₂ := ⟨_, rfl⟩
    have hAd : ‖H b.1 b.2‖ ≤ 2 * ‖AdF1 F.gauge⁻¹ H b.1 b.2‖ := by
      have r₁ : H b.1 b.2 = Ad (F.gauge b.2) (AdF1 F.gauge⁻¹ H b.1 b.2) := by rw [AdF1, Pi.inv_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
      have r₂ : F.gauge = m.firstGauge D B₀ 𝔄 (u.outerPieceArguments D s).form₃ := hF ▸ L.frame_gauge
      have r₃ : ‖Ad (F.gauge b.2) (AdF1 F.gauge⁻¹ H b.1 b.2)‖ ≤ 2 * ‖AdF1 F.gauge⁻¹ H b.1 b.2‖ := by
        rw [r₂]
        exact (hout.isFirstFrame.norm_Ad_le hxs (hout.norm_gauge_sub_one_le b.2 hxY) hsK _).1
      exact (congrArg norm r₁).trans_le r₃
    obtain ⟨hdef, hdata⟩ := L.second b₀ hb₁ le_rfl
    have hfield : outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].spacingAt b.2 * ‖AdF1 F.gauge⁻¹ H b.1 b.2‖ ≤ siteDecayConst C.L S.A.E.outer.C₁₉ S.A.E.outer.θ * (S.A.E.outer.c₁₂ / b₀) * Real.exp (-(S.A.E.outer.θ / 4 * r)) := by
      rw [hH, hF]
      exact AreSmallOld.spacingAt_mul_norm_secondField_le (h𝒳 := S.A.h𝒳) (hL := S.A.hL) hdef.of_shrink hb₁ hdata b.1 b.2 hr
    rw [hsup.outer.C₁₉_eq, hsup.outer.θ_eq, hsup.outer.c₁₂_eq, S.hCL] at hfield
    rw [hsup.label.θ_eq, ← hH]
    have hsp : 0 ≤ outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].spacingAt b.2 := (C.toScales.spacing_pos _).le
    have r₄ : outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].spacingAt b.2 * ‖H b.1 b.2‖ ≤ outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].spacingAt b.2 * (2 * ‖AdF1 F.gauge⁻¹ H b.1 b.2‖) := mul_le_mul_of_nonneg_left hAd hsp
    have r₅ : X₀ K / b₀ * Real.exp (-(K.Wc.δ / 4 / 4 * r)) ≤ ϑ K * Real.exp (-(K.Wc.δ / 4 / 4 * r)) := mul_le_mul_of_nonneg_right hb₂ (Real.exp_nonneg _)
    rw [← hX] at r₅
    linarith only [r₄, hfield, r₅]

end CoreLean.WilsonLoop

end
