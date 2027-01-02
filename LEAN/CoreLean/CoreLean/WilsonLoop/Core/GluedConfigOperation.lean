module

public import CoreLean.WilsonLoop.Core.GluedConfigRows
public import CoreLean.WilsonLoop.Core.LabelDataMoves
public import CoreLean.WilsonLoop.Core.OuterRowAverages
public import CoreLean.WilsonLoop.Core.OuterStageRows
public import CoreLean.WilsonLoop.Core.ThirdOuterRows

/-!
# The data of the label against the averages of the glued configuration of an operation

Core, `eq:third-constraint`, for small couplings: in a component in `Y₂` the data of the label at a point of the family are small moves of the real data of the centre, and on every bond of a layer of the label in the set `X^{∼-1}` they are `e^{il}` times the average of the glued configuration, with `l` of the size `ε_n + ρ_{0,n}`.

## Main statements

* `Label.AreSmallOld.IsInnerConfig`: the configuration of the inner problem.
* `forSmall_labelMoves`: the data of the label in the components in `Y₂`.
* `forSmall_eventually_secondAverages`, `forSmall_secondAverages`: the averages of the second configuration, near a point of the segment and at it.
* `forSmall_gluedRows`: **the rows of the glued configuration**.

## References

* Core, `eq:third-constraint`, `lem:label-data-complex`, `prop:third-configuration`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Label Cubes Blocks Lattices SeqDom AverageHolo OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] in
/-- **The configuration of the inner problem** (Core, `lem:inner-regular`): it is `1` on the bonds which do not lie in `𝒲₂`, and its averages on the bonds of the inner sequence in `𝒲₂` are the data of the inner problem, the field `F` of the term next to the old region and `1` elsewhere. -/
structure Label.AreSmallOld.IsInnerConfig {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔫 : StageNumbers C G) (hL : 28 ≤ C.L) (F : Data G C.toScales) (U₂ : Config N C.size) : Prop where
  eq_one : ∀ b ∉ bondsIn (ℓ.chainNbhd P 𝒳 2), U₂ b.1 b.2 = 1
  averages_eq : ∀ j (hj : j ≤ C.k), ∀ b ∈ (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁ 𝔫.toBoundaryParams.eMc_le_eM).layerBonds j hj, b ∈ C.bondsWithin j hj (ℓ.chainNbhd P 𝒳 2) → C.complexAverages U₂ j b.1 b.2 = (ℓ.chainInnerData P 𝒳 F).toComplex j b.1 b.2

/-- **The data of the label in the components in `Y₂`** (Core, `lem:label-data-complex`): for small couplings they are on the bonds of the layers of the label in `X^{∼-1}` moves of the real data of the centre, by at most any number which is chosen before the couplings. -/
theorem forSmall_labelMoves (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.SecondLink → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ →
    ∀ i (hi : i ≤ C.k), G.IsMoveOn (S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X)) ((S.A.centre.chain.labelData X).toComplex i) (ϑ K) ((S.args (y * Complex.I)).labelData X i) := by
  obtain ⟨Kc, c₀, hKc, hc₀, Hmv⟩ := HasSupportMovedMinimiser.exists_isMoveOn_labelData (hr := B.hr) (hG := B.hG) (Kd := B.Kd) B.moved
  have hcex : ∀ K : OperationConstants G B, ∃ c : ℝ, 0 < c ∧ (B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc ∧ K.nb.ε ≤ c₀ → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 B.Kd (2 * (K.nb.ε / 2)) Z → ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ y) →
      ∀ {W : ComplexData N C.toScales}, (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) y (W i)) → ∀ {A : Label.StageForms N C n P} {δ : ℝ}, 0 ≤ δ →
      (∀ (m : ℕ) (hm : P.oldOrder n + m < n), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le) (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m (P.oldOrder n + m)) δ (hX.pairLabelData hL 𝔫 Z W A m (P.oldOrder n + m))) → Kc ^ P.depth * y + δ ≤ 1 / 16 →
      ∀ i (hi : i ≤ C.k), G.IsMoveOn (ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (ℓ.componentInterior X)) ((hX.realLabelData hL 𝔫 Z.data Z.coord 0).toComplex i) (3 / 2 * (Kc ^ P.depth * y + δ)) (hX.pairLabelData hL 𝔫 Z W A 0 i)) := by
    intro K
    by_cases h : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc ∧ K.nb.ε ≤ c₀
    · obtain ⟨c, hc, H⟩ := Hmv h.1 (K.nb.ε / 2) (half_pos K.hε.1) (by linarith only [h.2])
      exact ⟨c, hc, fun _ ↦ H⟩
    · exact ⟨1, one_pos, fun h' ↦ absurd h' h⟩
  choose c hc using hcex
  have hτ (K : OperationConstants G B) : 0 < min (c K) (min (1 / 32) (ϑ K / 3)) := lt_min (hc K).1 (lt_min (by norm_num) (by linarith only [hϑ K]))
  have hmono : ForSmallOperations B fun {_ _ _ _ _ a C _} _ ↦ (∀ i ≤ C.k, 0 < a.ε i) ∧ ∀ i j, i ≤ j → j ≤ C.k → a.ε i ≤ a.ε j :=
    ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C h n S _ _ _ ↦ ⟨fun i hi ↦ (h.1 i hi).2.2.1, h.2.2.1⟩⟩⟩
  refine (((forSmall_constants B 0 hc₀).and hmono).and (forSmall_operationDepthPower B (Kc := fun _ ↦ Kc) (A := fun K ↦ K.Cς + 1) (fun _ ↦ hKc) (fun K ↦ by linarith only [K.hCς]) hτ)).mono ?_
  intro K T f c' ϖ' a C n S ⟨⟨⟨hMc, _, hεc⟩, hεpos, hεm⟩, Hdep⟩ L y hy X hX hXY i hi
  have hcomp := S.hv.component S.D S.hD y hy X (mem_componentsIn.2 ⟨hX, hXY⟩) hX
  rw [S.hnb] at hcomp
  rw [K.hKd] at hcomp
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = y * Complex.I := ⟨_, rfl⟩
  rw [← hz] at hcomp ⊢
  have hXs' := S.A.h𝒳 X hX
  have hnk : n ≤ C.k := S.ℓ.ord_le
  have hρ₀ : 0 ≤ S.Φ.ρ.ρ₀ n := S.hΦ.valid.ρ₀_nonneg n
  have hε₀ : 0 < a.ε n := hεpos n hnk
  have hCςK := K.hCς
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (K.Cς + 1) * (a.ε n + S.Φ.ρ.ρ₀ n) := ⟨_, rfl⟩
  have hs₀ : 0 < s := hs ▸ mul_pos (by linarith only [hCςK]) (by linarith only [hε₀, hρ₀])
  have hsε : K.Cς * a.ε n ≤ s := by
    have h₁ := mul_nonneg hCςK hρ₀
    rw [hs]
    linarith only [h₁, hε₀, hρ₀]
  have hςs : S.ς ≤ s := by
    have h₁ : S.ς ≤ K.Cς * S.Φ.ρ.ρ₀ n := S.hς
    have h₄ : 0 ≤ K.Cς * a.ε n := mul_nonneg hCςK hε₀.le
    rw [hs]
    linarith only [h₁, h₄, hε₀, hρ₀]
  have hdep := Hdep ⟨X, hX⟩
  rw [← hs] at hdep
  obtain ⟨hd₁, hd₂⟩ := le_min_iff.1 hdep
  obtain ⟨hd₂, hd₃⟩ := le_min_iff.1 hd₂
  have hpow : s ≤ Kc ^ (S.op n).depth * s := le_mul_of_one_le_left hs₀.le (one_le_pow₀ hKc)
  have hlab : (S.args z).labelData X = hXs'.pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) (hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.v z).F.pairConfig n) (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n)) ((S.v z).f X).box ((S.v z).f X).old.toComplex)
      (((S.v z).f X).starForms S.ℓ X) 0 := dite_eq_left hX
  have h := (hc K).2 ⟨hMc, hεc⟩ (S.minimiserSetting hMc) (hX := hXs') (Z := S.A.centre.label X) (by rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]; exact hcomp.regularCentre) hs₀ hd₁
    (fun m hm ↦ (hcomp.coord_le m hm).trans ((mul_le_mul_of_nonneg_left (hεm (S.old + m) n hm.le hnk) hCςK).trans hsε)) (fun i hi ↦ (hcomp.last_move i hi).mono subset_rfl hςs) (A := ((S.v z).f X).starForms S.ℓ X) (δ := s) hs₀.le
    (fun m hm ↦ (hcomp.coord_move m hm).mono subset_rfl hsε) (by linarith only [hd₂, hpow]) i hi
  rw [hcomp.labelData_eq, hlab]
  exact h.mono subset_rfl (by linarith only [hd₃, hpow])

/-- The numbers of the chain of an operation are those of the minimiser. -/
theorem OperationSetting.isMinimiserSetting {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n) (h : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc) : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := by
  have hu : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  exact { hu with isMinimalOrbit := B.hKₘ, R₂_mul_M₁_le := by rw [S.hCL]; exact (Nat.le_mul_of_pos_left _ (show 0 < B.L from (by norm_num : 0 < 28).trans_le B.hL)).trans (by rw [← mul_assoc]; exact h), eMc_le_eM₂ := S.heMc }

/-- **The averages of the second configuration are the data of the second link** (Core, the proof of `prop:third-configuration`), on the bonds of its layers in `Y₂ ∖ 𝒲₂`, at every argument at which the second configuration is defined, for a small number `ε` of the bases and a large block size `M_c`. -/
theorem exists_secondAverages_eq (B : OperationBase G) : ∃ c₀ > (0 : ℝ), ∀ {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n), B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc → K.nb.ε ≤ c₀ →
    ∀ {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G}, S.A.IsPieceGeometry → ∀ {D : S.t.1.label.ChainDomains}, S.A.IsPieceStage D → S.A.IsRealCentre K.nb.Kd K.nb.ε D (S.A.centre.chainOf S.ξ.treated fc) →
    ∀ {Cfl Cl e : ℝ} {𝔄 : Form1 N C.size} {A : S.t.1.label.ChainArguments N} {J : LinkArgument N C.toScales} {y₂ : Form1 N C.size} {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, S.A.h𝒳.IsSecondConfig S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport Cfl Cl e 𝔄 A J y₂ k →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).layerBonds i hi, b ∈ C.bondsWithin i hi (((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport)) →
        C.complexAverages (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A) i b.1 b.2 = outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.t.1.label.pairCutData (S.op n).toOperationParams S.ξ.treated A.cutReference A.config)
          A.form₂ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A) i b.1 b.2 := by
  obtain ⟨c₅, hc₅, Hav⟩ := B.hKₘ.exists_averages_config_eq
  have hCd : 0 < B.Kd.Cd := zero_lt_one.trans_le B.Kd.one_le_Cd
  have hB₆ : 0 ≤ B.Kd.B₆ := B.Kd.B₆_nonneg
  refine ⟨min (c₅ / B.Kd.Cd) (c₅ / (B.Kd.B₆ * B.Kd.Cd + 1)), by positivity, fun {K T f c ϖ a C n} S hMc hεc₀ {fc} hg {D} hpst hcent {Cfl Cl e 𝔄 A J y₂ k} h ↦ ?_⟩
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.isMinimiserSetting hMc
  have hD₁ : D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := D) hpst).1
  have hgr := (hg.outerStageCollars S.hY₁ (D := D) hpst).2
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion D.Y₁ := by
    rw [hD₁]
    exact ⟨hgr.1, hgr.2⟩
  have hcen₂ := hcent.centre₂
  rw [K.hKd] at hcen₂
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hrad : B.Kd.Cd * K.nb.ε ≤ c₅ := by
    have h : K.nb.ε ≤ c₅ / B.Kd.Cd := hεc₀.trans (min_le_left _ _)
    rwa [le_div_iff₀ hCd, mul_comm] at h
  have hrad' : B.Kd.B₆ * (B.Kd.Cd * K.nb.ε) ≤ c₅ := by
    have h : K.nb.ε ≤ c₅ / (B.Kd.B₆ * B.Kd.Cd + 1) := hεc₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, hε₀]
  have hr₂ : (S.A.centre.chainOf S.ξ.treated fc).radius = B.Kd.Cd * K.nb.ε := hcen₂.radius_eq
  have hb₂ : (S.A.centre.chainOf S.ξ.treated fc).bound = B.Kd.B₆ := hcen₂.bound_eq
  have ha₀ : K.ν.a₀v = S.A.𝔫.cubeTest.a₀v := K.hν.1.trans hS.a₀v_eq.symm
  refine (Hav hMc S.A.hL hS (hS.a₀v_eq.trans_le B.ha₀') S.A.h𝒳 (Y₁ := D.Y₁) (Y₂ := ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) hY₁ (CubeGrid.isUnion_unionSites D.Y₂) (Y₃ := ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)) (Z := (S.A.centre.chainOf S.ξ.treated fc)) (hB₆.trans_eq hb₂.symm) (hr₂.trans_le hrad) (by rw [hb₂, hr₂]; exact hrad') (A := A)).1 ?_
  rw [← ha₀]
  exact h.isDefined

/-- **The averages of the second configuration are the data of the second link** (Core, the proof of `prop:third-configuration`), on the bonds of its layers in `Y₂ ∖ 𝒲₂`, for small couplings, at the members of the family near a point of the segment. -/
theorem forSmall_eventually_secondAverages (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.SecondLink → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi,
    b ∈ C.bondsWithin i hi (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) → C.complexAverages (S.config₂ z) i b.1 b.2 = outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated (S.args z).cutReference (S.args z).config)
      (S.args z).form₂ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre (S.args z)) i b.1 b.2 := by
  obtain ⟨c₀, hc₀, H⟩ := exists_secondAverages_eq B
  refine (forSmall_constants B 0 hc₀).mono ?_
  intro K T f c' ϖ' a C n S ⟨hMc, _, hεc₀⟩ L y hy
  filter_upwards [L.near y hy] with z hz
  exact H S.toOperationSetting hMc hεc₀ S.hv.geometry (D := S.D) (S.h𝒟 S.D S.hD).1 (S.hcentre S.D S.hD).1 hz.1.secondConfig

/-- **The averages of the second configuration are the data of the second link** (Core, the proof of `prop:third-configuration`), on the bonds of its layers in `Y₂ ∖ 𝒲₂`, for small couplings. -/
theorem forSmall_secondAverages (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.SecondLink → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi,
    b ∈ C.bondsWithin i hi (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) → C.complexAverages (S.config₂ (y * Complex.I)) i b.1 b.2 = outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated (S.args (y * Complex.I)).cutReference (S.args (y * Complex.I)).config)
      (S.args (y * Complex.I)).form₂ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre (S.args (y * Complex.I))) i b.1 b.2 :=
  (forSmall_eventually_secondAverages B).mono fun _ H L y hy ↦ (H L y hy).self_of_nhds

/-- **The rows of the glued configuration** (Core, `eq:third-constraint`, "The quotients"): for small couplings, at every point of the segment and in every component in `Y₂` whose fields next to the old region are those of the inner problem, the datum of the label on a bond of its layers in `X^{∼-1}` is `e^{il}` times the average of the
configuration which is `c₂` outside `𝒲₂` and the configuration of the inner problem in it, with `l` in `𝔤^c` and `‖l‖ ≤ D(ε_n + ρ_{0,n})`. -/
theorem forSmall_gluedRows [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.SecondLink → ∀ (F : Data G C.toScales) (U₂ : Config N C.size), S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL F U₂ →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → (∀ i (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsMeeting i hi (S.ℓ.oldNbhd X S.old 1), ((S.v (y * Complex.I)).f X).old i b.1 b.2 = F i b.1 b.2) →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X), ∃ l ∈ G.lieC, ‖l‖ ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) ∧
        (S.args (y * Complex.I)).labelData X i b.1 b.2 = expU (Complex.I • l) * C.complexAverages (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) i b.1 b.2 := by
  obtain ⟨D₁, hD₁, Hst⟩ := forSmall_stageRows B (β := fun _ ↦ 1) fun _ ↦ one_pos
  obtain ⟨D, hD⟩ : ∃ D : OperationConstants G B → ℝ, ∀ K, D K = 8 * (1 + 7 * D₁ K) + 4 * (K.Cς + 1) := ⟨_, fun _ ↦ rfl⟩
  have hD₀ (K) : 0 < D K := by
    rw [hD]
    linarith only [hD₁ K, K.hCς]
  refine ⟨D, hD₀, (((((Hst.and (forSmall_labelMoves B (ϑ := fun _ ↦ 1 / 100) fun _ ↦ by norm_num)).and (forSmall_secondAverages B)).and (forSmall_sizes B fun K ↦ (by have := hD₀ K; positivity : 0 < 1 / (1024 * D K)))).and (forSmall_radiusMono B)).and ((forSmall_threshold_pos B).and (forSmall_constants B 0 one_pos))).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨⟨⟨⟨⟨Hst, Hlm⟩, Hav⟩, _, hεn, hρn⟩, hρm⟩, hε₀, hMc, _, _⟩ L F U₂ hU₂ y hy X hX hXY hF i hi b hb
  obtain ⟨hbℓ, hbI⟩ := mem_inter.1 hb
  have hcomp := S.hv.component S.D S.hD y hy X (mem_componentsIn.2 ⟨hX, hXY⟩) hX
  have hlm := Hlm L y hy X hX hXY i hi b hb
  have hst := Hst L y hy X hX hXY
  have hav := Hav L y hy
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = y * Complex.I := ⟨_, rfl⟩
  rw [← hz] at hcomp hlm hst hav hF ⊢
  have hXs' := S.A.h𝒳 X hX
  have hG := B.hG
  have hCςK := K.hCς
  have hD₁K := hD₁ K
  have hDK := hD₀ K
  have hρ₀ : ∀ i, 0 ≤ S.Φ.ρ.ρ₀ i := S.hΦ.valid.ρ₀_nonneg
  have hltn : S.old < n := S.lt
  have hε₀' : 0 < a.ε n := hε₀
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = a.ε n + S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := hs ▸ add_nonneg hε₀'.le (hρ₀ n)
  have hDs : D K * s ≤ 1 / 512 := by
    have h₁ : s ≤ 2 * (1 / (1024 * D K)) := by
      rw [hs]
      linarith only [hεn, (hρn n le_rfl).1.2]
    have h₂ : D K * (2 * (1 / (1024 * D K))) = 1 / 512 := by
      field_simp
      norm_num
    exact (mul_le_mul_of_nonneg_left h₁ hDK.le).trans h₂.le
  have hDs' : D K * s = 8 * s + 56 * (D₁ K * s) + 4 * (K.Cς * s) + 4 * s := by
    rw [hD]
    ring
  have hD₁s : 0 ≤ D₁ K * s := mul_nonneg hD₁K.le hs₀
  have hCs : 0 ≤ K.Cς * s := mul_nonneg hCςK hs₀
  have hεs : a.ε n ≤ s := by
    rw [hs]
    linarith only [hρ₀ n]
  have hρs : S.Φ.ρ.ρ₀ n ≤ s := by
    rw [hs]
    linarith only [hε₀']
  rw [← hs]
  have hlab : (S.args z).labelData X = hXs'.pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) (hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.v z).F.pairConfig n) (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n)) ((S.v z).f X).box ((S.v z).f X).old.toComplex)
      (((S.v z).f X).starForms S.ℓ X) 0 := dite_eq_left hX
  have h₀ : b ∈ (hXs'.stageSeq S.A.hL 0).layerBonds i hi := by
    rw [DomainSeq.mem_layerBonds] at hbℓ ⊢
    simp only [IsSmallOld.stageSeq_Ω, stageΩ_zero]
    exact hbℓ
  rcases hXs'.mem_layerBonds_or_exists_stageFineBonds S.A.hL hbℓ with hN | ⟨m, hm, e, hbm⟩
  · -- the bonds of the last stage
    have hratio (i : ℕ) : 0 ≤ C.spacing i / C.spacing n := div_nonneg (C.spacing_pos i).le (C.spacing_pos n).le
    have hς₀ : 0 ≤ S.ς := by
      obtain ⟨m₃, m₂, h₃, h₃₀, h₂₀, h₂, hle⟩ := L.input_centre.exists_le
      linarith only [h₃₀, h₂₀, hle, S.ht₀, L.input_centre.base_nonneg]
    have hratio₁ (i : ℕ) (hin : i ≤ n) : S.ς * (C.spacing i / C.spacing n) ≤ K.Cς * s := by
      have h₁ : C.spacing i / C.spacing n ≤ 1 := (div_le_one (C.spacing_pos n)).2 (C.toScales.spacing_monotone hin)
      exact (mul_le_of_le_one_right hς₀ h₁).trans (S.hς.trans (mul_le_mul_of_nonneg_left hρs hCςK))
    have hδs : K.Cς * a.ε n ≤ K.Cς * s := mul_le_mul_of_nonneg_left hεs hCςK
    have hglue (b : Fin 4 × Site (C.cellNum n)) (hb : b ∈ C.bondsMeeting n S.ℓ.ord_le (S.ℓ.treatedBox S.ops X)) : (S.args z).cutReference n b.1 b.2 = S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n) n b.1 b.2 := by
      change ComplexData.ofLayer n (S.ℓ.glueBoxes (S.op n) S.ξ.treated (fun X ↦ S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n) n) (C.complexAverages (S.v z).F.pairConfig n)) n b.1 b.2 = _
      simp only [ComplexData.ofLayer, Pi.mulSingle_eq_same]
      exact Label.AreSmallOld.glueBoxes_of_mem S.A.h𝒳 hX hb
    obtain ⟨l, hl, hln, hle⟩ := Label.AreSmallOld.exists_row_lastStageData (h𝒳 := S.A.h𝒳) (𝔫 := S.A.𝔫) (hL := S.A.hL) (Y₂ := S.Y₂) (c₂ := S.config₂ z) (U := (S.v z).F.pairConfig) (U₁ := S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre (S.args z)) (U₂ := U₂) (H₂ := (S.args z).form₂) (W₀ := (S.args z).cutReference)
      (V₀ := S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n)) (F' := ((S.v z).f X).old.toComplex) (F := F) (B' := ((S.v z).f X).box) hX hXY (S.minimiserSetting hMc).cubeTest_M₁_pos S.A.𝔫.one_le_eMc hU₂.eq_one hU₂.averages_eq hav
      (ϑ := fun i ↦ S.ς * (C.spacing i / C.spacing n)) (δ := K.Cς * a.ε n) (mul_nonneg hCςK hε₀'.le) (fun i ↦ mul_nonneg hς₀ (hratio i)) (fun i hin ↦ by linarith only [hratio₁ i hin, hδs, hDs, hDs', hs₀, hD₁s, hCs])
      (fun i hi b hbB ↦ ⟨fun hin ↦ hcomp.reference_move i hi hin b hbB, fun hin ↦ by
        subst hin
        have h₁ := Scales.mem_bondsMeeting.1 ((hXs'.mem_boxBonds S.A.hL).1 hbB).2.1
        exact hglue b (Scales.mem_bondsMeeting.2 (h₁.imp (fun h ↦ (mem_sdiff.1 h).1) fun h ↦ (mem_sdiff.1 h).1)), G.lie_subset_lieC (hcomp.box_le i hi b hbB).1, (hcomp.box_le i hi b hbB).2⟩)
      (fun i hi hin b hb ↦ congrArg Subtype.val (hF i hi hin b hb)) hi hbℓ hN hbI
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hbℓ
    refine ⟨l, hl, hln.trans ?_, ?_⟩
    · have h₁ : S.ς * (C.spacing i / C.spacing n) ≤ K.Cς * s := hratio₁ i hin
      change 3 / 2 * (S.ς * (C.spacing i / C.spacing n) + K.Cς * a.ε n) ≤ D K * s
      linarith only [h₁, hδs, hDs', hs₀, hD₁s, hCs]
    · rw [hlab, hXs'.pairLabelData_zero_eq_of_mem_layerBonds S.A.hL S.A.𝔫 (S.A.centre.label X) h₀ hN]
      exact hle
  · -- the bonds of the stages
    subst e
    have hbm' : b ∈ S.ℓ.stageFineBonds S.ops X (S.old + m) hm := hbm
    obtain ⟨g, hg, hrow⟩ := hst
    obtain ⟨hI₁, hI₂⟩ := Scales.mem_bondsWithin.1 hbI
    have hcI : C.bondCells hi b ⊆ S.ℓ.componentInterior X := C.bondCells_subset hi ((isUnion_cells_componentInterior X 1).of_dvd (Scales.cells_side_dvd_cells hi S.ℓ.ord_le hm.le)) hI₁ hI₂
    have hcO : C.bondCells hi b ⊆ S.ℓ.chainOuterRegion S.ops S.ξ.treated := fun x hx ↦ mem_compl.2 fun h ↦
      S.A.h𝒳.notMem_siteNbhd_of_mem_stageFineBonds S.A.hL S.A.𝔫.one_le_eMc S.A.𝔫.eMc_add_two_le hX hm hbm' hbℓ hx (componentInterior_subset X (hcI hx)) (subset_siteNbhd _ _ h)
    have hW {x : Site C.size} (hx : x ∈ C.bondCells hi b) : x ∈ S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) :=
      mem_inter.2 ⟨hXY (componentInterior_subset X (hcI hx)), mem_inter.2 ⟨hcO hx, S.A.h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨unionSites_subset_bodyDomain (componentInterior_subset X (hcI hx)), mem_compl.1 (hcO hx)⟩)⟩⟩
    obtain ⟨Y₀, hY₀, hY₀n, e₀⟩ := hrow m hm b hbm' hbℓ hbI (Scales.mem_bondsWithin.2 ⟨hW (C.centre_mem_bondCells_left hi b), hW (C.centre_mem_bondCells_right hi b)⟩)
    have hY₀s : ‖Y₀‖ ≤ s + D₁ K * s := by
      have h₁ : (2⁻¹ : ℝ) ^ (n - (S.old + m)) * S.Φ.ρ.ρ₀ (S.old + m) ≤ S.Φ.ρ.ρ₀ n := (mul_le_of_le_one_left (hρ₀ _) (pow_le_one₀ (by norm_num) (by norm_num))).trans (hρm _ _ hm.le)
      have h₂ := mul_le_mul_of_nonneg_left hεs hD₁K.le
      linarith only [hY₀n, h₁, h₂, hρs]
    have hgl (x : Site C.size) : ∃ l ∈ G.lieC, ‖l‖ ≤ D₁ K * s ∧ (g x)⁻¹ = expU (Complex.I • l) := by
      obtain ⟨l, hl, hln, hle, -⟩ := hg x
      refine ⟨-l, (G.lieCSubmodule hG).neg_mem hl, by rw [norm_neg, hs]; exact hln, ?_⟩
      rw [hle, expU_inv, smul_neg]
    have hone : ∃ l ∈ G.lieC, ‖l‖ ≤ D₁ K * s ∧ (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (Complex.I • l) := ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.trans_le hD₁s, by rw [smul_zero, expU_zero]⟩
    -- the average in the gauge `g` is near the real datum
    obtain ⟨Mg, hMg⟩ : ∃ Mg : Config N (C.cellNum (S.old + m)), Mg = (C.complexAverages (S.config₂ z) (S.old + m)).gauge fun y ↦ g ((C.cells (S.old + m) hi).centre y) := ⟨_, rfl⟩
    have e₀' : (S.args z).labelData X (S.old + m) b.1 b.2 = expU (Complex.I • Y₀) * Mg b.1 b.2 := by
      rw [hMg]
      exact e₀
    obtain ⟨Bl, hBl, hBln, hBle⟩ := hlm
    obtain ⟨Vr, hVr⟩ : ∃ Vr : (Matrix (Fin N) (Fin N) ℂ)ˣ, Vr = (S.A.centre.chain.labelData X).toComplex (S.old + m) b.1 b.2 := ⟨_, rfl⟩
    have hVrG : Vr ∈ G.carrier := by
      rw [hVr, Data.toComplex_apply]
      exact SetLike.coe_mem _
    rw [← hVr] at hBle
    have hMmv : G.IsMoveOn {b} (fun _ _ ↦ Vr) (3 / 2 * (1 / 100 + (s + D₁ K * s))) Mg := by
      have h₁ : G.IsMoveOn {b} (fun _ _ ↦ Vr) (1 / 100) ((S.args z).labelData X (S.old + m)) := fun d hd ↦ by
        rw [mem_singleton.1 hd]
        exact ⟨Bl, hBl, hBln, hBle⟩
      have h₂ : G.IsMoveOn {b} ((S.args z).labelData X (S.old + m)) (s + D₁ K * s) Mg := fun d hd ↦ by
        rw [mem_singleton.1 hd]
        refine ⟨-Y₀, (G.lieCSubmodule hG).neg_mem hY₀, by rw [norm_neg]; exact hY₀s, ?_⟩
        rw [e₀', smul_neg, ← expU_inv, inv_mul_cancel_left]
      exact h₁.trans hG h₂ (by linarith only [hDs, hDs', hs₀, hD₁s, hCs])
    obtain ⟨Xm, hXm, hXmn, hXme⟩ := hMmv b (mem_singleton_self b)
    have hXm8 : ‖Xm‖ ≤ 1 / 8 := hXmn.trans (by linarith only [hDs, hDs', hs₀, hD₁s, hCs])
    have hMmem : Mg b.1 b.2 ∈ G.complexified ⊔ G.carrier := by
      rw [hXme]
      exact mul_mem (Subgroup.mem_sup_left (expU_mem_complexified hG hXm)) (Subgroup.mem_sup_right hVrG)
    have hMAd (Y : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (Mg b.1 b.2) Y‖ ≤ 2 * ‖Y‖ := by
      rw [hXme]
      exact norm_Ad_expU_mul_le hXm8 (G.unitary _ hVrG) Y
    obtain ⟨l, hl, hln, hle⟩ := G.exists_expU_eq_of_change hG hMmem hMAd hY₀ (l := D₁ K * s) hone hone (hgl ((C.cells (S.old + m) hi).centre b.2)) (hgl ((C.cells (S.old + m) hi).centre (b.2 + unit _ b.1))) (by linarith only [hY₀s, hDs, hDs', hs₀, hD₁s, hCs])
    refine ⟨l, hl, hln.trans (by linarith only [hY₀s, hDs', hs₀, hD₁s, hCs]), ?_⟩
    have e₁ : (g ((C.cells (S.old + m) hi).centre b.2))⁻¹ * Mg b.1 b.2 * ((g ((C.cells (S.old + m) hi).centre (b.2 + unit _ b.1)))⁻¹)⁻¹ = C.complexAverages (S.config₂ z) (S.old + m) b.1 b.2 := by
      rw [hMg]
      change (g ((C.cells (S.old + m) hi).centre b.2))⁻¹ * (g ((C.cells (S.old + m) hi).centre b.2) * C.complexAverages (S.config₂ z) (S.old + m) b.1 b.2 * (g ((C.cells (S.old + m) hi).centre (b.2 + unit _ b.1)))⁻¹) * ((g ((C.cells (S.old + m) hi).centre (b.2 + unit _ b.1)))⁻¹)⁻¹ = _
      group
    rw [e₁, one_mul, inv_one, mul_one] at hle
    rw [Label.AreSmallOld.complexAverages_cutPairConfig_of_subset_chainOuterRegion hi hcO, e₀']
    exact hle

end CoreLean.WilsonLoop

end
