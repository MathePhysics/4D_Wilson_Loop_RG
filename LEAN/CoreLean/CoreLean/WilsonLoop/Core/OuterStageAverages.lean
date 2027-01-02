module

public import CoreLean.WilsonLoop.Core.BasePlaquettes
public import CoreLean.WilsonLoop.Core.DomainPlaquettes
public import CoreLean.WilsonLoop.Core.OperationSecondCharts
public import CoreLean.WilsonLoop.Core.StageRealAverages

/-!
# The real averages of the last stages of an operation

Core, `lem:third-exists` ("The averages of `c₁^r`").

* `forSmall_secondPlaquettes`: the plaquettes of the second configuration at the real centre are small in the whole domain of the second link.
* `forSmall_centrePlaquettes`: the same for the sequence of the second link of the centre.
* `forSmall_stageAverages`: the averages of the last stage of a component are regular data of the outer sequence, and those of the second configuration are a small move of them.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

open OperationFamily

/-- **The plaquettes of the second configuration at the real centre** (Core, the proof of `lem:third-exists`): in the domain of the second link they are at most `ϑ(a₀/a_j)²` in the domains of its sequence, for every `ϑ > 0` which is chosen before the couplings. -/
theorem forSmall_secondPlaquettes (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.SecondLink →
    S.setting₂.D.HasSmallPlaquettesOn S.setting₂.Y S.centre.field₂ (ϑ K) := by
  have hBL : (0 : ℝ) ≤ B.L := Nat.cast_nonneg _
  choose D hD hbd using fun K : OperationConstants G B ↦ Label.AreSmallOld.exists_secondOutput_bounds (G := G) (Cfl := K.m.Cfl) (Cl := K.m.Cl) (C₂₈ := K.m.C₂₈) (cg := K.m.cg) (F := K.ν.boundFactor B.L K.m.Cfl) K.hcol.nonneg K.hlink.nonneg K.hm.2.2 K.hm.1 (FlowNumbers.boundFactor_nonneg K.hcol.nonneg)
  obtain ⟨M, hM₀, hMe⟩ : ∃ M : OperationConstants G B → ℝ, (∀ K, 0 ≤ M K) ∧ ∀ K, M K = (B.L : ℝ) ^ K.e := ⟨_, fun K ↦ pow_nonneg hBL _, fun _ ↦ rfl⟩
  have hD₀ (K) : 0 ≤ D K := zero_le_one.trans (hD K)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : OperationConstants G B → ℝ, ∀ K, Λ K = 21 + 20 * (D K * M K) := ⟨_, fun _ ↦ rfl⟩
  have hΛ₀ (K) : 0 < Λ K := by
    have h₁ := mul_nonneg (hD₀ K) (hM₀ K)
    rw [hΛ]
    positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : OperationConstants G B → ℝ, ∀ K, σ K = min (1 / (1024 * (√N + 1))) (ϑ K) := ⟨_, fun _ ↦ rfl⟩
  have hσ₀ (K) : 0 < σ K := by
    have := hϑ K
    rw [hσ]
    positivity
  have hδ (K : OperationConstants G B) : 0 < σ K / (Λ K * (K.Cς + 1)) := div_pos (hσ₀ K) (mul_pos (hΛ₀ K) (by linarith only [K.hCς]))
  refine (forSmall_sizes B hδ).mono ?_
  intro K T f c ϖ a C n S ⟨_, _, hρn⟩ L
  have hεn := (hρn n le_rfl).1.2
  obtain ⟨X, hX⟩ : ∃ X, X = K.Cς * S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have he₃ : 0 ≤ S.e₃ ∧ S.e₃ ≤ X := hX ▸ S.he₃
  have hςX : S.ς ≤ X := hX ▸ S.hς
  have hX₀ : 0 ≤ X := he₃.1.trans he₃.2
  obtain ⟨s, hsΛ⟩ : ∃ s, s = Λ K * X := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := hsΛ ▸ mul_nonneg (hΛ₀ K).le hX₀
  have hsσ : s ≤ σ K := by
    have h₁ : K.Cς + 1 ≠ 0 := by linarith only [K.hCς]
    have h₂ : X ≤ (K.Cς + 1) * (σ K / (Λ K * (K.Cς + 1))) := by
      rw [hX]
      exact (mul_le_mul_of_nonneg_left hεn K.hCς).trans (mul_le_mul_of_nonneg_right (by linarith only []) (hδ K).le)
    rw [hsΛ]
    refine (mul_le_mul_of_nonneg_left h₂ (hΛ₀ K).le).trans_eq ?_
    field_simp [(hΛ₀ K).ne']
  rw [hσ, le_min_iff] at hsσ
  obtain ⟨hsN, hsϑ⟩ := hsσ
  have hCM : (C.M : ℝ) = M K := by rw [hMe, ← S.hCL, ← S.hCe]; exact_mod_cast rfl
  obtain ⟨m, hm⟩ : ∃ m, m = D K * (C.M * X) := ⟨_, rfl⟩
  have hm₀ : 0 ≤ m := hm ▸ mul_nonneg (hD₀ K) (mul_nonneg (Nat.cast_nonneg _) hX₀)
  have hsum : s = 21 * X + 20 * m := by
    rw [hsΛ, hΛ, hm, hCM]
    ring
  have hNs : √N * s ≤ 1 / 1024 ∧ s ≤ 1 / 1024 := by
    have h₁ : (√N + 1) * s ≤ 1 / 1024 := by
      have h₂ := (le_div_iff₀' (by positivity)).1 hsN
      linarith only [h₂, show 1024 * (√N + 1) * s = 1024 * ((√N + 1) * s) by ring]
    have h₂ : (√N + 1) * s = √N * s + s := by ring
    have h₃ : 0 ≤ √N * s := mul_nonneg (Real.sqrt_nonneg _) hs₀
    exact ⟨by linarith only [h₁, h₂, hs₀], by linarith only [h₁, h₂, h₃]⟩
  -- the numbers of the input at the centre
  have I := L.input_centre
  have O := L.output_centre
  obtain ⟨m₃, m₂, h₃, h₃₀, h₂₀, h₂, hle⟩ := I.exists_le
  have hτ₀ : 0 ≤ S.τ₀ := I.base_nonneg
  have ht₀ : 0 ≤ S.t₀ := S.ht₀
  have htX : S.t₀ ≤ X := by linarith only [h₃₀, h₂₀, hle, hτ₀, hςX]
  have hτX : S.τ₀ ≤ X := by linarith only [h₃₀, h₂₀, hle, ht₀, hςX]
  have hς₀ : 0 ≤ S.ς := by linarith only [h₃₀, h₂₀, hle, ht₀, hτ₀]
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨-, -, hD₂₃, -, -, -, -⟩ := hg.outerStageDomains (D := S.D) hpst
  have hcen := (S.hcentre S.D S.hD).1.isChainCentre
  have hY₂ : ∀ x ∈ S.setting₂.Y, unitNorm S.realField L.yc₂ (S.setting₂.D.spacingAt x) x ≤ m := by
    rw [hm]
    exact (hbd K (by rw [S.hCL]) O L.gauge_centre I.fluctuation_eq I.norm_second_gauge_le (fun x hx ↦ (h₃ x hx).trans (by linarith only [h₂₀, hle, ht₀, hτ₀, hςX])) (fun x hx ↦ (h₂ x hx).trans (by linarith only [h₃₀, hle, ht₀, hτ₀, hςX])) hD₂₃ K.hν.2.2.1 he₃.1 he₃.2 hς₀ hςX
      (by rw [← hm]; linarith only [hNs.2, hsum, hX₀, hm₀])).1
  have hcZ : S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₂ S.Y₃ S.centre S.centre.arguments = S.centre.field₂.toConfig := Label.AreSmallOld.secondConfig_centre hcen
  have heq : EqOnBondsIn S.setting₂.Y S.centre.field₂.toConfig ((expMul (C.spacing 0 : ℂ) L.yc₂ L.Jc.config).gauge L.kc₂) := by
    rw [← hcZ]
    exact O.secondConfig.eq_gauge
  intro j hj x μ ν hxY
  have hx₀ : x ∈ S.setting₂.Y := (Finset.mem_inter.1 (hxY (mem_plaqCorners_self x μ ν))).1
  have hp : hs (((plaq S.realField μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ S.t₀ * (C.spacing 0 / C.spacing j) ^ 2 :=
    DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields (D := S.setting₂.D) (X := S.setting₂.X) (U := S.base₂.extend 1) (hG := S.A.𝔫.cubeTest.hG) ht₀ (by rw [SupportField.restrict_extend]; exact I.isReferenceField.mem_regularFields) j hj x μ ν
      (hxY.trans (Finset.inter_subset_inter_right S.setting₂.Y_subset_X))
  have key := O.linkArgument.isFlowBase.isBaseRep.hs_plaq_expMul_sub_one_le (y := L.yc₂) (m := m) (t := S.t₀) (i := j) (x := x) (μ := μ) (ν := ν) (fun μ x ↦ ((S.base₂.extend 1) μ x).2) ht₀
    (by have := mul_le_mul_of_nonneg_left (show S.t₀ ≤ s by linarith only [htX, hsum, hX₀, hm₀]) (Real.sqrt_nonneg (N : ℝ)); linarith only [this, hNs.1]) (by linarith only [hτX, hNs.2, hsum, hX₀, hm₀]) hxY hp (hY₂ x hx₀)
  have hdev : (plaqDev S.centre.field₂ (x, μ, ν) : ℝ) = hs (((plaq S.centre.field₂.toConfig μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := coe_plaqDev _ _
  rw [hdev, plaq_congr_of_bondsIn heq (hxY.trans Finset.inter_subset_left), hs_plaq_gauge_sub_one (L.real_centre.2 x hx₀)]
  exact key.trans (mul_le_mul_of_nonneg_right (by linarith only [htX, hτX, hsum, hsϑ]) (sq_nonneg _))

/-- **The plaquettes of the second configuration at the real centre** (Core, the proof of `lem:third-exists`): they are, for the second link of the centre, at most `ϑ(a₀/a_j)²` in the domains of the sequence of the second link, for every `ϑ > 0` which is chosen before the couplings. -/
theorem forSmall_centrePlaquettes (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.SecondLink →
    (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).HasSmallPlaquettesOn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) S.centre.field₂ (ϑ K) := by
  refine (forSmall_secondPlaquettes B hϑ).mono ?_
  intro K T f c ϖ a C n S H L j hj x μ ν hx
  have hTY : S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) ⊆ S.setting₂.Y := fun _ hz ↦ Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hz).1, Finset.mem_compl.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hz).2).1⟩, (Finset.mem_inter.1 (Finset.mem_inter.1 hz).2).2⟩
  have hΩ (j) : (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).Ω j ⊆ S.setting₂.D.Ω j := fun x hx ↦ cutΩ_subset j (DomainSeq.localisedSeq_Ω_subset j hx)
  exact H L j hj x μ ν (hx.trans (Finset.inter_subset_inter hTY (hΩ j)))

/-- **The averages of the last stage are real data of the outer sequence** (Core, the proof of `lem:third-exists`): for every treated component `X` in `Y₂` and every part `X₀` of `X` which contains the box with its distance and lies at a distance of `(4M_c + 2)L^n` from the complement of `X`, there are data `V'` with values in `G`, regular with the constant `ϑ` for the outer part of the cut sequence localised to `X₀`, of which the averages of the last stage and those of the second configuration at the real centre are moves of at most `ϑ` on the bonds of the layers. -/
theorem forSmall_stageAverages (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.SecondLink →
    ∀ (X : Finset (C.pi S.n S.ℓ.ord_le).Idx), X ∈ S.ξ.treated → (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ X₀ ⊆ X, (∀ z ∈ S.ℓ.treatedBox S.ops X, ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, 3 * (C.M * C.R S.n * C.L ^ S.n) ≤ dinf z w) → (∀ x ∈ (C.pi S.n S.ℓ.ord_le).unionSites X₀, ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ S.n < dinf w x) → ∃ V' : Data G C.toScales,
      IsRegularData S.A.𝔫.cubeTest.hr (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀)) ((C.pi S.n S.ℓ.ord_le).unionSites X₀ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) V' (ϑ K) ∧
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀)).layerBonds i hi ∩ C.bondsWithin i hi ((C.pi S.n S.ℓ.ord_le).unionSites X₀ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)))
        (V'.toComplex i) (ϑ K) (C.complexAverages ((S.A.centre.label X).field S.ops.depth).toConfig i)) ∧
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀)).layerBonds i hi ∩ C.bondsWithin i hi ((C.pi S.n S.ℓ.ord_le).unionSites X₀ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)))
        (V'.toComplex i) (ϑ K) (C.complexAverages S.centre.field₂.toConfig i)) := by
  choose β hβ₀ Hav using fun K : OperationConstants G B ↦ Label.AreSmallOld.exists_realAverages_lastStage (G := G) (hr := B.hr) (hG := B.hG) (K := B.Kₘ) B.hKₘ (hϑ K)
  have ht₀ : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ S.t₀ ≤ β K ∧ S.aStar ≤ β K :=
    ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, β K, le_rfl, one_pos, hβ₀ K, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C _ n S ht hτ ha ↦ ⟨S.ht₁.trans ht, ha⟩⟩⟩
  have hdiv (K : OperationConstants G B) : 0 < β K / (K.Cς + 1) := div_pos (hβ₀ K) (by linarith only [K.hCς])
  refine ((((ht₀.and (forSmall_sizes B hdiv)).and (forSmall_constants B 0 B.Kₘ.a₁v_pos)).and (forSmall_centrePlaquettes B hβ₀)).and (forSmall_secondCharts B hβ₀)).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨⟨⟨ht, haS⟩, _, hεn, hρn⟩, hMc, _, hε₁⟩, Hplaq⟩, Hch⟩ L X hX hXY X₀ hX₀ hΛ hdeep
  have hβn := (hβ₀ K).le
  have hCK : 0 < K.Cς + 1 := by linarith only [K.hCς]
  have hsize {x : ℝ} (hx : x ≤ β K / (K.Cς + 1)) : K.Cς * x ≤ β K := by
    have h₁ := mul_le_mul_of_nonneg_left hx K.hCς
    have h₂ : (K.Cς + 1) * (β K / (K.Cς + 1)) = β K := mul_div_cancel₀ _ hCK.ne'
    have h₃ := (hdiv K).le
    linarith only [h₁, h₂, h₃]
  have hρ := hρn n le_rfl
  have hς : S.ς ≤ β K := S.hς.trans (hsize hρ.1.2)
  have hεβ : K.Cς * a.ε n ≤ β K := hsize hεn
  obtain ⟨m₃, m₂, h₃, h₃₀, h₂₀, h₂, hle⟩ := L.input_centre.exists_le
  have hς₀ : 0 ≤ S.ς := by linarith only [h₃₀, h₂₀, hle, S.ht₀, L.input_centre.base_nonneg]
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have h𝔱 : S.A.𝔫.UsesMeanTransports := by
    rw [S.h𝔫]
    exact S.hmean
  obtain ⟨hcen, -, -, hreg₂, hcen₂, -, -⟩ := (S.hcentre S.D S.hD).1
  have hy : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcomp := S.hv.component S.D S.hD 0 hy X (mem_componentsIn.2 ⟨hX, hXY⟩) hX
  rw [S.hnb] at hcomp
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (0 : ℝ) * Complex.I := ⟨_, rfl⟩
  rw [← hz] at hcomp
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ComplexData N C.toScales, V₀ = S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n) := ⟨_, rfl⟩
  have hdep : S.ops.oldOrder n + S.ops.depth = n := Nat.sub_add_cancel (S.A.h𝒳 X hX).isActive.depth_lt.le
  have hratio {i : ℕ} (hin : i ≤ n) : S.ς * (C.spacing i / C.spacing n) ≤ β K :=
    (mul_le_of_le_one_right hς₀ ((div_le_one (C.spacing_pos n)).2 (C.toScales.spacing_monotone hin))).trans hς
  have hmin : ∀ m ≤ n, (C.pi S.n S.ℓ.ord_le).unionSites X₀ ⊆ minimalDomain C.toScales S.A.𝔫.toBoundaryParams.eMc S.A.𝔫.toBoundaryParams.M₁ ((C.pi S.n S.ℓ.ord_le).unionSites X) m := fun m hm x hx ↦
    CubeSystem.mem_minimalDomain_of_le_dinf (C := C) (n := n) (Y' := (C.pi S.n S.ℓ.ord_le).unionSites X) (x := x) (y := x) (m := m) (by have := S.A.hL; omega) S.A.𝔫.M₁_le S.A.𝔫.eMc_add_two_le S.ℓ.ord_le (fun w hw ↦ hdeep x hx w hw) (by rw [Blocks.dinf_self]; exact Nat.zero_le _) hm
  have hreg : IsRegularData S.A.𝔫.cubeTest.hr ((S.A.h𝒳 X hX).stageLocalSeq S.A.hL S.A.𝔫 S.ops.depth) (S.ℓ.componentSupport X) (S.A.centre.label X).data (2 * β K) := by
    have h := hcomp.regular S.ops.depth hdep.le
    rw [(S.A.h𝒳 X hX).realLabelData_of_not_lt S.A.hL S.A.𝔫 (not_lt.2 hdep.ge)] at h
    refine h.mono (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    exact (S.hop.aStar_eq n).trans_le haS
  have hlast : ∀ i (hi : i ≤ C.k), G.IsMoveOn (((S.A.h𝒳 X hX).stageLocalSeq S.A.hL S.A.𝔫 S.ops.depth).layerBonds i hi) ((S.A.centre.label X).data.toComplex i) (β K) ((S.A.h𝒳 X hX).lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.v z).F.pairConfig n) V₀ ((S.v z).f X).box ((S.v z).f X).old.toComplex i) := fun i hi ↦ by
    rw [hV₀]
    exact (hcomp.last_move i hi).mono subset_rfl hς
  have hchart : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi ∩ C.bondsWithin i hi (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport))) ((S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data.toComplex i) (β K)
      (outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated (S.args z).cutReference (S.v z).F.pairConfig) (S.args z).form₂ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre (S.args z)) i) := by
    rw [hz]
    exact (Hch L).1 0 hy
  have hglue : ∀ b ∈ C.bondsMeeting n S.ℓ.ord_le (S.ℓ.treatedBox S.ops X), (S.args z).cutReference n b.1 b.2 = V₀ n b.1 b.2 := fun b hb ↦ by
    rw [hV₀]
    change ComplexData.ofLayer n (S.ℓ.glueBoxes (S.op n) S.ξ.treated (fun X ↦ S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n) n) (C.complexAverages (S.v z).F.pairConfig n)) n b.1 b.2 = _
    simp only [ComplexData.ofLayer, Pi.mulSingle_eq_same]
    exact Label.AreSmallOld.glueBoxes_of_mem S.A.h𝒳 hX hb
  have hrefm : ∀ i (hi : i ≤ C.k), i < n → ∀ b ∈ (S.A.h𝒳 X hX).boxBonds S.A.hL i hi, G.IsMoveOn {b} 1 (β K) (V₀ i) := fun i hi hin b hb ↦ by
    rw [hV₀]
    exact (hcomp.reference_move i hi hin b hb).mono subset_rfl (hratio hin.le)
  exact Hav K hMc hS h𝔱 S.A.h𝒳 hX hX₀ hΛ S.A.hL (Y₂ := S.Y₂) (CubeGrid.isUnion_unionSites _) hXY hmin (Kd := K.nb.Kd) (ε := K.nb.ε) (Zc := S.A.centre.label X) (Z := S.centre) hcomp.regularCentre hreg K.hε.1.le hε₁ hreg₂ hcen₂.restrict_field (Hplaq L)
    (U := (S.v z).F.pairConfig) (U₂ := S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre (S.args z)) (H₂ := (S.args z).form₂) (W₀ := (S.args z).cutReference) (V₀ := V₀) (F := ((S.v z).f X).old.toComplex) (B' := ((S.v z).f X).box)
    hlast hchart hglue hrefm (fun i hi b hb ↦ ⟨(hcomp.box_le i hi b hb).1, (hcomp.box_le i hi b hb).2.trans hεβ⟩) fun hh b hb ↦ (hcomp.centre_le S.old hh S.lt b (Label.IsSmallOld.mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff (S.A.h𝒳 X hX) S.A.hL S.A.𝔫 (hh := hh) (b := b)
      (Scales.mem_bondsWithin.2 ⟨hb (C.centre_mem_bondCells_left hh b), hb (C.centre_mem_bondCells_right hh b)⟩)).2).trans (by linarith only [hratio S.lt.le, hεβ])

end CoreLean.WilsonLoop

end
