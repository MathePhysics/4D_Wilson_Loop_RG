module

public import CoreLean.WilsonLoop.Core.ArgumentGaugeFamily
public import CoreLean.WilsonLoop.Core.MinimiserJoint
public import CoreLean.WilsonLoop.Core.OperationLinkData
public import CoreLean.WilsonLoop.Core.OuterOperationRows
public import CoreLean.WilsonLoop.Core.OuterOperationCollars
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.StepArgNums
public import CoreLean.WilsonLoop.Core.ThirdLinkFamily
public import CoreLean.WilsonLoop.Core.OperationFields

/-!
# The third configuration and the gauge of the argument along the family of an operation

Core, `prop:chain-membership`(iii), `lem:argument-gauge`, `def:term-pieces`(iii).

* `MinimiserConstants.IsMinimalOrbit.exists_joint_thirdMinimiser`: the minimiser of the third link is holomorphic in all parameters of the data together.
* `OperationFamily.forSmall_thirdAnalytic`: the third configuration in the parameters and along the family together.
* `OperationFamily.forSmall_argGauge`: the gauge of the argument is holomorphic along the family at the sites of the reading set outside the treated components, real at the real members, and bounded on the segment.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages RetainedVariational RetainedSmallField Blocks LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The minimiser of the third link in all parameters together** (Core, `def:chain-pair`(v), `prop:chain-membership`(iii)): where the data are holomorphic in a parameter `e`, have values in `G^c`, and are at `e₀` small moves of the regular data
of the link, the minimiser is holomorphic at `e₀` on all bonds and has values in `G^c`; off the bonds of its support it is the field of the centre. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_joint_thirdMinimiser [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ ⦃Y₁ : Finset (Site C'.size)⦄, (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 < ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) → ∀ ⦃η : ℝ⦄, 0 ≤ η → η < ε →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : E → ComplexData N C'.toScales} {e₀ : E},
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η (V e₀ i)) →
      (∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), AnalyticAt ℂ (fun e ↦ (V e i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ ∧ ∀ᶠ e in 𝓝 e₀, V e i b.1 b.2 ∈ G.complexified) →
      letI W := fun e ↦ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredMinimiser 𝔫.toBoundaryParams.hG (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) (V e)
      (∀ μ x, AnalyticAt ℂ (fun e ↦ (W e μ x : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧ ∀ᶠ e in 𝓝 e₀, ∀ μ x, W e μ x ∈ G.complexified ∧ ((μ, x) ∉ bondsIn (Y₁ ∩ ℓ.linkSupport) → W e μ x = (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).field μ x) := by
  obtain ⟨c, ϱ, hc, H⟩ := hK.exists_joint_centredMinimiser hS
  refine ⟨c, ϱ, hc, ?_⟩
  intro eMc hMc hϱ C' 𝔫 h𝔫 n ℓ P 𝒳 Y₁ hY₁ Z ε hε hεc hV₁ hZ₁ η hη hηε E _ _ V e₀ hm hV
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  have hpow : (C'.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (C'.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have hfit (D : DomainSeq C'.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  rw [← hW₁, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₁
  rw [← hW₁] at hV₁ hm hV
  have key := H C'.two_le_mT (hfit _) (hϱ.trans hpow) hMc le_rfl W₁ hε.le hεc hV₁ hZ₁ hη hηε (V := V) (e₀ := e₀) hm hV
  rw [hW₁] at key
  exact key

namespace OperationFamily

/-- The sites of the reading set outside the treated components, where the gauge `κ` of the argument enters the reading. -/
abbrev gaugeSites (S : OperationFamily G K T f c ϖ a C n) : Finset (Site C.size) := (S.A.readSites ∩ S.ℓ.support) \ S.ξ.region

/-- The radii of all layers are below any number. -/
theorem forSmall_radii_small (B : OperationBase G) {δ : ℝ} (hδ : 0 < δ) : ForSmallOperations B fun {_ _ _ _ _ _ _ n} S ↦ ∀ i ≤ n, S.Φ.ρ.ρ₀ i ≤ δ ∧ S.Φ.ρ.ρ₁ i ≤ δ := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  obtain ⟨γ₅, k₀, k₁, H⟩ := exists_gamma_args T (k₁ := 1) (k₂ := 1) (k₃ := 1) (Cs := 0) (c := δ) (by linarith only [h₁]) h₃ (by linarith only [h₂]) one_pos one_pos one_pos le_rfl hδ
  refine ⟨γ₅, k₀, k₁, fun γ hγ hγ₅ {a C} ha n S _ _ _ i hi ↦ ?_⟩
  have hn : n ≤ C.k := S.ℓ.ord_le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have h := S.one_le; have h' := S.lt; omega⟩
  obtain ⟨hA, -, -, hl, hle, -⟩ := H γ hγ hγ₅ ha (Nat.lt_of_succ_le hn) (rfl : a.α₀ (m + 1) + a.α₁ (m + 1) = _)
  obtain ⟨h₀, h₁, h₂, -⟩ := hl i hi
  have hAδ : a.α₀ (m + 1) + a.α₁ (m + 1) ≤ δ := by linarith only [hA, hle]
  rw [S.hρ]
  change a.α₀ (min i C.k) / f ≤ δ ∧ a.α₁ (min i C.k) / f ≤ δ
  rw [min_eq_left (hi.trans hn)]
  exact ⟨(div_le_self h₀.le hf).trans (by linarith only [h₁, h₂, hAδ]), (div_le_self h₁.le hf).trans (by linarith only [h₀, h₂, hAδ])⟩

/-- **The gauge of the argument** (Core, `lem:argument-gauge`, `eq:argument-gauge`): outside the treated components the layers of the pair are those of the label, and there the gauge field and the form of the pair are small on the block of a
site of the reading set. -/
theorem forSmall_argGauge (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C n} S ↦ S.HasThirdField → ∀ x ∈ S.gaugeSites,
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun z ↦ (S.argGauge z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ (∀ᶠ r : ℝ in 𝓝 0, S.argGauge r x ∈ G.carrier) ∧ ∀ y ∈ Set.Icc (-1 : ℝ) 1, AdBound (S.argGauge (y * Complex.I) x) 4 := by
  obtain ⟨ρ, hρ, H⟩ := DomainSeq.exists_argumentGauge_family G B.L
  refine ((forSmall_radii_small B (half_pos hρ)).and (forSmall_linkData B)).mono ?_
  intro K T f c ϖ a C n S ⟨hsm, hdat⟩ hthird x hx
  have hdat := hdat hthird
  obtain ⟨hx₁, hxξ⟩ := Finset.mem_sdiff.1 hx
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  obtain ⟨-, hD₁₂, hD₂₃, hD₃, -, -, -⟩ := hg.outerStageDomains (D := S.D) (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) (S.h𝒟 S.D S.hD).1).1
  have hxY : x ∈ (C.pi n S.ℓ.ord_le).unionSites S.Yp := by
    rw [← (S.h𝒟 S.D S.hD).2]
    exact hD₃ ((C.pi n S.ℓ.ord_le).subset_enlargeSites _ _ (hD₂₃ ((C.pi n S.ℓ.ord_le).subset_enlargeSites _ _ (hD₁₂ (hD₁ ▸ hdat.2.1 (Finset.mem_inter.1 hx₁).1)))))
  have hmX (z : Site C.size) : S.Φ.D₀.toSeqDom.ef (z.cast S.Φ.D₀.size_eq_N0) ∈ S.p.X ↔ z ∈ (C.pi n S.ℓ.ord_le).unionSites S.Yp ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated) := by
    rw [S.hpX]
    exact S.Φ.D₀.ef_cast_mem_toTorus_iff
  have hmΩ {j : ℕ} (hj : j ≤ n) {z : Site C.size} (hz : z ∉ S.ℓ.treatedRegion S.ξ.treated) : S.Φ.D₀.toSeqDom.ef (z.cast S.Φ.D₀.size_eq_N0) ∈ S.p.Ω j ↔ z ∈ S.ℓ.Ω j := by
    rw [S.hpΩ]
    refine S.Φ.D₀.ef_cast_mem_toTorus_iff.trans ?_
    change z ∈ S.ℓ.chainNewΩ _ _ j ↔ z ∈ S.ℓ.Ω j
    rw [Label.chainNewΩ, ite_eq_left hj, Finset.mem_union, or_iff_left hz]
    exact S.ℓ.mem_chainOldΩ_of_notMem_treatedRegion hz
  -- the block of `x`
  obtain ⟨i, hi⟩ : ∃ i, i = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hin : i ≤ n := hi ▸ DomainSeq.sc_le_of_notMem (D := S.ℓ.toDomainSeq) (Finset.eq_empty_iff_forall_notMem.1 (S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self) x)
  have hik : i ≤ C.k := hin.trans S.ℓ.ord_le
  have hxi : x ∈ S.ℓ.Ω i := S.ℓ.toDomainSeq.mem_toDomSeq_Ω.1 (hi ▸ S.ℓ.toDomainSeq.toDomSeq.mem_sc x)
  have hxi' : x ∉ S.ℓ.Ω (i + 1) := fun h ↦ absurd ((S.ℓ.toDomainSeq.toDomSeq.mem_iff x (i + 1)).1 (S.ℓ.toDomainSeq.mem_toDomSeq_Ω.2 h)) (by rw [← hi]; exact Nat.not_succ_le_self i)
  have hdvd {j : ℕ} (hj : j ≤ C.k) (hij : i ≤ j) : (C.cells i hik).side ∣ (C.pi j hj).side := (C.toScales.cells_side_dvd_cells hik hj hij).trans (C.cells_side_dvd_pi hj)
  have hcell : ∀ z ∈ (C.cells i hik).sites ((C.cells i hik).cubeOf x), z ∈ S.ℓ.Ω i ∧ z ∉ S.ℓ.Ω (i + 1) ∧ z ∉ S.ℓ.treatedRegion S.ξ.treated ∧ z ∈ (C.pi n S.ℓ.ord_le).unionSites S.Yp ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated) := by
    intro z hz
    have hzi : z ∈ S.ℓ.Ω i := ((S.ℓ.isUnion_Ω i hin).of_dvd (hdvd hik le_rfl)) x hxi hz
    have hzW : z ∈ S.ℓ.support := by
      rcases Nat.eq_zero_or_pos i with h | h
      · exact CubeGrid.isUnion_of_side_eq_one (g := C.cells i hik) ((C.toScales.cells_side i hik).trans (by rw [h, pow_zero])) S.ℓ.support x (Finset.mem_inter.1 hx₁).2 hz
      · exact S.ℓ.Ω_one_subset_support (h.trans_le hin) (S.ℓ.toDomainSeq.Ω_anti h hzi)
    refine ⟨hzi, ?_, Finset.mem_compl.1 (((S.ℓ.isUnion_treatedRegion S.ξ.treated).of_dvd (hdvd S.ℓ.ord_le hin)).compl x (Finset.mem_compl.2 hxξ) hz),
      Finset.mem_inter.2 ⟨((CubeGrid.isUnion_unionSites S.Yp).of_dvd (hdvd S.ℓ.ord_le hin)) x hxY hz, Finset.mem_union_left _ hzW⟩⟩
    rcases Nat.lt_or_ge i n with h | h
    · exact Finset.mem_compl.1 (((S.ℓ.isUnion_Ω (i + 1) h).of_dvd (hdvd ((Nat.succ_le_of_lt h).trans S.ℓ.ord_le) (Nat.le_succ i))).compl x (Finset.mem_compl.2 hxi') hz)
    · rw [S.ℓ.Ω_of_lt (i + 1) (Nat.lt_succ_of_le h)]
      exact Finset.notMem_empty z
  have hlay : ∀ z ∈ (C.cells i hik).sites ((C.cells i hik).cubeOf x), InLayer S.Φ.D₀.toSeqDom S.p.Ω n i (z.cast S.Φ.D₀.size_eq_N0) := by
    intro z hz
    obtain ⟨h₁, h₂, h₃, -⟩ := hcell z hz
    exact ⟨hin, (hmΩ hin h₃).2 h₁, fun hlt h ↦ h₂ ((hmΩ (Nat.succ_le_of_lt hlt) h₃).1 h)⟩
  -- the pair
  have hU : S.field.cast S.Φ.D₀.size_eq_N0 = S.p.U := by
    funext μ z
    obtain ⟨z, rfl⟩ := Site.cast_surjective S.Φ.D₀.size_eq_N0 z
    rw [Config.cast_apply_cast]
    change S.p.U.cast S.Φ.D₀.size_eq_N0.symm μ z = S.p.U μ (z.cast S.Φ.D₀.size_eq_N0)
    rw [Config.cast_apply_eq]
  have hE (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ExplicitConditions S.Φ.D₀.toSeqDom G S.Φ.Q₀.βd S.p.Ω n S.p.X (S.Φ.ρ.factor .strict n) S.Φ.ρ.ρ₀ S.Φ.ρ.ρ₁ S.Φ.ρ.CJ ((S.v (y * Complex.I)).F.pairConfig.cast S.Φ.D₀.size_eq_N0)
      (S.Pz (y * Complex.I)).J (S.field.cast S.Φ.D₀.size_eq_N0) (S.Fz (y * Complex.I)).A (S.Fz (y * Complex.I)).K (S.Fz (y * Complex.I)).ψ (S.Fz (y * Complex.I)).p := by
    obtain ⟨e₁, e₂, e₃, e₄⟩ := S.hv.fixed (y * Complex.I)
    have h := (S.hv.mem y hy).2
    rw [e₁, e₂, e₃, e₄, S.hpj, (S.hv.pair (y * Complex.I)).1] at h
    rw [hU]
    exact h
  have hfac : 0 ≤ S.Φ.ρ.factor .strict n i ∧ S.Φ.ρ.factor .strict n i ≤ 1 := by
    have hv := S.hΦ.valid
    have hθ : 0 ≤ S.Φ.ρ.θ := by linarith only [hv.half_le]
    exact ⟨mul_nonneg hθ (layerFactor_nonneg (by linarith only [hv.β_le]) n i), mul_le_one₀ hv.lt_one.le (layerFactor_nonneg (by linarith only [hv.β_le]) n i) (layerFactor_le_one hv.β_nonneg n i)⟩
  have hplaq {W : Config N C.size} (hW : ∀ z, InLayer S.Φ.D₀.toSeqDom S.p.Ω n i z → ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S.Φ.D₀.toSeqDom S.p.X) μ ν z → hs ((plaq (W.cast S.Φ.D₀.size_eq_N0) μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      S.Φ.ρ.factor .strict n i * S.Φ.ρ.ρ₀ i * (a0 S.Φ.D₀.toSeqDom / sp S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.k i) ^ 2) (μ ν : Fin 4) (z : Site C.size) (hμν : μ ≠ ν) (hz : plaqCorners z μ ν ⊆ (C.cells i hik).sites ((C.cells i hik).cubeOf x)) :
      hs ((plaq W μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ / 2 * (C.spacing 0 / C.spacing i) ^ 2 := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := plaqCorners_subset_iff.1 hz
    have hmem {z : Site C.size} (hz : z ∈ (C.cells i hik).sites ((C.cells i hik).cubeOf x)) : z.cast S.Φ.D₀.size_eq_N0 ∈ fineSet S.Φ.D₀.toSeqDom S.p.X := (hmX z).2 (hcell z hz).2.2.2
    have hP : PlaqIn (fineSet S.Φ.D₀.toSeqDom S.p.X) μ ν (z.cast S.Φ.D₀.size_eq_N0) := by
      refine ⟨hmem h₀, ?_, ?_, ?_⟩
      all_goals simp only [← Site.cast_add_unit]
      exacts [hmem h₁, hmem h₂, hmem h₃]
    have h := hW _ (hlay z h₀) μ ν hμν hP
    rw [S.Φ.D₀.a0_toSeqDom, S.Φ.D₀.sp_toSeqDom, hs_plaq_cast] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (S.hΦ.valid.ρ₀_nonneg i) hfac.2).trans (hsm i hin).1) (sq_nonneg _))
  have h0 := hE 0 ⟨by norm_num, by norm_num⟩
  have e0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  rw [e0] at h0
  have hhalf : ρ / 2 * (C.spacing 0 / C.spacing i) ^ 2 ≤ ρ * (C.spacing 0 / C.spacing i) ^ 2 := mul_le_mul_of_nonneg_right (half_le_self hρ.le) (sq_nonneg _)
  refine H (S := C.toScales) S.hCL S.ℓ.toDomainSeq (V := fun z ↦ (S.v z).F.pairConfig) (U := S.field) (A := fun z μ x ↦ (S.Fz z).A μ (x.cast S.Φ.D₀.size_eq_N0)) i hik ((C.cells i hik).cubeOf x) x ((C.cells i hik).mem_sites_cubeOf x) hi.symm
    (fun μ z ↦ ?_) (S.hv.real.mono fun r h μ z ↦ ?_) (fun μ ν z hμν hz ↦ (hplaq (fun z hz μ ν ↦ h0.plaq_real i z hz μ ν) μ ν z hμν hz).trans hhalf) (fun μ ν z hμν hz ↦ hplaq (fun z hz μ ν ↦ h0.plaq_pair i z hz μ ν) μ ν z hμν hz) fun y hy b hb ↦ ?_
  · have h := h0.real_mem μ (z.cast S.Φ.D₀.size_eq_N0)
    rwa [Config.cast_apply_cast] at h
  · have h := (h.1 μ (z.cast S.Φ.D₀.size_eq_N0)).1
    rwa [(S.hv.pair r).1, Config.cast_apply_cast] at h
  · obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    have hbX : b.2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (fineSet S.Φ.D₀.toSeqDom S.p.X) b.1 := by
      refine ⟨(hmX _).2 (hcell _ hb₁).2.2.2, ?_⟩
      rw [← Site.cast_add_unit]
      exact (hmX _).2 (hcell _ hb₂).2.2.2
    have h := hE y hy
    have hr := h.rep b.1 (b.2.cast S.Φ.D₀.size_eq_N0) hbX
    have hs := h.form_sup i (b.2.cast S.Φ.D₀.size_eq_N0) (hlay _ hb₁) b.1 hbX
    rw [Config.cast_apply_cast, Config.cast_apply_cast, show aC S.Φ.D₀.toSeqDom = (C.spacing 0 : ℂ) from congrArg Complex.ofReal S.Φ.D₀.a0_toSeqDom] at hr
    rw [S.Φ.D₀.sp_toSeqDom] at hs
    refine ⟨((S.hv.analytic y hy).1 b.1 (b.2.cast S.Φ.D₀.size_eq_N0)).congr (.of_forall fun z ↦ ?_), hr, hs.trans ?_⟩
    · beta_reduce
      rw [(S.hv.pair z).1, Config.cast_apply_cast]
    · exact (mul_le_of_le_one_left (S.hΦ.valid.ρ₁_nonneg i) hfac.2).trans ((hsm i hin).2.trans (half_le_self hρ.le))

/-- **The third configuration on all bonds** is holomorphic in the parameters and along the family together, and real at real points; so is the gauge of the argument on the reading set outside the treated components. -/
theorem forSmall_thirdAnalytic [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C n} S ↦ S.HasThirdField →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ ((S.v q.2).pieceThird S.D q.1 μ x : Matrix (Fin N) (Fin N) ℂ)) (pieceParameterLine S.s (y * Complex.I), y * Complex.I) ∧
      ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (pieceParameterLine S.s (y * Complex.I), (y : ℂ) * Complex.I), (S.v q.2).pieceThird S.D q.1 μ x ∈ G.complexified) ∧
    (∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), ∀ μ x, (S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2) μ x ∈ G.carrier) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.gaugeSites, AnalyticAt ℂ (fun z ↦ (S.argGauge z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ ∀ᶠ x : ℝ in 𝓝 0, ∀ y ∈ S.gaugeSites, S.argGauge x y ∈ G.carrier := by
  obtain ⟨c₁, ϱ₁, hc₁, H₁⟩ := B.hKₘ.exists_joint_thirdMinimiser B.moved
  obtain ⟨c₂, ϱ₂, C₂, ρ₂, hc₂, -, hρ₂, H₂⟩ := B.hKₘ.exists_analytic_thirdConfig B.moved
  obtain ⟨Q, hQ⟩ : ∃ Q : OuterConstants, Q.rF = ρ₂ := ⟨⟨1, 0, 0, 0, 1, 1, 0, ρ₂, 1, 1, 1, by simp [hρ₂]⟩, rfl⟩
  have hϑ (K : OperationConstants G B) : 0 < K.nb.ε / 18 := div_pos K.hε.1 (by norm_num)
  refine ((((forSmall_constants B ϱ₁ hc₁).and (forSmall_constants B ϱ₂ hc₂)).and (forSmall_outerCharts B Q hϑ).atStages).and (forSmall_argGauge B)).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨⟨hM, hϱ₁, hε₁⟩, ⟨_, hϱ₂, hε₂⟩⟩, hst⟩, hgauge⟩ hthird
  have hgauge := hgauge hthird
  have h𝔫 := S.minimiserSetting hM
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by rw [hD₁]; exact ⟨he₁, hgr⟩
  have hYu : (C.cells n S.ℓ.ord_le).IsUnion S.D.Y₁ := by rw [hD₁]; exact hg.cells
  have hYX : ∀ X ∈ S.ξ.treated, ((C.pi n S.ℓ.ord_le).unionSites X ∩ S.D.Y₁).Nonempty → (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ := by rw [hD₁]; exact hg.outerPieceSaturated
  have hε : 0 < K.nb.ε := K.hε.1
  have hkd : K.nb.Kd = B.Kd := K.hKd
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), ∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i) := ⟨_, fun _ ↦ rfl⟩
  -- one stage
  have hstage (s : Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) (Real.exp K.κ₁)) :
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ ((S.v q.2).pieceThird S.D q.1 μ x : Matrix (Fin N) (Fin N) ℂ)) (pieceParameterLine s (y * Complex.I), y * Complex.I)) ∧
        ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (pieceParameterLine s (y * Complex.I), (y : ℂ) * Complex.I), ∀ μ x, (S.v q.2).pieceThird S.D q.1 μ x ∈ G.complexified ∧
          ((μ, x) ∉ bondsIn S.sites → (S.v q.2).pieceThird S.D q.1 μ x = S.link.field μ x)) ∧
      ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ bondsIn S.sites, (S.v x).pieceThird S.D (pieceParameterLine s x) b.1 b.2 ∈ G.carrier := by
    obtain ⟨S', hS'⟩ : ∃ S', S' = S.atStage S.D S.hD s hs := ⟨_, rfl⟩
    have hcha := hst S.D S.hD s hs
    obtain ⟨L⟩ := OperationFamily.HasThirdField.nonempty_thirdLink (S := S.atStage S.D S.hD s hs) hthird
    have cV₁ : IsRegularData S.A.𝔫.cubeTest.hr S.seq S.sites S.link.data K.nb.ε := (S.hcentre S.D S.hD).1.regular₁
    have cZ₁ : S.seq.IsCentreAt S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG S.sites S.A.𝔫.cubeTest.a₀v S.A.𝔫.cubeTest.a₁v K.nb.Kd K.nb.ε S.link.data S.link := (S.hcentre S.D S.hD).1.centre₁
    obtain ⟨U₀, Bf, fm₁, -, fa, fr, fmv, -⟩ := hcha L Ω hΩ (C.toScales.toTorus (S.atStage S.D S.hD s hs).pairSites₂) rfl
    rw [hkd] at cZ₁
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · have key := H₁ hM hϱ₁ h𝔫 (ℓ := S.ℓ) (P := S.ops) (𝒳 := S.ξ.treated) hY₁ (Z := S.centre) hε hε₁ cV₁ cZ₁ (η := K.nb.ε / 18) (hϑ K).le (by linarith only [hε])
        (V := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (S.v q.2).thirdData S.centre S.D q.1) (e₀ := (pieceParameterLine s (y * Complex.I), (y : ℂ) * Complex.I)) (fm₁ y hy) (hthird.joint S.D S.hD s hs y hy)
      refine ⟨fun μ x ↦ (key.1 μ x).congr (.of_forall fun q ↦ ?_), key.2.mono fun q hq μ x ↦ ?_⟩
      · exact congrArg (fun U : Config N C.size ↦ (U μ x : Matrix (Fin N) (Fin N) ℂ)) (S.third_eq q.1 q.2).symm
      · rw [S.third_eq q.1 q.2]
        exact hq μ x
    · obtain ⟨-, ⟨-, h⟩, -⟩ := H₂ hM hϱ₂ S.A.hL h𝔫 S.A.h𝒳 (Y₁ := S.D.Y₁) (Y₂ := S.Y₂) (Y₃ := S.Y₃) hY₁ hYu hYX (Z := S.centre) hε hε₂ cV₁ cZ₁ (η := K.nb.ε / 18) (hϑ K).le (by linarith only [])
        (A := (S.atStage S.D S.hD s hs).args) fm₁ fa fr (U₀ := U₀) (B := Bf) (k := L.k₂) (hQ ▸ fmv)
      refine h.mono fun x hx b hb ↦ ?_
      have e : (S.v x).pieceThird S.D (pieceParameterLine s x) = (S.atStage S.D S.hD s hs).config₁ x := ((S.atStage S.D S.hD s hs).config₁_eq x).symm
      rw [e]
      exact hx b hb
  obtain ⟨hhol, -⟩ := hstage S.s S.hs_mem
  refine ⟨fun y hy μ x ↦ ⟨(hhol y hy).1 μ x, (hhol y hy).2.mono fun q hq ↦ (hq μ x).1⟩, ?_, fun y hy x hx ↦ (hgauge x hx).1 y hy, (Filter.eventually_all_finset _).2 fun x hx ↦ (hgauge x hx).2.1⟩
  -- reality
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
  refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_
  obtain ⟨g, hg'⟩ : ∃ g : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ q, g q = (S.v q.2).pieceThird S.D q.1 μ x := ⟨_, fun _ ↦ rfl⟩
  have hga : AnalyticAt ℂ (fun q ↦ (g q : Matrix (Fin N) (Fin N) ℂ)) (l (S.s, 0)) := by
    rw [hl₀]
    exact ((hhol 0 h00).1 μ x).congr (.of_forall fun q ↦ congrArg Units.val (hg' q).symm)
  have hoff : ∀ᶠ q in 𝓝 (l (S.s, 0)), (μ, x) ∉ bondsIn S.sites → g q = S.link.field μ x := by
    rw [hl₀]
    exact (hhol 0 h00).2.mono fun q hq hb ↦ (hg' q).trans ((hq μ x).2 hb)
  have hline : ∀ᶠ s in 𝓝 S.s, ∀ᶠ x : ℝ in 𝓝 0, g (l (s, x)) ∈ G.carrier := by
    by_cases hb : (μ, x) ∈ bondsIn S.sites
    · filter_upwards [isOpen_ball.mem_nhds S.hs_mem] with s hs
      refine (hstage s hs).2.mono fun r hr ↦ ?_
      have e : g (l (s, r)) = (S.v r).pieceThird S.D (pieceParameterLine s r) μ x := by rw [hg', hl]
      rw [e]
      exact hr _ hb
    · have h : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), g (l q) ∈ G.carrier := ((hlc.tendsto (S.s, 0)).eventually hoff).mono fun q hq ↦ by
        rw [hq hb]
        exact (S.link.field μ x).2
      exact h.curry_nhds
  have key : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), g (l q) ∈ G.carrier := eventually_mem_carrier_of_lines (G := G) (g := g) (l := l) (s₀ := S.s) hlc hla hga hline
  refine key.mono fun q hq ↦ ?_
  have e : g (l q) = (S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2) μ x := by rw [hg', hl]
  rw [← e]
  exact hq

end OperationFamily

end CoreLean.WilsonLoop

end
