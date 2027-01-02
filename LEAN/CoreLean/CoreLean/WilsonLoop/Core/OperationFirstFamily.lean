module

public import CoreLean.WilsonLoop.Core.ChainSecondDefined
public import CoreLean.WilsonLoop.Core.OuterOperationCharts

/-!
# The argument of an operation as a family before the first link

Core, `def:chain-base`, `def:chain-pair`(iii), `prop:first-configuration`, `prop:chain-membership`(iii): on the whole domain of the first link the pairs of the family are small moves of the base of the chain, holomorphic along the segment from `-i` to `i`, and real at the real members. The move of the argument is holomorphic there because the configuration of the pair is (`lem:logarithm`).

## Main definitions

* `OperationFamily.HasFirstCentre`: the base as the centre of the first link.

## Main statements

* `analyticAt_form_of_eq_expMul`, `form_mem_lie_of_eq_expMul`: the form of a move between two holomorphic, or real, configurations.
* `forSmall_firstFamily`: **the family before the first link**.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label ParamExp SequenceAverages

variable {N : ℕ} {G : GaugeGroup N}

/-- **The form of a move between two holomorphic configurations is holomorphic** (Core, `lem:logarithm`): if `W = e^{ia₀𝔄}W₀` and `W₀ = e^{ia₀A}U` at a bond near a point, with `a₀‖𝔄‖ < log 2`, and `W` and `A` are holomorphic at the point, then `𝔄` is. -/
theorem analyticAt_form_of_eq_expMul {S : Scales} {W W₀ : ℂ → Config N S.size} {𝔄 A : ℂ → Form1 N S.size} {U : Config N S.size} {b : Fin 4 × Site S.size} {t : ℂ} (hW : AnalyticAt ℂ (fun z ↦ (W z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) t) (hA : AnalyticAt ℂ (fun z ↦ A z b.1 b.2) t)
    (h : ∀ᶠ z in 𝓝 t, W z b.1 b.2 = expMul (S.spacing 0 : ℂ) (𝔄 z) (W₀ z) b.1 b.2 ∧ W₀ z b.1 b.2 = expMul (S.spacing 0 : ℂ) (A z) U b.1 b.2 ∧ S.spacing 0 * ‖𝔄 z b.1 b.2‖ < Real.log 2) :
    AnalyticAt ℂ (fun z ↦ 𝔄 z b.1 b.2) t := by
  have hV : AnalyticAt ℂ (fun z ↦ (((W z b.1 b.2 * (U b.1 b.2)⁻¹ * expU (-(Complex.I * (S.spacing 0 : ℂ)) • A z b.1 b.2) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ)) t :=
    (hW.mul (analyticAt_const (v := (((U b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)))).mul (analyticAt_expU hA (-(Complex.I * (S.spacing 0 : ℂ))))
  refine analyticAt_form_of_eq_moveC (S := S) (d := b) (V := fun z μ x ↦ W z μ x * (U μ x)⁻¹ * expU (-(Complex.I * (S.spacing 0 : ℂ)) • A z μ x)) (𝔞 := 𝔄) hV (h.mono fun z hz ↦ ⟨?_, hz.2.2⟩)
  obtain ⟨h₁, h₂, -⟩ := hz
  rw [moveC_one_smul_apply, h₁, expMul, h₂, expMul, neg_smul, ← CoreLean.expU_inv]
  group

/-- **The form of a move between two configurations in `G` has values in `𝔤`** if it has values in `𝔤^c` and is small (Core, `lem:logarithm`). -/
theorem form_mem_lie_of_eq_expMul (hG : G.LieInput) {S : Scales} {W W₀ : Config N S.size} {𝔄 : Form1 N S.size} {b : Fin 4 × Site S.size} (h : W b.1 b.2 = expMul (S.spacing 0 : ℂ) 𝔄 W₀ b.1 b.2) (hs : S.spacing 0 * ‖𝔄 b.1 b.2‖ < Real.log 2) (hmem : 𝔄 b.1 b.2 ∈ G.lieC)
    (hW : W b.1 b.2 ∈ G.carrier) (hW₀ : W₀ b.1 b.2 ∈ G.carrier) : 𝔄 b.1 b.2 ∈ G.lie := by
  refine form_mem_lie_of_eq_moveC (S := S) (d := b) (V := fun μ x ↦ W μ x * (W₀ μ x)⁻¹) hG ?_ hs hmem (G.unitary _ (mul_mem hW (inv_mem hW₀)))
  rw [moveC_one_smul_apply, h, expMul]
  exact mul_inv_cancel_right _ _

variable [NeZero N] [CompactSpace G.carrier]

/-- **The base of an operation as the centre of the first link** (Core, `prop:first-configuration`, the hypotheses on the reference field) at a stage: it is a reference field in the axial gauge of the new sequence, with a constant of at most `ϑ`, and in the box of every treated component in the domain of the link the field of the centre is the transform of a field within `ϑ` of the averages of the base, by a transformation which is `1` outside the box. Along the line of the parameters the background fields of these boxes are moves of the field of the centre with a constant of at most `ϑ` (Core, `def:chain-pair`(iii)), and the second link is the centre of a link over the base, by a transformation whose values at the centres of the cells are `1` outside the boxes (Core, `prop:second-configuration`). -/
def OperationFamily.HasFirstCentre {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationFamily G K T f c ϖ a C n) (D : S.t.1.label.ChainDomains) (ϑ : ℝ) : Prop :=
  ∃ (Zr : MinimiserCentre G C.toScales) (t : ℝ), t ≤ ϑ ∧ S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box Zr S.centre t ∧
    (∃ (Y₀ : Finset (C.pi n S.t.1.label.ord_le).Idx → GField G (C.cellNum n)) (h₀ : Finset (C.pi n S.t.1.label.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)), ∀ X ∈ S.ξ.treated, X ⊆ D.Y₃ →
      (∀ y ∉ (C.cells n S.t.1.label.ord_le).pointsIn (S.t.1.label.treatedBox (S.op n).toOperationParams X), h₀ X y = 1) ∧
      G.IsMoveOn (S.t.1.label.treatedBoxBonds (S.op n) X) (fieldAverage C.toScales B.hr n S.t.1.label.ord_le S.centre.base).toConfig ϑ (Y₀ X).toConfig ∧
      ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, S.centre.boxField.toConfig b.1 b.2 = (h₀ X • Y₀ X).toConfig b.1 b.2) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, X ⊆ D.Y₃ → G.IsMoveOn (S.t.1.label.treatedBoxBonds (S.op n) X) S.centre.boxField.toConfig ϑ
      (S.t.1.label.boxPairBackgroundAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v (y * Complex.I)).F.pairConfig n))) ∧
    ∃ h₂ : Site C.size → G.carrier,
      (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsLinkCentre S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG K.ν ϑ
        (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X S.centre.base)
        (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre) ∧
      ∀ x ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₂ \ S.t.1.label.treatedBoxRegion (S.op n).toOperationParams S.ξ.treated,
        (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).cellGauge (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) x = 1

/-- The base with a larger constant. -/
theorem OperationFamily.HasFirstCentre.mono {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} {S : OperationFamily G K T f c ϖ a C n} {D : S.t.1.label.ChainDomains} {ϑ ϑ' : ℝ} (h : S.HasFirstCentre D ϑ) (hϑ : ϑ ≤ ϑ') : S.HasFirstCentre D ϑ' := by
  obtain ⟨Zr, t, ht, hZr, ⟨Y₀, h₀, hbox⟩, hmove, h₂, hlink, hone⟩ := h
  refine ⟨Zr, t, ht.trans hϑ, hZr, ⟨Y₀, h₀, fun X hX hXY ↦ ?_⟩, fun y hy X hX hXY ↦ (hmove y hy X hX hXY).mono subset_rfl hϑ, h₂, ?_, hone⟩
  · obtain ⟨k₁, k₂, k₃⟩ := hbox X hX hXY
    exact ⟨k₁, k₂.mono subset_rfl hϑ, k₃⟩
  · obtain ⟨F, hF, hdata⟩ := hlink.exists_data
    exact { hlink with exists_data := ⟨F, fun i hi ↦ (hF i hi).mono subset_rfl hϑ, hdata⟩ }

/-- **The family before the first link** (Core, `def:chain-pair`(iii), `def:chain-base`, `prop:chain-membership`(iii)): for small couplings the configurations of the pairs are a family of moves of the base of the chain on the domain of the first link, in the units of the new sequence, with a constant which is as small as one likes. -/
theorem forSmall_firstFamily (B : OperationBase G) {ρ : OperationConstants G B → ℝ} (hρ : ∀ K, 0 < ρ K) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) →
    ∃ (U₀ : GField G C.size) (A₀ : ℂ → Form1 N C.size), SupportField.restrict (S.Y₃ ∩ (S.ℓ.linkSupport ∪ S.ξ.region)) U₀ = SupportField.restrict (S.Y₃ ∩ (S.ℓ.linkSupport ∪ S.ξ.region)) S.centre.base ∧
      (S.A.h𝒳.chainNewSeq S.A.hL).IsFamilyMoveOn G (ρ K) (S.Y₃ ∩ (S.ℓ.linkSupport ∪ S.ξ.region)) U₀ A₀ (fun _ ↦ 0) (fun _ _ ↦ 1) (fun z ↦ (S.v z).F.pairConfig) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : OperationConstants G B → ℝ, ∀ K, σ K = min (ρ K / 80) (1 / 2048) := ⟨_, fun _ ↦ rfl⟩
  have hσ₀ (K : OperationConstants G B) : 0 < σ K := by
    have h := hρ K
    rw [hσ]
    positivity
  have hδ (K : OperationConstants G B) : 0 < σ K / (K.Cς + 1) := div_pos (hσ₀ K) (by linarith only [K.hCς])
  refine ⟨fun K ↦ min (ρ K / 2) (1 / (512 * (√N + 1))), fun K ↦ lt_min (half_pos (hρ K)) (by positivity), (forSmall_sizes B hδ).mono ?_⟩
  intro K T f c ϖ a C n S ⟨_, _, hρn⟩ ⟨Zr, t, ht, hZr, _⟩
  have hρ₀ := (hρn n le_rfl).1.2
  have ht₀ : 0 ≤ t := hZr.nonneg
  obtain ⟨ht₁, ht₂⟩ := le_min_iff.1 ht
  have hNt : √N * t ≤ 1 / 512 := by
    have h₁ : t * (512 * (√N + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 ht₂
    linarith only [h₁, ht₀, show t * (512 * (√N + 1)) = 512 * (√N * t) + 512 * t by ring]
  -- the bound `X` of the sources
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = K.Cς * S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hςX : S.ς ≤ X := hX ▸ S.hς
  have hXσ : X ≤ σ K := by
    have h₁ : K.Cς + 1 ≠ 0 := by linarith only [K.hCς]
    calc X = K.Cς * S.Φ.ρ.ρ₀ n := hX
      _ ≤ K.Cς * (σ K / (K.Cς + 1)) := mul_le_mul_of_nonneg_left hρ₀ K.hCς
      _ ≤ (K.Cς + 1) * (σ K / (K.Cς + 1)) := mul_le_mul_of_nonneg_right (by linarith only []) (hδ K).le
      _ = σ K := mul_div_cancel₀ (σ K) h₁
  rw [hσ, le_min_iff] at hXσ
  obtain ⟨L⟩ := S.nonempty_secondLink
  have hτ₀ : 0 ≤ S.τ₀ := L.input_centre.base_nonneg
  have hS₀ : 0 ≤ S.t₀ := S.ht₀
  have hτX : S.τ₀ ≤ X := by
    obtain ⟨m₃, m₂, -, h₃, h₂, -, h⟩ := L.input_centre.exists_le
    linarith only [h₃, h₂, h, hS₀, hςX]
  have hX₀ : 0 ≤ X := hτ₀.trans hτX
  have hlog : (1 : ℝ) / 2048 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  -- the domains
  have hYX : (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X := (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y_subset_X
  have hU : EqOnBondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig S.centre.base.toConfig := SupportField.eqOnBondsIn_toConfig_extend_restrict _ S.centre.base 1
  have hpl : (S.A.h𝒳.chainNewSeq S.A.hL).PlaqDevLE (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y t ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1) :=
    fun j hj p hp ↦ hZr.isReferenceField.mem_regularFields.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter_right hYX) hp)
  -- the bound of the move of the argument
  have hbound {B' : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : S.ℓ.ChainArguments N} {y₃ : Form1 N C.size} {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : LinkArgument N C.toScales} (I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς B' 𝔄 A y₃ k₃ J) (x : Site C.size) (hx : x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y) :
      unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig 𝔄 ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.spacingAt x) x ≤ X := by
    obtain ⟨m₃, m₂, hsrc, h₃, h₂, -, h⟩ := I.exists_le
    have h₁ := LocalisedSetting.le_weightedUnitNorm (𝔖 := S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃) (δ := K.ν.rate) (U := ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig) (c := 𝔄) (x := x) ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y_subset_plusSites hx)
    rw [DomainSeq.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h₁
    exact h₁.trans ((le_add_of_nonneg_right LocalisedSetting.unitNormOn_nonneg).trans ((hsrc x hx).trans (by linarith only [h₂, h, hS₀, hτ₀, hςX])))
  have hsmall {𝔄 : Form1 N C.size} (h : ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y, unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig 𝔄 ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.spacingAt x) x ≤ X) (b : Fin 4 × Site C.size)
      (hb : b ∈ bondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y) : C.spacing 0 * ‖𝔄 b.1 b.2‖ < Real.log 2 := by
    have h₁ := (mul_norm_le_unitNorm (U := ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig) (c := 𝔄) (x := b.2) ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.spacingAt_pos b.2).le b.1).trans (h b.2 (mem_bondsIn.1 hb).1)
    have h₂ : C.spacing 0 ≤ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.spacingAt b.2 := C.spacing_monotone (Nat.zero_le _)
    exact ((mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans h₁).trans_lt (hXσ.2.trans_lt hlog)
  -- the real parameters near zero
  have hI₀ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hofReal : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul]
    exact Complex.continuous_ofReal.tendsto' (0 : ℝ) (0 : ℂ) Complex.ofReal_zero
  -- the pair and the form of its base along the family
  have hpair (z : ℂ) (b : Fin 4 × Site C.size) : (S.Pz z).Ub b.1 (b.2.cast S.Φ.D₀.size_eq_N0) = (S.v z).F.pairConfig b.1 b.2 := by
    rw [(S.hv.pair z).1, Config.cast_apply_cast]
  have hPan (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (b : Fin 4 × Site C.size) : AnalyticAt ℂ (fun z ↦ ((S.v z).F.pairConfig b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) :=
    ((S.hv.analytic y hy).1 b.1 (b.2.cast S.Φ.D₀.size_eq_N0)).congr (.of_forall fun z ↦ congrArg Units.val (hpair z b))
  have hPr : ∀ᶠ x : ℝ in 𝓝 0, ∀ b : Fin 4 × Site C.size, (S.v x).F.pairConfig b.1 b.2 ∈ G.carrier :=
    S.hv.real.mono fun x hx b ↦ hpair x b ▸ (hx.1 b.1 (b.2.cast S.Φ.D₀.size_eq_N0)).1
  have hJan (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (b : Fin 4 × Site C.size) : AnalyticAt ℂ (fun z ↦ (L.J z).form b.1 b.2) (y * Complex.I) := by
    by_cases h : b.2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) b.1
    · exact ((S.hv.analytic y hy).2.2.base b.1 _ h).congr ((L.near y hy).mono fun z hz ↦ ((congrFun (congrFun hz.2.2.2 b.1) b.2).trans (S.castBase_apply _ h)).symm)
    · exact (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ))).congr ((L.near y hy).mono fun z hz ↦ ((congrFun (congrFun hz.2.2.2 b.1) b.2).trans (S.castBase_apply_of_notMem _ h)).symm)
  have hJr : ∀ᶠ x : ℝ in 𝓝 0, ∀ b : Fin 4 × Site C.size, (L.J x).form b.1 b.2 ∈ G.lie := by
    filter_upwards [hofReal.eventually (L.near 0 hI₀), S.hv.real] with x h₁ h₂ b
    by_cases h : b.2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) b.1
    · rw [(congrFun (congrFun h₁.2.2.2 b.1) b.2).trans (S.castBase_apply _ h)]
      exact h₂.2.base b.1 _ h
    · rw [(congrFun (congrFun h₁.2.2.2 b.1) b.2).trans (S.castBase_apply_of_notMem _ h)]
      exact G.zero_mem_lie
  -- the configuration of the base at a bond
  have hJ₀ {B' : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : S.ℓ.ChainArguments N} {y₃ : Form1 N C.size} {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : LinkArgument N C.toScales} (I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς B' 𝔄 A y₃ k₃ J) (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y) :
      J.config b.1 b.2 = expMul (C.spacing 0 : ℂ) J.form ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig b.1 b.2 := by
    rw [I.config_eq, I.form_eq]
    exact I.isBaseRep.eq b (bondsIn_mono hYX hb)
  refine ⟨(SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1, _, ?_,
    DomainSeq.isFamilyMoveOn_of_isBaseRep B.hG (𝔖 := S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃) (D₀ := S.A.h𝒳.chainNewSeq S.A.hL) (T := (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y) (U := (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1) (βd := K.ν.βd) (α := t) (τ := S.τ₀) (m := X) (ρ := ρ K) subset_rfl (fun _ _ ↦ le_rfl) ht₀ hNt hτ₀ hX₀ (by linarith only [hτX, hXσ.2]) (by linarith only [hτX, hXσ.1, ht₁]) hpl
      (A := fun z ↦ (L.Bf z).form) (y := L.𝔄) (H := fun _ ↦ 0) (W₀ := fun z ↦ (L.Bf z).config) (W := fun z ↦ (S.v z).F.pairConfig) (k := fun _ _ ↦ 1)
      (fun y hy ↦ (L.near y hy).mono fun z hz ↦ hz.2.1.isBaseRep)
      (fun y hy ↦ (L.near y hy).mono fun z hz ↦ ⟨hbound hz.2.1, fun b hb ↦ hz.2.1.move_mem b (bondsIn_mono hYX hb)⟩)
      (fun y _ ↦ .of_forall fun z b _ ↦ by
        change (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC ∧ (S.A.h𝒳.chainNewSeq S.A.hL).spacingAt b.2 * ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ρ K
        rw [norm_zero, mul_zero]
        exact ⟨(G.lieCSubmodule B.hG).zero_mem, (hρ K).le⟩)
      (fun y _ ↦ .of_forall fun z x _ ↦ ⟨one_mem _, fun Z ↦ by
        have h₁ : ‖Z‖ ≤ 2 * ‖Z‖ := by linarith only [norm_nonneg Z]
        simpa only [inv_one, Ad_one] using And.intro h₁ h₁⟩)
      (fun y hy ↦ (L.near y hy).mono fun z hz b _ ↦ by
        rw [hz.2.2.1, hz.2.1.config_eq]
        simp only [Config.gauge, one_mul, inv_one, mul_one])
      (fun y hy b _ ↦ (hJan y hy b).congr ((L.near y hy).mono fun z hz ↦ congrFun (congrFun hz.2.1.form_eq b.1) b.2))
      (fun y hy b hb ↦ analyticAt_form_of_eq_expMul (W := fun z ↦ (S.v z).F.pairConfig) (W₀ := fun z ↦ (L.J z).config) (𝔄 := L.𝔄) (A := fun z ↦ (L.J z).form) (U := ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig) (b := b) (hPan y hy b) (hJan y hy b)
        ((L.near y hy).mono fun z hz ↦ ⟨congrFun (congrFun hz.2.2.1 b.1) b.2, hJ₀ hz.2.1 b hb, hsmall (hbound hz.2.1) b hb⟩))
      (fun _ _ _ _ ↦ analyticAt_const) (fun _ _ _ _ ↦ analyticAt_const)
      (by
        filter_upwards [hJr, hPr, hofReal.eventually (L.near 0 hI₀)] with x h₁ h₂ h₃
        refine ⟨fun b hb ↦ ⟨?_, ?_, G.zero_mem_lie⟩, fun _ _ ↦ one_mem _⟩
        · rw [← h₃.2.1.form_eq]
          exact h₁ b
        · refine form_mem_lie_of_eq_expMul B.hG (W := (S.v x).F.pairConfig) (W₀ := (L.J x).config) (𝔄 := L.𝔄 x) (b := b) (congrFun (congrFun h₃.2.2.1 b.1) b.2) (hsmall (hbound h₃.2.1) b hb) (h₃.2.1.move_mem b (bondsIn_mono hYX hb)) (h₂ b) ?_
          rw [hJ₀ h₃.2.1 b hb]
          exact expMul_apply_mem_carrier _ (h₁ b) ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1 b.1 b.2).2)⟩
  exact SupportField.restrict_restrict_extend hYX S.centre.base

end CoreLean.WilsonLoop

end
