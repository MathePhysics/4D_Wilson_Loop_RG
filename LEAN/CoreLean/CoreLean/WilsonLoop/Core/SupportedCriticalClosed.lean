module

public import CoreLean.RetainedVariationalSupportedKernel
public import CoreLean.RetainedVariationalSupportedInverse
public import CoreLean.WilsonLoop.Core.AverageRowContinuity
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.KernelLimit
public import CoreLean.WilsonLoop.Core.CurrentContinuity
public import CoreLean.WilsonLoop.Core.NormsContinuous
public import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# The supported critical fields form a closed set among the small fields

A supported configuration `U` on a set `W` of fine sites is critical (upstream's
`RetainedVariational.SupportedCriticalField`; Core, `def:minimal`(i) and `def:support`(iii)) if
its current `J_W(U)` annihilates the real forms `A` on the bonds of `W` with `Q(U)A = 0` on the
layer bonds of `W`.  Among the configurations with values in `G` whose plaquettes in `W` are small
(upstream's `SupportedChartPlaquettes` with a constant `α ≤ c`, `c` depending on `L` and `G`
only), the critical ones form a closed set.

The proof: at such a configuration `Q(U)` maps the real forms of `W` onto the real data of the
layer bonds of `W` (Core, `prop:constraint-chart`(iii), carried to `W` by (v); upstream's
`RetainedVariational.retained_supported_test_operator`), and into them at every such
configuration; `Q(U)` depends continuously on `U` (`exists_continuousAt_Qseq_of_rowPlaquettes`),
and so does `J_W(U)` (`continuous_supportCurrent`).  At a limit `U` of critical `Uₙ` every real
`A` with `Q(U)A = 0` is a limit of real `Aₙ` with `Q(Uₙ)Aₙ = 0`, and
`⟨A, J_W(U)⟩ = lim ⟨Aₙ, J_W(Uₙ)⟩ = 0`
(`ContinuousLinearMap.ker_le_ker_of_tendsto_of_le_range`).

## Main statements

* `CoreLean.RetainedVariational.continuous_supportCurrent`: the current of the plaquettes of a
  support depends continuously on the configuration.
* `CoreLean.RetainedVariational.SupportedChartPlaquettes.plaqBoundHS_Xc`: the plaquette bound of
  a supported configuration on the row of each layer bond.
* `CoreLean.RetainedVariational.isClosed_setOf_forall_mem_carrier`,
  `CoreLean.RetainedVariational.isClosed_setOf_supportedChartPlaquettes`: the configurations with
  values in a closed `G`, and those with small plaquettes, form closed sets.
* `CoreLean.RetainedVariational.exists_supportedCriticalField_of_mem_closure`: a limit of small
  critical configurations is critical.
* `CoreLean.RetainedVariational.exists_isClosed_inter_setOf_supportedCriticalField`: the critical
  configurations of a closed set of small configurations form a closed set.

## References

* Core, `def:minimal`(i), `def:support`(iii), `prop:constraint-chart`(iii), (v), `def:operators`(i).
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SFBounds BlockHolonomies LatticePaths
  BlockFormDirichlet BlockFormDirichlet.LayerBump ConcretePairing PairConcrete

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Q[" S "," V "]" => Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V

/-! ### The current of a support -/

/-- **The curvature of the plaquettes of a support depends continuously on the configuration**
(Core, `def:support`(iii): the curvature on the plaquettes of `W`, `0` on the others;
`continuous_curv`). -/
theorem continuous_supportCurvature (S : SeqDom) (hG : G.LieInput) (W : Set Fine[S]) :
    Continuous (supportCurvature S hG W) := by
  refine continuous_pi fun μ ↦ continuous_pi fun ν ↦ continuous_pi fun x ↦ ?_
  simp only [supportCurvature]
  split_ifs
  · exact (continuous_apply x).comp ((continuous_apply ν).comp ((continuous_apply μ).comp
      (continuous_curv (aC S) hG continuous_id)))
  · exact continuous_const

/-- **The current of the plaquettes of a support depends continuously on the configuration**
(Core, `def:support`(iii): `J_W(U) = D^*_U F_W(U)`; `continuous_Ds2`,
`continuous_supportCurvature`). -/
theorem continuous_supportCurrent (S : SeqDom) (hG : G.LieInput) (W : Set Fine[S]) :
    Continuous (supportCurrent S hG W) :=
  continuous_Ds2 (aC S) continuous_id (continuous_supportCurvature S hG W)

/-! ### The plaquette bounds of a small supported configuration -/

namespace SupportedChartPlaquettes

variable {S : SeqDom} {W : Set Fine[S]} {U : SupportedConfig S W N} {α : ℝ}

/-- **The plaquette bound of a supported configuration on the regions `W ∩ Ω_j`**, in the form
`PlaqBoundHS` of upstream's estimates: the bound of `SupportedChartPlaquettes` on the plaquettes
with two distinct directions, and `U(∂p) = 1` on the degenerate ones. -/
theorem plaqBoundHS (h : SupportedChartPlaquettes S W U α) (hα : 0 ≤ α) {j : ℕ} (hj : j ≤ S.k) :
    PlaqBoundHS (supportedConfigValue S W U) (W ∩ S.toDomSeq.Ω j)
      (α * (a0 S / sp S.L S.k j) ^ 2) := by
  intro μ ν x hx
  by_cases he : μ = ν
  · subst ν
    rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    exact mul_nonneg hα (sq_nonneg _)
  exact h j hj μ ν x he (by
    simpa only [PlaqIn, Set.mem_inter_iff, Set.mem_preimage, S.mem_toDomSeq_Ω] using hx)

/-- **The plaquette bound of a supported configuration on the row of a layer bond**: for a set `W`
with upstream's collar and `R L^{m_M} ≥ 4L`, the plaquettes of a configuration with
`SupportedChartPlaquettes S W U α` in the row `SFBounds.Xc` of every layer bond `c` of scale `j`
are at most `α (a₀/a_{j-1})²`.  The row lies in `W` (`support_row_chart_plaquettes`) and in
`Ω_{j-1}` (`BlockFormDirichlet.LayerBump.rowBox_mem_prev`). -/
theorem plaqBoundHS_Xc (h : SupportedChartPlaquettes S W U α) (hα : 0 ≤ α)
    (hW : SupportCollar S W) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (c : LBond S) :
    PlaqBoundHS (supportedConfigValue S W U) (Xc S c.scale (initialFine S c) c.val.2.2)
      (α * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2) := by
  intro μ ν x hx
  by_cases he : μ = ν
  · subst ν
    rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    exact mul_nonneg hα (sq_nonneg _)
  have hΩ {y : Fine[S]} (hy : y ∈ (Xc S c.scale (initialFine S c) c.val.2.2 : Set Fine[S])) :
      y ∈ S.ef ⁻¹' S.Ω (c.scale - 1) ∩ Xc S c.scale (initialFine S c) c.val.2.2 :=
    ⟨rowBox_mem_prev S hRM c (Xc_subset_rowBox S c hy), hy⟩
  exact support_row_chart_plaquettes S hW
    ((Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM) U h c μ ν x he
    ⟨hΩ hx.1, hΩ hx.2.1, hΩ hx.2.2.1, hΩ hx.2.2.2⟩

end SupportedChartPlaquettes

/-! ### The small configurations form a closed set -/

/-- **The values of a closed gauge group form a closed set** of invertible matrices: the preimage
of the closed set `G.mats` of its matrices under `Units.val`. -/
theorem _root_.CoreLean.GaugeGroup.isClosed_carrier_of_isClosed_mats (hGc : IsClosed G.mats) :
    IsClosed (G.carrier : Set Matˣ) := by
  have : (G.carrier : Set Matˣ) = Units.val ⁻¹' G.mats := by
    ext V
    exact ⟨fun h ↦ ⟨V, h, rfl⟩, fun ⟨V', hV', h⟩ ↦ Units.ext h ▸ hV'⟩
  exact this ▸ hGc.preimage Units.continuous_val

/-- **The configurations with values in a closed gauge group form a closed set.** -/
theorem isClosed_setOf_forall_mem_carrier {ι : Type*} (hGc : IsClosed G.mats) :
    IsClosed {V : ι → Matˣ | ∀ b, V b ∈ G.carrier} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun b ↦
    (GaugeGroup.isClosed_carrier_of_isClosed_mats hGc).preimage (continuous_apply b)

/-- **The plaquette bound `SupportedChartPlaquettes S W · α` defines a closed set** of supported
configurations: each of its inequalities is between continuous functions of the
configuration. -/
theorem isClosed_setOf_supportedChartPlaquettes {S : SeqDom} {W : Set Fine[S]} {α : ℝ} :
    IsClosed {U : SupportedConfig S W N | SupportedChartPlaquettes S W U α} := by
  simp only [SupportedChartPlaquettes, Set.ofPred_forall]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun μ ↦
    isClosed_iInter fun ν ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
  exact continuous_hs.comp ((Units.continuous_val.comp (continuous_hol_apply
    (supportedConfigValue_continuous S W) (plaqPath μ ν x))).sub continuous_const)

/-! ### Closedness -/

/-- **A limit of small critical supported configurations is critical** (Core,
`def:minimal`(i), `def:support`(iii), with the surjectivity of `Q(U)` on the real forms of
`prop:constraint-chart`(iii), (v)): for a closed `G` and every scale factor `L` there is
`c > 0`, depending on `L` and `G` only, such that for every sequence of domains with the scale
factor `L` and `R L^{m_M} ≥ 4L`, every set `W` of fine sites with upstream's `SupportCollar`, every
`0 ≤ α ≤ c` and every set `s` of configurations with values in `G` and
`SupportedChartPlaquettes S W · α`, every configuration in the closure of the critical
configurations of `s` is critical.  It has the two properties of `s`, since they define a closed
set (`isClosed_setOf_forall_mem_carrier`, `isClosed_setOf_supportedChartPlaquettes`). -/
theorem exists_supportedCriticalField_of_mem_closure [NeZero N] (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (W : Set Fine[S]), SupportCollar S W → ∀ {α : ℝ}, 0 ≤ α → α ≤ c →
      ∀ {s : Set (SupportedConfig S W N)},
        (∀ V ∈ s, (∀ b, V b ∈ G.carrier) ∧ SupportedChartPlaquettes S W V α) →
      ∀ {U : SupportedConfig S W N}, U ∈ closure (s ∩ {V | SupportedCriticalField S hG W V}) →
        SupportedCriticalField S hG W U := by
  rcases lt_or_ge L 3 with hL | hL
  · exact ⟨1, one_pos, fun S hSL ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨εb, CJ, hεb, -, -, hTest⟩ := retained_supported_test_operator hG hGc L hL
  obtain ⟨εQ, hεQ, hQ⟩ := exists_continuousAt_Qseq_of_rowPlaquettes hGc L
  refine ⟨min εb εQ, lt_min hεb hεQ, fun S hSL hRM W hW α hα hαc s hs U hU ↦ ?_⟩
  -- the limit is small, since the small configurations form a closed set
  have hK := (isClosed_setOf_forall_mem_carrier hGc).inter
    (isClosed_setOf_supportedChartPlaquettes (S := S) (W := W) (N := N) (α := α))
  obtain ⟨hUG, hUP⟩ : (∀ b, U b ∈ G.carrier) ∧ SupportedChartPlaquettes S W U α :=
    hK.closure_subset_iff.2 (fun V (hV : V ∈ s ∩ _) ↦ hs V hV.1) hU
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM
  let D := retainedLayerBonds S (S.ef '' W)
  let E := supportedRealForms S hG W
  let V₀ := supportedConfigValue S W (N := N)
  -- `Q(V)` and `⟨·, J_W(V)⟩` on the real forms of `W`, as continuous real linear maps
  let Qr (V : SupportedConfig S W N) : E →L[ℝ] (D → Mat) :=
    ((LinearMap.pi fun c : D ↦ LinearMap.proj (R := ℝ) (φ := fun _ : LBond S ↦ Mat) c.1) ∘ₗ
      (Q[S, V₀ V]).restrictScalars ℝ ∘ₗ E.subtype).toContinuousLinearMap
  let j (V : SupportedConfig S W N) : E →L[ℝ] ℂ :=
    (((pairForm1 (aC S)).flip (supportCurrent S hG W (V₀ V))).restrictScalars ℝ ∘ₗ
      E.subtype).toContinuousLinearMap
  -- the real data of the layer bonds of `W`
  let F₀ : Submodule ℝ (D → Mat) := Submodule.pi Set.univ fun _ ↦ G.lieSubmodule hG
  -- the estimates of `Q` at the small configurations
  have hTestAt {V : SupportedConfig S W N} (hVG : ∀ b, V b ∈ G.carrier)
      (hVP : SupportedChartPlaquettes S W V α) :=
    hTest S hSL hRM W (V₀ V) (support_chart_test_support S hW hRM₂ (V₀ V))
      (supportedConfigValue_isGField S G W V hVG) hα (hαc.trans (min_le_left _ _))
      (fun j hj ↦ hVP.plaqBoundHS hα hj)
  let l := 𝓝[s ∩ {V | SupportedCriticalField S hG W V}] U
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hU
  have hsl : ∀ᶠ V in l, V ∈ s ∩ {V | SupportedCriticalField S hG W V} := self_mem_nhdsWithin
  have hQt : Tendsto Qr l (𝓝 (Qr U)) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    refine continuousAt_clm_apply.2 fun A ↦ continuousAt_pi.2 fun c ↦ ?_
    exact (hQ S hSL (V₀ U) (supportedConfigValue_isGField S G W U hUG) hα
      (hαc.trans (min_le_right _ _)) c.1 (hUP.plaqBoundHS_Xc hα hW hRM c.1) A.1).comp
      (supportedConfigValue_continuous S W).continuousAt
  have hjt : Tendsto j l (𝓝 (j U)) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    refine continuousAt_clm_apply.2 fun A ↦ ?_
    exact ((LinearMap.continuous_of_finiteDimensional (pairForm1 (aC S) A.1)).comp
      ((continuous_supportCurrent S hG W).comp (supportedConfigValue_continuous S W))).continuousAt
  have hF₀ : F₀ ≤ LinearMap.range (Qr U : E →ₗ[ℝ] (D → Mat)) := by
    intro ξ hξ
    classical
    let ξ' (c : LBond S) : Mat := if hc : c ∈ D then ξ ⟨c, hc⟩ else 0
    have hξ' (c : LBond S) : ξ' c ∈ G.lie := by
      change (if hc : c ∈ D then ξ ⟨c, hc⟩ else 0) ∈ G.lie
      by_cases hc : c ∈ D
      · rw [dite_eq_left hc]
        exact hξ ⟨c, hc⟩ (Set.mem_univ _)
      · rw [dite_eq_right hc]
        exact G.zero_mem_lie
    obtain ⟨A, hAl, hAW, hAQ⟩ := (hTestAt hUG hUP).2.1 ξ' hξ' fun c hc ↦ dite_eq_right hc
    exact ⟨⟨A, hAl, hAW⟩, funext fun c ↦ (hAQ c.1 c.2).trans (dite_eq_left c.2)⟩
  have hrange : ∀ᶠ V in l, LinearMap.range (Qr V : E →ₗ[ℝ] (D → Mat)) ≤ F₀ := by
    filter_upwards [hsl] with V hV
    rintro _ ⟨A, rfl⟩ c -
    exact (hTestAt (hs V hV.1).1 (hs V hV.1).2).1 A.1 A.2.1 c.1 c.2
  have hkerl : ∀ᶠ V in l, LinearMap.ker (Qr V : E →ₗ[ℝ] (D → Mat)) ≤
      LinearMap.ker (j V : E →ₗ[ℝ] ℂ) := by
    filter_upwards [hsl] with V hV A hA
    exact hV.2 A.1 A.2.1 A.2.2 fun c hc ↦ congrFun (LinearMap.mem_ker.1 hA) ⟨c, hc⟩
  have hker := ContinuousLinearMap.ker_le_ker_of_tendsto_of_le_range
    (Submodule.ClosedComplemented.of_finiteDimensional F₀) hQt hjt hF₀ hrange hkerl
  intro A hAl hAW hAQ
  exact LinearMap.mem_ker.1 (hker (x := ⟨A, hAl, hAW⟩) (LinearMap.mem_ker.2 (funext fun c ↦
    hAQ c.1 c.2)))

/-- **The critical configurations of a closed set of small configurations form a closed set**
(Core, `def:minimal`(i), `def:support`(iii)): with the number `c` of
`exists_supportedCriticalField_of_mem_closure`, depending on `L` and `G` only, for every closed set
`s` of configurations with values in `G` and `SupportedChartPlaquettes S W · α`, `0 ≤ α ≤ c`, the
critical configurations of `s` form a closed set. -/
theorem exists_isClosed_inter_setOf_supportedCriticalField [NeZero N] (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (W : Set Fine[S]), SupportCollar S W → ∀ {α : ℝ}, 0 ≤ α → α ≤ c →
      ∀ {s : Set (SupportedConfig S W N)}, IsClosed s →
        (∀ V ∈ s, (∀ b, V b ∈ G.carrier) ∧ SupportedChartPlaquettes S W V α) →
        IsClosed (s ∩ {V | SupportedCriticalField S hG W V}) := by
  obtain ⟨c, hc, H⟩ := exists_supportedCriticalField_of_mem_closure hG hGc L
  refine ⟨c, hc, fun S hSL hRM W hW α hα hαc s hs hsmall ↦ isClosed_of_closure_subset
    fun U hU ↦ ?_⟩
  have hUs : U ∈ s := hs.closure_subset (closure_mono Set.inter_subset_left hU)
  exact ⟨hUs, H S hSL hRM W hW hα hαc hsmall hU⟩

end CoreLean.RetainedVariational
