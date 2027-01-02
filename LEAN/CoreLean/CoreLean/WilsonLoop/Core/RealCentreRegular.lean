module

public import CoreLean.WilsonLoop.Core.OperationCouplings
public import CoreLean.WilsonLoop.Core.OperationInner
public import CoreLean.WilsonLoop.Core.OperationLayerRatio
public import CoreLean.WilsonLoop.Core.OperationTermData
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.RealCentreCurrent
public import CoreLean.WilsonLoop.Core.ZoneOperationGeometry

/-!
# The real centre of an operation is regular near the old region

Core, `lem:last-test-background`, `lem:third-gauge-regular`: near a treated component the plaquettes of the real third configuration differ from those of the background of the term by a form of the order of `ρ_{0,i}`, with a factor which is small for small couplings. So they have the
bounds of the regularity in the units of the layers, and the current has them since the configuration is critical.

## Main statements

* `forSmall_plaqNearOld`: the plaquettes near a treated component.
* `forSmall_readingRegular`: the real centre is regular in the layers of the label near and in the old region.

## References

* Core `lem:last-test-background`, `lem:third-gauge-regular`, `prop:history-regular`.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp LatticePaths OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The number `a_⋆` is small** (Core, `eq:a-star`): it is below any number which is chosen before the couplings. -/
theorem forSmall_aStar (B : OperationBase G) {δ : OperationConstants G B → ℝ} (hδ : ∀ K, 0 < δ K) : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ S.aStar ≤ δ K := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, δ K, le_rfl, one_pos, hδ K, fun T f c ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  exact (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C _ n S _ _ ha ↦ ha

/-- **The constants of the data of the term are small for small couplings** (Core, `prop:history-regular`(i)). -/
theorem forSmall_dataBound (B : OperationBase G) {δ : OperationConstants G B → ℝ} (hδ : ∀ K, 0 < δ K) : ForSmallOperations B fun {K _ _ _ _ _ _ n} S ↦ ∀ j ≤ n, S.Φ.δd j ≤ δ K := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hL : (0 : ℝ) < B.L := by exact_mod_cast hL₀
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hτ : 0 < δ K / (4 * (B.L : ℝ) ^ 2) := div_pos (hδ K) (by positivity)
  refine ((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 0).and (forSmall_dataThresholds T hL₀ hτ)).mono fun a C h n S _ _ _ j hj ↦ ?_
  have hjk : j ≤ C.k := hj.trans S.ℓ.ord_le
  have h₄ : max (a.ε j) (T.admissibleConstants.cascadeThreshold C.L a.ĝ j) ≤ δ K / (4 * (B.L : ℝ) ^ 2) := max_le (h.1.2.1 j hjk).2.1 (h.2 S.hCL j hjk).2
  have h₅ : 0 ≤ max (a.ε j) (T.admissibleConstants.cascadeThreshold C.L a.ĝ j) := (h.1.1 j hjk).2.2.1.le.trans (le_max_left _ _)
  refine (S.hδd j hjk).trans ?_
  change 2 * (C.L : ℝ) ^ 2 * (1 + S.Φ.c.κs) * max (a.ε j) (T.admissibleConstants.cascadeThreshold C.L a.ĝ j) ≤ δ K
  rw [S.hCL]
  rw [S.hCL] at h₄ h₅
  have h₆ : 2 * (B.L : ℝ) ^ 2 * (1 + S.Φ.c.κs) ≤ 4 * (B.L : ℝ) ^ 2 := by
    have h₇ : 2 * (B.L : ℝ) ^ 2 * (1 + S.Φ.c.κs) ≤ 2 * (B.L : ℝ) ^ 2 * 2 := mul_le_mul_of_nonneg_left (by linarith only [S.hκs.2]) (by positivity)
    linarith only [h₇]
  exact (mul_le_mul_of_nonneg_right h₆ h₅).trans ((le_div_iff₀' (by positivity)).1 h₄)

/-- **The numbers of the regularity are small for small couplings.** -/
theorem forSmall_regNumber (B : OperationBase G) {δ : OperationConstants G B → ℝ} (hδ : ∀ K, 0 < δ K) : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ ∀ i, S.Φ.ρ.reg i ≤ δ K := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ hϖ h₁ h₂ h₃ ↦ ?_⟩⟩
  refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ (div_pos (hδ K) hϖ) 0).mono fun a C h n S _ _ _ i ↦ ?_
  obtain ⟨-, -, -, -, p₀, -⟩ := h.1 (min i C.k) (min_le_right _ _)
  obtain ⟨-, -, -, l₀, -⟩ := h.2.1 (min i C.k) (min_le_right _ _)
  rw [S.hρ]
  exact (le_div_iff₀' hϖ).1 ((div_le_self p₀.le hf).trans l₀)

/-- The bound of a plaquette in the unit of a layer is at most the bound in the unit of a lower layer. -/
theorem OperationFamily.reg_mul_le (S : OperationFamily G K T f c ϖ a C n) {i l : ℕ} (hil : i ≤ l) : S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2 ≤ S.Φ.ρ.reg i * (C.spacing 0 / C.spacing i) ^ 2 := by
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hL : (2 : ℝ) ≤ C.L := by exact_mod_cast (by norm_num : 2 ≤ 28).trans S.A.hL
  have hreg (j : ℕ) : S.Φ.ρ.reg j = ϖ * S.Φ.ρ.ρ₀ j := by
    rw [S.hρ]
    rfl
  have hϖ : 0 < ϖ := K.hϖ₀.trans_le S.hϖ
  have hρ₀ : 0 ≤ S.Φ.ρ.ρ₀ i := hv.ρ₀_nonneg i
  have h₁ : S.Φ.ρ.ρ₀ l ≤ 2 ^ (l - i) * S.Φ.ρ.ρ₀ i := by
    rcases hil.eq_or_lt with rfl | h
    · rw [Nat.sub_self, pow_zero, one_mul]
    · refine (hv.growth₀ i l h).trans (mul_le_mul_of_nonneg_right ?_ hρ₀)
      have : (0 : ℝ) < 2 ^ (l - i) := by positivity
      linarith only [this]
  have hq : (1 : ℝ) ≤ (C.L : ℝ) ^ (l - i) := one_le_pow₀ (by linarith only [hL])
  have hq₀ : (0 : ℝ) < (C.L : ℝ) ^ (l - i) := one_pos.trans_le hq
  have h₂ : C.spacing 0 / C.spacing l = C.spacing 0 / C.spacing i * ((C.L : ℝ) ^ (l - i))⁻¹ := by
    rw [← C.spacing_div_spacing_eq_inv_pow hil, div_mul_div_cancel₀ (C.spacing_pos i).ne']
  have h₃ : (2 : ℝ) ^ (l - i) ≤ ((C.L : ℝ) ^ (l - i)) ^ 2 := (pow_le_pow_left₀ (by norm_num) hL _).trans (le_self_pow₀ hq (by norm_num))
  have h₄ : S.Φ.ρ.ρ₀ l * (((C.L : ℝ) ^ (l - i))⁻¹) ^ 2 ≤ S.Φ.ρ.ρ₀ i := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
    exact h₁.trans (mul_le_mul_of_nonneg_right h₃ hρ₀)
  rw [hreg, hreg, h₂]
  calc ϖ * S.Φ.ρ.ρ₀ l * (C.spacing 0 / C.spacing i * ((C.L : ℝ) ^ (l - i))⁻¹) ^ 2 = ϖ * (S.Φ.ρ.ρ₀ l * (((C.L : ℝ) ^ (l - i))⁻¹) ^ 2) * (C.spacing 0 / C.spacing i) ^ 2 := by ring
    _ ≤ ϖ * S.Φ.ρ.ρ₀ i * (C.spacing 0 / C.spacing i) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hϖ.le) (sq_nonneg _)

/-- **The plaquettes of the real centre near a treated component** (Core, `lem:last-test-background`, `lem:third-gauge-regular`): a plaquette in `Y_h^- ∩ W' ∩ Ω_i` has the bound `reg_i/(32 K_reg L²)` in the unit of the layer `i`. The background of the term has half of this bound, and the real centre differs
from it by a form which is small for small couplings. -/
theorem forSmall_plaqNearOld [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ S.HasCentreComponents → S.HasThirdField →
    ∀ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, ∀ i ≤ n, ∀ (μ ν : Fin 4) (x : Site C.size), plaqCorners x μ ν ⊆ S.ℓ.thirdInsideSites S.ops X 8 ∩ S.ℓ.linkSupport → plaqCorners x μ ν ⊆ S.ℓ.Ω i →
      (plaqDev S.centre.field₁ (x, μ, ν) : ℝ) ≤ S.Φ.ρ.reg i / (32 * K.Kreg * (B.L : ℝ) ^ 2) * (C.spacing 0 / C.spacing i) ^ 2 := by
  have hL₀ : (1 : ℝ) ≤ B.L := by exact_mod_cast (by norm_num : 1 ≤ 28).trans B.hL
  obtain ⟨Q, hQ⟩ := exists_comparesAt_minimiserConstants (G := G) B.L B.hr B.hG
  obtain ⟨κ, A, Cs, ϱ, c₀, hκ, hA, hCs, hc₀, H⟩ := MinimiserConstants.IsMinimalOrbit.exists_plaqDev_thirdLink_le_background (hr := B.hr) (hG := B.hG) (Kd := B.Kd) B.hKₘ (hQ B.Kₘ)
  have hCς (K : OperationConstants G B) : 0 ≤ K.Cς := K.hCς
  have hKr (K : OperationConstants G B) : 1 ≤ K.Kreg := K.hKreg
  -- the factor `e` of the bounds
  obtain ⟨q, hq⟩ : ∃ q : OperationConstants G B → ℝ, ∀ K, q K = 4 * K.Cς + Cs + 1 := ⟨_, fun _ ↦ rfl⟩
  have hq₁ (K : OperationConstants G B) : 1 ≤ q K := by rw [hq]; linarith only [hCς K, hCs]
  obtain ⟨m, hm⟩ : ∃ m : OperationConstants G B → ℝ, ∀ K, m K = (A + 1) * q K * K.Kreg * (B.L : ℝ) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hm₁ (K : OperationConstants G B) : 1 ≤ m K := by
    rw [hm]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hA]) (hq₁ K)) (hKr K)) (one_le_pow₀ hL₀)
  obtain ⟨e, he⟩ : ∃ e : OperationConstants G B → ℝ, ∀ K, e K = K.ϖ₀ / (40960 * m K) := ⟨_, fun _ ↦ rfl⟩
  have he₀ (K : OperationConstants G B) : 0 < e K := by
    rw [he]
    exact div_pos K.hϖ₀ (by linarith only [hm₁ K])
  have hem (K : OperationConstants G B) : 40960 * m K * e K = K.ϖ₀ := by
    rw [he]
    have h : (40960 * m K : ℝ) ≠ 0 := by linarith only [hm₁ K]
    exact mul_div_cancel₀ K.ϖ₀ h
  obtain ⟨δ, hδ⟩ : ∃ δ : OperationConstants G B → ℝ, ∀ K, δ K = min c₀ (1 / 512) / (K.ϖ₀ + 1) := ⟨_, fun _ ↦ rfl⟩
  have hδ₀ (K : OperationConstants G B) : 0 < δ K := by
    rw [hδ]
    exact div_pos (lt_min hc₀ (by norm_num)) (by linarith only [K.hϖ₀])
  refine ((((forSmall_constants B ϱ (c₀ := min (min c₀ B.Kₘ.a₁v) 1) (lt_min (lt_min hc₀ B.Kₘ.a₁v_pos) one_pos)).and (forSmall_sizes B (δ := δ) hδ₀)).and
    ((forSmall_aStar B (δ := fun _ ↦ c₀) fun _ ↦ hc₀).and (forSmall_dataBound B (δ := fun K ↦ K.nb.ε) fun K ↦ K.hε.1))).and
    (((forSmall_layerRatio B (τ := e) he₀).and (forSmall_collarDecay B hκ (τ := e) he₀)).and ((forSmall_operationCouplings B (τ := e) he₀).and (forSmall_threshold_pos B)))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨⟨hMc, hϱ, hεc⟩, _, _, hsz⟩, haS, hδd⟩, ⟨Hlay, hexp⟩, ⟨hcpl, _, _⟩, hεn⟩ hcc hthird X hX' i hi μ ν x hxp hxi
  obtain ⟨hX, hXY⟩ := mem_componentsIn.1 hX'
  have hne : S.ξ.treated.Nonempty := ⟨X, hX⟩
  have hL : 28 ≤ C.L := S.A.hL
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hρ₀ (j : ℕ) : 0 ≤ S.Φ.ρ.ρ₀ j := hv.ρ₀_nonneg j
  have hreg (j : ℕ) : S.Φ.ρ.reg j = ϖ * S.Φ.ρ.ρ₀ j := by
    rw [S.hρ]
    rfl
  have hCςK := hCς K
  have hKrK := hKr K
  have hqK := hq₁ K
  have hmK := hm₁ K
  have heK := he₀ K
  have hϖ₀ := K.hϖ₀
  have hL₂ : (1 : ℝ) ≤ (B.L : ℝ) ^ 2 := one_le_pow₀ hL₀
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = K.Kreg * (B.L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hD₁ : 1 ≤ D := hD ▸ one_le_mul_of_one_le_of_one_le hKrK hL₂
  have hgoal : S.Φ.ρ.reg i / (32 * K.Kreg * (B.L : ℝ) ^ 2) * (C.spacing 0 / C.spacing i) ^ 2 = S.Φ.ρ.reg i * (C.spacing 0 / C.spacing i) ^ 2 / (32 * D) := by
    rw [hD]
    ring
  rw [hgoal]
  have hregi : 0 ≤ S.Φ.ρ.reg i * (C.spacing 0 / C.spacing i) ^ 2 := mul_nonneg (hv.reg_nonneg i) (sq_nonneg _)
  -- a degenerate plaquette
  rcases eq_or_ne μ ν with rfl | hμν
  · have h₀ : (plaqDev S.centre.field₁ (x, μ, μ) : ℝ) = 0 := by
      simp only [coe_plaqDev, LatticePaths.plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    rw [h₀]
    exact div_nonneg hregi (by linarith only [hD₁])
  -- the lowest layer of a corner
  have hxc : x ∈ plaqCorners x μ ν := by simp [plaqCorners]
  obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_min_image (plaqCorners x μ ν) (fun z ↦ S.ℓ.toDomainSeq.toDomSeq.sc z) ⟨x, hxc⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = S.ℓ.toDomainSeq.toDomSeq.sc z₀ := ⟨_, rfl⟩
  have hln : l ≤ n := hl ▸ S.ℓ.sc_le z₀
  have hil : i ≤ l := hl ▸ S.ℓ.le_sc_iff.2 (hxi hz₀)
  have hlow (z : Site C.size) (hz : z ∈ plaqCorners x μ ν) : l ≤ S.ℓ.toDomainSeq.toDomSeq.sc z := hl ▸ hmin z hz
  have hup (z : Site C.size) (hz : z ∈ plaqCorners x μ ν) : S.ℓ.toDomainSeq.toDomSeq.sc z ≤ l + 1 := by
    have h₁ : dinf z z₀ ≤ 1 := dinf_le_one_of_mem_plaqCorners hμν hz hz₀
    have h₂ := S.ℓ.sc_le_succ_of_dinf_le hL (by have := S.A.𝔫.toBoundaryParams.eMc_add_two_le; omega) (x := z) (y := z₀) (by omega)
    rwa [← hl] at h₂
  have hold (z : Site C.size) (hz : z ∈ plaqCorners x μ ν) : S.ℓ.toDomainSeq.toDomSeq.sc z ≤ S.old := by
    have h₁ : z ∈ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 3 := (Finset.mem_filter.1 (Finset.mem_inter.1 (hxp hz)).1).1
    by_contra h
    exact (S.A.h𝒳 X hX).notMem_Ω_of_mem_oldNbhd_three h₁ (S.ℓ.le_sc_iff.1 (Nat.lt_of_not_le h : (S.op n).oldOrder n + 1 ≤ S.ℓ.toDomainSeq.toDomSeq.sc z))
  -- the geometry and the centre
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have h𝔱 : S.A.𝔫.UsesMeanTransports := by
    rw [S.h𝔫]
    exact S.hmean
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁', hD₁₂, -⟩ := hg.outerStageDomains (D := S.D) hst
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hst
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by
    rw [hD₁']
    exact ⟨he₁, hgr⟩
  have hXs : (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ := hXY.trans (hD₁'.le.trans hD₁₂)
  obtain ⟨-, -, -, -, -, hreg₁, hcen₁⟩ := (S.hcentre S.D S.hD).1
  rw [K.hKd] at hcen₁
  have hcomp := hcc.component X hX hXs
  have hlabc : S.centre.labelData X = (S.A.h𝒳 X hX).realLabelData S.A.hL S.A.𝔫 (S.A.centre.label X).data (S.A.centre.label X).coord 0 := hcomp.labelData_eq
  have hhalf : S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField := S.A.h𝒳.isBoxHalfRegular_chainOf (𝒵 := S.A.centre) hX (f := (S.v Complex.I).f) hcomp.halfRegular
  -- the bound of the data between the two neighbourhoods
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 2 * (S.ς * (C.spacing ((S.op n).oldOrder n) / C.spacing n) + K.Cς * a.ε n) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = S.Φ.ρ.ρ₀ S.old := ⟨_, rfl⟩
  have hr₀ : 0 ≤ r := hr ▸ hρ₀ _
  have hrδ : r ≤ δ K := hr ▸ (hsz S.old S.lt.le).1.2
  have hpw : (2⁻¹ : ℝ) ^ (n - S.old) * S.Φ.ρ.ρ₀ S.old ≤ r := by
    rw [hr]
    exact mul_le_of_le_one_left (hρ₀ S.old) (pow_le_one₀ (by norm_num) (by norm_num))
  have hς₀ : 0 ≤ S.ς * (C.spacing ((S.op n).oldOrder n) / C.spacing n) + K.Cς * a.ε n := by
    obtain ⟨L⟩ := hthird.nonempty_thirdLink
    have I := (L.toSecondLink.isPoint_member (y := 0) ⟨by norm_num, by norm_num⟩).input
    obtain ⟨m₃, m₂, h₃, h₃₀, h₂₀, h₂, hle⟩ := I.exists_le
    have hς : 0 ≤ S.ς := by linarith only [h₃₀, h₂₀, hle, S.ht₀, I.base_nonneg]
    exact add_nonneg (mul_nonneg hς (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le)) (mul_nonneg hCςK hεn.le)
  have hw₀ : 0 ≤ w := by rw [hw]; linarith only [hς₀]
  have hwr : w ≤ 4 * K.Cς * (e K * r) := by
    have hob : S.old ≤ (S.op n).toOperationParams.baseOrder C n := (S.A.h𝒳 X hX).isActive.oldOrder_lt_baseOrder.le
    have h₁ : C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n ≤ e K * r := (Hlay hne S.old hob).trans (mul_le_mul_of_nonneg_left hpw heK.le)
    have h₂ : a.ε n ≤ e K * r := hr ▸ (hcpl hne S.old le_rfl S.lt.le).1
    have h₃ : S.ς * (C.spacing S.old / C.spacing n) ≤ K.Cς * S.Φ.ρ.ρ₀ n * (C.spacing S.old / C.spacing n) := mul_le_mul_of_nonneg_right S.hς (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le)
    have h₄ : K.Cς * (C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n) ≤ K.Cς * (e K * r) := mul_le_mul_of_nonneg_left h₁ hCςK
    have h₅ : K.Cς * a.ε n ≤ K.Cς * (e K * r) := mul_le_mul_of_nonneg_left h₂ hCςK
    rw [hw]
    linarith only [h₃, h₄, h₅]
  have her₀ : 0 ≤ e K * r := mul_nonneg heK.le hr₀
  -- the numbers
  have hmD : m K = (A + 1) * q K * D := by rw [hm, hD]; ring
  have hqe : 40960 * ((A + 1) * (q K * e K)) * D = K.ϖ₀ := by
    rw [← hem K, hmD]
    ring
  have hqe₀ : 0 ≤ q K * e K := mul_nonneg (by linarith only [hqK]) heK.le
  have hAqe₀ : 0 ≤ A * (q K * e K) := mul_nonneg hA hqe₀
  have hAqeD : 40960 * (A * (q K * e K)) * D ≤ K.ϖ₀ := by
    have h : 0 ≤ q K * e K * D := mul_nonneg hqe₀ (by linarith only [hD₁])
    linarith only [hqe, h]
  have hAqe : A * (q K * e K) * 40960 ≤ K.ϖ₀ := by
    have h : A * (q K * e K) * 1 ≤ A * (q K * e K) * D := mul_le_mul_of_nonneg_left hD₁ hAqe₀
    linarith only [hAqeD, h]
  have hqe₁ : q K * e K ≤ K.ϖ₀ := by
    have h₁ : (A + 1) * (q K * e K) * 1 ≤ (A + 1) * (q K * e K) * D := mul_le_mul_of_nonneg_left hD₁ (mul_nonneg (by linarith only [hA]) hqe₀)
    linarith only [hqe, h₁, hAqe₀, hqe₀]
  have hϖδ {y : ℝ} (hy₀ : 0 ≤ y) (hy : y ≤ δ K) : K.ϖ₀ * y ≤ min c₀ (1 / 512) := by
    have h₁ : y * (K.ϖ₀ + 1) ≤ min c₀ (1 / 512) := (le_div_iff₀ (by linarith only [hϖ₀])).1 (hδ K ▸ hy)
    linarith only [h₁, hy₀]
  have hwq : w ≤ min c₀ (1 / 512) := by
    have h₁ : 4 * K.Cς * (e K * r) ≤ q K * (e K * r) := mul_le_mul_of_nonneg_right (by rw [hq]; linarith only [hCs]) her₀
    have h₂ : q K * e K * r ≤ K.ϖ₀ * r := mul_le_mul_of_nonneg_right hqe₁ hr₀
    have h₃ := hϖδ hr₀ hrδ
    linarith only [hwr, h₁, h₂, h₃]
  have hw₁ : w ≤ 1 := hwq.trans ((min_le_right _ _).trans (by norm_num))
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hε₁ : K.nb.ε ≤ 1 := hεc.trans (min_le_right _ _)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(κ * (C.L * C.M * C.R ((S.op n).oldOrder n + 1)))) := ⟨_, rfl⟩
  have hE₀ : 0 ≤ E := hE ▸ (Real.exp_pos _).le
  have hEr : E ≤ e K * r := hE ▸ (hexp hne).trans (mul_le_mul_of_nonneg_left hpw heK.le)
  have hb : w + E * (Cs * K.nb.ε + w) ≤ q K * (e K * r) := by
    have h₁ : Cs * K.nb.ε + w ≤ Cs + 1 := by
      have h := mul_le_mul_of_nonneg_left hε₁ (by linarith only [hCs] : (0 : ℝ) ≤ Cs)
      linarith only [h, hw₁]
    have h₂ : E * (Cs * K.nb.ε + w) ≤ e K * r * (Cs + 1) := mul_le_mul hEr h₁ (add_nonneg (mul_nonneg (by linarith only [hCs]) hε₀.le) hw₀) her₀
    rw [hq]
    linarith only [hwr, h₂]
  have hb₀ : 0 ≤ w + E * (Cs * K.nb.ε + w) := add_nonneg hw₀ (mul_nonneg hE₀ (add_nonneg (mul_nonneg (by linarith only [hCs]) hε₀.le) hw₀))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = A * (q K * e K) * (32 * S.Φ.ρ.ρ₀ l) := ⟨_, rfl⟩
  have hρl : S.Φ.ρ.ρ₀ l ≤ δ K := (hsz l hln).1.2
  have hρ₁ : 1280 * D * ρ ≤ K.ϖ₀ * S.Φ.ρ.ρ₀ l := by
    have h : 40960 * (A * (q K * e K)) * D * S.Φ.ρ.ρ₀ l ≤ K.ϖ₀ * S.Φ.ρ.ρ₀ l := mul_le_mul_of_nonneg_right hAqeD (hρ₀ l)
    rw [hρ]
    linarith only [h]
  have hρ₂ : ρ ≤ 1 / 512 := by
    have h₁ : A * (q K * e K) * 40960 * S.Φ.ρ.ρ₀ l ≤ K.ϖ₀ * S.Φ.ρ.ρ₀ l := mul_le_mul_of_nonneg_right hAqe (hρ₀ l)
    have h₂ := (hϖδ (hρ₀ l) hρl).trans (min_le_right _ _)
    have h₃ : 0 ≤ A * (q K * e K) * S.Φ.ρ.ρ₀ l := mul_nonneg hAqe₀ (hρ₀ l)
    rw [hρ]
    linarith only [h₁, h₂, h₃]
  have hsize (z : Site C.size) (hz : z ∈ plaqCorners x μ ν) : A * ((w + E * (Cs * K.nb.ε + w)) * oldLayerDecay C.L ((S.op n).oldOrder n) (S.ℓ.toDomainSeq.toDomSeq.sc z)) ≤ ρ := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = S.ℓ.toDomainSeq.toDomSeq.sc z := ⟨_, rfl⟩
    have hjo : j ≤ S.old := hj ▸ hold z hz
    have h₁ : oldLayerDecay C.L S.old j * S.Φ.ρ.ρ₀ S.old ≤ 16 * (2⁻¹ ^ (S.old - j) * S.Φ.ρ.ρ₀ j) := oldLayerDecay_mul_radius_le_pow hL hρ₀ hv.growth₀ hjo
    have h₂ : (2⁻¹ : ℝ) ^ (S.old - j) * S.Φ.ρ.ρ₀ j ≤ S.Φ.ρ.ρ₀ j := mul_le_of_le_one_left (hρ₀ j) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₃ : S.Φ.ρ.ρ₀ j ≤ 2 * S.Φ.ρ.ρ₀ l := by
      have hlj : l ≤ j := hj ▸ hlow z hz
      have hjl : j ≤ l + 1 := hj ▸ hup z hz
      rcases hlj.eq_or_lt with h | h
      · rw [← h]
        linarith only [hρ₀ l]
      · obtain rfl : j = l + 1 := by omega
        have h₄ := hv.growth₀ l (l + 1) (Nat.lt_succ_self l)
        rw [Nat.add_sub_cancel_left, pow_one] at h₄
        linarith only [h₄, hρ₀ l]
    have h₅ : 0 ≤ oldLayerDecay C.L S.old j := by
      rw [oldLayerDecay]
      positivity
    have h₆ : (w + E * (Cs * K.nb.ε + w)) * oldLayerDecay C.L S.old j ≤ q K * (e K * r) * oldLayerDecay C.L S.old j := mul_le_mul_of_nonneg_right hb h₅
    have h₇ : q K * e K * (oldLayerDecay C.L S.old j * r) ≤ q K * e K * (32 * S.Φ.ρ.ρ₀ l) := mul_le_mul_of_nonneg_left (by rw [hr]; linarith only [h₁, h₂, h₃]) hqe₀
    have h₈ : (w + E * (Cs * K.nb.ε + w)) * oldLayerDecay C.L S.old j ≤ q K * e K * (32 * S.Φ.ρ.ρ₀ l) := by linarith only [h₆, h₇]
    rw [← hj, hρ, mul_assoc A]
    exact mul_le_mul_of_nonneg_left h₈ hA
  -- the comparison with the background of the term
  have hεa : K.nb.ε ≤ B.Kₘ.a₁v := hεc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc₀ : K.nb.ε ≤ c₀ := hεc.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨V₂, hV₂r, hV₂o, hV₂a, hV₂p⟩ := S.exists_termData hMc (ε := K.nb.ε) hεa hδd hcc hX hXs
  have hdat : ∀ (hh : (S.op n).oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum ((S.op n).oldOrder n))), C.bondCells hh b ⊆ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 3 \ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 1 →
      ‖(((S.ℓ.thirdLink S.ops S.ξ.treated S.A.𝔫.toBoundaryParams S.D.Y₁ S.centre).data ((S.op n).oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ w := fun hh b hb ↦ by
    obtain ⟨hbℓ, hb₃, hb₁⟩ := (S.A.h𝒳 X hX).mem_layerBonds_inside S.A.hL S.A.𝔫 hb
    rw [S.A.h𝒳.thirdLink_data_inside S.A.hL S.A.𝔫 hX hXY hlabc hbℓ hb₃ hb₁, hw]
    exact hcomp.centre_le _ hh S.lt b ((S.A.h𝒳 X hX).inside_cases S.A.hL S.A.𝔫 hbℓ hb₃ hb₁).2.2.1
  have haS' : (S.op n).aStar ≤ c₀ := (S.hop.aStar_eq n).trans_le haS
  have hmain : (plaqDev S.centre.field₁ (x, μ, ν) : ℝ) ≤ (plaqDev (S.ℓ.backgroundField S.A.𝔫.cubeTest S.A.𝔫.𝔱 V₂) (x, μ, ν) : ℝ) + 20 * ρ * (C.spacing 0 / C.spacing l) ^ 2 :=
    H (eMc := K.eMc) hMc hϱ (C := C) S.A.hL (𝔫 := S.A.𝔫) hS h𝔱 (n := n) (ℓ := S.ℓ) (P := S.op n) (𝒳 := S.ξ.treated) S.A.h𝒳 (Y₁ := S.D.Y₁) hY₁ (X := X) hX hXY (Z := S.centre) (ε := K.nb.ε) hε₀.le hεc₀ hreg₁ hcen₁ haS' hhalf
      (ϖ := w) hw₀ (hwq.trans (min_le_left _ _)) hdat (V₂ := V₂) hV₂r hV₂o (by rw [hw]; exact hV₂a) (μ := μ) (ν := ν) (x := x) hxp (i := l) (hln.trans S.ℓ.ord_le) (ρ := ρ) hρ₂ fun z hz ↦ ⟨hlow z hz, hE ▸ hsize z hz⟩
  have hbg := hV₂p l hln μ ν x (fun z hz ↦ Finset.mem_inter.2 ⟨S.ℓ.linkSupport_subset_supportPlus (Finset.mem_inter.1 (hxp hz)).2, S.ℓ.le_sc_iff.1 (hlow z hz)⟩)
    fun h ↦ absurd (S.ℓ.le_sc_iff.2 (h hz₀)) (by omega)
  -- the sum of the two bounds
  have hsq : 0 ≤ (C.spacing 0 / C.spacing l) ^ 2 := sq_nonneg _
  have h₁ : 64 * D * S.Φ.lay n l ≤ S.Φ.ρ.reg l := by
    have h := S.hlay l hln
    rw [hD]
    linarith only [h]
  have h₂ : 1280 * D * ρ ≤ S.Φ.ρ.reg l := hρ₁.trans (by rw [hreg]; exact mul_le_mul_of_nonneg_right S.hϖ (hρ₀ l))
  have h₃ : 32 * D * (S.Φ.lay n l + 20 * ρ) ≤ S.Φ.ρ.reg l := by linarith only [h₁, h₂]
  have h₄ : 32 * D * (S.Φ.lay n l + 20 * ρ) * (C.spacing 0 / C.spacing l) ^ 2 ≤ S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2 := mul_le_mul_of_nonneg_right h₃ hsq
  have h₅ : (plaqDev S.centre.field₁ (x, μ, ν) : ℝ) ≤ (S.Φ.lay n l + 20 * ρ) * (C.spacing 0 / C.spacing l) ^ 2 := by linarith only [hmain, hbg]
  rw [le_div_iff₀' (by linarith only [hD₁])]
  calc 32 * D * (plaqDev S.centre.field₁ (x, μ, ν) : ℝ) ≤ 32 * D * ((S.Φ.lay n l + 20 * ρ) * (C.spacing 0 / C.spacing l) ^ 2) := mul_le_mul_of_nonneg_left h₅ (by linarith only [hD₁])
    _ ≤ S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2 := by linarith only [h₄]
    _ ≤ S.Φ.ρ.reg i * (C.spacing 0 / C.spacing i) ^ 2 := S.reg_mul_le hil

/-- **The real centre is regular near and in the old region** (Core, `lem:last-test-background`, `lem:third-gauge-regular`): its plaquettes and its current are there at most a sixteenth of the numbers of the regularity, in the units of the layers of the
label. The constant of the regular data doesn't give this, since it is chosen before the couplings; the bound is that of the background of the term, from which the real centre differs by a form of the order of `ρ_{0,i}` with a small factor. -/
theorem forSmall_readingRegular [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.HasCentreComponents → S.HasThirdField →
    ∀ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), (∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i)) →
    ∀ (X : Finset (Site C.size)) (J : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))), J = C.toScales.toTorus X → X ⊆ S.near ∩ S.A.readingNbhd →
      IsRegularIn S.Φ.c.hG S.Φ.D₀.toSeqDom (fun i ↦ S.Φ.ρ.reg i / 16) S.n Ω J (S.link.field.toConfig.cast S.Φ.D₀.size_eq_N0) := by
  have hL₀ : (1 : ℝ) ≤ B.L := by exact_mod_cast (by norm_num : 1 ≤ 28).trans B.hL
  choose c₁ hc₁ Hcur using fun K : OperationConstants G B ↦ K.hcur.1
  refine (((forSmall_plaqNearOld B).and (forSmall_regNumber B (δ := c₁) hc₁)).and ((forSmall_radiusMono B).and (forSmall_constants B 0 (c₀ := B.Kₘ.a₁v) B.Kₘ.a₁v_pos))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨hpl, hrc⟩, hmono, hMc, _, hεa⟩ hcc hthird Ω hΩ X J hJ hXn
  subst hJ
  have hL : 28 ≤ C.L := S.A.hL
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hreg (j : ℕ) : S.Φ.ρ.reg j = ϖ * S.Φ.ρ.ρ₀ j := by
    rw [S.hρ]
    rfl
  have hϖ : 0 < ϖ := K.hϖ₀.trans_le S.hϖ
  have hregm {i j : ℕ} (hij : i ≤ j) : S.Φ.ρ.reg i ≤ S.Φ.ρ.reg j := by
    rw [hreg, hreg]
    exact mul_le_mul_of_nonneg_left (hmono i j hij) hϖ.le
  have hKrK : 1 ≤ K.Kreg := K.hKreg
  have hL₂ : (1 : ℝ) ≤ (B.L : ℝ) ^ 2 := one_le_pow₀ hL₀
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 32 * K.Kreg * (B.L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hD₁ : 32 * (B.L : ℝ) ^ 2 ≤ D := by
    have h : (B.L : ℝ) ^ 2 * 1 ≤ (B.L : ℝ) ^ 2 * K.Kreg := mul_le_mul_of_nonneg_left hKrK (by linarith only [hL₂])
    rw [hD]
    linarith only [h]
  have hD₀ : 0 < D := by linarith only [hD₁, hL₂]
  -- the geometry
  have heMc : S.A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := S.A.𝔫.toBoundaryParams.eMc_add_two_le
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁', -⟩ := hg.outerStageDomains (D := S.D) hst
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hst
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by
    rw [hD₁']
    exact ⟨he₁, hgr⟩
  have hYX : ∀ X ∈ S.ξ.treated, ((C.pi n S.ℓ.ord_le).unionSites X ∩ S.D.Y₁).Nonempty → (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ := by
    rw [hD₁']
    exact hg.outerPieceSaturated
  obtain ⟨-, -, -, -, -, hreg₁, hcen₁⟩ := (S.hcentre S.D S.hD).1
  rw [K.hKd] at hcen₁
  have hXs : X ⊆ S.ℓ.linkSupport := fun z hz ↦ (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 (hXn hz)).1).1).2
  have hcm {z : Site C.size} (hz : z ∈ X) : ∃ X' ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, z ∈ siteNbhd (S.ℓ.oldNbhd X' ((S.op n).oldOrder n) 2) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ (S.op n).oldOrder n) := by
    have h₁ : z ∈ S.near := (Finset.mem_inter.1 (hXn hz)).1
    have h₂ := S.A.h𝒳.mem_siteNbhd_componentsIn hL heMc hYX (Finset.mem_inter.1 (Finset.mem_inter.1 h₁).1).1 (Finset.mem_inter.1 h₁).2
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 h₂
    obtain ⟨X', hX', hwX⟩ := mem_chainNbhd.1 hw
    exact ⟨X', hX', mem_siteNbhd.2 ⟨w, hwX, hzw⟩⟩
  have hA₁ : 1 ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ (S.op n).oldOrder n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hfine : RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (C.toScales.toTorus X) = Site.cast S.Φ.D₀.size_eq_N0 '' (X : Set (Site C.size)) := S.Φ.D₀.ef_preimage_toTorus X
  refine ⟨fun l hl μ ν y hμν hy hP ↦ ?_, fun l hl μ y hy hI ↦ ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast S.Φ.D₀.size_eq_N0 = y := Site.cast_surjective S.Φ.D₀.size_eq_N0 y
    have hxl : x ∈ S.ℓ.Ω l := by
      rw [hΩ] at hy
      exact S.Φ.D₀.ef_cast_mem_toTorus_iff.1 hy
    have hcX : plaqCorners x μ ν ⊆ X := (plaqIn_fineSet_cast_iff hfine).1 hP
    have hxc : x ∈ plaqCorners x μ ν := by simp [plaqCorners]
    have hd (z : Site C.size) (hz : z ∈ plaqCorners x μ ν) : dinf x z ≤ 1 := dinf_le_one_of_mem_plaqCorners hμν hxc hz
    obtain ⟨X', hX', hxX'⟩ := hcm (hcX hxc)
    obtain ⟨Y, -, -, hYn, hYi⟩ := (S.A.h𝒳 X' (mem_componentsIn.1 hX').1).exists_nearRegion hL S.A.𝔫.toBoundaryParams
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hxX'
    have hin : plaqCorners x μ ν ⊆ S.ℓ.thirdInsideSites S.ops X' 8 ∩ S.ℓ.linkSupport := fun z hz ↦ Finset.mem_inter.2 ⟨hYi (hYn (mem_siteNbhd.2 ⟨w, hw, by
      have h₁ : dinf z w ≤ dinf z x + dinf x w := dinf_triangle z x w
      have h₂ := hd z hz
      rw [dinf_comm x z] at h₂
      rw [mul_assoc] at hxw ⊢
      omega⟩)), hXs (hcX hz)⟩
    have hlow : plaqCorners x μ ν ⊆ S.ℓ.Ω (l - 1) := fun z hz ↦ S.ℓ.le_sc_iff.1 (by
      have h₁ : l ≤ S.ℓ.toDomainSeq.toDomSeq.sc x := S.ℓ.le_sc_iff.2 hxl
      have h₂ := S.ℓ.sc_le_succ_of_dinf_le hL (by omega) (x := x) (y := z) ((hd z hz).trans (by omega))
      omega)
    have h₁ := hpl hcc hthird X' hX' (l - 1) ((Nat.sub_le _ _).trans hl) μ ν x hin hlow
    rw [← hD] at h₁
    have h₂ : (C.spacing 0 / C.spacing (l - 1)) ^ 2 ≤ (B.L : ℝ) ^ 2 * (C.spacing 0 / C.spacing l) ^ 2 := by
      rcases Nat.eq_zero_or_pos l with rfl | h
      · exact le_mul_of_one_le_left (sq_nonneg _) hL₂
      · have e : C.spacing l = B.L * C.spacing (l - 1) := by
          have h₃ := C.toScales.spacing_succ (l - 1)
          rw [Nat.sub_add_cancel h] at h₃
          rw [h₃, S.hCL]
        have hs : C.spacing (l - 1) ≠ 0 := (C.spacing_pos _).ne'
        have hB : (B.L : ℝ) ≠ 0 := by linarith only [hL₀]
        rw [e, ← mul_pow]
        exact le_of_eq (by field_simp)
    have hr₀ : 0 ≤ S.Φ.ρ.reg l := hv.reg_nonneg l
    rw [plaq_cast, S.Φ.D₀.a0_toSeqDom, S.Φ.D₀.sp_toSeqDom]
    rw [coe_plaqDev] at h₁
    refine h₁.trans ?_
    have hsq : 0 ≤ (C.spacing 0 / C.spacing l) ^ 2 := sq_nonneg _
    calc S.Φ.ρ.reg (l - 1) / D * (C.spacing 0 / C.spacing (l - 1)) ^ 2 ≤ S.Φ.ρ.reg l / D * ((B.L : ℝ) ^ 2 * (C.spacing 0 / C.spacing l) ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right (hregm (Nat.sub_le _ _)) hD₀.le) h₂ (sq_nonneg _) (div_nonneg hr₀ hD₀.le)
      _ = S.Φ.ρ.reg l * ((B.L : ℝ) ^ 2 / D) * (C.spacing 0 / C.spacing l) ^ 2 := by ring
      _ ≤ S.Φ.ρ.reg l * (1 / 16) * (C.spacing 0 / C.spacing l) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_iff₀ hD₀).2 (by linarith only [hD₁, hL₂])) hr₀) hsq
      _ = S.Φ.ρ.reg l / 16 * (C.spacing 0 / C.spacing l) ^ 2 := by ring
  · obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast S.Φ.D₀.size_eq_N0 = y := Site.cast_surjective S.Φ.D₀.size_eq_N0 y
    have hxl : x ∈ S.ℓ.Ω l := by
      rw [hΩ] at hy
      exact S.Φ.D₀.ef_cast_mem_toTorus_iff.1 hy
    have hb : (μ, x) ∈ innerBondsIn X := (isInteriorBond_fineSet_cast_iff hfine).1 hI
    obtain ⟨X', hX', hxX'⟩ := hcm (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
    obtain ⟨hX, hXY⟩ := mem_componentsIn.1 hX'
    have hr₀ : 0 ≤ S.Φ.ρ.reg l := hv.reg_nonneg l
    have hα : Monotone fun j ↦ S.Φ.ρ.reg j / D := fun i j hij ↦ div_le_div_of_nonneg_right (hregm hij) hD₀.le
    have hD₂ : 1 ≤ D := by linarith only [hD₁, hL₂]
    have h := (Hcur K).norm_current_thirdLink_le (Kd := B.Kd) (hr := B.hr) (hG := B.hG) B.hKₘ (eMc := K.eMc) hMc (C := C) hL (𝔫 := S.A.𝔫) hS (n := n) (ℓ := S.ℓ) (P := S.op n) (𝒳 := S.ξ.treated) S.A.h𝒳 (Y₁ := S.D.Y₁) hY₁ (X := X') hX hXY
      (Z := S.centre) (ε := K.nb.ε) K.hε.1.le hεa hreg₁ hcen₁ (α := fun j ↦ S.Φ.ρ.reg j / D) hα (div_nonneg (hv.reg_nonneg 0) hD₀.le) (fun i hi μ ν z hz hz' ↦ by
        have h₁ := hpl hcc hthird X' hX' i hi μ ν z hz hz'
        rwa [← hD] at h₁) (i := l) hl ((div_le_self hr₀ hD₂).trans (hrc l)) (μ := μ) (x := x) hxl (by
        obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hxX'
        refine mem_siteNbhd.2 ⟨w, hw, hxw.trans ?_⟩
        rw [mul_assoc, mul_assoc]
        omega) (innerBondsIn_mono hXs hb)
    rw [S.Φ.D₀.sp_toSeqDom, S.Φ.D₀.aC_toSeqDom, current_cast]
    refine h.trans ?_
    have e : K.Kreg / 2 * (S.Φ.ρ.reg l / D) = S.Φ.ρ.reg l * (K.Kreg / (2 * D)) := by
      field_simp
    rw [e, div_eq_mul_one_div (S.Φ.ρ.reg l) 16]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith only [hD₀])).2 ?_) hr₀
    have h₁ : K.Kreg * 1 ≤ K.Kreg * (B.L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hL₂ (by linarith only [hKrK])
    rw [hD]
    linarith only [h₁, hKrK]

end CoreLean.WilsonLoop

end
