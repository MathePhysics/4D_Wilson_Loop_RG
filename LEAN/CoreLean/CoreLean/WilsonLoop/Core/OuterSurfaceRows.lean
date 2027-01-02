module

public import CoreLean.WilsonLoop.Core.OperationLayerRatio
public import CoreLean.WilsonLoop.Core.OuterOperationCharts
public import CoreLean.WilsonLoop.Core.OuterRowSizes
public import CoreLean.WilsonLoop.Core.OuterStageComparison
public import CoreLean.WilsonLoop.Core.OuterSurfaceData

/-!
# The rows next to the old region

Core, the proof of `prop:third-configuration`, "The other bonds" and case (2): next to `𝒲₂` the third configuration is a transform of a small move of the trivial configuration by `prop:third-inside`, and so is the second one in its frame. The averages on the bonds of the layers `i < h` are compared through both, for small
couplings, in the numbers of an operation.

* `forSmall_surfaceRows`: **the transformation and the rows next to `𝒲₂`**.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Label Cubes Blocks Lattices SeqDom AverageHolo OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The rows next to the old region at a point** (Core, `prop:third-configuration`, `prop:chain-excess`): the statement of `forSmall_surfaceRows` at every point whose links are close to the real centre, so at the members and at the centre. -/
theorem forSmall_surfaceRows_point [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) : ∃ ϑ D : OperationConstants G B → ℝ, (∀ K, 0 < ϑ K) ∧ (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.HasSource → V.IsClose (ϑ K) →
    ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ → ∃ gs : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ z ∈ (C.pi S.n S.ℓ.ord_le).unionSites X \ S.ℓ.chainNbhd S.ops S.ξ.treated 2, z ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) →
        SmallFieldBlocks.bc (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).toDomSeq z = z → ∃ l ∈ G.lieC, ‖l‖ ≤ β K * (2⁻¹ ^ (n - S.old) * S.Φ.ρ.ρ₀ S.old) + D K * a.ε n ∧ gs z = expU (Complex.I • l)) ∧
      ∀ i (hi : i ≤ C.k), i < S.old → ∀ b ∈ C.bondsWithin i hi ((C.pi S.n S.ℓ.ord_le).unionSites X \ S.ℓ.chainNbhd S.ops S.ξ.treated 2), b ∈ C.bondsWithin i hi (siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old))) →
        ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ β K * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) + D K * a.ε n ∧
          C.complexAverages V.config₁ i b.1 b.2 = expU (Complex.I • Y₀) * (C.complexAverages V.config₂ i).gauge (fun y ↦ gs ((C.cells i hi).centre y)) b.1 b.2 := by
  have hL28 : 28 ≤ B.L := B.hL
  have hBL : (28 : ℝ) ≤ B.L := by exact_mod_cast hL28
  have hBL₀ : (0 : ℝ) < B.L := by linarith only [hBL]
  have hN : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  -- the constants
  obtain ⟨Q, hQ⟩ := MinimiserConstants.hasRestrictionComparison (hG := B.hG) B.Kₘ B.hr
  obtain ⟨κ₀, A₁, Ce, ϱ₁, c₁, hκ₀, hA₁, hCe, hc₁, Hone⟩ := B.hKₘ.exists_isSmallMoveOfOne_thirdConfig B.moved hQ (β := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c₂, ϱ₂, hc₂, Hdef⟩ := HasSupportMovedMinimiser.exists_isCentredMinimiserDefined_thirdLink (hr := B.hr) (hG := B.hG) (Kd := B.Kd) B.moved B.hKₘ
  choose c K₀ hc hK₀ Hnear using fun K : OperationConstants G B ↦ Label.AreSmallOld.exists_near_secondConfig (G := G) B.hG B.L K.m.cg
  obtain ⟨rG, hrG, Hlog⟩ := G.exists_lieC_eq_expU_of_near
  obtain ⟨c₀, hc₀, hc₀₁, hc₀₂⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ c₁ ∧ c₀ ≤ c₂ := ⟨min c₁ c₂, lt_min hc₁ hc₂, min_le_left _ _, min_le_right _ _⟩
  have hCς (K : OperationConstants G B) : 0 ≤ K.Cς := K.hCς
  -- the sources
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (2048 * (B.L : ℝ) ^ 2 * √N) := ⟨_, rfl⟩
  have hu₀ : 0 < u := hu ▸ by positivity
  have hC₄₀ (K : OperationConstants G B) : 0 < K.m.C₄₀ + 1 := by linarith only [K.hC₄₀]
  obtain ⟨Ds, hDs, hnear⟩ := forSmall_nearSource_point B (δ := fun K ↦ u / (K.m.C₄₀ + 1)) fun K ↦ div_pos hu₀ (hC₄₀ K)
  -- the constants of the bounds
  obtain ⟨Cb, hCb⟩ : ∃ Cb : OperationConstants G B → ℝ, ∀ K, Cb K = 12 * (K.Cς + 1) := ⟨_, fun _ ↦ rfl⟩
  have hCb₀ (K : OperationConstants G B) : 0 < Cb K := by
    rw [hCb]
    linarith only [hCς K]
  obtain ⟨Cs, hCs⟩ : ∃ Cs : OperationConstants G B → ℝ, ∀ K, Cs K = A₁ * (2 * Cb K + (Ce * K.nb.ε + 2)) := ⟨_, fun _ ↦ rfl⟩
  have hCs₀ (K : OperationConstants G B) : 0 ≤ Cs K := by
    rw [hCs]
    have h₁ := (hCb₀ K).le
    have h₂ := K.hε.1.le
    positivity
  obtain ⟨Cm, hCm⟩ : ∃ Cm : OperationConstants G B → ℝ, ∀ K, Cm K = Cs K + K.m.C₄₀ * (Ds K + K.Cς) := ⟨_, fun _ ↦ rfl⟩
  have hCm₀ (K : OperationConstants G B) : 0 ≤ Cm K := by
    rw [hCm]
    exact add_nonneg (hCs₀ K) (mul_nonneg K.hC₄₀ (add_nonneg (hDs K).le (hCς K)))
  obtain ⟨Cg, hCg⟩ : ∃ Cg : OperationConstants G B → ℝ, ∀ K, Cg K = K₀ K * (Cs K + Ds K) := ⟨_, fun _ ↦ rfl⟩
  have hCsd (K : OperationConstants G B) : 0 ≤ Cs K + Ds K := add_nonneg (hCs₀ K) (hDs K).le
  have hCg₀ (K : OperationConstants G B) : 0 ≤ Cg K := by
    rw [hCg]
    exact mul_nonneg (hK₀ K) (hCsd K)
  obtain ⟨P, hP⟩ : ∃ P : OperationConstants G B → ℝ, ∀ K, P K = Cb K + Cs K + Cm K + Ds K + Cg K + K₀ K * Cm K + K.Cς + 1 := ⟨_, fun _ ↦ rfl⟩
  have hKm₀ (K : OperationConstants G B) : 0 ≤ K₀ K * Cm K := mul_nonneg (hK₀ K) (hCm₀ K)
  have hP₀ (K : OperationConstants G B) : 0 < P K := by
    rw [hP]
    linarith only [hCb₀ K, hCs₀ K, hCm₀ K, hDs K, hCg₀ K, hCς K, hKm₀ K]
  obtain ⟨μ, hμ⟩ : ∃ μ : OperationConstants G B → ℝ, ∀ K, μ K = min (min (c K) c₁) (min (1 / 640) (rG / 2)) := ⟨_, fun _ ↦ rfl⟩
  have hμ₀ (K : OperationConstants G B) : 0 < μ K := by
    rw [hμ]
    exact lt_min (lt_min (hc K) hc₁) (lt_min (by norm_num) (half_pos hrG))
  -- the numbers of the data
  have hbase : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ S.t₀ ≤ u ∧ S.τ₀ ≤ u ∧ S.aStar ≤ min c₁ 1 := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, min u (min c₁ 1), le_rfl, one_pos, lt_min hu₀ (lt_min hc₁ one_pos), fun T f c' ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
    exact (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C _ n S ht hτ ha ↦
      ⟨(S.ht₁.trans ht).trans (min_le_left _ _), hτ.trans (min_le_left _ _), ha.trans (min_le_right _ _)⟩
  -- the decay over the collar of the old region
  have hdecay : ForSmallOperations B fun {_ _ _ _ _ a C n} S ↦ Real.exp (-(κ₀ * (C.L * C.M * C.R (S.old + 1)))) ≤ a.ε n := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c' ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
    have hp : 0 < T.p₀ := by linarith only [h₁]
    have hL₁ : 1 ≤ B.L := (by norm_num : 1 ≤ 28).trans B.hL
    refine ((forSmall_collar T hp (L := B.L) (M := B.L ^ K.e) hL₁ (Nat.one_le_pow _ _ hL₁) (c := κ₀) (τ := 1) hκ₀ one_pos (ν := 0) le_rfl).and (forSmall_basic T hp (by linarith only [h₁, h₂]) h₃ one_pos 0)).mono fun a C h n S _ _ _ ↦ ?_
    have hn : n ≤ C.k := S.ℓ.ord_le
    have hlt : S.old < n := S.lt
    have hold : S.old < C.k := hlt.trans_le hn
    have hCM : C.M = B.L ^ K.e := by rw [CubeSystem.M, S.hCL, S.hCe]
    have h₄ := (h.1 S.hCL hCM S.old hold).2.2
    have hε : 0 < a.ε S.old ∧ a.ε S.old ≤ 1 := ⟨(h.2.1 S.old hold.le).2.2.1, (h.2.2.1 S.old hold.le).2.1⟩
    have hx : (1 : ℝ) ≤ ((C.L * C.M * C.R (S.old + 1) : ℕ) : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos C.L_pos (pow_pos C.L_pos _)) (pow_pos C.L_pos _))
    have h₅ := (le_mul_of_one_le_left (Real.exp_pos (-(κ₀ * ((C.L * C.M * C.R (S.old + 1) : ℕ) : ℝ)))).le hx).trans h₄
    rw [one_mul, Nat.cast_mul, Nat.cast_mul] at h₅
    refine h₅.trans (le_trans ?_ (h.2.2.2.1 S.old n hlt.le hn))
    rw [pow_two]
    exact mul_le_of_le_one_right hε.1.le hε.2
  refine ⟨fun K ↦ K.nb.ε, P, fun K ↦ K.hε.1, hP₀, ?_⟩
  refine ((((forSmall_constants B (max ϱ₁ ϱ₂) hc₀).and (forSmall_sizes B (δ := fun K ↦ μ K / (2 * P K)) fun K ↦ div_pos (hμ₀ K) (mul_pos two_pos (hP₀ K)))).and ((forSmall_threshold_pos B).and hbase)).and ((hnear.and hdecay).and
    (forSmall_layerRatio B (τ := fun K ↦ β K / P K) fun K ↦ div_pos (hβ K) (hP₀ K)))).mono ?_
  intro K T f c' ϖ' a C n S ⟨⟨⟨⟨hMc, hϱ, hεc₀⟩, _, hεn, hρn⟩, hε₀, htu, hτu, haS⟩, ⟨hsrc, hexp⟩, Hlay⟩ L V hpt hV hcl X hX hXY
  have hρ₀ : ∀ i, 0 ≤ S.Φ.ρ.ρ₀ i := S.hΦ.valid.ρ₀_nonneg
  have hltn : S.old < n := S.lt
  have hnk : n ≤ C.k := S.ℓ.ord_le
  have hCL : C.L = B.L := S.hCL
  have hP₁ := hP₀ K
  have hCςK := hCς K
  -- the numbers `r₀ = ε_n + (a_h/a_n)ρ₀(n)` and `r₁ = ε_n + ρ₀(n)`
  have hrat (i : ℕ) (hi : i ≤ n) : 0 ≤ C.spacing i / C.spacing n ∧ C.spacing i / C.spacing n ≤ 1 :=
    ⟨div_nonneg (C.spacing_pos i).le (C.spacing_pos n).le, (div_le_one (C.spacing_pos n)).2 (C.toScales.spacing_monotone hi)⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, w₀ = C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hw₀₀ : 0 ≤ w₀ := hw₀ ▸ mul_nonneg (hrat S.old hltn.le).1 (hρ₀ n)
  have hw₀₁ : w₀ ≤ S.Φ.ρ.ρ₀ n := hw₀ ▸ mul_le_of_le_one_left (hρ₀ n) (hrat S.old hltn.le).2
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = a.ε n + w₀ := ⟨_, rfl⟩
  have hr₀₀ : 0 < r₀ := by linarith only [hr₀, hε₀, hw₀₀]
  have hr₁ : a.ε n + S.Φ.ρ.ρ₀ n ≤ μ K / P K := by
    have h₁ := (hρn n le_rfl).1.2
    have h₂ : μ K / (2 * P K) + μ K / (2 * P K) = μ K / P K := by
      field_simp
      ring
    linarith only [h₁, h₂, hεn]
  have hsmall {x : ℝ} (hx : 0 ≤ x) (hxP : x ≤ P K) : x * (a.ε n + S.Φ.ρ.ρ₀ n) ≤ μ K := by
    refine (mul_le_mul_of_nonneg_right hxP (add_nonneg hε₀.le (hρ₀ n))).trans ?_
    have h := mul_le_mul_of_nonneg_left hr₁ hP₁.le
    rwa [mul_div_cancel₀ _ hP₁.ne'] at h
  have hsmall₀ {x : ℝ} (hx : 0 ≤ x) (hxP : x ≤ P K) : x * r₀ ≤ μ K :=
    (mul_le_mul_of_nonneg_left (by linarith only [hr₀, hw₀₁]) hx).trans (hsmall hx hxP)
  have hμc : μ K ≤ c K := (hμ K).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hμc₁ : μ K ≤ c₁ := (hμ K).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hμs : μ K ≤ 1 / 640 := (hμ K).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hμG : μ K ≤ rG / 2 := (hμ K).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hP₂ := hP K
  have k₁ := (hCb₀ K).le
  have k₂ := hCs₀ K
  have k₃ := hCm₀ K
  have k₄ := (hDs K).le
  have k₅ := hCg₀ K
  have k₆ := hKm₀ K
  -- the numbers of the point
  have O := hpt.output
  have I := hpt.input
  have hfrm := hpt.frame
  obtain ⟨m₃, m₂, h₃, h₃₀, h₂₀, h₂, hle⟩ := I.exists_le
  have hς₀ : 0 ≤ S.ς := by linarith only [h₃₀, h₂₀, hle, S.ht₀, I.base_nonneg]
  have hςρ : S.ς ≤ K.Cς * S.Φ.ρ.ρ₀ n := S.hς
  have hςi (i : ℕ) (hi : i ≤ n) : S.ς * (C.spacing i / C.spacing n) ≤ K.Cς * (C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n) := by
    have h := mul_le_mul_of_nonneg_right hςρ (hrat i hi).1
    linarith only [h]
  have hdn : 0 ≤ K.Cς * a.ε n := mul_nonneg hCςK hε₀.le
  have hςi₀ (i : ℕ) (hi : i ≤ n) : 0 ≤ S.ς * (C.spacing i / C.spacing n) := mul_nonneg hς₀ (hrat i hi).1
  have hςs (i : ℕ) (hi : i ≤ n) : S.ς * (C.spacing i / C.spacing n) + K.Cς * a.ε n ≤ μ K := by
    have h₁ := mul_le_of_le_one_right hς₀ (hrat i hi).2
    have h₂ := hsmall (x := K.Cς) hCςK (by linarith only [hP₂, k₁, k₂, k₃, k₄, k₅, k₆])
    linarith only [h₁, h₂, hςρ]
  -- the settings
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have h𝔱 : S.A.𝔫.UsesMeanTransports := by
    rw [S.h𝔫]
    exact S.hmean
  have he : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.one_le_eMc
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, -, -, hD₂c, -, -⟩ := hg.outerStageDomains (D := S.D) hpst
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by
    rw [hD₁]
    exact ⟨he₁, hgr⟩
  have hXs : (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ := hXY.trans (hD₁.le.trans hD₁₂)
  have hXY₂ : X ⊆ S.D.Y₂ := (C.pi S.n S.ℓ.ord_le).unionSites_subset_unionSites.1 hXs
  obtain ⟨-, -, -, -, -, hreg₁, hcen₁⟩ := (S.hcentre S.D S.hD).1
  have hcomp := hpt.component X hX hXs
  rw [K.hKd] at hcomp hcen₁
  have hXs' := S.A.h𝒳 X hX
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ComplexData N C.toScales, V₀ = S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages V.args.config n) := ⟨_, rfl⟩
  -- the reference field and the field of the box
  have hrefm (i : ℕ) (hi : i ≤ C.k) (hin : i < n) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ hXs'.boxBonds S.A.hL i hi) : G.IsMoveOn {b} 1 (S.ς * (C.spacing i / C.spacing n)) (V₀ i) := by
    rw [hV₀]
    exact hcomp.reference_move i hi hin b hb
  have hboxl (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ hXs'.boxBonds S.A.hL i hi) : ((S.v Complex.I).f X).box i b ∈ G.lieC ∧ ‖((S.v Complex.I).f X).box i b‖ ≤ K.Cς * a.ε n :=
    ⟨G.lie_subset_lieC (hcomp.box_le i hi b hb).1, (hcomp.box_le i hi b hb).2⟩
  -- the data of the component
  obtain ⟨Wd, hWd⟩ : ∃ Wd : ComplexData N C.toScales, Wd = hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) V₀ ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex := ⟨_, rfl⟩
  obtain ⟨Af, hAf⟩ : ∃ Af : StageForms N C n S.ops, Af = ((S.v Complex.I).f X).starForms S.ℓ X := ⟨_, rfl⟩
  have hlab : V.args.labelData X = hXs'.pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) Wd Af 0 := by
    rw [hWd, hV₀, hAf]
    exact hpt.labelData X hX hXs
  have hlabc : S.centre.labelData X = hXs'.realLabelData S.A.hL S.A.𝔫 (S.A.centre.label X).data (S.A.centre.label X).coord 0 := hcomp.labelData_eq
  have hhalf : S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField := by
    have h := S.A.h𝒳.isBoxHalfRegular_chainOf (𝒵 := S.A.centre) hX (f := (S.v Complex.I).f) hcomp.halfRegular
    exact h
  -- the bound `b₀` of the data near the old region
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = Cb K * r₀ := ⟨_, rfl⟩
  have hb₀₀ : 0 ≤ b₀ := hb₀ ▸ mul_nonneg k₁ hr₀₀.le
  have hb₀μ : b₀ ≤ μ K := hb₀ ▸ hsmall₀ k₁ (by linarith only [hP₂, k₁, k₂, k₃, k₄, k₅, k₆, hCςK])
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = S.ς * (C.spacing S.old / C.spacing n) + K.Cς * a.ε n := ⟨_, rfl⟩
  have hd₀ : 0 ≤ d := hd ▸ add_nonneg (hςi₀ S.old hltn.le) hdn
  have hdμ : d ≤ μ K := hd ▸ hςs S.old hltn.le
  have hdb : 12 * d ≤ b₀ := by
    have h₁ : S.ς * (C.spacing S.old / C.spacing n) ≤ K.Cς * w₀ := by
      rw [hw₀]
      exact hςi S.old hltn.le
    have e : b₀ = 12 * (K.Cς * w₀ + K.Cς * a.ε n + r₀) := by
      rw [hb₀, hCb, hr₀]
      ring
    linarith only [h₁, e, hd, hr₀₀]
  have hmv : ∀ (hh : (S.op n).oldOrder n ≤ C.k), ∀ b ∈ hXs'.boxBonds S.A.hL ((S.op n).oldOrder n) hh, b ∈ (hXs'.stageLocalSeq S.A.hL S.A.𝔫 (S.op n).depth).layerBonds ((S.op n).oldOrder n) hh → b ∈ C.bondsWithin ((S.op n).oldOrder n) hh (S.ℓ.oldNbhd X ((S.op n).oldOrder n) 3) →
      G.IsMoveOn {b} ((S.A.centre.label X).data.toComplex ((S.op n).oldOrder n)) b₀ (Wd ((S.op n).oldOrder n)) := fun hh b hB _ _ ↦ by
    have hBd := hXs'.boxBonds_subset_stageDataBonds S.A.hL S.A.𝔫 _ hh hB
    have h₁ : G.IsMoveOn {b} (1 : Config N (C.cellNum ((S.op n).oldOrder n))) (4 * d) ((S.A.centre.label X).data.toComplex ((S.op n).oldOrder n)) := by
      have h₂ := hcomp.centre_le _ hh hltn b hB
      obtain ⟨l, hl, hln, hle⟩ := Hlog (u := (S.A.centre.label X).data.toComplex ((S.op n).oldOrder n) b.1 b.2) (ϑ := 2 * d) (by linarith only [hd₀]) (by linarith only [hdμ, hμG])
        ((le_sup_right : G.carrier ≤ G.complexified ⊔ G.carrier) (by rw [Data.toComplex_apply]; exact SetLike.coe_mem _)) (by rw [Data.toComplex_apply, hd]; exact h₂)
      intro b' hb'
      rw [mem_singleton.1 hb']
      exact ⟨l, hl, hln.trans (by linarith only), by rw [hle]; exact (mul_one _).symm⟩
    have h₃ : G.IsMoveOn {b} (1 : Config N (C.cellNum ((S.op n).oldOrder n))) (4 * d) (Wd ((S.op n).oldOrder n)) := by
      have h₄ : G.IsMoveOn {b} (V₀ ((S.op n).oldOrder n)) (K.Cς * a.ε n) (Wd ((S.op n).oldOrder n)) := fun b' hb' ↦ by
        rw [mem_singleton.1 hb']
        refine ⟨((S.v Complex.I).f X).box ((S.op n).oldOrder n) b, (hboxl _ hh b hB).1, (hboxl _ hh b hB).2, ?_⟩
        rw [hWd, Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hh hBd, ComplexData.piecewise_apply_of_mem hh hB]
      exact ((hrefm _ hh hltn b hB).trans B.hG h₄ (by linarith only [hd, hdμ, hμs])).mono subset_rfl (by linarith only [hd, hd₀])
    exact (h₃.of_common B.hG h₁ (by linarith only [hdμ, hμs])).mono subset_rfl (by linarith only [hdb, hd₀])
  have hrows : ∀ c, (S.ℓ.labelSeqOn S.A.𝔫.toBoundaryParams S.D.Y₁).lbondCentre c ∈ S.ℓ.thirdInsideSites S.ops X 16 →
      ‖(S.ℓ.labelSeqOn S.A.𝔫.toBoundaryParams S.D.Y₁).centredRows (S.D.Y₁ ∩ S.ℓ.linkSupport) (S.ℓ.thirdLink S.ops S.ξ.treated S.A.𝔫.toBoundaryParams S.D.Y₁ S.centre)
        (S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated V.args S.D.Y₁) V.args.form₁ V.config₂) c‖ ≤ b₀ := fun c hc ↦
    S.A.h𝒳.norm_centredRows_inside S.A.hL S.A.𝔫 hX hXY hlab hlabc hb₀₀ (by linarith only [hb₀μ, hμs, Real.log_two_gt_d9]) hmv (S.D.Y₁ ∩ S.ℓ.linkSupport) V.args.form₁ V.config₂ c hc
  have hdat : ∀ (hh : (S.op n).oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum ((S.op n).oldOrder n))), C.bondCells hh b ⊆ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 3 \ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 1 →
      ‖(((S.ℓ.thirdLink S.ops S.ξ.treated S.A.𝔫.toBoundaryParams S.D.Y₁ S.centre).data ((S.op n).oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b₀ := fun hh b hb ↦ by
    obtain ⟨hbℓ, hb₃, hb₁⟩ := hXs'.mem_layerBonds_inside S.A.hL S.A.𝔫 hb
    rw [S.A.h𝒳.thirdLink_data_inside S.A.hL S.A.𝔫 hX hXY hlabc hbℓ hb₃ hb₁]
    have h₁ := hcomp.centre_le _ hh hltn b (hXs'.inside_cases S.A.hL S.A.𝔫 hbℓ hb₃ hb₁).2.2.1
    refine h₁.trans ?_
    have h₂ : 2 * (S.ς * (C.spacing ((S.op n).oldOrder n) / C.spacing n) + K.Cς * a.ε n) = 2 * d := by rw [hd]
    linarith only [h₂, hdb, hd₀]
  -- the third configuration is defined
  have hch' := hcl.third
  have hdef := Hdef hMc ((le_max_right _ _).trans hϱ) S.A.hL hS S.A.h𝒳 hY₁ K.hε.1.le (hεc₀.trans hc₀₂) hreg₁ hcen₁ hch'
  -- the frame next to `𝒲₂`
  obtain ⟨θ', hθ'⟩ := Label.AreSmallOld.exists_isSiteCutoff_chainNbhd (ℓ := S.ℓ) (P := S.op n) (𝒳 := S.ξ.treated) S.A.hL he
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Ds K * r₀ := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := hq ▸ mul_nonneg k₄ hr₀₀.le
  have hw₀q : Ds K * w₀ ≤ q := by
    rw [hq, hr₀]
    exact mul_le_mul_of_nonneg_left (by linarith only [hε₀]) k₄
  have hnearq (x : Site C.size) (hx : x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) : S.setting₂.linkSource K.ν.rate K.ν.βd S.realField V.𝒜 V.E x ≤ q := by
    exact ((hsrc V hV x).2 hx).trans (hw₀ ▸ hw₀q)
  have hfr := hfrm.frame θ' hθ' (u / (K.m.C₄₀ + 1)) q (by
    have h₁ : K.m.C₄₀ * (u / (K.m.C₄₀ + 1)) ≤ u := by
      rw [← mul_div_assoc, div_le_iff₀ (hC₄₀ K)]
      linarith only [hu₀]
    have h₂ : 0 < 512 * (C.L : ℝ) ^ 2 * √N := by
      have : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
      positivity
    refine (mul_le_mul_of_nonneg_left (show S.t₀ + S.τ₀ + K.m.C₄₀ * (u / (K.m.C₄₀ + 1)) ≤ 3 * u by linarith only [h₁, htu, hτu]) h₂.le).trans ?_
    rw [hu, hCL]
    have h₃ : 512 * (B.L : ℝ) ^ 2 * √N * (3 * (1 / (2048 * (B.L : ℝ) ^ 2 * √N))) = 3 / 4 := by
      field_simp
      norm_num
    rw [h₃]
    norm_num) (fun x _ ↦ (hsrc V hV x).1) (fun x _ hx ↦ hnearq x hx)
  -- the sizes next to `𝒲₂`
  have haSc : (S.op n).aStar ≤ c₁ := (S.hop.aStar_eq n).trans_le (haS.trans (min_le_left _ _))
  have haS₁ : (S.op n).aStar ≤ 1 := (S.hop.aStar_eq n).trans_le (haS.trans (min_le_right _ _))
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = A₁ * (b₀ + b₀ + Real.exp (-(κ₀ * (C.L * C.M * C.R ((S.op n).oldOrder n + 1)))) * (Ce * K.nb.ε + b₀ + (S.op n).aStar)) := ⟨_, rfl⟩
  have hCeε : 0 ≤ Ce * K.nb.ε := mul_nonneg hCe K.hε.1.le
  have hsC : s ≤ Cs K * r₀ := by
    have h₁ : Real.exp (-(κ₀ * (C.L * C.M * C.R ((S.op n).oldOrder n + 1)))) * (Ce * K.nb.ε + b₀ + (S.op n).aStar) ≤ r₀ * (Ce * K.nb.ε + 2) :=
      mul_le_mul (hexp.trans (by linarith only [hr₀, hw₀₀])) (by linarith only [hb₀μ, hμs, haS₁]) (add_nonneg (add_nonneg hCeε hb₀₀) (S.op n).aStar_pos.le) hr₀₀.le
    rw [hs, hCs]
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add_right h₁ (b₀ + b₀)) hA₁
    refine h₂.trans (le_of_eq ?_)
    rw [hb₀]
    ring
  have hs₀ : 0 ≤ s := by
    rw [hs]
    have h := (S.op n).aStar_pos.le
    positivity
  have hsq : s + q ≤ (Cs K + Ds K) * r₀ := by
    rw [add_mul, hq]
    linarith only [hsC]
  have hKsq : K₀ K * (s + q) ≤ Cg K * r₀ := by
    rw [hCg, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq (hK₀ K)
  have hsm : s ≤ Cm K * r₀ := hsC.trans (mul_le_mul_of_nonneg_right (by rw [hCm]; exact le_add_of_nonneg_right (mul_nonneg K.hC₄₀ (add_nonneg k₄ hCςK))) hr₀₀.le)
  have hfm : K.m.C₄₀ * (q + S.ς * (C.spacing ((S.op n).oldOrder n) / C.spacing n)) ≤ Cm K * r₀ := by
    have h₁ : S.ς * (C.spacing S.old / C.spacing n) ≤ K.Cς * r₀ := (hςi S.old hltn.le).trans (mul_le_mul_of_nonneg_left (by linarith only [hw₀, hr₀, hε₀]) hCςK)
    have h₂ : q + S.ς * (C.spacing S.old / C.spacing n) ≤ (Ds K + K.Cς) * r₀ := by
      rw [add_mul, hq]
      linarith only [h₁]
    rw [hCm, add_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₂ K.hC₄₀).trans (le_add_of_nonneg_left (mul_nonneg k₂ hr₀₀.le))
  have hsrcq : ∀ x ∈ S.setting₂.Y, SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) →
      S.setting₂.weightedUnitNorm K.ν.rate S.realField (V.𝒜) x + S.setting₂.dataNorm K.ν.rate (V.E) x ≤ q := fun x _ hbx ↦ by
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hbx
    have h₁ := (S.A.h𝒳.sc_chainOldSeq_le_of_mem_siteNbhd S.A.hL S.A.𝔫.eMc_add_two_le (siteNbhd_mono subset_rfl (by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)) hbx)).2
    have h₂ : S.setting₂.D'.toDomSeq.sc x ≤ S.old := by
      rw [← SmallFieldBlocks.sc_bc S.setting₂.D'.toDomSeq x]
      refine le_trans ((S.setting₂.D.toDomSeq.mem_iff _ _).1 (S.setting₂.Ω_subset _ (S.setting₂.D'.toDomSeq.mem_sc _))) h₁
    have h₃ : dinf x (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) ≤ C.L ^ S.old := (SmallFieldBlocks.dinf_bc_lt S.setting₂.D'.toDomSeq x).le.trans (Nat.pow_le_pow_right C.L_pos h₂)
    refine (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource (β := K.ν.βd) K.hν.2.2.1).trans (hnearq x (mem_siteNbhd.2 ⟨w, hw, ?_⟩))
    have h₄ := dinf_triangle x (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) w
    have h₅ : 1 * C.L ^ S.old ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ C.L_pos)
    rw [mul_assoc]
    omega
  have hsC' : s ≤ μ K ∧ s + q ≤ μ K := by
    have h₁ := hsmall₀ (x := Cs K + Ds K) (add_nonneg k₂ k₄) (by linarith only [hP₂, k₁, k₃, k₅, k₆, hCςK])
    exact ⟨by linarith only [hsq, h₁, hq₀], hsq.trans h₁⟩
  have hmc : Cm K * r₀ ≤ c K := (hsmall₀ k₃ (by linarith only [hP₂, k₁, k₂, k₄, k₅, k₆, hCςK])).trans hμc
  have hgeq : ∀ x, V.k₂ x = V.h (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * V.υ (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * (V.g₂ x)⁻¹ := fun x ↦ congrFun hpt.gauge_eq x
  -- the third configuration and the averages next to `𝒲₂`
  obtain ⟨T₁, κ₁, hsurf⟩ := Hone hMc ((le_max_left _ _).trans hϱ) S.A.hL hS h𝔱 S.A.h𝒳 hY₁ hX hXY (Z := S.centre) (ε := K.nb.ε) K.hε.1.le (hεc₀.trans hc₀₁) hreg₁ hcen₁ haSc hhalf (ϖ := b₀) hb₀₀ (hb₀μ.trans hμc₁) hdat (A' := V.args) (Y₂ := S.Y₂) (Y₃ := S.Y₃) hdef (b₀ := b₀) hb₀₀ (hb₀μ.trans hμc₁) hrows
    (T := ((C.pi S.n S.ℓ.ord_le).unionSites X ∩ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) \ S.ℓ.chainNbhd S.ops S.ξ.treated 2) fun x hx ↦ by
      obtain ⟨hx₁, hxO⟩ := mem_sdiff.1 hx
      obtain ⟨hxX, hxn⟩ := mem_inter.1 hx₁
      have hxO' : x ∉ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 2 := fun h ↦ hxO (mem_chainNbhd.2 ⟨X, hX, h⟩)
      exact hXs'.siteNbhd_subset_thirdSurfaceSites S.A.hL S.A.𝔫.eMc_add_two_le hxO' (S.A.h𝒳.mem_siteNbhd_oldNbhd S.A.hL S.A.𝔫.eMc_add_two_le hX hxX hxn)
  rw [← hs] at hsurf
  obtain ⟨S₁, S₂⟩ := Hnear K hCL hX hXY₂ hD₂c (Y := S.D.Y₃) O.secondConfig I.config_eq hfr O.chainLink O.collarFlow hfrm.gauge_mem hfrm.gauge_eq hgeq hsurf (m := Cm K * r₀) (q := q) hsm hfm (mul_nonneg k₃ hr₀₀.le) hmc hq₀ (hsC'.2.trans hμc) hsrcq
  -- the bounds
  have hray (i : ℕ) (hi : i ≤ S.old) {x : ℝ} (hx : 0 ≤ x) (hxP : x ≤ P K) : x * (a.ε n + C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n) ≤ β K * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) + P K * a.ε n := by
    have hb : S.old < S.ops.baseOrder C n := hXs'.isActive.oldOrder_lt_baseOrder
    have h₁ := Hlay ⟨X, hX⟩ i (hi.trans hb.le)
    have h₂ : 0 ≤ C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n := mul_nonneg (hrat i (hi.trans hltn.le)).1 (hρ₀ n)
    have h₃ := (mul_le_mul_of_nonneg_right hxP h₂).trans (mul_le_mul_of_nonneg_left h₁ hP₁.le)
    have e : P K * (β K / P K * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i)) = β K * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hP₁.ne']
    rw [e] at h₃
    have h₄ := mul_le_mul_of_nonneg_right hxP hε₀.le
    rw [mul_add]
    linarith only [h₃, h₄]
  obtain ⟨gs, hgs⟩ : ∃ gs : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, gs = fun w ↦ κ₁ w * (V.k₂ w * (S.ℓ.secondFrameGauge (S.op S.n) S.ξ.treated S.D.Y₂ L.v₀ w)⁻¹)⁻¹ := ⟨_, rfl⟩
  have S₁' : ∀ w ∈ (C.pi S.n S.ℓ.ord_le).unionSites X \ S.ℓ.chainNbhd S.ops S.ξ.treated 2, w ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) →
      SmallFieldBlocks.bc (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).toDomSeq w = w → ∃ l ∈ G.lieC, ‖l‖ ≤ K₀ K * (s + q) ∧ gs w = expU (Complex.I • l) := by
    intro w hw hwn hbc
    obtain ⟨l, hl, hln, hle⟩ := S₁ w hw hwn hbc
    exact ⟨l, hl, hln, (congrFun hgs w).trans hle⟩
  have S₂' : ∀ i (hi : i ≤ C.k), i < S.old → ∀ b ∈ C.bondsWithin i hi ((C.pi S.n S.ℓ.ord_le).unionSites X \ S.ℓ.chainNbhd S.ops S.ξ.treated 2), b ∈ C.bondsWithin i hi (siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old))) →
      ∃ l ∈ G.lieC, ‖l‖ ≤ K₀ K * (C.spacing i / C.spacing S.old * (Cm K * r₀)) ∧
        C.complexAverages V.config₁ i b.1 b.2 = expU (Complex.I • l) * (C.complexAverages V.config₂ i).gauge (fun y ↦ gs ((C.cells i hi).centre y)) b.1 b.2 := by
    intro i hi hih b hb hbn
    obtain ⟨l, hl, hln, hle⟩ := S₂ i hi hih b hb hbn
    refine ⟨l, hl, hln, ?_⟩
    rw [hgs]
    exact hle
  clear S₁ S₂
  refine ⟨gs, fun w hw hwn hbc ↦ ?_, fun i hi hih b hb hbn ↦ ?_⟩
  · obtain ⟨l, hl, hln, hle⟩ := S₁' w hw hwn hbc
    refine ⟨l, hl, hln.trans (hKsq.trans ?_), hle⟩
    rw [hr₀, hw₀]
    exact hray S.old le_rfl k₅ (by linarith only [hP₂, k₁, k₂, k₃, k₄, k₆, hCςK])
  · obtain ⟨l, hl, hln, hle⟩ := S₂' i hi hih b hb hbn
    refine ⟨l, hl, hln.trans ?_, hle⟩
    refine le_trans ?_ (hray i hih.le k₆ (by linarith only [hP₂, k₁, k₂, k₃, k₄, k₅, hCςK]))
    have hah : 0 < C.spacing S.old := C.spacing_pos _
    have han : 0 < C.spacing n := C.spacing_pos _
    have hq₁ : C.spacing i / C.spacing S.old ≤ 1 := (div_le_one hah).2 (C.toScales.spacing_monotone hih.le)
    have hq₂ : 0 ≤ C.spacing i / C.spacing S.old := div_nonneg (C.spacing_pos i).le hah.le
    have e : C.spacing i / C.spacing S.old * w₀ = C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n := by
      rw [hw₀, ← mul_assoc, div_mul_div_cancel₀ hah.ne']
    have h₁ : C.spacing i / C.spacing S.old * r₀ ≤ a.ε n + C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n := by
      rw [hr₀, mul_add, e]
      linarith only [mul_le_of_le_one_left hε₀.le hq₁]
    have h₂ := mul_le_mul_of_nonneg_left h₁ k₆
    refine le_trans (le_of_eq ?_) h₂
    ring

/-- **The rows next to the old region** (Core, `prop:third-configuration`, "The other bonds"): in a component `X` of an operation there is a transformation `g_s`, which is within `β2^{-(n-h)}ρ_{0,h} + Dε_n` of `1` at the points of the determining set of the second link outside `𝒲₂` within `5M_ca_h` of it, such that on the bonds
of the layers `i < h` there the averages of the third configuration are those of the second one in the gauge `g_s`, up to rows of the size `β2^{-(n-i)}ρ_{0,i} + Dε_n`. -/
theorem forSmall_surfaceRows [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.ThirdLink →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ → ∃ gs : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ z ∈ (C.pi S.n S.ℓ.ord_le).unionSites X \ S.ℓ.chainNbhd S.ops S.ξ.treated 2, z ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) →
        SmallFieldBlocks.bc (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).toDomSeq z = z → ∃ l ∈ G.lieC, ‖l‖ ≤ β K * (2⁻¹ ^ (n - S.old) * S.Φ.ρ.ρ₀ S.old) + D K * a.ε n ∧ gs z = expU (Complex.I • l)) ∧
      ∀ i (hi : i ≤ C.k), i < S.old → ∀ b ∈ C.bondsWithin i hi ((C.pi S.n S.ℓ.ord_le).unionSites X \ S.ℓ.chainNbhd S.ops S.ξ.treated 2), b ∈ C.bondsWithin i hi (siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old))) →
        ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ β K * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) + D K * a.ε n ∧
          C.complexAverages (S.config₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y₀) * (C.complexAverages (S.config₂ (y * Complex.I)) i).gauge (fun y ↦ gs ((C.cells i hi).centre y)) b.1 b.2 := by
  obtain ⟨ϑ, D, hϑ, hD, H⟩ := forSmall_surfaceRows_point B hβ
  refine ⟨D, hD, ((H.and (forSmall_hasSource B)).and (forSmall_isClose_member B hϑ)).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨⟨H, hS⟩, hC⟩ L y hy
  exact H L.toSecondLink (L.toSecondLink.member (y * Complex.I)) (L.toSecondLink.isPoint_member hy) ((hS L.toSecondLink).1 y hy) (hC L y hy)

end CoreLean.WilsonLoop

end
