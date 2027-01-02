module

public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.OperationPointCharts
public import CoreLean.WilsonLoop.Core.OuterNearSource
public import CoreLean.WilsonLoop.Core.OuterStageAverages
public import CoreLean.WilsonLoop.Core.OuterStageWeight
public import CoreLean.WilsonLoop.Core.StageOuterComparison

/-!
# The last stage of a component against the second configuration for an operation

Core, the proof of `prop:third-configuration`: in a component the configuration of the last stage is a small move of the second configuration, for small couplings.

* `Label.IsSmallOld.mem_boxBonds_of_centre_mem`: the bonds which start in `W_h^{∼3}`.
* `forSmall_stageComparison`: **the comparison**, with the transformation next to `𝒲₂` and the weight of the move.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Blocks Lattices SeqDom AverageHolo OperationFamily

/-- **The bonds of the last stage which start in `W_h^{∼3}`** (Core, `def:label-data`(i)): with no end in `W_h^{∼1}` they are bonds of the box, on which the data of the last stage are given, and their layer is at most `h + 1`. -/
theorem Label.IsSmallOld.mem_boxBonds_of_centre_mem {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (he : 1 ≤ 𝔫.toBoundaryParams.eMc)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (hb₃ : (C.cells i hi).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 3) (hb₁ : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    b ∈ hX.boxBonds hL i hi ∧ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi ∧ i ≤ P.oldOrder n + 1 ∧ P.oldOrder n + 1 < n := by
  have hbox : (C.cells i hi).centre b.2 ∈ ℓ.treatedBox P.toOperationParams X := hX.oldNbhd_oldOrder_three_subset_treatedBox hb₃
  have hends := not_or.1 fun h ↦ hb₁ (Scales.mem_bondsMeeting.2 h)
  have hB : b ∈ hX.boxBonds hL i hi := hX.mem_boxBonds_of_layerBonds hL 𝔫 hb (Or.inl hbox) (by rw [hX.boxQ_oldOrder]; exact hends.1) (by rw [hX.boxQ_oldOrder]; exact hends.2)
  have hbase := hX.isActive.oldOrder_lt_baseOrder
  have hbase' := hX.isActive.baseOrder_add_one_lt
  have hin : i ≤ n := (hX.mem_boxBonds_cases hL hB).2.1
  have hle : i ≤ P.oldOrder n + 1 := by
    by_contra h
    have hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc := Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by omega) C.L)
    have h₁ : (C.cells i hi).centre b.2 ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω (i - 1) :=
      (hX.stageLocalSeq hL 𝔫 P.depth).bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi (Scales.mem_bondsMeeting.2 ((hX.stageLocalSeq hL 𝔫 P.depth).mem_layerBonds.1 hb).1) (C.centre_mem_bondCells_left hi b)
    have h₂ : (C.cells i hi).centre b.2 ∈ ℓ.reducedΩ P.toOperationParams X (P.oldOrder n + 1) :=
      hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 _ ((hX.stageLocalSeq hL 𝔫 P.depth).Ω_anti (by omega : P.oldOrder n + 1 ≤ i - 1) h₁)
    refine (Label.mem_reducedΩ_iff_of_mem_unionSites (ℓ := ℓ) (P := P.toOperationParams) (X := X) (Nat.lt_succ_self _) (hX.treatedBox_subset_unionSites hbox)).1 h₂ ?_
    rw [reducedRegion_of_le_baseOrder (Nat.lt_succ_self _) hbase, Nat.succ_sub_one]
    · exact hb₃
    · omega
  exact ⟨hB, mem_inter.2 ⟨hb, hX.bondsMeeting_treatedBox_subset_bondsWithin hi hin (Scales.mem_bondsMeeting.2 (Or.inl hbox))⟩, hle, by omega⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The last stage of a component against the second configuration, at a point of an operation** (Core, `prop:third-configuration`, `prop:chain-excess`): the comparison of `forSmall_stageComparison` at every point whose second link is close to the real centre, so at the members and at the centre. -/
theorem forSmall_stageComparison_point [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) : ∃ ϑ D : OperationConstants G B → ℝ, (∀ K, 0 < ϑ K) ∧ (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.HasSource → V.IsCloseSecond (ϑ K) →
    ∀ X (hX : X ∈ S.ξ.treated), (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ X₀ ⊆ X, (∀ z ∈ S.ℓ.treatedBox S.ops X, ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, 3 * (C.M * C.R S.n * C.L ^ S.n) ≤ dinf z w) → (∀ x ∈ (C.pi S.n S.ℓ.ord_le).unionSites X₀, ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ S.n < dinf w x) → ∃ (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (κ : Site C.size → ℝ) (𝔡 : Form1 N C.size) (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ D K * (a.ε n + C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n) ∧ g x = expU (Complex.I • l)) ∧ (∀ x ∉ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)), g x = 1) ∧
      (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀)).IsSmoothLayerMove G ((C.pi S.n S.ℓ.ord_le).unionSites X₀ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport))
        ((V.config₂).gauge ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀)).cellGauge g)) κ 𝔡 k
        ((S.A.h𝒳 X hX).pairLabelConfig S.A.hL S.A.𝔫 (S.A.centre.label X) ((S.A.h𝒳 X hX).lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n)
          (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages V.args.config n)) ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex) (((S.v Complex.I).f X).starForms S.ℓ X) S.ops.depth) ∧
      ∀ x, (∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, C.M * C.R n * C.L ^ n < dinf x w) → 0 ≤ κ x ∧ κ x ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) ∧
        (x ∉ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) → (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x = (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀)).spacingAt x) ∧
        S.ℓ.toDomainSeq.spacingAt x ≤ (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x ∧
          S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * κ x ≤
            β K * (2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)) + D K * a.ε n := by
  have hL28 : 28 ≤ B.L := B.hL
  have hBL : (28 : ℝ) ≤ B.L := by exact_mod_cast hL28
  have hBL₀ : (0 : ℝ) < B.L := by linarith only [hBL]
  have hN : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  -- the constants of the comparison
  obtain ⟨Q, hQ⟩ := MinimiserConstants.hasRestrictionComparison (hG := B.hG) B.Kₘ B.hr
  obtain ⟨δ, C₀, A, κ₀, A₁, Ce, c₀, ϱ, hδ, hC₀, hA, hκ₀, hA₁, hCe, hc₀, Hcmp⟩ := B.hKₘ.exists_stageConfig_outer B.moved hQ
  choose K₀ c hK₀ hc Hcmp using fun K : OperationConstants G B ↦ Hcmp K.m.cg
  obtain ⟨rG, hrG, Hlog⟩ := G.exists_lieC_eq_expU_of_near
  have hA₀ : 0 < A := one_pos.trans_le hA
  have hCς (K : OperationConstants G B) : 0 ≤ K.Cς := K.hCς
  -- the bound of the moves of the data
  obtain ⟨η, hη⟩ : ∃ η : OperationConstants G B → ℝ, ∀ K, η K = min (c K) K.nb.ε / (2 * A) := ⟨_, fun _ ↦ rfl⟩
  have hmin₀ (K : OperationConstants G B) : 0 < min (c K) K.nb.ε := lt_min (hc K) K.hε.1
  have hη₀ (K : OperationConstants G B) : 0 < η K := by
    rw [hη]
    exact div_pos (hmin₀ K) (mul_pos two_pos hA₀)
  have hAη (K : OperationConstants G B) : A * (η K + η K) = min (c K) K.nb.ε := by
    rw [hη]
    field_simp
    ring
  have hηmin (K : OperationConstants G B) : η K ≤ min (c K) K.nb.ε := by
    have h := mul_le_mul_of_nonneg_right hA (add_pos (hη₀ K) (hη₀ K)).le
    rw [hAη, one_mul] at h
    linarith only [h, hη₀ K]
  -- the sources
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (2048 * (B.L : ℝ) ^ 2 * √N) := ⟨_, rfl⟩
  have hu₀ : 0 < u := hu ▸ by positivity
  have hC₄₀ (K : OperationConstants G B) : 0 < K.m.C₄₀ + 1 := by linarith only [K.hC₄₀]
  obtain ⟨Ds, hDs, hnear⟩ := forSmall_nearSource_point B (δ := fun K ↦ u / (K.m.C₄₀ + 1)) fun K ↦ div_pos hu₀ (hC₄₀ K)
  -- the constants of the bounds
  obtain ⟨Cb, hCb⟩ : ∃ Cb : OperationConstants G B → ℝ, ∀ K, Cb K = 12 * ((B.L + 1) * (K.Cς + 1)) := ⟨_, fun _ ↦ rfl⟩
  have hCb₀ (K : OperationConstants G B) : 0 < Cb K := by
    rw [hCb]
    have := hCς K
    positivity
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
  obtain ⟨P, hP⟩ : ∃ P : OperationConstants G B → ℝ, ∀ K, P K = Cb K + Cs K + Cm K + Ds K + Cg K + K.Cς + 1 := ⟨_, fun _ ↦ rfl⟩
  have hP₀ (K : OperationConstants G B) : 0 < P K := by
    rw [hP]
    linarith only [hCb₀ K, hCs₀ K, hCm₀ K, hDs K, hCg₀ K, hCς K]
  obtain ⟨μ, hμ⟩ : ∃ μ : OperationConstants G B → ℝ, ∀ K, μ K = min (min (c K) (η K)) (min (1 / 640) (rG / 2)) := ⟨_, fun _ ↦ rfl⟩
  have hμ₀ (K : OperationConstants G B) : 0 < μ K := by
    rw [hμ]
    exact lt_min (lt_min (hc K) (hη₀ K)) (lt_min (by norm_num) (half_pos hrG))
  -- the weight of the comparison
  obtain ⟨Dw, hDw⟩ : ∃ Dw : OperationConstants G B → ℝ, ∀ K, Dw K = B.L * (5 * K.Cς + 6 * Cg K + K₀ K * Cm K + 1) + 3 * min (c K) K.nb.ε := ⟨_, fun _ ↦ rfl⟩
  have hDw₁ (K : OperationConstants G B) : 0 ≤ 5 * K.Cς + 6 * Cg K + K₀ K * Cm K := by
    linarith only [hCς K, hCg₀ K, mul_nonneg (hK₀ K) (hCm₀ K)]
  have hDw₀ (K : OperationConstants G B) : 0 < Dw K := by
    rw [hDw]
    have h := mul_pos hBL₀ (show 0 < 5 * K.Cς + 6 * Cg K + K₀ K * Cm K + 1 by linarith only [hDw₁ K])
    linarith only [h, hmin₀ K]
  have hC₁ : 0 < C₀ + 1 := by linarith only [hC₀]
  obtain ⟨E, hE, hweight⟩ := forSmall_stageWeight B hδ (β := fun K ↦ β K / (C₀ + 1)) (D := Dw) (fun K ↦ div_pos (hβ K) hC₁) hDw₀
  -- the numbers of the data
  have hbase₀ : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ S.t₀ ≤ u ∧ S.τ₀ ≤ u ∧ S.aStar ≤ min (c K) 1 := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, min u (min (c K) 1), le_rfl, one_pos, lt_min hu₀ (lt_min (hc K) one_pos), fun T f c' ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
    exact (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C _ n S ht hτ ha ↦
      ⟨(S.ht₁.trans ht).trans (min_le_left _ _), hτ.trans (min_le_left _ _), ha.trans (min_le_right _ _)⟩
  have hηC (K : OperationConstants G B) : 0 < η K / (K.Cς + 1) := div_pos (hη₀ K) (by linarith only [K.hCς])
  have hbase : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ (S.ς ≤ η K ∧ S.t₀ ≤ u) ∧ S.τ₀ ≤ u ∧ S.aStar ≤ min (c K) 1 := by
    refine (hbase₀.and (forSmall_sizes B (δ := fun K ↦ η K / (K.Cς + 1)) hηC)).mono ?_
    intro K T f c' ϖ a C n S ⟨⟨h₁, h₂, h₃⟩, _, _, h₄⟩
    have h₅ : K.Cς * S.Φ.ρ.ρ₀ n ≤ (K.Cς + 1) * (η K / (K.Cς + 1)) :=
      mul_le_mul (by linarith only []) (h₄ n le_rfl).1.2 (h₄ n le_rfl).1.1.le (by linarith only [K.hCς])
    rw [mul_div_cancel₀ (η K) (by linarith only [K.hCς] : K.Cς + 1 ≠ 0)] at h₅
    exact ⟨⟨S.hς.trans h₅, h₁⟩, h₂, h₃⟩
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
  refine ⟨η, fun K ↦ Cg K + (C₀ + 1) * E K, hη₀, fun K ↦ add_pos_of_nonneg_of_pos (hCg₀ K) (mul_pos hC₁ (hE K)), ?_⟩
  refine ((((forSmall_constants B ϱ hc₀).and (forSmall_sizes B (δ := fun K ↦ μ K / (2 * P K)) fun K ↦ div_pos (hμ₀ K) (mul_pos two_pos (hP₀ K)))).and ((forSmall_threshold_pos B).and hbase)).and (((hnear.and hweight).and hdecay).and
    (forSmall_stageAverages B hη₀))).mono ?_
  intro K T f c' ϖ' a C n S ⟨⟨⟨⟨hMc, hϱ, hεc₀⟩, _, hεn, hρn⟩, hε₀, ⟨htη, htu⟩, hτu, haS⟩, ⟨⟨hsrc, hwgt⟩, hexp⟩, Hav⟩ L V hpt hV hcl X hX hXY X₀ hX₀ hΛ hdeep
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
  have hμη : μ K ≤ η K := (hμ K).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hμs : μ K ≤ 1 / 640 := (hμ K).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hμG : μ K ≤ rG / 2 := (hμ K).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hP₂ := hP K
  have k₁ := (hCb₀ K).le
  have k₂ := hCs₀ K
  have k₃ := hCm₀ K
  have k₄ := (hDs K).le
  have k₅ := hCg₀ K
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
    have h₂ := hsmall (x := K.Cς) hCςK (by linarith only [hP₂, k₁, k₂, k₃, k₄, k₅])
    linarith only [h₁, h₂, hςρ]
  -- the settings
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have h𝔱 : S.A.𝔫.UsesMeanTransports := by
    rw [S.h𝔫]
    exact S.hmean
  have he : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.one_le_eMc
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨-, -, -, -, hD₂c, -, -⟩ := hg.outerStageDomains (D := S.D) hpst
  have hXY₂ : X ⊆ S.D.Y₂ := (C.pi S.n S.ℓ.ord_le).unionSites_subset_unionSites.1 hXY
  obtain ⟨-, -, -, hreg₂, hcen₂, -, -⟩ := (S.hcentre S.D S.hD).1
  have hcomp := hpt.component X hX hXY
  rw [K.hKd] at hcomp hcen₂
  have hXs' := S.A.h𝒳 X hX
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ComplexData N C.toScales, V₀ = S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages V.args.config n) := ⟨_, rfl⟩
  rw [← hV₀]
  have hdep : S.old + S.ops.depth = n := Nat.sub_add_cancel hXs'.isActive.depth_lt.le
  -- the reference field and the field of the box
  have hrefm (i : ℕ) (hi : i ≤ C.k) (hin : i < n) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ hXs'.boxBonds S.A.hL i hi) : G.IsMoveOn {b} 1 (S.ς * (C.spacing i / C.spacing n)) (V₀ i) := by
    rw [hV₀]
    exact hcomp.reference_move i hi hin b hb
  have hboxl (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ hXs'.boxBonds S.A.hL i hi) : ((S.v Complex.I).f X).box i b ∈ G.lieC ∧ ‖((S.v Complex.I).f X).box i b‖ ≤ K.Cς * a.ε n :=
    ⟨G.lie_subset_lieC (hcomp.box_le i hi b hb).1, (hcomp.box_le i hi b hb).2⟩
  have hglue (b : Fin 4 × Site (C.cellNum n)) (hb : b ∈ C.bondsMeeting n S.ℓ.ord_le (S.ℓ.treatedBox S.ops X)) : V.args.cutReference n b.1 b.2 = V₀ n b.1 b.2 := by
    rw [hV₀]
    exact hpt.cutReference X hX hXY b hb
  have hboxb : ∀ i (hi : i ≤ C.k), ∀ b ∈ hXs'.boxBonds S.A.hL i hi, (i < n → G.IsMoveOn {b} 1 (S.ς * (C.spacing i / C.spacing n)) (V₀ i)) ∧ (i = n → V.args.cutReference i b.1 b.2 = V₀ i b.1 b.2) ∧ 0 ≤ S.ς * (C.spacing i / C.spacing n) ∧ ((S.v Complex.I).f X).box i b ∈ G.lieC ∧
      ‖((S.v Complex.I).f X).box i b‖ ≤ K.Cς * a.ε n ∧ S.ς * (C.spacing i / C.spacing n) + K.Cς * a.ε n ≤ 1 / 160 := fun i hi b hb ↦ by
    have hin : i ≤ n := (hXs'.mem_boxBonds_cases S.A.hL hb).2.1
    refine ⟨fun h ↦ hrefm i hi h b hb, fun h ↦ ?_, hςi₀ i hin, (hboxl i hi b hb).1, (hboxl i hi b hb).2, by linarith only [hςs i hin, hμs]⟩
    subst h
    have h₁ := Scales.mem_bondsMeeting.1 ((hXs'.mem_boxBonds S.A.hL).1 hb).2.1
    exact hglue b (Scales.mem_bondsMeeting.2 (h₁.imp (fun h ↦ (mem_sdiff.1 h).1) fun h ↦ (mem_sdiff.1 h).1))
  -- the bound `b₀` of the data near the old region
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = Cb K * r₀ := ⟨_, rfl⟩
  have hb₀₀ : 0 ≤ b₀ := hb₀ ▸ mul_nonneg k₁ hr₀₀.le
  have hb₀μ : b₀ ≤ μ K := hb₀ ▸ hsmall₀ k₁ (by linarith only [hP₂, k₁, k₂, k₃, k₄, k₅, hCςK])
  have hnearb (i : ℕ) (hi : i ≤ S.old + 1) (hi' : S.old + 1 < n) : 12 * (S.ς * (C.spacing i / C.spacing n) + K.Cς * a.ε n) ≤ b₀ := by
    have h₁ : C.spacing i / C.spacing n ≤ B.L * (C.spacing S.old / C.spacing n) := by
      rw [← mul_div_assoc, ← hCL, ← C.toScales.spacing_succ]
      exact div_le_div_of_nonneg_right (C.toScales.spacing_monotone hi) (C.spacing_pos n).le
    have h₂ : S.ς * (C.spacing i / C.spacing n) ≤ K.Cς * (B.L * w₀) := by
      refine (hςi i (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hCςK)
      rw [hw₀, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₁ (hρ₀ n)
    have h₃ : 0 ≤ B.L * w₀ := mul_nonneg hBL₀.le hw₀₀
    have h₄ : 0 ≤ K.Cς * (B.L * a.ε n) := mul_nonneg hCςK (mul_nonneg hBL₀.le hε₀.le)
    have h₅ : 0 ≤ K.Cς * w₀ := mul_nonneg hCςK hw₀₀
    have h₆ : 0 ≤ (B.L + 1 : ℝ) * r₀ := by positivity
    have e : b₀ = 12 * (K.Cς * (B.L * w₀) + K.Cς * (B.L * a.ε n) + K.Cς * w₀ + K.Cς * a.ε n + (B.L + 1) * r₀) := by
      rw [hb₀, hCb, hr₀]
      ring
    linarith only [h₂, h₄, h₅, h₆, e]
  have hϖb : ∀ (hh : (S.op n).oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum ((S.op n).oldOrder n))), C.bondCells hh b ⊆ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 3 \ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 1 →
      ‖(((S.A.centre.label X).data ((S.op n).oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b₀ := fun hh b hb ↦ by
    have h₁ := hcomp.centre_le S.old hh hltn b (Label.IsSmallOld.mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hXs' S.A.hL S.A.𝔫 (hh := hh) (b := b)
      (Scales.mem_bondsWithin.2 ⟨hb (C.centre_mem_bondCells_left hh b), hb (C.centre_mem_bondCells_right hh b)⟩)).2
    have h₂ : S.old + 1 < n := by
      have h₅ : S.old < S.ops.baseOrder C n := hXs'.isActive.oldOrder_lt_baseOrder
      have h₆ : S.ops.baseOrder C n + 1 < n := hXs'.isActive.baseOrder_add_one_lt
      omega
    have h₃ := hnearb S.old (Nat.le_succ _) h₂
    have h₄ := add_nonneg (hςi₀ S.old hltn.le) hdn
    exact h₁.trans (by linarith only [h₃, h₄])
  have hdatb : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hXs'.stageLocalSeq S.A.hL S.A.𝔫 S.ops.depth).layerBonds i hi, (C.cells i hi).centre b.2 ∈ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 3 →
      G.IsMoveOn {b} ((S.A.centre.label X).data.toComplex i) b₀ (hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) V₀ ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex i) := fun i hi b hb hb₃ ↦ by
    by_cases hb₁ : b ∈ C.bondsMeeting i hi (S.ℓ.oldNbhd X ((S.op n).oldOrder n) 1)
    · have h₁ := hcomp.last_eq i hi b hb hb₁
      rw [← hV₀] at h₁
      intro b' hb'
      rw [mem_singleton.1 hb', h₁]
      exact ⟨0, (G.lieCSubmodule B.hG).zero_mem, norm_zero.trans_le hb₀₀, by rw [smul_zero, expU_zero, one_mul]⟩
    · obtain ⟨hB, hBd, hih, hh₁⟩ := Label.IsSmallOld.mem_boxBonds_of_centre_mem hXs' S.A.hL S.A.𝔫 he hb hb₃ hb₁
      have hin : i < n := by
        have h : i ≤ S.old + 1 := hih
        have h' : S.old + 1 < n := hh₁
        omega
      have hx := hςs i hin.le
      have hx₀ := add_nonneg (hςi₀ i hin.le) hdn
      -- the data of the centre
      have h₁ : G.IsMoveOn {b} (1 : Config N (C.cellNum i)) (4 * (S.ς * (C.spacing i / C.spacing n) + K.Cς * a.ε n)) ((S.A.centre.label X).data.toComplex i) := by
        have h₂ := hcomp.centre_le i hi hin b hB
        obtain ⟨l, hl, hln, hle⟩ := Hlog (u := (S.A.centre.label X).data.toComplex i b.1 b.2) (ϑ := 2 * (S.ς * (C.spacing i / C.spacing n) + K.Cς * a.ε n)) (by linarith only [hx₀]) (by linarith only [hx, hμG])
          ((le_sup_right : G.carrier ≤ G.complexified ⊔ G.carrier) (by rw [Data.toComplex_apply]; exact SetLike.coe_mem _)) (by rw [Data.toComplex_apply]; exact h₂)
        intro b' hb'
        rw [mem_singleton.1 hb']
        exact ⟨l, hl, hln.trans (by linarith only), by rw [hle]; exact (mul_one _).symm⟩
      have h₃ : G.IsMoveOn {b} (1 : Config N (C.cellNum i)) (4 * (S.ς * (C.spacing i / C.spacing n) + K.Cς * a.ε n)) (hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) V₀ ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex i) := by
        have h₄ : G.IsMoveOn {b} (V₀ i) (K.Cς * a.ε n) (hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) V₀ ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex i) := fun b' hb' ↦ by
          rw [mem_singleton.1 hb']
          refine ⟨((S.v Complex.I).f X).box i b, (hboxl i hi b hB).1, (hboxl i hi b hB).2, ?_⟩
          rw [Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi hBd, ComplexData.piecewise_apply_of_mem hi hB]
        exact ((hrefm i hi hin b hB).trans B.hG h₄ (by linarith only [hx, hμs])).mono subset_rfl (by linarith only [hx₀])
      exact (h₃.of_common B.hG h₁ (by linarith only [hx, hμs])).mono subset_rfl (by linarith only [hnearb i hih hh₁])
  -- the averages of the last stage and of the second link
  obtain ⟨V', hV', hV'₁, hV'₂⟩ := Hav L X hX hXY X₀ hX₀ hΛ hdeep
  have hchart : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi ∩ C.bondsWithin i hi (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport))) ((S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data.toComplex i) (η K)
      (outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated V.args.cutReference V.args.config) V.args.form₂ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre V.args) i) := by
    exact hcl.second
  have hlast : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hXs'.stageLocalSeq S.A.hL S.A.𝔫 S.ops.depth).layerBonds i hi) ((S.A.centre.label X).data.toComplex i) (η K) (hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) V₀ ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex i) := fun i hi ↦ by
    rw [hV₀]
    exact (hcomp.last_move i hi).mono subset_rfl htη
  have hdef : hXs'.IsLabelDataDefined S.A.hL S.A.𝔫 (S.A.centre.label X) (hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) V₀ ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex) (((S.v Complex.I).f X).starForms S.ℓ X) := by
    rw [hV₀]
    exact hcomp.defined
  have hlasteq : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hXs'.stageLocalSeq S.A.hL S.A.𝔫 S.ops.depth).layerBonds i hi, b ∈ C.bondsMeeting i hi (S.ℓ.oldNbhd X ((S.op n).oldOrder n) 1) →
      hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) V₀ ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex i b.1 b.2 = (S.A.centre.label X).data.toComplex i b.1 b.2 := by
    rw [hV₀]
    exact hcomp.last_eq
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
  have haSc : (S.op n).aStar ≤ c K := (S.hop.aStar_eq n).trans_le (haS.trans (min_le_left _ _))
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
  have hηc : η K ≤ c K := (hηmin K).trans (min_le_left _ _)
  have hηε : η K ≤ K.nb.ε := (hηmin K).trans (min_le_right _ _)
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
    have h₁ := hsmall₀ (x := Cs K + Ds K) (add_nonneg k₂ k₄) (by linarith only [hP₂, k₁, k₃, k₅, hCςK])
    exact ⟨by linarith only [hsq, h₁, hq₀], hsq.trans h₁⟩
  have hmc : Cm K * r₀ ≤ c K := (hsmall₀ k₃ (by linarith only [hP₂, k₁, k₂, k₄, k₅, hCςK])).trans hμc
  have hKη : K₀ K * (s + q) ≤ η K := hKsq.trans ((hsmall₀ k₅ (by linarith only [hP₂, k₁, k₂, k₃, k₄, hCςK])).trans hμη)
  have hgeq : ∀ x, V.k₂ x = V.h (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * V.υ (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * (V.g₂ x)⁻¹ := fun x ↦ congrFun hpt.gauge_eq x
  obtain ⟨g, hgl, hg₁, hcmp⟩ := Hcmp K hMc hϱ S.A.hL hS h𝔱 (hS.a₀v_eq.trans_le B.ha₀') S.A.h𝒳 (X := X) (X₀ := X₀) (Y := S.D.Y₃) (Y₂ := S.D.Y₂) hX hX₀ hΛ hXY₂ hD₂c (Z := S.centre) (Zc := S.A.centre.label X) (ε := K.nb.ε) K.hε.1.le hεc₀ hcomp.regularCentre hreg₂ hcen₂
    (V' := V') (hV'.mono hηε) (η := η K) (η' := η K) (hη₀ K).le hηc (hη₀ K).le ((hAη K).trans_le (min_le_right _ _)) ((hAη K).trans_le (min_le_left _ _)) hV'₁ hV'₂ (F := ((S.v Complex.I).f X).old) hcomp.centre_eq haSc hcomp.halfRegular (ϖ := b₀) hb₀₀ (hb₀μ.trans hμc) hϖb
    (A' := V.args) (V₀ := V₀) (F' := ((S.v Complex.I).f X).old.toComplex) (B' := ((S.v Complex.I).f X).box) (Bc := ((S.v Complex.I).f X).starForms S.ℓ X) hdef hlast (b₀ := b₀) hb₀₀ (hb₀μ.trans hμc) hdatb hlasteq (ϑ := fun i _ ↦ S.ς * (C.spacing i / C.spacing n)) (δb := fun _ _ ↦ K.Cς * a.ε n) hboxb hchart
    (ν := K.ν) (K.hν.1.trans hS.a₀v_eq.symm) O.secondConfig I.config_eq hfr O.chainLink O.collarFlow hfrm.gauge_mem hfrm.gauge_eq hgeq (m := Cm K * r₀) (q := q) (by rw [← hs]; exact hsm) hfm hmc hq₀ (by rw [← hs]; exact hsC'.2.trans hμc) (by rw [← hs]; exact hKη) hsrcq
  rw [← hs] at hgl hcmp
  obtain ⟨κ, hκ, hκbox, hκrim, hκint⟩ := hwgt X hX X₀ hX₀
  obtain ⟨D', hD'⟩ : ∃ D', D' = S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀) := ⟨_, rfl⟩
  rw [← hD'] at hcmp hκbox hκrim hκint ⊢
  obtain ⟨𝔡, k, hmove⟩ : ∃ (𝔡 : Form1 N C.size) (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), D'.IsSmoothLayerMove G ((C.pi S.n S.ℓ.ord_le).unionSites X₀ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) ((V.config₂).gauge (D'.cellGauge g)) (fun x ↦ C₀ * κ x) 𝔡 k
      (hXs'.pairLabelConfig S.A.hL S.A.𝔫 (S.A.centre.label X) (hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) V₀ ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex) (((S.v Complex.I).f X).starForms S.ℓ X) S.ops.depth) := by
    refine hcmp (κ := κ) (fun x _ ↦ hκ x) fun x hx i hi b hb ↦ ?_
    obtain ⟨hbl, hbW⟩ := mem_inter.1 hb
    obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbW
    have hxX := (mem_inter.1 hx).1
    have hζX := (mem_inter.1 hb₁).1
    have hin : i ≤ n := by
      by_contra h
      have h₁ : D'.Ω i = ∅ := by
        rw [hD']
        exact DomainSeq.localisedSeq_Ω_of_lt (heMc_le := le_rfl) (hR := le_rfl) (not_le.1 h)
      have h₂ := (D'.mem_layerBonds.1 hbl).1
      rw [h₁] at h₂
      exact h₂.elim (notMem_empty _) (notMem_empty _)
    have hRM : 2 * C.L ≤ 27 * C.L ^ S.A.𝔫.toBoundaryParams.eMc := Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by omega) C.L)
    have hsp : C.spacing i ≤ B.L * D'.spacingAt ((C.cells i hi).centre b.2) := by
      have h₁ : (C.cells i hi).centre b.2 ∈ D'.Ω (i - 1) := D'.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi (Scales.mem_bondsMeeting.2 (D'.mem_layerBonds.1 hbl).1) (C.centre_mem_bondCells_left hi b)
      have h₂ : i - 1 ≤ D'.toDomSeq.sc ((C.cells i hi).centre b.2) := (D'.toDomSeq.mem_iff _ _).1 (D'.mem_toDomSeq_Ω.2 h₁)
      rw [← hCL]
      have h₃ : C.spacing (i - 1 + 1) = C.L * C.spacing (i - 1) := C.toScales.spacing_succ (i - 1)
      calc C.spacing i ≤ C.spacing (i - 1 + 1) := C.toScales.spacing_monotone (by omega)
        _ = C.L * C.spacing (i - 1) := h₃
        _ ≤ C.L * D'.spacingAt ((C.cells i hi).centre b.2) := mul_le_mul_of_nonneg_left (C.toScales.spacing_monotone h₂) (Nat.cast_nonneg _)
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = a.ε n + D'.spacingAt ((C.cells i hi).centre b.2) / C.spacing n * S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
    have hR₀ : 0 ≤ R := hR ▸ add_nonneg hε₀.le (mul_nonneg (div_nonneg (D'.spacingAt_pos _).le (C.spacing_pos n).le) (hρ₀ n))
    have hiR : a.ε n + C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n ≤ B.L * R := by
      have h₁ : C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n ≤ B.L * (D'.spacingAt ((C.cells i hi).centre b.2) / C.spacing n * S.Φ.ρ.ρ₀ n) := by
        rw [← mul_assoc, ← mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsp (C.spacing_pos n).le) (hρ₀ n)
      have h₂ : a.ε n ≤ B.L * a.ε n := le_mul_of_one_le_left hε₀.le (by linarith only [hBL])
      rw [hR, mul_add]
      exact add_le_add h₂ h₁
    -- the weight at the bonds near the box
    have hW₁ (hw : ∃ w ∈ S.ℓ.treatedBox S.ops X, dinf w ((C.cells i hi).centre b.2) ≤ C.L ^ S.n) {v : ℝ} (hv : v ≤ (5 * K.Cς + 6 * Cg K + K₀ K * Cm K) * (a.ε n + C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n)) :
        v ≤ κ x * Real.exp (δ * D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq x) ((C.cells i hi).centre b.2)) := by
      refine hv.trans (le_trans ?_ (hκbox x hxX _ hζX hw))
      refine (mul_le_mul_of_nonneg_left hiR (hDw₁ K)).trans ?_
      rw [← hR, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hR₀
      rw [hDw]
      linarith only [hBL₀, hmin₀ K]
    have hboxw (hB : b ∈ hXs'.boxBonds S.A.hL i hi) : ∃ w ∈ S.ℓ.treatedBox S.ops X, dinf w ((C.cells i hi).centre b.2) ≤ C.L ^ S.n := by
      rcases Scales.mem_bondsMeeting.1 ((hXs'.mem_boxBonds S.A.hL).1 hB).2.1 with h | h
      · exact ⟨_, (mem_sdiff.1 h).1, by rw [dinf_self]; exact Nat.zero_le _⟩
      · refine ⟨_, (mem_sdiff.1 h).1, ?_⟩
        rw [dinf_comm]
        exact ((C.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans (Nat.pow_le_pow_right C.L_pos hin)
    have hai : 0 ≤ C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n := mul_nonneg (hrat i hin).1 (hρ₀ n)
    have q₁ : 0 ≤ Cg K * (a.ε n + C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n) := mul_nonneg k₅ (add_nonneg hε₀.le hai)
    have q₂ : 0 ≤ K₀ K * Cm K * (a.ε n + C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n) := mul_nonneg (mul_nonneg (hK₀ K) k₃) (add_nonneg hε₀.le hai)
    have q₃ : 0 ≤ K.Cς * (a.ε n + C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n) := mul_nonneg hCςK (add_nonneg hε₀.le hai)
    refine ⟨fun hB _ ↦ hW₁ (hboxw hB) ?_, fun hB _ ↦ hW₁ (hboxw hB) ?_, fun hih hbn ↦ hW₁ ?_ ?_, fun hrim ↦ ?_⟩
    · have h₁ := hςi i hin
      split_ifs with h
      · have h₂ : K₀ K * (s + q) ≤ Cg K * (a.ε n + C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n) := by
          rw [h.1]
          exact hKsq.trans (le_of_eq (by rw [hr₀, hw₀]))
        linarith only [h₁, h₂, q₂]
      · linarith only [h₁, q₁, q₂]
    · have h₁ := mul_nonneg hCςK hai
      linarith only [h₁, q₁, q₂, q₃, hdn]
    · -- next to `𝒲₂` the bonds lie in the box
      have h₁ := (Scales.mem_bondsWithin.1 hbn).1
      have h₂ : (C.cells i hi).centre b.2 ∈ S.ℓ.oldNbhd X S.old 3 := (S.A.h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) (CubeGrid.unionSites_mono hX₀ hζX)).1
        (S.A.h𝒳.siteNbhd_chainNbhd_subset_chainNbhd S.A.hL S.A.𝔫.eMc_add_two_le (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (by norm_num)) h₁))
      exact ⟨_, hXs'.oldNbhd_oldOrder_three_subset_treatedBox h₂, by rw [dinf_self]; exact Nat.zero_le _⟩
    · have hr : C.spacing i / C.spacing ((S.op n).oldOrder n) * (Cm K * r₀) ≤ Cm K * (a.ε n + C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n) := by
        have h₁ : C.spacing i / C.spacing S.old ≤ 1 := (div_le_one (C.spacing_pos _)).2 (C.toScales.spacing_monotone hih.le)
        have h₂ : C.spacing i / C.spacing S.old * w₀ = C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n := by
          rw [hw₀, ← mul_assoc, div_mul_div_cancel₀ (C.spacing_pos _).ne']
        have h₃ : C.spacing i / C.spacing S.old * r₀ ≤ a.ε n + C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n := by
          rw [hr₀, mul_add, h₂]
          linarith only [mul_le_of_le_one_left hε₀.le h₁]
        have h₄ := mul_le_mul_of_nonneg_left h₃ k₃
        linarith only [h₄]
      have h₁ := mul_le_mul_of_nonneg_left hr (hK₀ K)
      linarith only [h₁, q₁, q₃]
    · -- next to the complement of the component
      refine le_trans ?_ (hκrim x hxX _ ?_)
      · rw [hAη, hDw]
        have h := mul_nonneg hBL₀.le (show 0 ≤ 5 * K.Cς + 6 * Cg K + K₀ K * Cm K + 1 by linarith only [hDw₁ K])
        linarith only [h]
      · obtain ⟨y', hy', h⟩ := hrim
        refine ⟨y', hy', ?_⟩
        have h₁ : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤ C.L ^ n := ((C.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans (Nat.pow_le_pow_right C.L_pos hin)
        have h₂ := dinf_triangle ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) y'
        rcases h with h | h <;> omega
  -- the conclusions
  refine ⟨g, fun x ↦ C₀ * κ x, 𝔡, k, fun x ↦ ?_, hg₁, hmove, fun x hx ↦ ?_⟩
  · obtain ⟨l, hl, hln, hle⟩ := hgl x
    refine ⟨l, hl, hln.trans (hKsq.trans ?_), hle⟩
    rw [← hw₀, ← hr₀]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_pos hC₁ (hE K)).le) hr₀₀.le
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hκint x hx
    have hEK := hE K
    have hC₀₁ : C₀ ≤ C₀ + 1 := (lt_add_one C₀).le
    refine ⟨mul_nonneg hC₀ (hκ x), ?_, h₂, h₃, ?_⟩
    · have p₁ := mul_le_mul_of_nonneg_left h₁ hC₀
      have p₂ : 0 ≤ (Cg K + E K) * (a.ε n + S.Φ.ρ.ρ₀ n) := mul_nonneg (add_nonneg k₅ hEK.le) (add_nonneg hε₀.le (hρ₀ n))
      linarith only [p₁, p₂]
    · obtain ⟨Pp, hPp⟩ : ∃ Pp : ℝ, Pp = 2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) := ⟨_, rfl⟩
      have hPp₀ : 0 ≤ Pp := hPp ▸ mul_nonneg (by positivity) (hρ₀ _)
      rw [← hPp] at h₄ ⊢
      have p₁ := mul_le_mul_of_nonneg_left h₄ hC₀
      have p₂ : C₀ * (β K / (C₀ + 1) * Pp) ≤ β K * Pp := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hPp₀
        rw [← mul_div_assoc, div_le_iff₀ hC₁]
        linarith only [hβ K]
      have p₃ : 0 ≤ (Cg K + E K) * a.ε n := mul_nonneg (add_nonneg k₅ hEK.le) hε₀.le
      have e : S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * (C₀ * κ x) = C₀ * (S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * κ x) := mul_left_comm _ _ _
      rw [e]
      linarith only [p₁, p₂, p₃]

/-- **The last stage of a component against the second configuration, for an operation** (Core, `prop:third-configuration`): for small couplings the configuration `c^{(N)}_X` is on `X₀ ∩ W'` outside `𝒲₂`, for a component `X` in `Y₂` and a part `X₀` of `X` as in `forSmall_stageAverages`, a smooth move of the second configuration in a gauge `g`, which is `1` beyond `5M_c a_h` of `𝒲₂` and of the size
`D(ε_n + (a_h/a_n)ρ_{0,n})`. The size `κ` of the move is `D(ε_n + ρ_{0,n})` at the distance `MR_na_n` from the complement of `X₀`, and in the unit of the label at most `β2^{-(n-i)}ρ_{0,i} + Dε_n`. -/
theorem forSmall_stageComparison [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.SecondLink →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X (hX : X ∈ S.ξ.treated), (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ X₀ ⊆ X, (∀ z ∈ S.ℓ.treatedBox S.ops X, ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, 3 * (C.M * C.R S.n * C.L ^ S.n) ≤ dinf z w) → (∀ x ∈ (C.pi S.n S.ℓ.ord_le).unionSites X₀, ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ S.n < dinf w x) → ∃ (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (κ : Site C.size → ℝ) (𝔡 : Form1 N C.size) (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ D K * (a.ε n + C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n) ∧ g x = expU (Complex.I • l)) ∧ (∀ x ∉ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)), g x = 1) ∧
      (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀)).IsSmoothLayerMove G ((C.pi S.n S.ℓ.ord_le).unionSites X₀ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport))
        ((S.config₂ (y * Complex.I)).gauge ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀)).cellGauge g)) κ 𝔡 k
        ((S.A.h𝒳 X hX).pairLabelConfig S.A.hL S.A.𝔫 (S.A.centre.label X) ((S.A.h𝒳 X hX).lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.v (y * Complex.I)).F.pairConfig n)
          (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v (y * Complex.I)).F.pairConfig n)) ((S.v (y * Complex.I)).f X).box ((S.v (y * Complex.I)).f X).old.toComplex) (((S.v (y * Complex.I)).f X).starForms S.ℓ X) S.ops.depth) ∧
      ∀ x, (∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, C.M * C.R n * C.L ^ n < dinf x w) → 0 ≤ κ x ∧ κ x ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) ∧
        (x ∉ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) → (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x = (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀)).spacingAt x) ∧
        S.ℓ.toDomainSeq.spacingAt x ≤ (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x ∧
          S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * κ x ≤
            β K * (2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)) + D K * a.ε n := by
  obtain ⟨ϑ, D, hϑ, hD, H⟩ := forSmall_stageComparison_point B hβ
  refine ⟨D, hD, ((H.and (forSmall_hasSource B)).and (forSmall_isCloseSecond_member B hϑ)).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨⟨H, hS⟩, hC⟩ L y hy X hX hXY X₀ hX₀ hΛ hdeep
  have hf : (S.v (y * Complex.I)).f = (S.v Complex.I).f := (S.hv.fields (y * Complex.I)).1
  rw [hf]
  exact H L (L.member (y * Complex.I)) (L.isPoint_member hy) ((hS L).1 y hy) (hC L y hy) X hX hXY X₀ hX₀ hΛ hdeep

end CoreLean.WilsonLoop

end
