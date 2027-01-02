module

public import CoreLean.WilsonLoop.Core.DepthPower
public import CoreLean.WilsonLoop.Core.OperationLayerRatio
public import CoreLean.WilsonLoop.Core.OuterRowSizes
public import CoreLean.WilsonLoop.Core.OuterStageComparison
public import CoreLean.WilsonLoop.Core.StageBondCells
public import CoreLean.WilsonLoop.Core.StageBondRow

/-!
# The rows of the stage bonds of an operation

Core, the proof of `prop:third-configuration`: on the bonds of the stages in a component the data of the third link are the averages of the configuration of the component, which is a small move of the second configuration.

* `forSmall_stageRows`: the transformation of a component, and the rows of its stage bonds.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Label Cubes Blocks Lattices SeqDom AverageHolo OperationFamily

/-- A site outside the union of the cubes which remain of `X` after the removal of one layer is within two sides of the complement of the union of `X`. -/
theorem CubeGrid.exists_dinf_le_of_notMem_unionSites_shrink {m : ℕ} [NeZero m] (g : CubeGrid m) {X : Finset g.Idx} {w : Site m} (hw : w ∉ g.unionSites (Cubes.shrink 1 X)) : ∃ y ∉ g.unionSites X, dinf w y ≤ 2 * g.side := by
  obtain ⟨c, hwc, hc⟩ : ∃ c, Near 1 (g.cubeOf w) c ∧ c ∉ X := by
    by_contra h
    push Not at h
    exact hw (CubeGrid.mem_unionSites.2 (mem_shrink.2 h))
  refine ⟨g.centre c, fun h ↦ hc ?_, ?_⟩
  · have h₁ := CubeGrid.mem_unionSites.1 h
    rwa [CubeGrid.cubeOf_centre] at h₁
  · exact CubeGrid.dinf_le_of_near (r := 1) (by rwa [CubeGrid.cubeOf_centre])

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The rows of the stage bonds at a point** (Core, `prop:third-configuration`, `prop:chain-excess`): the rows of `forSmall_stageRows` at every point whose second link is close to the real centre, so at the members and at the centre. -/
theorem forSmall_stageRows_point [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) : ∃ ϑ D : OperationConstants G B → ℝ, (∀ K, 0 < ϑ K) ∧ (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.HasSource → V.IsCloseSecond (ϑ K) →
    ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ z, ∃ l ∈ G.lieC, ‖l‖ ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) ∧ g z = expU (Complex.I • l) ∧
        (z ∈ S.ℓ.componentInterior X → S.ℓ.toDomainSeq.spacingAt z / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt z * ‖l‖ ≤ β K * (2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc z) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc z)) + D K * a.ε n)) ∧
      ∀ m (hm : S.old + m < S.n), ∀ b ∈ S.ℓ.stageFineBonds S.ops X (S.old + m) hm, b ∈ S.ℓ.toDomainSeq.layerBonds (S.old + m) (hm.trans_le S.ℓ.ord_le).le → b ∈ C.bondsWithin (S.old + m) (hm.trans_le S.ℓ.ord_le).le (S.ℓ.componentInterior X) →
        b ∈ C.bondsWithin (S.old + m) (hm.trans_le S.ℓ.ord_le).le (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) → ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ β K * (2⁻¹ ^ (n - (S.old + m)) * S.Φ.ρ.ρ₀ (S.old + m)) + D K * a.ε n ∧
          V.args.labelData X (S.old + m) b.1 b.2 = expU (Complex.I • Y₀) * (C.complexAverages (V.config₂) (S.old + m)).gauge (fun y ↦ g ((C.cells (S.old + m) (hm.trans_le S.ℓ.ord_le).le).centre y)) b.1 b.2 := by
  obtain ⟨ρr, Kr, hρr, hKr, Hrow⟩ := Label.IsSmallOld.exists_row_stageFineBonds (N := N) (G := G) B.hG B.L
  obtain ⟨rG, hrG, Hlog⟩ := G.exists_lieC_eq_expU_of_near
  obtain ⟨Kc, c₀, hKc, hc₀, Hzero⟩ := HasSupportMovedMinimiser.exists_pairLabelConfig_zero_eq (hr := B.hr) (hG := B.hG) (Kd := B.Kd) B.moved
  have hBL₀ : (0 : ℝ) < B.L := by exact_mod_cast (by have := B.hL; omega : 0 < B.L)
  have hBL : (1 : ℝ) ≤ B.L := by exact_mod_cast (by have := B.hL; omega : 1 ≤ B.L)
  have hKr₁ : 0 < Kr + 1 := by linarith only [hKr]
  -- the constant of the configurations at the coordinates zero
  have hcex : ∀ K : OperationConstants G B, ∃ c : ℝ, 0 < c ∧ (B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc ∧ K.nb.ε ≤ c₀ → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 B.Kd (2 * (K.nb.ε / 2)) Z → ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ y) →
      ∀ {W : ComplexData N C.toScales}, (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) y (W i)) → ∀ m ≤ P.depth, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
        hX.pairLabelConfig hL 𝔫 Z W (fun _ _ ↦ 0) m b.1 b.2 = hX.pairMinimiser hL 𝔫 Z P.depth W b.1 b.2) := by
    intro K
    by_cases h : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc ∧ K.nb.ε ≤ c₀
    · obtain ⟨c, hc, H⟩ := Hzero h.1 (K.nb.ε / 2) (half_pos K.hε.1) (by linarith only [h.2])
      exact ⟨c, hc, fun _ ↦ H⟩
    · exact ⟨1, one_pos, fun h' ↦ absurd h' h⟩
  choose c hc using hcex
  -- the constants
  obtain ⟨β', hβ'⟩ : ∃ β' : OperationConstants G B → ℝ, ∀ K, β' K = β K / (16 * ((Kr + 1) * B.L)) := ⟨_, fun _ ↦ rfl⟩
  have hden : 0 < 16 * ((Kr + 1) * (B.L : ℝ)) := by positivity
  have hβ'₀ (K) : 0 < β' K := hβ' K ▸ div_pos (hβ K) hden
  have hβ'₁ (K) : 16 * ((Kr + 1) * (B.L : ℝ)) * β' K = β K := by
    rw [hβ' K, mul_div_cancel₀ _ hden.ne']
  have hβ'₂ (K) : 16 * β' K ≤ β K := by
    rw [← hβ'₁ K]
    refine mul_le_mul_of_nonneg_right ?_ (hβ'₀ K).le
    have : 1 ≤ (Kr + 1) * (B.L : ℝ) := one_le_mul_of_one_le_of_one_le (by linarith only [hKr]) hBL
    linarith only [this]
  obtain ⟨ϑ₁, D₁, hϑ₁, hD₁, Hcmp⟩ := forSmall_stageComparison_point B hβ'₀
  have hτ (K : OperationConstants G B) : 0 < β K / (16 * (D₁ K + 1)) := div_pos (hβ K) (by linarith only [hD₁ K])
  obtain ⟨Sg, hSg⟩ : ∃ Sg : OperationConstants G B → ℝ, ∀ K, Sg K = K.Cς + 1 + (Kr + 1) * (2 * B.L * (β' K + D₁ K)) + 8 * D₁ K := ⟨_, fun _ ↦ rfl⟩
  have kk₁ (K : OperationConstants G B) : 0 ≤ (Kr + 1) * (2 * (B.L : ℝ) * (β' K + D₁ K)) := by
    have := hβ'₀ K
    have := hD₁ K
    positivity
  have hSg₀ (K : OperationConstants G B) : 0 < Sg K := by
    rw [hSg]
    linarith only [K.hCς, kk₁ K, hD₁ K]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min ρr (min (1 / 64) rG) := ⟨_, rfl⟩
  have hμ₀ : 0 < μ := hμ ▸ lt_min hρr (lt_min (by norm_num) hrG)
  have hμρ : μ ≤ ρr := hμ ▸ min_le_left _ _
  have hμ₁ : μ ≤ 1 / 64 := hμ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hμG : μ ≤ rG := hμ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hrF : 0 < ρr / ((B.L : ℝ) + 1) ^ 2 := by positivity
  have hmono : ForSmallOperations B fun {_ _ _ _ _ a C _} _ ↦ (∀ i ≤ C.k, 0 < a.ε i) ∧ ∀ i j, i ≤ j → j ≤ C.k → a.ε i ≤ a.ε j :=
    ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C h n S _ _ _ ↦ ⟨fun i hi ↦ (h.1 i hi).2.2.1, h.2.2.1⟩⟩⟩
  obtain ⟨D, hD⟩ : ∃ D : OperationConstants G B → ℝ, ∀ K, D K = 8 * D₁ K + 2 * K.Cς + 4 * (Kr + 1) * B.L * D₁ K := ⟨_, fun _ ↦ rfl⟩
  have kk₂ (K : OperationConstants G B) : 0 ≤ 4 * (Kr + 1) * (B.L : ℝ) * D₁ K := by
    have := hD₁ K
    positivity
  have hD₀ (K : OperationConstants G B) : 0 < D K := by
    rw [hD]
    linarith only [hD₁ K, K.hCς, kk₂ K]
  refine ⟨fun K ↦ min (ϑ₁ K) (ρr / ((B.L : ℝ) + 1) ^ 2), D, fun K ↦ lt_min (hϑ₁ K) hrF, hD₀, ((((((Hcmp.and (forSmall_constants B 0 hc₀)).and (forSmall_sizes B fun K ↦ div_pos hμ₀ (hSg₀ K))).and (forSmall_radiusMono B)).and hmono).and (forSmall_layerRatio B hτ)).and
    ((forSmall_operationDepthPower B (Kc := fun _ ↦ Kc) (A := fun K ↦ K.Cς + 1) (fun _ ↦ hKc) (fun K ↦ by linarith only [K.hCς]) fun K ↦ (hc K).1).and
      (forSmall_boxes B fun _ ↦ 8))).mono ?_⟩
  intro K T f cT ϖT a C n S ⟨⟨⟨⟨⟨⟨Hcmp, hMc, _, hεc⟩, _, hεn, hρn⟩, hρm⟩, hεpos, hεm⟩, Hlay⟩, Hdep, hR₈⟩ L V hpt hV hcl X hX hXY
  -- the part of the component on which the comparison takes place
  obtain ⟨X₀, hX₀e⟩ : ∃ X₀ : Finset (C.pi S.n S.ℓ.ord_le).Idx, X₀ = Cubes.shrink 1 X := ⟨_, rfl⟩
  have hX₀ : X₀ ⊆ X := hX₀e ▸ Cubes.shrink_subset 1 X
  have hnear₀ : ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, ∃ y ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, dinf w y ≤ 2 * (C.M * C.L ^ n) := fun w hw ↦ by
    obtain ⟨y, hy, h⟩ := (C.pi S.n S.ℓ.ord_le).exists_dinf_le_of_notMem_unionSites_shrink (X := X) (w := w) (hX₀e ▸ hw)
    exact ⟨y, hy, h.trans_eq (by rw [C.pi_side S.ℓ.ord_le])⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = C.L ^ n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = C.M * C.L ^ n := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = C.M * C.R n * C.L ^ n := ⟨_, rfl⟩
  obtain ⟨e, he'⟩ : ∃ e : ℕ, e = C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n := ⟨_, rfl⟩
  have hp₁ : 1 ≤ p := hp ▸ Nat.one_le_pow _ _ C.L_pos
  have hpe : p ≤ e := by
    rw [hp, he']
    exact Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have heq : 28 * e ≤ q := by
    have h₁ : 28 * C.L ^ S.A.𝔫.toBoundaryParams.eMc ≤ C.M := by
      have h₂ : 28 * C.L ^ S.A.𝔫.toBoundaryParams.eMc ≤ C.L ^ (S.A.𝔫.toBoundaryParams.eMc + 2) := by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ (S.A.hL.trans (Nat.le_self_pow two_ne_zero _))
      exact h₂.trans (Nat.pow_le_pow_right C.L_pos S.A.𝔫.eMc_add_two_le)
    rw [hq, he', ← mul_assoc]
    exact Nat.mul_le_mul_right _ h₁
  have hqr : 8 * q ≤ r := by
    have h₁ : 8 ≤ C.R n := by exact_mod_cast hR₈ n le_rfl
    calc 8 * q = C.M * 8 * C.L ^ n := by rw [hq]; ring
      _ ≤ r := by rw [hr]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)
  have hΛ : ∀ z ∈ S.ℓ.treatedBox S.ops X, ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, 3 * (C.M * C.R n * C.L ^ n) ≤ dinf z w := fun z hz w hw ↦ by
    obtain ⟨y, hy, h⟩ := hnear₀ w hw
    have h₁ : 10 * (C.M * C.R n * C.L ^ n) ≤ dinf z y - 1 := (S.A.h𝒳 X hX).distGE_treatedBox_compl z hz y (mem_compl.2 hy)
    have h₂ := dinf_triangle z w y
    rw [← hq] at h
    rw [← hr] at h₁ ⊢
    omega
  have hdeep : ∀ x ∈ (C.pi S.n S.ℓ.ord_le).unionSites X₀, ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ S.n < dinf w x := fun x hx w hw ↦ by
    have h₁ : 1 * (C.pi S.n S.ℓ.ord_le).side ≤ dinf x w - 1 := CubeGrid.distGE_unionSites_shrink (C.pi S.n S.ℓ.ord_le) X 1 x (hX₀e ▸ hx) w (mem_compl.2 hw)
    rw [C.pi_side S.ℓ.ord_le] at h₁
    change 1 * (C.M * C.L ^ n) ≤ _ at h₁
    have h₂ : (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ n = 4 * e + 2 * p := by
      rw [he', hp]
      ring
    change (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ n < _
    rw [h₂, dinf_comm w x]
    rw [← hq] at h₁
    omega
  obtain ⟨g, κ, 𝔡, k, hg, hg₁, hmv, hint⟩ := Hcmp L V hpt hV (hcl.mono (min_le_left _ _)) X hX hXY X₀ hX₀ hΛ hdeep
  have hcomp := hpt.component X hX hXY
  rw [K.hKd] at hcomp
  have hXs' := S.A.h𝒳 X hX
  obtain ⟨Wd, hWd⟩ : ∃ Wd : ComplexData N C.toScales, Wd = hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages V.args.config n)) ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex := ⟨_, rfl⟩
  obtain ⟨Af, hAf⟩ : ∃ Af : StageForms N C n S.ops, Af = ((S.v Complex.I).f X).starForms S.ℓ X := ⟨_, rfl⟩
  rw [← hWd, ← hAf] at hmv
  have hlast : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hXs'.stageLocalSeq S.A.hL S.A.𝔫 S.ops.depth).layerBonds i hi) ((S.A.centre.label X).data.toComplex i) S.ς (Wd i) := fun i hi ↦ by
    rw [hWd]
    exact hcomp.last_move i hi
  have hcoord : ∀ (m : ℕ) (hm : S.old + m < n), G.IsMoveOn ((hXs'.stageLocalSeq S.A.hL S.A.𝔫 m).layerBonds (S.old + m) (hm.trans_le S.ℓ.ord_le).le) (hXs'.pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) Wd (fun _ _ ↦ 0) m (S.old + m)) (K.Cς * a.ε n)
      (hXs'.pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) Wd Af m (S.old + m)) := fun m hm ↦ by
    rw [hWd, hAf]
    exact hcomp.coord_move m hm
  have hlab : V.args.labelData X = hXs'.pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) Wd Af 0 := by
    rw [hWd, hAf]
    exact hpt.labelData X hX hXY
  have hρ₀ : ∀ i, 0 ≤ S.Φ.ρ.ρ₀ i := S.hΦ.valid.ρ₀_nonneg
  have hltn : S.old < n := S.lt
  have hnk : n ≤ C.k := S.ℓ.ord_le
  have hCL : C.L = B.L := S.hCL
  have hε₀ : 0 < a.ε n := hεpos n hnk
  have hCςK := K.hCς
  have hD₁K := hD₁ K
  have hβK := hβ K
  have hβ'K := hβ'₀ K
  have hdep : S.old + S.ops.depth = n := Nat.sub_add_cancel hXs'.isActive.depth_lt.le
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have h𝔱 : S.A.𝔫.UsesMeanTransports := by
    rw [S.h𝔫]
    exact S.hmean
  have he : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.one_le_eMc
  have heM := S.A.𝔫.eMc_add_two_le
  -- the smallness of the sizes
  have hsm {x s : ℝ} (hx : 0 ≤ x) (hxS : x ≤ Sg K) (hs : s ≤ μ / Sg K) : x * s ≤ μ :=
    (mul_le_mul_of_nonneg_left hs hx).trans ((mul_le_mul_of_nonneg_right hxS (div_pos hμ₀ (hSg₀ K)).le).trans (mul_div_cancel₀ _ (hSg₀ K).ne').le)
  have hρnn := hρn n le_rfl
  have hu₁ : D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n) ≤ 1 / 256 := by
    have h₁ := hsm (x := 8 * D₁ K) (by linarith only [hD₁K]) (by rw [hSg]; linarith only [hCςK, kk₁ K]) hεn
    have h₂ := hsm (x := 8 * D₁ K) (by linarith only [hD₁K]) (by rw [hSg]; linarith only [hCςK, kk₁ K]) hρnn.1.2
    linarith only [h₁, h₂, hμ₁]
  have huG : 4 * (D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n)) ≤ rG := by
    have h₁ := hsm (x := 8 * D₁ K) (by linarith only [hD₁K]) (by rw [hSg]; linarith only [hCςK, kk₁ K]) hεn
    have h₂ := hsm (x := 8 * D₁ K) (by linarith only [hD₁K]) (by rw [hSg]; linarith only [hCςK, kk₁ K]) hρnn.1.2
    linarith only [h₁, h₂, hμG]
  -- the profile of the layers
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ i, P i = 2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i := ⟨_, fun _ ↦ rfl⟩
  have hP₀ (i : ℕ) : 0 ≤ P i := hP i ▸ mul_nonneg (by positivity) (hρ₀ i)
  have hPρ (i : ℕ) : P i ≤ S.Φ.ρ.ρ₀ i := hP i ▸ mul_le_of_le_one_left (hρ₀ i) (pow_le_one₀ (by norm_num) (by norm_num))
  simp only [← hP] at hint Hlay ⊢
  -- the domain of the comparison
  obtain ⟨D', hD'⟩ : ∃ D', D' = S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X₀) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset (Site C.size), W = (C.pi S.n S.ℓ.ord_le).unionSites X₀ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) := ⟨_, rfl⟩
  rw [← hD', ← hW] at hmv
  rw [← hD'] at hint
  obtain ⟨gc, hgc⟩ : ∃ gc : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, gc = D'.cellGauge g := ⟨_, rfl⟩
  rw [← hgc] at hmv
  have hΩ' (i : ℕ) : D'.Ω i ⊆ (S.A.h𝒳.chainOldSeq S.A.hL).Ω i := by
    rw [hD']
    exact (DomainSeq.localisedSeq_Ω_subset i).trans (S.A.h𝒳.chainOuterSeq_Ω_subset_chainOldΩ S.A.hL S.A.𝔫.toBoundaryParams.M₁_le heM i)
  -- the transformation of the comparison, which is `1` except next to `𝒲₂`
  have hcell (x : Site C.size) (hx : x ∈ W) : gc x ∈ G.complexified ∧ ∃ u, 0 ≤ u ∧ ‖(gc x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * u ∧ u ≤ D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n) ∧
      (S.ℓ.toDomainSeq.spacingAt x ≤ (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x → S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * u ≤ D₁ K * a.ε n + D₁ K * (β K / (16 * (D₁ K + 1)) * P (S.ℓ.toDomainSeq.toDomSeq.sc x))) := by
    obtain ⟨l, hl, hln, hle⟩ := hg (SmallFieldBlocks.bc D'.toDomSeq x)
    have hval : gc x = expU (Complex.I • l) := by
      rw [hgc]
      exact hle
    refine ⟨by rw [hval]; exact expU_mem_complexified B.hG hl, ?_⟩
    by_cases hb : SmallFieldBlocks.bc D'.toDomSeq x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old))
    swap
    · have h₁ : gc x = 1 := by
        rw [hgc]
        exact hg₁ _ hb
      refine ⟨0, le_rfl, by rw [h₁, Units.val_one, sub_self, norm_zero, mul_zero], mul_nonneg hD₁K.le (add_nonneg hε₀.le (hρ₀ n)), fun _ ↦ ?_⟩
      rw [mul_zero]
      exact add_nonneg (mul_nonneg hD₁K.le hε₀.le) (mul_nonneg hD₁K.le (mul_nonneg (hτ K).le (hP₀ _)))
    · -- next to `𝒲₂` the old sequence has the scale `h`
      have hr₁ : C.spacing S.old / C.spacing n ≤ 1 := (div_le_one (C.spacing_pos n)).2 (C.toScales.spacing_monotone hltn.le)
      have hr₀ : 0 ≤ C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n := mul_nonneg (div_nonneg (C.spacing_pos _).le (C.spacing_pos n).le) (hρ₀ n)
      have hu : D₁ K * (a.ε n + C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n) ≤ D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_left (hρ₀ n) hr₁) _) hD₁K.le
      refine ⟨D₁ K * (a.ε n + C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n), mul_nonneg hD₁K.le (add_nonneg hε₀.le hr₀), ?_, hu, fun hsp ↦ ?_⟩
      · have h₁ : ‖Complex.I • l‖ ≤ D₁ K * (a.ε n + C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n) := by
          rw [norm_smul, Complex.norm_I, one_mul]
          exact hln
        have h₂ := (norm_expU_sub_one_le (Complex.I • l)).1
        have h₃ := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := ‖Complex.I • l‖) (by rw [abs_of_nonneg (norm_nonneg _)]; linarith only [h₁, hu, hu₁]))
        rw [abs_of_nonneg (norm_nonneg _)] at h₃
        rw [hval]
        linarith only [h₁, h₂, h₃]
      · have hsc : D'.toDomSeq.sc x ≤ S.old := by
          rw [← SmallFieldBlocks.sc_bc D'.toDomSeq x]
          exact le_trans (((S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq.mem_iff _ _).1 (hΩ' _ (D'.toDomSeq.mem_sc _)))
            (S.A.h𝒳.sc_chainOldSeq_le_of_mem_siteNbhd S.A.hL heM (siteNbhd_mono subset_rfl (by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)) hb)).2
        obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hb
        have h₁ : dinf x (SmallFieldBlocks.bc D'.toDomSeq x) ≤ C.L ^ S.old := (SmallFieldBlocks.dinf_bc_lt D'.toDomSeq x).le.trans (Nat.pow_le_pow_right C.L_pos hsc)
        have h₂ := dinf_triangle x (SmallFieldBlocks.bc D'.toDomSeq x) w
        have h₃ : 1 * C.L ^ S.old ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ C.L_pos)
        have h₀ : dinf (SmallFieldBlocks.bc D'.toDomSeq x) w ≤ 5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) := hxw
        have h₃' : dinf x w ≤ 9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) := by omega
        have h₄ : x ∈ S.ℓ.chainNbhd S.ops S.ξ.treated 3 := S.A.h𝒳.siteNbhd_chainNbhd_subset_chainNbhd S.A.hL heM (mem_siteNbhd.2 ⟨w, hw, h₃'⟩)
        have h₅ : x ∉ S.ℓ.chainNbhd S.ops S.ξ.treated 1 := fun h ↦ mem_compl.1 (mem_inter.1 (mem_inter.1 (hW ▸ hx)).2).1 (chainNbhd_mono (by norm_num) h)
        have h₆ : (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x = C.spacing S.old := congrArg C.spacing (S.A.h𝒳.sc_chainOldSeq_eq S.A.hL h₄ h₅)
        have h₇ : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.old := by
          by_contra h
          have h₈ : C.spacing (S.old + 1) ≤ S.ℓ.toDomainSeq.spacingAt x := C.toScales.spacing_monotone (not_le.1 h)
          rw [C.toScales.spacing_succ] at h₈
          rw [h₆] at hsp
          have h₉ : (28 : ℝ) ≤ C.L := by exact_mod_cast S.A.hL
          have h₁₀ := mul_le_mul_of_nonneg_right h₉ (C.spacing_pos S.old).le
          linarith only [h₈, hsp, h₁₀, C.spacing_pos S.old]
        have h₈ := Hlay ⟨X, hX⟩ (S.ℓ.toDomainSeq.toDomSeq.sc x) (h₇.trans hXs'.isActive.oldOrder_lt_baseOrder.le)
        have h₉ : S.ℓ.toDomainSeq.spacingAt x / C.spacing S.old * (C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n) = C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x) / C.spacing n * S.Φ.ρ.ρ₀ n := by
          rw [← mul_assoc, div_mul_div_cancel₀ (C.spacing_pos _).ne']
          rfl
        have h₁₀ : S.ℓ.toDomainSeq.spacingAt x / C.spacing S.old ≤ 1 := (div_le_one (C.spacing_pos _)).2 (h₆ ▸ hsp)
        rw [h₆]
        have h₁₁ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left hε₀.le h₁₀) (h₉.le.trans h₈)) hD₁K.le
        linarith only [h₁₁]
  -- the product of the two transformations
  have hprod (x : Site C.size) (hx : x ∈ W) (hxi : ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, C.M * C.R n * C.L ^ n < dinf x w) : k x * gc x ∈ G.complexified ⊔ G.carrier ∧ ∃ ϑ, 0 ≤ ϑ ∧ ‖((k x * gc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϑ ∧
      ϑ ≤ 4 * (D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n)) ∧ S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * ϑ ≤ 2 * (β' K * P (S.ℓ.toDomainSeq.toDomSeq.sc x) + D₁ K * a.ε n) + 2 * (D₁ K * a.ε n + D₁ K * (β K / (16 * (D₁ K + 1)) * P (S.ℓ.toDomainSeq.toDomSeq.sc x))) := by
    obtain ⟨hgm, u, hu₀, hgu, huD, hur⟩ := hcell x hx
    obtain ⟨hκ₀, hκ₁, -, hsp, hκ₂⟩ := hint x hxi
    have hk : ‖(k x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κ x := (le_add_of_nonneg_left (mul_nonneg (C.spacing_pos _).le (norm_nonneg _))).trans (hmv.size_le x hx)
    refine ⟨(le_sup_left : G.complexified ≤ G.complexified ⊔ G.carrier) (mul_mem (hmv.gauge_mem_complexified x) hgm), 2 * κ x + 2 * u, by linarith only [hκ₀, hu₀], ?_, by linarith only [hκ₁, huD], ?_⟩
    · have e : ((k x * gc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 = ((k x : Matrix (Fin N) (Fin N) ℂ) - 1) * ((gc x : Matrix (Fin N) (Fin N) ℂ) - 1) + ((k x : Matrix (Fin N) (Fin N) ℂ) - 1) + ((gc x : Matrix (Fin N) (Fin N) ℂ) - 1) := by
        rw [Units.val_mul]
        noncomm_ring
      have h₁ : ‖((k x : Matrix (Fin N) (Fin N) ℂ) - 1) * ((gc x : Matrix (Fin N) (Fin N) ℂ) - 1)‖ ≤ κ x * 1 := (norm_mul_le _ _).trans (mul_le_mul hk (hgu.trans (by linarith only [huD, hu₁])) (norm_nonneg _) hκ₀)
      rw [e]
      exact (norm_add₃_le).trans (by linarith only [h₁, hk, hgu])
    · have h₁ := hur hsp
      have e : S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * (2 * κ x + 2 * u) = 2 * (S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * κ x) + 2 * (S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * u) := by ring
      rw [e]
      linarith only [h₁, hκ₂]
  classical
  refine ⟨fun x ↦ if x ∈ W ∧ (∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, C.M * C.R n * C.L ^ n < dinf x w) then k x * gc x else 1, fun x ↦ ?_, fun m hm b hb hbℓ hbi hbo ↦ ?_⟩
  · -- the logarithm of the transformation
    beta_reduce
    split_ifs with h
    · obtain ⟨hmem, ϑ, hϑ₀, hϑ, hϑD, hϑr⟩ := hprod x h.1 h.2
      obtain ⟨l, hl, hln, hle⟩ := Hlog (u := k x * gc x) (ϑ := ϑ) hϑ₀ (hϑD.trans huG) hmem hϑ
      refine ⟨l, hl, hln.trans ?_, hle, fun _ ↦ ?_⟩
      · have h₁ : 8 * D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n) ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_right (by rw [hD]; linarith only [hCςK, kk₂ K]) (add_nonneg hε₀.le (hρ₀ n))
        linarith only [h₁, hϑD]
      · have h₁ := mul_le_mul_of_nonneg_left hln (div_nonneg (C.spacing_pos (S.ℓ.toDomainSeq.toDomSeq.sc x)).le (C.spacing_pos ((S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq.sc x)).le)
        have h₂ : 16 * (D₁ K * (β K / (16 * (D₁ K + 1)))) ≤ β K := by
          have h₃ : 16 * (D₁ K + 1) * (β K / (16 * (D₁ K + 1))) = β K := mul_div_cancel₀ _ (by linarith only [hD₁K])
          linarith only [h₃, (hτ K).le]
        have h₃ := mul_le_mul_of_nonneg_right h₂ (hP₀ (S.ℓ.toDomainSeq.toDomSeq.sc x))
        have h₄ := mul_le_mul_of_nonneg_right (hβ'₂ K) (hP₀ (S.ℓ.toDomainSeq.toDomSeq.sc x))
        have h₅ : 8 * D₁ K * a.ε n ≤ D K * a.ε n := mul_le_mul_of_nonneg_right (by rw [hD]; linarith only [hCςK, kk₂ K]) hε₀.le
        have h₆ := mul_nonneg hβK.le (hP₀ (S.ℓ.toDomainSeq.toDomSeq.sc x))
        change S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * ‖l‖ ≤ S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * (2 * ϑ) at h₁
        linarith only [h₁, hϑr, h₃, h₄, h₅, h₆]
    · refine ⟨0, (G.lieCSubmodule B.hG).zero_mem, ?_, by rw [smul_zero, expU_zero], fun _ ↦ ?_⟩
      · rw [norm_zero]
        exact mul_nonneg (hD₀ K).le (add_nonneg hε₀.le (hρ₀ n))
      · rw [norm_zero, mul_zero]
        exact add_nonneg (mul_nonneg hβK.le (hP₀ _)) (mul_nonneg (hD₀ K).le hε₀.le)
  · -- the rows of the stage bonds
    have hj : S.old + m ≤ C.k := (hm.trans_le S.ℓ.ord_le).le
    have hjn : S.old + m < n := hm
    obtain ⟨hi₁, hi₂⟩ := Scales.mem_bondsWithin.1 hbi
    obtain ⟨ho₁, ho₂⟩ := Scales.mem_bondsWithin.1 hbo
    have hXY₁ : S.ℓ.componentInterior X ⊆ (C.pi S.n S.ℓ.ord_le).unionSites X := componentInterior_subset X
    -- the blocks of the bond
    have hcX : C.bondCells hj b ⊆ S.ℓ.componentInterior X := C.bondCells_subset hj ((isUnion_cells_componentInterior X 1).of_dvd (Scales.cells_side_dvd_cells hj S.ℓ.ord_le hm.le)) hi₁ hi₂
    have hcs : C.bondCells hj b ⊆ S.ℓ.linkSupport := Label.bondCells_subset_linkSupport_of_mem_layerBonds S.A.hL hbℓ (Scales.mem_bondsWithin.2 ⟨(mem_inter.1 (mem_inter.1 ho₁).2).2, (mem_inter.1 (mem_inter.1 ho₂).2).2⟩)
    have hfar (x : Site C.size) (hx : x ∈ C.bondCells hj b) : x ∉ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) :=
      S.A.h𝒳.notMem_siteNbhd_of_mem_stageFineBonds S.A.hL he heM hX hm hb hbℓ hx (hXY₁ (hcX hx))
    have hcout (x : Site C.size) (hx : x ∈ C.bondCells hj b) : x ∈ S.ℓ.chainOuterRegion S.ops S.ξ.treated := mem_compl.2 fun h ↦ hfar x hx (subset_siteNbhd _ _ h)
    -- the stages lie far inside the component
    have hend : ∃ x₀ ∈ C.bondCells hj b, x₀ ∈ S.ℓ.componentInterior X 2 := by
      have h := hXs'.stageDomain_subset_componentInterior_two (Nat.le_add_right S.old m) hm
      rcases Scales.mem_bondsMeeting.1 (mem_sdiff.1 hb).1 with h₁ | h₁
      · exact ⟨_, C.centre_mem_bondCells_left hj b, h h₁⟩
      · exact ⟨_, C.centre_mem_bondCells_right hj b, h h₁⟩
    have hcd (x : Site C.size) (hx : x ∈ C.bondCells hj b) (y' : Site C.size) (hy' : y' ∉ (C.pi S.n S.ℓ.ord_le).unionSites X) : 2 * r < dinf x y' + 2 * p := by
      obtain ⟨x₀, hx₀, hx₀'⟩ := hend
      have h₁ : 2 * (C.M * C.R n * C.L ^ n) ≤ dinf x₀ y' - 1 := distGE_componentInterior X 2 x₀ hx₀' y' (mem_compl.2 hy')
      have h₂ : dinf x₀ x ≤ 2 * C.L ^ (S.old + m) := Scales.dinf_le_two_mul_of_mem_bondCells hx₀ hx
      have h₃ : C.L ^ (S.old + m) ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hm.le
      have h₄ := dinf_triangle x₀ x y'
      have h₅ : 0 < r := by omega
      rw [← hr] at h₁
      rw [← hp] at h₃
      omega
    have hcI (x : Site C.size) (hx : x ∈ C.bondCells hj b) : ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, C.M * C.R n * C.L ^ n < dinf x w := fun w hw ↦ by
      obtain ⟨y', hy', h⟩ := hnear₀ w hw
      have h₁ := hcd x hx y' hy'
      have h₂ := dinf_triangle x w y'
      rw [← hq] at h
      rw [← hr]
      omega
    have hcX₀ (x : Site C.size) (hx : x ∈ C.bondCells hj b) : x ∈ (C.pi S.n S.ℓ.ord_le).unionSites X₀ := by
      by_contra h
      have h₁ := hcI x hx x h
      rw [dinf_self] at h₁
      exact Nat.not_lt_zero _ h₁
    have hcW : C.bondCells hj b ⊆ W := fun x hx ↦ hW ▸ mem_inter.2 ⟨hcX₀ x hx, mem_inter.2 ⟨hcout x hx, hcs hx⟩⟩
    have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM := C.two_mul_L_le_mul_pow_eM
    have hcΩ : C.bondCells hj b ⊆ S.ℓ.toDomainSeq.Ω (S.old + m - 1) := S.ℓ.toDomainSeq.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hj (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hbℓ).1)
    obtain ⟨T', hT'⟩ : ∃ T' : Finset (Site C.size), T' = {x ∈ S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) | ∀ w ∉ S.Y₂, 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.n) + 3 * C.L ^ S.n < dinf x w} := ⟨_, rfl⟩
    have hcO : C.bondCells hj b ⊆ T' ∩ S.ℓ.toDomainSeq.Ω (S.old + m - 1) := fun x hx ↦ by
      refine mem_inter.2 ⟨hT' ▸ mem_filter.2 ⟨mem_inter.2 ⟨hXY (hXY₁ (hcX hx)), mem_inter.2 ⟨hcout x hx, hcs hx⟩⟩, fun w hw ↦ ?_⟩, hcΩ hx⟩
      have h₁ := hcd x hx w fun h ↦ hw (hXY h)
      change 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < _
      rw [← he', ← hp]
      omega
    -- the two ends of the bond
    have hW₁ : (C.cells (S.old + m) hj).centre b.2 ∈ W ∧ (∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, C.M * C.R n * C.L ^ n < dinf ((C.cells (S.old + m) hj).centre b.2) w) := ⟨hcW (C.centre_mem_bondCells_left hj b), hcI _ (C.centre_mem_bondCells_left hj b)⟩
    have hW₂ : (C.cells (S.old + m) hj).centre (b.2 + unit _ b.1) ∈ W ∧ (∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X₀, C.M * C.R n * C.L ^ n < dinf ((C.cells (S.old + m) hj).centre (b.2 + unit _ b.1)) w) := ⟨hcW (C.centre_mem_bondCells_right hj b), hcI _ (C.centre_mem_bondCells_right hj b)⟩
    -- the profile in the layer of a block
    have hPj (i : ℕ) (hi : S.old + m - 1 ≤ i) (hin : i ≤ n) : 0 ≤ C.spacing (S.old + m) / C.spacing i ∧ C.spacing (S.old + m) / C.spacing i ≤ B.L ∧ C.spacing (S.old + m) / C.spacing i * P i ≤ B.L * P (S.old + m) := by
      refine ⟨div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le, ?_⟩
      rcases Nat.lt_or_ge i (S.old + m) with h | h
      · have h₁ : S.old + m = i + 1 := by omega
        have h₂ : C.spacing (S.old + m) / C.spacing i = B.L := by rw [h₁, C.toScales.spacing_succ, mul_div_cancel_right₀ _ (C.spacing_pos i).ne', hCL]
        have h₃ : P i ≤ P (S.old + m) := by
          rw [hP, hP]
          exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (hρm i (S.old + m) h.le) (hρ₀ i) (by positivity)
        rw [h₂]
        exact ⟨le_rfl, mul_le_mul_of_nonneg_left h₃ hBL₀.le⟩
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
        have h₁ : C.spacing (S.old + m) / C.spacing (S.old + m + q) = ((C.L : ℝ) ^ q)⁻¹ := by rw [C.spacing_div_spacing_eq_inv_pow (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        have h₂ : S.Φ.ρ.ρ₀ (S.old + m + q) ≤ 2 ^ q * S.Φ.ρ.ρ₀ (S.old + m) := by
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · simp
          · have h₃ := S.hΦ.valid.growth₀ (S.old + m) (S.old + m + q) (by omega)
            rw [Nat.add_sub_cancel_left] at h₃
            have h₄ : 0 ≤ (2 : ℝ) ^ q * S.Φ.ρ.ρ₀ (S.old + m) := mul_nonneg (by positivity) (hρ₀ _)
            linarith only [h₃, h₄]
        have h₃ : (2 : ℝ)⁻¹ ^ (n - (S.old + m + q)) = 2 ^ q * 2⁻¹ ^ (n - (S.old + m)) := by
          rw [show n - (S.old + m) = q + (n - (S.old + m + q)) by omega, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
        have h₄ : P (S.old + m + q) ≤ 4 ^ q * P (S.old + m) := by
          rw [hP, hP, h₃]
          have h₅ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2 : ℝ) ^ q * 2⁻¹ ^ (n - (S.old + m)) by positivity)
          have h₆ : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
          rw [h₆]
          linarith only [h₅]
        have h₅ : (4 : ℝ) ^ q ≤ (C.L : ℝ) ^ q := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by have := S.A.hL; omega : 4 ≤ C.L)) q
        have hLq : (0 : ℝ) < (C.L : ℝ) ^ q := pow_pos (hCL ▸ hBL₀) q
        rw [h₁]
        refine ⟨(inv_le_one_of_one_le₀ (one_le_pow₀ (hCL ▸ hBL))).trans hBL, ?_⟩
        calc ((C.L : ℝ) ^ q)⁻¹ * P (S.old + m + q) ≤ ((C.L : ℝ) ^ q)⁻¹ * ((C.L : ℝ) ^ q * P (S.old + m)) := mul_le_mul_of_nonneg_left (h₄.trans (mul_le_mul_of_nonneg_right h₅ (hP₀ _))) (inv_nonneg.2 hLq.le)
          _ = 1 * P (S.old + m) := by rw [← mul_assoc, inv_mul_cancel₀ hLq.ne']
          _ ≤ B.L * P (S.old + m) := mul_le_mul_of_nonneg_right hBL (hP₀ _)
    -- the size of the form on the blocks, in the unit of the bond
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * (B.L * (β' K * P (S.old + m) + D₁ K * a.ε n)) := ⟨_, rfl⟩
    have ht₀ : 0 ≤ t := ht ▸ mul_nonneg zero_le_two (mul_nonneg hBL₀.le (add_nonneg (mul_nonneg hβ'K.le (hP₀ _)) (mul_nonneg hD₁K.le hε₀.le)))
    have hform (x : Site C.size) (hx : x ∈ C.bondCells hj b) (μ : Fin 4) : C.spacing (S.old + m) * ‖𝔡 μ x‖ ≤ B.L * (β' K * P (S.old + m) + D₁ K * a.ε n) := by
      obtain ⟨hκ₀, -, hsp, -, hκ₂⟩ := hint x (hcI x hx)
      have h₁ : D'.spacingAt x * ‖𝔡 μ x‖ ≤ κ x := (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ 𝔡 μ x) μ) (D'.spacingAt_pos x).le).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (hmv.size_le x (hcW hx)))
      have h₂ : (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x = D'.spacingAt x := hsp fun h ↦ hfar x hx (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) h)
      have hsc₁ : S.old + m - 1 ≤ S.ℓ.toDomainSeq.toDomSeq.sc x := (S.ℓ.toDomainSeq.toDomSeq.mem_iff _ _).1 (S.ℓ.toDomainSeq.mem_toDomSeq_Ω.2 (hcΩ hx))
      have hsc₂ : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ n := DomainSeq.sc_le_of_notMem (by have h : S.ℓ.toDomainSeq.Ω (n + 1) = ∅ := S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self; rw [h]; exact notMem_empty x)
      obtain ⟨r₁, r₂, r₃⟩ := hPj _ hsc₁ hsc₂
      rw [h₂] at hκ₂
      have h₃ : C.spacing (S.old + m) * ‖𝔡 μ x‖ = C.spacing (S.old + m) / C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x) * (S.ℓ.toDomainSeq.spacingAt x / D'.spacingAt x * (D'.spacingAt x * ‖𝔡 μ x‖)) := by
        have e₁ : S.ℓ.toDomainSeq.spacingAt x = C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x) := rfl
        rw [e₁]
        have e₂ := (D'.spacingAt_pos x).ne'
        have e₃ := (C.spacing_pos (S.ℓ.toDomainSeq.toDomSeq.sc x)).ne'
        field_simp
      have h₄ : S.ℓ.toDomainSeq.spacingAt x / D'.spacingAt x * (D'.spacingAt x * ‖𝔡 μ x‖) ≤ β' K * P (S.ℓ.toDomainSeq.toDomSeq.sc x) + D₁ K * a.ε n := (mul_le_mul_of_nonneg_left h₁ (div_nonneg (S.ℓ.toDomainSeq.spacingAt_pos x).le (D'.spacingAt_pos x).le)).trans hκ₂
      rw [h₃]
      refine (mul_le_mul_of_nonneg_left h₄ r₁).trans ?_
      have h₅ := mul_le_mul_of_nonneg_left r₃ hβ'K.le
      have h₆ := mul_le_mul_of_nonneg_right r₂ (mul_nonneg hD₁K.le hε₀.le)
      linarith only [h₅, h₆]
    -- the smallness of the form
    have hts : (Kr + 1) * t ≤ μ := by
      have h₁ : t ≤ 2 * B.L * (β' K + D₁ K) * (μ / Sg K) := by
        have h₂ := mul_le_mul_of_nonneg_left ((hPρ (S.old + m)).trans (hρn (S.old + m) hjn.le).1.2) hβ'K.le
        have h₃ := mul_le_mul_of_nonneg_left hεn hD₁K.le
        have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (show 0 ≤ 2 * (B.L : ℝ) by linarith only [hBL₀])
        rw [ht]
        linarith only [h₄]
      refine (mul_le_mul_of_nonneg_left h₁ hKr₁.le).trans ?_
      rw [← mul_assoc]
      exact hsm (kk₁ K) (by rw [hSg]; linarith only [hCςK, hD₁K]) le_rfl
    have htρ : t ≤ ρr := (le_mul_of_one_le_left ht₀ (by linarith only [hKr])).trans (hts.trans hμρ)
    have hKt : Kr * t ≤ 1 / 64 := by linarith only [hts, hμ₁, ht₀]
    have hδ : K.Cς * a.ε n ≤ 1 / 64 := (hsm hCςK (by rw [hSg]; linarith only [kk₁ K, hD₁K]) hεn).trans hμ₁
    -- the second configuration over the gauge field of the centre
    obtain ⟨Bf, hBf⟩ := (hcl.mono (min_le_right _ _)).chart_far T' (hT' ▸ filter_subset _ _) (fun x hx ↦ (mem_filter.1 (hT' ▸ hx)).2)
    have hbase₀ : IsComplexMoveOn (S := C.toScales) G (ρr / ((B.L : ℝ) + 1) ^ 2) (ρr / ((B.L : ℝ) + 1) ^ 2) (C.spacing (S.old + m - 1)) (C.bondCells hj b) S.centre.base Bf 0 (V.k₂) (V.config₂) :=
      (hBf (S.old + m - 1) ((Nat.sub_le _ _).trans hj)).mono hcO le_rfl le_rfl
    obtain ⟨H₀, hbase⟩ : ∃ H₀ : Form1 N C.size, IsComplexMoveOn G ρr ρr (C.spacing (S.old + m)) (C.bondCells hj b) S.centre.base Bf H₀ (V.k₂) (V.config₂) := by
      rcases Nat.eq_zero_or_pos (S.old + m) with h | h
      · have h₁ : ρr / ((B.L : ℝ) + 1) ^ 2 ≤ ρr := div_le_self hρr.le (one_le_pow₀ (by linarith only [hBL₀]))
        have h₂ : S.old + m - 1 = S.old + m := by omega
        rw [h₂] at hbase₀
        exact ⟨_, hbase₀.mono subset_rfl h₁ h₁⟩
      · have h₂ : S.old + m - 1 + 1 = S.old + m := Nat.sub_add_cancel h
        rw [← hCL] at hbase₀
        have h₃ := IsComplexMoveOn.succ (S := C.toScales) B.hG hρr.le (i := S.old + m - 1) hbase₀
        rw [h₂] at h₃
        exact ⟨_, h₃⟩
    -- the form before the transformation of the comparison
    obtain ⟨H', hH'⟩ : ∃ H' : Form1 N C.size, H' = AdF1 (fun x ↦ (gc x)⁻¹) 𝔡 := ⟨_, rfl⟩
    have hV : IsComplexMoveOn G ρr t (C.spacing (S.old + m)) (C.bondCells hj b) S.centre.base Bf H' (V.k₂) (V.config₂) := by
      refine ⟨hbase.plaq_le, hbase.eqOn, hbase.base_le, fun d hd ↦ ?_, hbase.gauge_mem, hbase.gauge_le⟩
      have hx := (mem_bondsIn.1 hd).1
      obtain ⟨hgm, u, hu₀, hgu, huD, -⟩ := hcell d.2 (hcW hx)
      have h₁ := (norm_Ad_le_two_of_near (hgu.trans (by linarith only [huD, hu₁])) (𝔡 d.1 d.2)).2
      rw [hH']
      refine ⟨GaugeGroup.Ad_mem_lieC_of_mem_sup B.hG (inv_mem ((le_sup_left : G.complexified ≤ G.complexified ⊔ G.carrier) hgm)) (hmv.mem_lieC d.1 d.2), ?_⟩
      have h₂ := mul_le_mul_of_nonneg_left h₁ (C.spacing_pos (S.old + m)).le
      have h₃ := hform d.2 hx d.1
      change C.spacing (S.old + m) * ‖Ad (gc d.2)⁻¹ (𝔡 d.1 d.2)‖ ≤ t
      rw [ht]
      linarith only [h₂, h₃]
    have hU : EqOnBondsIn (C.bondCells hj b) (hXs'.pairMinimiser S.A.hL S.A.𝔫 (S.A.centre.label X) S.ops.depth Wd)
        ((moveC (V.config₂) (((C.spacing 0 : ℝ) : ℂ) • H')).gauge fun x ↦ k x * gc x) := fun d hd ↦ by
      have h₁ := hmv.eq_gauge_moveC d (bondsIn_mono hcW hd)
      rw [Label.IsSmallOld.pairLabelConfig, hXs'.pairLabelData_of_not_lt S.A.hL S.A.𝔫 (S.A.centre.label X) (not_lt.2 hdep.ge)] at h₁
      have e : 𝔡 = AdF1 gc H' := by rw [hH', adF1_adF1_inv]
      rw [h₁, e, DomainSeq.moveC_gauge_smul_adF1, Config.gauge_gauge]
      rfl
    -- the configuration of the stage at the coordinates zero
    have hy₀ : 0 < (K.Cς + 1) * (a.ε n + S.Φ.ρ.ρ₀ n) := mul_pos (by linarith only [hCςK]) (by linarith only [hε₀, hρ₀ n])
    have hyε : K.Cς * a.ε n ≤ (K.Cς + 1) * (a.ε n + S.Φ.ρ.ρ₀ n) := by
      have h₁ := mul_nonneg hCςK (hρ₀ n)
      linarith only [h₁, hε₀, hρ₀ n]
    have hmd : m + 1 ≤ S.ops.depth := by omega
    have hUN : ∀ d ∈ bondsIn ((C.pi S.n S.ℓ.ord_le).unionSites X), hXs'.pairLabelConfig S.A.hL S.A.𝔫 (S.A.centre.label X) Wd
        (fun _ _ ↦ 0) (m + 1) d.1 d.2 = hXs'.pairMinimiser S.A.hL S.A.𝔫 (S.A.centre.label X) S.ops.depth Wd d.1 d.2 := by
      have hςs : S.ς ≤ (K.Cς + 1) * (a.ε n + S.Φ.ρ.ρ₀ n) := by
        have h₁ : S.ς ≤ K.Cς * S.Φ.ρ.ρ₀ n := S.hς
        have h₄ : 0 ≤ K.Cς * a.ε n := mul_nonneg hCςK hε₀.le
        linarith only [h₁, h₄, hε₀, hρ₀ n]
      refine (hc K).2 ⟨hMc, hεc⟩ hS h𝔱 (hX := hXs') (Z := S.A.centre.label X) (by rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]; exact hcomp.regularCentre) hy₀ (Hdep ⟨X, hX⟩) (fun m' hm' ↦ ?_) (fun i hi ↦ (hlast i hi).mono subset_rfl hςs) (m + 1) hmd
      exact (hcomp.coord_le m' hm').trans ((mul_le_mul_of_nonneg_left (hεm (S.old + m') n (Nat.le_of_lt hm') hnk) hCςK).trans hyε)
    obtain ⟨hwm, ϑ, hϑ₀, hϑ, hϑD, -⟩ := hprod _ hW₁.1 hW₁.2
    obtain ⟨Y₀, hY₀, hY₀n, hY₀e⟩ := Hrow hCL (X := X) (P := S.op n) hXs' S.A.hL S.A.𝔫 (S.A.centre.label X) (A := Af) (m := m) hm hb hbℓ hbi (δ := K.Cς * a.ε n) (t := t) hδ
      (hcoord m hm) hUN ht₀ htρ hKt hV hU hwm fun Y ↦ (norm_Ad_le_two_of_near (hϑ.trans (by linarith only [hϑD, hu₁])) Y).1
    refine ⟨Y₀, hY₀, hY₀n.trans ?_, ?_⟩
    · have h₁ : 2 * (Kr * t) ≤ β K * P (S.old + m) + 4 * (Kr + 1) * B.L * D₁ K * a.ε n := by
        have h₂ := mul_le_mul_of_nonneg_right (hβ'₁ K).le (hP₀ (S.old + m))
        have h₃ : 0 ≤ (Kr + 1) * B.L * β' K * P (S.old + m) := mul_nonneg (mul_nonneg (mul_nonneg hKr₁.le hBL₀.le) hβ'K.le) (hP₀ _)
        have h₄ : 2 * (Kr * t) ≤ 2 * ((Kr + 1) * t) := by linarith only [ht₀]
        have e : 2 * ((Kr + 1) * t) = 4 * ((Kr + 1) * B.L * β' K * P (S.old + m)) + 4 * (Kr + 1) * B.L * D₁ K * a.ε n := by
          rw [ht]
          ring
        linarith only [h₂, h₃, h₄, e]
      have h₅ := mul_nonneg hD₁K.le hε₀.le
      rw [hD]
      linarith only [h₁, h₅]
    · rw [hlab, hY₀e]
      have hcg : ∀ (V : Config N (C.cellNum (S.old + m))) (g₁ g₂ : Site (C.cellNum (S.old + m)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), g₁ b.2 = g₂ b.2 → g₁ (b.2 + unit _ b.1) = g₂ (b.2 + unit _ b.1) → V.gauge g₁ b.1 b.2 = V.gauge g₂ b.1 b.2 := fun V g₁ g₂ h h' ↦ by
        change g₁ b.2 * V b.1 b.2 * (g₁ (b.2 + unit _ b.1))⁻¹ = g₂ b.2 * V b.1 b.2 * (g₂ (b.2 + unit _ b.1))⁻¹
        rw [h, h']
      exact congrArg (expU (Complex.I • Y₀) * ·) (hcg _ _ _ (ite_eq_left hW₁).symm (ite_eq_left hW₂).symm)

/-- **The rows of the stage bonds** (Core, `prop:third-configuration`, the comparison of `c^{(m)}_X` with the second configuration): in a component `X` in `Y₂` of an operation there is a transformation `g`, of the size `D(ε_n + ρ_{0,n})`, and of the size `β2^{-(n-i)}ρ_{0,i} + Dε_n` in the unit of the label at its sites of the
layer `i`, such that the data of the label on the bonds of the stages are the averages of the second configuration in the gauge `g`, up to rows of the size `β2^{-(n-i)}ρ_{0,i} + Dε_n`. -/
theorem forSmall_stageRows [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.SecondLink →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ z, ∃ l ∈ G.lieC, ‖l‖ ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) ∧ g z = expU (Complex.I • l) ∧
        (z ∈ S.ℓ.componentInterior X → S.ℓ.toDomainSeq.spacingAt z / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt z * ‖l‖ ≤ β K * (2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc z) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc z)) + D K * a.ε n)) ∧
      ∀ m (hm : S.old + m < S.n), ∀ b ∈ S.ℓ.stageFineBonds S.ops X (S.old + m) hm, b ∈ S.ℓ.toDomainSeq.layerBonds (S.old + m) (hm.trans_le S.ℓ.ord_le).le → b ∈ C.bondsWithin (S.old + m) (hm.trans_le S.ℓ.ord_le).le (S.ℓ.componentInterior X) →
        b ∈ C.bondsWithin (S.old + m) (hm.trans_le S.ℓ.ord_le).le (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) → ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ β K * (2⁻¹ ^ (n - (S.old + m)) * S.Φ.ρ.ρ₀ (S.old + m)) + D K * a.ε n ∧
          (S.args (y * Complex.I)).labelData X (S.old + m) b.1 b.2 = expU (Complex.I • Y₀) * (C.complexAverages (S.config₂ (y * Complex.I)) (S.old + m)).gauge (fun y ↦ g ((C.cells (S.old + m) (hm.trans_le S.ℓ.ord_le).le).centre y)) b.1 b.2 := by
  obtain ⟨ϑ, D, hϑ, hD, H⟩ := forSmall_stageRows_point B hβ
  refine ⟨D, hD, ((H.and (forSmall_hasSource B)).and (forSmall_isCloseSecond_member B hϑ)).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨⟨H, hS⟩, hC⟩ L y hy
  exact H L (L.member (y * Complex.I)) (L.isPoint_member hy) ((hS L).1 y hy) (hC L y hy)

end CoreLean.WilsonLoop

end
