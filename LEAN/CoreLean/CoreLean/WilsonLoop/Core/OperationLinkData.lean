module

public import CoreLean.WilsonLoop.Core.OperationSizes
public import CoreLean.WilsonLoop.Core.OuterOperationCharts
public import CoreLean.WilsonLoop.Core.OuterOperationCollars
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.StepArgNums
public import CoreLean.WilsonLoop.Core.StepTurnRadii
public import CoreLean.WilsonLoop.Core.OperationFields

/-!
# The third link of an operation

Core, `def:chain-pair`(ii), `lem:third-exists`, `prop:chain-membership`(iii).

* `forSmall_room`: the room of the rotations is positive and at most one.
* `forSmall_linkData`: the data of the third link are regular, its centre is the minimiser of the data, and the data near the family are moves of them.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationFamily

/-- **The room of the rotations is positive and at most one** (Core, `eq:rotation-bound`, `eq:anchor-rotation`). -/
theorem forSmall_room (B : OperationBase G) : ForSmallOperations B fun S ↦ ∀ x, 0 < S.room x ∧ S.room x ≤ 1 := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf hc _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hcρ : 0 < c := hc
  have hf₀ : 0 < f := one_pos.trans_le hf
  obtain ⟨γ₁, k₁, k₁', H₁⟩ := exists_gamma_args T (k₁ := 1) (k₂ := 1) (k₃ := 1) (Cs := 0) (c := 1 / c) (by linarith only [h₁]) h₃ (by linarith only [h₂]) one_pos one_pos one_pos le_rfl (one_div_pos.2 hcρ)
  obtain ⟨γ₂, k₂, -, H₂⟩ := exists_gamma_turn T (cθ := c) (ch := c) (cR := 1) (C₁ := 0) (C₂ := 0) (C₃ := 0) (τ := 1) (by linarith only [h₁]) (by linarith only [h₁, h₂]) hc hc one_pos le_rfl le_rfl le_rfl one_pos
  refine ⟨min γ₁ γ₂, lt_min k₁ k₂, (min_le_left _ _).trans_lt k₁', fun γ hγ hγ₅ {a C} ha n S _ _ _ x ↦ ?_⟩
  have hn : n ≤ C.k := S.ℓ.ord_le
  have hL : 4 ≤ C.L := (by norm_num : 4 ≤ 28).trans S.A.hL
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have h := S.one_le; have h' := S.lt; omega⟩
  obtain ⟨hA, -, -, hl, hle, -⟩ := H₁ γ hγ (hγ₅.trans (min_le_left _ _)) ha (Nat.lt_of_succ_le hn) (rfl : a.α₀ (m + 1) + a.α₁ (m + 1) = _)
  obtain ⟨ht, -⟩ := H₂ γ hγ (hγ₅.trans (min_le_right _ _)) ha hL
  have hpow (k : ℕ) : (0 : ℝ) < 2⁻¹ ^ k ∧ (2⁻¹ : ℝ) ^ k ≤ 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hprod {u : ℝ} (hu : 0 < u ∧ u ≤ 1) (k : ℕ) : 0 < u * 2⁻¹ ^ k ∧ u * 2⁻¹ ^ k ≤ 1 := ⟨mul_pos hu.1 (hpow k).1, mul_le_one₀ hu.2 (hpow k).1.le (hpow k).2⟩
  have hκ : 0 < C.anchorConst ∧ C.anchorConst ≤ 1 := by
    refine ⟨C.anchorConst_pos, inv_le_one_of_one_le₀ ?_⟩
    have h : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
    linarith only [h]
  have hall : ∀ u ∈ insert (S.Φ.c.rotationRadius (max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x)) * 2⁻¹ ^ (S.n - max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x)))
      ((S.ℓ.relics.filter fun q ↦ x ∈ C.relicAnchors q).image fun q ↦ C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * (2⁻¹ : ℝ) ^ (S.n - q.1)), 0 < u ∧ u ≤ 1 := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · refine hprod ?_ _
      rw [(S.hturn _).1]
      exact ⟨(ht _).1, (ht _).2.1⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
      have hq₁ : q.1 ≤ m + 1 := (S.ℓ.relic_scale q (Finset.mem_filter.1 hq).1).2
      obtain ⟨h₀, h₀', hs, -⟩ := hl q.1 hq₁
      refine hprod ?_ _
      rw [S.hanchor q.1 (hq₁.trans hn)]
      have hα : a.α₀ q.1 / f ≤ 1 / c := (div_le_self h₀.le hf).trans (by linarith only [hA, hle, hs, h₀'])
      have hρ : 0 < c * (a.α₀ q.1 / f) ∧ c * (a.α₀ q.1 / f) ≤ 1 := ⟨mul_pos hcρ (div_pos h₀ hf₀), (mul_le_mul_of_nonneg_left hα hcρ.le).trans_eq (mul_one_div_cancel hcρ.ne')⟩
      exact ⟨mul_pos hκ.1 hρ.1, mul_le_one₀ hκ.2 hρ.1.le hρ.2⟩
  exact hall _ (Finset.min'_mem _ _)

/-- **The radii at a site are positive and at most one** (Core, `eq:rotation-bound`): the radius of the rotations of the layer, and `2^{-(n-l)}ρ_{0,l}`. -/
theorem forSmall_siteRadii_pos (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ ∀ x : Site C.size, (0 < S.layerRoom x ∧ S.layerRoom x ≤ 1) ∧
    0 < 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ∧ 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ 1 := by
  have hpow (k : ℕ) : (0 : ℝ) < 2⁻¹ ^ k ∧ (2⁻¹ : ℝ) ^ k ≤ 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hturn : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ ∀ i, 0 < S.Φ.c.rotationRadius i ∧ S.Φ.c.rotationRadius i ≤ 1 := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ _ hc _ _ h₁ h₂ _ ↦ ?_⟩⟩
    obtain ⟨γ₂, k₂, k₃, H₂⟩ := exists_gamma_turn T (cθ := c) (ch := c) (cR := 1) (C₁ := 0) (C₂ := 0) (C₃ := 0) (τ := 1) (by linarith only [h₁]) (by linarith only [h₁, h₂]) hc hc one_pos le_rfl le_rfl le_rfl one_pos
    refine ⟨γ₂, k₂, k₃, fun γ hγ hγ₅ {a C} ha n S _ _ _ i ↦ ?_⟩
    have hL : 4 ≤ C.L := (by norm_num : 4 ≤ 28).trans S.A.hL
    rw [(S.hturn i).1]
    exact ⟨((H₂ γ hγ hγ₅ ha hL).1 i).1, ((H₂ γ hγ hγ₅ ha hL).1 i).2.1⟩
  refine (hturn.and (forSmall_sizes B (δ := fun _ ↦ 1) fun _ ↦ one_pos)).mono fun {K T f c ϖ a C n} S ⟨h₁, _, _, h₂⟩ x ↦ ?_
  have hρ : 0 < S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ∧ S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ 1 := (h₂ (S.ℓ.toDomainSeq.toDomSeq.sc x) (S.ℓ.sc_le x)).1
  exact ⟨⟨mul_pos (h₁ _).1 (hpow _).1, mul_le_one₀ (h₁ _).2 (hpow _).1.le (hpow _).2⟩, mul_pos (hpow _).1 hρ.1, mul_le_one₀ (hpow _).2 hρ.1.le hρ.2⟩

/-- The number `siteRoom` is positive and at most one, if the two radii at the site are. -/
theorem siteRoom_pos {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} {S : OperationFamily G K T f c ϖ a C n} {x : Site C.size}
    (h : (0 < S.layerRoom x ∧ S.layerRoom x ≤ 1) ∧ 0 < 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ∧ 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ 1) :
    0 < S.siteRoom x ∧ S.siteRoom x ≤ 1 := by
  rw [siteRoom]
  split_ifs
  · exact h.1
  · exact h.2

end OperationFamily

open OperationFamily

/-- **The third link of an operation** (Core, `def:chain-pair`(ii), `lem:third-exists`): its data are regular, its centre is the minimiser of the data, and the data of the family and of nearby parameters are moves of them. -/
theorem forSmall_linkData (B : OperationBase G) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasThirdField →
    let 𝔟 := S.A.𝔫.toBoundaryParams
    let K₀ := S.Φ.c.minimiser
    (∀ x, (0 < S.layerRoom x ∧ S.layerRoom x ≤ 1) ∧ 0 < 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ∧ 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ 1) ∧ S.A.readSites ⊆ S.D.Y₁ ∧ 4 * S.Φ.D₀.toSeqDom.L ^ S.n < SequenceAverages.N0 S.Φ.D₀.toSeqDom ∧
    (∀ i ≤ S.n, ∀ x ∈ siteNbhd S.A.readSites (2 + 4 * C.L ^ S.n), DistGE (minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ i) S.D.Y₁ᶜ {x}) ∧
    K₀.Fits S.seq ∧ C.L * K₀.R₂ * K₀.M₁ ≤ C.L ^ 𝔟.eMc ∧ S.Φ.nb.ϱ ≤ ((27 * C.L ^ 𝔟.eMc : ℕ) : ℝ) ∧ S.Φ.nb.Kd.Cd' * S.Φ.nb.ε ≤ K₀.a₁v ∧
    (∃ (heM₁ : K₀.eM₁ ≤ C.mT + C.k) (V : S.seq.Support K₀.eM₁ heM₁ K₀.R₂), V.sites = S.sites) ∧
    IsRegularData S.Φ.c.hr S.seq S.sites S.link.data S.Φ.nb.ε ∧ S.seq.IsCentreAt S.Φ.c.hr S.Φ.c.hG S.sites K₀.a₀v K₀.a₁v S.Φ.nb.Kd S.Φ.nb.ε S.link.data S.link ∧
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ q : (Fin 3 → (C.pi S.n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (S.s, (y : ℂ) * Complex.I), ∀ i (hi : i ≤ C.k),
      G.IsMoveOn (S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) (S.link.data.toComplex i) S.Φ.nb.η ((S.v q.2).thirdData S.centre S.D (pieceParameterLine q.1 q.2) i) := by
  obtain ⟨Q⟩ : Nonempty OuterConstants := ⟨⟨1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, by simp⟩⟩
  have hϑ (K : OperationConstants G B) : 0 < min (K.nb.η / 2) (1 / 1024) := lt_min (half_pos K.hη) (by norm_num)
  refine (((forSmall_siteRadii_pos B).and (forSmall_constants B 0 one_pos)).and (forSmall_outerCharts B Q hϑ)).mono ?_
  intro K T f c ϖ a C n S ⟨⟨hroom, ⟨hM, _, _⟩⟩, hcha⟩ hthird
  obtain ⟨h𝔫, hM₀⟩ := S.frameSetting hM
  have heMc : S.A.𝔫.toBoundaryParams.eMc = S.Φ.c.eMc := h𝔫.eMc_eq
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by rw [hD₁]; exact ⟨he₁, hgr⟩
  have hcen : S.A.IsRealCentre K.nb.Kd K.nb.ε S.D S.centre := (S.hcentre S.D S.hD).1
  obtain ⟨hfit, hsup, hreg, hZ⟩ := h𝔫.thirdLink_setting hM₀ (ℓ := S.ℓ) (P := S.ops) (𝒳 := S.ξ.treated) hY₁ (Z := S.centre) hcen.regular₁ hcen.centre₁
  have hn : S.n ≤ C.k := S.ℓ.ord_le
  -- the reading set lies deep in `Y₁`
  obtain ⟨g, hgdef⟩ : ∃ g, g = C.grid (C.eM - 1 + S.n) (C.eM_sub_one_add_le S.ℓ.ord_le) := ⟨_, rfl⟩
  have hY : S.D.Y₁ = g.enlargeSites 1 S.A.readSites := by rw [hD₁, hgdef]; exact S.hY₁
  have hside : 28 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.n ≤ g.side := by
    have h₂ := S.A.𝔫.toBoundaryParams.eMc_add_two_le
    rw [hgdef]
    change _ ≤ C.L ^ (C.eM - 1 + S.n)
    calc 28 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.n ≤ C.L * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ S.A.hL)
      _ = C.L ^ (S.A.𝔫.toBoundaryParams.eMc + 1 + S.n) := by rw [pow_add, pow_succ']
      _ ≤ C.L ^ (C.eM - 1 + S.n) := Nat.pow_le_pow_right C.L_pos (by omega)
  have hdeep : ∀ i ≤ S.n, ∀ x ∈ siteNbhd S.A.readSites (2 + 4 * C.L ^ S.n), DistGE (minimalDepth C.toScales S.A.𝔫.toBoundaryParams.eMc S.A.𝔫.toBoundaryParams.M₁ i) S.D.Y₁ᶜ {x} := by
    intro i hi x hx y hy z hz
    obtain rfl := Finset.mem_singleton.1 hz
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hx
    have h₁ : 1 * g.side ≤ Blocks.dinf w y - 1 := g.distGE_enlargeSites_compl 1 S.A.readSites w hw y (by rw [← hY]; exact hy)
    have h₂ : minimalDepth C.toScales S.A.𝔫.toBoundaryParams.eMc S.A.𝔫.toBoundaryParams.M₁ i ≤ 4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ i := minimalDepth_le_four_mul ((by norm_num : 11 ≤ 28).trans S.A.hL) S.A.𝔫.toBoundaryParams.M₁_le i
    have h₃ : 4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ i ≤ 4 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.n) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hi))
    have h₄ : C.L ^ S.n ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
    have h₅ : 1 ≤ C.L ^ S.n := Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'
    have h₆ := Blocks.dinf_triangle w z y
    have h₇ := Blocks.dinf_comm w z
    have h₈ := Blocks.dinf_comm y z
    rw [mul_assoc] at hside
    omega
  refine ⟨hroom, by rw [hY]; exact g.subset_enlargeSites 1 _, ?_, hdeep, hfit, by rw [heMc]; exact hM₀, ?_, ?_, hsup, ?_, ?_, ?_⟩
  · rw [← S.Φ.D₀.size_eq_N0]
    exact C.four_mul_pow_lt_size hn
  · rw [S.hnb, heMc, S.hmin.eMc_eq, S.hCL]
    exact K.hϱ
  · rw [S.hnb, S.hmin.isSame.numbers.2]
    exact K.hε.2
  · rw [S.hnb]
    exact hreg
  · rw [S.hnb]
    exact hZ
  -- the data near the family
  intro y hy
  obtain ⟨L⟩ := hthird.nonempty_thirdLink
  obtain ⟨-, -, hmv, -⟩ := hcha L (fun i ↦ C.toScales.toTorus (S.ℓ.Ω i)) (fun _ ↦ rfl) (C.toScales.toTorus S.pairSites₂) rfl
  obtain ⟨l, hl⟩ : ∃ l : (Fin 3 → (C.pi S.n S.ℓ.ord_le).Idx → ℂ) × ℂ → (Fin 3 → (C.pi S.n S.ℓ.ord_le).Idx → ℂ) × ℂ, ∀ q, l q = (pieceParameterLine q.1 q.2, q.2) := ⟨_, fun _ ↦ rfl⟩
  have hlc : Continuous l := by
    rw [funext hl]
    refine Continuous.prodMk (continuous_pi fun j ↦ continuous_pi fun k ↦ ?_) continuous_snd
    change Continuous fun q : (Fin 3 → (C.pi S.n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ ((q.1 j k).re : ℂ) + ((q.1 j k).im : ℂ) * q.2
    fun_prop
  obtain ⟨V, hV⟩ : ∃ V : (Fin 3 → (C.pi S.n S.ℓ.ord_le).Idx → ℂ) × ℂ → ComplexData N C.toScales, ∀ p, V p = (S.v p.2).thirdData S.centre S.D p.1 := ⟨_, fun _ ↦ rfl⟩
  have hη : min (K.nb.η / 2) (1 / 1024) < S.Φ.nb.η := by
    rw [S.hnb]
    exact (min_le_left _ _).trans_lt (half_lt_self K.hη)
  have hl₀ : l (S.s, (y : ℂ) * Complex.I) = (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) := hl _
  have key : ∀ᶠ p in 𝓝 (l (S.s, (y : ℂ) * Complex.I)), ∀ i ∈ Set.Iic C.k, ∀ hi : i ≤ C.k, G.IsMoveOn (S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) (S.link.data.toComplex i) S.Φ.nb.η (V p i) := by
    refine (eventually_all_finite (Set.finite_Iic C.k)).2 fun i _ ↦ eventually_all.2 fun hi ↦ ?_
    have hm : G.IsMoveOn (S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) (S.link.data.toComplex i) (min (K.nb.η / 2) (1 / 1024)) (V (l (S.s, (y : ℂ) * Complex.I)) i) := by
      rw [hV, hl₀]
      exact hmv y hy i hi
    have hj : ∀ b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites, AnalyticAt ℂ (fun p ↦ (V p i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (l (S.s, (y : ℂ) * Complex.I)) ∧ ∀ᶠ p in 𝓝 (l (S.s, (y : ℂ) * Complex.I)), V p i b.1 b.2 ∈ G.complexified := by
      intro b hb
      rw [hl₀, funext hV]
      exact L.third.joint S.D S.hD S.s S.hs_mem y hy i hi b hb
    exact GaugeGroup.IsMoveOn.eventually (G := G) (T := S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) (V₀ := S.link.data.toComplex i) (V := fun p ↦ V p i) (η := min (K.nb.η / 2) (1 / 1024)) (η' := S.Φ.nb.η) hη (min_le_right _ _)
      (fun b _ ↦ (S.link.data i b.1 b.2).2) hm (fun b hb ↦ (hj b hb).1.continuousAt) fun b hb ↦ (hj b hb).2
  refine ((hlc.tendsto (S.s, (y : ℂ) * Complex.I)).eventually key).mono fun q hq i hi ↦ ?_
  have h := hq i hi hi
  rw [hV, hl] at h
  exact h

end CoreLean.WilsonLoop

end
