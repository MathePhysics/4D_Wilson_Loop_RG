module

public import CoreLean.WilsonLoop.Core.OuterRowBounds

/-!
# The comparison of the averages, the sources, and the allowances of an operation

Core, `prop:second-configuration`, `prop:chain-excess`, `eq:excess-room`: the hypotheses of the outer family on the averages of the second and the third configuration, on the sources of the second link, and on the allowances of the excess.

* `forSmall_outerRows`: these hypotheses for an operation with small couplings.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

open OperationFamily

/-- The block of a site lies in the treated components if the site does. -/
theorem OperationFamily.bc_common_mem_region_iff (S : OperationFamily G K T f c ϖ a C n) {x : Site C.size} (hx : S.common.toDomSeq.sc x ≤ n) : bc S.common.toDomSeq x ∈ S.ξ.region ↔ x ∈ S.ξ.region := by
  have hk : S.common.toDomSeq.sc x ≤ C.k := hx.trans S.t.1.label.ord_le
  have hU : (C.cells (S.common.toDomSeq.sc x) hk).IsUnion S.ξ.region := S.ξ.isUnion_region.of_dvd ((C.toScales.cells_side_dvd_cells hk S.t.1.label.ord_le hx).trans (C.cells_side_dvd_pi S.t.1.label.ord_le))
  rw [DomainSeq.bc_toDomSeq_eq_centre_cubeOf S.common x]
  exact (hU.mem_iff_centre x).symm

/-- **The comparison of the averages, the sources, and the allowances, at a point** (Core, `prop:second-configuration`, `prop:chain-excess`): the numbers of `forSmall_outerRows` do not depend on the link, they bound the rows and the sources at every point whose links are close to the real
centre, and the excess and the Hölder number are at most a given multiple of the radius at the site. -/
theorem forSmall_outerRows_point [ConnectedSpace G.carrier] (B : OperationBase G) (Q : OuterConstants) {ϑ κg : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) (hκg : ∀ K, 0 < κg K) (hκgb : OperationConstants.IsBoundaryFree κg) : ∃ ϑ₀ : OperationConstants G B → ℝ, (∀ K, 0 < ϑ₀ K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦
    ∃ (κ₀ : ∀ i, Fin 4 × Site (C.cellNum i) → ℝ) (κ σ ϱd s ηg : Site C.size → ℝ),
      (∀ L : S.ThirdLink,
      (∀ x, 0 < ηg x ∧ ηg x ≤ min (ϑ K) (κg K)) ∧ (∀ x, ηg (SmallFieldBlocks.bc S.common.toDomSeq x) ≤ ηg x) ∧ (∀ x ∈ S.A.outerReadingSet, ηg x ≤ κg K * S.room x ∧ 2 * (Q.C₀ * κ x) ≤ κg K * S.room x) ∧
      (∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, κ₀ i b ≤ 1 / 2 ^ 30 ∧ κ₀ i b ≤ ϑ K) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ ηg x ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ C.complexAverages (S.config₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (C.complexAverages (S.config₂ (y * Complex.I))).gauge (S.common.cellGauge g) i b.1 b.2) ∧
      (∀ x, 0 < κ x) ∧
      (∀ x ∈ S.D.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport), ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, κ₀ i b ≤ κ x * Real.exp (Q.δ * S.common.siteDist (SmallFieldBlocks.bc S.common.toDomSeq x) ((C.cells i hi).centre b.2))) ∧
      (∀ x ∈ S.A.outerReadingSet, 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (S.t₀ + S.τ₀ + (K.m.Cfl + K.m.Cβ K.ν.βd) * σ x) ≤ 1) ∧
      (∀ x ∈ S.A.outerReadingSet, (K.m.Cfl + K.m.Cβ K.ν.βd) * σ x ≤ 1 / 8192) ∧
      (∀ x ∈ S.A.outerReadingSet, 4 * (Q.C₀ * κ x) ≤ 1 / 8192) ∧
      (∀ x ∈ S.A.outerReadingSet, ϱd x ≤ 1 / 8192) ∧
      (∀ x ∈ S.A.outerReadingSet, Q.C₀ * κ x ≤ s x) ∧
      (∀ b ∈ innerBondsIn S.A.outerReadingSet, ∀ μ ≠ b.1, Q.C₀ * κ (b.2 - unit _ μ) ≤ s b.2) ∧
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn S.A.outerReadingSet, L.𝔄 (v * Complex.I) b.1 b.2 ∈ G.lieC) ∧ ∀ x ∈ S.A.outerReadingSet, unitNorm S.realField (L.𝔄 (v * Complex.I)) (S.common.spacingAt x) x ≤ ϱd x) ∧
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.outerReadingSet, ∀ x' ∈ S.setting₂.Y, d1 x' x ≤ C.L ^ S.setting₂.D.toDomSeq.sc x → S.setting₂.linkSource K.ν.rate K.ν.βd S.realField (L.flow (v * Complex.I)).move (L.flow (v * Complex.I)).exponent x' ≤ σ x) ∧
      (∀ x ∈ S.A.outerReadingSet, (S.excess Q κ σ ϱd s) x ≤ 1 / 1024) ∧
      (∀ x ∈ S.A.outerReadingSet, ∀ i ≤ S.n, x ∈ layerOf S.ℓ.Ω S.n S.A.outerReadingSet i → ∀ m, InLayer S.Φ.D₀.toSeqDom S.p.Ω S.n m (x.cast S.Φ.D₀.size_eq_N0) → i ≤ S.common.toDomSeq.sc x ∧ S.common.toDomSeq.sc x ≤ m ∧ (i = m → 20 * S.outerRadii.CJ * S.outerRadii.Cα * (S.excess Q κ σ ϱd s) x ≤ min (S.outerRadii.β * S.outerRadii.θ / 2) ((1 - S.outerRadii.θ) * (1 - S.outerRadii.β)) * 2⁻¹ ^ (S.n - m) * S.outerRadii.ρ₀ m) ∧ (i < m → 20 * S.outerRadii.CJ * S.outerRadii.Cα * (C.spacing i / S.common.spacingAt x * (S.excess Q κ σ ϱd s) x) ≤ min (S.outerRadii.β * S.outerRadii.θ / 2) ((1 - S.outerRadii.θ) * (1 - S.outerRadii.β)) * S.outerRadii.ρ₀ i) ∧ holderRadiiRoom S.outerRadii.θ S.outerRadii.β S.outerRadii.ρ₁ S.n i m (C.spacing i / S.common.spacingAt x * (327680 * holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Q.Cd * κ x)) + C.spacing i / S.setting₂.D'.spacingAt x * ((C.L : ℝ) ^ 2 * (K.m.Cfl * σ x)))) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, S.setting₂.IsFlowSource K.ν.rate (ϑ K) S.base₂ (L.flow (y * Complex.I)).move (L.flow (y * Complex.I)).exponent) ∧
      (∀ x ∈ S.A.outerReadingSet, Q.C₀ * κ x ≤ (ϑ K)) ∧
      (∀ x ∈ S.A.outerReadingSet, 2 * (Q.C₀ * κ x) ≤ κg K ∧ (x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n → S.common.toDomSeq.sc x = S.old → ηg x ≤ S.small (κg K) ∧ 2 * (Q.C₀ * κ x) ≤ S.small (κg K) ∧ 320 * S.outerRadii.CJ * S.outerRadii.Cα * S.excess Q κ σ ϱd s x ≤ S.small (κg K) ∧ ∀ m, InLayer S.Φ.D₀.toSeqDom S.p.Ω S.n m (x.cast S.Φ.D₀.size_eq_N0) → S.old ≤ m ∧ C.spacing S.old / C.spacing m * (S.outerRadii.θ * layerFactor S.outerRadii.β S.n m * S.outerRadii.ρ₀ m) ≤ S.small (κg K) / 2 ∧ C.spacing S.old / C.spacing m * (S.outerRadii.θ * layerFactor S.outerRadii.β S.n m * S.outerRadii.ρ₁ m) ≤ S.small (κg K) / 2 ∧ holderRadiiTarget C.toScales S.outerRadii.θ S.outerRadii.β S.outerRadii.ρ₁ S.n S.old m (C.spacing S.old / S.common.spacingAt x * (327680 * holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Q.Cd * κ x)) + C.spacing S.old / S.setting₂.D'.spacingAt x * ((C.L : ℝ) ^ 2 * (K.m.Cfl * σ x))) (S.small (κg K))))) ∧
      (∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.HasSource → V.IsClose (ϑ₀ K) → V.HasThirdBound → (∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ ηg x ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ C.complexAverages V.config₁ i b.1 b.2 = expU (Complex.I • Y) * (C.complexAverages V.config₂).gauge (S.common.cellGauge g) i b.1 b.2) ∧
        ∀ x ∈ S.A.outerReadingSet, ∀ x' ∈ S.setting₂.Y, d1 x' x ≤ C.L ^ S.setting₂.D.toDomSeq.sc x → S.setting₂.linkSource K.ν.rate K.ν.βd S.realField V.𝒜 V.E x' ≤ σ x) ∧
      ∀ x ∈ S.A.outerReadingSet, (S.excess Q κ σ ϱd s) x ≤ κg K * S.siteRadius x ∧
        327680 * holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Q.Cd * κ x) + S.common.spacingAt x / S.setting₂.D'.spacingAt x * ((C.L : ℝ) ^ 2 * (K.m.Cfl * σ x)) ≤ κg K * S.siteRadius x ∧ 0 ≤ ϱd x ∧
          (x ∉ S.ξ.region → ηg x ≤ κg K * S.siteRadius x) ∧ 2 * (Q.C₀ * κ x) ≤ κg K * S.siteRadius x := by
  classical
  obtain ⟨hδ, hC₀, -, hCd, -⟩ := Q.pos
  have hBL : (28 : ℝ) ≤ B.L := by exact_mod_cast B.hL
  have hBL₀ : (0 : ℝ) < B.L := by linarith only [hBL]
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  have hsN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 hN
  have hβh : 0 < (1 + B.βd) / 2 ∧ (1 + B.βd) / 2 < 1 := ⟨by linarith only [B.hβd.1], by linarith only [B.hβd.2]⟩
  -- the constants of the group and of the block size
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 56 + 5125 * N := ⟨_, rfl⟩
  have hE₁ : 1 ≤ E := by linarith only [hE, hN]
  obtain ⟨Cn, hCn⟩ : ∃ Cn : ℝ, Cn = 4 * Real.exp (Q.δ * (4 * B.L)) := ⟨_, rfl⟩
  have hCn₁ : 1 ≤ Cn := by
    have h : 1 ≤ Real.exp (Q.δ * (4 * B.L)) := Real.one_le_exp (by positivity)
    linarith only [hCn, h]
  obtain ⟨Λh, hΛh⟩ : ∃ Λh : ℝ, Λh = 327680 * ((InteriorSchauder.CI ((1 + B.βd) / 2) + 2 * B.L) * ((B.L : ℝ) ^ 3 * Q.Cd)) := ⟨_, rfl⟩
  have hΛh₀ : 0 ≤ Λh := by
    have h := InteriorSchauder.CI_nonneg hβh.1 hβh.2
    rw [hΛh]
    positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Q.C₀ * Cn + Λh + 1 := ⟨_, rfl⟩
  have hC₀Cn : Q.C₀ ≤ Q.C₀ * Cn := le_mul_of_one_le_right hC₀ hCn₁
  have hΛ₀ : 0 < Λ := by linarith only [hΛ, hC₀Cn, hC₀, hΛh₀]
  -- the tolerance of the sizes against the radius at a site
  obtain ⟨Pr, hPr⟩ : ∃ Pr : OperationConstants G B → ℝ, ∀ K, Pr K = K.CJ * K.Cα ^ 2 * E := ⟨_, fun _ ↦ rfl⟩
  have hPr₁ (K : OperationConstants G B) : 1 ≤ Pr K := by
    rw [hPr]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le K.hCJ (one_le_pow₀ K.hCα)) hE₁
  have hrf (K : OperationConstants G B) : 0 < K.roomFactor ∧ K.roomFactor ≤ 1 := ⟨lt_min one_pos (mul_pos (by positivity) K.hcθ.2.2), min_le_left _ _⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : OperationConstants G B → ℝ, ∀ K, θ K = min 1 (κg K * K.roomFactor) / (2 ^ 26 * Pr K) := ⟨_, fun _ ↦ rfl⟩
  have hθ₀ (K : OperationConstants G B) : 0 < θ K := by
    rw [hθ]
    exact div_pos (lt_min one_pos (mul_pos (hκg K) (hrf K).1)) (mul_pos (by norm_num) (one_pos.trans_le (hPr₁ K)))
  have hθb : OperationConstants.IsBoundaryFree θ := fun K ↦ by
    rw [hθ, hθ, hκgb K, hPr, hPr]
    rfl
  -- the bound of the averages
  obtain ⟨β, hβ⟩ : ∃ β : OperationConstants G B → ℝ, ∀ K, β K = θ K / (5 * Λ) := ⟨_, fun _ ↦ rfl⟩
  have hβ₀ (K : OperationConstants G B) : 0 < β K := by
    rw [hβ]
    exact div_pos (hθ₀ K) (mul_pos (by norm_num) hΛ₀)
  have hβb : OperationConstants.IsBoundaryFree β := fun K ↦ by rw [hβ, hβ, hθb K]
  -- the bound of the sources
  obtain ⟨X, hX⟩ : ∃ X : OperationConstants G B → ℝ, ∀ K, X K = |K.m.Cfl| + K.m.Cβ K.ν.βd + (B.L : ℝ) ^ 2 * |K.m.Cfl| + 1 := ⟨_, fun _ ↦ rfl⟩
  have hX₀ (K : OperationConstants G B) : 0 < X K := by
    have h := K.hm.2.1
    rw [hX]
    positivity
  obtain ⟨κσ, hκσ⟩ : ∃ κσ : OperationConstants G B → ℝ, ∀ K, κσ K = θ K / X K := ⟨_, fun _ ↦ rfl⟩
  have hκσ₀ (K : OperationConstants G B) : 0 < κσ K := by
    rw [hκσ]
    exact div_pos (hθ₀ K) (hX₀ K)
  have hκσb : OperationConstants.IsBoundaryFree κσ := fun K ↦ by
    rw [hκσ, hκσ, hθb K, hX, hX]
    rfl
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (8192 * ((B.L : ℝ) ^ 2 * Real.sqrt N)) := ⟨_, rfl⟩
  have hLN : 1 ≤ (B.L : ℝ) ^ 2 * Real.sqrt N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hBL])) hsN
  have hu₀ : 0 < u := hu ▸ by positivity
  have hu₁ : u ≤ 1 / 8192 := hu ▸ one_div_le_one_div_of_le (by norm_num) (by linarith only [hLN])
  have hu₂ : 512 * (B.L : ℝ) ^ 2 * Real.sqrt N * (3 * u) ≤ 1 := by
    have h : 8192 * ((B.L : ℝ) ^ 2 * Real.sqrt N) * u = 1 := by rw [hu, mul_one_div_cancel (by positivity)]
    have h' : 0 < (B.L : ℝ) ^ 2 * Real.sqrt N * u := by positivity
    linarith only [h, h']
  obtain ⟨τσ, hτσ⟩ : ∃ τσ : OperationConstants G B → ℝ, ∀ K, τσ K = min (ϑ K) (u / X K) := ⟨_, fun _ ↦ rfl⟩
  have hτσ₀ (K : OperationConstants G B) : 0 < τσ K := by
    rw [hτσ]
    exact lt_min (hϑ K) (div_pos hu₀ (hX₀ K))
  -- the bound of the size of the comparison
  obtain ⟨τκ, hτκ⟩ : ∃ τκ : OperationConstants G B → ℝ, ∀ K, τκ K = min (1 / 2 ^ 30) (min (ϑ K) (κg K) / (2 ^ 16 * (Q.C₀ + 1) * (1 + ϑ K))) := ⟨_, fun _ ↦ rfl⟩
  have hC₀₁ : 0 < Q.C₀ + 1 := by linarith only [hC₀]
  have hτκ₀ (K : OperationConstants G B) : 0 < τκ K := by
    have h := hϑ K
    rw [hτκ]
    exact lt_min (by norm_num) (div_pos (lt_min h (hκg K)) (by positivity))
  obtain ⟨ϑ₀, D, hϑ₀, hD, hrow⟩ := forSmall_rowBounds_point B hβ₀ hβb
  -- the bounds of `ε_n` and of the unit of the old order
  obtain ⟨τe, hτe⟩ : ∃ τe : OperationConstants G B → ℝ, ∀ K, τe K = κg K * K.roomFactor / (4 * K.Cα * D K) := ⟨_, fun _ ↦ rfl⟩
  have hCα₀ (K : OperationConstants G B) : 0 < K.Cα := one_pos.trans_le K.hCα
  have hτe₀ (K : OperationConstants G B) : 0 < τe K := by
    rw [hτe]
    exact div_pos (mul_pos (hκg K) (hrf K).1) (mul_pos (mul_pos four_pos (hCα₀ K)) (hD K))
  obtain ⟨δs, hδse⟩ : ∃ δs : OperationConstants G B → ℝ, ∀ K, δs K = min 1 (min (ϑ K) (κg K) / (2 * (1 + D K))) := ⟨_, fun _ ↦ rfl⟩
  have hδs (K : OperationConstants G B) : 0 < δs K := by
    rw [hδse]
    exact lt_min one_pos (div_pos (lt_min (hϑ K) (hκg K)) (mul_pos two_pos (add_pos one_pos (hD K))))
  have hargs : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ K.cb ≤ θ K ∧ S.t₀ ≤ u ∧ S.τ₀ ≤ u := by
    refine ⟨0, 1, θ, one_pos, hθ₀, fun K _ _ hb ↦ ⟨1, 1, u, le_rfl, one_pos, hu₀, fun T f c ϖ _ _ _ _ _ _ _ ↦ ⟨1 / 2, by norm_num, by norm_num, fun γ _ _ _ _ _ n S ht hτ _ ↦ ⟨?_, S.ht₁.trans ht, hτ⟩⟩⟩⟩
    rwa [hθb K] at hb
  refine ⟨ϑ₀, hϑ₀, ((((hrow.and ((OperationFamily.forSmall_hasSource B).and (OperationFamily.forSmall_isClose_member B hϑ₀))).and (forSmall_siteBound B hδ hβ₀ hD hτκ₀)).and ((forSmall_sourceNumbers_profile B hκσ₀ hκσb hτσ₀).and hargs)).and
    (((forSmall_operationCouplings B hτe₀).and (forSmall_operationDepth B (τ := fun K ↦ min (τe K) (κg K / (4 * K.Cα))) fun K ↦ lt_min (hτe₀ K) (div_pos (hκg K) (mul_pos four_pos (hCα₀ K))))).and
      (((forSmall_roomFactor B).and (forSmall_regionRoom B (τ := fun K ↦ κg K / (2 * D K)) fun K ↦ div_pos (hκg K) (mul_pos two_pos (hD K)))).and ((forSmall_sizes B hδs).and (forSmall_threshold_pos B))))).mono
    fun {K _ _ _ _ a C n} S ⟨⟨⟨⟨hrow, hsrcL, hclL⟩, hκ₀, hκ⟩, ⟨σ, hσ, hσs⟩, hcb, ht₀, hτ₀⟩, ⟨⟨hc₁, hc₂, hmono⟩, hdep⟩, ⟨hroom, hregr⟩, ⟨_, hεs, hsz⟩, hε₀⟩ ↦ ?_⟩
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  obtain ⟨hD₁, hD₁₂, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hCL : (C.L : ℝ) = B.L := by rw [S.hCL]
  have hβd : K.ν.βd = B.βd := K.hν.2.2.2.2
  have hold : S.old < n := S.lt
  have hV := S.hΦ.valid
  have hρCJ : S.Φ.ρ.CJ = K.CJ := by rw [S.hρ]; rfl
  have hρCα : S.Φ.ρ.Cα = K.Cα := by rw [S.hρ]; rfl
  obtain ⟨hω, hρ₀', hρ₁', hρr⟩ := hV.outer_narrow_numbers (by rw [S.hρ]; rfl) (by rw [S.hρ]; rfl) n
  have hCα := hCα₀ K
  have hCα₁ := K.hCα
  have hCJ₁ := K.hCJ
  have hκgK := hκg K
  have hθK := hθ₀ K
  have hDK := hD K
  -- the products of the constants with the tolerance
  obtain ⟨W, hW⟩ : ∃ W, W = Pr K * θ K := ⟨_, rfl⟩
  have hWe : W = min 1 (κg K * K.roomFactor) / 2 ^ 26 := by
    have h : Pr K ≠ 0 := (one_pos.trans_le (hPr₁ K)).ne'
    rw [hW, hθ]
    field_simp
  have hW₁ : W ≤ 1 / 2 ^ 26 := hWe.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hW₂ : W ≤ κg K * K.roomFactor / 2 ^ 26 := hWe.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hW₃ : W ≤ κg K / 2 ^ 26 := hW₂.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hκgK.le (hrf K).2) (by norm_num))
  have hW₀ : 0 ≤ W := hW ▸ (mul_pos (one_pos.trans_le (hPr₁ K)) hθK).le
  have hc₄ : K.CJ * K.Cα * (E * θ K) * K.Cα = W := by
    rw [hW, hPr]
    ring
  have hEθ : 0 ≤ E * θ K := mul_nonneg (zero_le_one.trans hE₁) hθK.le
  have hJα : 1 ≤ K.CJ * K.Cα := one_le_mul_of_one_le_of_one_le hCJ₁ hCα₁
  have hc₃ : K.CJ * K.Cα * (E * θ K) ≤ W := (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hJα) hEθ) hCα₁).trans_eq hc₄
  have hc₅ : E * θ K ≤ W := (le_mul_of_one_le_left hEθ hJα).trans hc₃
  have hc₁' : θ K ≤ W := (le_mul_of_one_le_left hθK.le hE₁).trans hc₅
  have hc₂' : θ K * K.Cα ≤ W := by
    refine le_trans ?_ hc₄.le
    exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left hθK.le hE₁).trans (le_mul_of_one_le_left hEθ hJα)) hCα.le
  -- the radii
  have hδ₁ : δs K ≤ 1 := (hδse K).trans_le (min_le_left _ _)
  have hρ₀₁ (i : ℕ) (hi : i ≤ n) : S.Φ.ρ.ρ₀ i ≤ 1 := (hsz i hi).1.2.trans hδ₁
  have hρ₁₁ (i : ℕ) (hi : i ≤ n) : S.outerRadii.ρ₁ i ≤ 1 := (hρ₁' i).2.trans ((hsz i hi).2.2.trans hδ₁)
  have hρα (i : ℕ) : S.Φ.ρ.ρ₀ i ≤ K.Cα * S.Φ.ρ.ρ₁ i := hρCα ▸ hV.ρ₀_le i
  have hr₁ : 0 < S.Φ.ρ.ρ₁ S.old := (hsz S.old hold.le).2.1
  have hr₀ : 0 < S.Φ.ρ.ρ₀ S.old := (hsz S.old hold.le).1.1
  have hsmall : κg K * (1 / 2 * S.Φ.ρ.ρ₁ S.old) ≤ S.small (κg K) := mul_le_mul_of_nonneg_left (hρr S.old) hκgK.le
  -- the unit of the old order
  have hdep' (hne : S.ξ.treated.Nonempty) {ρ : ℕ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hgr : RadiusGrowth ρ) : C.spacing S.old / C.spacing n * ρ n ≤ min (τe K) (κg K / (4 * K.Cα)) * ρ S.old := by
    have h₁ : ρ n ≤ 2 ^ (n - S.old) * ρ S.old := (hgr S.old n hold).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (by norm_num)) (hρ _))
    have h₂ : 0 ≤ C.spacing S.old / C.spacing n := (div_pos (C.spacing_pos _) (C.spacing_pos _)).le
    refine (mul_le_mul_of_nonneg_left h₁ h₂).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdep hne) (hρ _)
  -- the size of the comparison
  obtain ⟨κ, hκe⟩ : ∃ κ : Site C.size → ℝ, κ = S.siteBound Q.δ (β K) (D K) := ⟨_, rfl⟩
  rw [← hκe] at hκ
  have hκp (x : Site C.size) : 0 < κ x := (hκ x).1
  have hC₀κ (x : Site C.size) : Q.C₀ * κ x ≤ min (ϑ K) (κg K) / 2 ^ 16 ∧ Q.C₀ * κ x ≤ 1 / 2 ^ 16 := by
    have hϑK := hϑ K
    have hm : 0 < min (ϑ K) (κg K) := lt_min hϑK hκgK
    have h₁ : Q.C₀ * κ x ≤ min (ϑ K) (κg K) / (2 ^ 16 * (1 + ϑ K)) := by
      have k := (hκ x).2.1.trans ((hτκ K).trans_le (min_le_right _ _))
      refine (mul_le_mul_of_nonneg_right (show Q.C₀ ≤ Q.C₀ + 1 by linarith only) (hκp x).le).trans ((mul_le_mul_of_nonneg_left k hC₀₁.le).trans (le_of_eq ?_))
      field_simp
    refine ⟨h₁.trans (div_le_div_of_nonneg_left hm.le (by norm_num) (by linarith only [hϑK])), h₁.trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have k : min (ϑ K) (κg K) ≤ 1 + ϑ K := (min_le_left _ _).trans (by linarith only)
    linarith only [k]
  -- the sizes at a site of the reading set
  have hθβ : 5 * β K * Λ = θ K := by
    rw [hβ]
    field_simp
  have hR (x : Site C.size) : 0 ≤ S.siteRadius x ∧ S.siteRadius x ≤ 1 := by
    have h := S.siteRadius_mem x
    refine ⟨(mul_nonneg (by positivity) (hV.ρ₀_nonneg _)).trans h.1, h.2.trans (hρ₀₁ _ (S.ℓ.sc_le x))⟩
  have hκR (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) {c : ℝ} (hc : 0 ≤ c) (hcΛ : c ≤ Λ) : c * κ x ≤ θ K * S.siteRadius x := by
    refine (mul_le_mul hcΛ ((hκ x).2.2.2.2 hx) (hκp x).le hΛ₀.le).trans (le_of_eq ?_)
    rw [← hθβ]
    ring
  have hunits (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) : S.common.toDomSeq.sc x = S.ℓ.toDomainSeq.toDomSeq.sc x ∧ S.setting₂.D'.toDomSeq.sc x = S.setting₂.D.toDomSeq.sc x := by
    have h := hg.outerReadingUnits hD₁₂ hx
    rw [← hD₁] at h
    exact h
  have hq (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) : 0 ≤ S.common.spacingAt x / S.setting₂.D.spacingAt x ∧ S.common.spacingAt x / S.setting₂.D.spacingAt x ≤ 1 ∧
      ∀ {c : ℝ}, 0 ≤ c → c ≤ X K → S.common.spacingAt x / S.setting₂.D.spacingAt x * (c * σ x) ≤ θ K * S.siteRadius x := by
    have hp : 0 < S.setting₂.D.spacingAt x := S.setting₂.D.spacingAt_pos x
    have hle : S.common.spacingAt x ≤ S.setting₂.D.spacingAt x := DomainSeq.spacingAt_le_of_Ω_subset (D := S.setting₂.D) (D' := S.common) (fun i ↦ ((S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).Ω_subset i).trans (S.A.h𝒳.Ω_subset_chainOldΩ i)) x
    have h₀ : 0 ≤ S.common.spacingAt x / S.setting₂.D.spacingAt x := (div_pos (S.common.spacingAt_pos x) hp).le
    refine ⟨h₀, (div_le_one hp).2 hle, fun {c} hc hcX ↦ ?_⟩
    have h₁ : S.common.spacingAt x = S.ℓ.toDomainSeq.spacingAt x := congrArg C.spacing (hunits x hx).1
    have h₂ := (hσ x).2.2
    rw [← h₁] at h₂
    rw [mul_left_comm]
    have h₃ : 0 ≤ S.common.spacingAt x / S.setting₂.D.spacingAt x * σ x := mul_nonneg h₀ (hσ x).1
    refine (mul_le_mul hcX (h₂.trans (mul_le_mul_of_nonneg_left (S.siteRadius_mem x).1 (hκσ₀ K).le)) h₃ (hX₀ K).le).trans (le_of_eq ?_)
    rw [← mul_assoc, hκσ, mul_div_cancel₀ _ (hX₀ K).ne']
  -- the constants of the flow
  have hCβ : 0 ≤ K.m.Cβ K.ν.βd := K.hm.2.1
  have hCfl : 0 ≤ |K.m.Cfl| := abs_nonneg _
  have hLC : 0 ≤ (B.L : ℝ) ^ 2 * |K.m.Cfl| := by positivity
  have hX₁ : |K.m.Cfl| + K.m.Cβ K.ν.βd ≤ X K := by rw [hX]; linarith only [hLC]
  have hX₂ : (B.L : ℝ) ^ 2 * |K.m.Cfl| ≤ X K := by rw [hX]; linarith only [hCβ, hCfl]
  have hflow (x : Site C.size) : (K.m.Cfl + K.m.Cβ K.ν.βd) * σ x ≤ (|K.m.Cfl| + K.m.Cβ K.ν.βd) * σ x := mul_le_mul_of_nonneg_right (by linarith only [le_abs_self K.m.Cfl]) (hσ x).1
  have hflow₁ (x : Site C.size) : (K.m.Cfl + K.m.Cβ K.ν.βd) * σ x ≤ u := by
    refine (hflow x).trans ((mul_le_mul hX₁ ((hσ x).2.1.trans ((hτσ K).trans_le (min_le_right _ _))) (hσ x).1 (hX₀ K).le).trans (le_of_eq ?_))
    rw [mul_div_cancel₀ _ (hX₀ K).ne']
  -- the allowance of the excess
  have hexc (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) : S.excess Q κ σ (fun x ↦ θ K * S.siteRadius x) (fun x ↦ Q.C₀ * Cn * κ x) x ≤ E * (θ K * S.siteRadius x) := by
    obtain ⟨q, hqe⟩ : ∃ q, q = S.common.spacingAt x / S.setting₂.D.spacingAt x := ⟨_, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hq x hx
    have h₄ := (mul_le_mul_of_nonneg_left (hflow x) h₁).trans (h₃ (add_nonneg hCfl hCβ) hX₁)
    have h₅ := hκR x hx hC₀ (by linarith only [hΛ, hC₀Cn, hΛh₀])
    have h₆ := hκR x hx (mul_nonneg hC₀ (zero_le_one.trans hCn₁)) (by linarith only [hΛ, hΛh₀])
    have h₇ : 0 ≤ θ K * S.siteRadius x := mul_nonneg hθK.le (hR x).1
    unfold OperationFamily.excess
    dsimp only
    rw [← hqe] at h₁ h₂ h₄ ⊢
    have h₈ : q ^ 2 * (5125 * N * ((K.m.Cfl + K.m.Cβ K.ν.βd) * σ x)) ≤ 5125 * N * (θ K * S.siteRadius x) := by
      calc q ^ 2 * (5125 * N * ((K.m.Cfl + K.m.Cβ K.ν.βd) * σ x)) = 5125 * N * (q * (q * ((K.m.Cfl + K.m.Cβ K.ν.βd) * σ x))) := by ring
        _ ≤ 5125 * N * (q * (θ K * S.siteRadius x)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ h₁) (by positivity)
        _ ≤ 5125 * N * (θ K * S.siteRadius x) := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h₇ h₂) (by positivity)
    rw [hE]
    linarith only [h₄, h₅, h₆, h₈]
  -- the allowance of the Hölder bound
  have hhol (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) {i : ℕ} (hi : i = S.common.toDomSeq.sc x) :
      C.spacing i / S.common.spacingAt x * (327680 * holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Q.Cd * κ x)) + C.spacing i / S.setting₂.D'.spacingAt x * ((C.L : ℝ) ^ 2 * (K.m.Cfl * σ x)) ≤ 2 * (θ K * S.siteRadius x) := by
    have e₁ : C.spacing i = S.common.spacingAt x := hi ▸ rfl
    have e₂ : S.setting₂.D'.spacingAt x = S.setting₂.D.spacingAt x := congrArg C.spacing (hunits x hx).2
    have h₁ : 327680 * holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Q.Cd * κ x) = Λh * κ x := by
      rw [holderDecayCost, hΛh, hβd, hCL]
      ring
    rw [e₁, e₂, div_self (S.common.spacingAt_pos x).ne', one_mul, h₁, hCL, ← mul_assoc ((B.L : ℝ) ^ 2)]
    have h₂ := hκR x hx hΛh₀ (by linarith only [hΛ, mul_nonneg hC₀ (zero_le_one.trans hCn₁)])
    have h₃ : (B.L : ℝ) ^ 2 * K.m.Cfl * σ x ≤ (B.L : ℝ) ^ 2 * |K.m.Cfl| * σ x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) (hσ x).1
    have h₄ := (mul_le_mul_of_nonneg_left h₃ (hq x hx).1).trans ((hq x hx).2.2 hLC hX₂)
    linarith only [h₂, h₄]
  have hhol₁ (x : Site C.size) : 2 * (θ K * S.siteRadius x) ≤ 1 / 65536 := by
    have h := mul_le_mul hc₁' (hR x).2 (hR x).1 hW₀
    linarith only [h, hW₁]
  -- the bound of the gauge transformation
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = β K * S.Φ.ρ.ρ₀ S.old + D K * a.ε n := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = D K * (a.ε n + S.Φ.ρ.ρ₀ n) := ⟨_, rfl⟩
  have he₀₀ : 0 < e₀ := he₀ ▸ add_pos (mul_pos (hβ₀ K) hr₀) (mul_pos hDK hε₀)
  have he₁₀ : 0 < e₁ := he₁ ▸ mul_pos hDK (add_pos hε₀ (hsz n le_rfl).1.1)
  have hDτ : D K * τe K = κg K * K.roomFactor / (4 * K.Cα) := by
    rw [hτe]
    field_simp
  have hβθ : β K ≤ θ K := by
    have h₁ : 1 ≤ Λ := by linarith only [hΛ, hC₀Cn, hC₀, hΛh₀]
    have h₂ : β K ≤ β K * Λ := le_mul_of_one_le_right (hβ₀ K).le h₁
    linarith only [hθβ, h₂, hβ₀ K]
  have he₀₁ (hne : S.ξ.treated.Nonempty) : e₀ ≤ κg K * K.roomFactor / (2 * K.Cα) * S.Φ.ρ.ρ₀ S.old := by
    have h₁ : D K * a.ε n ≤ κg K * K.roomFactor / (4 * K.Cα) * S.Φ.ρ.ρ₀ S.old := by
      rw [← hDτ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc₁ hne S.old le_rfl hold.le).1 hDK.le
    have h₂ : β K ≤ κg K * K.roomFactor / (4 * K.Cα) := by
      rw [le_div_iff₀ (mul_pos four_pos hCα)]
      have h := (mul_le_mul_of_nonneg_right hβθ hCα.le).trans (hc₂'.trans hW₂)
      have h' := mul_pos hκgK (hrf K).1
      linarith only [h, h']
    have h₃ : κg K * K.roomFactor / (2 * K.Cα) = 2 * (κg K * K.roomFactor / (4 * K.Cα)) := by
      field_simp
      ring
    rw [he₀, h₃]
    have h₄ := mul_le_mul_of_nonneg_right h₂ hr₀.le
    linarith only [h₁, h₄]
  have hδm : δs K * (1 + D K) ≤ min (ϑ K) (κg K) / 2 := by
    refine (mul_le_mul_of_nonneg_right ((hδse K).trans_le (min_le_right _ _)) (add_pos one_pos hDK).le).trans (le_of_eq ?_)
    have h : 1 + D K ≠ 0 := (add_pos one_pos hDK).ne'
    field_simp
  have hem : e₀ ≤ min (ϑ K) (κg K) ∧ e₁ ≤ min (ϑ K) (κg K) := by
    have h₁ := mul_le_mul_of_nonneg_left hεs hDK.le
    have h₂ := mul_le_mul_of_nonneg_left (hsz n le_rfl).1.2 hDK.le
    have h₃ : β K * S.Φ.ρ.ρ₀ S.old ≤ δs K := (mul_le_of_le_one_left hr₀.le (hβθ.trans (hc₁'.trans (hW₁.trans (by norm_num))))).trans (hsz S.old hold.le).1.2
    have h₄ := hδs K
    have h₅ : 0 < min (ϑ K) (κg K) := lt_min (hϑ K) hκgK
    exact ⟨by linarith only [he₀, h₁, h₃, hδm, h₅], by linarith only [he₁, h₁, h₂, h₄, hδm]⟩
  have he₀₂ (hne : S.ξ.treated.Nonempty) : e₀ ≤ S.small (κg K) := by
    refine (he₀₁ hne).trans (le_trans ?_ hsmall)
    refine (mul_le_mul_of_nonneg_left (hρα S.old) (div_nonneg (mul_pos hκgK (hrf K).1).le (by positivity))).trans ?_
    have h : κg K * K.roomFactor / (2 * K.Cα) * (K.Cα * S.Φ.ρ.ρ₁ S.old) = K.roomFactor * (κg K * (1 / 2 * S.Φ.ρ.ρ₁ S.old)) := by
      field_simp
    rw [h]
    exact mul_le_of_le_one_left (by positivity) (hrf K).2
  obtain ⟨η₀, hη₀, hη₁, hη₂⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ (η₀ ≤ min (ϑ K) (κg K) ∧ η₀ ≤ S.small (κg K)) ∧ ∀ x, η₀ ≤ κg K * (K.roomFactor * S.siteRadius x) := by
    obtain ⟨x₀, hx₀⟩ := Finite.exists_min S.siteRadius
    have hpos : 0 < S.siteRadius x₀ := (mul_pos (by positivity) (hsz _ (S.ℓ.sc_le x₀)).1.1).trans_le (S.siteRadius_mem x₀).1
    exact ⟨min (min (min (ϑ K) (κg K)) (S.small (κg K))) (κg K * (K.roomFactor * S.siteRadius x₀)), lt_min (lt_min (lt_min (hϑ K) hκgK) (lt_of_lt_of_le (by positivity) hsmall)) (mul_pos hκgK (mul_pos (hrf K).1 hpos)),
      ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩, fun x ↦ (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx₀ x) (hrf K).1.le) hκgK.le)⟩
  have hreg {x : Site C.size} (hx : x ∈ S.ξ.region) : S.ξ.treated.Nonempty := by
    obtain ⟨Y, hY, -⟩ := S.ξ.mem_region.1 hx
    exact ⟨Y, hY⟩
  have hscc (x : Site C.size) : S.common.toDomSeq.sc x ≤ n := by
    refine le_trans ((S.ℓ.toDomainSeq.toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).2 ?_)) (S.ℓ.sc_le x)
    exact (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).Ω_subset _ ((DomainSeq.mem_toDomSeq_Ω S.common).1 (S.common.toDomSeq.mem_sc x))
  -- the rows at a point
  have hrowV : ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.HasSource → V.IsClose (ϑ₀ K) → V.HasThirdBound → ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ (if x ∈ S.ξ.region then if S.common.toDomSeq.sc x = S.old then e₀ else e₁ else η₀) ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, ∃ Y ∈ G.lieC, ‖Y‖ ≤ (if hi : i ≤ C.k then S.rowBound (β K) (D K) ((C.cells i hi).centre b.2) else 0) ∧ C.complexAverages V.config₁ i b.1 b.2 = expU (Complex.I • Y) * (C.complexAverages V.config₂).gauge (S.common.cellGauge g) i b.1 b.2 := by
    intro L V hpt hV hcl h3
    obtain ⟨g, hgl, hgr⟩ := hrow L V hpt hV hcl h3
    refine ⟨g, fun x ↦ ?_, fun i hi b hb ↦ ?_⟩
    · obtain ⟨l, hl, hl', hgx⟩ := hgl x
      refine ⟨l, hl, hl'.trans ?_, hgx⟩
      rw [← he₀, ← he₁]
      split_ifs
      · exact le_rfl
      · exact le_rfl
      · exact hη₀.le
    · obtain ⟨Y, hY, hY', hYe⟩ := hgr i hi b hb
      refine ⟨Y, hY, ?_, hYe⟩
      rwa [dite_eq_left hi]
  refine ⟨fun i b ↦ if hi : i ≤ C.k then S.rowBound (β K) (D K) ((C.cells i hi).centre b.2) else 0, κ, σ, fun x ↦ θ K * S.siteRadius x, fun x ↦ Q.C₀ * Cn * κ x, fun x ↦ if x ∈ S.ξ.region then if S.common.toDomSeq.sc x = S.old then e₀ else e₁ else η₀, fun L ↦ ?_, fun L V hpt hV hcl h3 ↦ ⟨hrowV L V hpt hV hcl h3, fun x _ x' _ hx' ↦ (hV x').trans (hσs x x' hx')⟩, fun x hx ↦ ⟨?_, ?_, mul_nonneg hθK.le (hR x).1, fun hxr ↦ ?_, ?_⟩⟩
  rotate_left
  · exact (hexc x hx).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hc₅.trans (hW₃.trans (div_le_self hκgK.le (by norm_num)))) (hR x).1))
  · have h := hhol x hx (i := S.common.toDomSeq.sc x) rfl
    have e : C.spacing (S.common.toDomSeq.sc x) = S.common.spacingAt x := rfl
    rw [e, div_self (S.common.spacingAt_pos x).ne', one_mul] at h
    have k₁ : 2 * θ K ≤ κg K := by
      have k : θ K ≤ κg K / 2 ^ 26 := hc₁'.trans hW₃
      have k' : κg K / 2 ^ 26 ≤ κg K / 2 := div_le_div_of_nonneg_left hκgK.le (by norm_num) (by norm_num)
      linarith only [k, k']
    exact h.trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right k₁ (hR x).1))
  · dsimp only
    rw [ite_eq_right hxr]
    exact (hη₂ x).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hR x).1 (hrf K).2) hκgK.le)
  · have h : Q.C₀ * κ x ≤ θ K * S.siteRadius x := hκR x hx hC₀ (by linarith only [hΛ, hC₀Cn, hΛh₀])
    have k₁ : 2 * θ K ≤ κg K := by
      have k : θ K ≤ κg K / 2 ^ 26 := hc₁'.trans hW₃
      have k' : κg K / 2 ^ 26 ≤ κg K / 2 := div_le_div_of_nonneg_left hκgK.le (by norm_num) (by norm_num)
      linarith only [k, k']
    have h' : 2 * θ K * S.siteRadius x ≤ κg K * S.siteRadius x := mul_le_mul_of_nonneg_right k₁ (hR x).1
    linarith only [h, h']
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩, fun i hi b _ ↦ ?_, fun y hy ↦ ?_, hκp, fun x _ i hi b _ ↦ ?_, fun x hx ↦ ?_, fun x _ ↦ (hflow₁ x).trans hu₁, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, fun b _ μ _ ↦ ?_, fun v hv ↦ ?_,
    fun v hv x _ x' _ hx' ↦ ((hsrcL L.toSecondLink).1 v hv x').trans (hσs x x' hx'), fun x hx ↦ ?_, fun x hx i hi hil m hm ↦ ?_, fun y hy ↦ ?_, fun x _ ↦ ?_, fun x hx ↦ ⟨?_, fun hxn hsc ↦ ?_⟩⟩
  · -- the gauge transformation against the unit of the old order
    dsimp only
    split_ifs with hxr hxo
    · exact ⟨he₀₀, hem.1⟩
    · exact ⟨he₁₀, hem.2⟩
    · exact ⟨hη₀, hη₁.1⟩
  · -- the blocks
    dsimp only
    by_cases hxr : x ∈ S.ξ.region
    · rw [ite_eq_left hxr, ite_eq_left ((S.bc_common_mem_region_iff (hscc x)).2 hxr), SmallFieldBlocks.sc_bc S.common.toDomSeq x]
    · rw [ite_eq_right hxr, ite_eq_right fun h ↦ hxr ((S.bc_common_mem_region_iff (hscc x)).1 h)]
  · -- the gauge transformation against the room of the rotations
    dsimp only
    split_ifs with hxr hxo
    · have h₁ : S.Φ.ρ.ρ₀ S.old ≤ S.siteRadius x := by
        rw [siteRadius, ite_eq_left hxr, one_mul]
        exact hmono _ _ (oldOrder_le_sc hx hxr) (S.ℓ.sc_le x)
      have h₂ : κg K * K.roomFactor / (2 * K.Cα) ≤ κg K * K.roomFactor := div_le_self (mul_pos hκgK (hrf K).1).le (by linarith only [hCα₁])
      calc e₀ ≤ κg K * K.roomFactor / (2 * K.Cα) * S.Φ.ρ.ρ₀ S.old := he₀₁ (hreg hxr)
        _ ≤ κg K * K.roomFactor * S.siteRadius x := mul_le_mul h₂ h₁ hr₀.le (mul_pos hκgK (hrf K).1).le
        _ = κg K * (K.roomFactor * S.siteRadius x) := mul_assoc _ _ _
        _ ≤ κg K * S.room x := mul_le_mul_of_nonneg_left (hroom x hx) hκgK.le
    · have h₁ : D K * a.ε n ≤ κg K * K.roomFactor / (4 * K.Cα) * S.siteRadius x := by
        rw [← hDτ, mul_assoc, siteRadius, ite_eq_left hxr, one_mul]
        exact mul_le_mul_of_nonneg_left (hc₁ (hreg hxr) _ (oldOrder_le_sc hx hxr) (S.ℓ.sc_le x)).1 hDK.le
      have h₂ : κg K * K.roomFactor / (4 * K.Cα) ≤ κg K * K.roomFactor / 4 := div_le_div_of_nonneg_left (mul_pos hκgK (hrf K).1).le four_pos (by linarith only [hCα₁])
      have h₃ := mul_le_mul_of_nonneg_right h₂ (hR x).1
      have h₄ := mul_le_mul_of_nonneg_left (hroom x hx) hκgK.le
      have h₅ : D K * S.Φ.ρ.ρ₀ n ≤ κg K / 2 * S.room x := by
        refine (mul_le_mul_of_nonneg_left (hregr x hx hxr) hDK.le).trans (le_of_eq ?_)
        field_simp
      have h₆ : 0 ≤ κg K * (K.roomFactor * S.siteRadius x) := mul_nonneg hκgK.le (mul_nonneg (hrf K).1.le (hR x).1)
      linarith only [he₁, h₁, h₃, h₄, h₅, h₆]
    · exact (hη₂ x).trans (mul_le_mul_of_nonneg_left (hroom x hx) hκgK.le)
  · -- the comparison against the room of the rotations
    have h₁ := hκR x hx hC₀ (by linarith only [hΛ, hC₀Cn, hΛh₀])
    have h₂ : θ K ≤ κg K * K.roomFactor / 2 ^ 26 := hc₁'.trans hW₂
    have h₃ := mul_le_mul_of_nonneg_right h₂ (hR x).1
    have h₄ := mul_le_mul_of_nonneg_left (hroom x hx) hκgK.le
    have h₅ : 0 ≤ κg K * (K.roomFactor * S.siteRadius x) := mul_nonneg hκgK.le (mul_nonneg (hrf K).1.le (hR x).1)
    linarith only [h₁, h₃, h₄, h₅]
  · -- the averages
    dsimp only
    rw [dite_eq_left hi]
    have hC : 1 ≤ 2 ^ 16 * (Q.C₀ + 1) * (1 + ϑ K) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith only [hC₀])) (by linarith only [hϑ K])
    have hm : 0 ≤ min (ϑ K) (κg K) := (lt_min (hϑ K) (hκg K)).le
    exact ⟨(hκ₀ _).trans ((hτκ K).trans_le (min_le_left _ _)), (hκ₀ _).trans ((hτκ K).trans_le ((min_le_right _ _).trans ((div_le_self hm hC).trans (min_le_left _ _))))⟩
  · -- the rows
    exact hrowV L.toSecondLink (L.toSecondLink.member (y * Complex.I)) (L.toSecondLink.isPoint_member hy) ((hsrcL L.toSecondLink).1 y hy) (hclL L y hy) (L.hasThirdBound_member hy)
  · dsimp only
    rw [dite_eq_left hi]
    exact (hκ x).2.2.1 _
  · -- the segment of the argument
    rw [hCL]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hu₂
    linarith only [ht₀, hτ₀, hflow₁ x]
  · linarith only [(hC₀κ x).2]
  · have h := hhol₁ x
    dsimp only
    linarith only [h]
  · exact mul_le_mul_of_nonneg_right hC₀Cn (hκp x).le
  · have h := (hκ b.2).2.2.2.1 μ
    rw [hCL, ← hCn] at h
    dsimp only
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hC₀
  · -- the form of the argument
    obtain ⟨h₁, h₂⟩ := S.argumentForm L.toSecondLink hv
    exact ⟨h₁, fun x hx ↦ (h₂ x hx).trans (mul_le_mul_of_nonneg_right hcb (hR x).1)⟩
  · -- the excess
    refine (hexc x hx).trans ?_
    have h := mul_le_mul hc₅ (hR x).2 (hR x).1 hW₀
    linarith only [h, hW₁]
  · -- the layers
    obtain ⟨-, hi₂, him, hR₁, hR₂⟩ := S.outerLayers hx hi hil hm
    have hmn : m ≤ n := hm.le
    have hcs : C.spacing i / S.common.spacingAt x = 1 := by
      rw [hi₂]
      exact div_self (S.common.spacingAt_pos x).ne'
    have hJ : S.outerRadii.CJ = K.CJ := hρCJ
    have hA : S.outerRadii.Cα = K.Cα := hρCα
    obtain ⟨ω, hωe⟩ : ∃ ω, ω = min (S.outerRadii.β * S.outerRadii.θ / 2) ((1 - S.outerRadii.θ) * (1 - S.outerRadii.β)) := ⟨_, rfl⟩
    have hω' : 1 / 256 ≤ ω := hωe ▸ hω
    have hexc₁ : 20 * K.CJ * K.Cα * S.excess Q κ σ (fun x ↦ θ K * S.siteRadius x) (fun x ↦ Q.C₀ * Cn * κ x) x ≤ 1 / 512 * S.siteRadius x := by
      have h₁ : 0 ≤ 20 * K.CJ * K.Cα := by positivity
      refine (mul_le_mul_of_nonneg_left (hexc x hx) h₁).trans ?_
      have h₂ := mul_le_mul_of_nonneg_right (hc₃.trans hW₁) (hR x).1
      have h₃ := (hR x).1
      linarith only [h₂, h₃]
    have hhol₂ : 32768 * (1 + S.outerRadii.ρ₁ i) * (C.spacing i / S.common.spacingAt x * (327680 * holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Q.Cd * κ x)) + C.spacing i / S.setting₂.D'.spacingAt x * ((C.L : ℝ) ^ 2 * (K.m.Cfl * σ x))) ≤ 131072 * (θ K * S.siteRadius x) := by
      have h₁ := hhol x hx hi₂
      have h₂ := hρ₁₁ i hi
      have h₃ : 0 ≤ S.outerRadii.ρ₁ i := (mul_nonneg (by norm_num) (hV.ρ₁_nonneg i)).trans (hρ₁' i).1
      have h₄ : 0 ≤ θ K * S.siteRadius x := mul_nonneg hθK.le (hR x).1
      refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
      have h₅ := mul_le_mul_of_nonneg_right h₂ h₄
      linarith only [h₅]
    -- the radii in a form `pρ` with a factor `p` in `[0, 1]`
    have hroom₁ {p : ℝ} {j : ℕ} (hp : 0 ≤ p) (hRp : S.siteRadius x = p * S.Φ.ρ.ρ₀ j) : 1 / 512 * S.siteRadius x ≤ ω * p * S.outerRadii.ρ₀ j ∧ 131072 * (θ K * S.siteRadius x) ≤ ω * p * S.outerRadii.ρ₁ j := by
      have k₁ : 1 / 256 * p ≤ ω * p := mul_le_mul_of_nonneg_right hω' hp
      have k₀ : 0 ≤ ω * p := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 256).trans hω') hp
      have k₂ := hV.ρ₀_nonneg j
      have k₃ := hV.ρ₁_nonneg j
      constructor
      · refine le_trans (le_of_eq ?_) (mul_le_mul k₁ (hρ₀' j).1 (by positivity) k₀)
        rw [hRp]
        ring
      · refine le_trans ?_ (mul_le_mul k₁ (hρ₁' j).1 (by positivity) k₀)
        rw [hRp]
        have k₄ : θ K * (p * S.Φ.ρ.ρ₀ j) ≤ W * (p * S.Φ.ρ.ρ₁ j) := by
          calc θ K * (p * S.Φ.ρ.ρ₀ j) ≤ θ K * (p * (K.Cα * S.Φ.ρ.ρ₁ j)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hρα j) hp) hθK.le
            _ = θ K * K.Cα * (p * S.Φ.ρ.ρ₁ j) := by ring
            _ ≤ W * (p * S.Φ.ρ.ρ₁ j) := mul_le_mul_of_nonneg_right hc₂' (mul_nonneg hp k₃)
        have k₅ := mul_le_mul_of_nonneg_right hW₁ (mul_nonneg hp k₃)
        linarith only [k₄, k₅]
    have hhol₃ := (hhol x hx hi₂).trans (hhol₁ x)
    rw [hcs] at hhol₂ hhol₃
    rw [hJ, hA, hcs, one_mul, ← hωe]
    refine ⟨hi₂.le, hi₂ ▸ him, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
    · exact hexc₁.trans (hroom₁ (by positivity) (hR₁ h)).1
    · have k := (hroom₁ (p := 1) zero_le_one ((hR₂ h).trans (one_mul _).symm)).1
      rw [mul_one] at k
      exact hexc₁.trans k
    · refine ⟨hhol₃, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [← hωe]
        exact hhol₂.trans (hroom₁ (by positivity) (hR₁ h)).2
      · have k := (hroom₁ (p := 1) zero_le_one ((hR₂ h).trans (one_mul _).symm)).2
        rw [mul_one] at k
        rw [← hωe]
        exact hhol₂.trans k
  · -- the source of the flow
    have h := (L.output y hy).chainLink.isFlowArgument.isFlowSource
    refine { h with norm_le := fun x _ ↦ ?_ }
    refine (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource (β := K.ν.βd) K.hν.2.2.1).trans ((((hsrcL L.toSecondLink).1 y hy x).trans (hσs x x ?_)).trans ((hσ x).2.1.trans ((hτσ K).trans_le (min_le_left _ _))))
    rw [Transports.d1_self]
    exact Nat.zero_le _
  · have h₁ := (hC₀κ x).1.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h₂ := hϑ K
    linarith only [h₁, h₂]
  · have h₁ := (hC₀κ x).1.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    linarith only [h₁, hκgK]
  · -- near the old region
    have hl : S.ℓ.toDomainSeq.toDomSeq.sc x = S.old := (hunits x hx).1.symm.trans hsc
    have hxr : x ∈ S.ξ.region := by
      by_contra h
      have k₁ := S.A.h𝒳.sc_chainNewSeq_of_notMem S.A.hL h
      have k₂ : n ≤ (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x := ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff x n).1 ((DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).2 hxn)
      rw [k₁, hl] at k₂
      exact absurd k₂ (not_le.2 hold)
    have hne := hreg hxr
    have hRo : S.siteRadius x ≤ K.Cα * S.Φ.ρ.ρ₁ S.old := (hl ▸ (S.siteRadius_mem x).2).trans (hρα S.old)
    have hθR : θ K * S.siteRadius x ≤ W * S.Φ.ρ.ρ₁ S.old := by
      refine (mul_le_mul_of_nonneg_left hRo hθK.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc₂' hr₁.le
    have hWr : W * S.Φ.ρ.ρ₁ S.old ≤ κg K / 2 ^ 26 * S.Φ.ρ.ρ₁ S.old := mul_le_mul_of_nonneg_right hW₃ hr₁.le
    have hκr : 0 < κg K * S.Φ.ρ.ρ₁ S.old := mul_pos hκgK hr₁
    have hJ : S.outerRadii.CJ = K.CJ := hρCJ
    have hA : S.outerRadii.Cα = K.Cα := hρCα
    have hvo : S.outerRadii.IsValid N S.Φ.D₀.toSeqDom.L := (hV.narrow (σ := 1 / 2) (by rw [S.hρ]; change (0 : ℝ) < 1 / 8; norm_num) (by norm_num) (by norm_num)).outer (by rw [S.hρ]; change (0 : ℝ) < 1 / 8; norm_num) n
    refine ⟨by
      dsimp only
      rw [ite_eq_left hxr, ite_eq_left hsc]
      exact he₀₂ hne, ?_, ?_, fun m hm ↦ ?_⟩
    · have h₁ := hκR x hx hC₀ (by linarith only [hΛ, hC₀Cn, hΛh₀])
      linarith only [h₁, hθR, hWr, hsmall, hκr]
    · rw [hJ, hA]
      have h₁ : 320 * K.CJ * K.Cα * S.excess Q κ σ (fun x ↦ θ K * S.siteRadius x) (fun x ↦ Q.C₀ * Cn * κ x) x ≤ 320 * (W * S.Φ.ρ.ρ₁ S.old) := by
        calc 320 * K.CJ * K.Cα * S.excess Q κ σ (fun x ↦ θ K * S.siteRadius x) (fun x ↦ Q.C₀ * Cn * κ x) x ≤ 320 * K.CJ * K.Cα * (E * (θ K * (K.Cα * S.Φ.ρ.ρ₁ S.old))) :=
              mul_le_mul_of_nonneg_left ((hexc x hx).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRo hθK.le) (zero_le_one.trans hE₁))) (by positivity)
          _ = 320 * (W * S.Φ.ρ.ρ₁ S.old) := by
              rw [← hc₄]
              ring
      linarith only [h₁, hWr, hsmall, hκr]
    · have hmn : m = n := by
        refine le_antisymm hm.le (not_lt.1 fun h ↦ hm.notMem h ?_)
        rw [S.hpΩ]
        exact (S.Φ.D₀.ef_cast_mem_toTorus_iff (Y := (S.A.h𝒳.chainNewSeq S.A.hL).Ω (m + 1)) (x := x)).2 ((S.A.h𝒳.chainNewSeq S.A.hL).Ω_anti (i := m + 1) (j := n) h hxn)
      subst hmn
      have hratio : 0 ≤ C.spacing S.old / C.spacing m := (div_pos (C.spacing_pos _) (C.spacing_pos _)).le
      have hθ₁ : S.outerRadii.θ * layerFactor S.outerRadii.β S.n m ≤ 1 := by
        rw [layerFactor_self, mul_one]
        exact hvo.lt_one.le
      have hτ₂ : min (τe K) (κg K / (4 * K.Cα)) ≤ κg K / (4 * K.Cα) := min_le_right _ _
      have h₀ : C.spacing S.old / C.spacing m * (S.outerRadii.θ * layerFactor S.outerRadii.β S.n m * S.outerRadii.ρ₀ m) ≤ κg K / 4 * S.Φ.ρ.ρ₁ S.old := by
        calc C.spacing S.old / C.spacing m * (S.outerRadii.θ * layerFactor S.outerRadii.β S.n m * S.outerRadii.ρ₀ m) ≤ C.spacing S.old / C.spacing m * S.Φ.ρ.ρ₀ m :=
              mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (hvo.ρ₀_nonneg m) hθ₁).trans (hρ₀' m).2) hratio
          _ ≤ κg K / (4 * K.Cα) * (K.Cα * S.Φ.ρ.ρ₁ S.old) := (hdep' hne hV.ρ₀_nonneg hV.growth₀).trans (mul_le_mul hτ₂ (hρα S.old) hr₀.le (by positivity))
          _ = κg K / 4 * S.Φ.ρ.ρ₁ S.old := by field_simp
      have h₁ : C.spacing S.old / C.spacing m * (S.outerRadii.θ * layerFactor S.outerRadii.β S.n m * S.outerRadii.ρ₁ m) ≤ κg K / 4 * S.Φ.ρ.ρ₁ S.old := by
        have k : κg K / (4 * K.Cα) ≤ κg K / 4 := div_le_div_of_nonneg_left hκgK.le four_pos (by linarith only [hCα₁])
        calc C.spacing S.old / C.spacing m * (S.outerRadii.θ * layerFactor S.outerRadii.β S.n m * S.outerRadii.ρ₁ m) ≤ C.spacing S.old / C.spacing m * S.Φ.ρ.ρ₁ m :=
              mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (hvo.ρ₁_nonneg m) hθ₁).trans (hρ₁' m).2) hratio
          _ ≤ κg K / 4 * S.Φ.ρ.ρ₁ S.old := (hdep' hne hV.ρ₁_nonneg hV.growth₁).trans (mul_le_mul_of_nonneg_right (hτ₂.trans k) hr₁.le)
      refine ⟨hold.le, by linarith only [h₀, hsmall], by linarith only [h₁, hsmall], (hhol x hx hsc.symm).trans (hhol₁ x), ?_⟩
      have h₂ := hhol x hx hsc.symm
      have h₃ := hρ₁₁ S.old hold.le
      have h₄ : 0 ≤ S.outerRadii.ρ₁ S.old := hvo.ρ₁_nonneg _
      have h₅ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 32768 * (1 + S.outerRadii.ρ₁ S.old) by positivity)
      have h₆ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hθK.le (hR x).1)
      linarith only [h₁, h₅, h₆, hθR, hWr, hsmall, hκr]

/-- **The comparison of the averages, the sources, and the allowances** (Core, `prop:second-configuration`, `prop:chain-excess`): the averages of the second and the third configuration differ by rows with decay, in a gauge which is close to
`1` in the unit of the old region, and the excess is within the room of the radii. -/
theorem forSmall_outerRows [ConnectedSpace G.carrier] (B : OperationBase G) (Q : OuterConstants) {ϑ κg : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) (hκg : ∀ K, 0 < κg K) (hκgb : OperationConstants.IsBoundaryFree κg) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ L : S.ThirdLink,
    ∃ (κ₀ : ∀ i, Fin 4 × Site (C.cellNum i) → ℝ) (κ σ ϱd s ηg : Site C.size → ℝ),
      (∀ x, 0 < ηg x ∧ ηg x ≤ min (ϑ K) (κg K)) ∧ (∀ x, ηg (SmallFieldBlocks.bc S.common.toDomSeq x) ≤ ηg x) ∧ (∀ x ∈ S.A.outerReadingSet, ηg x ≤ κg K * S.room x ∧ 2 * (Q.C₀ * κ x) ≤ κg K * S.room x) ∧
      (∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, κ₀ i b ≤ 1 / 2 ^ 30 ∧ κ₀ i b ≤ ϑ K) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ ηg x ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ C.complexAverages (S.config₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (C.complexAverages (S.config₂ (y * Complex.I))).gauge (S.common.cellGauge g) i b.1 b.2) ∧
      (∀ x, 0 < κ x) ∧
      (∀ x ∈ S.D.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport), ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, κ₀ i b ≤ κ x * Real.exp (Q.δ * S.common.siteDist (SmallFieldBlocks.bc S.common.toDomSeq x) ((C.cells i hi).centre b.2))) ∧
      (∀ x ∈ S.A.outerReadingSet, 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (S.t₀ + S.τ₀ + (K.m.Cfl + K.m.Cβ K.ν.βd) * σ x) ≤ 1) ∧
      (∀ x ∈ S.A.outerReadingSet, (K.m.Cfl + K.m.Cβ K.ν.βd) * σ x ≤ 1 / 8192) ∧
      (∀ x ∈ S.A.outerReadingSet, 4 * (Q.C₀ * κ x) ≤ 1 / 8192) ∧
      (∀ x ∈ S.A.outerReadingSet, ϱd x ≤ 1 / 8192) ∧
      (∀ x ∈ S.A.outerReadingSet, Q.C₀ * κ x ≤ s x) ∧
      (∀ b ∈ innerBondsIn S.A.outerReadingSet, ∀ μ ≠ b.1, Q.C₀ * κ (b.2 - unit _ μ) ≤ s b.2) ∧
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn S.A.outerReadingSet, L.𝔄 (v * Complex.I) b.1 b.2 ∈ G.lieC) ∧ ∀ x ∈ S.A.outerReadingSet, unitNorm S.realField (L.𝔄 (v * Complex.I)) (S.common.spacingAt x) x ≤ ϱd x) ∧
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.outerReadingSet, ∀ x' ∈ S.setting₂.Y, d1 x' x ≤ C.L ^ S.setting₂.D.toDomSeq.sc x → S.setting₂.linkSource K.ν.rate K.ν.βd S.realField (L.flow (v * Complex.I)).move (L.flow (v * Complex.I)).exponent x' ≤ σ x) ∧
      (∀ x ∈ S.A.outerReadingSet, (S.excess Q κ σ ϱd s) x ≤ 1 / 1024) ∧
      (∀ x ∈ S.A.outerReadingSet, ∀ i ≤ S.n, x ∈ layerOf S.ℓ.Ω S.n S.A.outerReadingSet i → ∀ m, InLayer S.Φ.D₀.toSeqDom S.p.Ω S.n m (x.cast S.Φ.D₀.size_eq_N0) → i ≤ S.common.toDomSeq.sc x ∧ S.common.toDomSeq.sc x ≤ m ∧ (i = m → 20 * S.outerRadii.CJ * S.outerRadii.Cα * (S.excess Q κ σ ϱd s) x ≤ min (S.outerRadii.β * S.outerRadii.θ / 2) ((1 - S.outerRadii.θ) * (1 - S.outerRadii.β)) * 2⁻¹ ^ (S.n - m) * S.outerRadii.ρ₀ m) ∧ (i < m → 20 * S.outerRadii.CJ * S.outerRadii.Cα * (C.spacing i / S.common.spacingAt x * (S.excess Q κ σ ϱd s) x) ≤ min (S.outerRadii.β * S.outerRadii.θ / 2) ((1 - S.outerRadii.θ) * (1 - S.outerRadii.β)) * S.outerRadii.ρ₀ i) ∧ holderRadiiRoom S.outerRadii.θ S.outerRadii.β S.outerRadii.ρ₁ S.n i m (C.spacing i / S.common.spacingAt x * (327680 * holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Q.Cd * κ x)) + C.spacing i / S.setting₂.D'.spacingAt x * ((C.L : ℝ) ^ 2 * (K.m.Cfl * σ x)))) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, S.setting₂.IsFlowSource K.ν.rate (ϑ K) S.base₂ (L.flow (y * Complex.I)).move (L.flow (y * Complex.I)).exponent) ∧
      (∀ x ∈ S.A.outerReadingSet, Q.C₀ * κ x ≤ (ϑ K)) ∧
      (∀ x ∈ S.A.outerReadingSet, 2 * (Q.C₀ * κ x) ≤ κg K ∧ (x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n → S.common.toDomSeq.sc x = S.old → ηg x ≤ S.small (κg K) ∧ 2 * (Q.C₀ * κ x) ≤ S.small (κg K) ∧ 320 * S.outerRadii.CJ * S.outerRadii.Cα * S.excess Q κ σ ϱd s x ≤ S.small (κg K) ∧ ∀ m, InLayer S.Φ.D₀.toSeqDom S.p.Ω S.n m (x.cast S.Φ.D₀.size_eq_N0) → S.old ≤ m ∧ C.spacing S.old / C.spacing m * (S.outerRadii.θ * layerFactor S.outerRadii.β S.n m * S.outerRadii.ρ₀ m) ≤ S.small (κg K) / 2 ∧ C.spacing S.old / C.spacing m * (S.outerRadii.θ * layerFactor S.outerRadii.β S.n m * S.outerRadii.ρ₁ m) ≤ S.small (κg K) / 2 ∧ holderRadiiTarget C.toScales S.outerRadii.θ S.outerRadii.β S.outerRadii.ρ₁ S.n S.old m (C.spacing S.old / S.common.spacingAt x * (327680 * holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Q.Cd * κ x)) + C.spacing S.old / S.setting₂.D'.spacingAt x * ((C.L : ℝ) ^ 2 * (K.m.Cfl * σ x))) (S.small (κg K)))) := by
  obtain ⟨ϑ₀, -, H⟩ := forSmall_outerRows_point B Q hϑ hκg hκgb
  refine H.mono ?_
  intro K T f c ϖ a C n S ⟨κ₀, κ, σ, ϱd, s, ηg, H₁, _⟩ L
  exact ⟨κ₀, κ, σ, ϱd, s, ηg, H₁ L⟩

end CoreLean.WilsonLoop

end
