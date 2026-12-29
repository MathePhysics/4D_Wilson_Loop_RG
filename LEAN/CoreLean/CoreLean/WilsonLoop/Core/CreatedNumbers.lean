module

public import CoreLean.StepRate
public import CoreLean.CubeField6
public import CoreLean.WilsonLoop.Core.CreatedInputOf
public import CoreLean.WilsonLoop.Core.CreatedConstants
public import CoreLean.WilsonLoop.Core.SmallCouplings

@[expose] public section

/-!
# The numbers of the new `𝐑`-terms of a step

Core (`BALABAN_CORE.tex`), `lem:step-r-constants` and the proof of `thm:step-density`, "The numbers" and "The condition of the shifted data". The step has the
threshold `ε^f` and sharp cut-offs at `𝗍 = ⅗ε^f/g`; the bound `ε'_V = 2ε_V(1 + 32M⁸𝗍²) + 2ε_W` of the shifted data contains the bound `ε_W` of the old `𝐑`-terms.

* `createdMoves`: the numbers of the moves for the radii `a₀`, `a₁` of the pairs and the radius `ρ₂` of the discs.
* `createdRatio`, `epsHm_le_ratio`: the quotient `ε^m_H/ε'_V` is bounded.
* `FluctStep.exists_createdNums_of`: the numbers `CreatedNums` from inequalities on the threshold, and the bound of the new terms.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage
open CoreLean.WilsonLoop (FinerIdx MoveNums createdConst kappaC)

variable {N : ℕ} [NeZero N]

/-- **The numbers of the moves** of the pairs with the radii `a₀`, `a₁`, for the discs of the radius `½ρ₂`. -/
def createdMoves (L M Br a₀ a₁ ρ₂ Λ : ℝ) : MoveNums where
  tA := 12 * M * Br * a₀ / L
  tJ := 5 * max a₀ a₁ / L
  ts := ρ₂ / 2
  T := 12 * (5 * max a₀ a₁ / L) + 2 * (12 * M * Br * a₀ / L) + ρ₂
  Λ := Λ

theorem createdMoves_good {L M Br a₀ a₁ ρ₂ Λ : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hBr : 0 ≤ Br) (h0 : 0 < a₀) (hρ : 0 < ρ₂) (hΛ : 0 < Λ)
    (hT : (createdMoves L M Br a₀ a₁ ρ₂ Λ).T ≤ 1 / 256) : (createdMoves L M Br a₀ a₁ ρ₂ Λ).GoodPair := by
  have h1 : 0 ≤ 5 * max a₀ a₁ / L := div_nonneg (mul_nonneg (by norm_num) (h0.le.trans (le_max_left _ _))) hL.le
  have h2 : 0 ≤ 12 * M * Br * a₀ / L := by positivity
  have h3 : 12 * (5 * max a₀ a₁ / L) + 2 * (12 * M * Br * a₀ / L) + ρ₂ ≤ 1 / 256 := hT
  exact { T_pos := show 0 < 12 * (5 * max a₀ a₁ / L) + 2 * (12 * M * Br * a₀ / L) + ρ₂ by linarith only [h1, h2, hρ]
          T_le := hT.trans (by norm_num)
          tA_le := show 12 * M * Br * a₀ / L ≤ 1 / 256 by linarith only [h1, h2, h3, hρ]
          tJ_le := show 3 * (5 * max a₀ a₁ / L) ≤ 1 / 256 by linarith only [h1, h2, h3, hρ]
          sum_le := show 12 * (5 * max a₀ a₁ / L) + 2 * (12 * M * Br * a₀ / L) ≤ 12 * (5 * max a₀ a₁ / L) + 2 * (12 * M * Br * a₀ / L) + ρ₂ by linarith only [hρ]
          ts_le := show 2 * (ρ₂ / 2) ≤ 12 * (5 * max a₀ a₁ / L) + 2 * (12 * M * Br * a₀ / L) + ρ₂ by linarith only [h1, h2]
          Λ_pos := hΛ }

/-- **The bound of the quotient `ε^m_H/ε'_V`** for a Gaussian factor which is at most `C_wε'_V`. -/
def createdRatio (cA E₀ κ L M Cw : ℝ) : ℝ :=
  4 * L ^ (4 : ℕ) * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ (4 : ℕ)) * Real.exp (19 * κ + 2 ^ 9 + alp4 cA E₀ M) * (M ^ (8 : ℕ) / cA) +
    8 * (L * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32) * Cw

theorem createdRatio_pos {cA E₀ κ L M Cw : ℝ} (hcA : 0 < cA) (hL : 0 < L) (hM : 0 < M) (hCw : 0 ≤ Cw) : 0 < createdRatio cA E₀ κ L M Cw := by
  have h7 := PolymerGrid.D7_pos
  unfold createdRatio
  positivity

theorem epsHm_le_ratio {cA E₀ κ L M Cw x t : ℝ} (hw : wM cA M t ≤ Cw * x) : epsHm cA E₀ x κ L M t 0 ≤ createdRatio cA E₀ κ L M Cw * x := by
  have h1 : epsHm cA E₀ x κ L M t 0 = 4 * L ^ (4 : ℕ) * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ (4 : ℕ)) * Real.exp (19 * κ + 2 ^ 9 + alp4 cA E₀ M) *
      (M ^ (8 : ℕ) * x / cA) + 8 * (L * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32) * wM cA M t := by
    unfold epsHm epsH
    rw [mul_zero, mul_zero, Real.exp_zero, one_mul, one_mul]
  have h2 : 0 ≤ 8 * (L * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32) := by positivity
  rw [h1]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hw h2) _).trans (le_of_eq ?_)
  unfold createdRatio
  ring

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)

include X in
/-- **The Gaussian factor at the threshold `𝗍 = ⅗ε^f/g`** is at most `ε^f`, by the second condition on the threshold. -/
theorem wM_le_εf : wM 𝔫.cA ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (3 / 5 * (𝔫.εf / 𝒞.g)) ≤ 𝔫.εf := by
  refine le_trans (Real.exp_le_exp.2 ?_) X.thr₂
  have hcA : 0 < 𝔫.cA := X.act.1
  have hM : 0 < (𝒢.S.L : ℝ) ^ 𝒢.S.mM := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
  have h1 : 16 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ) / 𝔫.cA ≤ c11n 𝔫.cA E₀ κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) 𝔫.C₁₀ 𝔫.q :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 0 < 16 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ) / 𝔫.cA := by positivity
  have h3 := div_le_div_of_nonneg_left (sq_nonneg (𝔫.εf / 𝒞.g)) h2 h1
  have h4 : (𝔫.εf / 𝒞.g) ^ 2 / (16 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ) / 𝔫.cA) = 1 / 16 * (gam2 𝔫.cA ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) * (𝔫.εf / 𝒞.g) ^ 2) := by
    unfold gam2
    field_simp
  have h5 : 0 ≤ gam2 𝔫.cA ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) * (𝔫.εf / 𝒞.g) ^ 2 := by unfold gam2; positivity
  rw [h4] at h3
  rw [neg_div]
  have h6 : -(2 / 9) * gam2 𝔫.cA ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) * (3 / 5 * (𝔫.εf / 𝒞.g)) ^ (2 : ℕ) = -(2 / 25 * (gam2 𝔫.cA ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) * (𝔫.εf / 𝒞.g) ^ 2)) := by
    ring
  rw [h6]
  linarith only [h3, h5]

variable {X}

/-- **The numbers of the new terms** for a step with sharp cut-offs, from inequalities on its threshold. The number `δ` makes the bound `ε_W` positive. -/
theorem exists_createdNums_of (hS : X.Sharp) (hE : 1 ≤ E₀) {F : WalkNums} {κp c₁₂ C₁₉ : ℝ} {T : Finset (FinerIdx 𝒢.step.lt_k.le)} {m : MoveNums} {Bb : ℝ}
    {ϱ : Fin (n + 1) → ℝ} {α b₀ b₁ cζ δ η Cr : ℝ} (hκ : 5 * (kappaC + 6) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hβ : 𝒢.Q.βd = F.β)
    (hω : (𝒢.S.L : ℝ) ^ 4 * WilsonLoop.layerOmega 𝒢.S F ≤ 1 / 2) (hα : 0 ≤ α) (hα' : 6 *
        (𝒢.S.L : ℝ) ^ 3 * α ≤ 1) (hm : m.GoodPair) (_hts : 0 < m.ts)
    (hϱ : ∀ j, 0 ≤ ϱ j) (hη : η = 2 * (𝒢.S.L : ℝ) ^ 3 * WilsonLoop.FieldNums.η₀ X.hmw X.hC F κp C₁₉ Bb) (hη0 : 0 < η) (hηs : 2 * η ≤ m.ts)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) W, ZetaBounds 𝒢.S W n cζ (StepCubes.stepZeta 𝒢.S n k))
    (hrows : 16 * Real.exp (112 * κp) * Bb ≤ c₁₂) (hδ : 0 < δ)
    (hCr : Cr = createdRatio 𝔫.cA E₀ κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (1 / (2 * (𝔫.C₁₀ * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q))))
    {εV σ εV' : ℝ} (hεV : εV = 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) (hσ : σ = createdConst 𝒢.S m η cζ (∑ j ∈ T.image Sigma.fst, ϱ j) / E₀) (hσ0 : 0 ≤ σ)
    (hεV' : εV' = 2 * (εV * (1 + 32 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (8 : ℕ) * (3 / 5 * (𝔫.εf / 𝒞.g)) ^ 2)) + 2 * (σ + δ))
    (h1 : 2 ^ 11 * (Cr * εV') ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ))) (h2 : 2 * εV' * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (8 : ℕ) ≤ 𝔫.cA) :
    ∃ ν' : X.CreatedNums F κp c₁₂ C₁₉ T m Bb (3 / 5 * (𝔫.εf / 𝒞.g)) ϱ, ν'.α = α ∧ ν'.b₀ = b₀ ∧ ν'.b₁ = b₁ ∧ ν'.κr = 5 / 4 * κ ∧
      2 ^ 13 * PolymerGrid.C7 * epsHm 𝔫.cA E₀ ν'.εV' κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (3 / 5 * (𝔫.εf / 𝒞.g)) 0 * (ν'.εW / ν'.εV') ≤
        Cr * (2 ^ 13 * PolymerGrid.C7 * σ) + Cr * (2 ^ 13 * PolymerGrid.C7 * δ) := by
  have hcA : 0 < 𝔫.cA := X.act.1
  have hL0 : (0 : ℝ) < 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
  have hM : 0 < (𝒢.S.L : ℝ) ^ 𝒢.S.mM := pow_pos hL0 _
  have hE0 : 0 < E₀ := zero_lt_one.trans_le hE
  have hg := 𝒞.g_pos
  have hf := X.εf_pos
  have hC := X.C₁₀_pos
  have ht : 0 < 3 / 5 * (𝔫.εf / 𝒞.g) := by positivity
  obtain ⟨M, hMd⟩ : ∃ M, M = (𝒢.S.L : ℝ) ^ 𝒢.S.mM := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t, t = 3 / 5 * (𝔫.εf / 𝒞.g) := ⟨_, rfl⟩
  have hq : 0 < M ^ 𝔫.q := by rw [hMd]; exact pow_pos hM _
  have hεV0 : 0 < εV := by rw [hεV, ← hMd]; positivity
  have hx : 0 ≤ 32 * M ^ (8 : ℕ) * t ^ 2 := by rw [hMd]; positivity
  have hw := X.wM_le_εf
  rw [← hMd, ← htd] at hw hεV'
  have hV1 : 2 * εV ≤ εV' := by
    have h3 := mul_nonneg hεV0.le hx
    rw [hεV']
    linarith only [h3, hσ0, hδ]
  have hV0 : 0 < εV' := by linarith only [hV1, hεV0]
  have hw' : wM 𝔫.cA M t ≤ 1 / (2 * (𝔫.C₁₀ * M ^ 𝔫.q)) * εV' := by
    refine hw.trans ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc 𝔫.εf * (2 * (𝔫.C₁₀ * M ^ 𝔫.q)) = 2 * εV := by rw [hεV, ← hMd]; ring
      _ ≤ εV' := hV1
  rw [← hMd] at hCr h2
  have hH : epsHm 𝔫.cA E₀ εV' κ 𝒢.S.L M t 0 ≤ Cr * εV' := by rw [hCr]; exact epsHm_le_ratio hw'
  have hC7 : 0 < PolymerGrid.C7 := PolymerGrid.C7_pos
  have hκ2 := kappa_le X.hκ
  have hκ0 : 0 ≤ κ := by
    have h3 : 0 < kappaC := WilsonLoop.kappaC_pos
    linarith only [hκ, h3]
  have hk2 : PolymerGrid.kappa2 ≤ 5 / 4 * κ := by
    have h3 := hκ2.2
    have h4 : 0 ≤ PolymerGrid.kappa2 := by unfold PolymerGrid.kappa2; have := Real.log_pos one_lt_two; positivity
    linarith only [h3, h4, hκ0]
  refine ⟨{ α := α, b₀ := b₀, b₁ := b₁, η := η, cζ := cζ, εW := σ + δ, εV' := εV', κr := 5 / 4 * κ
            t_pos := ht
            t_eq := by ring
            cut := fun b s hs => ?_
            cond := ⟨X.L49, hκ2.1, X.block.1, X.block.2, hV0, by positivity, by rw [← hMd]; exact h2⟩
            shift_le := ?_
            shift_const := ?_
            κr_ge := hk2
            κr_le := le_rfl
            small := ?_
            κ_ge := hκ
            κp_ge := hκp
            η_le := hηs
            εW_pos := by linarith only [hσ0, hδ]
            εW_le := ?_
            εW_ge := ?_
            βd_eq := hβ
            Lω := hω
            α_nonneg := hα
            α_le := hα'
            good := hm
            ϱ_nonneg := hϱ
            η_pos := hη0
            η₀_le := hη.ge
            cζ_nonneg := hcζ
            zeta := hζ
            rows_small := hrows }, rfl, rfl, rfl, rfl, ?_⟩
  · rw [hS]
    refine if_congr ?_ rfl rfl
    rw [← mul_div_assoc, lt_div_iff₀ hg, mul_comm s]
  · rw [← hεV]; linarith only [hV1]
  · rw [← hεV, ← hMd, ← htd, hεV']
    have h3 : 32 * M ^ (8 : ℕ) * t ^ 2 ≤ E₀ * (32 * M ^ (8 : ℕ) * t ^ 2) := le_mul_of_one_le_left hx hE
    have h4 := mul_le_mul_of_nonneg_right h3 hεV0.le
    have h5 : 0 ≤ E₀ * (σ + δ) := mul_nonneg hE0.le (by linarith only [hσ0, hδ])
    linarith only [h4, h5]
  · rw [← hMd, ← htd, show -3 * (5 / 4 * κ) = -(15 / 4 * κ) by ring]
    exact (mul_le_mul_of_nonneg_left hH (by norm_num)).trans h1
  · have h3 : 0 ≤ εV * (1 + 32 * M ^ (8 : ℕ) * t ^ 2) := mul_nonneg hεV0.le (by linarith only [hx])
    rw [hεV']
    linarith only [h3]
  · rw [hσ, mul_add, mul_div_cancel₀ _ hE0.ne']
    exact le_add_of_nonneg_right (mul_nonneg hE0.le hδ.le)
  · show 2 ^ 13 * PolymerGrid.C7 * epsHm 𝔫.cA E₀ εV' κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (3 / 5 * (𝔫.εf / 𝒞.g)) 0 * ((σ + δ) / εV') ≤ _
    rw [← hMd, ← htd]
    have h3 : 0 ≤ 2 ^ 13 * PolymerGrid.C7 := by positivity
    have h4 : 0 ≤ (σ + δ) / εV' := div_nonneg (by linarith only [hσ0, hδ]) hV0.le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH h3) h4).trans (le_of_eq ?_)
    field_simp

end FluctStep

end WalkFamilies
end CoreLean

end
