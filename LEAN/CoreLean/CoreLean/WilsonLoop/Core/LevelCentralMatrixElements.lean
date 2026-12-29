module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.LandauLinePairDomain
public import CoreLean.WilsonLoop.Core.LevelBlockOperators
public import CoreLean.WilsonLoop.Core.UnitAverageNearOne
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# The maps `L q_c` of the levels along the complex lines, uniformly in the step

The proof of Supplement `S-lem:top-taylor`(ii) reads the operators of the levels at the complex
configurations `U(τ) = e^{ia₀A(τ)}` of the complex lines `A(τ) = 𝓗_k(τB)`: "Core,
Proposition `C-prop:relative-average-order`(i), and Lemma `C-lem:average-kernels` give the
holomorphy and the kernel bounds of the averages".  For the map `ν ↦ (L q_c ν(c))_c` of the central
bonds (`ZeroCouplingSetting.levelCentralOperator`) this file supplies what the method needs, at
every level `j + 1 ≤ n + 1` of every torus of the chain, on a disc of the complex `τ` whose radius
depends on the setting only: the maps `L q_c` at the averages `V^{(j)} = M^j(e^{ia₀A(τ)})` are
holomorphic in `τ` and bounded by `(5/4) L⁻³` (Core `lem:unit-average-bond`(i)).

## Main statements

* `ZeroCouplingSetting.levelCentralOperator_apply_ofLp`: the map of the central bonds acts at `c`
  as the real map `L q_c` of `𝔤`.
* `ZeroCouplingSetting.exists_forall_isLandauLine_analyticAt_smul_unitQc_and_norm_le`: along the
  complex lines the maps `L q_c` of every level are holomorphic and bounded by `(5/4) L⁻³` on a
  uniform disc.

## Implementation notes

At `|τ| < ρ` the line has `a_i |A(τ)| ≤ a_k |A(τ)| ≤ B₆|τ| ‖B‖_∞` at every level `i ≤ j` (the norm
of `eq:background-bounds`, `IsLandauLine.norm_le`), so that the averages of `e^{ia₀A(τ)}` lie near
`1` at every level (`MultiscaleAverages.exists_norm_Mpow_inBall_moveC_one_sub_one_le`),
and `WilsonLoop.analyticAt_smul_unitQc_unitConfig_and_norm_le` applies.

## References

* Supplement `S-lem:top-taylor`(ii) and its proof.
* Core `prop:relative-average-order`(i), (vi), `lem:unit-average-bond`(i).
-/

@[expose] public section

open Filter Metric
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo MultiscaleAverages SequenceAverages Lattices

/-! ### The maps `L q_c` of the levels along the complex lines -/

namespace ZeroCouplingSetting

open RelativeAverage _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The map of the central bonds acts at every bond `c` of `𝖼(𝕋)` as the real map `L q_c` of `𝔤`
at the average of the data of the step at `U(B)` (`UnitFormData.centralMap_apply`). -/
theorem levelCentralOperator_apply_ofLp (P : ZeroCouplingSetting G L) (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (w : PiLp 2 fun _ : (P.levelSets n m j j.is_le).coarse ↦ LieSpace G.lieInput_of_compactSpace)
    (c : (P.levelSets n m j j.is_le).coarse) :
    (P.levelCentralOperator n m j B w).ofLp c =
      unitQcLie G.lieInput_of_compactSpace P.r (P.chainScales n m).L
        (P.levelUnitData n m j j.is_le (P.chainLandauConfig n m B)).config c.1 (w.ofLp c) :=
  rfl

/-- **Along the complex lines the maps `L q_c` of every level are holomorphic and bounded by
`(5/4) L⁻³` on a uniform disc** (Supplement `S-lem:top-taylor`(ii) for the averages: "Core,
Proposition `C-prop:relative-average-order`(i) ... give the holomorphy and the kernel bounds of
the averages"; Core `lem:unit-average-bond`(i)): for `ρ₀ > 0` and `B₆ ≥ 0` there is a radius
`0 < ρ ≤ ρ₀`, depending on them and on the setting only, such that for every complex line `A(τ)`
through a field `B` with `‖B‖_∞ ≤ 1` on the disc of radius `ρ₀` with the constant `B₆`
(`IsLandauLine`), at every level `j + 1 ≤ n + 1`, every `|τ| < ρ` and every bond `c` of
`T^{(j+1)}`, the map `L q_c` at the average of the data of the step at `e^{ia₀A(τ)}` is holomorphic
in `τ` and has norm at most `(5/4) L⁻³`.

At `|τ| < ρ` the configuration `e^{ia₀A(τ)}` has `a_i |A(τ)| ≤ a_k |A(τ)| ≤ B₆ |τ| ‖B‖_∞` at every
level `i ≤ j` (the norm of `eq:background-bounds`, `IsLandauLine.norm_le`), so that its averages lie
near `1` at every level (`MultiscaleAverages.exists_norm_Mpow_inBall_moveC_one_sub_one_le`), and
`analyticAt_smul_unitQc_unitConfig_and_norm_le` applies. -/
theorem exists_forall_isLandauLine_analyticAt_smul_unitQc_and_norm_le
    (P : ZeroCouplingSetting G L) {ρ₀ B₆ : ℝ} (hρ₀ : 0 < ρ₀) (hB₆ : 0 ≤ B₆) :
    ∃ ρ > (0 : ℝ), ρ ≤ ρ₀ ∧ ∀ (n m : ℕ)
      {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace}
      {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))}, ‖B‖ ≤ 1 →
      P.IsLandauLine n m B ρ₀ B₆ A → ∀ (j : ℕ) (hj : j ≤ n), ∀ τ ∈ ball (0 : ℂ) ρ,
      ∀ c : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)),
        AnalyticAt ℂ (fun z ↦ ((P.chainScales n m).L : ℂ) •
          unitQc P.r (P.chainScales n m).L (P.levelUnitData n m j hj
          ((AverageHolo.moveC oneC (PairConcrete.aC (P.levelSeqDom n m n le_rfl) • A z)).cast
            (P.size_eq_N0_levelSeqDom le_rfl).symm)).config c) τ ∧
        ‖((P.chainScales n m).L : ℂ) • unitQc P.r (P.chainScales n m).L (P.levelUnitData n m j hj
          ((AverageHolo.moveC oneC (PairConcrete.aC (P.levelSeqDom n m n le_rfl) • A τ)).cast
            (P.size_eq_N0_levelSeqDom le_rfl).symm)).config c‖ ≤ 5 / (4 * L ^ 3) := by
  have hL3 := P.three_le_L
  have hLo : Odd L := P.odd_L
  have hr := P.isLogRadius
  obtain ⟨δ, hδ, C, hC, hdev⟩ := MultiscaleAverages.exists_norm_Mpow_inBall_moveC_one_sub_one_le
    (N := N) hr.pos (h := (L - 1) / 2) (by omega)
  have hL' : 2 * ((L - 1) / 2) + 1 = L := by
    obtain ⟨l, hl⟩ := hLo
    omega
  set ε₀ := min (1 / 2 : ℝ) (unitNearRadius P.r L)
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by
    unfold unitNearRadius
    have := unitRadius_pos (r := P.r) hr.pos (L := L) (by omega)
    positivity)
  set s := min δ (ε₀ / (C + 1))
  have hs : 0 < s := lt_min hδ (div_pos hε₀ (by linarith))
  refine ⟨min ρ₀ (s / (B₆ + 1)), lt_min hρ₀ (by positivity), min_le_left _ _,
    fun n m B A hB hA j hj τ hτ c ↦ ?_⟩
  have hτρ := mem_ball_zero_iff.1 hτ
  have hτ₀ : τ ∈ ball (0 : ℂ) ρ₀ := ball_subset_ball (min_le_left _ _) hτ
  -- `t = B₆ |τ| ‖B‖_∞ ≤ min(δ, ε₀/(C+1))`
  have ht : B₆ * ‖τ‖ * ‖B‖ ≤ s := by
    refine (mul_le_of_le_one_right (by positivity) hB).trans ?_
    calc B₆ * ‖τ‖ ≤ B₆ * (s / (B₆ + 1)) :=
          mul_le_mul_of_nonneg_left (hτρ.le.trans (min_le_right _ _)) hB₆
      _ ≤ s := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  have hCt : C * (B₆ * ‖τ‖ * ‖B‖) ≤ ε₀ := by
    calc C * (B₆ * ‖τ‖ * ‖B‖) ≤ (C + 1) * (ε₀ / (C + 1)) := by
          gcongr
          · linarith
          · exact ht.trans (min_le_right _ _)
      _ = ε₀ := by field_simp
  -- the configurations `e^{ia₀A(z)}`, on the fine lattice of the old sequence of the level
  have hk : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1) hk
  set Y : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl)) := fun z ↦
    PairConcrete.aC (P.levelSeqDom n m n le_rfl) • A z
  have hcast : SequenceAverages.N0 (P.levelSeqDom n m n le_rfl) =
      SequenceAverages.N0 (RetainedUnit.oldSeq D.toSeqDom j) :=
    (P.size_eq_N0_levelSeqDom le_rfl).symm.trans (D.size_eq_N0_oldSeq j)
  have hU : ∀ z, ((AverageHolo.moveC oneC (Y z)).cast (P.size_eq_N0_levelSeqDom le_rfl).symm).cast
      (D.size_eq_N0_oldSeq j) = AverageHolo.moveC 1 (Form1.cast hcast (Y z)) := fun z ↦ by
    rw [Config.cast_cast, AverageHolo.moveC_cast]
    exact congrArg₂ _ (Config.cast_one _) rfl
  -- the bound of `a_i |A(τ)|` at the levels `i ≤ j`
  have hX : ∀ i ≤ j, ∀ μ x, ((2 * ((L - 1) / 2) + 1 : ℕ) : ℝ) ^ i * ‖Form1.cast hcast (Y τ) μ x‖ ≤
      B₆ * ‖τ‖ * ‖B‖ := fun i hi μ x ↦ by
    obtain ⟨x, rfl⟩ := Site.cast_surjective hcast x
    have hW := WalkLocal.vectorBlockSpacing_eq_top _ (mem_toDomSeq_Ω_levelSeqDom_top (P := P) x)
    have hF := ((WalkLocal.vectorBlockSpacing_mul_norm_le_landauFieldNorm oneC (A τ) μ x).trans
      (RetainedVariational.landauFieldNorm_le_backgroundFieldNorm _ _)).trans (hA.norm_le τ hτ₀)
    rw [hW] at hF
    have ha₀ := (SequenceAverages.a0_pos (P.levelSeqDom n m n le_rfl)).le
    have hLi : ((L : ℕ) : ℝ) ^ i ≤ (L : ℝ) ^ (P.levelSeqDom n m n le_rfl).k :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega))
        (by rw [P.levelSeqDom_k]; omega)
    rw [hL', Form1.cast_apply_cast]
    simp only [Y, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha₀]
    refine le_trans ?_ hF
    calc ((L : ℕ) : ℝ) ^ i * (SequenceAverages.a0 (P.levelSeqDom n m n le_rfl) * ‖A τ μ x‖)
        ≤ (L : ℝ) ^ (P.levelSeqDom n m n le_rfl).k *
          (SequenceAverages.a0 (P.levelSeqDom n m n le_rfl) * ‖A τ μ x‖) := by gcongr
      _ = _ := by rw [P.levelSeqDom_L]; ring
  -- the averages of `e^{ia₀A(τ)}` near `1` at every level `i ≤ j`
  have hU₀ : ∀ i ≤ j, ∀ σ w, ‖((Mpow (hS (RetainedUnit.oldSeq D.toSeqDom j))
      (RetainedUnit.oldSeq D.toSeqDom j).mT (RetainedUnit.oldSeq D.toSeqDom j).k
      (Average.InBall P.r) Average.logU (((AverageHolo.moveC oneC (Y τ)).cast
        (P.size_eq_N0_levelSeqDom le_rfl).symm).cast (D.size_eq_N0_oldSeq j)) i σ w : GLN) :
      Mat) - 1‖ ≤ ε₀ := fun i hi σ w ↦ by
    rw [hU]
    exact (hdev (m := P.e + m + 1) (k := n + 1) (by omega) i (by omega) _
      (ht.trans (min_le_left _ _)) (hX i hi) σ w).trans hCt
  -- the analytic family
  have hUa : ∀ σ w, AnalyticAt ℂ (fun z ↦ ((((AverageHolo.moveC oneC (Y z)).cast
      (P.size_eq_N0_levelSeqDom le_rfl).symm).cast (D.size_eq_N0_oldSeq j) σ w : GLN) : Mat))
      τ := fun σ w ↦ by
    simp only [Config.cast_apply_eq]
    exact AverageHolo.analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const)
      ((hA.analyticOnNhd τ hτ₀).fun_const_smul (c := _)) σ _
  have hm2 : 2 ≤ (P.chainScales n m).cellNum (j + 1) :=
    Nat.le_mul_of_pos_right 2 (by have := (P.chainScales n m).L_pos; positivity)
  exact analyticAt_smul_unitQc_unitConfig_and_norm_le (G := G)
    (S := RetainedUnit.oldSeq D.toSeqDom j) (e := D.nn_toSeqDom_eq_L_mul_cellNum hk) hr hL'
    (P.chainScales n m).odd_L hm2 (by change j ≤ n + 1; omega) (min_le_left _ _)
    (min_le_right _ _) hUa hU₀ c

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
