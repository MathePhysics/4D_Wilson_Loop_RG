module

public import CoreLean.WilsonLoop.Core.ChainOldActionAnalytic
public import CoreLean.WilsonLoop.Core.StepMeanTransports
public import CoreLean.WilsonLoop.Core.TorusStepSymm
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance

/-!
# The step functional is invariant under the symmetries of the torus near zero

Core (`BALABAN_CORE.tex`), the proof of `prop:polarisation`(ii) with `eq:step-torus-identity`: "the construction commutes with the isometries of the torus".  On the tori
of the chain the regular data of small constant fulfil the conditions of the step (`exists_isSymmStepData_of_mem_chainRegularData`), so that the functional of a level is
invariant under the isometries of its lattice at the regular data (`TorusStepSymm`), and the data `e^{iB}` are regular for `B` near `0`
(`eventually_torusLevelFunctional_fieldEquiv`).
-/

@[expose] public section

open Finset Filter Topology _root_.CoreLean.GaugeGroup
open scoped Matrix.Norms.L2Operator
open _root_.CoreLean.Lattices _root_.CoreLean.SequenceAverages _root_.CoreLean.RetainedSmallField

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The conditions of a step at the regular data**: for small regular constants and thresholds, on every torus of the chain and at every step. -/
theorem exists_isSymmStepData_of_mem_chainRegularData (P : ZeroCouplingSetting G L) :
    ∃ α₀ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ n m : ℕ, ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 < g → t ≤ ε →
      ∀ W ∈ P.chainRegularData n m α (j + 1), IsSymmStepData P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R
        P.K.a₀v P.K.a₁v j hj g t W := by
  have hr := P.isLogRadius
  have hL0 : 0 < L := P.odd_L.pos
  obtain ⟨β, hβ, hset⟩ := exists_isCoordinateSetting_torusReference G.lieInput_of_compactSpace hr L
  obtain ⟨Cf, -, hmove⟩ := P.exists_torusMovedField_eq_move_of_mem_chainRegularLevel
  obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = min (meanRadiusOf P.r) (1 / 4096) := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρe ▸ lt_min (meanRadiusOf_pos hr.pos) (by norm_num)
  have hρ2 : ρ ≤ 1 / 2 := hρe ▸ (min_le_right _ _).trans (by norm_num)
  obtain ⟨K, hKe⟩ : ∃ K, K = Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * 5) := ⟨_, rfl⟩
  have hK : 0 ≤ K := hKe ▸ by positivity
  obtain ⟨c₀, hc₀e⟩ : ∃ c₀, c₀ = ρ / (K + 1) := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := hc₀e ▸ by positivity
  have hKc : K * c₀ ≤ ρ := by
    rw [hc₀e, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith only [hρ, mul_comm K ρ]
  obtain ⟨c, hc, hmc⟩ := hmove c₀ hc₀
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = 1 + 2 * (L : ℝ) ^ 3 * unitConst P.r L := ⟨_, rfl⟩
  have hCp0 : 0 < Cp := by
    have := unitConst_pos hr.pos hL0
    rw [hCp]
    positivity
  have hfr : 0 < unitFixedRadius P.r L := unitFixedRadius_pos hr.pos hL0
  have hmt : 0 < meanTransportConst G P.r L := meanTransportConst_pos G hr.pos (by have := P.three_le_L; omega)
  refine ⟨min (min β c) (meanTransportConst G P.r L / 2), lt_min (lt_min hβ hc) (half_pos hmt), min c (unitFixedRadius P.r L / (2 * Cp)),
    lt_min hc (by positivity), fun α hα hαα₀ n m j hj g t hg ht W hW => ?_⟩
  have hαβ : α ≤ β := hαα₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαc : α ≤ c := hαα₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hαm : 2 * α ≤ meanTransportConst G P.r L := by linarith only [hαα₀.trans (min_le_right _ _)]
  have ht0 : max t 0 ≤ min c (unitFixedRadius P.r L / (2 * Cp)) := max_le ht (lt_min hc (by positivity)).le
  obtain ⟨_, U, hU, rfl⟩ := hW
  have hRM : 2 * (P.chainScales n m).L ≤ P.R * (P.chainScales n m).L ^ P.e :=
    MinimiserConstants.Fits.two_mul_L_le (K := P.K) (P.fitsBlock_chainScales (P.chainTorus n m))
  have hm2 : 2 ≤ (P.chainScales n m).cellNum (j + 1) := (P.chainScales n m).two_le_cellNum _
  have : NeZero ((P.chainScales n m).cellNum (j + 1)) := ⟨by omega⟩
  have : NeZero ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)) := ⟨Nat.mul_ne_zero (P.chainScales n m).L_pos.ne' (NeZero.ne _)⟩
  have hS := hset (S := P.chainScales n m) rfl (he := Scales.le_mT_torusChain) hRM hα.le hαβ hj U hU
  refine ⟨hS, fun μ y => ?_, ?_, fun A hA => ?_, fun A hA z => ?_⟩
  · obtain ⟨u, A, h⟩ := hS.near (μ, y) (by rw [coarse_torusStepSets]; exact mem_univ _)
    exact h.avgLoopsLtAt hr P.odd_L hm2 (unitNearRadius_le_unitRadius hr.pos hL0)
  · rw [← torusAverageMinimiser, hU.1, torusUnitData_eq_stepData]
    refine DomainSeq.stepData_hasMeanTransports_of_hasSmallPlaquettes _ hr hRM hj hα.le hαm (fun i hi => ?_) _
    refine (DomainSeq.hasSmallPlaquettes_iff_forall_mem_plaquettesIn hα.le).2 fun q hq => ?_
    have h := hU.2.1 i (by omega) q (by simpa using hq)
    simpa using h
  · refine (hS.norm_unitProj_le hr P.odd_L hm2 _).trans_lt ?_
    have h1 : ‖lieForm G.lieInput_of_compactSpace (torusStepSets (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj).starBonds (g • A)‖ ≤ max t 0 :=
      norm_lieForm_smul_le_of_mem_fluctDomain hg.le (le_max_right _ _) (fluctDomain_mono (le_max_left _ _) hA)
    calc _ ≤ Cp * (unitFixedRadius P.r L / (2 * Cp)) := by
          have h2 := mul_le_mul_of_nonneg_left (h1.trans (ht0.trans (min_le_right _ _))) hCp0.le
          nth_rewrite 1 [hCp] at h2
          exact h2
      _ = unitFixedRadius P.r L / 2 := by field_simp
      _ < unitFixedRadius P.r L := half_lt_self hfr
  · obtain ⟨B, hB, -, hBc₀, hreg, heq⟩ := hmc n m j hj g (max t 0) hg.le (le_max_right _ _) (ht0.trans (min_le_left _ _)) U (torusRegularLevel_mono hαc _ hU) A
      (fluctDomain_mono (le_max_left _ _) hA)
    rw [heq, ← hρe]
    refine Scales.meanDomain_move_of_plaqDev_le hj G.lieInput_of_compactSpace (α := c₀) hc₀.le (fun ⟨x, μ, ν⟩ => plaqDev_le_of_forall_mem_plaquettesIn (D := univ) hc₀.le
      (fun q hq => ?_) (subset_univ _)) hB hBc₀ ?_ hρ2 z
    · simpa using (DomainSeq.torus_isRegularData_univ_iff _).1 hreg q (mem_plaquettesIn.1 hq).1
    · refine le_trans (le_of_eq ?_) hKc
      rw [hKe, show (P.chainScales n m).L = L from rfl]
      ring

/-- **The step functional is invariant under the isometries of its lattice near `0`**, on every torus of the chain, for small thresholds. -/
theorem eventually_torusLevelFunctional_fieldEquiv [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β t : ℕ → ℝ) (χ : ℕ → ℝ → ℝ), (∀ j, 0 < g j) → (∀ j, t j ≤ ε) → (∀ j, IsStepCutoff (χ j) (t j)) →
      ∀ n m : ℕ, ∀ j (hj : j ≤ n) (h : LatticeSymm ((P.chainScales n m).cellNum (j + 1))), ∀ᶠ B in 𝓝 0,
        torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) g β χ
            (GField.expChart (h.fieldEquiv (LieSpace G.lieInput_of_compactSpace) B)) =
          torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) g β χ
            (GField.expChart B) := by
  filter_upwards [eventually_isOldActionAnalyticChain_chainRegularData.{0}] with P ⟨α₁, hα₁, hch⟩
  obtain ⟨α₂, hα₂, ε₂, hε₂, hsd⟩ := P.exists_isSymmStepData_of_mem_chainRegularData
  obtain ⟨α, hαe⟩ : ∃ α, α = min α₁ α₂ := ⟨_, rfl⟩
  have hα : 0 < α := hαe ▸ lt_min hα₁ hα₂
  obtain ⟨ε₁, hε₁, hch⟩ := hch α hα (hαe ▸ min_le_left _ _)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β t χ hg ht hχ n m j hj h => ?_⟩
  have hC := hch g t hg (fun i => (ht i).trans (min_le_left _ _)) n m
  have hs : ∀ {i : ℕ} (hi : i + 1 ≤ (P.chainScales n m).k), ∀ W ∈ P.chainRegularData n m α (i + 1), IsSymmStepData P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
      P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v i (hi.trans le_rfl) (g i) (t i) W := fun {i} hi W hW =>
    hsd α hα (hαe ▸ min_le_right _ _) n m i hi (g i) (t i) (hg i) ((ht i).trans (min_le_right _ _)) W hW
  have H : ∀ p (hp : p ≤ (P.chainScales n m).k), 1 ≤ p → p ≤ (P.chainScales n m).k → (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R p hp).MinimiserHyp
      P.isLogRadius univ G.lieInput_of_compactSpace P.K.a₀v P.K.a₁v P.K.B₃ := fun p hp _ _ =>
    have hK : P.K.Fits (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R p hp) := P.fitsBlock_chainScales _
    P.isMinimalOrbit.minimiserHyp hK (DomainSeq.Support.univ _ _ (DomainSeq.FitsBlock.eM₁_le_add hK) _)
  have hreg : ∀ᶠ B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace in 𝓝 0,
      GField.expChart B ∈ P.chainRegularData n m α (j + 1) := by
    filter_upwards [P.eventually_mem_chainRegularLevel_expChart m hj hα] with B hB
    exact ⟨Nat.succ_le_succ hj, _, hB.1, hB.2⟩
  have hcont : Tendsto (h.fieldEquiv (LieSpace G.lieInput_of_compactSpace)) (𝓝 0) (𝓝 0) := by
    simpa using (h.fieldEquiv (LieSpace G.lieInput_of_compactSpace)).continuous.tendsto 0
  filter_upwards [hreg, hcont.eventually hreg] with B h1 h2
  have h3 : (GField.expChart (h.fieldEquiv (LieSpace G.lieInput_of_compactSpace) B) : GField G _) = h⁻¹.pullback (GField.expChart B) := h.expChart_fieldEquiv B
  rw [h3] at h2 ⊢
  exact torusLevelFunctional_pullback hC hs H P.odd_L (fun _ _ => (P.chainScales n m).two_le_cellNum _) (fun i _ => hχ i) (Nat.succ_le_succ hj) h⁻¹ h1 h2

end ZeroCouplingSetting

end CoreLean.WilsonLoop

end
