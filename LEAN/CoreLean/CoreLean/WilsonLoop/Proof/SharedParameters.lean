module

public import CoreLean.WilsonLoop.Core.LabelShift
public import CoreLean.WilsonLoop.Proof.StoppingRun

/-!
# The parameters of two runs at their shared scales — [WL] `lem:shared-parameters`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:two-runs`) compares run
A, the construction for the cutoff `K` stopped after `K'` steps, with run B, for `K + 1`, stopped
after `K' + 1` steps.  Both run on the tube of the same target coupling `ḡ`, and the step `k` of run
A and the step `k + 1` of run B act at the same *shared scale* `k`.  `lem:shared-parameters` says
that the numbers `u_k`, `ℓ_k` of the tube of run A are those of run B at `k + 1`, and so every
parameter of the construction at a shared scale is the same in both runs.

This file states the relation of the tube settings of the two runs (`TubeSetting.IsShift`) and
derives from it the parameters which the run data of a tube (`TubeSetting.IsRunData`) pin.

## Main definitions

* `ParameterConstants.TubeSetting.IsShift S S'`: `S'` is the tube setting of run B for the tube
  setting `S` of run A: the same tube and torus, one more step and the cutoff one higher.

## Main statements

* `TubeSetting.IsShift.ref_succ`: **`lem:shared-parameters`**, the reference couplings
  `ĝ^B_{k+1} = ĝ^A_k`.
* `TubeSetting.IsShift.cubeSystem`: (i) for the cube sizes, the cube system of run B is a shift of
  that of run A (`CubeSystem.IsShift`).
* `TubeSetting.IsShift.ε_succ`, `.ϑ_succ`, `.α₀_succ`, `.α₁_succ`, `.δ_succ`, `.δ'_succ`,
  `TubeSetting.κs_eq_of_isRunData`: (i) for the thresholds, the radii and the softness of run data
  of the two tubes.
* `CubeSystem.IsShift.isDepthStart_succ_iff`, `CubeSystem.IsShift.depth_succ`,
  `TubeSetting.IsShift.depth_succ`, `TubeSetting.IsShift.depth_succ_of_isActive`: (i) for the depth
  of the operation, except at the one shared scale `j` with `L^{j+1} = R^B_0` where run A has no
  start of the depth; in particular at every order where the operation of run A is active
  (`OperationParams.IsActive.exists_isDepthStart`).
* `ZeroCouplingSetting.WLConstruction.stoppingTubeSetting_isShift`: (ii), the tube settings of the
  stopping steps of the two runs of a construction are shifts.

## Implementation notes

* **The depth.**  The Core's depth reads the starts `N₀ ≤ j + 1` of the system, whose cube sizes
  are `R_0, …, R_k` (`CubeSystem.depthStart`); run B has one more cube size `R^B_0`, of its extra
  step, and its start at `j + 1` may be `N₀ = j + 2`, with `L^{j+1} = R^B_0`, where run A has none
  (`CubeSystem.IsShift.isDepthStart_succ_iff`).  [WL] `def:depth` reads `R_{k'}` for all integers
  `k' ≤ k`, through the tube (`R_{k'} = R^{[K-k']}`), so that its depth is the same in both runs;
  the depth of the Core is that of [WL] when the start is a scale of the system
  (`TubeSetting.depth_cubeSystem`).  The depths of the two runs differ at most at the one shared
  scale `j` with `L^{j+1} = R^B_0`, when run A has no start there; the operations of both runs are
  inactive at that scale (an active operation has a start of the depth, and a start of run B at
  `j + 1` below its depth is one of run A at `j`), so the formation of the labels does not read the
  depth there.
* **What the run data do not pin.**  The width of the operation is free in the run data of a
  family: `TubeSetting.IsRunData` does not pin it.  The Core derives it from the scale, as the
  width of the fresh density of the order (the remark before Core `prop:step-locality`); it is not
  among the parameters of [WL] `lem:shared-parameters`(i), which are those of `def:tube-parameters`,
  the depth, and the thresholds, radii, cube sizes and soft widths of the construction.

## References

* [WL] `sec:two-runs`, `lem:shared-parameters`, `def:depth`, `eq:tube-couplings`.
* Core, the remark after `def:admissible`, `def:treated-components`, the remark before
  `prop:step-locality`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean

namespace WilsonLoop

/-! ### The depth on shifted cube systems -/

namespace CubeSystem.IsShift

variable {C C' : CubeSystem} (hC : C.IsShift C')
include hC

/-- **The starts of the depth of run B at the shared scale `j`** (the remark after Core
`def:admissible`): the starts of run A at `j`, and possibly `N₀ = j + 2`, which reads the cube size
`R^B_0` of the extra step of run B. -/
theorem isDepthStart_succ_iff {j N₀ : ℕ} :
    C'.IsDepthStart (j + 1) N₀ ↔ C.IsDepthStart j N₀ ∨ N₀ = j + 2 ∧ C.L ^ (j + 1) = C'.R 0 := by
  unfold IsDepthStart
  rcases Nat.lt_or_ge (j + 1) N₀ with h | h
  · constructor
    · rintro ⟨-, h2, h3⟩
      obtain rfl : N₀ = j + 2 := by omega
      exact Or.inr ⟨rfl, by rwa [hC.L_eq, show j + 1 + 1 - (j + 2) = 0 by omega] at h3⟩
    · rintro (⟨-, h2, -⟩ | ⟨rfl, h3⟩)
      · omega
      · exact ⟨by omega, le_rfl, by rwa [hC.L_eq, show j + 1 + 1 - (j + 2) = 0 by omega]⟩
  · have hR : C'.R (j + 1 + 1 - N₀) = C.R (j + 1 - N₀) := by
      rw [show j + 1 + 1 - N₀ = j + 1 - N₀ + 1 by omega, CubeSystem.R, CubeSystem.R, hC.L_eq,
        hC.eR_succ]
    rw [hR, hC.L_eq]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact Or.inl ⟨h1, h, h3⟩
    · rintro (⟨h1, -, h3⟩ | ⟨rfl, -⟩)
      · exact ⟨h1, by omega, h3⟩
      · omega

/-- **The start of the depth of run B at a shared scale is that of run A**, if run A has a start
there or the cube size `R^B_0` of the extra step of run B is not `L^{j+1}`: then the starts of the
two runs are the same (`isDepthStart_succ_iff`). -/
theorem depthStart_succ {j : ℕ} (h : (∃ N₀, C.IsDepthStart j N₀) ∨ C.L ^ (j + 1) ≠ C'.R 0) :
    C'.depthStart (j + 1) = C.depthStart j := by
  by_cases hs : ∃ N₀, C.IsDepthStart j N₀
  · have hA := C.isDepthStart_depthStart hs
    have hB : C'.IsDepthStart (j + 1) (C.depthStart j) := hC.isDepthStart_succ_iff.2 (Or.inl hA)
    refine le_antisymm (C'.depthStart_le hB) ?_
    rcases hC.isDepthStart_succ_iff.1 (C'.isDepthStart_depthStart ⟨_, hB⟩) with h' | ⟨h', -⟩
    · exact C.depthStart_le h'
    · rw [h']
      have := hA.2.1
      omega
  · have hs' : ∀ N₀, ¬ C'.IsDepthStart (j + 1) N₀ := fun N₀ hN ↦ by
      rcases hC.isDepthStart_succ_iff.1 hN with h' | ⟨-, h'⟩
      exacts [hs ⟨N₀, h'⟩, h.resolve_left hs h']
    rw [depthStart, depthStart,
      Set.eq_empty_of_forall_notMem (s := {N₀ | C'.IsDepthStart (j + 1) N₀}) hs',
      Set.eq_empty_of_forall_notMem (s := {N₀ | C.IsDepthStart j N₀}) fun N₀ hN ↦ hs ⟨N₀, hN⟩]

/-- **The depth of run B at a shared scale is that of run A** ([WL] `lem:shared-parameters`(i)) for
reference couplings with `ĝ^B_{j+1} = ĝ^A_j`, if run A has a start of the depth at `j` or
`R^B_0 ≠ L^{j+1}` (see the module docstring). -/
theorem depth_succ (a : AdmissibleConstants) {ĝ ĝ' : ℕ → ℝ} {j : ℕ} (hĝ : ĝ' (j + 1) = ĝ j)
    (h : (∃ N₀, C.IsDepthStart j N₀) ∨ C.L ^ (j + 1) ≠ C'.R 0) :
    C'.depth a ĝ' (j + 1) = C.depth a ĝ j := by
  rw [depth_eq_max, depth_eq_max, hC.depthStart_succ h]
  simp only [depthPrime, hC.L_eq, hĝ]

end CubeSystem.IsShift

/-! ### Two steps at fine scales -/

namespace StoppingData

variable {L : ℕ} (D : StoppingData L) (gbar : ℝ)

/-- **Far below the unit scale the cube size grows by at most the factor `L` over two scales**,
`R^{[n+2]} ≤ L R^{[n]}` for `n` large: `log u_{n+2} / log u_n → 1`.  So the first two steps of a run
whose cutoff `K` is large are not both rare (Core `lem:component-sizes`(i)). -/
theorem eventually_cubeExp_add_two_le :
    ∀ᶠ n in atTop, D.cubeExp gbar (n + 2) ≤ D.cubeExp gbar n + 1 := by
  rcases D.b'_nonneg.eq_or_lt with hb | hb
  · refine .of_forall fun n ↦ ?_
    have : D.upper gbar (n + 2) = D.upper gbar n := by simp [upper, ← hb]
    unfold cubeExp
    rw [this]
    omega
  have hu : Tendsto (D.upper gbar ·) atTop atTop := by
    unfold upper
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop hb))
  have hlog := Real.tendsto_log_atTop.comp hu
  have hε : Tendsto (fun n ↦ (1 + 2 * D.b' /
      (D.upper gbar n * Real.log (D.upper gbar n))) ^ D.r) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.div_atTop (hu.atTop_mul_atTop₀ hlog)).const_add 1).pow D.r
  filter_upwards [hε.eventually (gt_mem_nhds D.one_lt_L), hlog.eventually_gt_atTop 0,
    hu.eventually_gt_atTop 0] with n hf hlogn hun
  have hu2 : D.upper gbar (n + 2) = D.upper gbar n + 2 * D.b' := by
    unfold upper
    push_cast
    ring
  -- `log u_{n+2} ≤ log u_n + 2 b' / u_n`
  have hlog2 : Real.log (D.upper gbar (n + 2)) ≤
      (1 + 2 * D.b' / (D.upper gbar n * Real.log (D.upper gbar n))) *
        Real.log (D.upper gbar n) := by
    have h := Real.log_le_sub_one_of_pos (x := D.upper gbar (n + 2) / D.upper gbar n)
      (div_pos (by rw [hu2]; positivity) hun)
    rw [Real.log_div (by rw [hu2]; positivity) hun.ne', hu2] at h
    rw [hu2]
    have e1 : (1 + 2 * D.b' / (D.upper gbar n * Real.log (D.upper gbar n))) *
        Real.log (D.upper gbar n) = Real.log (D.upper gbar n) + 2 * D.b' / D.upper gbar n := by
      have hl : Real.log (D.upper gbar n) ≠ 0 := hlogn.ne'
      field_simp
    have e2 : (D.upper gbar n + 2 * D.b') / D.upper gbar n - 1 = 2 * D.b' / D.upper gbar n := by
      field_simp
      ring
    linarith
  have hlog2' : 0 ≤ Real.log (D.upper gbar (n + 2)) :=
    Real.log_nonneg (by rw [hu2]; linarith [(Real.log_pos_iff hun.le).1 hlogn])
  refine cubeExp_le ?_
  calc Real.log (D.upper gbar (n + 2)) ^ D.r
      ≤ ((1 + 2 * D.b' / (D.upper gbar n * Real.log (D.upper gbar n))) *
          Real.log (D.upper gbar n)) ^ D.r := pow_le_pow_left₀ hlog2' hlog2 _
    _ = (1 + 2 * D.b' / (D.upper gbar n * Real.log (D.upper gbar n))) ^ D.r *
          Real.log (D.upper gbar n) ^ D.r := mul_pow _ _ _
    _ ≤ (L : ℝ) * (L : ℝ) ^ D.cubeExp gbar n :=
        mul_le_mul hf.le (by simpa [cubeSize] using log_pow_le_cubeSize (D := D) n)
          (pow_nonneg hlogn.le _) (by positivity)
    _ = (L : ℝ) ^ (D.cubeExp gbar n + 1) := (pow_succ' _ _).symm

end StoppingData

/-! ### The starts of the depth of an active operation -/

namespace OperationParams

variable {P : OperationParams} {C : CubeSystem} {n N₀ : ℕ}

/-- A start depth `N₀` of an operation of the order `n ≥ N` (Core `def:treated-components`) is a
start of the depth of the system at `n` (the remark after Core `def:admissible`). -/
theorem IsStartDepth.isDepthStart (h : P.IsStartDepth C n N₀) (hn : P.depth ≤ n) :
    C.IsDepthStart n N₀ := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, by omega, by rwa [show n + 1 - N₀ = n - N₀ + 1 by omega]⟩

/-- **The system has a start of the depth at an order where an operation is active**. -/
theorem IsActive.exists_isDepthStart (h : P.IsActive C n) : ∃ N₀, C.IsDepthStart n N₀ :=
  ⟨_, h.isStartDepth.isDepthStart h.depth_lt.le⟩

end OperationParams

/-! ### The tube settings of two runs -/

namespace ParameterConstants.TubeSetting

variable {N : ℕ} {L : ℕ} {PC : ParameterConstants L}

/-- **The tube setting of run B for the tube setting of run A** ([WL] `sec:two-runs`,
`lem:shared-parameters`): the same tube and torus, the cutoff `K + 1` and the order `k + 1`.  The
scale `j + 1` of `S'` is the shared scale `j` of `S`. -/
structure IsShift (S S' : PC.TubeSetting) : Prop where
  tube_eq : S'.tube = S.tube
  K_eq : S'.K = S.K + 1
  k_eq : S'.k = S.k + 1
  mT_eq : S'.mT = S.mT

variable {S S' : PC.TubeSetting} (h : S.IsShift S')
include h

/-- **[WL] `lem:shared-parameters`**: the reference coupling `ĝ_k = u_k^{-1/2}` of run A at the
shared scale `k` is that of run B at `k + 1`, as both are `ĝ` of the tube `K - k` steps below the
unit scale. -/
theorem IsShift.ref_succ (j : ℕ) : S'.ref (j + 1) = S.ref j := by
  rw [ref, ref, h.tube_eq, h.K_eq, Nat.add_sub_add_right]

/-- **[WL] `lem:shared-parameters`(i) for the cube sizes**: the cube system of run B is a shift of
that of run A, `R^B_{j+1} = R^{[(K+1)-(j+1)]} = R^A_j`. -/
theorem IsShift.cubeSystem : S.cubeSystem.IsShift S'.cubeSystem where
  L_eq := rfl
  k_eq := h.k_eq
  mT_eq := h.mT_eq
  eM_eq := rfl
  eM₂_eq := rfl
  eR_succ j := by
    rw [cubeSystem_eR, cubeSystem_eR, h.tube_eq, h.K_eq, Nat.add_sub_add_right]

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {𝔇 : RunData S.cubeSystem G} {𝔇' : RunData S'.cubeSystem G}
  (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇')
include hR hR'

/-- **[WL] `lem:shared-parameters`(i) for the plaquette thresholds**: `ε^B_{j+1} = ε^A_j`. -/
theorem IsShift.ε_succ (j : ℕ) : 𝔇'.c.ε (j + 1) = 𝔇.c.ε j := by
  rw [hR'.ε_eq, hR.ε_eq, h.ref_succ]

/-- **[WL] `lem:shared-parameters`(i) for the thresholds of the fluctuation fields**:
`ϑ^B_{j+1} = ϑ^A_j`. -/
theorem IsShift.ϑ_succ (j : ℕ) : 𝔇'.c.ϑ (j + 1) = 𝔇.c.ϑ j := by
  rw [hR'.ϑ_eq, hR.ϑ_eq, h.ref_succ]

/-- **[WL] `lem:shared-parameters`(i) for the first radius**: `α^B_{0,j+1} = α^A_{0,j}`. -/
theorem IsShift.α₀_succ (j : ℕ) : 𝔇'.c.α₀ (j + 1) = 𝔇.c.α₀ j := by
  rw [hR'.α₀_eq, hR.α₀_eq, h.ref_succ]

/-- **[WL] `lem:shared-parameters`(i) for the second radius**: `α^B_{1,j+1} = α^A_{1,j}`. -/
theorem IsShift.α₁_succ (j : ℕ) : 𝔇'.c.α₁ (j + 1) = 𝔇.c.α₁ j := by
  rw [hR'.α₁_eq, hR.α₁_eq, h.ref_succ]

omit h in
/-- **[WL] `lem:shared-parameters`(i) for the soft width**: run data of any two tube settings have
the softness `κ_s` of the constants. -/
theorem κs_eq_of_isRunData : 𝔇'.c.κs = 𝔇.c.κs := by
  rw [hR'.κs_eq, hR.κs_eq]

/-- **[WL] `lem:shared-parameters`(i) for the bounds of the data with a history**:
`δ̄^B_{j+1} = δ̄^A_j` (Core `lem:cascade-factor`). -/
theorem IsShift.δ_succ (j : ℕ) : 𝔇'.δ (j + 1) = 𝔇.δ j := by
  rw [hR'.δ_eq, hR.δ_eq, AdmissibleConstants.cascadeThreshold,
    AdmissibleConstants.cascadeThreshold, AdmissibleConstants.cascadeFactor,
    AdmissibleConstants.cascadeFactor, h.ref_succ]

/-- **[WL] `lem:shared-parameters`(i) for the thresholds of the operations**: the threshold
`δ'_{j+1}` of every operation of run B is the threshold `δ'_j` of every operation of run A
([WL] `def:tube-parameters`(iii)). -/
theorem IsShift.δ'_succ (i i' j : ℕ) : (𝔇'.op i').δ' (j + 1) = (𝔇.op i).δ' j := by
  rw [hR'.δ'_eq, hR.δ'_eq, AdmissibleConstants.opThreshold, AdmissibleConstants.opThreshold,
    h.ref_succ]

/-- **[WL] `lem:shared-parameters`(i) for the depth**: the operation of run B at the shared scale
`j` has the depth `N_j` of that of run A, when run A has a start of the depth at `j` or
`R^B_0 ≠ L^{j+1}` (module docstring). -/
theorem IsShift.depth_succ {j : ℕ}
    (hs : (∃ N₀, S.cubeSystem.IsDepthStart j N₀) ∨ S.cubeSystem.L ^ (j + 1) ≠ S'.cubeSystem.R 0) :
    (𝔇'.op (j + 1)).depth = (𝔇.op j).depth := by
  rw [hR'.depth_eq, hR.depth_eq]
  exact h.cubeSystem.depth_succ _ (h.ref_succ j) hs

/-- **[WL] `lem:shared-parameters`(i) for the depth at an active order**: where the operation of run
A is active, run A has a start of the depth (`OperationParams.IsActive.exists_isDepthStart`), and
the operation of run B at the shared scale has the same depth. -/
theorem IsShift.depth_succ_of_isActive {j : ℕ} (ha : (𝔇.op j).IsActive S.cubeSystem j) :
    (𝔇'.op (j + 1)).depth = (𝔇.op j).depth :=
  h.depth_succ hR hR' (Or.inl ha.exists_isDepthStart)

end ParameterConstants.TubeSetting

/-! ### The two runs of a construction -/

namespace ZeroCouplingSetting.WLConstruction

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}
  {gbar : ℝ} {hg : 0 < gbar} {hle : gbar ≤ w.rg.constants.γ₀}

/-- **[WL] `lem:shared-parameters`(ii) for the tube settings of the stopping steps**: the tube
setting of run B, the target `(K + 1, ḡ)` at its stopping step `K + 1 - j_q = K' + 1`, is the shift
of that of run A, the target `(K, ḡ)` at `K' = K - j_q`: the same tube, the torus of the theorem
with the lattice `𝕋_{j_q}` at the stopping step, and one more step. -/
theorem stoppingTubeSetting_isShift {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K) :
    (w.stoppingTubeSetting hg hle mT q K hK).IsShift
      (w.stoppingTubeSetting hg hle mT q (K + 1) (hK.trans K.le_succ)) where
  tube_eq := rfl
  K_eq := rfl
  k_eq := by
    change K + 1 - _ = K - _ + 1
    omega
  mT_eq := by
    change K + 1 - (K + 1 - _) + mT = K - (K - _) + mT
    omega

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
