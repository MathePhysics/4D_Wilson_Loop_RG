module

public import CoreLean.WilsonLoop.Proof.InductiveStepData
import CoreLean.WilsonLoop.Proof.LoopLengths

/-!
# The transport exponent up to the stopping step — [WL] `eq:stopping-coupling`, `sec:assembly`

A traversal of the step `n + 1` contributes a transport of norm at most `e^{c'_π 𝔯_{n+1}}` to the
product of the norms of a group ([WL] `eq:group-product`), with `𝔯_{n+1} = ĝ_{n+1}^{1/2}` and
`c'_π = 2 √N c_π`.  The hypothesis `4 Λ M c'_π 𝔯_{n+1} ≤ ν` of [WL] `lem:group-weight` (with `L` in
the place of `ν`, of `prop:marked-size`) is a requirement on the coupling `γ_q` of the stopping
scale: it holds below a bound `γ_♯(c_𝒞)` which is chosen before the run and the ensemble.

## Main statements

* `ParameterConstants.ChainRunSetting.ref_le_coupling`: `ĝ_j ≤ g_j` at the steps `j ≤ k`
  of a chain run.
* `ParameterConstants.ChainRunSetting.IsInductiveStepSetting.coupling_le_apply_repConst`:
  `g_j ≤ γ_♯(c_𝒞)` at the steps `j ≤ k` of the setting of the inductive step, for a run of positive
  length `k`; `IsInductiveStepSetting.ref_le_apply_repConst`: the same for `ĝ_j`.
* `StoppingCouplingBound.exists_mul_mul_sqrt_le`: a bound `γ_♯` with `a c √g ≤ ν` for `c ≥ 0` and
  `0 < g ≤ γ_♯(c)`.
* `exists_stoppingCouplingBound_transport`: the bounds on the couplings and on the transport
  exponent at the steps `n + 1 ≤ k` of the setting of the inductive step (so `k` is positive).

## References

* [WL] `eq:representation-constant`, `eq:stopping-coupling`, `prop:marked-size`,
  `eq:group-product`, `lem:group-weight`, `sec:assembly`.
-/

public section

open Filter Topology

namespace CoreLean.WilsonLoop

/-- **A bound below which `a c √g ≤ ν`** ([WL] `sec:assembly`, the conditions of the third kind):
for `a ≥ 0` and `ν > 0` there is a bound `γ_♯`, depending on `a` and `ν` alone, such that
`a c √g ≤ ν` for all `c ≥ 0` and `0 < g ≤ γ_♯(c)`. -/
theorem StoppingCouplingBound.exists_mul_mul_sqrt_le {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 < ν) :
    ∃ s : StoppingCouplingBound, ∀ c, 0 ≤ c → ∀ g, 0 < g → g ≤ s c → a * c * √g ≤ ν := by
  refine exists_forall_of_eventually_nhdsGT (fun c c' _ hcc' g _ h ↦ le_trans (by gcongr) h)
    fun c _ ↦ ?_
  have h : Tendsto (fun g : ℝ ↦ a * c * √g) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).const_mul (a * c)
  exact (h.mono_left nhdsWithin_le_nhds).eventually_le_const hν

namespace ParameterConstants.ChainRunSetting

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants}

/-- **`ĝ_j ≤ g_j` along a chain run** ([WL] `lem:tube-couplings`(i), after `eq:stopping-coupling`),
at the steps `j ≤ k`. -/
theorem ref_le_coupling (Z : PC.ChainRunSetting G P eMc O Hc) {j : ℕ} (hj : j ≤ Z.k) :
    Z.setting.ref j ≤ (Z.setting.parameterSystem Z.run.x).coupling j :=
  Tube.ref_le_coupling (Z.isHistory.lower_le j hj) (Z.isHistory.le_upper j hj)

namespace IsInductiveStepSetting

variable {Z : PC.ChainRunSetting G P eMc O Hc} {Λstar : ℝ} {γs : StoppingCouplingBound}
  {rg : RGConstruction G L} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}

/-- **`g_j ≤ γ_♯(c_𝒞)` up to the stopping step** ([WL], after `eq:stopping-coupling`): in the
setting of the inductive step, `g_j ≤ γ_q ≤ γ_♯(c_𝒞)` at the steps `j ≤ k` of a run of positive
length.  A run of length `0` is excluded because its setting does not give `j_q ≤ K`. -/
theorem coupling_le_apply_repConst (hZ : Z.IsInductiveStepSetting Λstar γs rg q E)
    (hk : 0 < Z.k) {j : ℕ} (hj : j ≤ Z.k) :
    (Z.setting.parameterSystem Z.run.x).coupling j ≤ γs E.repConst :=
  Z.isHistory.coupling_le_of_zpow_le_stoppingCouplingInvSq hj (by have := hZ.k_le; omega)
    (γs.pos E.repConst_nonneg) hZ.coupling_le

/-- **`ĝ_j ≤ γ_♯(c_𝒞)` up to the stopping step** ([WL], after `eq:stopping-coupling`): in the
setting of the inductive step, `ĝ_j ≤ g_j ≤ γ_♯(c_𝒞)` at the steps `j ≤ k` of a run of positive
length, as in `coupling_le_apply_repConst`. -/
theorem ref_le_apply_repConst (hZ : Z.IsInductiveStepSetting Λstar γs rg q E)
    (hk : 0 < Z.k) {j : ℕ} (hj : j ≤ Z.k) : Z.setting.ref j ≤ γs E.repConst :=
  (Z.ref_le_coupling hj).trans (hZ.coupling_le_apply_repConst hk hj)

end IsInductiveStepSetting

end ParameterConstants.ChainRunSetting

section Transport

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The transport exponent up to the stopping step** ([WL] `sec:assembly`: "The bound
`4 Λ M c'_π 𝔯_{k+1} ≤ ν` is of this kind, since `𝔯_{k+1} = ĝ_{k+1}^{1/2}` with `ĝ_{k+1} ≤ γ_q` for
`k < K'`"): for `Λ ≥ 2`, `ν > 0` and the block size `M ≥ 1` there is a bound `γ_♯`, chosen before
the constants of the construction, the run and the ensemble, such that in every setting of the
inductive step with a bound `σ ≤ γ_♯` and block size `M`, at every step `n + 1 ≤ k` (the run then
has positive length),

* `ĝ_j ≤ g_j ≤ σ(c_𝒞)` for all `j ≤ n + 1`;
* `4 Λ M c'_𝒞 √ĝ_{n+1} ≤ ν` with `c'_𝒞 = 2 √N c_𝒞`, the hypothesis of `lem:group-weight` and, as
  `ν ≤ 1 ≤ L` there, of `prop:marked-size`;
* `c'_𝒞 √ĝ_{n+1} ≤ ν / M`, the bound on the exponent of one traversal in `eq:group-product`.

Since `c_π ≤ c_𝒞` (`Ensemble.repConst_le`), the bounds hold for the representation of every loop. -/
theorem exists_stoppingCouplingBound_transport {Λ ν : ℝ} (M : ℕ) (hΛ : 2 ≤ Λ) (hν : 0 < ν)
    (hM : 0 < M) :
    ∃ s : StoppingCouplingBound, ∀ {PC : ParameterConstants L}
      {P : ZeroCouplingSetting G L} {e : ℕ} {O : OldTestsConstants}
      {H : HistoryPlaquetteConstants} (Z : PC.ChainRunSetting G P e O H)
      (rg : RGConstruction G L) (q : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
      (σ : StoppingCouplingBound), σ ≤ s → Z.IsInductiveStepSetting Λ σ rg q E →
      Z.setting.cubeSystem.M = M → ∀ n : ℕ, n + 1 ≤ Z.k →
        (∀ j ≤ n + 1, Z.setting.ref j ≤ (Z.setting.parameterSystem Z.run.x).coupling j ∧
          (Z.setting.parameterSystem Z.run.x).coupling j ≤ σ E.repConst) ∧
        4 * Λ * M * (2 * √(N : ℝ) * E.repConst) * √(Z.setting.ref (n + 1)) ≤ ν ∧
        (2 * √(N : ℝ) * E.repConst) * √(Z.setting.ref (n + 1)) ≤ ν / M := by
  obtain ⟨s, hs⟩ := StoppingCouplingBound.exists_mul_mul_sqrt_le
    (a := 4 * Λ * M * (2 * √(N : ℝ))) (by positivity) hν
  refine ⟨s, fun Z rg q E σ hσ hZ _ n hn ↦ ?_⟩
  have hk : 0 < Z.k := n.succ_pos.trans_le hn
  have hc := E.repConst_nonneg
  have hexp : 4 * Λ * M * (2 * √(N : ℝ) * E.repConst) * √(Z.setting.ref (n + 1)) ≤ ν := by
    rw [← mul_assoc (4 * Λ * M)]
    exact hs _ hc _ (Z.setting.ref_pos _) ((hZ.ref_le_apply_repConst hk hn).trans (hσ _))
  refine ⟨fun j hj ↦ ⟨Z.ref_le_coupling (hj.trans hn),
    hZ.coupling_le_apply_repConst hk (hj.trans hn)⟩, hexp, ?_⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [le_div_iff₀ hM']
  have h0 : 0 ≤ 2 * √(N : ℝ) * E.repConst * √(Z.setting.ref (n + 1)) * M := by positivity
  calc _ ≤ 4 * Λ * (2 * √(N : ℝ) * E.repConst * √(Z.setting.ref (n + 1)) * M) :=
        le_mul_of_one_le_left h0 (by linarith)
    _ = 4 * Λ * M * (2 * √(N : ℝ) * E.repConst) * √(Z.setting.ref (n + 1)) := by ring
    _ ≤ ν := hexp

end Transport

end CoreLean.WilsonLoop
