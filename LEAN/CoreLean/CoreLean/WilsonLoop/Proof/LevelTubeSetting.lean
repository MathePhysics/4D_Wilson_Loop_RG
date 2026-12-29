module

public import CoreLean.WilsonLoop.Proof.ConstructionSystem

/-!
# The tube settings on the torus of the theorem — [WL] `lem:infinite-volume`, `sec:identity`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) runs the construction of the
target `(K, ḡ)` on the torus `𝕋` of the theorem, whose lattice `𝕋_q` of the level `q` has
`2 L^{m_T + q}` sites per side and whose fine lattice `𝕋_K` has `2 L^{m_T + K}`: "on the torus `𝕋`
of the theorem up to the stopping step `K'`" (`def:construction`, `lem:infinite-volume`).  At the
stopping step the lattice of the block field is `𝕋_{j_q}`, with `N_q = 2 L^{m_T + j_q}` sites per
side (`eq:stopping-sites`).

This file gives the tube settings of these runs: for the tube of the target, the cutoff `K` and an
order `k ≤ K' = K - j_q`, the torus whose lattice of the order `k` has `2 L^{m_T + K - k}` sites per
side.  Its grids fit, and for `m_T + q ≥ 1` it admits the step `k` in the sense of [WL]
(`TubeSetting.Admits`), because `j_q ≥ q + 3 + m + log_L R^{[j_q+1]}` ([WL] `def:stopping-index`)
and the cube exponents grow by at most one per step ([WL] `lem:tube-cubes`(ii)).

## Main definitions

* `ParameterConstants.levelTubeSetting`: the tube setting of the order `k ≤ K - j_q` on the torus of
  the theorem at the level `q`.
* `ParameterConstants.TubeSetting.IsLevel`: `q` is a level of the torus of a tube setting
  (`m_𝕋 + q ≥ 1`).

## Main statements

* `ParameterConstants.add_cubeExp_add_le`: `M R_i L³ L^q ≤ L^{K - i}` for `i ≤ K - j_q`.
* `ParameterConstants.cellNum_levelTubeSetting`: its lattice of the order `j ≤ k` has
  `L^{K - q - j} · 2 L^{m_T + q}` sites per side, those of the lattice `𝕋_q` refined `K - q - j`
  times; at `j = 0` this is the lattice of the expectation `𝔼_K` of `W_K(𝒞)`.
* `ParameterConstants.TubeSetting.admits_of_add_stoppingIndex_le`: a torus admits the steps up to
  the stopping step `K - j_q` of a level `q` of it.
* `ParameterConstants.isLevel_levelTubeSetting`, `ParameterConstants.admits_levelTubeSetting`: for
  `m_T + q ≥ 1`, `q` is a level of the torus, which admits the step `k`.

## References

* [WL] `def:construction`, `lem:infinite-volume`, `def:stopping-index`, `lem:tube-cubes`,
  `sec:identity`, `eq:stopping-sites`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace ParameterConstants

open ConstructionConstants

variable {L : ℕ} (PC : ParameterConstants L) {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀)

include hg hle in
/-- **The cubes of the orders `i ≤ K - j_q` are small against the torus of the theorem**:
`M R_i L³ L^q ≤ L^{K - i}`, in the exponents of `L`.  The cube exponent of the order `i` is at most
that of `j_q + 1` plus the number of steps from `j_q + 1` to `K - i` ([WL] `lem:tube-cubes`(ii)),
and `j_q ≥ q + 3 + m + log_L R^{[j_q+1]}` ([WL] `def:stopping-index`). -/
theorem add_cubeExp_add_le {K q i : ℕ} (hi : i + PC.stoppingData.stoppingIndex gbar q ≤ K) :
    PC.stoppingData.m + PC.stoppingData.cubeExp gbar (K - i) + 3 + q ≤ K - i := by
  set jq := PC.stoppingData.stoppingIndex gbar q
  have hjq : q + PC.stoppingData.qbar gbar jq ≤ jq :=
    StoppingData.add_qbar_stoppingIndex_le hg (lt_one hle).le q
  unfold StoppingData.qbar at hjq
  have h := cubeExp_add_le (C := PC.toConstructionConstants) hg hle (jq + 1) (K - i - (jq + 1))
  have h' : PC.stoppingData.cubeExp gbar (K - i) ≤
      PC.stoppingData.cubeExp gbar (jq + 1 + (K - i - (jq + 1))) :=
    StoppingData.cubeExp_mono hg (lt_one hle).le (by omega)
  omega

/-- **The tube setting of the order `k ≤ K - j_q` on the torus of the theorem** ([WL]
`def:construction`: the densities are formed "on the torus `𝕋` of the theorem up to the stopping
step `K'`"; `lem:infinite-volume`): the tube of the target `(K, ḡ)`, the cutoff `K`, the order `k`,
and the torus whose lattice of the order `k` has `2 L^{m_T + K - k}` sites per side, that is
`2 L^{m_T + K}` at the order `0` (`cellNum_levelTubeSetting`).  At `k = K - j_q` the lattice of the
order `k` is `𝕋_{j_q}`, with `2 L^{m_T + j_q}` sites per side ([WL] `eq:stopping-sites`).  The
grids fit since `j_q ≥ q + 3 + m + log_L R^{[j_q+1]}` ([WL] `def:stopping-index`) and the cube
exponents grow by at most one per step ([WL] `lem:tube-cubes`(ii)). -/
@[simps]
def levelTubeSetting (K q mT k : ℕ) (hk : k + PC.stoppingData.stoppingIndex gbar q ≤ K) :
    PC.TubeSetting where
  tube := tube hg hle
  K := K
  k := k
  mT := K - k + mT
  le_cutoff := by omega
  one_le_mT := by
    have := StoppingData.level_add_three_le_stoppingIndex (D := PC.stoppingData) hg
      (lt_one hle).le q
    omega
  fits i hi := by
    have := PC.add_cubeExp_add_le hg hle (K := K) (q := q) (i := i) (by omega)
    change PC.stoppingData.m + PC.stoppingData.cubeExp gbar (K - i) + i ≤ _
    omega

variable {PC} in
/-- **`q` is a level of the torus of the setting** ([WL] `sec:results`: "A level is an integer
`q ≥ 0` with `m_𝕋 + q ≥ 1`", so that a period consists of `2 L^{m_𝕋 + q} ≥ 2L` bonds of `𝕋_q`):
the lattice `𝕋_q`, of the order `K - q`, has `2 L^{m_𝕋' + k - (K - q)}` sites per side, for the
side `2 L^{m_𝕋'}` of the lattice of the order `k` (`TubeSetting.mT`), so that `m_𝕋 + q ≥ 1` reads
`K - q < m_𝕋' + k`.  Under the truncated subtraction the two agree when `m_𝕋' + k ≥ 1`, in
particular on every torus which admits a step (`TubeSetting.Admits`); for `q > K` and
`m_𝕋' + k = 0` the level `m_𝕋 + q = q - K ≥ 1` is not one here. -/
def TubeSetting.IsLevel (S : PC.TubeSetting) (q : ℕ) : Prop :=
  S.K - q < S.mT + S.k

variable {PC} in
instance (S : PC.TubeSetting) (q : ℕ) : Decidable (S.IsLevel q) :=
  inferInstanceAs (Decidable (_ < _))

variable {PC} in
theorem TubeSetting.isLevel_iff (S : PC.TubeSetting) {q : ℕ} :
    S.IsLevel q ↔ S.K - q < S.mT + S.k :=
  Iff.rfl

variable {PC} in
theorem TubeSetting.IsLevel.le {S : PC.TubeSetting} {q : ℕ} (h : S.IsLevel q) :
    S.K - q ≤ S.mT + S.k :=
  Nat.le_of_lt h

variable {PC} in
/-- **A torus admits the steps up to the stopping step of a level** ([WL] `lem:infinite-volume`:
"`𝕋` admits the steps up to `K'`"; `TubeSetting.Admits`): if the order `k` of the setting is at
most the stopping step `K' = K - j_q` of a level `q` of its torus, with the stopping index `j_q` of
the tube ([WL] `def:stopping-index`), the torus admits the step `k` (`TubeSetting.IsLevel`: `q`
is a level of the torus).  The proof is that of [WL] `lem:stopping-index`:
`j_q ≥ q + 3 + m + log_L R^{[j_q+1]}` and the cube exponents grow by at most one per step
([WL] `lem:tube-cubes`(ii)). -/
theorem TubeSetting.admits_of_add_stoppingIndex_le (S : PC.TubeSetting) {q : ℕ}
    (hk : S.k + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K)
    (hq : S.IsLevel q) : S.Admits := by
  rw [TubeSetting.isLevel_iff] at hq
  have hg := S.tube.gbar_pos
  have hg1 := S.gbar_lt_one
  have hjq := StoppingData.add_qbar_stoppingIndex_le (D := PC.stoppingDataOf S.tube) hg hg1.le q
  set jq := (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q
  unfold StoppingData.qbar at hjq
  have h := StoppingData.cubeExp_add_le (D := PC.stoppingDataOf S.tube) hg hg1 S.step_le (jq + 1)
    (S.K - S.k - (jq + 1))
  have h' : (PC.stoppingDataOf S.tube).cubeExp S.tube.gbar (S.K - S.k) ≤
      (PC.stoppingDataOf S.tube).cubeExp S.tube.gbar (jq + 1 + (S.K - S.k - (jq + 1))) :=
    StoppingData.cubeExp_mono hg hg1.le (by omega)
  refine S.admits_iff.2 ?_
  change q + (3 + PC.m + _) ≤ jq at hjq
  omega

variable {PC hg hle}

/-- **The lattices of the tube setting are those of the torus of the theorem**: the lattice of the
order `j ≤ k` has `L^{K - q - j} · 2 L^{m_T + q}` sites per side, the lattice `𝕋_q` refined
`K - q - j` times.  At `j = 0` this is the lattice `𝕋_K` of the expectation `𝔼_K` of the
renormalised expectation `W_K(𝒞)` (`renormExpect`). -/
theorem cellNum_levelTubeSetting {K q mT k : ℕ}
    (hk : k + PC.stoppingData.stoppingIndex gbar q ≤ K) {j : ℕ} (hj : j ≤ k) :
    (PC.levelTubeSetting hg hle K q mT k hk).cubeSystem.cellNum j =
      L ^ (K - q - j) * (2 * L ^ (mT + q)) := by
  have := StoppingData.level_le_stoppingIndex (D := PC.stoppingData) hg (lt_one hle).le q
  change 2 * L ^ (K - k + mT + k - j) = _
  rw [show K - k + mT + k - j = (K - q - j) + (mT + q) by omega, pow_add]
  ring

/-- **`q` is a level of the torus of the theorem** for `m_T + q ≥ 1` ([WL] `sec:results`). -/
theorem isLevel_levelTubeSetting {K q mT k : ℕ}
    (hk : k + PC.stoppingData.stoppingIndex gbar q ≤ K) (hmq : 1 ≤ mT + q) :
    (PC.levelTubeSetting hg hle K q mT k hk).IsLevel q := by
  have := StoppingData.level_add_three_le_stoppingIndex (D := PC.stoppingData) hg (lt_one hle).le q
  change K - q < K - k + mT + k
  omega

/-- **The torus of the theorem admits the step `k ≤ K - j_q`** for `m_T + q ≥ 1` ([WL]
`lem:infinite-volume`: "`𝕋` admits the steps up to `K'`"; `TubeSetting.Admits`): its lattice of
the order `k` has at least `2 L⁴ M R_k` sites per side. -/
theorem admits_levelTubeSetting {K q mT k : ℕ}
    (hk : k + PC.stoppingData.stoppingIndex gbar q ≤ K) (hmq : 1 ≤ mT + q) :
    (PC.levelTubeSetting hg hle K q mT k hk).Admits :=
  (PC.levelTubeSetting hg hle K q mT k hk).admits_of_add_stoppingIndex_le (q := q) hk
    (isLevel_levelTubeSetting hk hmq)

end ParameterConstants

end WilsonLoop

end CoreLean
