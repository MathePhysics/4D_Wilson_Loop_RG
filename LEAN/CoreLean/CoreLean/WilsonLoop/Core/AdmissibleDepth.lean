module

public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.SmallOldComponents

/-!
# The depth of the operation along the scales of an admissible system

The remark after Core `def:admissible` (`Continuum Limit Drafts/BALABAN_CORE.tex`) defines the depth
`N(j) = max (N₀(j) + 1, N'(j))` of the operation of the order `j`.  The operation reads the regions
of large fields of the orders `h ≤ j' ≤ j`, `h = j - N(j)`.  This file proves that the order `h`
does not decrease with `j`: `N(n') ≤ N(n) + (n' - n)` for `n ≤ n'` (`depth_le_add`).  So the
operations of the earlier orders have begun no later than the present one, which the condition (iv)
of `def:treated-components` uses along a run (`RunData.mem_oldComponents_run_iff`).  For a tube
[WL] `lem:depth`(i) says more, that the depth does not increase
(`StoppingData.depth_mono`); its condition on the steps is not needed here.

The number `N₀(j)` is the least zero `m ≥ 2` of `f(m) = e_{j-m+1} - (m - 1)`, `R_i = L^{e_i}`, which
begins at `f(2) = e_{j-1} - 1 ≥ 0` and decreases by `0` or `1` at each step (Core, the proof of
`lem:component-sizes`(iv)).  A start of the order `n` is a point at which the `f` of the order `n'`
is not positive, up to the shift by `n' - n`.

## Main statements

* `CubeSystem.IsDepthStart.exists_le_add`, `CubeSystem.IsDepthStart.depthStart_le_add`: the numbers
  `N₀`.
* `ParameterSystem.IsAdmissible.depth_le_add`: the depth.
* `OperationParams.isStartDepth_iff_isDepthStart`: the start depths of `def:treated-components` are
  the starts of the depth below the depth of the operation.
* `OperationParams.IsActive.isDepthStart`: at an order at which some component can be small and old
  there is a start of the depth.

## References

* Core `def:admissible` (the remark after it), `def:treated-components`,
  `lem:component-sizes`(iv).  [WL] `def:depth`, `lem:depth`(i).
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

namespace CubeSystem

variable {C : CubeSystem} {n n' N₀ : ℕ}

/-- **A start of the depth at an order gives one at every later order** (Core, the proof of
`lem:component-sizes`(iv)): if `N₀` is a start at `n ≤ n'`, there is one at `n'` which is at most
`N₀ + (n' - n)`, provided `R_{n'-1} > 1`. -/
theorem IsDepthStart.exists_le_add (h : C.IsDepthStart n N₀) (hnn' : n ≤ n') (hn' : n' ≤ C.k)
    (he : 1 ≤ C.eR (n' - 1)) : ∃ m ≤ N₀ + (n' - n), C.IsDepthStart n' m := by
  obtain ⟨h2, hle, hpow⟩ := h
  rw [pow_eq_R_iff] at hpow
  -- the least `m ≥ 2` with `f(m) ≤ 0`
  have hex : ∃ m, 2 ≤ m ∧ C.eR (n' + 1 - m) ≤ m - 1 :=
    ⟨N₀ + (n' - n), by omega, by rw [show n' + 1 - (N₀ + (n' - n)) = n + 1 - N₀ by omega]; omega⟩
  classical
  have hle' : Nat.find hex ≤ N₀ + (n' - n) := Nat.find_min' hex
    ⟨by omega, by rw [show n' + 1 - (N₀ + (n' - n)) = n + 1 - N₀ by omega]; omega⟩
  obtain ⟨hm2, hm⟩ := Nat.find_spec hex
  refine ⟨_, hle', hm2, by omega, pow_eq_R_iff.2 (le_antisymm ?_ hm)⟩
  rcases hm2.eq_or_lt with h' | h'
  · rw [← h', show n' + 1 - 2 = n' - 1 by omega]
    exact he
  · have hmin := Nat.find_min hex (Nat.sub_one_lt_of_lt h')
    have hanti := C.eR_succ_le (n' + 1 - Nat.find hex) (by omega)
    rw [show n' + 1 - Nat.find hex + 1 = n' + 1 - (Nat.find hex - 1) by omega] at hanti
    push Not at hmin
    have := hmin (by omega)
    omega

/-- **`N₀(n') ≤ N₀(n) + (n' - n)`** for `n ≤ n'`, if there is a start at `n` and `R_{n'-1} > 1`. -/
theorem IsDepthStart.depthStart_le_add (h : C.IsDepthStart n N₀) (hnn' : n ≤ n') (hn' : n' ≤ C.k)
    (he : 1 ≤ C.eR (n' - 1)) : C.depthStart n' ≤ C.depthStart n + (n' - n) :=
  let ⟨_, hm, hstart⟩ := (isDepthStart_depthStart ⟨_, h⟩).exists_le_add hnn' hn' he
  (depthStart_le hstart).trans hm

end CubeSystem

namespace ParameterSystem.IsAdmissible

variable {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ} {n n' N₀ : ℕ}

/-- `log ĝ_j⁻² ≥ 1` for `γ ≤ e^{-1/2}`. -/
theorem one_le_log_ref (h : P.IsAdmissible a ĝ) (hγ : a.γ ≤ Real.exp (-(1 / 2))) {j : ℕ}
    (hj : j ≤ P.k) : 1 ≤ Real.log (ĝ j ^ (-2 : ℤ)) := by
  have := (Real.log_le_iff_le_exp (h.ref_pos hj)).2 ((h.ref_le_gamma hj).trans hγ)
  rw [Real.log_zpow]
  push_cast
  linarith

/-- `log ĝ_j⁻² > 1` for `γ ≤ e^{-1/2}` below the last order, where `ĝ_j < γ`. -/
theorem one_lt_log_ref (h : P.IsAdmissible a ĝ) (hγ : a.γ ≤ Real.exp (-(1 / 2))) {j : ℕ}
    (hj : j < P.k) : 1 < Real.log (ĝ j ^ (-2 : ℤ)) := by
  have h1 := h.cg_le j hj
  have h2 := a.cg_pos
  refine (h.one_le_log_ref hγ (Nat.succ_le_of_lt hj)).trans_lt
    (Real.log_lt_log (zpow_pos (h.ref_pos (Nat.succ_le_of_lt hj)) _) (by linarith))

/-- `R_j > 1` for `γ ≤ e^{-1/2}` below the last order (Core, the proof of
`lem:component-sizes`(iv)). -/
theorem one_le_eR (h : P.IsAdmissible a ĝ) (hγ : a.γ ≤ Real.exp (-(1 / 2))) {j : ℕ}
    (hj : j < P.k) : 1 ≤ P.eR j :=
  (Nat.pow_le_pow_iff_right P.one_lt_L).1
    (by simpa [CubeSystem.R] using h.L_le_R_of_one_lt_log hj.le (h.one_lt_log_ref hγ hj))

/-- `N'` does not increase with the order, for `γ ≤ e^{-1/2}`. -/
theorem depthPrime_anti (h : P.IsAdmissible a ĝ) (hγ : a.γ ≤ Real.exp (-(1 / 2)))
    (hnn' : n ≤ n') (hn' : n' ≤ P.k) :
    P.depthPrime a ĝ n' ≤ P.depthPrime a ĝ n := by
  have h1 := h.one_le_log_ref hγ hn'
  have hlog := h.log_ref_anti hnn' hn'
  rcases le_total 0 a.depthExponent with hν | hν
  · exact CubeSystem.depthPrime_le ((CubeSystem.zpow_neg_depthPrime_le
      (CubeSystem.exists_zpow_neg_le _ _ (by linarith))).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith) hlog (by linarith)))
  · exact (CubeSystem.depthPrime_le (N := 0)
      (by simpa using Real.one_le_rpow h1 (by linarith))).trans (Nat.zero_le _)

/-- **The order `h = n - N(n)` of the operations does not decrease** (the remark after Core
`def:admissible`, `def:treated-components`), in the form `N(n') ≤ N(n) + (n' - n)` for `n ≤ n'`, at
an order `n` at which there is a number `N₀`, for `γ ≤ e^{-1/2}`. -/
theorem depth_le_add (h : P.IsAdmissible a ĝ) (hγ : a.γ ≤ Real.exp (-(1 / 2)))
    (hs : P.IsDepthStart n N₀) (hnn' : n ≤ n') (hn' : n' ≤ P.k) :
    P.depth a ĝ n' ≤ P.depth a ĝ n + (n' - n) := by
  rcases hnn'.eq_or_lt with rfl | hlt
  · simp
  have h1 := hs.depthStart_le_add hnn' hn' (h.one_le_eR hγ (by omega))
  have h2 := h.depthPrime_anti hγ hnn' hn'
  simp only [CubeSystem.depth_eq_max]
  omega

end ParameterSystem.IsAdmissible

namespace OperationParams

variable {P : OperationParams} {C : CubeSystem} {n : ℕ}

/-- **The two notions of a start**: at an order `n ≥ N - 1`, the start depths of
`def:treated-components` are the starts of the depth (the remark after Core `def:admissible`) which
are below the depth `N` of the operation.  Both ask `L^{N₀-1} = R_{n-N₀+1}`. -/
theorem isStartDepth_iff_isDepthStart (h : P.depth ≤ n + 1) {N₀ : ℕ} :
    P.IsStartDepth C n N₀ ↔ C.IsDepthStart n N₀ ∧ N₀ < P.depth := by
  unfold IsStartDepth CubeSystem.IsDepthStart
  by_cases hN : N₀ < P.depth
  · rw [show n + 1 - N₀ = n - N₀ + 1 by omega]
    have hn : N₀ ≤ n + 1 := by omega
    tauto
  · tauto

/-- **At an order at which some component can be small and old there is a start of the depth**. -/
theorem IsActive.isDepthStart (h : P.IsActive C n) : C.IsDepthStart n (P.startDepth C n) :=
  ((isStartDepth_iff_isDepthStart (by have := h.depth_lt; omega)).1 h.isStartDepth).1

end OperationParams

end WilsonLoop

end CoreLean
