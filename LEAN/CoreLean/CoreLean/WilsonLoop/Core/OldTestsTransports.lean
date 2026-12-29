module

public import CoreLean.WilsonLoop.Core.CloseTransports
public import CoreLean.WilsonLoop.Core.OldTestsTestedCube

/-!
# `lem:old-tests`(i), the transports, for the rules `ax` and `m`

The second statement of Core `lem:old-tests`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`, the
paragraph "The transports" of its proof, `eq:old-tests-transports`):
`‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for `y ∈ T^{(n+1)} ∩ Ω^∼_{n+1}` and `x ∈ B^1(y)`, where the tests of a
step pass (`OldTestsConstants.TransportsHold`).  The point `y` lies in a tested cube `□''`
(`HistoryTests.TestedCube`), where `V_n` is close to `V^{(n)}_{□''}` on the bonds of `B^1(y)`, the
transports of `V^{(n)}_{□''}` are trivial and its plaquettes are small; so the transports of `V_n`
are close to `1` for a rule whose transports of close fields are close
(`TransportRule.HasCloseTransports`, `lem:close-transports`), as those of the Core's rules `ax` and
`m` are.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.TestedCube.norm_transport_sub_one_le`: the bound
  `‖V_{n,𝔱}(y, x) - 1‖ ≤ 48 π L · 3 ϑ_n` in a tested cube (`eq:old-tests-transports`).
* `MinimiserConstants.IsMinimalOrbit.eventually_transportsHold_of_hasCloseTransports`: the statement
  for every rule with close transports.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.eventually_transportsHold`: the
  statement for the Core's two rules, a part of the lemma.

## Implementation notes

* **The constant.**  The Core has `2^{11} L · 6 ϑ_n ≤ 2^{14} L ϑ_n`, from `lem:moved-transports`(ii)
  for the form `B''` with `V_n = e^{iB''} V^{(n)}_{□''}`, `‖B''‖_∞ ≤ 6 ϑ_n`.  Here the bound is that
  of `lem:close-transports`, `48 π L · 3 ϑ_n ≤ 2^{14} L ϑ_n`, which is stated for the two fields.

## References

* Core, `lem:old-tests`(i), `eq:old-tests-transports`, `lem:close-transports`,
  `lem:moved-transports`(ii), (iii).
-/

@[expose] public section

open Filter

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open CubeGrid

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}

/-- **The transports of `V_n` in a block of a tested cube** (Core, the proof of `lem:old-tests`(i),
"The transports", `eq:old-tests-transports`): for a rule with close transports at the threshold `t`
(`TransportRule.HasCloseTransports`), if `α_t = 2 (1 + κ_s) ε_{n+1} L⁻² ≤ t` and `3 ϑ_n ≤ t`, then
`‖V_{n,𝔱}(y, x) - 1‖ ≤ 48 π L · 3 ϑ_n` for the points `x` of the blocks of order one of the cube. -/
theorem TestedCube.norm_transport_sub_one_le (hc : H.TestedCube hk c Vn) (hϑ : H.ϑ n ≠ ⊤)
    {t : ℝ} (h𝔱 : H.𝔱.HasCloseTransports t)
    (hα : 2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 ≤ t)
    (hϑt : 3 * (H.ϑ n).toReal ≤ t) {z : Site (C.cellNum n)}
    (hz : (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
      (C.s (n + 1) hk).sites c) :
    ‖((H.𝔱.transport n hk Vn z : GLN) : Mat) - 1‖ ≤
      48 * Real.pi * C.L * (3 * (H.ϑ n).toReal) := by
  have h := h𝔱.norm_transport_mul_inv_sub_one_le hk (V₀ := H.stepReferenceField n hk c Vn)
    (V := Vn) (z := z) (fun x μ ν hx ↦ (hc.plaqDev_le_of_parent_eq hz hx).trans hα)
    (fun μ x hx hx' ↦ ?_) hϑt
  · rwa [hc.transport_eq_one_of_mem hz, inv_one, mul_one] at h
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hϑ)
      (hc.bondDeviation_le_of_parent_eq hz (b := (μ, x)) hx hx')
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

end HistoryTests

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **`lem:old-tests`(i), second statement, for a rule with close transports** (Core): for numbers
`K` at which `thm:minimiser` holds and a threshold `t > 0`, for every large block size
`M_c = L^{eMc}`, at all small numbers `O` (a small `c₈`, depending on `t`), for the tests of every
cube system with the numbers `K` and `M_c` whose rule `𝔱` has close transports at the threshold `t`
(`TransportRule.HasCloseTransports`, `lem:close-transports`), `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for
`y ∈ T^{(n+1)} ∩ Ω^∼_{n+1}` and `x ∈ B^1(y)`, where the tests of the step pass. -/
theorem IsMinimalOrbit.eventually_transportsHold_of_hasCloseTransports
    (hK : K.IsMinimalOrbit hr hG) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        H.𝔱.HasCloseTransports t → O.TransportsHold H := by
  filter_upwards [hK.eventually_testedCube] with eMc h
  filter_upwards [h, OldTestsConstants.eventually_mul_c₈_le (2 ^ 15 * L) one_pos,
    OldTestsConstants.eventually_mul_c₈_le 3 ht, OldTestsConstants.eventually_mul_c₈_le 1 one_pos]
    with O h hc₈ hc₈t hc₈₁ C H hU h𝔱
  refine ⟨fun n hk ℓ σ Vn hnum hT z hz ↦ ?_⟩
  have hc := h C H hU n hk ℓ σ Vn hnum hT _ (Label.cubeOf_mem_inner_stepTestRegion hz)
  have hc₀ := O.c₈_pos
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  rw [← hU.L_eq] at hc₈
  -- `ε_n ≤ ½ c₈`, `ϑ_n ≤ c₈ ε_n` and `(1 + κ_s) ε_{n+1} ≤ (5/4) c₈`
  have hε := hnum.toReal_ε_pos
  have hεc := hnum.two_mul_toReal_ε_le
  have hϑ := hnum.toReal_ϑ_le
  have hε' := hnum.one_add_κs_mul_ε_succ_le
  have hα : 2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 ≤ t := by
    refine (div_le_self ?_ (one_le_pow₀ hL)).trans (by linarith)
    have := hnum.κs_pos
    positivity
  have hb := hc.norm_transport_sub_one_le hnum.ϑ_ne_top h𝔱 hα (by nlinarith) (mem_sites.2 rfl)
  have hlt := (OldTestsArith.transports (L := C.L) (by positivity) ENNReal.toReal_nonneg hϑ hε
    (by nlinarith)).2
  refine (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).2 ?_ |>.trans_eq
    (ENNReal.ofReal_toReal hnum.ε_ne_top)
  refine hb.trans_lt (lt_of_le_of_lt ?_ hlt)
  have hLϑ : 0 ≤ C.L * (H.ϑ n).toReal := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  nlinarith [Real.pi_lt_four]

/-- **`lem:old-tests`(i), second statement** (Core, `eq:old-tests-transports`): for a compact
group `G` and numbers `K` at which `thm:minimiser` holds, for every large block size
`M_c = L^{eMc}`, at all small numbers `O`, for the tests of every cube system with the numbers `K`
and `M_c` whose transport rule `𝔱` is `ax` or `m` (`def:transports`;
`HistoryTests.UsesAxialOrMeanTransports`), `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for
`y ∈ T^{(n+1)} ∩ Ω^∼_{n+1}` and `x ∈ B^1(y)`, where the tests of the step pass. -/
theorem IsMinimalOrbit.eventually_transportsHold (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        H.UsesAxialOrMeanTransports → O.TransportsHold H := by
  obtain ⟨c, hc, hm⟩ := TransportRule.exists_hasCloseTransports hr hG
    K.L_pos
  filter_upwards [hK.eventually_transportsHold_of_hasCloseTransports hc] with eMc h
  filter_upwards [h] with O h C H hU h𝔱
  obtain ⟨t, ht⟩ := hU.exists_ofRetained_eq h𝔱
  exact h C H hU (ht ▸ hm C.toScales hU.L_eq t)

end MinimiserConstants

end WilsonLoop

end CoreLean

end
