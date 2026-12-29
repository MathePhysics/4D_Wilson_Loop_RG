module

public import CoreLean.WilsonLoop.Core.BackgroundFieldPairDomain
public import CoreLean.WilsonLoop.Core.ChainPairSetting
public import CoreLean.WilsonLoop.Core.LevelLandauConfig

/-!
# The configuration in the Landau gauge along the complex lines

Supplement `S-lem:top-taylor` reads the operators of the renormalisation group at the complex
configurations `U(τ) = e^{ia₀A(τ)}`, `A(τ) = 𝓗_k(τB)`, for `|τ| ≤ ρ₀/‖B‖_∞` (the paragraph before
the lemma): by Core `thm:background-field`(ii) the field `A(τ)` is holomorphic in `τ` there, with
`‖A(τ)‖_∞ + ‖∇A(τ)‖_∞ + ‖D^*DA(τ)‖_∞ ≤ 3B₆‖τB‖_∞` (`S-lem:top-taylor`(i)), and Cauchy's estimate on
the circle `|τ| = ρ₀/‖B‖_∞` bounds the coefficients of the operators.  The configuration `U(B)` of
the tori of the chain (`ZeroCouplingSetting.chainLandauConfig`) is defined at the real fields only,
from a chosen Landau family.  This file supplies the complex line through a real field `B`,
`‖B‖_∞ ≤ 1`: a family `A(τ)` holomorphic on a disc whose radius depends on `L` and `G` only, with
the bound of `eq:background-bounds`, whose configuration is `U(tB)` at the real `t` near `0`.

## Main definitions

* `ZeroCouplingSetting.IsLandauLine P n m B ρ B₆ A`: `A` is a complex line of the configuration in
  the Landau gauge through `B` on the disc of radius `ρ`, with the constant `B₆`.

## Main statements

* `ZeroCouplingSetting.exists_isLandauLine`: there are `ρ > 0` and `B₆ ≥ 0`, depending on `L` and
  `G` only, such that in the regime every real field `B` of the top lattice of every torus of the
  chain with `‖B‖_∞ ≤ 1` has a complex line on the disc of radius `ρ` with the constant `B₆`.

## Implementation notes

The line is `τ ↦ φ(τY)`, `Y` the rows of `B` (`DomainSeq.layerRows`) and `φ` a bounded Landau
family at the trivial base on a polydisc of a radius uniform in the sequence
(`RetainedVariational.exists_isBoundedTrivialLandauFamily_eventuallyEq`), which agrees with the
chosen family at the real rows near `0`.  The rows have the supremum norm `‖Y‖ ≤ √N ‖B‖_∞`
(`LieSpace.norm_val_le`), so that the disc of radius `r/√N`, `r` the radius of the polydisc, maps
into the polydisc.

## References

* Supplement `S-lem:top-taylor`(i), and the paragraph before it.
* Core `thm:background-field`(ii), `eq:background-bounds`, `lem:real-points`(ii).
-/

@[expose] public section

open Filter Metric
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **A complex line of the configuration in the Landau gauge** (Supplement, the paragraph before
`S-lem:top-taylor`: `A(τ) = 𝓗_k(τB)` and `U(τ) = e^{ia₀A(τ)}`; Core `thm:background-field`(ii)):
a family `A(τ)` of forms of the fine lattice of the torus `𝕋_m` of the chain for the step `n + 1`
(on the sequence of the top level, `levelSeqDom`), which on the disc `|τ| < ρ`

* is holomorphic, with `A(0) = 0`;
* takes its values in `𝔤^c`, and is in the Landau gauge relative to `1`;
* is bounded by `B₆|τ|‖B‖_∞` in the norm of `eq:background-bounds` (`backgroundFieldNorm`; the
  source's `3B₆‖τB‖_∞`);

and whose configuration `e^{ia₀A(t)}` is `U(tB)` (`chainLandauConfig`) at the real `t` near `0`.

This is the part of `S-lem:top-taylor`(i) on `A(τ)`: the current `J(τ)`, the coarse field
`B_k(τB)`, the coefficient `A₁ = H_kB` and the commutation with the translations of `T^{(k)}` are
not part of it. -/
structure IsLandauLine (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (ρ B₆ : ℝ) (A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))) : Prop where
  /-- The line is holomorphic on the disc. -/
  analyticOnNhd : AnalyticOnNhd ℂ A (ball 0 ρ)
  /-- The line passes through `0`. -/
  map_zero : A 0 = 0
  /-- The values lie in `𝔤^c`. -/
  mem_lieForms : ∀ τ ∈ ball (0 : ℂ) ρ, A τ ∈ lieForms G.lieInput_of_compactSpace
  /-- The forms are in the Landau gauge relative to `1`. -/
  inLandauGauge : ∀ τ ∈ ball (0 : ℂ) ρ, RetainedGauge.InLandauGauge (P.levelSeqDom n m n le_rfl)
    G.lieInput_of_compactSpace Set.univ RelativeAverage.oneC (A τ)
  /-- The bound of `eq:background-bounds`. -/
  norm_le : ∀ τ ∈ ball (0 : ℂ) ρ,
    backgroundFieldNorm RelativeAverage.oneC (A τ) ≤ B₆ * ‖τ‖ * ‖B‖
  /-- At the real points near `0` the configuration of the line is `U(tB)`. -/
  eventually_chainLandauConfig_eq : ∀ᶠ t : ℝ in 𝓝 0,
    P.chainLandauConfig n m (t • B) = (AverageHolo.moveC RelativeAverage.oneC
      (PairConcrete.aC (P.levelSeqDom n m n le_rfl) • A t)).cast
        (P.size_eq_N0_levelSeqDom le_rfl).symm

namespace IsLandauLine

variable {P} {n m : ℕ}
  {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace}
  {ρ ρ' B₆ B₆' : ℝ} {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))}

/-- A line on a disc is one on every smaller disc, with every larger constant. -/
theorem mono (h : P.IsLandauLine n m B ρ B₆ A) (hρ : ρ' ≤ ρ) (hB₆ : B₆ ≤ B₆') :
    P.IsLandauLine n m B ρ' B₆' A where
  analyticOnNhd := h.analyticOnNhd.mono (ball_subset_ball hρ)
  map_zero := h.map_zero
  mem_lieForms τ hτ := h.mem_lieForms τ (ball_subset_ball hρ hτ)
  inLandauGauge τ hτ := h.inLandauGauge τ (ball_subset_ball hρ hτ)
  norm_le τ hτ := (h.norm_le τ (ball_subset_ball hρ hτ)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₆ (norm_nonneg τ)) (norm_nonneg B))
  eventually_chainLandauConfig_eq := h.eventually_chainLandauConfig_eq

/-- The line is complex differentiable on its disc. -/
theorem differentiableOn (h : P.IsLandauLine n m B ρ B₆ A) : DifferentiableOn ℂ A (ball 0 ρ) :=
  h.analyticOnNhd.differentiableOn

end IsLandauLine

omit [NeZero N] [CompactSpace G.carrier] in
/-- The supremum norm of the rows of a field of `𝔤` on one layer is at most `√N` times the
supremum norm of the field (`LieSpace.norm_val_le`). -/
theorem _root_.CoreLean.WilsonLoop.DomainSeq.norm_layerRows_le {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (hG : G.LieInput) (j : ℕ)
    (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    ‖D.layerRows hG j B‖ ≤ Real.sqrt N * ‖B‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun c ↦ ?_
  rw [DomainSeq.layerRows_apply, DomainSeq.lieRows_apply]
  refine (LieSpace.norm_val_le _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  by_cases hc : c.scale = j
  · subst hc
    simpa using norm_le_pi_norm B _
  · simp [hc, norm_nonneg]

/-- **The complex lines of the configuration in the Landau gauge, on a uniform disc** (Supplement,
the paragraph before `S-lem:top-taylor`, and `S-lem:top-taylor`(i); Core
`thm:background-field`(ii)): for a compact connected group there are numbers `ρ > 0` and
`B₆ ≥ 0`, depending on `L` and `G` only, such that in the regime, on every torus `𝕋_m` of the
chain for every step `n + 1`, every real field `B` of `T^{(n+1)}` with `‖B‖_∞ ≤ 1` has a complex
line `A(τ)` of the configuration in the Landau gauge on the disc `|τ| < ρ` with the constant `B₆`
(`IsLandauLine`): holomorphic, with values in `𝔤^c`, in the Landau gauge,
`‖A(τ)‖ ≤ B₆|τ|‖B‖_∞` in the norm of `eq:background-bounds`, and `U(tB) = e^{ia₀A(t)}` for the
real `t` near `0`.

The source states the holomorphy on the disc `|τ| ≤ ρ₀/‖B‖_∞` for every `B`; the lines here are
those of the unit ball `‖B‖_∞ ≤ 1`, on the disc `|τ| < ρ`, which is the same statement up to the
scaling `B ↦ B/‖B‖_∞`. -/
theorem exists_isLandauLine [ConnectedSpace G.carrier] :
    ∃ ρ > (0 : ℝ), ∃ B₆ ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace, ‖B‖ ≤ 1 → ∃ A, P.IsLandauLine n m B ρ B₆ A := by
  obtain ⟨Mc, r, B₆, hr, hB₆, H⟩ := exists_isBoundedTrivialLandauFamily_eventuallyEq
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (NeZero.pos N))
  refine ⟨r / Real.sqrt N, div_pos hr hN, Real.sqrt N * B₆, by positivity, ?_⟩
  filter_upwards [eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩] with P hMc n m B hB
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
    (Nat.succ_le_succ le_rfl)
  obtain ⟨φ, hφ, hagree⟩ := H D.toSeqDom rfl hMc P.twentySeven_le_R
  set Y := D.layerRows G.lieInput_of_compactSpace (n + 1) B
  have hYB : ‖Y‖ ≤ Real.sqrt N * ‖B‖ := D.norm_layerRows_le _ _ B
  have hY : ‖Y‖ ≤ Real.sqrt N := hYB.trans (mul_le_of_le_one_right hN.le hB)
  -- the disc maps into the polydisc of `φ`
  have hmem : ∀ τ ∈ ball (0 : ℂ) (r / Real.sqrt N),
      τ • Y ∈ rowPolydiscC G (LBond D.toSeqDom) r := fun τ hτ ↦ by
    refine ⟨fun c ↦ (G.lieCSubmodule G.lieInput_of_compactSpace).smul_mem τ
      (G.lie_subset_lieC (DomainSeq.lieRows_mem_lie _ c)), ?_⟩
    rw [mem_ball_zero_iff, lt_div_iff₀ hN] at hτ
    rw [norm_smul]
    nlinarith [norm_nonneg τ, norm_nonneg Y]
  refine ⟨fun τ ↦ φ (τ • Y), ⟨fun τ hτ ↦ ?_, ?_, fun τ hτ ↦ hφ.mem_lieForms G.isClosed_mats
    (hmem τ hτ), fun τ hτ ↦ hφ.inLandauGauge _ (hmem τ hτ), fun τ hτ ↦ ?_, ?_⟩⟩
  · exact (hφ.analyticOnNhd _ (hmem τ hτ)).comp (f := fun z : ℂ ↦ z • Y)
      (analyticAt_id.smul analyticAt_const)
  · simp only [zero_smul, hφ.map_zero]
  · refine (hφ.norm_le _ (hmem τ hτ)).trans ?_
    rw [norm_smul]
    nlinarith [mul_le_mul_of_nonneg_left hYB (mul_nonneg hB₆ (norm_nonneg τ))]
  · -- at the real `t` near `0`, `φ` is the chosen family at the rows of `tB`
    have hl : Tendsto (fun t : ℝ ↦ (t : ℂ) • Y) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    filter_upwards [hl.eventually hagree] with t ht
    have hrows : (t : ℂ) • Y = D.layerRows G.lieInput_of_compactSpace (n + 1) (t • B) := by
      rw [map_smul]
      exact (Complex.coe_smul t Y)
    rw [ht fun c ↦ by
      rw [hrows]
      exact DomainSeq.lieRows_mem_lie _ c, hrows]
    rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
