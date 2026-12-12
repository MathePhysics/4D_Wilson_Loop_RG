import CoreLean.MomentumTorus
import CoreLean.WilsonLoop.Core.OneLoopTotal

/-!
# The one-loop window: the reduction to the estimates of the symbols

[WL] `thm:one-loop-window` (Supplement `S-prop:one-loop-window`) states that the partial sums of
the coefficients `b_j` at zero coupling stay within a bounded distance of `2c (n - m) ln L`.  The
Supplement proves it at one fixed momentum `p₀ ≠ 0` of the lattice `T^{(k)}` of the level `k`,
from three estimates of symbols:

* (a) **the Gaussian total** (`S-prop:gaussian-total`): the symbol of the polarisation of
  `ℒ_k(B) = Σ_{j<k} log Z^{(j)}(U_k(e^{iB})) + const` is `Φ_k Δ̂_k(p)` up to `C_G + ε_k(p)`, with
  `Φ_k = Σ_{j=1}^k b_j`, the symbol `Δ̂_k` of the action of the background, and `ε_k(p) → 0` along
  the chain `𝔗_∞`;
* (b) **the one-loop total** (`S-prop:one-loop-window`, Steps 1–3: the identity
  `S-eq:window-identity`, its limit along the chain, and `S-prop:top-level`,
  `S-prop:bare-from-top`, `S-prop:current-total`): the same symbol is `c ln(1/η_k²) Δ̂_k(p)`,
  `η_k = L^{-k}`, up to a bounded error;
* (c) **the lower bound of the symbol of the action** (`S-eq:coarse-action-bounds`, Core
  `prop:momentum-space`(iv)): `Δ̂_k(p₀)_{22} ≥ γ'_0`.

The symbol `Δ̂_k` of the action is defined in `Core/MinimalSymbol.lean` (`minimalSymbol`), the
Gaussian total and (a) are in `Core/GaussianTotal.lean` (`gaussianTotal`,
`exists_gaussianTotal_symbol_sub_le`).  This file proves (c) from upstream's bounds of the symbols
`σ_{μν}` (`MomentumSymbols.sigma_bounds`), proves (b) by Step 3 from Steps 1–2 and the estimates
`S-prop:top-level`, `S-prop:bare-from-top`, `S-prop:current-total` (`Core/OneLoopTotal.lean`), and
proves the window from (a), (b), (c) by the arithmetic of Steps 3–4 (`S-eq:window-estimate`).

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.windowMomentum P`, `windowLabel P n m`,
  `windowAmplitude`, `windowMomenta`: the momentum `p₀ = (2πn₀/ℓ, 0, 0, 0)`, its label on the tori
  of the chain, the amplitude `b = e₂`, and the compact set `𝒦 = [π/3, 2π/3] × 0` of
  `S-prop:one-loop-window`.

## Main statements

* `momentum_eq_pk`: on `(ℤ/K)^4` the momenta are upstream's `MomentumTorus.pk` (the plane waves
  are upstream's `TorusFourier.ch`, `planeWave_apply_eq_ch` in `Core/PolarisationFourier.lean`).
* `minimalFormLowerConst_le_re_windowForm`: **(c)**, `Δ̂_k(p₀)_{22} ≥ γ'_0`.
* `exists_gaussianTotal_symbol_sub_oneLoop_le`: **(b)**, Steps 1–3 of `S-prop:one-loop-window`,
  from Steps 1–2 (`exists_gaussianTotal_symbol_sub_windowForms_le`, sorried), `S-prop:bare-from-top`
  (`exists_norm_bareFromTopForm_sub_le`, sorried) and `S-prop:current-total`
  (`norm_currentTotalForm_le`).
* `abs_sub_le_of_eventually_norm_sub_le`, `abs_sum_Ico_sub_mul_le`: the arithmetic of Steps 3–4
  and of the reduction to the partial sums.
* `exists_abs_sum_zeroCouplingCoeff_sub_le`: **the one-loop window** ([WL]
  `thm:one-loop-window`), from (a) (`exists_gaussianTotal_symbol_sub_le`), (b), (c).

## Implementation notes

* **Units and momenta.**  The fields `B` of the step `n + 1` live on the bonds of `T^{(n+1)}`,
  `(ℤ/ℓ_m)^4` with `ℓ_m = 2L^{e+m+1}`, in the units `a_{n+1} = 1`.  A momentum is a label
  `q ∈ (ℤ/ℓ_m)^4` with the momentum `p = 2πq̃/ℓ_m` (`momentum`) and the plane wave `e^{ip·y}`
  (`planeWave`); `S-eq:symbol-plane-wave` reads the polarisation at a plane wave through the
  symbol `polarisationSymbol`.
* **Amplitudes.**  The estimates are stated for every `c ∈ ℂ^4`, one component of the source's
  amplitude `b ∈ (𝔤^c)^4` in an orthonormal basis of `𝔤`; they are equivalent to the source's
  (`Core/GaussianTotal.lean`, implementation notes).
* **The symbol of the action.**  `Δ̂_k` is defined by its closed form, Core `eq:minimal-form`,
  which is upstream's `MomentumTorus.minimal_form` on upstream's torus `Tor (NN r K)` and
  `MomentumSymbols.fibre_minimum` on one fibre.  Its identification with the symbol of the
  polarisation of the action on our lattice (Core `lem:action-coefficient`(i),
  `prop:momentum-space`(iv) through a bridge `Site ↔ Tor`, modelled on `SFBounds.tr`) belongs to
  the proofs of (a) (`polarisationSymbol_gaussianTotal_sub_eq_sum_symbolForm`) and (b), and is not
  needed for the reduction.
* **The momentum `p₀`.**  The Supplement takes `p₀ = 2πn₀/ℓ_*` on the smallest torus `𝕋_{m_*}` of
  the chain which admits the step; any torus of the chain serves, since the later sides are
  multiples of the earlier ones.  Here the torus `𝕋_0` of side `ℓ_0 = 2L^{e+1} ≥ 6` is taken,
  with `n₀ = ⌈ℓ_0/6⌉`; the label of `p₀` on `𝕋_m` is `n₀ L^m e_1` (`momentum_windowLabel`).

## References

* [WL] `thm:one-loop-window`, `eq:one-loop-coefficient`, `eq:beta-split`.
* Supplement `S-sec:k-step-total`, `S-eq:symbol-plane-wave`, `S-eq:coarse-action-bounds`,
  `S-prop:gaussian-total`, `S-prop:current-total`, `S-prop:bare-from-top`, `S-prop:top-level`,
  `S-prop:one-loop-window` (`S-eq:window-identity`, `S-eq:window-estimate`).
* Core `def:symbols`, `prop:momentum-space`(iv), `eq:minimal-form`.
-/

open Filter Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The momenta and the amplitude of the window, and (c) -/

/-- A real number in `(0, 2π)` is a nonzero angle. -/
private theorem coe_angle_ne_zero {x : ℝ} (h₀ : 0 < x) (h₁ : x < 2 * Real.pi) :
    (x : Real.Angle) ≠ 0 := by
  rw [Ne, Real.Angle.coe_eq_zero_iff]
  rintro ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  have hπ := Real.pi_pos
  have hk₀ : (0 : ℝ) < k := by nlinarith
  have hk₁ : (k : ℝ) < 1 := by nlinarith
  have : (0 : ℤ) < k := by exact_mod_cast hk₀
  have : k < (1 : ℤ) := by exact_mod_cast hk₁
  omega

/-- **The amplitude of the window** `b = e₂` (Supplement `S-prop:one-loop-window`: `b_μ = δ_{μ2} t`
with `tr(t^* t) = 1`), transverse to the window momentum. -/
def windowAmplitude : Fin 4 → ℂ :=
  Pi.single 1 1

/-- **The compact set of momenta of the window** (Supplement `S-prop:one-loop-window`, Step 3):
`𝒦 = {(p₁, 0, 0, 0) | p₁ ∈ [π/3, 2π/3]}`. -/
def windowMomenta : Set (Fin 4 → ℝ) :=
  Pi.single 0 '' Set.Icc (Real.pi / 3) (2 * Real.pi / 3)

theorem isCompact_windowMomenta : IsCompact windowMomenta :=
  isCompact_Icc.image (continuous_single (A := fun _ : Fin 4 ↦ ℝ) 0)

/-- On the window momenta `p ≢ 0` and `2p ≢ 0` modulo `2π`. -/
theorem windowMomenta_ne_zero {p : Fin 4 → ℝ} (hp : p ∈ windowMomenta) :
    (fun i ↦ (p i : Real.Angle)) ≠ 0 ∧ (fun i ↦ ((2 * p i : ℝ) : Real.Angle)) ≠ 0 := by
  obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := hp
  have hπ := Real.pi_pos
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun h 0
    simp only [Pi.single_eq_same, Pi.zero_apply] at this
    exact coe_angle_ne_zero (by linarith) (by linarith) this
  · have := congrFun h 0
    simp only [Pi.single_eq_same, Pi.zero_apply] at this
    exact coe_angle_ne_zero (by linarith) (by linarith) this

/-- **(c): the symbol of the action at the window momentum** (Supplement `S-prop:one-loop-window`,
Step 4): for `p₀ = (t, 0, 0, 0)` with `t ∈ [π/3, 2π/3]` (`windowMomenta`) and the transverse
amplitude `b = e₂` (`windowAmplitude`), `Δ̂_k(p₀)_{22} ≥ γ'_0`, since
`|∂¹b|² = |e^{it} - 1|² = 4 sin²(t/2) ≥ 1`. -/
theorem minimalFormLowerConst_le_re_windowForm (r : ℕ) {p : Fin 4 → ℝ} (hp : p ∈ windowMomenta) :
    minimalFormLowerConst ≤
      (star windowAmplitude ⬝ᵥ (minimalSymbol r p *ᵥ windowAmplitude)).re := by
  obtain ⟨t, ht, rfl⟩ := hp
  have hπ := Real.pi_pos
  have hp (i : Fin 4) : |(Pi.single 0 t : Fin 4 → ℝ) i| ≤ Real.pi := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Pi.single_eq_same, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [Pi.single_eq_of_ne hi, abs_zero]
      exact hπ.le
  have hp0 : (Pi.single 0 t : Fin 4 → ℝ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (by linarith [ht.1, hπ] : (0 : ℝ) < t).ne'
  refine le_trans ?_ (minimalFormLowerConst_mul_curvatureNormSq_le r hp hp0 _)
  rw [windowAmplitude, curvatureNormSq_single_zero_single_one]
  refine le_mul_of_one_le_right minimalFormLowerConst_pos.le ?_
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two, Real.norm_eq_abs]
  have hsin : 1 / 2 ≤ Real.sin (t / 2) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.2])
      (by linarith [ht.1])
  rw [abs_of_pos (by linarith)]
  nlinarith

/-- On the torus `(ℤ/K)^4`, the momenta are upstream's `MomentumTorus.pk`, the momenta of
`prop:momentum-space` (`MomentumTorus.minimal_form`). -/
theorem momentum_eq_pk {K : ℕ} [NeZero K] (q : Fin 4 → ZMod K) :
    momentum q = MomentumTorus.pk K q :=
  rfl

/-! ### The window momentum -/

namespace ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- `n₀ = ⌈ℓ_0/6⌉` with `ℓ_0 = 2L^{e+1}`, the side of `T^{(n+1)}` on the torus `𝕋_0` of the chain:
the index of the window momentum (Supplement `S-prop:one-loop-window`, "the momentum"). -/
def windowIndex : ℕ :=
  (2 * L ^ (P.e + 1) + 5) / 6

/-- **The window momentum** `p₀ = (2πn₀/ℓ_0, 0, 0, 0)`, `ℓ_0 = 2L^{e+1}` (Supplement
`S-prop:one-loop-window`): `p₀₁ ∈ [π/3, 2π/3]` (`windowMomentum_zero_mem_Icc`), and `p₀` is a
momentum of `T^{(n+1)}` on every torus of the chain (`momentum_windowLabel`). -/
def windowMomentum : Fin 4 → ℝ :=
  Pi.single 0 (2 * Real.pi * P.windowIndex / (2 * L ^ (P.e + 1)))

/-- **The label of the window momentum** on the torus `𝕋_m` of the chain for the step `n + 1`:
`n₀ L^m e_1`, since `T^{(n+1)}` has the side `ℓ_m = L^m ℓ_0` there. -/
def windowLabel (n m : ℕ) : Site ((P.chainScales n m).cellNum (n + 1)) :=
  Pi.single 0 ((P.windowIndex * L ^ m : ℕ) : ZMod _)

/-- `π/3 ≤ p₀₁ ≤ 2π/3`. -/
theorem windowMomentum_zero_mem_Icc :
    P.windowMomentum 0 ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3) := by
  have h3 : 3 ≤ L ^ (P.e + 1) :=
    P.three_le_L.trans (Nat.le_self_pow (Nat.succ_ne_zero _) L)
  have h₁ : 2 * L ^ (P.e + 1) ≤ 6 * P.windowIndex := by unfold windowIndex; omega
  have h₂ : 3 * P.windowIndex ≤ 2 * L ^ (P.e + 1) := by unfold windowIndex; omega
  have h₁' : (2 * L ^ (P.e + 1) : ℝ) ≤ 6 * P.windowIndex := by exact_mod_cast h₁
  have h₂' : (3 * P.windowIndex : ℝ) ≤ 2 * L ^ (P.e + 1) := by exact_mod_cast h₂
  have hℓ : (0 : ℝ) < 2 * L ^ (P.e + 1) := by
    have : (3 : ℝ) ≤ L ^ (P.e + 1) := by exact_mod_cast h3
    linarith
  have hπ := Real.pi_pos
  rw [windowMomentum, Pi.single_eq_same, Set.mem_Icc, div_le_div_iff₀ (by norm_num) hℓ,
    div_le_div_iff₀ hℓ (by norm_num)]
  constructor <;> nlinarith

/-- The window momentum is the momentum of its label on every torus of the chain. -/
theorem momentum_windowLabel (n m : ℕ) : momentum (P.windowLabel n m) = P.windowMomentum := by
  have hL : 0 < L := by have := P.three_le_L; omega
  have hside : (P.chainScales n m).cellNum (n + 1) = 2 * L ^ (P.e + m + 1) :=
    Scales.cellNum_succ_torusChain
  have hle : P.windowIndex * L ^ m ≤ (P.chainScales n m).cellNum (n + 1) / 2 := by
    have : P.windowIndex ≤ L ^ (P.e + 1) := by unfold windowIndex; omega
    rw [hside, Nat.mul_div_cancel_left _ two_pos, show P.e + m + 1 = P.e + 1 + m by ring,
      pow_add]
    exact Nat.mul_le_mul_right _ this
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · rw [momentum, windowLabel, Pi.single_eq_same, ZMod.valMinAbs_natCast_of_le_half hle,
      windowMomentum, Pi.single_eq_same, hside]
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    push_cast
    rw [show P.e + m + 1 = P.e + 1 + m by ring, pow_add]
    field_simp
  · simp [momentum, windowLabel, windowMomentum, Pi.single_eq_of_ne hi]

/-- The window label is a nonzero momentum. -/
theorem windowLabel_ne_zero (n m : ℕ) : P.windowLabel n m ≠ 0 := by
  intro h
  have h0 := congrFun (P.momentum_windowLabel n m) 0
  rw [h, (momentum_eq_zero_iff).2 rfl, Pi.zero_apply] at h0
  linarith [(P.windowMomentum_zero_mem_Icc).1, Real.pi_pos]

/-- The window momentum lies in the compact set of the window. -/
theorem windowMomentum_mem : P.windowMomentum ∈ windowMomenta :=
  ⟨_, P.windowMomentum_zero_mem_Icc, rfl⟩

end ZeroCouplingSetting

/-! ### The arithmetic of the window -/

/-- **The division of Steps 3–4** of Supplement `S-prop:one-loop-window` (`S-eq:window-estimate`):
if, along a sequence, `x_m` is within `C₁ + ε₁(m)` of `Φ δ` and within `C₂ + ε₂(m)` of `A δ`, with
`ε₁, ε₂ → 0` and `δ ≥ γ > 0`, then `|Φ - A| ≤ (C₁ + C₂)/γ`. -/
theorem abs_sub_le_of_eventually_norm_sub_le {x : ℕ → ℂ} {Φ A δ γ C₁ C₂ : ℝ}
    {ε₁ ε₂ : ℕ → ℝ} (hγ : 0 < γ) (hδ : γ ≤ δ) (hε₁ : Tendsto ε₁ atTop (𝓝 0))
    (hε₂ : Tendsto ε₂ atTop (𝓝 0)) (h₁ : ∀ᶠ m in atTop, ‖x m - ((Φ * δ : ℝ) : ℂ)‖ ≤ C₁ + ε₁ m)
    (h₂ : ∀ᶠ m in atTop, ‖x m - ((A * δ : ℝ) : ℂ)‖ ≤ C₂ + ε₂ m) :
    |Φ - A| ≤ (C₁ + C₂) / γ := by
  have key : ∀ᶠ m in atTop, |Φ - A| * δ ≤ C₁ + C₂ + (ε₁ m + ε₂ m) := by
    filter_upwards [h₁, h₂] with m hm₁ hm₂
    calc |Φ - A| * δ = ‖((Φ * δ : ℝ) : ℂ) - ((A * δ : ℝ) : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul,
            abs_of_pos (hγ.trans_le hδ)]
      _ ≤ ‖((Φ * δ : ℝ) : ℂ) - x m‖ + ‖x m - ((A * δ : ℝ) : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₁ + C₂ + (ε₁ m + ε₂ m) := by rw [norm_sub_rev]; linarith
  have hlim : Tendsto (fun m ↦ C₁ + C₂ + (ε₁ m + ε₂ m)) atTop (𝓝 (C₁ + C₂)) := by
    simpa using tendsto_const_nhds.add (hε₁.add hε₂)
  rw [le_div_iff₀ hγ]
  exact (mul_le_mul_of_nonneg_left hδ (abs_nonneg _)).trans (ge_of_tendsto hlim key)

/-- **The reduction to the partial sums** (Supplement `S-prop:one-loop-window`, first line): if
`|Σ_{j<k} b_j - a k| ≤ C` for every `k`, then `|Σ_{j=m}^{n-1} b_j - a (n - m)| ≤ 2C` for `m ≤ n`. -/
theorem abs_sum_Ico_sub_mul_le {b : ℕ → ℝ} {a C : ℝ}
    (h : ∀ k : ℕ, |∑ j ∈ Finset.range k, b j - a * k| ≤ C) {m n : ℕ} (hmn : m ≤ n) :
    |∑ j ∈ Finset.Ico m n, b j - a * ((n : ℝ) - m)| ≤ 2 * C := by
  rw [Finset.sum_Ico_eq_sub _ hmn]
  calc |∑ j ∈ Finset.range n, b j - ∑ j ∈ Finset.range m, b j - a * ((n : ℝ) - m)|
      = |(∑ j ∈ Finset.range n, b j - a * n) - (∑ j ∈ Finset.range m, b j - a * m)| := by
        ring_nf
    _ ≤ |∑ j ∈ Finset.range n, b j - a * n| + |∑ j ∈ Finset.range m, b j - a * m| :=
        abs_sub _ _
    _ ≤ 2 * C := by linarith [h n, h m]

/-! ### The estimates of the symbols, and the window -/

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **(b) The one-loop total** (Supplement `S-prop:one-loop-window`, Steps 1–3): in the regime,
for every compact set `𝒦` of momenta with `p ≢ 0` and `2p ≢ 0` modulo `2π`, there is a number
`C ≥ 0`, independent of the step, such that for every step `n + 1` and `p ∈ 𝒦` there are numbers
`ε(m) → 0` along the chain with
`|star c ⬝ᵥ (Π̂(p) - c ln(1/η_{n+1}²) Δ̂_{n+1}(p)) c| ≤ (C + ε(m)) |c|²`, `η_{n+1} = L^{-(n+1)}`,
on every torus `𝕋_m` of the chain which admits the step and on which `p` is a momentum of
`T^{(n+1)}`, for every amplitude `c ∈ ℂ^4`, with `Π̂` and `Δ̂_{n+1}` as in
`exists_gaussianTotal_symbol_sub_le` and the one-loop coefficient `c = 11κ/(48π²)`
(`GaugeGroup.oneLoopCoefficient`).

The source proves this at one momentum `p₀`, with `C = C_T(𝒦) + sup_𝒦 C_F + C_𝒥`, and the
proof here is the source's Step 3: Steps 1–2 (`exists_gaussianTotal_symbol_sub_windowForms_le`:
`S-eq:window-identity` on each torus and its limit along the chain, with the symbols of the three
functionals) write the symbol of the Gaussian total as the sum of the symbol `Π_{F_{n+1}}(p)` of
the top level, bounded by `C_T(𝒦)` (`S-prop:top-level`), the form of the bare functional seen from
the level `n + 1` (`bareFromTopForm`) and the form of the total of the terms of the current
(`currentTotalForm`), up to `ε(m) → 0`; `S-prop:bare-from-top`
(`exists_norm_bareFromTopForm_sub_le`) gives the second as `c ln(1/η_{n+1}²) Δ̂_{n+1}(p)` up to
`sup_𝒦 C_F`, and `S-prop:current-total` (`norm_currentTotalForm_le`) bounds the third by `C_𝒥`.
The source fixes one compact set and one transverse amplitude `b_μ = δ_{μ2} t`; here every compact
set `𝒦` and every `c ∈ ℂ^4` are taken, as Steps 1–3 allow. -/
theorem exists_gaussianTotal_symbol_sub_oneLoop_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ 𝒦 : Set (Fin 4 → ℝ), IsCompact 𝒦 →
      (∀ p ∈ 𝒦, (fun i ↦ (p i : Real.Angle)) ≠ 0 ∧ (fun i ↦ ((2 * p i : ℝ) : Real.Angle)) ≠ 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ p ∈ 𝒦, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
            ‖star c ⬝ᵥ ((polarisationSymbol (P.gaussianTotal n m) (planeWave q) -
                (2 * G.oneLoopCoefficient * Real.log L * (n + 1)) •
                  minimalSymbol (Blocks.half L (n + 1)) p) *ᵥ c)‖ ≤
              (C + ε m) * ∑ μ, ‖c μ‖ ^ 2 := by
  obtain ⟨Ψ, hΨ, hdec⟩ := exists_gaussianTotal_symbol_sub_windowForms_le (L := L) hsimple
  filter_upwards [hdec] with P hP 𝒦 h𝒦 hp𝒦
  obtain ⟨CJ, hCJ, R, hR, hP⟩ := hP
  obtain ⟨CT, hCT, hP⟩ := hP 𝒦 h𝒦 hp𝒦
  have hp0 {p : Fin 4 → ℝ} (hp : p ∈ 𝒦) : p ≠ 0 := by
    rintro rfl
    exact (hp𝒦 0 hp).1 (funext fun _ ↦ by simp)
  obtain ⟨CF, hCF, hbare⟩ := exists_norm_bareFromTopForm_sub_le hΨ h𝒦 fun h ↦ hp0 h rfl
  have hL : 1 < L := by have := P.three_le_L; omega
  refine ⟨CT + CF + currentTotalConst L CJ,
    add_nonneg (add_nonneg hCT hCF) (currentTotalConst_nonneg hL hCJ), fun n p hp ↦ ?_⟩
  obtain ⟨T, hT, ε, hε, hdec⟩ := hP n p hp
  refine ⟨ε, hε, fun m hm q hq c ↦ ?_⟩
  have hq0 : q ≠ 0 := fun h ↦ hp0 hp (by rw [← hq, h, (momentum_eq_zero_iff).2 rfl])
  -- `ln(1/η_{n+1}²) = 2(n + 1) ln L`
  have hlog : Real.log (((2 * Blocks.half L (n + 1) + 1 : ℕ) : ℝ) ^ 2) =
      2 * Real.log L * (n + 1) := by
    rw [Blocks.two_half_add_one P.odd_L, Nat.cast_pow, ← pow_mul, Real.log_pow]
    push_cast
    ring
  set Δ := star c ⬝ᵥ (minimalSymbol (Blocks.half L (n + 1)) p *ᵥ c)
  set B := bareFromTopForm Ψ (Blocks.half L (n + 1)) p c
  set J := currentTotalForm (P.chainScales n m) (n + 1) R q c
  set x := star c ⬝ᵥ (polarisationSymbol (P.gaussianTotal n m) (planeWave q) *ᵥ c)
  set y := star c ⬝ᵥ (T *ᵥ c)
  have e : star c ⬝ᵥ ((polarisationSymbol (P.gaussianTotal n m) (planeWave q) -
      (2 * G.oneLoopCoefficient * Real.log L * (n + 1)) •
        minimalSymbol (Blocks.half L (n + 1)) p) *ᵥ c) =
      (x - (y + B + J)) + y +
        (B - ((G.oneLoopCoefficient *
          Real.log (((2 * Blocks.half L (n + 1) + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) * Δ) + J := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hlog, Complex.real_smul]
    push_cast
    ring
  have h₁ := hdec m hm q hq c
  have h₂ : ‖y‖ ≤ CT * nsq c :=
    (norm_star_dotProduct_mulVec_le T c).trans (mul_le_mul_of_nonneg_right hT (nsq_nonneg c))
  have h₃ := hbare (Blocks.half L (n + 1)) p hp (fun μ ↦ hq ▸ abs_momentum_le q μ) c
  have h₄ := norm_currentTotalForm_le (P.chainScales n m) (k := n + 1) (Nat.le_add_left _ _) hCJ
    hR hq0 c
  change ‖_‖ ≤ (CT + CF + currentTotalConst L CJ + ε m) * nsq c
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) h₄).trans ?_
  rw [show (P.chainScales n m).L = L from rfl] at *
  nlinarith [h₁, h₂, h₃, h₄]

/-- **The one-loop window** ([WL] `thm:one-loop-window`, Supplement `S-prop:one-loop-window`): for a
simple group there is a number `C_W ≥ 0` such that
`|Σ_{j=m+1}^{n} b_j - 2c (n - m) ln L| ≤ C_W` for all `0 ≤ m < n`, with the one-loop coefficient
`c = 11 κ / (48 π²)` of `G` ([WL] `eq:one-loop-coefficient`, `GaugeGroup.oneLoopCoefficient`), in
the regime.  [WL]'s `C_W` depends on the constants of the stages 0–5; here it is chosen after the
setting.  With the shift of the index (`zeroCouplingCoeff P j = b_{j+1}`) the sum is over
`j ∈ [m, n)`.

The proof is the Supplement's: at the window momentum `p₀` and the amplitude `e₂`, (a)
(`exists_gaussianTotal_symbol_sub_le`) and (b) (`exists_gaussianTotal_symbol_sub_oneLoop_le`)
give `|Φ_k - 2ck ln L| Δ̂_k(p₀)_{22} ≤ C_G + C` in the limit along the chain
(`S-eq:window-estimate`), (c) (`minimalFormLowerConst_le_re_windowForm`) gives
`Δ̂_k(p₀)_{22} ≥ γ'_0`, and `C_W = 2(C_G + C)/γ'_0` (`abs_sum_Ico_sub_mul_le`). -/
theorem exists_abs_sum_zeroCouplingCoeff_sub_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CW : ℝ, 0 ≤ CW ∧ ∀ m n : ℕ, m < n →
      |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW := by
  filter_upwards [exists_gaussianTotal_symbol_sub_le hsimple,
    exists_gaussianTotal_symbol_sub_oneLoop_le hsimple] with P ha hb
  obtain ⟨CG, hCG, ε₁, hε₁, h₁⟩ := ha
  obtain ⟨CT, hCT, hb⟩ := hb windowMomenta isCompact_windowMomenta fun _ ↦ windowMomenta_ne_zero
  have hγ := minimalFormLowerConst_pos
  have hk (k : ℕ) : |∑ j ∈ Finset.range k, zeroCouplingCoeff P j -
      2 * G.oneLoopCoefficient * Real.log L * k| ≤ (CG + CT) / minimalFormLowerConst := by
    rcases k with _ | n
    · simpa using div_nonneg (add_nonneg hCG hCT) hγ.le
    obtain ⟨ε₂, hε₂, h₂⟩ := hb n _ P.windowMomentum_mem
    -- the form of the symbol of the action at `p₀` and `e₂` is real, and at least `γ'_0`
    obtain ⟨δ, hδ, hδγ⟩ : ∃ δ : ℝ, star windowAmplitude ⬝ᵥ
        (minimalSymbol (Blocks.half L (n + 1)) P.windowMomentum *ᵥ windowAmplitude) = δ ∧
          minimalFormLowerConst ≤ δ :=
      ⟨_, (ofReal_re_minimalSymbol_form _ _ _).symm,
        minimalFormLowerConst_le_re_windowForm _ P.windowMomentum_mem⟩
    have hc : ∑ μ, ‖windowAmplitude μ‖ ^ 2 = 1 := by
      simp [windowAmplitude, Fin.sum_univ_four, Pi.single_apply]
    have hform (X : Matrix (Fin 4) (Fin 4) ℂ) (a : ℝ) :
        star windowAmplitude ⬝ᵥ
            ((X - a • minimalSymbol (Blocks.half L (n + 1)) P.windowMomentum) *ᵥ
              windowAmplitude) =
          star windowAmplitude ⬝ᵥ (X *ᵥ windowAmplitude) - ((a * δ : ℝ) : ℂ) := by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hδ, Complex.real_smul,
        Complex.ofReal_mul]
    have hadm := Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L)
      (h3 := P.three_le_L) (n := n) (e := P.e)
    have hx₁ : ∀ᶠ m in atTop, ‖star windowAmplitude ⬝ᵥ (polarisationSymbol (P.gaussianTotal n m)
        (planeWave (P.windowLabel n m)) *ᵥ windowAmplitude) -
          (((∑ j ∈ Finset.range (n + 1), zeroCouplingCoeff P j) * δ : ℝ) : ℂ)‖ ≤
        CG + (L : ℝ) ^ (2 * (n + 1)) * ε₁ m / ∑ i, P.windowMomentum i ^ 2 := by
      filter_upwards [hadm] with m hm
      have := h₁ n m hm (P.windowLabel n m) (P.windowLabel_ne_zero n m) windowAmplitude
      rwa [P.momentum_windowLabel, hform, hc, mul_one] at this
    have hx₂ : ∀ᶠ m in atTop, ‖star windowAmplitude ⬝ᵥ (polarisationSymbol (P.gaussianTotal n m)
        (planeWave (P.windowLabel n m)) *ᵥ windowAmplitude) -
          (((2 * G.oneLoopCoefficient * Real.log L * (n + 1)) * δ : ℝ) : ℂ)‖ ≤ CT + ε₂ m := by
      filter_upwards [hadm] with m hm
      have := h₂ m hm (P.windowLabel n m) (P.momentum_windowLabel n m) windowAmplitude
      rwa [hform, hc, mul_one] at this
    have hε₁' : Tendsto (fun m ↦ (L : ℝ) ^ (2 * (n + 1)) * ε₁ m / ∑ i, P.windowMomentum i ^ 2)
        atTop (𝓝 0) := by
      simpa using (hε₁.const_mul ((L : ℝ) ^ (2 * (n + 1)))).div_const
        (∑ i, P.windowMomentum i ^ 2)
    have key := abs_sub_le_of_eventually_norm_sub_le hγ hδγ hε₁' hε₂ hx₁ hx₂
    rwa [Nat.cast_succ]
  refine ⟨2 * ((CG + CT) / minimalFormLowerConst), by positivity, fun m n hmn ↦ ?_⟩
  simpa [mul_assoc] using abs_sum_Ico_sub_mul_le hk hmn.le

end CoreLean.WilsonLoop
