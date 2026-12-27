module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValue
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.PiLp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.SignedPerm

/-!
# Second-order vanishing of the symbols which annihilate the pure gauge fields

The symbols of the one-loop analysis of the Balaban supplement are operator-valued functions `T(p)`
of a momentum `p ∈ ℝ^d`, acting on the amplitudes `ℂ^d ⊗ 𝔤^c` of the fields, with `T(p) v(p) = 0`
for the amplitude `v_ν(p) = e^{i p_ν} - 1` of the pure gauge fields `B = v(p) ω e^{i p·y}`.
`lem:second-order-vanishing` of the supplement shows that such a symbol vanishes to second order
at `p = 0` if it is `C²` and covariant under the signed permutations of the axes, and to the order
`γ` if it is `γ`-Hölder at `0`.

## Main definitions

* `CoreLean.WilsonLoop.pureGaugeAmplitude p w`: the amplitude `v(p) ⊗ w = (v_ν(p) w)_ν`,
  `v_ν(p) = e^{i p_ν} - 1`, in `PiLp 2 (fun _ : ι ↦ W)`, the space `ℂ^ι ⊗ W` with the `L²` norm.
* `CoreLean.WilsonLoop.AnnihilatesPureGauge T`: `T(p)(v(p) ⊗ w) = 0` for all `p` and `w`, the
  hypothesis `T(p)v(p) = 0` of the supplement; `CoreLean.WilsonLoop.AnnihilatesPureGaugeNearZero T`:
  the same for `p` near `0` only.
* `CoreLean.WilsonLoop.IsSignedPermCovariant T ρ`: the covariance of the supplement under the
  signed permutations, `T(Rp) = ρ(R, p) T(p) ρ(R, p)⁻¹` with `ρ(R, ·)` unitary and differentiable
  and `ρ(R, 0)` the signed permutation matrix of `R`.
* `CoreLean.WilsonLoop.IsReflectionCovariant T ρ`: the part of it which the proof here uses,
  `T(R_λ p) ρ_λ(p) = ρ_λ(p) T(p)` near `0` for the reflections `R_λ` of the axes, with `ρ_λ`
  continuous at `0` and `ρ_λ(0)` the reflection of `ℂ^ι ⊗ W`.

## Main statements

* `CoreLean.WilsonLoop.AnnihilatesPureGaugeNearZero.apply_zero_eq_zero`: a symbol continuous at
  `0` which annihilates the pure gauge amplitudes near `0` vanishes at `0`.
* `CoreLean.WilsonLoop.IsReflectionCovariant.fderiv_eq_zero`: if moreover `T(0) = 0` and `T` is
  covariant under the reflections of the axes, `∇T(0) = 0`.
* `CoreLean.WilsonLoop.AnnihilatesPureGauge.norm_le_of_isSignedPermCovariant`:
  **`lem:second-order-vanishing`(a)**, `‖T(p)‖ ≤ (C / 2)|p|²` on the ball where `T` is `C²` with
  `‖D²T(q)[u, u]‖ ≤ C|u|²`; this is the statement of the supplement, and
  `CoreLean.WilsonLoop.AnnihilatesPureGaugeNearZero.norm_le_of_isReflectionCovariant` its
  generalisation.
* `CoreLean.WilsonLoop.AnnihilatesPureGauge.norm_le_of_norm_sub_le`:
  **`lem:second-order-vanishing`(b)**, `‖T(p) - T(0)‖ ≤ M|p|^γ` with `γ > 0` gives `T(0) = 0` and
  `‖T(p)‖ ≤ M|p|^γ`.

## Implementation notes

* **Generality.**  The axes are any finite type `ι` (the supplement has `ι = Fin 4`), and the
  symbol is any continuous `ℂ`-linear operator `T(p)` on `ℂ^ι ⊗ W = PiLp 2 (fun _ : ι ↦ W)`, for
  `W` any complex normed space, with `T(p)(v(p) ⊗ w) = 0` for all `w`.  The supplement's symbols
  `T₀(p) ⊗ 1` on `ℂ⁴ ⊗ 𝔤^c` are the case `T(p) = T₀(p) ⊗ 1`, `W = 𝔤^c`, and `‖T₀(p) ⊗ 1‖ = ‖T₀(p)‖`;
  with `W = ℂ` these are the `d × d` matrices with the operator norm of `ℓ²`.
* **The covariance.**  The proof here uses the covariance only under the reflections `R_λ` of the
  axes, in the form `T(R_λ p) ρ_λ(p) = ρ_λ(p) T(p)`, and only the continuity of `ρ_λ` at `0`, with
  `ρ_λ(0)` the reflection of `ℂ^ι ⊗ W` (`IsReflectionCovariant`); the supplement's hypotheses
  (all signed permutations, `ρ(R, ·)` unitary and differentiable, `T(Rp) = ρ T(p) ρ⁻¹`:
  `IsSignedPermCovariant`) imply these (`IsSignedPermCovariant.isReflectionCovariant`).  There the
  unitary operators `ρ(R, p)` are linear isometry equivalences of `ℂ^ι ⊗ W`, which for a Hilbert
  space `W` are the unitary operators (`unitary.linearIsometryEquiv`), so that `W` need not carry
  an inner product.  Likewise `T(p)v(p) = 0` is used only for `p` near `0`, on the axes.
* **`T(0) = 0`.**  The supplement derives `T(0) = 0` in (a) from the covariance (`T(0)` commutes
  with the signed permutation matrices, hence is scalar) and the derivative of `T(p)v(p) = 0`;
  the proof here uses the argument of (b) instead, `T(0)e_μ = lim_{s → 0} T(s e_μ)e_μ = 0`, which
  needs only the continuity of `T` at `0`.

## References

* Balaban supplement, `lem:second-order-vanishing`, and the paragraph "Bloch norms" before it
  (`v_ν(p) = e^{ip_ν} - 1`).  Upstream's `MomentumFibre.d1sym p μ` is `v_μ(p)` for `ι = Fin 4`
  (`CoreLean.WilsonLoop.pureGaugeAmplitude_apply_eq_d1sym`, in `Core/SymbolBridges.lean`).
-/

@[expose] public section

open Set Metric Filter Complex
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The pure gauge amplitude** `v(p) ⊗ w = (v_ν(p) w)_ν` with `v_ν(p) = e^{i p_ν} - 1`: the
amplitude of the pure gauge field `B = v(p) ω e^{i p·y}` of the coarse lattice (Balaban supplement,
"Bloch norms" before `lem:second-order-vanishing`). -/
def pureGaugeAmplitude (p : EuclideanSpace ℝ ι) (w : W) : PiLp 2 (fun _ : ι ↦ W) :=
  WithLp.toLp 2 fun ν ↦ (cexp (I * p ν) - 1) • w

@[simp]
theorem pureGaugeAmplitude_apply (p : EuclideanSpace ℝ ι) (w : W) (ν : ι) :
    pureGaugeAmplitude p w ν = (cexp (I * p ν) - 1) • w := rfl

/-- Along the axis `μ`, `v(s e_μ) ⊗ w = (e^{is} - 1) e_μ ⊗ w`. -/
theorem pureGaugeAmplitude_single [DecidableEq ι] (μ : ι) (s : ℝ) (w : W) :
    pureGaugeAmplitude (EuclideanSpace.single μ s) w = (cexp (I * s) - 1) • PiLp.single 2 μ w := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp
  · simp [h]

/-- `e^{is} ≠ 1` for `0 < s < 2π`. -/
private theorem cexp_I_mul_ne_one {s : ℝ} (h₀ : 0 < s) (h₁ : s < 2 * Real.pi) :
    cexp (I * s) ≠ 1 := fun h ↦ by
  have hcos : Real.cos s = 1 := by
    simpa [mul_comm I, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h
  exact h₀.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h₁).1 hcos)

variable {T : EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)}

/-! ### Symbols which annihilate the pure gauge amplitudes -/

/-- **The symbol `T` annihilates the pure gauge amplitudes**: `T(p)(v(p) ⊗ w) = 0` for all momenta
`p` and all `w`.  This is the hypothesis `T(p)v(p) = 0` of `lem:second-order-vanishing` of the
Balaban supplement, for `T(p) = T₀(p) ⊗ 1`. -/
def AnnihilatesPureGauge
    (T : EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)) : Prop :=
  ∀ p w, T p (pureGaugeAmplitude p w) = 0

/-- **The symbol `T` annihilates the pure gauge amplitudes near `0`**: `T(p)(v(p) ⊗ w) = 0` for
all `w` and all momenta `p` in a neighbourhood of `0`.  This is as much of `T(p)v(p) = 0` as the
proof of `lem:second-order-vanishing` of the Balaban supplement uses. -/
def AnnihilatesPureGaugeNearZero
    (T : EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)) : Prop :=
  ∀ᶠ p in 𝓝 0, ∀ w, T p (pureGaugeAmplitude p w) = 0

theorem AnnihilatesPureGauge.apply_pureGaugeAmplitude (h : AnnihilatesPureGauge T)
    (p : EuclideanSpace ℝ ι) (w : W) : T p (pureGaugeAmplitude p w) = 0 := h p w

theorem AnnihilatesPureGauge.nearZero (h : AnnihilatesPureGauge T) :
    AnnihilatesPureGaugeNearZero T := .of_forall h

variable [Fintype ι]

-- `Fintype ι` enters the statement only through the `Prop`-valued instances behind the
-- topology of the operators on `PiLp 2 _` (the linter's `Finite ι` does not elaborate).
set_option linter.unusedFintypeInType false in
/-- **A symbol which annihilates the pure gauge amplitudes near `0` vanishes at `0`**, if it is
continuous there: `T(0) e_μ ⊗ w = lim_{s → 0⁺} T(s e_μ) e_μ ⊗ w = 0`, since
`v(s e_μ) = (e^{is} - 1) e_μ` with `e^{is} ≠ 1`.  Balaban supplement,
`lem:second-order-vanishing`, proof of (b). -/
theorem AnnihilatesPureGaugeNearZero.apply_zero_eq_zero (h : AnnihilatesPureGaugeNearZero T)
    (hT : ContinuousAt T 0) : T 0 = 0 := by
  classical
  refine PiLp.continuousLinearMap_ext fun μ w ↦ ?_
  have hc : Tendsto (fun s : ℝ ↦ EuclideanSpace.single μ s) (𝓝[>] 0)
      (𝓝 (0 : EuclideanSpace ℝ ι)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa using (continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hTc : Tendsto (fun s : ℝ ↦ T (EuclideanSpace.single μ s)) (𝓝[>] 0) (𝓝 (T 0)) :=
    hT.tendsto.comp hc
  set e : PiLp 2 (fun _ : ι ↦ W) := PiLp.single 2 μ w with he
  have hlim : Tendsto (fun s : ℝ ↦ T (EuclideanSpace.single μ s) e) (𝓝[>] 0) (𝓝 (T 0 e)) :=
    ((continuous_eval_const e).tendsto (T 0)).comp hTc
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, T (EuclideanSpace.single μ s) e = 0 := by
    filter_upwards [hc.eventually h, Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)]
      with s hs hs'
    have h := hs w
    rw [pureGaugeAmplitude_single, map_smul] at h
    exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (cexp_I_mul_ne_one hs'.1 hs'.2))
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

set_option linter.unusedFintypeInType false in
/-- A symbol which annihilates the pure gauge amplitudes vanishes at `0`, if it is continuous
there. -/
theorem AnnihilatesPureGauge.apply_zero_eq_zero (h : AnnihilatesPureGauge T)
    (hT : ContinuousAt T 0) : T 0 = 0 :=
  h.nearZero.apply_zero_eq_zero hT

/-- **`lem:second-order-vanishing`(b)** of the Balaban supplement: if `T(p)` annihilates the pure
gauge amplitudes and `‖T(p) - T(0)‖ ≤ M|p|^γ` for all `p`, with `γ > 0`, then `T(0) = 0` and
`‖T(p)‖ ≤ M|p|^γ`. -/
theorem AnnihilatesPureGauge.norm_le_of_norm_sub_le {M γ : ℝ} (h : AnnihilatesPureGauge T)
    (hγ : 0 < γ) (hM : ∀ p, ‖T p - T 0‖ ≤ M * ‖p‖ ^ γ) :
    T 0 = 0 ∧ ∀ p, ‖T p‖ ≤ M * ‖p‖ ^ γ := by
  have hT : ContinuousAt T 0 := by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hM ?_
    have : Continuous fun p : EuclideanSpace ℝ ι ↦ M * ‖p‖ ^ γ :=
      (continuous_norm.rpow_const fun _ ↦ .inr hγ.le).const_mul M
    simpa [Real.zero_rpow hγ.ne'] using this.tendsto 0
  have h₀ := h.apply_zero_eq_zero hT
  exact ⟨h₀, fun p ↦ by simpa [h₀] using hM p⟩

/-! ### Covariance under the reflections and the signed permutations -/

section Covariance

variable [DecidableEq ι]

/-- **Covariance of a symbol under the reflections of the axes**: for the reflection `R_λ` of each
axis `λ`, `T(R_λ p) ρ_λ(p) = ρ_λ(p) T(p)` for `p` near `0`, with operators `ρ_λ(p)` on `ℂ^ι ⊗ W`
continuous at `p = 0`, where `ρ_λ(0)` is the reflection of `ℂ^ι ⊗ W`.

This is the part of the covariance of `lem:second-order-vanishing`(a) of the Balaban supplement
(`IsSignedPermCovariant`) which the proof here uses: `ρ_λ(p)` need not be invertible, isometric or
differentiable. -/
structure IsReflectionCovariant
    (T : EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W))
    (ρ : ι → EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)) :
    Prop where
  /-- `ρ_λ` is continuous at `0`. -/
  continuousAt : ∀ l, ContinuousAt (ρ l) 0
  /-- `ρ_λ(0)` is the reflection of `ℂ^ι ⊗ W`. -/
  apply_zero : ∀ l, ρ l 0 = ((SignedPerm.reflection l).linearIsometryEquiv 2 ℂ W :
    PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W))
  /-- `T(R_λ p) ρ_λ(p) = ρ_λ(p) T(p)` for `p` near `0`. -/
  eventually_mul_eq : ∀ l, ∀ᶠ p in 𝓝 0,
    T ((SignedPerm.reflection l).linearIsometryEquiv 2 ℝ ℝ p) * ρ l p = ρ l p * T p

/-- **Covariance of a symbol under the signed permutations**, the hypothesis of
`lem:second-order-vanishing`(a) of the Balaban supplement: `T(Rp) = ρ(R, p) T(p) ρ(R, p)⁻¹` for
all signed permutations `R` of the axes and all `p`, with `ρ(R, ·)` unitary and differentiable
and `ρ(R, 0)` the signed permutation matrix of `R`.

The unitary operators `ρ(R, p)` are linear isometry equivalences of `ℂ^ι ⊗ W`.  A symbol whose
`ρ` is defined or differentiable only near `0` is covered by `IsReflectionCovariant`. -/
structure IsSignedPermCovariant
    (T : EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W))
    (ρ : SignedPerm ι → EuclideanSpace ℝ ι →
      PiLp 2 (fun _ : ι ↦ W) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ι ↦ W)) : Prop where
  /-- `ρ(R, ·)` is differentiable. -/
  differentiable : ∀ R, Differentiable ℝ fun p ↦
    (ρ R p : PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W))
  /-- `ρ(R, 0)` is the signed permutation matrix of `R`. -/
  apply_zero : ∀ R, ρ R 0 = R.linearIsometryEquiv 2 ℂ W
  /-- `T(Rp) = ρ(R, p) T(p) ρ(R, p)⁻¹`. -/
  apply_eq : ∀ R p, T (R.linearIsometryEquiv 2 ℝ ℝ p) =
    (ρ R p : PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)) * T p *
      ((ρ R p).symm : PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W))

/-- The covariance under the signed permutations gives the covariance under the reflections. -/
theorem IsSignedPermCovariant.isReflectionCovariant
    {ρ : SignedPerm ι → EuclideanSpace ℝ ι →
      PiLp 2 (fun _ : ι ↦ W) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ι ↦ W)}
    (h : IsSignedPermCovariant T ρ) :
    IsReflectionCovariant T fun l p ↦ (ρ (SignedPerm.reflection l) p :
      PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)) where
  continuousAt l := (h.differentiable _).continuous.continuousAt
  apply_zero l := by rw [h.apply_zero]
  eventually_mul_eq l := .of_forall fun p ↦ by
    rw [h.apply_eq]
    ext1 x
    simp

/-- **A linear symbol covariant under the reflections of the axes vanishes**: if
`a : ℝ^ι → End(ℂ^ι ⊗ W)` is linear, with `a(R_λ v) R_λ = R_λ a(v)` for the reflection `R_λ` of
each axis `λ` (acting on `ℝ^ι` and on `ℂ^ι ⊗ W`), then `a = 0`.  The entries of `a_ϱ = a(e_ϱ)`
satisfy `(a_ϱ)_{μν} = (-1)^{[ϱ = λ] + [μ = λ] + [ν = λ]} (a_ϱ)_{μν}` for every `λ`, and the
exponent is odd for some `λ`.  Balaban supplement, `lem:second-order-vanishing`, proof of (a);
the linear part of a covariant symbol which vanishes at `0` (`IsReflectionCovariant.fderiv_eq_zero`)
and the linear part of the affine part of a covariant symbol (`Core/AffinePartVanishing.lean`)
are such maps. -/
theorem eq_zero_of_apply_reflection_mul_eq
    {A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)}
    (key : ∀ l v, A ((SignedPerm.reflection l).linearIsometryEquiv 2 ℝ ℝ v) *
        ((SignedPerm.reflection l).linearIsometryEquiv 2 ℂ W :
          PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)) =
      ((SignedPerm.reflection l).linearIsometryEquiv 2 ℂ W :
          PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)) * A v) :
    A = 0 := by
  -- in terms of the entries `x = (a_ϱ)_{μν} w`
  refine PiLp.continuousLinearMap_ext fun ϱ c ↦ PiLp.continuousLinearMap_ext fun ν w ↦ ?_
  ext μ
  have hentry (l : ι) :
      A (PiLp.single 2 ϱ (if ϱ = l then -c else c))
          (PiLp.single 2 ν (if ν = l then -w else w) : PiLp 2 (fun _ : ι ↦ W)) μ =
        if μ = l then -(A (PiLp.single 2 ϱ c) (PiLp.single 2 ν w : PiLp 2 (fun _ : ι ↦ W)) μ)
        else A (PiLp.single 2 ϱ c) (PiLp.single 2 ν w : PiLp 2 (fun _ : ι ↦ W)) μ := by
    have h := congrArg (fun B : PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W) ↦
      B (PiLp.single 2 ν w) μ) (key l (PiLp.single 2 ϱ c))
    simpa [SignedPerm.linearIsometryEquiv_reflection_single,
      SignedPerm.linearIsometryEquiv_reflection_apply] using h
  -- some `λ` gives an odd exponent, hence `x = -x`
  have hW (y : W) (hy : y = -y) : y = 0 := by
    have h2 : (2 : ℂ) • y = 0 := by
      rw [two_smul]
      nth_rewrite 2 [hy]
      exact add_neg_cancel y
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [zero_apply, zero_apply, PiLp.zero_apply]
  by_cases hν : ν = μ
  · subst hν
    have h := hentry ϱ
    by_cases hϱ : ϱ = ν
    · subst hϱ
      simp only [↓reduceIte, PiLp.single_neg, map_neg, neg_apply, neg_neg] at h
      exact hW _ h
    · simp only [↓reduceIte, PiLp.single_neg, map_neg, Ne.symm hϱ, neg_apply,
        PiLp.neg_apply] at h
      exact hW _ h.symm
  · by_cases hϱ : ϱ = μ
    · subst hϱ
      have h := hentry ν
      simp only [Ne.symm hν, ↓reduceIte, PiLp.single_neg, map_neg, PiLp.neg_apply] at h
      exact hW _ h.symm
    · have h := hentry μ
      simp only [hϱ, ↓reduceIte, hν] at h
      exact hW _ h

/-- **The first derivative at `0` of a symbol covariant under the reflections vanishes**, if
`T(0) = 0` and `T` is differentiable at `0`: `∇T(0) = 0`.  The entries of `a_ϱ = ∂_ϱ T(0)` satisfy
`(a_ϱ)_{μν} = (-1)^{[ϱ = λ] + [μ = λ] + [ν = λ]} (a_ϱ)_{μν}` for every `λ`, and the exponent is odd
for some `λ` (`eq_zero_of_apply_reflection_mul_eq`).  Balaban supplement,
`lem:second-order-vanishing`, proof of (a); the derivatives of `ρ_λ` drop out because `T(0) = 0`,
and here `ρ_λ` need not be differentiable. -/
theorem IsReflectionCovariant.fderiv_eq_zero
    {ρ : ι → EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)}
    (hρ : IsReflectionCovariant T ρ) (hT : DifferentiableAt ℝ T 0) (hT₀ : T 0 = 0) :
    fderiv ℝ T 0 = 0 := by
  set A := fderiv ℝ T 0
  -- the derivative along a line through `0` is the limit of `T(t v) / t`
  have hslope (v : EuclideanSpace ℝ ι) :
      Tendsto (fun t : ℝ ↦ t⁻¹ • T (t • v)) (𝓝[≠] 0) (𝓝 (A v)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.1 (HasFDerivAt.hasLineDerivAt hT.hasFDerivAt v)
    simpa [hT₀] using h
  -- the covariance of the derivative: `a(R_λ v) ρ_λ(0) = ρ_λ(0) a(v)`
  have key (l : ι) (v : EuclideanSpace ℝ ι) :
      A ((SignedPerm.reflection l).linearIsometryEquiv 2 ℝ ℝ v) * ρ l 0 = ρ l 0 * A v := by
    have hv : Tendsto (fun t : ℝ ↦ t • v) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ ↦ t • v := continuous_id.smul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hρt : Tendsto (fun t : ℝ ↦ ρ l (t • v)) (𝓝[≠] 0) (𝓝 (ρ l 0)) :=
      (hρ.continuousAt l).tendsto.comp hv
    have hev : (fun t : ℝ ↦ ρ l (t • v) * t⁻¹ • T (t • v)) =ᶠ[𝓝[≠] 0] fun t ↦
        t⁻¹ • T (t • (SignedPerm.reflection l).linearIsometryEquiv 2 ℝ ℝ v) * ρ l (t • v) := by
      filter_upwards [hv.eventually (hρ.eventually_mul_eq l)] with t ht
      ext1 x
      have h := DFunLike.congr_fun ht x
      rw [map_smul] at h
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp,
        Function.comp_apply] at h
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp, Function.comp_apply,
        FunLike.coe_smul, Pi.smul_apply, h, ContinuousLinearMap.map_smul_of_tower]
    exact tendsto_nhds_unique ((hslope _).mul hρt) (((hρt.mul (hslope v))).congr' hev)
  exact eq_zero_of_apply_reflection_mul_eq fun l v ↦ by simpa only [hρ.apply_zero] using key l v

/-- **Second-order vanishing of a symbol covariant under the reflections**
(`lem:second-order-vanishing`(a) of the Balaban supplement, in a general form): let `T(p)` be
continuous linear operators on `ℂ^ι ⊗ W` which annihilate the pure gauge amplitudes near `0`,
of class `C²` on the ball `|p| < r` with `‖D²T(q)[u, u]‖ ≤ C|u|²` there, and covariant under the
reflection `R_λ` of each axis, `T(R_λ p) ρ_λ(p) = ρ_λ(p) T(p)` near `0`, with `ρ_λ` continuous at
`0` and `ρ_λ(0)` the reflection of `ℂ^ι ⊗ W`.  Then `‖T(p)‖ ≤ (C / 2)|p|²` on the ball.

The supplement assumes the covariance under all signed permutations, with `ρ(R, ·)` unitary and
differentiable (`AnnihilatesPureGauge.norm_le_of_isSignedPermCovariant`), and its proof uses the
permutations, for `T(0) = 0`, and the derivatives of `ρ`.  The proof here uses the reflections
only (`T(0) = 0` by the argument of (b)), and only the continuity of `ρ` at `0`. -/
theorem AnnihilatesPureGaugeNearZero.norm_le_of_isReflectionCovariant {r C : ℝ}
    {ρ : ι → EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)}
    (h : AnnihilatesPureGaugeNearZero T) (hT : ContDiffOn ℝ 2 T (ball 0 r))
    (hC : ∀ q ∈ ball (0 : EuclideanSpace ℝ ι) r, ∀ u, ‖fderiv ℝ (fderiv ℝ T) q u u‖ ≤ C * ‖u‖ ^ 2)
    (hρ : IsReflectionCovariant T ρ) {p : EuclideanSpace ℝ ι} (hp : p ∈ ball 0 r) :
    ‖T p‖ ≤ C / 2 * ‖p‖ ^ 2 := by
  have hp' : ‖p‖ < r := mem_ball_zero_iff.1 hp
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, 0 + t • p ∈ ball (0 : EuclideanSpace ℝ ι) r := fun t ht ↦ by
    rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg p) ht.2).trans_lt hp'
  have hT' : ContDiffAt ℝ 2 T 0 :=
    hT.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self ((norm_nonneg p).trans_lt hp')))
  have hT₀ : T 0 = 0 := h.apply_zero_eq_zero hT'.continuousAt
  have hD : fderiv ℝ T 0 = 0 := hρ.fderiv_eq_zero (hT'.differentiableAt (by norm_num)) hT₀
  have h := norm_image_add_sub_sub_fderiv_le (f := T) (x := 0) (h := p) (C := C * ‖p‖ ^ 2)
    (fun t ht ↦ hT.contDiffAt (isOpen_ball.mem_nhds (hseg t ht)))
    (fun t ht ↦ hC _ (hseg t ht) p)
  rw [zero_add, hT₀, hD, sub_zero, zero_apply, sub_zero] at h
  linarith

end Covariance

/-- **`lem:second-order-vanishing`(a)** of the Balaban supplement: let `T(p)` be operators on
`ℂ^ι ⊗ W` with `T(p)v(p) = 0` for all `p`, of class `C²` on the ball `|p| < r` about `0` with
`‖D²T(q)[u, u]‖ ≤ C|u|²` there, and covariant under the signed permutations `R`,
`T(Rp) = ρ(R, p) T(p) ρ(R, p)⁻¹`, with `ρ(R, ·)` unitary and differentiable and `ρ(R, 0)` the
signed permutation matrix of `R`.  Then `‖T(p)‖ ≤ (C / 2)|p|²` on that ball.

The unitary operators `ρ(R, p)` are linear isometry equivalences of `ℂ^ι ⊗ W`; for the
supplement, `ι = Fin 4`, `W = 𝔤^c` and `T(p)` is a `4 × 4` matrix tensored with the identity of
`𝔤^c`.  For a symbol whose `ρ` is given only near `0`, or only for the reflections, see the general
form `AnnihilatesPureGaugeNearZero.norm_le_of_isReflectionCovariant`. -/
theorem AnnihilatesPureGauge.norm_le_of_isSignedPermCovariant {r C : ℝ}
    {ρ : SignedPerm ι → EuclideanSpace ℝ ι →
      PiLp 2 (fun _ : ι ↦ W) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ι ↦ W)}
    (h : AnnihilatesPureGauge T) (hT : ContDiffOn ℝ 2 T (ball 0 r))
    (hC : ∀ q ∈ ball (0 : EuclideanSpace ℝ ι) r, ∀ u, ‖fderiv ℝ (fderiv ℝ T) q u u‖ ≤ C * ‖u‖ ^ 2)
    (hρ : IsSignedPermCovariant T ρ) {p : EuclideanSpace ℝ ι} (hp : p ∈ ball 0 r) :
    ‖T p‖ ≤ C / 2 * ‖p‖ ^ 2 := by
  classical
  exact h.nearZero.norm_le_of_isReflectionCovariant hT hC hρ.isReflectionCovariant hp

end CoreLean.WilsonLoop
