module

public import CoreLean.WilsonLoop.Core.FeynmanGaugeAffinePart
public import CoreLean.WilsonLoop.Core.InfraredLemma
public import CoreLean.WilsonLoop.Core.UniformInfiniteVolumeIntegrand
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.Curl

/-!
# The bare polarisation from the bubbles of the Feynman gauge

Supplement `S-prop:bare-polarisation`, Step 5: `Ψ̃_0(ξ) = c ln(1/|ξ|²) · 1 + R_0(ξ)` with `R_0`
bounded on `[-π, π]^4 \ 0`, from

* the infrared lemma `S-lem:infrared`: a lattice bubble
  `I(ξ) = ∫_{[-π, π]^4} N(ℓ, ξ) / (s(ℓ) s(ℓ + ξ)) d⁴ℓ/(2π)⁴` is `I(0) + Σ(ξ) ln(1/|ξ|) + O(|ξ|²)`,
  with the coefficient `Σ = BubbleNumerator.logCoefficient` of the quadratic part `N₂` of its
  numerator (`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`,
  `Core/InfraredLemma.lean`);
* the reduction of `Ψ_0` to the two bubbles of the Feynman gauge functional `B_F`, whose
  numerators are the fibre traces of the lattice vertex symbols (`S-prop:bare-polarisation`,
  Step 3; `S-lem:angular-coefficient`, step "Expansion"; `S-eq:bubble`; the vanishing of the
  affine part of `Ψ_F`): `Ψ_0(ξ) = 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`
  (`bareSymbol_sub_feynmanBubbles_isBigO`, from `Ψ_0 = Ψ_F + ∫ I(ℓ, ξ)` and the two sorried steps
  of `Core/FeynmanGaugePolarisation.lean`, Step 3 and the expansion of `Ψ_F`), with the quadratic
  parts
  `4 · conv + mag` and `conv` of the two numerators (`S-lem:angular-coefficient`, step "Traces";
  `S-lem:naive-continuum`; proved in `Core/FeynmanVertexSymbols.lean`, with the numerators of
  `Core/VertexNumerator.lean`);
* the coefficient of the logarithm, `S-lem:angular-coefficient`, steps "Angular averages" and
  "Sum" (`log_smul_killingConstant_smul_feynmanLogCoefficient`, proved in
  `Core/AngularCoefficient.lean`).

Together, `Ψ_0(ξ) = c ln(1/|ξ|²) (|ξ|² δ - ξξᵀ) + O(|ξ|²)` near `0`
(`bareSymbol_sub_log_smul_transverseForm_isBigO`); `½ d̂ᴴ d̂ = |ξ|² δ - ξξᵀ + O(|ξ|³)`
(`norm_curlGram_sub_transverseForm_le`) and `|ln |ξ|| |ξ| ≤ 1` give
`Ψ_0 - c ln(1/|ξ|²) · ½ d̂ᴴ d̂ = O(|ξ|²)`; away from `0`, `Ψ_0` is bounded
(`exists_norm_bareSymbol_le`, from `S-lem:infinite-volume`); and the factor through the curl
divides by `|v(ξ)|² ≥ (4/π²) |ξ|²` (`Matrix.l2_opNorm_curlFactor_sub_smul_one_le`).

## Main statements

* `bareSymbol_sub_feynmanBubbles_isBigO`: `Ψ_0` is the combination of the two bubbles of `B_F`
  up to `O(|ξ|²)`, from Step 3 and the expansion of `Ψ_F` (both sorried, in
  `Core/FeynmanGaugePolarisation.lean`).  Given the infrared lemma it is equivalent to
  `bareSymbol_sub_log_smul_transverseForm_isBigO`.
* `exists_bareSymbol_sub_feynmanBubbles_isBigO`: the same with numerators of the infrared lemma
  with the quadratic parts of the step "Traces", the form in which the infrared lemma applies.
* `bareSymbol_sub_log_smul_transverseForm_isBigO`:
  `Ψ_0(ξ) = c ln(1/|ξ|²) (|ξ|² δ - ξξᵀ) + O(|ξ|²)` near `0`.
* `exists_norm_bareSymbol_le`: `Ψ_0` is bounded on compact sets of momenta `ξ ≢ 0`.
* `isBarePolarisationSymbol_bareCurlSymbol`: `S-prop:bare-polarisation`,
  `S-eq:bare-polarisation`.

## Implementation notes

* **The numerators.**  The operators of `B_F` and the one-loop integrand of the bare functional
  through the Feynman gauge determinant are formalised in `Core/BareFeynmanGaugeIntegrand.lean`
  (`bareFeynmanGaugeIntegrand`, with the explicit symbol `bareFeynmanGaugeIntegrandSymbol`), and
  split into the integrands of `B_F` and of the factor `1 + S_D 𝒲` in
  `Core/FeynmanGaugePolarisation.lean`; the vertex symbols `v¹` of
  `S-eq:vertex-symbols` and the numerators of the bubbles, their fibre traces (`S-eq:bubble`), in
  `Core/FeynmanVertexSymbols.lean` and `Core/VertexNumerator.lean`.  The vertex symbols are not
  yet identified with the derivatives of the operators of `bareFeynmanGaugeIntegrand`; that
  identification is part of the sorried `feynmanGaugeSymbol_sub_feynmanBubbles_isBigO`.  A
  numerator `N` of the polarisation is matrix-valued: the second order in a mode `b̂(ξ)` is
  `Σ_μν N_μν B_μν`, with
  `B_μν = ⟨b̄_μ, b_ν⟩`; the continuum numerators of `Core/AngularCoefficient.lean`, which are
  bilinear in `B`, become matrix-valued at the bilinear map `Matrix.realOuterBilin`, whose
  contraction with `B` is `B` itself.  The factor `κ = Tr(ad X ad Y)/⟨X, Y⟩` of the Lie algebra
  trace is taken out of the numerators, as in the step "Traces".
* **Factors of `2`.**  The polarisation is twice the part of second order:
  `Ψ_0 ≈ 2κ (¼ I_v - ½ I_gh)`, and its logarithmic part is
  `2κ (¼ Σ_v - ½ Σ_gh) ln(1/|ξ|) = c ln(1/|ξ|²) (|ξ|² δ - ξξᵀ)`, the form of Step 5.
* **Phases.**  `bareSymbol` is in base phases (`Core/BarePolarisation.lean`), the bubbles of the
  source in midpoint phases; the conjugation by `diag(e^{iξ_μ/2}) = 1 + O(|ξ|)` changes a symbol
  `O(|ξ|² ln(1/|ξ|))` by `O(|ξ|³ ln(1/|ξ|)) = O(|ξ|²)`, so the reduction holds in either.
* **The lattice Laplacian.**  `s(ℓ) = Σ_μ 4 sin²(ℓ_μ/2) = Σ_μ |e^{iℓ_μ} - 1|²` is upstream's
  `MomentumSymbols.Del0`, and the integral `∫ d⁴ℓ/(2π)⁴` over `[-π, π]^4` is
  `infiniteVolumeIntegral`, the limit of the momentum sums of the tori (`S-lem:infinite-volume`),
  as the source writes it.

## References

* Supplement `S-prop:bare-polarisation` (Steps 3 and 5, `S-eq:bare-polarisation`),
  `S-lem:infrared` (`S-eq:bubble-integral`, `S-eq:infrared-expansion`),
  `S-lem:angular-coefficient` (`S-eq:angular-coefficient`), `S-lem:naive-continuum`,
  `S-eq:feynman-functional`, `S-eq:bubble`.
-/

@[expose] public section

open Filter Set Asymptotics Matrix CoreLean.MomentumSymbols
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The Gram form of the curl near `0` -/

section CurlGram

/-- **The Gram form of the curl is the transverse form up to `O(|ξ|³)`** (Supplement
`S-prop:bare-polarisation`, Step 5:
`d̂^* d̂(ξ) = |v̌|² δ - v̄̌ v̌ᵀ = |ξ|² δ - ξξ + O(|ξ|⁴)`, here in base phases):
`‖½ d̂ᴴ d̂ - (|ξ|² δ - ξξᵀ)‖ ≤ 20 |ξ|³` for `d̂ = curlMatrix v`,
`v = d1sym ξ = (e^{iξ_μ} - 1)_μ`, from `|v_μ| ≤ |ξ_μ|` and `|v_μ - iξ_μ| ≤ ξ_μ²/2`. -/
theorem norm_curlGram_sub_transverseForm_le (ξ : EuclideanSpace ℝ (Fin 4)) :
    ‖(2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ.ofLp))ᴴ * curlMatrix (d1sym ξ.ofLp)) -
      transverseForm (realOuterBilin (Fin 4)) ξ ξ‖ ≤ 20 * ‖ξ‖ ^ 3 := by
  set v := d1sym ξ.ofLp
  set y : Fin 4 → ℂ := fun μ ↦ Complex.I * ξ μ
  have hξ (μ : Fin 4) : ‖ξ μ‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ μ
  have hv (μ : Fin 4) : ‖v μ‖ ≤ ‖ξ‖ := Real.norm_exp_I_mul_ofReal_sub_one_le.trans (hξ μ)
  have hy (μ : Fin 4) : ‖y μ‖ ≤ ‖ξ‖ := by simpa [y] using hξ μ
  have hw (μ : Fin 4) : ‖v μ - y μ‖ ≤ ‖ξ‖ ^ 2 / 2 := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_sub_le _).trans ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) (hξ μ) 2
    rw [Real.norm_eq_abs, sq_abs] at h
    linarith
  -- `v_a v̄_b - y_a ȳ_b = (v_a - y_a) v̄_b + y_a (v_b - y_b)‾`
  have key (a b : Fin 4) : ‖v a * star (v b) - y a * star (y b)‖ ≤ ‖ξ‖ ^ 3 := by
    rw [show v a * star (v b) - y a * star (y b) =
      (v a - y a) * star (v b) + y a * star (v b - y b) by rw [star_sub]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star, norm_star]
    calc ‖v a - y a‖ * ‖v b‖ + ‖y a‖ * ‖v b - y b‖
        ≤ ‖ξ‖ ^ 2 / 2 * ‖ξ‖ + ‖ξ‖ * (‖ξ‖ ^ 2 / 2) := by gcongr <;> simp_all
      _ = ‖ξ‖ ^ 3 := by ring
  have hyy (a b : Fin 4) : y a * star (y b) = ((ξ a * ξ b : ℝ) : ℂ) := by
    simp only [y, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  refine (l2_opNorm_le_of_apply_eq_ite_sum_sub
    (X := fun _ μ ↦ star (v μ) * v μ - star (y μ) * y μ)
    (Y := fun a b ↦ v a * star (v b) - y a * star (y b)) (fun a b ↦ ?_)
    (fun _ μ ↦ by simpa only [mul_comm (star _)] using key μ μ) key).trans_eq (by norm_num)
  have hn : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ∑ μ, star (y μ) * y μ := by
    simp only [mul_comm (star _), hyy, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    push_cast
    simp [sq]
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_curlMatrix_mul_curlMatrix_apply,
    transverseForm_realOuterBilin_apply_self, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, realOuterBilin_apply, vecMulVec_apply, Function.comp_apply,
    Function.comp_apply, ← Complex.ofReal_mul, ← hyy]
  split_ifs with h
  · subst h
    rw [Finset.sum_sub_distrib, ← hn, ← Finset.mul_sum, smul_eq_mul, Complex.real_smul, mul_one]
    ring
  · simp only [smul_zero, zero_sub, smul_eq_mul]
    ring

end CurlGram

/-! ### The reduction to the bubbles of the Feynman gauge -/

section Bare

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]

open BubbleNumerator GaugeGroup

/-- **The bare polarisation is the combination of the bubbles of the Feynman gauge, up to
`O(|ξ|²)`** (Supplement `S-prop:bare-polarisation`, Steps 1–3: `Ψ_0 - Ψ_F = O(|ξ|²)`;
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`: the part of second
order of `B_F` is `¼ Tr(G V¹_v G V¹_v) - ½ Tr(G V¹_gh G V¹_gh)` up to terms with one propagator,
which are smooth (`S-lem:infrared`, last assertion); `S-eq:bubble`: each trace is `κ` times the
lattice bubble of the fibre trace of the vertex symbols `v¹` of `S-eq:vertex-symbols`; the remark
after `S-lem:angular-coefficient`: the affine part of `Ψ_F` vanishes): at the momenta of the tori,
`Ψ_0(ξ) = 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)` as `ξ → 0`, with the bubbles
`I_v`, `I_gh` of the numerators `vectorBubbleNumerator` and `ghostBubbleNumerator`, the fibre
traces of the lattice vertex symbols `vectorVertexSymbol` and `ghostVertexSymbol`
(`Core/FeynmanVertexSymbols.lean`).

The factor `2` is that of the polarisation, twice the part of second order; the constant terms
`I(0)` and the one-propagator terms make up the affine part of `Ψ_F`, which vanishes.  `Ψ_0` is in
base phases, the bubbles in the midpoint phases of the source, which changes `Ψ_0` by `O(|ξ|²)`
(module docstring).

By the infrared lemma
(`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`), `I(ξ) - I(0)`
depends on the numerator only through its quadratic part, up to `O(|ξ|²)`; so this statement is
equivalent to the logarithmic asymptotics `bareSymbol_sub_log_smul_transverseForm_isBigO`.

The proof reads `Ψ_0` through the integrand of the Feynman gauge determinant: off `0`, at the
momenta of the tori near `0`, `Ψ_0 = Ψ_F + ∫ I(ℓ, ξ) d⁴ℓ/(2π)⁴` with the polarisation `Ψ_F` of
`B_F` and the integrand of the factor `½ log det(1 + S_D 𝒲)`
(`bareSymbol_eq_feynmanGaugeSymbol_add`, Step 2); then Step 3,
`isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol`, and the expansion of `Ψ_F`,
`feynmanGaugeSymbol_sub_feynmanBubbles_isBigO`, both resting on sorried steps
(`Core/FeynmanGaugePolarisation.lean`, `Core/FeynmanGaugeAffinePart.lean`); at `0` both sides
vanish (`bareSymbol_zero`).

**The vertex symbols.**  The source does not write the lattice vertices out: `vectorVertexSymbol`
and `ghostVertexSymbol` are our evaluation of `S-eq:vertex-symbols` on the source's operators,
confirmed independently in review from the source's conventions (the plaquette through
Baker–Campbell–Hausdorff, `Ď`, the gauge action).  The statement depends on them only through
their linear parts, the continuum vertices of the source: by the infrared lemma, a change of a
numerator that keeps its quadratic part changes `I(ξ) - I(0)` by `O(|ξ|²)` only, so an equivalent
convention for the charts gives the same statement.

The statement rests on the two sorried steps above: the identification of the vertices of the Lean
operators at `U = 1` with the vertex symbols, the vanishing of the affine part of `Ψ_F`, and the
bounds of Step 3 are not formalised. -/
theorem bareSymbol_sub_feynmanBubbles_isBigO [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ bareSymbol G ξ.ofLp -
      (2 * killingConstant G.lieInput_of_compactSpace) •
        ((4 : ℝ)⁻¹ •
            (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0) -
          (2 : ℝ)⁻¹ •
            (latticeBubble ghostBubbleNumerator ξ - latticeBubble ghostBubbleNumerator 0)))
      =O[𝓝[{ξ | (torusSides {ξ}).NeBot}] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  set S := {ξ : EuclideanSpace ℝ (Fin 4) | (torusSides {ξ}).NeBot}
  -- off `0`, near `0`: `Ψ_0 = Ψ_F + ∫ I(ℓ, ξ)` (Step 2), with Step 3 and the expansion of `Ψ_F`
  have h₁ := ((feynmanGaugeSymbol_sub_feynmanBubbles_isBigO G hsimple).add
    (isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol G)).mono
    (nhdsWithin_mono 0 (sdiff_subset_compl S {0}))
  refine ((h₁.congr' ?_ EventuallyEq.rfl).sup
    ((isBigO_pure (x := (0 : EuclideanSpace ℝ (Fin 4)))).2 fun _ ↦ ?_)).mono ?_
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) Real.pi_pos)]
      with ξ hξ hξπ
    have hπ (μ : Fin 4) : -Real.pi < ξ μ ∧ ξ μ ≤ Real.pi := by
      have h := (PiLp.norm_apply_le ξ μ).trans_lt (mem_ball_zero_iff.1 hξπ)
      rw [Real.norm_eq_abs] at h
      exact ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩
    rw [bareSymbol_eq_feynmanGaugeSymbol_add G hξ.1 hπ hξ.2]
    abel
  · -- at `0` both sides vanish
    simp
  · calc 𝓝[S] 0 ≤ 𝓝[(S \ {0}) ∪ {0}] 0 := nhdsWithin_mono 0 (subset_sdiff_union S {0})
      _ = _ := by rw [nhdsWithin_union, nhdsWithin_singleton]

/-- **The bare polarisation is a combination of two lattice bubbles with the quadratic parts of the
Feynman gauge** (Supplement `S-prop:bare-polarisation`, Steps 1–3, with
`S-lem:angular-coefficient`, step "Traces"): there are numerators `N_v`, `N_gh` of the infrared
lemma with the quadratic parts `4 · conv + mag` (vector) and `conv` (ghost), at the bilinear map
`realOuterBilin`, such that, at the momenta of the tori,
`Ψ_0(ξ) = 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)` as `ξ → 0`: the numerators
of the source, `vectorBubbleNumerator` and `ghostBubbleNumerator`
(`isLatticeBubbleNumerator_vectorBubbleNumerator`,
`isLatticeBubbleNumerator_ghostBubbleNumerator`, `bareSymbol_sub_feynmanBubbles_isBigO`).  This
is the form in which the infrared lemma applies. -/
theorem exists_bareSymbol_sub_feynmanBubbles_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∃ Nv Ngh : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsLatticeBubbleNumerator Nv
          ((4 : ℝ) • convective (realOuterBilin (Fin 4)) + magnetic (realOuterBilin (Fin 4))) ∧
        IsLatticeBubbleNumerator Ngh (convective (realOuterBilin (Fin 4))) ∧
        (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ bareSymbol G ξ.ofLp -
          (2 * killingConstant G.lieInput_of_compactSpace) •
            ((4 : ℝ)⁻¹ • (latticeBubble Nv ξ - latticeBubble Nv 0) -
              (2 : ℝ)⁻¹ • (latticeBubble Ngh ξ - latticeBubble Ngh 0)))
          =O[𝓝[{ξ | (torusSides {ξ}).NeBot}] 0] fun ξ ↦ ‖ξ‖ ^ 2 :=
  ⟨vectorBubbleNumerator, ghostBubbleNumerator,
    by simpa using isLatticeBubbleNumerator_vectorBubbleNumerator (ι := Fin 4),
    isLatticeBubbleNumerator_ghostBubbleNumerator, bareSymbol_sub_feynmanBubbles_isBigO G hsimple⟩

/-- **The bare symbol is bounded on compact sets of momenta `ξ ≢ 0`** (Supplement
`S-prop:bare-polarisation`, Step 5: "Away from `0`, `Ψ_0` is continuous and bounded"; from
`S-lem:infinite-volume`): at the momenta of the tori in a compact set `L` of momenta `ξ ≢ 0`,
`‖Ψ_0(ξ)‖ ≤ C`.  At the momentum of a label `q₀ ≠ 0` the bare symbol is the integral of the
integrand `bareFeynmanGaugeIntegrandSymbol` (`bareSymbol_momentum_eq_infiniteVolumeIntegral`),
bounded by `norm_infiniteVolumeIntegral_le`; at the other momenta of the tori it is `0`
(`bareSymbol_eq_zero_of_forall_momentum_ne`). -/
theorem exists_norm_bareSymbol_le {L : Set (EuclideanSpace ℝ (Fin 4))} (hL : IsCompact L)
    (hL₀ : ∀ p ∈ L, 0 < momentumDist p) :
    ∃ C, ∀ ξ ∈ L, (torusSides {ξ}).NeBot → ‖bareSymbol G ξ.ofLp‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol
    G.lieInput_of_compactSpace).exists_norm_le L hL hL₀
  have hs : (3 : ℝ) < Fintype.card (Fin 4) := by norm_num
  refine ⟨max (C * ({-1, 0, 1} : Finset ℤ).card * (((2 * Real.pi) ^ Fintype.card (Fin 4))⁻¹ *
    ∫ q in EuclideanSpace.cube (Fin 4) Real.pi, ‖q‖ ^ (-3 : ℝ))) 0, fun ξ hξ hne ↦ ?_⟩
  by_cases hq : ∃ (K₀ : ℕ+) (q₀ : Site K₀), q₀ ≠ 0 ∧ momentum q₀ = ξ.ofLp
  · -- at the momentum of a label, the bare symbol is the integral of the integrand
    obtain ⟨K₀, q₀, hq₀, hξq⟩ := hq
    have hξ' : ξ = torusMomentum q₀ := by rw [← toLp_momentum, hξq]
    rw [← hξq, bareSymbol_momentum_eq_infiniteVolumeIntegral G hq₀]
    exact (norm_infiniteVolumeIntegral_le hs (hC _ (hξ' ▸ hξ))).trans (le_max_left _ _)
  · -- at the other momenta of the tori, the bare symbol vanishes
    simp only [not_exists, not_and] at hq
    rw [bareSymbol_eq_zero_of_forall_momentum_ne G hne hq, norm_zero]
    exact le_max_right _ _

/-- **The logarithmic part of the bare polarisation** (Supplement `S-prop:bare-polarisation`,
Step 5: "By Lemma `S-lem:angular-coefficient`, the vanishing of the affine part, and Lemma
`S-lem:infrared`, `Ψ_F(ξ) = c ln(1/|ξ|²)(|ξ|² δ - ξξ) + O(|ξ|²)` near `0`", with Step 3): at the
momenta of the tori, `Ψ_0(ξ) = c ln(1/|ξ|²) (|ξ|² δ - ξξᵀ) + O(|ξ|²)` as `ξ → 0`.  From the
reduction to the bubbles (`exists_bareSymbol_sub_feynmanBubbles_isBigO`), the infrared lemma for
each bubble, and the coefficient of the logarithm
(`log_smul_killingConstant_smul_feynmanLogCoefficient`):
`2κ (¼ Σ_v - ½ Σ_gh) ln(1/|ξ|) = c ln(1/|ξ|²) (|ξ|² δ - ξξᵀ)`. -/
theorem bareSymbol_sub_log_smul_transverseForm_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ bareSymbol G ξ.ofLp -
      (G.oneLoopCoefficient * Real.log (1 / ‖ξ‖ ^ 2)) • transverseForm (realOuterBilin (Fin 4)) ξ ξ)
      =O[𝓝[{ξ | (torusSides {ξ}).NeBot}] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  obtain ⟨Nv, Ngh, hv, hgh, h⟩ := exists_bareSymbol_sub_feynmanBubbles_isBigO G hsimple
  set S := {ξ : EuclideanSpace ℝ (Fin 4) | (torusSides {ξ}).NeBot}
  have hv' := hv.isBigO_latticeBubble_sub_log_smul_logCoefficient.mono
    (nhdsWithin_le_nhds (s := S))
  have hgh' := hgh.isBigO_latticeBubble_sub_log_smul_logCoefficient.mono
    (nhdsWithin_le_nhds (s := S))
  refine (h.add ((hv'.const_smul_left (2 * killingConstant G.lieInput_of_compactSpace * 4⁻¹)).sub
    (hgh'.const_smul_left (2 * killingConstant G.lieInput_of_compactSpace * 2⁻¹)))).congr_left
    fun ξ ↦ ?_
  have hF := log_smul_killingConstant_smul_feynmanLogCoefficient G G.lieInput_of_compactSpace
    finrank_euclideanSpace_fin (realOuterBilin (Fin 4)) ξ
  rw [feynmanLogCoefficient] at hF
  rw [show (G.oneLoopCoefficient * Real.log (1 / ‖ξ‖ ^ 2)) •
      transverseForm (realOuterBilin (Fin 4)) ξ ξ =
      (2 : ℝ) • ((G.oneLoopCoefficient * Real.log (1 / ‖ξ‖ ^ 2)) •
        ((2 : ℝ)⁻¹ • transverseForm (realOuterBilin (Fin 4)) ξ ξ)) by
      rw [smul_smul, smul_smul]; congr 1; ring, ← hF, Pi.smul_apply, Pi.smul_apply]
  module

/-- **`Ψ_0 - c ln(1/|ξ|²) · ½ d̂ᴴ d̂ = O(|ξ|²)`** (Supplement `S-prop:bare-polarisation`, Step 5:
"`d̂^* R_0 d̂ = Ψ_0 - c ln(1/|ξ|²) d̂^* d̂ = O(|ξ|²)`"): at the momenta of the tori, as `ξ → 0`,
from `bareSymbol_sub_log_smul_transverseForm_isBigO`, `½ d̂ᴴ d̂ = |ξ|² δ - ξξᵀ + O(|ξ|³)`
(`norm_curlGram_sub_transverseForm_le`) and `ln |ξ| = O(|ξ|⁻¹)`
(`Real.isBigO_log_norm_smul_nhds_zero`). -/
theorem bareSymbol_sub_log_smul_curlGram_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ bareSymbol G ξ.ofLp -
      ((G.oneLoopCoefficient * Real.log (1 / ‖ξ‖ ^ 2) : ℝ) : ℂ) •
        ((2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ.ofLp))ᴴ * curlMatrix (d1sym ξ.ofLp))))
      =O[𝓝[{ξ | (torusSides {ξ}).NeBot}] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  set c := G.oneLoopCoefficient
  -- the logarithm times the difference of the Gram and transverse forms is `O(|ξ|²)`
  have hB : (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ ((c * Real.log (1 / ‖ξ‖ ^ 2) : ℝ) : ℂ) •
      ((2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ.ofLp))ᴴ * curlMatrix (d1sym ξ.ofLp)) -
        transverseForm (realOuterBilin (Fin 4)) ξ ξ)) =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
    refine (Real.isBigO_log_norm_smul_nhds_zero (k := 2)
      ((IsBigO.of_bound 20 (.of_forall fun ξ ↦ (norm_curlGram_sub_transverseForm_le ξ).trans_eq
        (by rw [norm_pow, norm_norm]))).const_smul_left (-2 * c : ℂ))).congr_left fun ξ ↦ ?_
    rw [Pi.smul_apply, ← Complex.coe_smul, smul_smul, one_div, Real.log_inv, Real.log_pow]
    congr 1
    push_cast
    ring
  refine ((bareSymbol_sub_log_smul_transverseForm_isBigO G hsimple).sub
    (hB.mono nhdsWithin_le_nhds)).congr_left fun ξ ↦ ?_
  have e : ((c * Real.log (1 / ‖ξ‖ ^ 2) : ℝ) : ℂ) • transverseForm (realOuterBilin (Fin 4)) ξ ξ =
      (c * Real.log (1 / ‖ξ‖ ^ 2)) • transverseForm (realOuterBilin (Fin 4)) ξ ξ :=
    Complex.coe_smul _ _
  rw [smul_sub, e]
  abel

/-- **Dividing by the curl** (Supplement `S-prop:bare-polarisation`, Step 5: "On the `1`-forms
orthogonal to `v̌`, `d̂^* d̂ = |v̌|²`"): at a momentum `ξ ≠ 0` of a torus in `[-π, π]^4`,
`‖Ψ̃_0(ξ) - a‖ · s(ξ) ≤ 20 ‖Ψ_0(ξ) - a · ½ d̂ᴴ d̂‖` for every `a`, with `s(ξ) = |v(ξ)|² = Δ₀(ξ)`
(`Matrix.l2_opNorm_curlFactor_sub_smul_one_le`). -/
theorem norm_bareCurlSymbol_sub_smul_one_mul_Del0_le {ξ : Fin 4 → ℝ}
    (hξ : (torusSides {WithLp.toLp 2 ξ}).NeBot) (hξπ : ∀ μ, |ξ μ| ≤ Real.pi) (hξ0 : ξ ≠ 0) :
    ‖bareCurlSymbol G ξ -
        ((G.oneLoopCoefficient * Real.log (1 / ∑ μ, ξ μ ^ 2) : ℝ) : ℂ) • 1‖ * Del0 ξ ≤
      20 * ‖bareSymbol G ξ - ((G.oneLoopCoefficient * Real.log (1 / ∑ μ, ξ μ ^ 2) : ℝ) : ℂ) •
        ((2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ))ᴴ * curlMatrix (d1sym ξ)))‖ := by
  simp only [bareCurlSymbol, hξ, ite_true]
  refine (l2_opNorm_curlFactor_sub_smul_one_le (bareSymbol G ξ) _
    (star_d1sym_dotProduct_d1sym_ne_zero hξπ hξ0)).trans_eq ?_
  rw [Fintype.card_fin]
  norm_num

/-- **The bare polarisation** (Supplement `S-prop:bare-polarisation`, `S-eq:bare-polarisation`):
`Ψ̃_0(ξ) = c ln(1/|ξ|²) · 1 + R_0(ξ)` with `R_0` bounded on `[-π, π]^4 \ 0`, `c` the one-loop
coefficient of `G`.  Step 5 of the source: near `0`,
`Ψ_0 - c ln(1/|ξ|²) · ½ d̂ᴴ d̂ = O(|ξ|²)` (`bareSymbol_sub_log_smul_curlGram_isBigO`, from the
sorried `bareSymbol_sub_feynmanBubbles_isBigO`); away from `0`,
`Ψ_0` and the logarithm are bounded (`exists_norm_bareSymbol_le`); and the factor through the
curl divides by `|v(ξ)|² ≥ (4/π²) |ξ|²` (`norm_bareCurlSymbol_sub_smul_one_mul_Del0_le`,
`Del0_bounds`).  At the momenta `ξ ∉ ⋃_K (2π/K)ℤ⁴`, `R_0 = 0` by definition. -/
theorem isBarePolarisationSymbol_bareCurlSymbol [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    IsBarePolarisationSymbol G.oneLoopCoefficient (bareCurlSymbol G) := by
  -- near `0`: `‖Ψ_0 - a · ½ d̂ᴴ d̂‖ ≤ C₁ |ξ|²` for `|ξ| < δ`
  obtain ⟨C₁, hC₁, hC₁'⟩ := (bareSymbol_sub_log_smul_curlGram_isBigO G hsimple).exists_pos
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.1 hC₁'.bound
  -- away from `0`: `‖Ψ_0‖ ≤ B` and `|ln(1/|ξ|²)| ≤ A` on `[-π, π]^4 ∩ {|ξ| ≥ δ}`
  set L := EuclideanSpace.cube (Fin 4) Real.pi ∩ {x | δ ≤ ‖x‖}
  have hL : IsCompact L :=
    EuclideanSpace.isCompact_cube.inter_right (isClosed_le continuous_const continuous_norm)
  have hLpos (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ L) : 0 < ‖x‖ := hδ.trans_le hx.2
  obtain ⟨B, hB⟩ := exists_norm_bareSymbol_le G hL fun x hx ↦ by
    rw [momentumDist_of_mem_cube hx.1]
    exact hLpos x hx
  obtain ⟨A, hA⟩ := hL.exists_bound_of_continuousOn (f := fun x ↦ Real.log (1 / ‖x‖ ^ 2))
    (ContinuousOn.log
      (continuousOn_const.div (by fun_prop) fun x hx ↦ (pow_pos (hLpos x hx) 2).ne')
      fun x hx ↦ one_div_ne_zero (pow_pos (hLpos x hx) 2).ne')
  set K₁ := 5 * Real.pi ^ 2 * C₁ with hK₁
  set K₂ := 5 * Real.pi ^ 2 * B / δ ^ 2 + 400 * |G.oneLoopCoefficient| * A with hK₂
  refine ⟨max K₁ K₂, fun ξ hξ0 hξπ ↦ ?_⟩
  set x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ξ
  have hx2 : ∑ μ, ξ μ ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
  have hD := (Del0_bounds hξπ).1
  rw [hx2] at hD
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ hξ0 (congrArg WithLp.ofLp h)
  have hDpos : 0 < Del0 ξ := lt_of_lt_of_le (by positivity) hD
  have hmax : 0 < max K₁ K₂ := lt_max_of_lt_left (by rw [hK₁]; positivity)
  by_cases hne : (torusSides {x}).NeBot
  swap
  · have hne' : ¬(torusSides {WithLp.toLp 2 ξ}).NeBot := hne
    simp only [bareCurlSymbol, hne', ite_false, sub_self, norm_zero]
    exact hmax.le
  refine le_of_mul_le_mul_right
    ((norm_bareCurlSymbol_sub_smul_one_mul_Del0_le G hne hξπ hξ0).trans ?_) hDpos
  rw [hx2]
  by_cases hδx : ‖x‖ < δ
  · -- near `0`
    have hb := hnear ⟨mem_ball_zero_iff.2 hδx, hne⟩
    simp only [Set.mem_ofPred_eq, norm_pow, norm_norm] at hb
    calc 20 * ‖_‖ ≤ 20 * (C₁ * ‖x‖ ^ 2) := by gcongr
      _ = K₁ * (4 / Real.pi ^ 2 * ‖x‖ ^ 2) := by
          rw [hK₁]
          field_simp
          ring
      _ ≤ max K₁ K₂ * Del0 ξ := by
          gcongr
          exact le_max_left _ _
  · -- away from `0`
    have hxL : x ∈ L := ⟨fun μ ↦ hξπ μ, not_lt.1 hδx⟩
    have hΨ := hB x hxL hne
    have hlog := hA x hxL
    have hP : ‖(2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ))ᴴ * curlMatrix (d1sym ξ))‖ ≤ 20 * Del0 ξ := by
      rw [norm_smul, norm_inv, RCLike.norm_ofNat]
      have := l2_opNorm_conjTranspose_curlMatrix_mul_curlMatrix_le (d1sym ξ)
      rw [Fintype.card_fin] at this
      change _ ≤ _ * (2 * Del0 ξ) at this
      norm_num at this
      linarith
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hΨ
    have hδD : 4 / Real.pi ^ 2 * δ ^ 2 ≤ Del0 ξ :=
      le_trans (by gcongr; exact not_lt.1 hδx) hD
    calc 20 * ‖bareSymbol G ξ - ((G.oneLoopCoefficient * Real.log (1 / ‖x‖ ^ 2) : ℝ) : ℂ) •
          ((2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ))ᴴ * curlMatrix (d1sym ξ)))‖
        ≤ 20 * (B + |G.oneLoopCoefficient| * A * (20 * Del0 ξ)) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hΨ ?_))
            (by norm_num)
          rw [Real.norm_eq_abs] at hlog
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)) hP (norm_nonneg _)
            (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hlog))
      _ = 5 * Real.pi ^ 2 * B / δ ^ 2 * (4 / Real.pi ^ 2 * δ ^ 2) +
          400 * |G.oneLoopCoefficient| * A * Del0 ξ := by
          field_simp
          ring
      _ ≤ K₂ * Del0 ξ := by
          rw [hK₂, add_mul]
          gcongr
      _ ≤ max K₁ K₂ * Del0 ξ := by
          gcongr
          exact le_max_right _ _

end Bare

end CoreLean.WilsonLoop
