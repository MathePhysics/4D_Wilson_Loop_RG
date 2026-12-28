module

public import CoreLean.WilsonLoop.Core.AngularCoefficient
public import CoreLean.WilsonLoop.Core.LatticeBubble

/-!
# The infrared lemma: the logarithm of a lattice bubble

Supplement `S-lem:infrared`: for a numerator `N` with quadratic part `N₂`
(`IsLatticeBubbleNumerator`), the lattice bubble
`I(ξ) = ∫_{[-π, π]^4} N(ℓ, ξ) / (s(ℓ) s(ℓ + ξ)) d⁴ℓ/(2π)⁴` is
`I(ξ) = I(0) + Σ(ξ) ln(1/|ξ|) + O(|ξ|²)` as `ξ → 0` (`S-eq:infrared-expansion`), with the
coefficient `Σ(ξ) = (2π)⁻⁴ ∫_{S³} f₂(ω, ξ) dσ(ω)` (`BubbleNumerator.logCoefficient`) of the part
`f₂` of second order in `ξ` of the homogeneous integrand `f = N₂ / (|ℓ|² |ℓ + ξ|²)`.

The proof follows the source.  By the parity, `I(ξ) - I(0) = ½ ∫ Δ²G d⁴ℓ/(2π)⁴` with the
central second difference `Δ²G(ℓ) = G(ℓ, ξ) + G(ℓ, -ξ) - 2 G(ℓ, 0)` of the integrand `G`; the
Brillouin zone is cut, for `0 < |ξ| ≤ π/16`, into three regions:

* the outer region `|ℓ| ≥ π/2`, where `G ∈ DC(0)` and `|Δ²G| ≤ C |ξ|²`;
* the inner ball `|ℓ| ≤ 2|ξ|`, where `|G(ℓ, η)| ≤ C (|ℓ|⁻² + |ℓ + η|⁻²)`;
* the annulus `2|ξ| < |ℓ| < π/2`, where `G = f + F_r` (`S-eq:annulus-split`) with
  `F_r ∈ DC(-1)`, `|Δ²f - 2f₂| ≤ C |ξ|⁴ |ℓ|⁻⁶` (`S-eq:second-difference-identity`) and
  `∫ f₂ = ln(π/(4|ξ|)) ∫_{S³} f₂(ω, ξ) dσ(ω)`.

## Main definitions

* `CoreLean.WilsonLoop.latticeBubbleRemainder N N₂ ℓ ξ`: the remainder `F_r` of
  `S-eq:annulus-split`.

## Main statements

* `latticeBubbleIntegrand_eq_integrand_add_latticeBubbleRemainder`: `S-eq:annulus-split`,
  `G = f + F_r`.
* `IsLatticeBubbleNumerator.secondDiffClass_latticeBubbleRemainder`: `F_r ∈ DC(-1)` on the inner
  region `{0 < |ℓ| ≤ π/2, |ξ| ≤ |ℓ|/2}`.
* `IsLatticeBubbleNumerator.latticeBubble_sub_latticeBubble_zero`:
  `I(ξ) - I(0) = ½ ∫ Δ²G d⁴ℓ/(2π)⁴`.
* `IsLatticeBubbleNumerator.exists_norm_setIntegral_outer_le`,
  `IsLatticeBubbleNumerator.exists_norm_setIntegral_closedBall_le`,
  `IsLatticeBubbleNumerator.exists_norm_setIntegral_annulus_sub_le`: the three regions.
* `IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient`:
  `S-lem:infrared`, `S-eq:infrared-expansion`.

## Implementation notes

The source works entrywise with a matrix-valued `N`; here `N` takes values in any real Banach
space.  The last assertion of the source, that a bubble with one propagator is `C^∞` in `ξ`, is
not stated here.

## References

* Supplement `S-lem:infrared` and its proof: `S-eq:bubble-integral`, `S-eq:infrared-expansion`,
  `S-eq:annulus-split`, `S-eq:f-two`, `S-eq:second-difference-identity`.
-/

@[expose] public section

open Filter Set Metric Asymptotics MeasureTheory EuclideanSpace CoreLean.MomentumSymbols
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}
  {N₂ : BubbleNumerator (EuclideanSpace ℝ (Fin 4)) V}

/-! ### The annulus split -/

section Remainder

/-- **The remainder of the annulus split** (Supplement `S-eq:annulus-split`):
`F_r = N_r / (|ℓ|² |ℓ + ξ|²) + N [h_s(ℓ) / |ℓ + ξ|² + h_s(ℓ + ξ) / |ℓ|² + h_s(ℓ) h_s(ℓ + ξ)]`,
with `N_r = N - N₂` and `h_s = 1/s - 1/|·|²` (`invDel0Defect`), so that `G = f + F_r`. -/
def latticeBubbleRemainder (N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V)
    (N₂ : BubbleNumerator (EuclideanSpace ℝ (Fin 4)) V) (ℓ ξ : EuclideanSpace ℝ (Fin 4)) : V :=
  (‖ℓ‖ ^ 2 * ‖ℓ + ξ‖ ^ 2)⁻¹ • (N ℓ ξ - N₂ ℓ ξ) +
    (invDel0Defect ℓ * (‖ℓ + ξ‖ ^ 2)⁻¹ + invDel0Defect (ℓ + ξ) * (‖ℓ‖ ^ 2)⁻¹ +
      invDel0Defect ℓ * invDel0Defect (ℓ + ξ)) • N ℓ ξ

/-- **The annulus split** (Supplement `S-eq:annulus-split`): `G = f + F_r`, because
`1/s = 1/|·|² + h_s`.  It holds at every `(ℓ, ξ)`. -/
theorem latticeBubbleIntegrand_eq_integrand_add_latticeBubbleRemainder
    (N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V)
    (N₂ : BubbleNumerator (EuclideanSpace ℝ (Fin 4)) V) (ℓ ξ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubbleIntegrand N ℓ ξ = N₂.integrand ℓ ξ + latticeBubbleRemainder N N₂ ℓ ξ := by
  rw [latticeBubbleIntegrand, BubbleNumerator.integrand, latticeBubbleRemainder, mul_inv,
    mul_inv, inv_Del0_eq ℓ, inv_Del0_eq (ℓ + ξ)]
  module

/-- **`F_r ∈ DC(-1)`** on the inner region `{0 < |ℓ| ≤ π/2, |ξ| ≤ |ℓ|/2}` (Supplement, proof
of `S-lem:infrared`, the annulus): `N_r ∈ DC(3)` and `1/|ℓ|², 1/|ℓ + ξ|² ∈ DC(-2)`, while
`N ∈ DC(2)` and `h_s(ℓ), h_s(ℓ + ξ) ∈ DC(0)`, and `DC(0) ⊂ DC(-1)` on the bounded region. -/
theorem IsLatticeBubbleNumerator.secondDiffClass_latticeBubbleRemainder
    (hN : IsLatticeBubbleNumerator N N₂) :
    SecondDiffClass (-1)
      {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        0 < ‖p.1‖ ∧ ‖p.1‖ ≤ π / 2 ∧ ‖p.2‖ ≤ ‖p.1‖ / 2}
      (latticeBubbleRemainder N N₂) := by
  set S := {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
    0 < ‖p.1‖ ∧ ‖p.1‖ ≤ π / 2 ∧ ‖p.2‖ ≤ ‖p.1‖ / 2}
  have hS : IsSecondDiffRegion S := isSecondDiffRegion_inner _
  have hR : ∀ ⦃ℓ ξ : EuclideanSpace ℝ (Fin 4)⦄, (ℓ, ξ) ∈ S → ‖ℓ‖ ≤ π / 2 := fun _ _ h ↦ h.2.1
  have hπ : π / 2 ≤ 8 * π / 9 := by linarith [Real.pi_pos]
  -- the factors
  have ha := (secondDiffClassWith_inv_norm_sq (X := EuclideanSpace ℝ (Fin 4)) hS).secondDiffClass
  have hb := (secondDiffClassWith_inv_norm_add_sq hS fun _ h ↦ h.2.2).secondDiffClass
  have hk := secondDiffClass_invDel0Defect_add hπ
  obtain ⟨Ck, hk'⟩ := hk
  have hh : SecondDiffClass 0 S fun ℓ (_ : EuclideanSpace ℝ (Fin 4)) ↦ invDel0Defect ℓ :=
    (secondDiffClassWith_const_step hS (C := Ck) (m := 0) fun ℓ ξ h ↦ by
      simpa using hk'.norm_zero_step_le hS h).secondDiffClass
  -- the first term, in `DC(-2 - 2 + 3)`
  have h₁ := (ha.mul hS hb).smul hS (hN.secondDiffClass_sub (π / 2))
  rw [show (-2 : ℤ) + -2 + 3 = -1 by norm_num] at h₁
  -- the second term, in `DC(0 - 2 + 2)`
  have h₂ := (((hh.mul hS hb).add (hk'.secondDiffClass.mul hS ha)).add
    ((hh.mul hS hk'.secondDiffClass).of_le_of_norm_le hS (by norm_num : (-2 : ℤ) ≤ 0 + 0)
      hR)).smul hS (hN.secondDiffClass (π / 2))
  rw [show (0 : ℤ) + -2 + 2 = 0 by norm_num] at h₂
  refine (h₁.add (h₂.of_le_of_norm_le hS (by norm_num : (-1 : ℤ) ≤ 0) hR)).congr hS
    fun ℓ ξ _ ↦ ?_
  rw [latticeBubbleRemainder, mul_inv]

end Remainder

/-! ### The parity -/

/-- **The parity of the bubble** (Supplement, proof of `S-lem:infrared`): since `I(-ξ) = I(ξ)`,
`I(ξ) - I(0) = ½ ∫ Δ²G d⁴ℓ/(2π)⁴`, with `Δ²G(ℓ) = G(ℓ, ξ) + G(ℓ, -ξ) - 2 G(ℓ, 0)`, for
`|ξ| ≤ π/3` (where the integrands are integrable). -/
theorem IsLatticeBubbleNumerator.latticeBubble_sub_latticeBubble_zero
    (hN : IsLatticeBubbleNumerator N N₂) {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ‖ξ‖ ≤ π / 3) :
    latticeBubble N ξ - latticeBubble N 0 = (2 * (2 * π) ^ 4)⁻¹ •
      ∫ ℓ in cube (Fin 4) π, secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0 := by
  have hp := hN.integrableOn_cube_latticeBubbleIntegrand hξ
  have hm := hN.integrableOn_cube_latticeBubbleIntegrand (η := -ξ) (by rwa [norm_neg])
  have h₀ := hN.integrableOn_cube_latticeBubbleIntegrand (η := 0) (by
    rw [norm_zero]; positivity)
  have hA : ∫ ℓ in cube (Fin 4) π, latticeBubbleIntegrand N ℓ (-ξ) =
      ∫ ℓ in cube (Fin 4) π, latticeBubbleIntegrand N ℓ ξ := by
    have h := (latticeBubble_neg hN.apply_neg_neg ξ).symm
    rw [latticeBubble_eq, latticeBubble_eq] at h
    exact smul_right_injective V (inv_ne_zero (by positivity)) h.symm
  simp only [secondCentralDiff_apply, zero_add, zero_sub, two_nsmul]
  rw [integral_sub (f := fun ℓ ↦ latticeBubbleIntegrand N ℓ ξ + latticeBubbleIntegrand N ℓ (-ξ))
    (g := fun ℓ ↦ latticeBubbleIntegrand N ℓ 0 + latticeBubbleIntegrand N ℓ 0) (hp.add hm)
    (h₀.add h₀), integral_add hp hm, integral_add h₀ h₀, hA,
    latticeBubble_eq, latticeBubble_eq, ← smul_sub,
    show ∀ a b : V, a + a - (b + b) = (2 : ℝ) • (a - b) from fun a b ↦ by module, smul_smul]
  congr 1
  field_simp

/-- **`Δ²G` is integrable on the Brillouin zone** for `|ξ| ≤ π/3`. -/
theorem IsLatticeBubbleNumerator.integrableOn_cube_secondCentralDiff
    (hN : IsLatticeBubbleNumerator N N₂) {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ‖ξ‖ ≤ π / 3) :
    IntegrableOn (fun ℓ ↦ secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0)
      (cube (Fin 4) π) := by
  have h₀ := hN.integrableOn_cube_latticeBubbleIntegrand (η := 0) (by
    rw [norm_zero]; positivity)
  simp only [secondCentralDiff_apply, zero_add, zero_sub, two_nsmul]
  exact ((hN.integrableOn_cube_latticeBubbleIntegrand hξ).add
    (hN.integrableOn_cube_latticeBubbleIntegrand (η := -ξ) (by rwa [norm_neg]))).sub (h₀.add h₀)

/-! ### The three regions -/

/-- **The outer region** (Supplement, proof of `S-lem:infrared`): on `|ℓ| ≥ π/2` in the
Brillouin zone, `s(ℓ)` and `s(ℓ + ξ)` are bounded below for `|ξ| ≤ π/16`, so that `G ∈ DC(0)`
(`SecondDiffClass.of_isCompact`), `|Δ²G| ≤ C |ξ|²`, and the region contributes `O(|ξ|²)`. -/
theorem IsLatticeBubbleNumerator.exists_norm_setIntegral_outer_le
    (hN : IsLatticeBubbleNumerator N N₂) :
    ∃ C, ∀ ξ : EuclideanSpace ℝ (Fin 4), ‖ξ‖ ≤ π / 16 →
      ‖∫ ℓ in cube (Fin 4) π ∩ {ℓ | π / 2 ≤ ‖ℓ‖},
        secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0‖ ≤ C * ‖ξ‖ ^ 2 := by
  have hπ := Real.pi_pos
  set A := cube (Fin 4) π ∩ {ℓ : EuclideanSpace ℝ (Fin 4) | π / 2 ≤ ‖ℓ‖}
  set S := A ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 4)) (π / 16)
  have hA : IsCompact A := isCompact_cube.inter_right (isClosed_le continuous_const continuous_norm)
  have hreg : IsSecondDiffRegion S :=
    ⟨fun _ _ h ↦ ⟨h.1, by simpa using h.2⟩,
      fun _ _ h ↦ ⟨h.1, by simp only [mem_closedBall, dist_self]; positivity⟩,
      fun _ _ h ↦ (by positivity : (0 : ℝ) < π / 2).trans_le h.1.2⟩
  -- `s(ℓ) s(ℓ + ξ) ≠ 0` on the region, so that `G` is `C²` near it
  have hne : ∀ x ∈ S, Del0 x.1.ofLp * Del0 (x.1 + x.2).ofLp ≠ 0 := by
    rintro ⟨ℓ, ξ⟩ ⟨⟨hℓ, hℓ'⟩, hξ⟩
    have hℓ' : π / 2 ≤ ‖ℓ‖ := hℓ'
    have hξ' : ‖ξ‖ ≤ π / 16 := mem_closedBall_zero_iff.1 hξ
    have hp : π / 2 - π / 16 ≤ ‖ℓ + ξ‖ := by
      have := norm_sub_le (ℓ + ξ) ξ
      rw [add_sub_cancel_right] at this
      linarith
    have h₁ : ℓ ∈ cube (Fin 4) (4 * π / 3) := fun μ ↦ (hℓ μ).trans (by linarith)
    have h₂ : ℓ + ξ ∈ cube (Fin 4) (4 * π / 3) := fun μ ↦ by
      have : |ξ μ| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ μ
      rw [PiLp.add_apply]
      exact (abs_add_le _ _).trans (by linarith [hℓ μ])
    have h₃ : 0 < ‖ℓ‖ ^ 2 / π ^ 2 := by
      have : 0 < ‖ℓ‖ := by linarith
      positivity
    have h₄ : 0 < ‖ℓ + ξ‖ ^ 2 / π ^ 2 := by
      have : 0 < ‖ℓ + ξ‖ := by linarith
      positivity
    exact mul_ne_zero (h₃.trans_le (norm_sq_div_pi_sq_le_Del0_ofLp h₁)).ne'
      (h₄.trans_le (norm_sq_div_pi_sq_le_Del0_ofLp h₂)).ne'
  have hc (x) (hx : x ∈ S) : ContDiffAt ℝ 2 (Function.uncurry (latticeBubbleIntegrand N)) x := by
    have hd : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        Del0 x.1.ofLp * Del0 (x.1 + x.2).ofLp :=
      (contDiff_Del0_ofLp.comp contDiff_fst).mul
        (contDiff_Del0_ofLp.comp (contDiff_fst.add contDiff_snd))
    exact (hd.contDiffAt.inv (hne x hx)).smul (hN.contDiff.of_le (by norm_num)).contDiffAt
  -- `G ∈ DC(0)` on the region
  obtain ⟨C, hC⟩ := SecondDiffClass.of_isCompact (hA.prod (isCompact_closedBall _ _))
    (fun ℓ ξ h v hv ↦ ⟨h.1, mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).trans
      (mem_closedBall_zero_iff.1 h.2))⟩) hc (r := π / 2) (by positivity)
    (fun ℓ ξ h ↦ h.1.2) 0
  refine ⟨C * ((π / 2) ^ 2)⁻¹ * volume.real A, fun ξ hξ ↦ ?_⟩
  refine (norm_setIntegral_le_of_norm_le_const hA.measure_lt_top fun ℓ hℓ ↦ ?_).trans_eq
    (by ring : C * ‖ξ‖ ^ 2 * ((π / 2) ^ 2)⁻¹ * volume.real A = _)
  have h : (ℓ, ξ) ∈ S := ⟨hℓ, mem_closedBall_zero_iff.2 hξ⟩
  have hℓ' : π / 2 ≤ ‖ℓ‖ := hℓ.2
  refine (hC.norm_secondCentralDiff_le h).trans ?_
  rw [show (0 : ℤ) - 2 = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  have := hC.nonneg hreg h
  gcongr

/-- **The inner ball** (Supplement, proof of `S-lem:infrared`): on `|ℓ| ≤ 2|ξ|`,
`|G(ℓ, η)| ≤ C (|ℓ|⁻² + |ℓ + η|⁻²)` for `η ∈ {ξ, -ξ, 0}`
(`IsLatticeBubbleNumerator.exists_norm_latticeBubbleIntegrand_le`), and
`∫_{|ℓ| < r} |ℓ|⁻² d⁴ℓ = π² r²`, so that the region contributes `O(|ξ|²)`. -/
theorem IsLatticeBubbleNumerator.exists_norm_setIntegral_closedBall_le
    (hN : IsLatticeBubbleNumerator N N₂) :
    ∃ C, ∀ ξ : EuclideanSpace ℝ (Fin 4), ‖ξ‖ ≤ π / 16 →
      ‖∫ ℓ in closedBall 0 (2 * ‖ξ‖),
        secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0‖ ≤ C * ‖ξ‖ ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := hN.exists_norm_latticeBubbleIntegrand_le
  set C := max C₀ 0
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real univ
  refine ⟨C * σ * 36, fun ξ hξ ↦ ?_⟩
  have hπ := Real.pi_pos
  set B := closedBall (0 : EuclideanSpace ℝ (Fin 4)) (2 * ‖ξ‖)
  have hB : B ⊆ cube (Fin 4) π :=
    (closedBall_subset_closedBall (by linarith)).trans closedBall_subset_cube
  -- the integrand on the ball
  have hG {η : EuclideanSpace ℝ (Fin 4)} (h : ‖η‖ ≤ ‖ξ‖) (ℓ) (hℓ : ℓ ∈ B) :
      ‖latticeBubbleIntegrand N ℓ η‖ ≤ C * (‖ℓ‖ ^ (-2 : ℝ) + ‖ℓ + η‖ ^ (-2 : ℝ)) :=
    (hC₀ ℓ (hB hℓ) η (h.trans (by linarith))).trans (by gcongr; exact le_max_left _ _)
  -- the integrals of the singularities over the ball
  have hI {a : EuclideanSpace ℝ (Fin 4)} (h : ‖a‖ ≤ ‖ξ‖) :
      ∫ ℓ in B, ‖ℓ + a‖ ^ (-2 : ℝ) ≤ σ * (9 * ‖ξ‖ ^ 2 / 2) := by
    refine (setIntegral_closedBall_norm_add_rpow_le _ (by simp; norm_num) (by positivity)
      a).trans ?_
    rw [finrank_euclideanSpace, Fintype.card_fin,
      show (-2 : ℝ) + (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have : (2 * ‖ξ‖ + ‖a‖) ^ 2 ≤ 9 * ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg a]
    gcongr
    norm_num
  have hI₀ : ∫ ℓ in B, ‖ℓ‖ ^ (-2 : ℝ) ≤ σ * (9 * ‖ξ‖ ^ 2 / 2) := by
    simpa using hI (a := 0) (by simp)
  have hi (a : EuclideanSpace ℝ (Fin 4)) : IntegrableOn (fun ℓ ↦ ‖ℓ + a‖ ^ (-2 : ℝ)) B :=
    (locallyIntegrable_rpow_neg_norm_add (s := 2) (by simp; norm_num) a).integrableOn_isCompact
      (isCompact_closedBall _ _)
  have hi₀ : IntegrableOn (fun ℓ ↦ ‖ℓ‖ ^ (-2 : ℝ)) B := by simpa using hi 0
  -- the bound
  have hξ' : ‖-ξ‖ ≤ ‖ξ‖ := (norm_neg ξ).le
  have hC : 0 ≤ C := le_max_right _ _
  refine (norm_integral_le_of_norm_le
    (g := fun ℓ ↦ C * (6 * ‖ℓ‖ ^ (-2 : ℝ) + ‖ℓ + ξ‖ ^ (-2 : ℝ) + ‖ℓ + -ξ‖ ^ (-2 : ℝ)))
    ((((hi₀.const_mul 6).add (hi ξ)).add (hi (-ξ))).const_mul C)
    ((ae_restrict_iff' measurableSet_closedBall).2 (.of_forall fun ℓ hℓ ↦ ?_))).trans ?_
  · have h₁ := hG le_rfl ℓ hℓ
    have h₂ := hG hξ' ℓ hℓ
    have h₃ := hG (η := 0) (by simp) ℓ hℓ
    rw [add_zero] at h₃
    rw [secondCentralDiff_apply, zero_add, zero_sub]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_nsmul_le ..)).trans ?_)
    rw [Nat.cast_ofNat]
    linarith
  · rw [integral_const_mul, integral_add (f := fun ℓ ↦ 6 * ‖ℓ‖ ^ (-2 : ℝ) + ‖ℓ + ξ‖ ^ (-2 : ℝ))
      ((hi₀.const_mul 6).add (hi ξ)) (hi (-ξ)),
      integral_add (f := fun ℓ ↦ 6 * ‖ℓ‖ ^ (-2 : ℝ)) (hi₀.const_mul 6) (hi ξ),
      integral_const_mul]
    have := hI le_rfl
    have := hI hξ'
    have : 0 ≤ σ := measureReal_nonneg
    nlinarith

/-- **The annulus** (Supplement, proof of `S-lem:infrared`): on `2|ξ| < |ℓ| < π/2`,
`G = f + F_r` (`S-eq:annulus-split`) with `F_r ∈ DC(-1)`, `|Δ²f - 2f₂| ≤ C |ξ|⁴ |ℓ|⁻⁶`
(`S-eq:second-difference-identity`), and
`∫_{2|ξ| < |ℓ| < π/2} f₂ d⁴ℓ = ln(π/(4|ξ|)) ∫_{S³} f₂(ω, ξ) dσ(ω)`, so that the annulus
contributes `2 ln(π/(4|ξ|)) ∫_{S³} f₂(ω, ξ) dσ(ω) + O(|ξ|²)` to `∫ Δ²G`. -/
theorem IsLatticeBubbleNumerator.exists_norm_setIntegral_annulus_sub_le
    (hN : IsLatticeBubbleNumerator N N₂) :
    ∃ C, ∀ ξ : EuclideanSpace ℝ (Fin 4), 0 < ‖ξ‖ → ‖ξ‖ ≤ π / 16 →
      ‖(∫ ℓ in norm ⁻¹' Ioo (2 * ‖ξ‖) (π / 2),
          secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0) -
        (2 * Real.log (π / (4 * ‖ξ‖))) •
          ∫ ω, N₂.quadraticPart ω ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere‖ ≤
        C * ‖ξ‖ ^ 2 := by
  obtain ⟨Cr, hCr₀, hCr⟩ : ∃ C, 0 ≤ C ∧ SecondDiffClassWith C (-1)
      {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        0 < ‖p.1‖ ∧ ‖p.1‖ ≤ π / 2 ∧ ‖p.2‖ ≤ ‖p.1‖ / 2} (latticeBubbleRemainder N N₂) :=
    let ⟨C₀, hC₀⟩ := hN.secondDiffClass_latticeBubbleRemainder
    ⟨_, le_max_right C₀ 0, hC₀.weaken (le_max_left C₀ 0)⟩
  set K := 32 * (18 * ‖N₂.n₀‖ + 5 * ‖N₂.n₁‖ + 4 * ‖N₂.n₂‖)
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real univ
  refine ⟨σ * (K / 8 + Cr * (π / 2)), fun ξ hξ₀ hξ ↦ ?_⟩
  have hπ := Real.pi_pos
  have hσ : 0 ≤ σ := measureReal_nonneg
  have hK : 0 ≤ K := by positivity
  have h4 : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℕ) : ℝ) = 4 := by simp
  have ha : 0 < 2 * ‖ξ‖ := by positivity
  have hab : 2 * ‖ξ‖ ≤ π / 2 := by linarith
  set A : Set (EuclideanSpace ℝ (Fin 4)) := norm ⁻¹' Ioo (2 * ‖ξ‖) (π / 2)
  have hA : MeasurableSet A := measurableSet_Ioo.preimage measurable_norm
  -- the integrals of the powers of `|ℓ|` over the annulus
  have hp' (p : ℝ) : IntegrableOn (fun ℓ : EuclideanSpace ℝ (Fin 4) ↦ ‖ℓ‖ ^ p) A := by
    have hc : ContinuousOn (fun ℓ : EuclideanSpace ℝ (Fin 4) ↦ ‖ℓ‖ ^ p) {0}ᶜ :=
      continuous_norm.continuousOn.rpow_const fun _ h ↦
        .inl (norm_ne_zero_iff.2 (mem_compl_singleton_iff.1 h))
    exact integrableOn_preimage_norm_of_continuousOn volume hc ha Ioo_subset_Icc_self
  have h₆ : ∫ ℓ in A, ‖ℓ‖ ^ (-6 : ℝ) ≤ σ * (1 / (8 * ‖ξ‖ ^ 2)) := by
    rw [setIntegral_preimage_norm_Ioo_rpow volume ha hab (by rw [h4]; norm_num), h4,
      show (-6 : ℝ) + 4 = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_neg ha.le, Real.rpow_natCast, Real.rpow_natCast]
    have : 0 ≤ ((π / 2) ^ 2)⁻¹ := by positivity
    have e : ((2 * ‖ξ‖) ^ 2)⁻¹ / 2 = 1 / (8 * ‖ξ‖ ^ 2) := by
      field_simp
      ring
    refine mul_le_mul_of_nonneg_left ?_ hσ
    push_cast
    linarith
  have h₃ : ∫ ℓ in A, ‖ℓ‖ ^ (-3 : ℝ) ≤ σ * (π / 2) := by
    rw [setIntegral_preimage_norm_Ioo_rpow volume ha hab (by rw [h4]; norm_num), h4,
      show (-3 : ℝ) + 4 = 1 by norm_num, Real.rpow_one, Real.rpow_one, div_one]
    gcongr
    linarith
  -- the bound on the annulus: `Δ²G - 2 f₂ = (Δ²f - 2 f₂) + Δ²F_r`
  have hpt (ℓ) (hℓ : ℓ ∈ A) :
      ‖secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0 - (2 : ℝ) • N₂.quadraticPart ℓ ξ‖ ≤
        K * ‖ξ‖ ^ 4 * ‖ℓ‖ ^ (-6 : ℝ) + Cr * ‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-3 : ℝ) := by
    have hℓ' : 2 * ‖ξ‖ < ‖ℓ‖ ∧ ‖ℓ‖ < π / 2 := hℓ
    have hin : (ℓ, ξ) ∈ {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        0 < ‖p.1‖ ∧ ‖p.1‖ ≤ π / 2 ∧ ‖p.2‖ ≤ ‖p.1‖ / 2} :=
      ⟨by linarith, hℓ'.2.le, by linarith⟩
    rw [show latticeBubbleIntegrand N ℓ = N₂.integrand ℓ + latticeBubbleRemainder N N₂ ℓ from
      funext (latticeBubbleIntegrand_eq_integrand_add_latticeBubbleRemainder N N₂ ℓ),
      secondCentralDiff_add, Pi.add_apply, add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (N₂.norm_secondCentralDiff_integrand_sub_quadraticPart_le hin.2.2).trans_eq ?_
      rw [Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
      norm_cast
    · refine (hCr.norm_secondCentralDiff_le hin).trans_eq ?_
      rw [← Real.rpow_intCast]
      norm_num
  -- the logarithm
  have hL : Real.log (π / 2 / (2 * ‖ξ‖)) = Real.log (π / (4 * ‖ξ‖)) := by
    congr 1
    field_simp
    ring
  have hG := (hN.integrableOn_cube_secondCentralDiff (ξ := ξ) (by linarith)).mono_set
    fun ℓ (hℓ : ℓ ∈ A) ↦ mem_cube_of_norm_le (hℓ.2.le.trans (by linarith))
  have hf₂ : IntegrableOn (fun ℓ ↦ N₂.quadraticPart ℓ ξ) A :=
    N₂.integrableOn_preimage_norm_quadraticPart volume ξ ha Ioo_subset_Icc_self
  have heq : (∫ ℓ in A, secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0) -
      (2 * Real.log (π / (4 * ‖ξ‖))) •
        ∫ ω, N₂.quadraticPart ω ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      ∫ ℓ in A, (secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0 -
        (2 : ℝ) • N₂.quadraticPart ℓ ξ) := by
    rw [integral_sub (f := fun ℓ ↦ secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0)
      (g := fun ℓ ↦ (2 : ℝ) • N₂.quadraticPart ℓ ξ) hG (hf₂.smul (2 : ℝ)), integral_smul,
      show A = norm ⁻¹' Ioo (2 * ‖ξ‖) (π / 2) from rfl,
      N₂.setIntegral_preimage_norm_Ioo_quadraticPart volume (by simp) ha hab, hL, smul_smul]
  rw [heq]
  have hg := ((hp' (-6)).const_mul (K * ‖ξ‖ ^ 4)).add ((hp' (-3)).const_mul (Cr * ‖ξ‖ ^ 2))
  refine (norm_integral_le_of_norm_le (g := fun ℓ ↦
    K * ‖ξ‖ ^ 4 * ‖ℓ‖ ^ (-6 : ℝ) + Cr * ‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-3 : ℝ)) hg
    ((ae_restrict_iff' hA).2 (.of_forall hpt))).trans ?_
  rw [integral_add ((hp' (-6)).const_mul _) ((hp' (-3)).const_mul _), integral_const_mul,
    integral_const_mul]
  calc K * ‖ξ‖ ^ 4 * (∫ ℓ in A, ‖ℓ‖ ^ (-6 : ℝ)) + Cr * ‖ξ‖ ^ 2 * ∫ ℓ in A, ‖ℓ‖ ^ (-3 : ℝ)
      ≤ K * ‖ξ‖ ^ 4 * (σ * (1 / (8 * ‖ξ‖ ^ 2))) + Cr * ‖ξ‖ ^ 2 * (σ * (π / 2)) := by
        gcongr
    _ = σ * (K / 8 + Cr * (π / 2)) * ‖ξ‖ ^ 2 := by
        field_simp

/-! ### The infrared lemma -/

/-- The Brillouin zone cut into the outer region `|ℓ| ≥ π/2`, the inner ball `|ℓ| ≤ r` and the
annulus `r < |ℓ| < π/2`, for `0 < r < π/2`. -/
theorem setIntegral_cube_eq_add_add {f : EuclideanSpace ℝ (Fin 4) → V}
    (hf : IntegrableOn f (cube (Fin 4) π)) {r : ℝ} (hr : r < π / 2) :
    ∫ ℓ in cube (Fin 4) π, f ℓ = (∫ ℓ in cube (Fin 4) π ∩ {ℓ | π / 2 ≤ ‖ℓ‖}, f ℓ) +
      ((∫ ℓ in closedBall 0 r, f ℓ) + ∫ ℓ in norm ⁻¹' Ioo r (π / 2), f ℓ) := by
  have hball : ∀ ℓ : EuclideanSpace ℝ (Fin 4), ‖ℓ‖ < π / 2 → ℓ ∈ cube (Fin 4) π :=
    fun ℓ h ↦ mem_cube_of_norm_le (by linarith [Real.pi_pos])
  have hcube : cube (Fin 4) π = (cube (Fin 4) π ∩ {ℓ | π / 2 ≤ ‖ℓ‖}) ∪
      (closedBall 0 r ∪ norm ⁻¹' Ioo r (π / 2)) := by
    ext ℓ
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff, mem_preimage,
      mem_Ioo]
    constructor
    · intro h
      by_cases h₁ : π / 2 ≤ ‖ℓ‖
      · exact .inl ⟨h, h₁⟩
      · by_cases h₂ : ‖ℓ‖ ≤ r
        · exact .inr (.inl h₂)
        · exact .inr (.inr ⟨not_le.1 h₂, not_le.1 h₁⟩)
    · rintro (h | h | h)
      · exact h.1
      · exact hball ℓ (by linarith)
      · exact hball ℓ h.2
  have hdisj₁ : Disjoint (cube (Fin 4) π ∩ {ℓ | π / 2 ≤ ‖ℓ‖})
      (closedBall 0 r ∪ norm ⁻¹' Ioo r (π / 2)) := by
    refine Set.disjoint_left.2 fun ℓ h₁ h₂ ↦ ?_
    rcases h₂ with h₂ | h₂
    · have h₃ : π / 2 ≤ ‖ℓ‖ := h₁.2
      rw [mem_closedBall_zero_iff] at h₂
      linarith
    · exact (not_le.2 h₂.2) h₁.2
  have hdisj₂ : Disjoint (closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) (norm ⁻¹' Ioo r (π / 2)) :=
    Set.disjoint_left.2 fun ℓ h₁ h₂ ↦ (not_le.2 h₂.1) (mem_closedBall_zero_iff.1 h₁)
  have hm : MeasurableSet (norm ⁻¹' Ioo r (π / 2) : Set (EuclideanSpace ℝ (Fin 4))) :=
    measurableSet_Ioo.preimage measurable_norm
  have hf' := hcube ▸ hf
  conv_lhs => rw [hcube]
  rw [setIntegral_union hdisj₁ (measurableSet_closedBall.union hm) (hf'.mono_set subset_union_left)
      (hf'.mono_set subset_union_right),
    setIntegral_union hdisj₂ hm (hf'.mono_set (subset_union_left.trans subset_union_right))
      (hf'.mono_set (subset_union_right.trans subset_union_right))]

/-- **The infrared lemma** (Supplement `S-lem:infrared`, `S-eq:infrared-expansion`): for a
numerator `N` with quadratic part `N₂` (`IsLatticeBubbleNumerator`), the lattice bubble is
`I(ξ) = I(0) + Σ(ξ) ln(1/|ξ|) + O(|ξ|²)` as `ξ → 0`, with the coefficient
`Σ(ξ) = (2π)⁻⁴ ∫_{S³} f₂(ω, ξ) dσ(ω)` of `N₂` (`BubbleNumerator.logCoefficient`).  The proof is
the source's: the parity (`IsLatticeBubbleNumerator.latticeBubble_sub_latticeBubble_zero`) and
the three regions.  The last assertion of the source, that a bubble with one propagator is `C^∞`
in `ξ`, is not stated here. -/
theorem IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_log_smul_logCoefficient
    [CompleteSpace V] (hN : IsLatticeBubbleNumerator N N₂) :
    (fun ξ ↦ latticeBubble N ξ - latticeBubble N 0 - Real.log (1 / ‖ξ‖) • N₂.logCoefficient ξ)
      =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := hN.exists_norm_setIntegral_outer_le
  obtain ⟨C₂, hC₂⟩ := hN.exists_norm_setIntegral_closedBall_le
  obtain ⟨C₃, hC₃⟩ := hN.exists_norm_setIntegral_annulus_sub_le
  set K := ((2 * π) ^ 4)⁻¹ * ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real univ *
    (5 * ‖N₂.n₀‖ + 2 * ‖N₂.n₁‖ + ‖N₂.n₂‖))
  have hπ := Real.pi_pos
  refine IsBigO.of_bound ((2 * (2 * π) ^ 4)⁻¹ * (C₁ + (C₂ + C₃)) + |Real.log (π / 4)| * K) ?_
  filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) (by positivity : 0 < π / 16)]
    with ξ hξ
  rw [mem_closedBall_zero_iff] at hξ
  rcases (norm_nonneg ξ).eq_or_lt with h0 | hpos
  · obtain rfl : ξ = 0 := norm_eq_zero.1 h0.symm
    simp
  -- the parity and the three regions
  have hlog : Real.log (1 / ‖ξ‖) = Real.log (π / (4 * ‖ξ‖)) - Real.log (π / 4) := by
    rw [show π / (4 * ‖ξ‖) = π / 4 * (1 / ‖ξ‖) by field_simp, Real.log_mul (by positivity)
      (by positivity)]
    ring
  set S := ∫ ω, N₂.quadraticPart ω ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
  set L := Real.log (π / (4 * ‖ξ‖))
  have hI := hN.latticeBubble_sub_latticeBubble_zero (ξ := ξ) (by linarith)
  have hint := hN.integrableOn_cube_secondCentralDiff (ξ := ξ) (by linarith)
  rw [setIntegral_cube_eq_add_add hint (r := 2 * ‖ξ‖) (by linarith)] at hI
  -- the coefficient of the logarithm
  have hSig : N₂.logCoefficient ξ = ((2 * π) ^ 4)⁻¹ • S := by
    rw [BubbleNumerator.logCoefficient, finrank_euclideanSpace, Fintype.card_fin]
  have hkey : latticeBubble N ξ - latticeBubble N 0 - Real.log (1 / ‖ξ‖) • N₂.logCoefficient ξ =
      (2 * (2 * π) ^ 4)⁻¹ •
        ((∫ ℓ in cube (Fin 4) π ∩ {ℓ | π / 2 ≤ ‖ℓ‖},
            secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0) +
          ((∫ ℓ in closedBall 0 (2 * ‖ξ‖), secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0) +
            ((∫ ℓ in norm ⁻¹' Ioo (2 * ‖ξ‖) (π / 2),
              secondCentralDiff ξ (latticeBubbleIntegrand N ℓ) 0) - (2 * L) • S))) +
        Real.log (π / 4) • N₂.logCoefficient ξ := by
    rw [hI, hlog, hSig]
    module
  rw [hkey, Real.norm_of_nonneg (by positivity)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have hSig' := N₂.norm_logCoefficient_le ξ
  rw [finrank_euclideanSpace, Fintype.card_fin] at hSig'
  have hregions := (norm_add_le _ _).trans (add_le_add (hC₁ ξ (by linarith))
    ((norm_add_le _ _).trans (add_le_add (hC₂ ξ (by linarith)) (hC₃ ξ hpos (by linarith)))))
  calc (2 * (2 * π) ^ 4)⁻¹ * ‖_‖ + |Real.log (π / 4)| * ‖N₂.logCoefficient ξ‖
      ≤ (2 * (2 * π) ^ 4)⁻¹ * (C₁ * ‖ξ‖ ^ 2 + (C₂ * ‖ξ‖ ^ 2 + C₃ * ‖ξ‖ ^ 2)) +
          |Real.log (π / 4)| * (K * ‖ξ‖ ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hregions (by positivity))
          (mul_le_mul_of_nonneg_left (hSig'.trans_eq (by simp only [K]; ring)) (abs_nonneg _))
    _ = _ := by ring

end CoreLean.WilsonLoop
