module

public import CoreLean.WilsonLoop.Proof.InductiveThresholds
public import CoreLean.WilsonLoop.Proof.Parameters
import CoreLean.WilsonLoop.Proof.ProductionReserve
import CoreLean.WilsonLoop.Proof.StoppingRates
import CoreLean.WilsonLoop.Proof.TransportStopping

/-!
# A stopping bound for production and transport in the operation

In [WL] `lem:cross-wrapping`(i) the ordinary step uses at most three halves of
`C_{S'} ρ(g)`. The operation may use the remaining half. Its flat subtraction also
costs a transport exponential (Supplement `prop:operation-groups`(iv)).

## Main statements

* `exists_stoppingCouplingBound_operation` chooses one positive nonincreasing bound on the
  running coupling `g` for both estimates, uniformly for reference couplings `0 < h ≤ g`.
* `InductiveThresholds.exists_stoppingCouplingBound_operation_weight` applies it to the
  constants of the class, including the factors for the cube count and extent. These are
  the two smallness estimates for `DressedLoopForm.speciesProduction_le_of_transport`.

## Implementation notes

The amplitude in Supplement `eq:operation-production` has rate `c_⋆ / 8` at `h`, hence
`rAmplitude (2 * cstar) pstar h`. A fourth-power bound in `h` suffices against the
quadratic lower bound for `ρ(g)`. This avoids any monotonicity requirement on `ρ` in `g`.
The coefficient in the power bound is enlarged using `max 0 (CR x)`, so the stopping
bound works even when the given monotone function takes negative values.

## References

[WL] `eq:class-parameters`, `eq:production-clause`, `eq:species-production`,
`cor:production-bound`, `lem:cross-wrapping`(i), `sec:assembly`, `app:constants`(b).
Supplement `prop:operation-groups`(iv), `eq:operation-group-size`, `eq:operation-production`.
-/

public section

open Filter Topology

namespace CoreLean.WilsonLoop

variable {A₁ p₀ : ℝ}

/-- For a fixed operation coefficient and sufficiently small positive running coupling,
the half budget of [WL] `lem:cross-wrapping`(i) suffices for all `0 < h ≤ g`. -/
private theorem eventually_mul_rAmplitude_le (P : ClassParameterConstants A₁ p₀)
    {cstar pstar CS : ℝ} (C : ℝ) (hc : 0 < cstar) (hp : 1 < pstar) (hA₁ : 0 ≤ A₁)
    (hρ : 0 < P.Cρ) (hS : 0 < CS) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ g →
      2 * C * rAmplitude (2 * cstar) pstar h ≤ CS * P.rho g / 2 := by
  obtain ⟨A, hA, hpow⟩ := exists_rAmplitude_le (mul_pos zero_lt_two hc) hp 2
  have hlim : Tendsto (fun g : ℝ ↦ 4 * max 0 C * A * g ^ 2) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by simp)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (hlim.mono_left nhdsWithin_le_nhds).eventually_le_const (mul_pos hS hρ)] with g hg hsmall
  intro h hh hhg
  have hr := cutoffRadius_nonneg (g := g) p₀ hA₁ (by rw [abs_of_pos hg.1]; exact hg.2.le)
  have hlower : P.Cρ * g ^ 2 ≤ P.rho g :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right hr))
  have hamp : rAmplitude (2 * cstar) pstar h ≤ A * (g ^ 2) ^ 2 :=
    (hpow h hh (hhg.trans hg.2.le)).trans (by gcongr)
  calc
    _ ≤ 2 * max 0 C * (A * (g ^ 2) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
        hamp (rAmplitude_nonneg _ _ _) (by positivity)
    _ = 4 * max 0 C * A * g ^ 2 * g ^ 2 / 2 := by ring
    _ ≤ CS * P.Cρ * g ^ 2 / 2 := by gcongr
    _ = CS * (P.Cρ * g ^ 2) / 2 := by rw [mul_assoc]
    _ ≤ _ := by gcongr

/-- **One stopping bound for both costs of the operation** ([WL] `lem:cross-wrapping`(i),
`sec:assembly`, Supplement `eq:operation-production`). The first estimate includes the
factor two for subtraction. The second reserves `ν / 64` per unit of size for transport
along the interval. Monotonicity of the operation coefficient `CR` on nonnegative
representation constants is assumed here (expected from [WL] `app:constants`(b)). -/
theorem exists_stoppingCouplingBound_operation (P : ClassParameterConstants A₁ p₀)
    (cstar pstar CS a ν : ℝ) (CR : ℝ → ℝ) (hc : 0 < cstar) (hp : 1 < pstar)
    (hA₁ : 0 ≤ A₁) (hρ : 0 < P.Cρ) (hS : 0 < CS) (ha : 0 ≤ a) (hν : 0 < ν)
    (hCR : MonotoneOn CR (Set.Ici 0)) :
    ∃ s : StoppingCouplingBound, ∀ x : ℝ, 0 ≤ x → ∀ g h : ℝ, 0 < h → h ≤ g → g ≤ s x →
      2 * CR x * rAmplitude (2 * cstar) pstar h ≤ CS * P.rho g / 2 ∧
      a * x * Real.sqrt h ≤ ν / 64 := by
  obtain ⟨s, hs⟩ := StoppingCouplingBound.exists_forall_of_eventually_nhdsGT
    (hev := fun x _ ↦ eventually_mul_rAmplitude_le P (CR x) hc hp hA₁ hρ hS)
    (fun x y hx hxy _ _ hy h hh hhg ↦
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hCR hx (hx.trans hxy) hxy) zero_le_two)
        (rAmplitude_nonneg _ _ _)).trans (hy h hh hhg))
  obtain ⟨t, ht⟩ := StoppingCouplingBound.exists_mul_mul_sqrt_le ha
    (show 0 < ν / 64 by positivity)
  refine ⟨s ⊓ t, fun x hx g h hh hhg hg ↦ ?_⟩
  rw [StoppingCouplingBound.inf_apply, le_inf_iff] at hg
  exact ⟨hs x hx g (hh.trans_le hhg) hg.1 h hh hhg, ht x hx h hh (hhg.trans hg.2)⟩

/-- **The operation budget for the growing class** ([WL] `app:constants`(b),
`eq:size-constant`, `lem:cross-wrapping`(i)). For a raw budget `C₀ x` times the operation
amplitude, the first estimate includes the cost of the cube count, extent and subtraction
in Supplement `eq:operation-production`. The second covers each representation constant
`0 ≤ c ≤ x` and radius `r ≤ √h`.

The raw sum estimate with weight `exp(7νσ/4)` in the proof of Supplement
`prop:operation-groups`(iv) is separate. Monotonicity of its coefficient or a majorant
on nonnegative arguments is assumed here (expected from [WL] `app:constants`(b)).
The initial choices `C_ρ(0) > 0` and `C_α(0) > 0` are explicit hypotheses. In
`sec:assembly` one can require both amplitude thresholds to be at least one at zero. -/
theorem InductiveThresholds.exists_stoppingCouplingBound_operation_weight
    {Λ ν β₀ M L pstar : ℝ} (T : InductiveThresholds Λ ν) (N : ℕ) (p₀ : ℝ)
    (C₀ : ℝ → ℝ) (hΛ : 0 < Λ) (hM : 0 < M) (hL : 0 < L) (hβ : 0 ≤ β₀) (hp : 1 < pstar)
    (hA₁ : 0 ≤ A₁) (hρ : 0 < T.amplitudeAt .rho 0) (hα : 0 < T.amplitudeAt .sizeAlpha 0)
    (hC₀ : MonotoneOn C₀ (Set.Ici 0)) :
    ∃ s : StoppingCouplingBound, ∀ x : ℝ, 0 ≤ x → ∀ g h : ℝ, 0 < h → h ≤ g → g ≤ s x →
      2 * (64 * unitConstant Λ / ν * Real.exp (13 / 8 * extentRate ν Λ * (3 * boxConstant + 1)) *
        (C₀ x * rAmplitude (2 * T.caps.cstar) pstar h)) ≤
          T.productionAt β₀ x * (T.toConstants (A₁ := A₁) (p₀ := p₀) β₀ hM hL x).params.rho g / 2 ∧
      ∀ c r : ℝ, 0 ≤ c → c ≤ x → r ≤ √h → 2 * √(N : ℝ) * c * M * unitConstant Λ * r ≤ ν / 64 := by
  have hν := T.ν_pos
  have hu := unitConstant_pos hΛ
  -- Choose the cutoff at the baseline production constant and coefficient of ρ.
  have hS : 0 < T.productionAt β₀ 0 := by
    rw [InductiveThresholds.productionAt, productionConstant_eq_mul]
    exact mul_pos (productionConstant_one_pos hν hβ) hα
  let K := 64 * unitConstant Λ / ν * Real.exp (13 / 8 * extentRate ν Λ * (3 * boxConstant + 1))
  have hK : 0 ≤ K := by unfold K; positivity
  have hCR : MonotoneOn (fun x ↦ K * C₀ x) (Set.Ici 0) :=
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hC₀ hx hy hxy) hK
  let f := T.toConstants (A₁ := A₁) (p₀ := p₀) β₀ hM hL
  obtain ⟨s, hs⟩ := exists_stoppingCouplingBound_operation (f 0).params T.caps.cstar pstar
    (T.productionAt β₀ 0) (2 * √(N : ℝ) * M * unitConstant Λ) ν _
    T.cstar_pos hp hA₁ hρ hS (by positivity) hν hCR
  refine ⟨s, fun x hx g h hh hhg hg ↦ ?_⟩
  obtain ⟨hsum, htr⟩ := hs x hx g h hh hhg hg
  constructor
  -- Both factors in the budget grow with the representation constant.
  · have hmono : f 0 ≤ f x := T.monotone_toConstants β₀ hM hL hx
    have hr := ClassParameterConstants.rho_le_rho
      (DressedRunConstants.le_def.mp hmono).params_le g
    rw [← mul_assoc K, ← mul_assoc]
    exact hsum.trans (div_le_div_of_nonneg_right
      (mul_le_mul (T.monotone_productionAt β₀ hx) hr ((f 0).params.rho_nonneg g)
        (T.productionAt_nonneg β₀ x)) zero_le_two)
  · intro c r hc hcx hr
    calc
      _ ≤ 2 * √(N : ℝ) * c * M * unitConstant Λ * √h := by gcongr
      _ ≤ 2 * √(N : ℝ) * x * M * unitConstant Λ * √h := by gcongr
      _ = 2 * √(N : ℝ) * M * unitConstant Λ * x * √h := by ring
      _ ≤ _ := htr

end CoreLean.WilsonLoop
