module

public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.Parameters
public import CoreLean.WilsonLoop.Proof.ProductionConstant
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul
import CoreLean.WilsonLoop.Proof.ProductionReserve
import CoreLean.WilsonLoop.Proof.RootedProductionNumbers

/-!
# One stopping bound for the rooted sums and production

## Main statements

* `eventually_rootedTotals_le_of_productionConstant_le` bounds the three numerical conditions
  of [WL] `thm:size-bound` uniformly in the production constant `S` and the coefficient `A` of
  `E_α` when `S` is at least the value in `eq:size-constant`.
* `DressedRunConstants.eventually_forall_rootedTotals_le` also gives `cor:production-bound` for
  all classes below a fixed upper bound whose production constants have a positive lower bound.
* `exists_stoppingCouplingBound_rootedTotals` chooses one positive antitone bound on the
  stopping coupling for a monotone family of classes, before the ensemble is given.

## Implementation notes

The first three smallness tests need no positive lower bound on the production constant `S`.
For the production comparison the application must ensure `S₀ > 0` at zero, for example by
raising the size amplitude `C_α` to at least one. On `[0,z]` we have `S₀ ≤ S`, so the old sum
is bounded by a fixed multiple of `S ρ`. The proof uses this rescaling with production constant
one for all four estimates. The two couplings may vary independently.

## References

[WL] `eq:class-parameters`, `prop:rooted-sums`(iii), (v), `eq:rooted-totals`, `thm:size-bound`,
`cor:production-bound`, `eq:size-constant`, `eq:rho-ratio`, `sec:assembly`, `app:constants`.
-/

public section

open Filter Topology

namespace CoreLean.WilsonLoop

/-- The three numerical hypotheses of [WL] `thm:size-bound` for all `A` and `S` with
`productionConstant ν β₀ A ≤ S`. The threshold controls `S ρ` and `ϖ` and the coefficient
`CE` bounds the old sum relative to `S ρ`. This includes `S = 0`. -/
theorem eventually_rootedTotals_le_of_productionConstant_le {ν β₀ Cβ CE K u : ℝ}
    (hν : 0 < ν) (hβ₀ : 0 ≤ β₀) (hβ : 0 ≤ Cβ) (hCE : 0 ≤ CE) (hK : 0 ≤ K) (hu : 0 ≤ u) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ A S ρ ϖ E : ℝ, 0 ≤ A → productionConstant ν β₀ A ≤ S →
      0 ≤ ρ → S * ρ ≤ δ → 0 ≤ ϖ → ϖ ≤ δ → 0 ≤ E → E ≤ CE * (S * ρ) →
      10368 * u * Real.exp (1 / 60) * S * ρ ≤ ν ∧
      Real.exp (1 / 50) * K * E ≤ 1 / 2 ∧
      A * ρ + Cβ * ϖ * E + oldRootedTotal K S E ρ ≤ ν / 2 := by
  have ha := inv_pos.2 (productionConstant_one_pos hν hβ₀)
  filter_upwards [eventually_rootedTotals_le hν ha.le hβ hCE hK hu zero_le_one]
    with δ hδ A S ρ ϖ E hA hS hρ hρδ hϖ hϖδ hE hEρ
  have hS₀ := (productionConstant_nonneg β₀ hν.le hA).trans hS
  obtain ⟨hocc, hmem, hsum⟩ :=
    hδ (S * ρ) ϖ E (mul_nonneg hS₀ hρ) hρδ hϖ hϖδ hE hEρ
  rw [mul_one, ← mul_assoc] at hocc
  rw [oldRootedTotal_one_mul] at hsum
  have hα := mul_le_inv_productionConstant_one_mul hν hβ₀ hS hρ
  exact ⟨hocc, hmem, (add_le_add_left (add_le_add_left hα _) _).trans hsum⟩

namespace DressedRunConstants

variable {Λ A₁ p₀ : ℝ}

/-- For all classes below `C`, the product of the production constant and the amplitude
of [WL] `eq:class-parameters` is small throughout one interval of couplings. -/
theorem eventually_forall_mul_rho_le (C : DressedRunConstants Λ A₁ p₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c ≤ C, ∀ g : ℝ, 0 < g → g ≤ t → c.CS' * c.params.rho g ≤ δ := by
  obtain ⟨ε, hε, hε'⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (eventually_const_mul_le_nhdsGT_zero C.CS' hδ)).exists
  filter_upwards [C.params.eventually_forall_rho_le hε] with t ht c hc g hg hgt
  have h := le_def.1 hc
  have hρ := (ClassParameterConstants.rho_le_rho h.params_le g).trans (ht g hg hgt)
  exact (mul_le_mul h.CS'_le hρ (c.params.rho_nonneg g) C.CS'_nonneg).trans hε'

/-- The coefficient of the old sum in [WL] `sec:assembly` gives a uniform bound relative to
`C_{S'} ρ` when the class is bounded above by `C` and `C_{S'}` is bounded below by `S₀ > 0`. -/
theorem oldSumBound_le_mul {c C : DressedRunConstants Λ A₁ p₀} {S₀ ρ : ℝ}
    (hc : c ≤ C) (hS₀ : 0 < S₀) (hS : S₀ ≤ c.CS') (hρ : 0 ≤ ρ) :
    (c.Cc + 8 * c.CS') * ρ ≤ (C.Cc + 8 * C.CS') / S₀ * (c.CS' * ρ) := by
  have h := le_def.1 hc
  have hC := C.Cc_nonneg
  have hCS := C.CS'_nonneg
  calc
    _ ≤ (C.Cc + 8 * C.CS') * ρ := by
      gcongr
      · exact h.Cc_le
      · exact h.CS'_le
    _ = (C.Cc + 8 * C.CS') / S₀ * (S₀ * ρ) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hS₀.ne']
    _ ≤ _ := by gcongr

/-- The numerical conditions of [WL] `prop:rooted-sums`(iii), (v), `thm:size-bound` and
`cor:production-bound` for all classes below `C` with production constant at least `S₀ > 0`.
The hypothesis on `E` is the estimate of `lem:cross-wrapping`(iii) used in `sec:assembly`.
The conclusion for production is conditional on `eq:rho-ratio`. -/
theorem eventually_forall_rootedTotals_le (C : DressedRunConstants Λ A₁ p₀)
    {S₀ ν β₀ Cβ K u d : ℝ} (B : ℝ) (hS₀ : 0 < S₀) (hν : 0 < ν) (hβ₀ : 0 ≤ β₀)
    (hβ : 0 ≤ Cβ) (hK : 0 ≤ K) (hu : 0 ≤ u) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c ≤ C, S₀ ≤ c.CS' →
    ∀ A g ĝ ϖ E ρ : ℝ, 0 ≤ A → productionConstant ν β₀ A ≤ c.CS' →
      0 < g → g ≤ t → 0 < ĝ → ĝ ≤ t → ρ = c.params.rho g →
      0 ≤ ϖ → ϖ ≤ B / cutoffRadius 1 d ĝ → 0 ≤ E → E ≤ (c.Cc + 8 * c.CS') * ρ →
      10368 * u * Real.exp (1 / 60) * c.CS' * ρ ≤ ν ∧
      Real.exp (1 / 50) * K * E ≤ 1 / 2 ∧
      A * ρ + Cβ * ϖ * E + oldRootedTotal K c.CS' E ρ ≤ ν / 2 ∧
      ∀ ρ' : ℝ, ρ ≤ (1 + β₀) ^ 6 * ρ' →
        6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν (A * ρ) (Cβ * ϖ * E)
          (oldRootedTotal K c.CS' E ρ) ≤ 3 / 2 * c.CS' * ρ' := by
  -- Fix the coefficient of the old sum before choosing the common threshold.
  have hCE : 0 ≤ (C.Cc + 8 * C.CS') / S₀ :=
    div_nonneg (add_nonneg C.Cc_nonneg (mul_nonneg (by norm_num) C.CS'_nonneg)) hS₀.le
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, htot, hprod⟩ := (hpos.and <|
    (eventually_rootedTotals_le_of_productionConstant_le hν hβ₀ hβ hCE hK hu).and
      (eventually_sizeBoundTotal_le_of_productionConstant_le hν hβ₀ hβ hCE hK)).exists
  filter_upwards [C.eventually_forall_mul_rho_le hδ,
    eventually_forall_div_cutoffRadius_le B one_pos hd hδ] with t ht ht' c hc hS
  intro A g ĝ ϖ E ρ hA hprodA hg hgt hĝ hĝt hρg hϖ hϖ' hE hE'
  subst ρ
  have hρ := c.params.rho_nonneg g
  have hρδ := ht c hc g hg hgt
  have hϖδ := hϖ'.trans (ht' ĝ hĝ hĝt)
  have hEρ := hE'.trans (oldSumBound_le_mul hc hS₀ hS hρ)
  obtain ⟨hocc, hmem, hsum⟩ := htot _ _ _ _ _ hA hprodA hρ hρδ hϖ hϖδ hE hEρ
  exact ⟨hocc, hmem, hsum, fun ρ' ↦ hprod _ _ _ ρ' _ _ hA hprodA hρ hρδ hϖ hϖδ hE hEρ⟩

end DressedRunConstants

/-- **One stopping bound for the rooted sums and production** ([WL] `sec:assembly`,
`app:constants`). Given a monotone family of classes with positive production constant at
zero, choose the stopping bound before the representation constant `z`. Below it the numerical
tests of `prop:rooted-sums`(iii), (v) and the flat bound `E_α + E_β + E_o ≤ ν / 2` of
`thm:size-bound` hold. The bound including `E′_α`, which
`DressedLoopForm.IsDressed.exists_sizeBound_collar` assumes for `prop:collar-count`, is
`exists_stoppingCouplingBound_collarTotals`.
For every `ρ'` satisfying `eq:rho-ratio`, the last estimate of `cor:production-bound` holds
with the production constant of the chosen class. -/
theorem exists_stoppingCouplingBound_rootedTotals {Λ A₁ p₀ : ℝ}
    (c : ℝ → DressedRunConstants Λ A₁ p₀) (ν β₀ Cβ K u B d : ℝ)
    (hc : MonotoneOn c (Set.Ici 0)) (hS₀ : 0 < (c 0).CS')
    (hν : 0 < ν) (hβ₀ : 0 ≤ β₀) (hβ : 0 ≤ Cβ) (hK : 0 ≤ K) (hu : 0 ≤ u)
    (hd : 0 < d) :
    ∃ s : StoppingCouplingBound, ∀ z : ℝ, 0 ≤ z →
    ∀ A g ĝ ϖ E ρ : ℝ, 0 ≤ A → productionConstant ν β₀ A ≤ (c z).CS' →
      0 < g → g ≤ s z → 0 < ĝ → ĝ ≤ s z → ρ = (c z).params.rho g →
      0 ≤ ϖ → ϖ ≤ B / cutoffRadius 1 d ĝ → 0 ≤ E → E ≤ ((c z).Cc + 8 * (c z).CS') * ρ →
      10368 * u * Real.exp (1 / 60) * (c z).CS' * ρ ≤ ν ∧
      Real.exp (1 / 50) * K * E ≤ 1 / 2 ∧
      A * ρ + Cβ * ϖ * E + oldRootedTotal K (c z).CS' E ρ ≤ ν / 2 ∧
      ∀ ρ' : ℝ, ρ ≤ (1 + β₀) ^ 6 * ρ' →
        6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν (A * ρ) (Cβ * ϖ * E)
          (oldRootedTotal K (c z).CS' E ρ) ≤ 3 / 2 * (c z).CS' * ρ' := by
  -- Testing all classes below c z makes the condition antitone by restriction.
  -- It includes c y for 0 ≤ y ≤ z since (c 0).CS' ≤ (c y).CS'.
  obtain ⟨s, hs⟩ := StoppingCouplingBound.exists_forall_of_eventually_nhdsGT
    (hev := fun z _ ↦ (c z).eventually_forall_rootedTotals_le B hS₀ hν hβ₀ hβ hK hu hd)
    (fun z z' hz hzz' _ _ h a ha ↦ h a (ha.trans (hc hz (hz.trans hzz') hzz')))
  refine ⟨s, fun z hz ↦ hs z hz _ (s.pos hz) le_rfl (c z) le_rfl ?_⟩
  exact (DressedRunConstants.le_def.1 (hc le_rfl hz hz)).CS'_le

end CoreLean.WilsonLoop
