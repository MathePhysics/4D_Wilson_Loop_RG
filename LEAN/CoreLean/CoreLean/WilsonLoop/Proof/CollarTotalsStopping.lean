module

public import CoreLean.WilsonLoop.Proof.RootedTotalsStopping
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul
import CoreLean.WilsonLoop.Proof.ProductionReserve

/-!
# One stopping bound for the count at a new region

At a new region the totals of [WL] `eq:rooted-totals` have the further term `E'_α` of
`eq:collar-total`. For small couplings it dominates the other totals, and the bracket of
`eq:collar-count` is at most `4 E'_α`.

## Main statements

* `rootedTotals_le_mul` bounds `E_α + E_β + E_o` by a fixed multiple of `S ρ`.
* `DressedRunConstants.eventually_forall_mul_rho_le_mul`: `C_{S'} ρ(g)` is small relative to `g`,
  uniformly for the classes below a fixed one.
* `DressedRunConstants.eventually_forall_collarTotals_le` gives the three estimates of the totals
  for all these classes below one small coupling.
* `exists_stoppingCouplingBound_collarTotals` chooses one positive antitone bound on the stopping
  coupling for a monotone family of classes, before the ensemble is given.

## Implementation notes

In the source `ϖ` is `b_k / min(ε_H, r_α)` in `E_β`, and `ϖ'` is `b_k / ε_H` in `E'_α`; a further
factor, as for the exterior tensors, can be put into `J'`. Since `ε_H` depends on the representation
constant `z`, the smallness of the coupling depends on `z` too: the bound is a function of `z`. The
constants `B` and `b` do not depend on `z`. The hypothesis `g ≤ b ϖ'` expresses that `b_k` is at
least a multiple of the coupling and that `ε_H` is bounded above; without it the first estimate
fails at `ϖ' = 0`.

## References

[WL] `eq:class-parameters`, `eq:epsilon-h`, `prop:marked-size`, `eq:rooted-totals`,
`eq:collar-total`, `prop:collar-count`, `lem:tube-couplings`, `sec:assembly`, `app:constants`.
-/

public section

open Filter Topology

namespace CoreLean.WilsonLoop

/-- The total `E_α + E_β + E_o` of [WL] `eq:rooted-totals` is at most a fixed multiple of `S ρ`
when `ϖ ≤ 1`, `S` is at least the constant of `eq:size-constant`, and `CE` bounds the old sum
relative to `S ρ`. -/
theorem rootedTotals_le_mul {ν β₀ Cβ CE K A S ρ ϖ E : ℝ} (hν : 0 < ν) (hβ₀ : 0 ≤ β₀)
    (hβ : 0 ≤ Cβ) (hK : 0 ≤ K) (hS : productionConstant ν β₀ A ≤ S) (hρ : 0 ≤ ρ)
    (hϖ : ϖ ≤ 1) (hE : 0 ≤ E) (hEρ : E ≤ CE * (S * ρ)) :
    A * ρ + Cβ * ϖ * E + oldRootedTotal K S E ρ ≤
      ((productionConstant ν β₀ 1)⁻¹ + Cβ * CE + (Real.exp (1 / 60) * K * CE + 6 * K)) *
        (S * ρ) := by
  have hα := mul_le_inv_productionConstant_one_mul hν hβ₀ hS hρ
  have hβ' : Cβ * ϖ * E ≤ Cβ * (CE * (S * ρ)) :=
    mul_le_mul (mul_le_of_le_one_right hβ hϖ) hEρ hE hβ
  have hO : Real.exp (1 / 60) * K * E ≤ Real.exp (1 / 60) * K * (CE * (S * ρ)) := by gcongr
  unfold oldRootedTotal
  linarith

namespace DressedRunConstants

variable {Λ A₁ p₀ : ℝ}

/-- For all classes below `C`, the product of the production constant and the amplitude
`ρ(g) = C_ρ g² (1 + r(g))⁴` of [WL] `eq:class-parameters` is small relative to the coupling `g`,
throughout one interval of couplings. -/
theorem eventually_forall_mul_rho_le_mul (C : DressedRunConstants Λ A₁ p₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c ≤ C, ∀ g : ℝ, 0 < g → g ≤ t →
      c.CS' * c.params.rho g ≤ δ * g := by
  have h0 := (tendsto_mul_one_add_cutoffRadius_pow A₁ p₀ 4).const_mul (C.CS' * C.params.Cρ)
  rw [mul_zero] at h0
  filter_upwards [eventually_nhdsGT_forall_le.2 (h0.eventually_le_const hδ)] with t ht c hc g hg hgt
  have h := le_def.1 hc
  have hρ := ClassParameterConstants.rho_le_rho h.params_le g
  calc c.CS' * c.params.rho g ≤ C.CS' * C.params.rho g :=
        mul_le_mul h.CS'_le hρ (c.params.rho_nonneg g) C.CS'_nonneg
    _ = C.CS' * C.params.Cρ * (g * (1 + cutoffRadius A₁ p₀ g) ^ 4) * g := by
        unfold ClassParameterConstants.rho; ring
    _ ≤ δ * g := mul_le_mul_of_nonneg_right (ht g hg hgt) hg.le

/-- The estimates of the totals in [WL] `prop:collar-count` and in the remark after it, for all
classes below `C` with production constant at least `S₀ > 0` and with `E'_α = J' ϖ'`: the term
`E'_α` dominates the other totals, their sum is at most `ν / 2`, and the bracket of
`eq:collar-count` is at most `4 E'_α`. The hypothesis on `E` is the estimate of
`lem:cross-wrapping`(iii) used in `sec:assembly`. -/
theorem eventually_forall_collarTotals_le (C : DressedRunConstants Λ A₁ p₀)
    {S₀ ν β₀ Cβ K d J' b : ℝ} (B : ℝ) (hS₀ : 0 < S₀) (hν : 0 < ν) (hβ₀ : 0 ≤ β₀)
    (hβ : 0 ≤ Cβ) (hK : 0 ≤ K) (hd : 0 < d) (hJ : 0 < J') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c ≤ C, S₀ ≤ c.CS' →
    ∀ A g ĝ ϖ ϖ' E ρ : ℝ, 0 ≤ A → productionConstant ν β₀ A ≤ c.CS' →
      0 < g → g ≤ t → 0 < ĝ → ĝ ≤ t → ρ = c.params.rho g →
      0 ≤ ϖ → ϖ ≤ B / cutoffRadius 1 d ĝ → 0 ≤ ϖ' → ϖ' ≤ B / cutoffRadius 1 d ĝ →
      g ≤ b * ϖ' → 0 ≤ E → E ≤ (c.Cc + 8 * c.CS') * ρ →
      A * ρ + Cβ * ϖ * E + oldRootedTotal K c.CS' E ρ ≤ J' * ϖ' ∧
      A * ρ + J' * ϖ' + Cβ * ϖ * E + oldRootedTotal K c.CS' E ρ ≤ ν / 2 ∧
      sizeBoundTotal ν (A * ρ + J' * ϖ') (Cβ * ϖ * E) (oldRootedTotal K c.CS' E ρ) ≤
        4 * (J' * ϖ') := by
  set CE := (C.Cc + 8 * C.CS') / S₀
  have hCE : 0 ≤ CE :=
    div_nonneg (add_nonneg C.Cc_nonneg (mul_nonneg (by norm_num) C.CS'_nonneg)) hS₀.le
  -- The totals other than `E'_α` are at most `K₁ C_{S'} ρ`.
  set K₁ := (productionConstant ν β₀ 1)⁻¹ + Cβ * CE + (Real.exp (1 / 60) * K * CE + 6 * K)
  have hK₁ : 0 ≤ K₁ := by
    have := inv_pos.2 (productionConstant_one_pos hν hβ₀)
    positivity
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  -- `δ` bounds `C_{S'} ρ / g`, and `η` bounds `ϖ` and `ϖ'`.
  obtain ⟨δ, hδ, hδJ⟩ := (hpos.and (eventually_const_mul_le_nhdsGT_zero (K₁ * b) hJ)).exists
  obtain ⟨η, hη, hηJ⟩ := (hpos.and
    (eventually_const_mul_le_nhdsGT_zero J' (by positivity : 0 < ν / 4))).exists
  filter_upwards [C.eventually_forall_mul_rho_le_mul hδ,
    eventually_forall_div_cutoffRadius_le B one_pos hd hη,
    eventually_forall_div_cutoffRadius_le B one_pos hd one_pos] with t ht htη ht1 c hc hS
  intro A g ĝ ϖ ϖ' E ρ hA hprodA hg hgt hĝ hĝt hρg hϖ hϖB hϖ' hϖB' hgϖ hE hE'
  subst ρ
  have hρ := c.params.rho_nonneg g
  have hdom : A * c.params.rho g + Cβ * ϖ * E + oldRootedTotal K c.CS' E (c.params.rho g) ≤
      J' * ϖ' :=
    calc
      _ ≤ K₁ * (c.CS' * c.params.rho g) :=
        rootedTotals_le_mul hν hβ₀ hβ hK hprodA hρ (hϖB.trans (ht1 ĝ hĝ hĝt)) hE
          (hE'.trans (oldSumBound_le_mul hc hS₀ hS hρ))
      _ ≤ K₁ * (δ * (b * ϖ')) :=
        mul_le_mul_of_nonneg_left
          ((ht c hc g hg hgt).trans (mul_le_mul_of_nonneg_left hgϖ hδ.le)) hK₁
      _ = K₁ * b * δ * ϖ' := by ring
      _ ≤ J' * ϖ' := by gcongr
  have hnew : J' * ϖ' ≤ ν / 4 :=
    (mul_le_mul_of_nonneg_left (hϖB'.trans (htη ĝ hĝ hĝt)) hJ.le).trans hηJ
  have hsum : A * c.params.rho g + J' * ϖ' + Cβ * ϖ * E +
      oldRootedTotal K c.CS' E (c.params.rho g) ≤ ν / 2 := by linarith
  exact ⟨hdom, hsum, sizeBoundTotal_le_four_mul hν (mul_nonneg hA hρ) (mul_nonneg hJ.le hϖ')
    (by positivity) (oldRootedTotal_nonneg hK hE (mul_nonneg c.CS'_nonneg hρ)) hsum hdom⟩

end DressedRunConstants

/-- **One stopping bound for the count at a new region** ([WL] `prop:collar-count` and the remark
after it, `sec:assembly`, `app:constants`). Given a monotone family of classes with positive
production constant at zero, choose the stopping bound before the representation constant `z`.
Below it `E'_α = J' ϖ'` dominates `E_α + E_β + E_o`, the hypothesis
`E_α + E'_α + E_β + E_o ≤ ν / 2` of `prop:collar-count` holds, and the bracket of
`eq:collar-count` is at most `4 E'_α`. The rate of `ϖ` and `ϖ'` in the reference coupling and the
bound `g ≤ b ϖ'` are assumed here (expected from `prop:marked-size`, `eq:epsilon-h` and, for the
running and the reference coupling, `lem:tube-couplings`(i)), with `B` and `b` independent of `z`.
The source takes the coupling small after `ε_H`; here the bound depends on `z`, as `ε_H` does. -/
theorem exists_stoppingCouplingBound_collarTotals {Λ A₁ p₀ : ℝ}
    (c : ℝ → DressedRunConstants Λ A₁ p₀) (ν β₀ Cβ K B d J' b : ℝ)
    (hc : MonotoneOn c (Set.Ici 0)) (hS₀ : 0 < (c 0).CS')
    (hν : 0 < ν) (hβ₀ : 0 ≤ β₀) (hβ : 0 ≤ Cβ) (hK : 0 ≤ K) (hd : 0 < d)
    (hJ : 0 < J') :
    ∃ s : StoppingCouplingBound, ∀ z : ℝ, 0 ≤ z →
    ∀ A g ĝ ϖ ϖ' E ρ : ℝ, 0 ≤ A → productionConstant ν β₀ A ≤ (c z).CS' →
      0 < g → g ≤ s z → 0 < ĝ → ĝ ≤ s z → ρ = (c z).params.rho g →
      0 ≤ ϖ → ϖ ≤ B / cutoffRadius 1 d ĝ → 0 ≤ ϖ' → ϖ' ≤ B / cutoffRadius 1 d ĝ →
      g ≤ b * ϖ' → 0 ≤ E → E ≤ ((c z).Cc + 8 * (c z).CS') * ρ →
      A * ρ + Cβ * ϖ * E + oldRootedTotal K (c z).CS' E ρ ≤ J' * ϖ' ∧
      A * ρ + J' * ϖ' + Cβ * ϖ * E + oldRootedTotal K (c z).CS' E ρ ≤ ν / 2 ∧
      sizeBoundTotal ν (A * ρ + J' * ϖ') (Cβ * ϖ * E) (oldRootedTotal K (c z).CS' E ρ) ≤
        4 * (J' * ϖ') := by
  -- Testing all classes below `c z` makes the condition antitone in `z`.
  obtain ⟨s, hs⟩ := StoppingCouplingBound.exists_forall_of_eventually_nhdsGT
    (hev := fun z _ ↦ (c z).eventually_forall_collarTotals_le B hS₀ hν hβ₀ hβ hK hd hJ)
    (fun z z' hz hzz' _ _ h a ha ↦ h a (ha.trans (hc hz (hz.trans hzz') hzz')))
  refine ⟨s, fun z hz ↦ hs z hz _ (s.pos hz) le_rfl (c z) le_rfl ?_⟩
  exact (DressedRunConstants.le_def.1 (hc le_rfl hz hz)).CS'_le

end CoreLean.WilsonLoop
