module

public import CoreLean.WilsonLoop.Core.StepComponentPieces
public import CoreLean.WilsonLoop.Proof.ConstructionGenealogy
public import CoreLean.WilsonLoop.Proof.HistoryMajorants

/-!
# The reduction of the history majorants to the numbers `V^ω` — [WL] `eq:term-majorant`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, the proof of
`prop:large-field-weight`, "The sum over the terms") combines the majorant of a term
`eq:term-majorant` with the payment of the histories `eq:history-payment` for the numbers

`V^ω_n(X; t) = 𝔗^rel_n(X) e^{credit(X) + (C_V + B_h) P_n(X)}`.

This file proves the combination for the densities of the Core: a sequence of densities
(`StepFrame.Run`) whose last density has the majorants `eq:term-majorant`
(`StepFrame.Run.HasTermMajorants`) and whose factors satisfy the inequalities of a step and of an
operation (`StepFrame.Run.HasPaidFactors`) has `DensityExpansion.HasHistoryMajorants` with
`V = V^ω`.

The components of a region are unions of cubes of `π_n` in the Core (`Label.largeComponents`) and of
cubes of `𝗋_n` in the sum over the regions (`Cubes.touchComponents`).  For a region which is a union
of cubes of `𝗋_n` they correspond to each other.

## Main definitions

* `StepFrame.Run.HasTermMajorants`: [WL] `eq:term-majorant`, for the terms of the last density.
* `StepFrame.Run.weightedFactor`: the numbers `V^ω_n(X; t)`.

## Main statements

* `Label.cover_mem_touchComponents`, `Label.prod_largeComponents_eq`: the components in cubes of
  `π_n` and in cubes of `𝗋_n`.
* `DensityExpansion.HasHistoryMajorants.of_largeComponents`: the majorants and the payment from
  those for the components in cubes of `π_n`, for an arbitrary density.
* `StepFrame.Run.factor_mul_exp_historyVolume_le_weightedFactor` compares the component
  factors with the full history by descent.
* `StepFrame.Run.HasTermMajorants.mass_mul_exp_historyVolume_le` bounds the mass weighted
  by that history before any grouping by label.
* `StepFrame.Run.HasTermMajorants.hasHistoryMajorants_of_payment` combines the term majorants
  with payment at the last density.
* `StepFrame.Run.HasTermMajorants.hasHistoryMajorants` applies the reduction to paid factors.

## References

* [WL] `prop:large-field-weight` and its proof, `eq:term-majorant`, `eq:history-payment`,
  `eq:history-quantities`; Core `def:relative-factor`, `prop:large-field-factors`,
  `prop:summed-factors`.
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

/-! ### The components in cubes of `π_n` and in cubes of `𝗋_n` -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {U : Finset (C.r n ℓ.ord_le).Idx}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- A component of a region which is a union of cubes of `𝗋_n` consists of the cubes of `π_n` in the
cubes of `𝗋_n` which cover it. -/
theorem refine_cover_of_mem_largeComponents (hU : ℓ.Z n = (C.r n ℓ.ord_le).unionSites U)
    (hX : X ∈ ℓ.largeComponents) :
    refine (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) = X :=
  (isUnion_r_of_mem_largeComponents (hU ▸ isUnion_unionSites U) hX).refine_cover
    (C.pi_side_dvd_r ℓ.ord_le)

/-- **The cubes of `𝗋_n` which cover a component** of a region which is a union `U` of cubes of
`𝗋_n` form a component of `U`.  The case of the label of a step, with `U` the complement of
`Λ_{n+1}`, is `Label.compCubes_mem`. -/
theorem cover_mem_touchComponents (hU : ℓ.Z n = (C.r n ℓ.ord_le).unionSites U)
    (hX : X ∈ ℓ.largeComponents) :
    cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X ∈ touchComponents U := by
  have hdvd := C.pi_side_dvd_r ℓ.ord_le
  have hsites : (C.r n ℓ.ord_le).unionSites (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) =
      (C.pi n ℓ.ord_le).unionSites X := by
    rw [← unionSites_refine hdvd, refine_cover_of_mem_largeComponents hU hX]
  refine ((isTouchConn_of_mem_largeComponents hX).cover hdvd).mem_touchComponents
    ⟨?_, fun c hc d hd hcd ↦ ?_⟩
  · rw [← unionSites_subset_unionSites, hsites, ← hU]
    exact unionSites_subset_Z_of_mem_largeComponents hX
  -- Two touching cubes of `𝗋_n` contain touching cubes of `π_n`.
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_dinf_le_one_of_touch hcd
  rw [mem_sites] at hx hy
  have hxX : (C.pi n ℓ.ord_le).cubeOf x ∈ X := by
    rw [← mem_unionSites, ← hsites, mem_unionSites, hx]
    exact hc
  have hyZ : (C.pi n ℓ.ord_le).cubeOf y ∈ ℓ.largeCubes n ℓ.ord_le := by
    rw [cubeOf_mem_largeCubes_iff, hU, mem_unionSites, hy]
    exact hd
  refine mem_cover.2 ⟨_, (isTouchClosed_of_mem_touchComponents hX).mem_of_touch hxX hyZ
    (near_of_dinf_le_mul_side ((one_mul (C.pi n ℓ.ord_le).side).symm ▸
      hxy.trans (C.pi n ℓ.ord_le).side_pos)), ?_⟩
  rw [parent_cubeOf hdvd, hy]

/-- **A product over the components of a region** which is a union `U` of cubes of `𝗋_n`, in cubes
of `π_n`, is the product over the components of `U`, in cubes of `𝗋_n`.  The case of the label of a
step, with `U` the complement of `Λ_{n+1}`, is `Label.prod_touchComponents_eq`. -/
theorem prod_largeComponents_eq {M : Type*} [CommMonoid M]
    (hU : ℓ.Z n = (C.r n ℓ.ord_le).unionSites U) (f : Finset (C.r n ℓ.ord_le).Idx → M) :
    ∏ X ∈ ℓ.largeComponents, f (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) =
      ∏ Y ∈ touchComponents U, f Y := by
  refine prod_bij (fun X _ ↦ cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X)
    (fun X hX ↦ cover_mem_touchComponents hU hX) (fun X hX X' hX' h ↦ ?_) (fun Y hY ↦ ?_)
    fun _ _ ↦ rfl
  · rw [← refine_cover_of_mem_largeComponents hU hX, h,
      refine_cover_of_mem_largeComponents hU hX']
  · obtain ⟨c, hc⟩ := nonempty_of_mem_touchComponents hY
    have hcZ : (C.r n ℓ.ord_le).centre c ∈ ℓ.Z n := by
      rw [hU, mem_unionSites, cubeOf_centre]
      exact subset_of_mem_touchComponents hY hc
    have hX := compAt_mem_largeComponents hcZ
    refine ⟨_, hX, by_contra fun hne ↦ disjoint_left.1
      (disjoint_of_mem_touchComponents (cover_mem_touchComponents hU hX) hY hne) ?_ hc⟩
    refine mem_cover.2 ⟨_, mem_unionSites.1 (mem_unionSites_compAt hcZ), ?_⟩
    rw [parent_cubeOf (C.pi_side_dvd_r ℓ.ord_le), cubeOf_centre]

end Label

/-! ### The majorants and the payment for the components in cubes of `π_n` -/

variable {N : ℕ}

/-- **The majorants of the terms of a density and the payment of their histories, from those for the
components in cubes of `π_n`** ([WL], the proof of `prop:large-field-weight`), for an arbitrary
density and numbers `W(X; t)` of the components `X` of its terms. -/
theorem DensityExpansion.HasHistoryMajorants.of_largeComponents {C : CubeSystem}
    {G : GaugeGroup N} {n : ℕ} {ϱ : DensityExpansion C G n} {hn : n ≤ C.k} {Bh A ι μ : ℝ} {s : ℝ≥0}
    {W : ϱ.Index → Finset (C.pi n hn).Idx → ℝ≥0∞}
    (hmass : ∀ i : ϱ.Index, (ϱ.term i).label.Z n ≠ ∅ →
      (ϱ.term i).mass * ENNReal.ofReal (∏ X : (ϱ.term i).label.largeComponents,
          Real.exp (Bh * (ϱ.term i).label.historyVolume ((C.pi n hn).unionSites X.1))) ≤
        s * ENNReal.ofReal (Real.exp A * ∏ X ∈ (ϱ.term i).label.largeComponents,
            Real.exp (-C.componentCredit hn ι μ (cover (C.pi n hn) (C.r n hn) X))) *
          ∏ X ∈ (ϱ.term i).label.largeComponents, W i X)
    (hpaid : ∀ U : Finset (Site C.size), ∑' i : {i : ϱ.Index // (ϱ.term i).label.Z n = U},
      ∏ X ∈ (ϱ.term i.1).label.largeComponents, W i.1 X ≤ 1) :
    ϱ.HasHistoryMajorants hn Bh A ι μ s fun i Y ↦ W i (refine (C.pi n hn) (C.r n hn) Y) := by
  have hprod (i : ϱ.Index) (U : Finset (C.r n hn).Idx)
      (hi : (ϱ.term i).label.Z n = (C.r n hn).unionSites U) :
      ∏ Y ∈ touchComponents U, W i (refine (C.pi n hn) (C.r n hn) Y) =
        ∏ X ∈ (ϱ.term i).label.largeComponents, W i X := by
    rw [← Label.prod_largeComponents_eq hi]
    refine prod_congr rfl fun X hX ↦ congrArg (W i) ?_
    exact Label.refine_cover_of_mem_largeComponents (ℓ := (ϱ.term i).label) hi hX
  refine ⟨fun U hU i hi ↦ ?_, fun U _ ↦ ?_⟩
  · rw [hprod i U hi, ← Label.prod_largeComponents_eq hi
      fun Y ↦ Real.exp (-C.componentCredit hn ι μ Y)]
    refine hmass i ?_
    rw [hi]
    exact (unionSites_nonempty.2 hU).ne_empty
  · refine le_of_eq_of_le (tsum_congr fun i ↦ ?_) (hpaid ((C.r n hn).unionSites U))
    exact hprod i.1 U i.2

/-! ### The reduction for a sequence of densities of the Core -/

/-- The product of a number with two exponentials is monotone in the sum of the exponents. -/
private theorem mul_ofReal_exp_le {F : ℝ≥0∞} {a b c d e : ℝ} (h : a + b ≤ c + (d + e)) :
    F * ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) ≤
      ENNReal.ofReal (Real.exp c) *
        (F * ENNReal.ofReal (Real.exp d) * ENNReal.ofReal (Real.exp e)) := by
  calc F * ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b)
      = F * ENNReal.ofReal (Real.exp (a + b)) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    _ ≤ F * ENNReal.ofReal (Real.exp (c + (d + e))) := by gcongr
    _ = _ := by
        rw [Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

namespace StepFrame.Run

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {Φ : StepFrame C G} {n : ℕ} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers}
  {K : StepConsts G} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn)
  (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (𝔠 : CreditData)

/-- **The majorants of the terms** ([WL] `eq:term-majorant`, with the comparison of the constants
`eq:constant-difference`): a term `t` of the last density with large fields has

`Z_t ≤ s e^A ∏_X 𝔗^rel_n(X) e^{C_V P_n(X)}`,

the product over the components of its region, with the relative factors of Core
`def:relative-factor` and the history volumes `StepFrame.Run.historyVolume`.  In [WL] the
normalisation `s` is `e^{-E^{ℓ₀}}` and `A` is `C_K`.  Not proved for the densities of the
construction. -/
def HasTermMajorants (A CV : ℝ) (s : ℝ≥0) : Prop :=
  ∀ i : 𝓡.last.density.Index, (𝓡.last.density.term i).label.Z n ≠ ∅ →
    (𝓡.last.density.toDensityExpansion.term i).mass ≤ s * ENNReal.ofReal (Real.exp A) *
      ∏ X : (𝓡.last.density.term i).label.largeComponents,
        Φ.factor op K heM₁ E₁ β' (𝓡.last.formed i) X *
          ENNReal.ofReal (Real.exp (CV * 𝓡.historyVolume i X))

/-- **The numbers `V^ω_n(X; t) = V_n(X; t) e^{B P_n(X)}`** of the components of the terms of the
last density ([WL] the proof of `prop:large-field-weight`, "The sum over the histories"; there
`B = C_V + B_h`). -/
def weightedFactor (B : ℝ) (i : 𝓡.last.density.Index) (X : Finset (C.pi n hn).Idx) : ℝ≥0∞ :=
  creditedFactor (op := op) (K := K) heM₁ E₁ β' 𝔠 𝓡.last (𝓡.clocks n le_rfl) i X *
    ENNReal.ofReal (Real.exp (B * 𝓡.historyVolume i X))

variable {heM₁ E₁ β' 𝔠} {D : ThresholdData} {A CV Bh ι μ : ℝ} {s : ℝ≥0}

/-- The component inequality in the sum over the terms of [WL] `prop:large-field-weight`,
with the full history by descent on both sides, including at a second-class component. -/
theorem factor_mul_exp_historyVolume_le_weightedFactor (hι : ι ≤ 𝔠.reserve Φ.s n)
    (hμ : μ ≤ 𝔠.boxCredit C Φ.s n) (hω : 0 ≤ 𝔠.stepCredit Φ.s n)
    (i : 𝓡.last.density.Index) (X : (𝓡.last.density.term i).label.largeComponents) :
    Φ.factor op K heM₁ E₁ β' (𝓡.last.formed i) X *
          ENNReal.ofReal (Real.exp (CV * 𝓡.historyVolume i X)) *
        ENNReal.ofReal (Real.exp (Bh * 𝓡.historyVolume i X)) ≤
      ENNReal.ofReal (Real.exp (-C.componentCredit hn ι μ (cover (C.pi n hn) (C.r n hn) X.1))) *
        𝓡.weightedFactor heM₁ E₁ β' 𝔠 (CV + Bh) i X := by
  set b := sInf {b | 𝓡.clocks n le_rfl i X.1 b}
  have hcredit : C.componentCredit hn ι μ (cover (C.pi n hn) (C.r n hn) X.1) ≤
      𝔠.credit C Φ.s op hn X.1 b := by
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hω (Nat.cast_nonneg _))
    unfold CubeSystem.componentCredit
    gcongr
    split_ifs
    · gcongr
    · exact le_rfl
  rw [weightedFactor, creditedFactor_of_mem heM₁ E₁ β' 𝔠 _ _ i X.2]
  refine mul_ofReal_exp_le ?_
  linarith only [hcredit]

/-- **The weighted mass before grouping** in [WL] `prop:large-field-weight`. Every component
carries its full history by descent. The label inequality follows by monotonicity for `Bh ≥ 0`. -/
theorem HasTermMajorants.mass_mul_exp_historyVolume_le (hm : 𝓡.HasTermMajorants heM₁ E₁ β' A CV s)
    (hι : ι ≤ 𝔠.reserve Φ.s n) (hμ : μ ≤ 𝔠.boxCredit C Φ.s n) (hω : 0 ≤ 𝔠.stepCredit Φ.s n)
    (i : 𝓡.last.density.Index) (hi : (𝓡.last.density.term i).label.Z n ≠ ∅) :
    (𝓡.last.density.toDensityExpansion.term i).mass *
        ∏ X : (𝓡.last.density.term i).label.largeComponents,
          ENNReal.ofReal (Real.exp (Bh * 𝓡.historyVolume i X)) ≤
      s * ENNReal.ofReal (Real.exp A * ∏ X ∈ (𝓡.last.density.term i).label.largeComponents,
          Real.exp (-C.componentCredit hn ι μ (cover (C.pi n hn) (C.r n hn) X))) *
        ∏ X ∈ (𝓡.last.density.term i).label.largeComponents,
          𝓡.weightedFactor heM₁ E₁ β' 𝔠 (CV + Bh) i X := by
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← mul_assoc (s : ℝ≥0∞),
    mul_assoc _ (∏ X ∈ _, _), ← prod_mul_distrib,
    ← prod_coe_sort (𝓡.last.density.term i).label.largeComponents]
  refine (mul_le_mul_left (hm i hi) _).trans ?_
  rw [mul_assoc, ← prod_mul_distrib]
  refine mul_le_mul_right (prod_le_prod fun X _ ↦ ?_) _
  exact 𝓡.factor_mul_exp_historyVolume_le_weightedFactor hι hμ hω i X

/-- **The relative factor of a component with the weight of its history** is at most
`e^{-(ι + μ D_n(X) 1_big(X))} V^ω_n(X; t)` ([WL], the proof of `prop:large-field-weight`, "The sum
over the terms"), for `ι` and `μ` at most the numbers `ι_n` and `μ_n` of the credits: the part of
the credit for the clock is nonnegative. -/
theorem factor_mul_exp_le_weightedFactor (hι : ι ≤ 𝔠.reserve Φ.s n)
    (hμ : μ ≤ 𝔠.boxCredit C Φ.s n) (hω : 0 ≤ 𝔠.stepCredit Φ.s n) (hBh : 0 ≤ Bh)
    (i : 𝓡.last.density.Index) (X : (𝓡.last.density.term i).label.largeComponents) :
    Φ.factor op K heM₁ E₁ β' (𝓡.last.formed i) X *
          ENNReal.ofReal (Real.exp (CV * 𝓡.historyVolume i X)) *
        ENNReal.ofReal (Real.exp (Bh * (𝓡.last.density.term i).label.historyVolume
          ((C.pi n hn).unionSites X.1))) ≤
      ENNReal.ofReal (Real.exp (-C.componentCredit hn ι μ (cover (C.pi n hn) (C.r n hn) X.1))) *
        𝓡.weightedFactor heM₁ E₁ β' 𝔠 (CV + Bh) i X := by
  refine le_trans ?_ (𝓡.factor_mul_exp_historyVolume_le_weightedFactor hι hμ hω i X)
  gcongr
  exact 𝓡.historyVolume_label_le_historyVolume i X.2

/-- **The mass of a term with the weights of the histories of its components** is at most the
product of the numbers `e^{-(ι + μ D_n(X) 1_big(X))} V^ω_n(X; t)` ([WL], the proof of
`prop:large-field-weight`, "The sum over the terms"). -/
theorem HasTermMajorants.mass_mul_le (hm : 𝓡.HasTermMajorants heM₁ E₁ β' A CV s)
    (hι : ι ≤ 𝔠.reserve Φ.s n) (hμ : μ ≤ 𝔠.boxCredit C Φ.s n) (hω : 0 ≤ 𝔠.stepCredit Φ.s n)
    (hBh : 0 ≤ Bh) (i : 𝓡.last.density.Index) (hi : (𝓡.last.density.term i).label.Z n ≠ ∅) :
    (𝓡.last.density.toDensityExpansion.term i).mass *
        ENNReal.ofReal (∏ X : (𝓡.last.density.term i).label.largeComponents,
          Real.exp (Bh * (𝓡.last.density.term i).label.historyVolume
            ((C.pi n hn).unionSites X.1))) ≤
      s * ENNReal.ofReal (Real.exp A * ∏ X ∈ (𝓡.last.density.term i).label.largeComponents,
          Real.exp (-C.componentCredit hn ι μ (cover (C.pi n hn) (C.r n hn) X))) *
        ∏ X ∈ (𝓡.last.density.term i).label.largeComponents,
          𝓡.weightedFactor heM₁ E₁ β' 𝔠 (CV + Bh) i X := by
  refine le_trans ?_ (hm.mass_mul_exp_historyVolume_le 𝓡 hι hμ hω i hi)
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  refine mul_le_mul' le_rfl (prod_le_prod fun X _ ↦ ?_)
  gcongr
  exact 𝓡.historyVolume_label_le_historyVolume i X.2

/-- Combine [WL] `eq:term-majorant` and `eq:history-payment` using just the payment on
the last density and nonnegativity of the clock credit at its order. -/
theorem HasTermMajorants.hasHistoryMajorants_of_payment (hm : 𝓡.HasTermMajorants heM₁ E₁ β' A CV s)
    (hι : ι ≤ 𝔠.reserve Φ.s n) (hμ : μ ≤ 𝔠.boxCredit C Φ.s n) (hω : 0 ≤ 𝔠.stepCredit Φ.s n)
    (hBh : 0 ≤ Bh)
    (hpaid : ∀ U : Finset (Site C.size),
      ∑' i : {i : 𝓡.last.density.Index // (𝓡.last.density.term i).label.Z n = U},
        ∏ X ∈ (𝓡.last.density.term i.1).label.largeComponents,
          𝓡.weightedFactor heM₁ E₁ β' 𝔠 (CV + Bh) i.1 X ≤ 1) :
    𝓡.last.density.toDensityExpansion.HasHistoryMajorants hn Bh A ι μ s fun i Y ↦
      𝓡.weightedFactor heM₁ E₁ β' 𝔠 (CV + Bh) i (refine (C.pi n hn) (C.r n hn) Y) :=
  .of_largeComponents (hm.mass_mul_le 𝓡 hι hμ hω hBh) hpaid

/-- **The majorants of the terms and the payment of their histories, with `V = V^ω`** ([WL], the
proof of `prop:large-field-weight`): for a sequence of densities of the construction whose last
density has the majorants `eq:term-majorant` and whose factors satisfy the inequalities of a step
and of an operation with the gain `2 ℓ_n^{4r+1}` of a cube, the last density has
`DensityExpansion.HasHistoryMajorants`, with the numbers `V^ω_n(X; t)` for `V`, if the couplings are
small depending on `L`, `M`, `M₂`, `C_V` and `B_h`. -/
theorem HasTermMajorants.hasHistoryMajorants (hm : 𝓡.HasTermMajorants heM₁ E₁ β' A CV s)
    (h : 𝓡.HasPaidFactors heM₁ E₁ β' 𝔠 2) (he : 𝔠.e = 4 * D.r + 1) (hs : Φ.s.IsAdmissible D C)
    (hι : ι ≤ 𝔠.reserve Φ.s n) (hμ : μ ≤ 𝔠.boxCredit C Φ.s n) (hω : 0 ≤ 𝔠.stepCredit Φ.s n)
    (hCV : 0 ≤ CV) (hBh : 0 ≤ Bh) (hγ₁ : 1 ≤ logInv D.γ)
    (hγB : (CV + Bh) * (C.L ^ 4 * (C.M * C.L) ^ 4) ≤ logInv D.γ)
    (hγ : (C.L * C.L) ^ 4 + (1 + C.sPerR) ≤ logInv D.γ) :
    𝓡.last.density.toDensityExpansion.HasHistoryMajorants hn Bh A ι μ s fun i Y ↦
      𝓡.weightedFactor heM₁ E₁ β' 𝔠 (CV + Bh) i (refine (C.pi n hn) (C.r n hn) Y) :=
  hm.hasHistoryMajorants_of_payment 𝓡 hι hμ hω hBh
    (h.tsum_prod_le_one 𝓡 he hs (add_nonneg hCV hBh) hγ₁ hγB hγ)

end StepFrame.Run

end WilsonLoop

end CoreLean
