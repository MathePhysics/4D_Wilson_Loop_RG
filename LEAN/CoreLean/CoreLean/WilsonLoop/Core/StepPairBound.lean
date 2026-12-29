module

public import CoreLean.WilsonLoop.Core.FluctuationCubes
public import CoreLean.WilsonLoop.Core.StepGaugeIntegral
public import CoreLean.WilsonLoop.Core.StepWeightBound

/-!
# The bound of a summand of the density of a component after a step

The density of a component `𝒳` of a new term is a sum over the pairs `(𝖯, 𝖰)` of `𝒳`. In the summand of a pair,
the action `a_𝒳` is large at the cubes of `𝖯` and `𝖰` after the summands of the gauge fixing at a set `𝖯₀` of points
are added, and the Gaussian weight of the outer variable is small at the cubes with a large value of it (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:step-component-factor`).

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.outerCubes`: the cubes of `𝒳` with an end of a bond at which the outer variable is large.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.exp_outerMass_le`: the Gaussian weight at a large outer variable.
* `CoreLean.WilsonLoop.CoreTerm.zetaPart_le_prod`: the soft factors of a pair are at most one.
* `CoreLean.WilsonLoop.CoreTerm.exp_mul_zetaPart_le`: the bound of a summand.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

/-! ### The exponential of the negative of a number in `[0, ∞]` -/

/-- `e^{-(a+b)} = e^{-a} e^{-b}` in `[0, ∞]`. -/
theorem exp_neg_toEReal_add (a b : ℝ≥0∞) :
    EReal.exp (-(ENNReal.toEReal (a + b))) = EReal.exp (-(ENNReal.toEReal a)) * EReal.exp (-(ENNReal.toEReal b)) := by
  have h : ∀ a : ℝ≥0∞, EReal.exp (ENNReal.toEReal a) ≠ 0 := fun a h ↦ by
    have h1 := EReal.exp_monotone (EReal.coe_ennreal_nonneg a)
    rw [h, EReal.exp_zero] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  rw [EReal.coe_ennreal_add, EReal.exp_neg, EReal.exp_neg, EReal.exp_neg, EReal.exp_add, ENNReal.mul_inv (Or.inl (h a)) (Or.inr (h b))]

theorem exp_neg_toEReal_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    EReal.exp (-(ENNReal.toEReal (∑ i ∈ s, a i))) = ∏ i ∈ s, EReal.exp (-(ENNReal.toEReal (a i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, exp_neg_toEReal_add, ih]

theorem exp_neg_toEReal_anti {a b : ℝ≥0∞} (h : a ≤ b) : EReal.exp (-(ENNReal.toEReal b)) ≤ EReal.exp (-(ENNReal.toEReal a)) :=
  EReal.exp_monotone (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h))

theorem exp_neg_toEReal_ofReal_le (x : ℝ) : EReal.exp (-(ENNReal.toEReal (ENNReal.ofReal x))) ≤ ENNReal.ofReal (Real.exp (-x)) := by
  rw [← EReal.exp_coe]
  refine EReal.exp_monotone ?_
  rw [EReal.coe_neg]
  refine EReal.neg_le_neg_iff.2 ?_
  rw [EReal.coe_ennreal_ofReal]
  exact EReal.coe_le_coe_iff.2 (le_max_left x 0)

namespace CoreTerm

open DensityTerm.ComponentForm Label

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx}

/-! ### The outer variable -/

variable (T Ω R Λ) in
open Classical in
/-- **The cubes of `𝒳` with a large outer variable** (Core, the set `𝖥_b(A')` of the proof of `lem:step-component-factor`): the cubes of `𝗋_{n+1}` in `𝒳` which
contain an end of a bond `b` of the outer variable with `‖A'(b)‖ ≥ s`. -/
def outerCubes (s : ℝ) (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace c.historyTests.cubeTest.hG) : Finset (C.r (n + 1) hk).Idx :=
  (compCubes (.ofCascade Ω R Λ) T.hLR X).filter fun Q ↦
    ∃ (e : Fin 4 × Site (C.cellNum n)) (he : C.unitBond n hk e ∈ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ),
      s ≤ ‖GaugeGroup.LieSpace.val (A ⟨_, he⟩)‖ ∧
        ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre e.2) = Q ∨ (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (e.2 + unit _ e.1)) = Q)

/-- An outer bond with an end in a cube of a component `𝒳` is a bond of `𝒳`. -/
theorem stepComp_outer_of_cube_mem (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hX : X ∈ (stepLabel T Ω R Λ).largeComponents)
    {Q : (C.r (n + 1) hk).Idx} (hQ : Q ∈ compCubes (.ofCascade Ω R Λ) T.hLR X) {e : Fin 4 × Site (C.cellNum n)}
    (he : C.unitBond n hk e ∈ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ)
    (h : (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre e.2) = Q ∨ (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (e.2 + unit _ e.1)) = Q) :
    stepComp T Ω R Λ (.inr (.inr ⟨_, he⟩)) = X := by
  have ht := CubeSystem.touch_bondCubes (hk := hk) e
  have hmem : ∀ x, (C.r (n + 1) hk).cubeOf x = Q → x ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X := fun x hx ↦ by
    rw [← unionSites_compCubes hX, mem_unionSites]
    exact (congrArg (· ∈ compCubes _ _ _) hx).mpr hQ
  have key : ∀ x, x ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X →
      Touch ((C.r (n + 1) hk).cubeOf x) ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre e.2)) →
      Touch ((C.r (n + 1) hk).cubeOf x) ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (e.2 + unit _ e.1))) →
      stepComp T Ω R Λ (.inr (.inr ⟨_, he⟩)) = X := fun x hx h1 h2 ↦ by
    refine (compAt_step_eq_of_touch (unionSites_subset_Z_of_mem_largeComponents hX hx) (stepSite_mem_Z T hΛ (.inr (.inr ⟨_, he⟩))) ?_).trans (compAt_eq_of_mem hX hx)
    simp only [stepSite, Scales.bondOfUnitBond_mk]
    split_ifs
    exacts [h2, h1]
  rcases h with h | h
  · exact key _ (hmem _ h) (near_refl _ _) ht
  · exact key _ (hmem _ h) ht.symm (near_refl _ _)

open Classical in
/-- **The Gaussian weight at a large outer variable** (Core, the proof of `lem:step-component-factor`, "The failed tests of the fluctuation"): each cube with
a large outer variable gives the factor `e^{-γ s²/(16N)}`, and a half of the exponent remains. -/
theorem exp_outerMass_le (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) {γ s : ℝ}
    (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace c.historyTests.cubeTest.hG) :
    Real.exp (-(γ / 4 * outerMass T Ω R Λ X A)) ≤
      Real.exp (-(γ * s ^ 2 / (16 * N) * #(outerCubes T Ω R Λ s X A))) * Real.exp (-(γ / 8) * ∑ u : OuterIn T Ω R Λ X, ‖A u.1‖ ^ 2) := by
  have h1 : outerMass T Ω R Λ X A = ∑ u : OuterIn T Ω R Λ X, ‖A u.1‖ ^ 2 :=
    Finset.sum_subtype (p := fun u ↦ stepComp T Ω R Λ (.inr (.inr u)) = X) _ (fun u ↦ by simp) fun u ↦ ‖A u‖ ^ 2
  rw [h1]
  refine GaugeGroup.LieSpace.exp_neg_sum_sq_le (fun u : OuterIn T Ω R Λ X ↦ A u.1) hγ hs _
    (fun u ↦ {(C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (C.bondOfUnitBond n hk _ u.1).2),
      (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre ((C.bondOfUnitBond n hk _ u.1).2 + unit _ (C.bondOfUnitBond n hk _ u.1).1))})
    (fun u ↦ card_le_two) fun Q hQ ↦ ?_
  obtain ⟨hQX, e, he, hsA, hends⟩ := mem_filter.1 hQ
  refine ⟨⟨⟨_, he⟩, stepComp_outer_of_cube_mem hΛ hX hQX he hends⟩, ?_, hsA⟩
  rw [Scales.bondOfUnitBond_mk, mem_insert, mem_singleton]
  exact hends.imp Eq.symm Eq.symm

/-! ### The summand of a pair -/

/-- The soft factors of a pair are at most one. -/
theorem zetaPart_le_prod {ℓ : Label C n} {Ω : Finset (C.r (n + 1) hk).Idx} {κs : ℝ} {t t' : ℝ≥0∞} {f f' : (C.s (n + 1) hk).Idx → ℝ≥0∞}
    {θ : (C.cells (n + 1) hk).Idx → ℝ} (hθ : ∀ y, 0 ≤ θ y) (X : Finset (C.r (n + 1) hk).Idx) (P Q : Finset (C.s (n + 1) hk).Idx) :
    ℓ.zetaPart hk Ω κs t t' f f' θ X P Q ≤ ∏ y ∈ (ℓ.gaugePointsOff hk P Ω).filter (cellCube hk · ∈ X), θ y :=
  mul_le_of_le_one_left (prod_nonneg fun y _ ↦ hθ y)
    (mul_le_one₀ (softTerm_le_one ..) (softTerm_nonneg ..) (softTerm_le_one ..))

open Classical in
/-- **The bound of the summand of a pair** (Core, the proof of `lem:step-component-factor`): for a set `𝖯₀` at which `a_𝒳` and the summands of the gauge fixing are
at least `∑_Z a_Z + c #𝖥_{𝖯𝖰}`, and a number `gf ≤ γ s²/(16N)` such that at least `m` cubes of `𝒳` have a failed test, the exponentials of the gauge fixing at `𝖯₀`
cancel. -/
theorem exp_mul_zetaPart_le {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier} {ι : Type*} [Fintype ι] {aX : ℝ≥0∞} {aZ : ι → ℝ≥0∞}
    {g cP gf γ s : ℝ} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)
    (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hgf : 0 ≤ gf) (hgfB : gf ≤ γ * s ^ 2 / (16 * N)) {P₀ : Finset (C.cells (n + 1) hk).Idx} {Pq Qq : Finset (C.s (n + 1) hk).Idx} {k m : ℕ}
    {V : GField G (C.cellNum (n + 1))}
    {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace c.historyTests.cubeTest.hG}
    (hP₀ : P₀ ⊆ (t.label.gaugePointsOff hk Pq (Ω : Finset _)).filter (cellCube hk · ∈ compCubes (.ofCascade Ω R Λ) T.hLR X))
    (h : t.label.zetaPart hk Ω c.historyTests.κs (c.historyTests.ε (n + 1)) (2 * c.historyTests.ϑ n) (fun d ↦ c.historyTests.cubeTest.test (n + 1) hk d V)
        (compDeviation T R Λ X V φ v A) (c.historyTests.gaugeFactor hk g (outAt f Ω φ v)) (compCubes (.ofCascade Ω R Λ) T.hLR X) Pq Qq ≠ 0 →
      ∑ i, aZ i + ENNReal.ofReal (cP * k - 1 / g ^ 2 * c.𝔱.gaugeFixingFunction n hk P₀ (outAt f Ω φ v)) ≤ aX ∧ m ≤ k + #(outerCubes T Ω R Λ s X A)) :
    EReal.exp (-(ENNReal.toEReal aX)) *
        ENNReal.ofReal (t.label.zetaPart hk Ω c.historyTests.κs (c.historyTests.ε (n + 1)) (2 * c.historyTests.ϑ n)
          (fun d ↦ c.historyTests.cubeTest.test (n + 1) hk d V) (compDeviation T R Λ X V φ v A) (c.historyTests.gaugeFactor hk g (outAt f Ω φ v))
          (compCubes (.ofCascade Ω R Λ) T.hLR X) Pq Qq) *
        ENNReal.ofReal (Real.exp (-(γ / 4 * outerMass T Ω R Λ X A))) ≤
      (∏ i, EReal.exp (-(ENNReal.toEReal (aZ i)))) *
        (ENNReal.ofReal (Real.exp (-((cP - gf) * k))) *
          gaugePart T Ω R Λ X g ((t.label.gaugePointsOff hk Pq (Ω : Finset _)).filter (cellCube hk · ∈ compCubes (.ofCascade Ω R Λ) T.hLR X)) P₀ fun b ↦ v b.1) *
        ENNReal.ofReal (Real.exp (-(γ / 8) * ∑ u : OuterIn T Ω R Λ X, ‖A u.1‖ ^ 2)) * ENNReal.ofReal (Real.exp (-(gf * m))) := by
  set z := t.label.zetaPart hk Ω c.historyTests.κs (c.historyTests.ε (n + 1)) (2 * c.historyTests.ϑ n) (fun d ↦ c.historyTests.cubeTest.test (n + 1) hk d V)
    (compDeviation T R Λ X V φ v A) (c.historyTests.gaugeFactor hk g (outAt f Ω φ v)) (compCubes (.ofCascade Ω R Λ) T.hLR X) Pq Qq with hz
  set Y := (t.label.gaugePointsOff hk Pq (Ω : Finset _)).filter (cellCube hk · ∈ compCubes (.ofCascade Ω R Λ) T.hLR X) with hY
  rcases eq_or_ne z 0 with h0 | h0
  · rw [h0, ENNReal.ofReal_zero, mul_zero, zero_mul]
    exact zero_le
  obtain ⟨ha, hm⟩ := h h0
  set Gx := c.𝔱.gaugeFixingFunction n hk P₀ (outAt f Ω φ v) with hGx
  -- the exponential of the action
  have h1 : EReal.exp (-(ENNReal.toEReal aX)) ≤ (∏ i, EReal.exp (-(ENNReal.toEReal (aZ i)))) * ENNReal.ofReal (Real.exp (-(cP * k - 1 / g ^ 2 * Gx))) := by
    refine (exp_neg_toEReal_anti ha).trans ?_
    rw [exp_neg_toEReal_add, exp_neg_toEReal_sum]
    exact mul_le_mul' le_rfl (exp_neg_toEReal_ofReal_le _)
  -- the factors of the gauge fixing
  have hv : ∀ b : BondIn T Ω R Λ X, outAt f Ω φ v b.1.1.1 b.1.1.2 = v b.1 := fun b ↦ GField.glue_of_mem b.1.2
  set q := (∏ y ∈ Y \ P₀, c.historyTests.gaugeFactor hk g (gaugeExt T Ω R Λ X fun b ↦ v b.1) y) *
    ((gaugeNormalisation G g (c.ε n).toReal ^ ((C.L ^ 4 - 1) * #P₀))⁻¹ * c.𝔱.axialCutoff n hk (c.ε n).toReal P₀ (gaugeExt T Ω R Λ X fun b ↦ v b.1)) with hq
  have h2 : z ≤ q * Real.exp (-(1 / g ^ 2) * Gx) := by
    refine (zetaPart_le_prod (fun y ↦ gaugeFactor_nonneg ..) _ _ _).trans (le_of_eq ?_)
    rw [← prod_sdiff hP₀, prod_congr rfl fun y hy ↦ gaugeFactor_gaugeExt hX (mem_sdiff.1 hy).1 hv g, prod_gaugeFactor _ hk g (outAt f Ω φ v), hq, ← axialCutoff_gaugeExt hX hP₀ hv]
    exact (mul_assoc _ _ _).symm
  have hq0 : 0 ≤ q := mul_nonneg (prod_nonneg fun y _ ↦ gaugeFactor_nonneg ..)
    (mul_nonneg (inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g _) _)) (c.𝔱.axialCutoff_nonneg ..))
  -- the product in the reals
  have h3 : Real.exp (-(cP * k - 1 / g ^ 2 * Gx)) * z * Real.exp (-(γ / 4 * outerMass T Ω R Λ X A)) ≤
      Real.exp (-((cP - gf) * k)) * q * Real.exp (-(γ / 8) * ∑ u : OuterIn T Ω R Λ X, ‖A u.1‖ ^ 2) * Real.exp (-(gf * m)) := by
    set o := #(outerCubes T Ω R Λ s X A)
    set E := Real.exp (-(γ / 8) * ∑ u : OuterIn T Ω R Λ X, ‖A u.1‖ ^ 2)
    have h4 : Real.exp (-(γ * s ^ 2 / (16 * N) * o)) ≤ Real.exp (-(gf * o)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hgfB (Nat.cast_nonneg o)))
    have h5 : Real.exp (-(gf * k)) * Real.exp (-(gf * o)) ≤ Real.exp (-(gf * m)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h6 : (m : ℝ) ≤ k + o := by exact_mod_cast hm
      have h7 := mul_le_mul_of_nonneg_left h6 hgf
      linarith only [h7]
    calc _ ≤ Real.exp (-(cP * k - 1 / g ^ 2 * Gx)) * (q * Real.exp (-(1 / g ^ 2) * Gx)) * (Real.exp (-(gf * o)) * E) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
            ((exp_outerMass_le hΛ hX hγ hs A).trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)) (Real.exp_pos _).le
            (mul_nonneg (Real.exp_pos _).le (mul_nonneg hq0 (Real.exp_pos _).le))
      _ = (Real.exp (-((cP - gf) * k)) * q * E) * (Real.exp (-(gf * k)) * Real.exp (-(gf * o))) := by
          have h8 : Real.exp (-(cP * k - 1 / g ^ 2 * Gx)) * Real.exp (-(1 / g ^ 2) * Gx) = Real.exp (-((cP - gf) * k)) * Real.exp (-(gf * k)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          linear_combination q * E * Real.exp (-(gf * o)) * h8
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (Real.exp_pos _).le hq0) (Real.exp_pos _).le)
  -- the product in `[0, ∞]`
  have h4 := ENNReal.ofReal_le_ofReal h3
  have hz0 : 0 ≤ Real.exp (-(cP * k - 1 / g ^ 2 * Gx)) := (Real.exp_pos _).le
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_mul hz0, ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_mul' (Real.exp_pos _).le,
    ENNReal.ofReal_mul (Real.exp_pos _).le] at h4
  calc _ ≤ (∏ i, EReal.exp (-(ENNReal.toEReal (aZ i)))) * ENNReal.ofReal (Real.exp (-(cP * k - 1 / g ^ 2 * Gx))) * ENNReal.ofReal z *
        ENNReal.ofReal (Real.exp (-(γ / 4 * outerMass T Ω R Λ X A))) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
    _ = (∏ i, EReal.exp (-(ENNReal.toEReal (aZ i)))) * (ENNReal.ofReal (Real.exp (-(cP * k - 1 / g ^ 2 * Gx))) * ENNReal.ofReal z *
        ENNReal.ofReal (Real.exp (-(γ / 4 * outerMass T Ω R Λ X A)))) := by rw [mul_assoc, mul_assoc, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl h4
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, hq]
      rfl

end CoreTerm

end CoreLean.WilsonLoop

end

end
