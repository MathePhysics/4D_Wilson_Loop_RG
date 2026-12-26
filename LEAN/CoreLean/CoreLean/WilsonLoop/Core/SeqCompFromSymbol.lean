module

public import CoreLean.WilsonLoop.Core.LevelCurrentField
public import CoreLean.WilsonLoop.Core.OneLoopReindex
public import CoreLean.WilsonLoop.Core.SingularFactorTwist

/-!
# Composites of the steps between two levels as regular factors

The steps of the averages, between the `ℓ²` spaces of two consecutive levels, are contractions at
`U = 1`, and the derivatives of their symbols on the periodic parts of the fields are summable over
the levels.  So the composites between any two levels have one-loop bounds with a numerical
constant (Supplement `S-prop:current-terms`(d)).  The statement is for any sequence of steps with
these bounds: the averages of the bond fields and those of the gauge parameters are two cases.

## Main statements

* `isSingularFactor_seqComp`: a composite of contractions with summable derivatives is a regular
  factor.
* `isOneLoopVertexFamily_seqCompFrom`: the composites between two levels, as constant families.
* `HasFibreSymbol.seqCompFrom`, `MomentumPeriodic.seqCompFrom`, `Continuous.seqCompFrom`,
  `isSingularFactor_seqCompFrom`: the symbols of the composites between two levels.
* `sum_range_inv_pow_sub_le`: the sum of the scales of the levels.

## References

* Supplement `S-prop:current-terms`(d), `S-sec:symbols` ("Symbols").
* Core `eq:composite-linear-part`, `def:operators`(i).
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-- **A composite of steps which are contractions is a regular factor**, with a numerical constant,
if the derivatives of the steps on the periodic parts of the fields are summable. -/
theorem isSingularFactor_seqComp {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V] (e : RealForm E V) {D : ℕ → Type*}
    [∀ i, Fintype (D i)] {σ : ∀ i, EuclideanSpace ℝ (Fin 4) → (D i → V) →ₗ[ℂ] (D (i + 1) → V)}
    {x : ∀ i, D i → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} {b : ℕ → ℝ} {j : ℕ}
    (hσ : ∀ i, MomentumPeriodic (σ i)) (hx : ∀ i d, ‖x i d‖ ≤ 2)
    (h1 : ∀ i < j, ∀ p, ‖e.cellL e (σ i p)‖ ≤ 1)
    (h2 : ∀ i < j, ∀ p, DifferentiableAt ℝ
      (phaseTwist (x (i + 1)) (x i) fun p ↦ e.cellL e (σ i p)) p)
    (h3 : ∀ i < j, ∀ p u,
      ‖fderiv ℝ (phaseTwist (x (i + 1)) (x i) fun p ↦ e.cellL e (σ i p)) p u‖ ≤ b i * ‖u‖)
    (hb : ∑ i ∈ Finset.range j, b i ≤ 6) :
    IsSingularFactor 0 30 fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j) := by
  have hp : MomentumPeriodic fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j) := fun ℓ hℓ p ↦
     congrArg (e.cellL e) (MomentumPeriodic.seqComp hσ j ℓ hℓ p)
  have hd (q u) := differentiableAt_and_norm_fderiv_phaseTwist_seqComp_le e (p := q) u
    (fun i hi ↦ h1 i hi q) (fun i hi ↦ h2 i hi q) fun i hi ↦ h3 i hi q u
  have key := IsSingularFactor.of_phaseTwist (M := 6) (a := 0) (φ := x 0) (φ' := x j) hp
    zero_le_two zero_le_two (hx 0) (hx j) (fun q _ ↦ ?_) fun q hq ↦ ?_
  · exact key.mono (by norm_num)
  · rw [neg_zero, Real.rpow_zero, mul_one]
    exact (norm_cellL_seqComp_le e fun i hi ↦ h1 i hi q).trans (by norm_num)
  · have h0 : 0 ≤ (momentumDist q)⁻¹ := inv_nonneg.2 hq.le
    refine (HasFDerivBound.of_forall_norm_le (K := 6) (by norm_num) (hd q 0).1 fun u ↦
      (hd q u).2.trans ?_).mono ?_
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg u)
    · rw [neg_zero, Real.rpow_zero, mul_one]
      linarith

section Levels

variable {L n i j : ℕ}

/-- The sum of the bounds of the derivatives of the steps between the levels `i` and `i + k`. -/
theorem sum_four_div_pow_add_le (hL : 3 ≤ L) {k : ℕ} (hk : i + k ≤ n + 1) :
    ∑ l ∈ Finset.range k, 4 / ((L ^ (n + 1 - (i + l + 1)) : ℕ) : ℝ) ≤ 6 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · have h6 := sum_four_div_pow_le hL (n := n - i) (j := k) (by omega)
    rw [Finset.sum_congr rfl fun l _ ↦ by
      rw [show n - i + 1 - (l + 1) = n + 1 - (i + l + 1) by omega]] at h6
    refine h6.trans (div_le_self (by norm_num) ?_)
    exact_mod_cast Nat.one_le_pow _ _ (by omega)

/-- **The scales `L^{-(n+1-i)}` of the levels below `j ≤ n + 1` are summable**, uniformly in the
number of the levels. -/
theorem sum_range_inv_pow_sub_le (hL : 3 ≤ L) (hj : j ≤ n + 1) :
    ∑ i ∈ Finset.range j, ((L : ℝ) ^ (n + 1 - i))⁻¹ ≤ 6 := by
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (sum_four_div_pow_add_le (i := 0) hL (by rwa [zero_add]))
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h1 : ((L : ℝ) ^ (n + 1 - i))⁻¹ ≤ ((L : ℝ) ^ (n + 1 - (0 + i + 1)))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))
  have h2 : 0 ≤ ((L : ℝ) ^ (n + 1 - (0 + i + 1)))⁻¹ := by positivity
  rw [Nat.cast_pow, div_eq_mul_inv]
  linarith

open scoped LinearMap.ModuleTopology

variable {D : ℕ → Type*} [∀ i, Fintype (D i)] {E E₀ V₀ : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [AddCommGroup V₀] [Module ℂ V₀] {α : Type*} {l : Filter α} {K : α → ℕ}
  [∀ a, NeZero (K a)] {Y : α → ℕ → Type*} [∀ a i, Fintype (Y a i)]
  [∀ a i, AddAction (Site (K a)) (Y a i)]
  {c : ∀ a i, i ≤ n + 1 → FundamentalChart (Site (K a)) (D i) (Y a i)} {e₀ : RealForm E₀ V₀}
  {T : ∀ a i, (PiLp 2 fun _ : Y a i ↦ E₀) →ₗ[ℝ] PiLp 2 fun _ : Y a (i + 1) ↦ E₀}
  {σ : ∀ i, EuclideanSpace ℝ (Fin 4) → (D i → V₀) →ₗ[ℂ] (D (i + 1) → V₀)}
  {x : ∀ i, D i → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}

omit [∀ i, Fintype (D i)] [FiniteDimensional ℝ E₀] [∀ a i, Fintype (Y a i)] in
/-- The symbol of the composite of the steps between two levels is the composite of their
symbols (`HasFibreSymbol.seqComp`). -/
theorem HasFibreSymbol.seqCompFrom
    (hT : ∀ a, ∀ i ≤ n, (translationL2 ℝ E₀ (Site (K a)) (Y a i)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Site (K a)) (Y a (i + 1))) (T a i))
    (hσ : ∀ i (hi : i ≤ n), HasFibreSymbol l (fun a ↦ c a i (hi.trans n.le_succ))
      (fun a ↦ c a (i + 1) (Nat.succ_le_succ hi)) (fun a ↦ (RealForm.piLp (fun _ ↦ e₀) 2).extendHom
        (RealForm.piLp (fun _ ↦ e₀) 2) (T a i)) (σ i)) (hij : i ≤ j) (hj : j ≤ n + 1) :
    HasFibreSymbol l (fun a ↦ c a i (hij.trans hj)) (fun a ↦ c a j hj)
      (fun a ↦ (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2)
        (WilsonLoop.seqCompFrom (T a) hij)) fun p ↦ WilsonLoop.seqCompFrom (fun i ↦ σ i p) hij := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [seqCompFrom_add]
  exact HasFibreSymbol.seqComp e₀ (T := fun a l ↦ T a (i + l)) (σ := fun l ↦ σ (i + l))
    (c := fun a l (hl : l ≤ k) ↦ c a (i + l) (by omega))
    (.of_forall fun a l hl ↦ hT a (i + l) (by omega)) (fun l hl ↦ hσ (i + l) (by omega)) k le_rfl

/-- **The symbol of the composite of the steps between two levels is a regular factor**, with a
numerical constant: the symbols `σ_i` of the steps are contractions, and the derivative of `σ_i` on
the periodic parts of the fields is at most `4 L^{-(n-i)}`. -/
theorem isSingularFactor_seqCompFrom (e₀ : RealForm E₀ V₀) (hL : 3 ≤ L)
    (hσp : ∀ i, MomentumPeriodic (σ i)) (hx : ∀ i d, ‖x i d‖ ≤ 2)
    (h1 : ∀ i ≤ n, ∀ p, ‖e₀.cellL e₀ (σ i p)‖ ≤ 1)
    (h2 : ∀ i ≤ n, Differentiable ℝ
      (phaseTwist (x (i + 1)) (x i) fun p ↦ e₀.cellL e₀ (σ i p)))
    (h3 : ∀ i ≤ n, ∀ p u, ‖fderiv ℝ (phaseTwist (x (i + 1)) (x i) fun p ↦
      e₀.cellL e₀ (σ i p)) p u‖ ≤ 4 / ((L ^ (n + 1 - (i + 1)) : ℕ) : ℝ) * ‖u‖)
    (hij : i ≤ j) (hj : j ≤ n + 1) :
    IsSingularFactor 0 30 fun p ↦ e₀.cellL e₀ (seqCompFrom (fun i ↦ σ i p) hij) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [seqCompFrom_add]
  exact isSingularFactor_seqComp e₀ (σ := fun l ↦ σ (i + l)) (x := fun l ↦ x (i + l))
    (j := k) (b := fun l ↦ 4 / ((L ^ (n + 1 - (i + l + 1)) : ℕ) : ℝ)) (fun l ↦ hσp (i + l))
    (fun l ↦ hx (i + l)) (fun l hl ↦ h1 (i + l) (by omega)) (fun l hl ↦ h2 (i + l) (by omega))
    (fun l hl ↦ h3 (i + l) (by omega)) (sum_four_div_pow_add_le hL hj)

omit [∀ i, Fintype (D i)] in
/-- The composite of periodic symbols between two levels is periodic. -/
theorem MomentumPeriodic.seqCompFrom (hσ : ∀ i, MomentumPeriodic (σ i)) (hij : i ≤ j) :
    MomentumPeriodic fun p ↦ WilsonLoop.seqCompFrom (fun i ↦ σ i p) hij := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [seqCompFrom_add]
  exact MomentumPeriodic.seqComp (σ := fun l ↦ σ (i + l)) (fun l ↦ hσ (i + l)) k

omit [∀ i, Fintype (D i)] in
/-- The composite of continuous symbols between two levels is continuous. -/
theorem _root_.Continuous.seqCompFrom [∀ i, Finite (D i)] [Module.Finite ℂ V₀]
    (hσ : ∀ i, Continuous (σ i)) (hij : i ≤ j) :
    Continuous fun p ↦ WilsonLoop.seqCompFrom (fun i ↦ σ i p) hij := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [seqCompFrom_add]
  exact Continuous.seqComp (σ := fun l ↦ σ (i + l)) (fun l ↦ hσ (i + l)) k

/-- **The composites of the steps between two levels have one-loop bounds**, as constant families,
with a numerical constant (Supplement `S-prop:current-terms`(d)): the steps commute with the
translations, and their symbols are as in `isSingularFactor_seqCompFrom`. -/
theorem isOneLoopVertexFamily_seqCompFrom (hL : 3 ≤ L)
    (hT : ∀ a, ∀ i ≤ n, (translationL2 ℝ E₀ (Site (K a)) (Y a i)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Site (K a)) (Y a (i + 1))) (T a i))
    (hσ : ∀ i (hi : i ≤ n), HasFibreSymbol l (fun a ↦ c a i (hi.trans n.le_succ))
      (fun a ↦ c a (i + 1) (Nat.succ_le_succ hi)) (fun a ↦ (RealForm.piLp (fun _ ↦ e₀) 2).extendHom
        (RealForm.piLp (fun _ ↦ e₀) 2) (T a i)) (σ i))
    (hσp : ∀ i, MomentumPeriodic (σ i)) (hσc : ∀ i, Continuous (σ i)) (hx : ∀ i d, ‖x i d‖ ≤ 2)
    (h1 : ∀ i ≤ n, ∀ p, ‖e₀.cellL e₀ (σ i p)‖ ≤ 1)
    (h2 : ∀ i ≤ n, Differentiable ℝ
      (phaseTwist (x (i + 1)) (x i) fun p ↦ e₀.cellL e₀ (σ i p)))
    (h3 : ∀ i ≤ n, ∀ p u, ‖fderiv ℝ (phaseTwist (x (i + 1)) (x i) fun p ↦
      e₀.cellL e₀ (σ i p)) p u‖ ≤ 4 / ((L ^ (n + 1 - (i + 1)) : ℕ) : ℝ) * ‖u‖)
    (hij : i ≤ j) (hj : j ≤ n + 1) (κ : ℝ) :
    IsOneLoopVertexFamily (E := E) l (fun a ↦ c a i (hij.trans hj)) (fun a ↦ c a j hj) e₀ e₀
      (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y a i))
      (fun a ↦ translationL2 ℝ E₀ (Site (K a)) (Y a j))
      (fun a _ _ ↦ (seqCompFrom (T a) hij).toContinuousLinearMap) 0 κ 30 := by
  have := e₀.finiteDimensional_complex
  have h0 := HasFibreSymbol.isTorusSymbolAlong_of_continuousOn
    (HasFibreSymbol.seqCompFrom hT hσ hij hj) (MomentumPeriodic.seqCompFrom hσp hij) {0}
    (Continuous.seqCompFrom hσc hij).continuousOn
  have hC (a : α) (_ : Site (K a)) : (translationL2 ℝ E₀ (Site (K a)) (Y a i)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Site (K a)) (Y a j))
        ((seqCompFrom (T a) hij).toContinuousLinearMap).toLinearMap :=
    isIntertwiningMap_seqCompFrom (ρ := fun i ↦ translationL2 ℝ E₀ (Site (K a)) (Y a i)) hij
      fun l hl ↦ hT a l (by omega)
  have hM := isSingularFactor_seqCompFrom e₀ hL hσp hx h1 h2 h3 hij hj
  exact IsOneLoopVertexFamily.const (E := E) (c := fun a ↦ c a i (hij.trans hj))
    (c' := fun a ↦ c a j hj) (e₀ := e₀) (e₀' := e₀)
    (C := fun a _ ↦ (seqCompFrom (T a) hij).toContinuousLinearMap)
    (c₀ := fun p ↦ seqCompFrom (fun i ↦ σ i p) hij)
    (fun _ ↦ RealForm.isComplexification_translationL2 _ _ _)
    (fun _ ↦ RealForm.isComplexification_translationL2 _ _ _) hC h0 hM

end Levels

end CoreLean.WilsonLoop
