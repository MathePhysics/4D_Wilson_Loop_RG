module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.KernelComp
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ProdProdProdComm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiComp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

/-!
# Chains of a kernel, and the composition of a kernel around a cycle

The weight of a chain `z_0, …, z_N` of points of `X` under a kernel `k` is
`∏_{i < N} k(z_i, z_{i+1})` (`MeasureTheory.kernelChain`).  Integrating the interior points of a
chain from `a` to `b` composes the kernel: `∫ ∏_{i ≤ N} k(z_i, z_{i+1}) dμ^N = k^{N+1}(a, b)`
(`MeasureTheory.integral_kernelChain_snoc_cons`).  Around a cycle `x : ℤ/n → X` with two marked
points `x_0` and `x_j`, integrating the other points composes the kernel along the two arcs
(`MeasureTheory.lintegral_mul_prod_kernel_cycle`): this is the identity behind traces of powers
of transfer operators.

## Main definitions

* `MeasureTheory.kernelChain k z`: the weight `∏_{i < N} k(z_i, z_{i+1})` of a chain.

## Main statements

* `MeasureTheory.integral_kernelChain_snoc_cons`: integrating the interior points of a chain from
  `a` to `b` gives `k^{N+1}(a, b)`.
* `MeasureTheory.lintegral_mul_prod_kernel_cycle`: the composition of a nonnegative kernel around
  a cycle.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory

section Chain

variable {X : Type*} [TopologicalSpace X] {𝕜 : Type*} [RCLike 𝕜]

/-- **The weight of a chain** `z_0, …, z_N` under the kernel `k`: `∏_{i < N} k(z_i, z_{i+1})`. -/
def kernelChain (k : C(X × X, 𝕜)) {N : ℕ} (z : Fin (N + 1) → X) : 𝕜 :=
  ∏ i : Fin N, k (z i.castSucc, z i.succ)

theorem continuous_kernelChain (k : C(X × X, 𝕜)) (N : ℕ) :
    Continuous (kernelChain k : (Fin (N + 1) → X) → 𝕜) :=
  continuous_finsetProd _ fun _ _ ↦
    k.continuous.comp ((continuous_apply _).prodMk (continuous_apply _))

/-- The weight of a chain grows by one factor with each new last point. -/
theorem kernelChain_snoc (k : C(X × X, 𝕜)) {N : ℕ} (z : Fin (N + 1) → X) (b : X) :
    kernelChain k (Fin.snoc z b : Fin (N + 2) → X) = kernelChain k z * k (z (Fin.last N), b) := by
  simp only [kernelChain, Fin.prod_univ_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc,
    Fin.succ_last, Fin.snoc_last]

theorem kernelChain_nonneg {k : C(X × X, ℝ)} (hk : ∀ p, 0 ≤ k p) {N : ℕ} (z : Fin (N + 1) → X) :
    0 ≤ kernelChain k z :=
  Finset.prod_nonneg fun _ _ ↦ hk _

end Chain

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {𝕜 : Type*} [RCLike 𝕜]

/-- **Integrating the interior points of a chain composes the kernel**: for a chain
`a, y_0, …, y_{N-1}, b`, `∫ ∏ k(z_i, z_{i+1}) dμ^N(y) = k^{N+1}(a, b)`. -/
theorem integral_kernelChain_snoc_cons (k : C(X × X, 𝕜)) (N : ℕ) (a b : X) :
    ∫ y : Fin N → X, kernelChain k (Fin.snoc (Fin.cons a y) b : Fin (N + 2) → X)
        ∂(Measure.pi fun _ ↦ μ) = kernelPow μ k (N + 1) (a, b) := by
  induction N generalizing b with
  | zero =>
    have h (y : Fin 0 → X) : (Fin.snoc (Fin.cons a y) b : Fin 2 → X) 1 = b :=
      Fin.snoc_last (α := fun _ ↦ X) _ _
    simp [kernelChain, h, measureReal_def]
  | succ N ih =>
    have hA := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μ) (Fin.last N)).symm _
    rw [← hA.integral_comp', kernelPow_succ μ k N.succ_ne_zero, kernelComp_apply]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last,
      Fin.snocEquiv_apply]
    have hc : Continuous fun p : X × (Fin N → X) ↦
        kernelChain k (Fin.snoc (Fin.cons a (Fin.snoc p.2 p.1)) b : Fin (N + 3) → X) :=
      (continuous_kernelChain k _).comp (Continuous.finSnoc (A := fun _ ↦ X)
        (Continuous.finCons (A := fun _ ↦ X) continuous_const
          (Continuous.finSnoc (A := fun _ ↦ X) continuous_snd continuous_fst)) continuous_const)
    rw [integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine integral_congr_ae (.of_forall fun c ↦ ?_)
    simp only [kernelChain_snoc]
    simp only [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_last]
    rw [integral_mul_const, ih c]

/-- **Integrating the interior points of a chain composes the kernel**, for a nonnegative kernel
and in `ℝ≥0∞`. -/
theorem lintegral_kernelChain_snoc_cons {k : C(X × X, ℝ)} (hk : ∀ p, 0 ≤ k p) (N : ℕ) (a b : X) :
    ∫⁻ y : Fin N → X, ENNReal.ofReal (kernelChain k (Fin.snoc (Fin.cons a y) b : Fin (N + 2) → X))
        ∂Measure.pi (fun _ ↦ μ) = ENNReal.ofReal (kernelPow μ k (N + 1) (a, b)) := by
  have hc : Continuous fun y : Fin N → X ↦
      kernelChain k (Fin.snoc (Fin.cons a y) b : Fin (N + 2) → X) :=
    (continuous_kernelChain k _).comp (Continuous.finSnoc (A := fun _ ↦ X)
      (Continuous.finCons (A := fun _ ↦ X) continuous_const continuous_id) continuous_const)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall fun _ ↦ kernelChain_nonneg hk _), integral_kernelChain_snoc_cons]

/-- The powers of a nonnegative kernel are nonnegative. -/
theorem kernelPow_nonneg {k : C(X × X, ℝ)} (hk : ∀ p, 0 ≤ k p) (n : ℕ) (p : X × X) :
    0 ≤ kernelPow μ k n p := by
  rcases n with _ | N
  · simp [kernelPow_zero]
  · rw [← integral_kernelChain_snoc_cons μ k N p.1 p.2]
    exact integral_nonneg fun _ ↦ kernelChain_nonneg hk _

/-- **Composition of a kernel around a cycle**: for a nonnegative continuous kernel `k`,
`j, j' ≥ 1` with `j + j' = n` and a measurable `g ≥ 0`, integrating the points of a closed chain
`x : ℤ/n → X`, weighted by `∏_t k(x_t, x_{t+1})`, composes the kernel along the two arcs from
`x_0` to `x_j` and back:
`∫ g(x_0, x_j) ∏_t k(x_t, x_{t+1}) dμ^n(x) = ∫∫ g(x, y) k^j(x, y) k^{j'}(y, x) dμ(x) dμ(y)`. -/
theorem lintegral_mul_prod_kernel_cycle {k : C(X × X, ℝ)} (hk : ∀ p, 0 ≤ k p) {n j j' : ℕ}
    [NeZero n] (hj : j ≠ 0) (hj' : j' ≠ 0) (hn : j + j' = n) {g : X × X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x : ZMod n → X, g (x 0, x (j : ZMod n)) * ∏ t, ENNReal.ofReal (k (x t, x (t + 1)))
        ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ p, g p * ENNReal.ofReal (kernelPow μ k j p * kernelPow μ k j' p.swap) ∂μ.prod μ := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  obtain ⟨J', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'
  subst hn
  -- the points of `ℤ/n` are the residues of `0, …, n - 1`
  let e : Fin (J.succ + J'.succ) ≃ ZMod (J.succ + J'.succ) :=
    { toFun i := (i : ℕ)
      invFun a := ⟨a.val, a.val_lt⟩
      left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
      right_inv a := ZMod.natCast_zmod_val a }
  -- the weight of the cycle is the product of the weights of its two arcs
  have hcyc (x : ZMod (J.succ + J'.succ) → X) :
      ∏ t, ENNReal.ofReal (k (x t, x (t + 1))) =
        ENNReal.ofReal (kernelChain k fun i : Fin (J.succ + 1) ↦ x (i : ℕ)) *
          ENNReal.ofReal (kernelChain k fun i : Fin (J'.succ + 1) ↦ x ((J.succ + i : ℕ))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hk _),
      ← e.prod_comp, Fin.prod_univ_add,
      ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ hk _), kernelChain, kernelChain]
    congr 2 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_ <;>
      simp [e, add_assoc]
  -- the cycle is its two marked points and the interior points of its two arcs
  have hsplit : Function.Bijective (Sum.elim (Fin.castAdd J'.succ) (Fin.natAdd J.succ)) := by
    convert finSumFinEquiv.bijective
    ext i
    cases i <;> simp
  have hφ := (measurePreserving_prodProdProdComm μ (Measure.pi fun _ : Fin J ↦ μ) μ
      (Measure.pi fun _ : Fin J' ↦ μ)).comp
    (((measurePreserving_piFinSuccAbove (fun _ : Fin J.succ ↦ μ) 0).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin J'.succ ↦ μ) 0)).comp
    ((measurePreserving_piSplit (fun _ : Fin (J.succ + J'.succ) ↦ μ) (e₁ := Fin.castAdd J'.succ)
      (e₂ := Fin.natAdd J.succ) hsplit).comp
      ((measurePreserving_piCongrLeft (fun _ : ZMod (J.succ + J'.succ) ↦ μ) e).symm _)))
  have hc₁ : Continuous fun q : (X × X) × ((Fin J → X) × (Fin J' → X)) ↦
      kernelChain k (Fin.snoc (Fin.cons q.1.1 q.2.1) q.1.2 : Fin (J + 2) → X) :=
    (continuous_kernelChain k _).comp (Continuous.finSnoc (A := fun _ ↦ X)
      (Continuous.finCons (A := fun _ ↦ X) (by fun_prop) (by fun_prop)) (by fun_prop))
  have hc₂ : Continuous fun q : (X × X) × ((Fin J → X) × (Fin J' → X)) ↦
      kernelChain k (Fin.snoc (Fin.cons q.1.2 q.2.2) q.1.1 : Fin (J' + 2) → X) :=
    (continuous_kernelChain k _).comp (Continuous.finSnoc (A := fun _ ↦ X)
      (Continuous.finCons (A := fun _ ↦ X) (by fun_prop) (by fun_prop)) (by fun_prop))
  set H : (X × X) × ((Fin J → X) × (Fin J' → X)) → ℝ≥0∞ := fun q ↦
    g q.1 *
      (ENNReal.ofReal (kernelChain k (Fin.snoc (Fin.cons q.1.1 q.2.1) q.1.2 : Fin (J + 2) → X)) *
        ENNReal.ofReal (kernelChain k (Fin.snoc (Fin.cons q.1.2 q.2.2) q.1.1 : Fin (J' + 2) → X)))
    with hHdef
  have hH : Measurable H :=
    (hg.comp measurable_fst).mul (hc₁.measurable.ennreal_ofReal.mul hc₂.measurable.ennreal_ofReal)
  refine (lintegral_congr fun x ↦ ?_).trans ((hφ.lintegral_comp hH).trans ?_)
  · have h0 : x (e (Fin.castAdd J'.succ 0)) = x 0 := by simp [e]
    have hj : x (e (Fin.natAdd J.succ 0)) = x (J.succ : ℕ) := by simp [e]
    have harc₁ : (Fin.snoc (Fin.cons (x 0) fun i : Fin J ↦ x (e (Fin.castAdd J'.succ i.succ)))
        (x (J.succ : ℕ)) : Fin (J + 2) → X) = fun i : Fin (J + 2) ↦ x (i : ℕ) := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
      · simp [e]
      · simp [e]
      · rw [Fin.snoc_castSucc, Fin.cons_succ]
        simp [e]
    have harc₂ : (Fin.snoc (Fin.cons (x (J.succ : ℕ)) fun i : Fin J' ↦
        x (e (Fin.natAdd J.succ i.succ))) (x 0) : Fin (J' + 2) → X) =
          fun i : Fin (J' + 2) ↦ x ((J.succ + i : ℕ)) := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
      · simp [e]
      · simp [e]
      · rw [Fin.snoc_castSucc, Fin.cons_succ]
        simp [e]
    rw [hcyc x, ← harc₁, ← harc₂, ← h0, ← hj]
    rfl
  · rw [lintegral_prod _ hH.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    have hm₁ : Measurable fun u : Fin J → X ↦
        ENNReal.ofReal (kernelChain k (Fin.snoc (Fin.cons p.1 u) p.2 : Fin (J + 2) → X)) :=
      ((continuous_kernelChain k _).comp (Continuous.finSnoc (A := fun _ ↦ X)
        (Continuous.finCons (A := fun _ ↦ X) continuous_const continuous_id)
          continuous_const)).measurable.ennreal_ofReal
    have hm₂ : Measurable fun v : Fin J' → X ↦
        ENNReal.ofReal (kernelChain k (Fin.snoc (Fin.cons p.2 v) p.1 : Fin (J' + 2) → X)) :=
      ((continuous_kernelChain k _).comp (Continuous.finSnoc (A := fun _ ↦ X)
        (Continuous.finCons (A := fun _ ↦ X) continuous_const continuous_id)
          continuous_const)).measurable.ennreal_ofReal
    have hm : Measurable fun y : (Fin J → X) × (Fin J' → X) ↦
        ENNReal.ofReal (kernelChain k (Fin.snoc (Fin.cons p.1 y.1) p.2 : Fin (J + 2) → X)) *
          ENNReal.ofReal (kernelChain k (Fin.snoc (Fin.cons p.2 y.2) p.1 : Fin (J' + 2) → X)) :=
      (hm₁.comp measurable_fst).mul (hm₂.comp measurable_snd)
    simp only [hHdef]
    rw [lintegral_const_mul _ hm,
      lintegral_prod_mul hm₁.aemeasurable hm₂.aemeasurable, lintegral_kernelChain_snoc_cons μ hk,
      lintegral_kernelChain_snoc_cons μ hk, ← ENNReal.ofReal_mul (kernelPow_nonneg μ hk _ _)]
    rfl

end MeasureTheory
