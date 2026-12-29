module

public import CoreLean.WilsonLoop.Core.FibreSymbolSeqComp
public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.CompSeq
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiLpColumn
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCell

/-!
# The composite of a sequence of symbols: fibres and bounds

The symbol of the composite `T_{j-1} ⋯ T_0` of the steps between the levels of a tower is the
composite `seqComp` of the symbols of the steps (`HasFibreSymbol.seqComp`; the existence statement
`exists_hasFibreSymbol_seqComp` does not name it). If the symbols of the steps are contractions, so
is that of the composite, and its derivative on the periodic parts of the Bloch fields is at most
the sum of those of the steps: there is no product of the constants of the levels.

## Main statements

* `norm_cellL_seqComp_le`, `differentiableAt_and_norm_fderiv_phaseTwist_seqComp_le`: the bounds.
* `MomentumPeriodic.seqComp`, `Continuous.seqComp`: the composite is periodic and continuous.
* `HasFibreSymbol.seqComp`: it is the symbol of the composite.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-eq:linear-setting`.
-/

@[expose] public section

open Filter Finset Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

section Bound

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {E V : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V] (e : RealForm E V)
  {D : ℕ → Type*} [∀ i, Fintype (D i)] {σ : ∀ i, Q → (D i → V) →ₗ[ℂ] (D (i + 1) → V)}
  {x : ∀ i, D i → StrongDual ℝ Q} {b : ℕ → ℝ} {p : Q}

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- A composite of contractions is a contraction. -/
theorem norm_cellL_seqComp_le : ∀ {j : ℕ}, (∀ i < j, ‖e.cellL e (σ i p)‖ ≤ 1) →
    ‖e.cellL e (seqComp (fun i ↦ σ i p) j)‖ ≤ 1
  | 0, _ => by
    rw [seqComp_zero, RealForm.cellL_id]
    exact ContinuousLinearMap.norm_id_le
  | j + 1, h => by
    rw [seqComp_succ, RealForm.cellL_comp (e' := e)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (h j j.lt_succ_self)).trans
        (norm_cellL_seqComp_le fun i hi ↦ h i (hi.trans j.lt_succ_self)))

/-- On the periodic parts of the fields the composite of the steps is a composite. -/
theorem phaseTwist_cellL_seqComp_succ (j : ℕ) :
    (phaseTwist (x (j + 1)) (x 0) fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) (j + 1))) =
      fun p ↦ phaseTwist (x (j + 1)) (x j) (fun p ↦ e.cellL e (σ j p)) p ∘L
        phaseTwist (x j) (x 0) (fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j)) p := by
  rw [← phaseTwist_comp]
  simp only [seqComp_succ, RealForm.cellL_comp (e' := e)]

theorem phaseTwist_cellL_seqComp_zero :
    (phaseTwist (x 0) (x 0) fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) 0)) =
      fun _ ↦ .id ℂ _ := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ ?_
  rw [phaseTwist_apply, seqComp_zero, RealForm.cellL_id]
  exact LinearIsometryEquiv.symm_apply_apply _ _

/-- **The derivative of a composite of contractions on the periodic parts of the fields** is at most
the sum of the bounds of the derivatives. -/
theorem differentiableAt_and_norm_fderiv_phaseTwist_seqComp_le (u : Q) {j : ℕ}
    (h1 : ∀ i < j, ‖e.cellL e (σ i p)‖ ≤ 1)
    (h2 : ∀ i < j, DifferentiableAt ℝ
      (phaseTwist (x (i + 1)) (x i) fun p ↦ e.cellL e (σ i p)) p)
    (h3 : ∀ i < j,
      ‖fderiv ℝ (phaseTwist (x (i + 1)) (x i) fun p ↦ e.cellL e (σ i p)) p u‖ ≤ b i) :
    DifferentiableAt ℝ
      (phaseTwist (x j) (x 0) fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j)) p ∧
    ‖fderiv ℝ (phaseTwist (x j) (x 0) fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j)) p u‖ ≤
      ∑ i ∈ range j, b i := by
  have h := differentiableAt_and_norm_fderiv_seq_comp_le (𝕜 := ℝ) (𝕜' := ℂ) (r := 1) (b := b)
    (C := fun i ↦ PiLp 2 fun _ : D i ↦ e.WithInner)
    (T := fun j ↦ phaseTwist (x j) (x 0) fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j))
    (τ := fun i ↦ phaseTwist (x (i + 1)) (x i) fun p ↦ e.cellL e (σ i p)) (p := p) (j := j)
    (phaseTwist_cellL_seqComp_zero e) (phaseTwist_cellL_seqComp_succ e) u
    (fun i hi ↦ (norm_phaseTwist).trans_le (h1 i hi)) h2 fun i hi ↦ by simpa using h3 i hi
  exact ⟨h.1, by simpa using h.2.2⟩

/-- **The bounds of a composite of steps in the `ℓ¹` norms of the cells**, on the periodic parts of
the fields: if the steps are bounded by `r` and their derivatives by `r b_i`, the composite of `j`
steps is bounded by `r^j` and its derivative by `r^j Σ_{i<j} b_i`. -/
theorem norm_columnL_phaseTwist_seqComp_le {r : ℝ} (u : Q) {j : ℕ}
    (h1 : ∀ i < j, ‖PiLp.columnL
      (phaseTwist (x (i + 1)) (x i) (fun p ↦ e.cellL e (σ i p)) p)‖ ≤ r)
    (h2 : ∀ i < j, DifferentiableAt ℝ
      (phaseTwist (x (i + 1)) (x i) fun p ↦ e.cellL e (σ i p)) p)
    (h3 : ∀ i < j, ‖PiLp.columnL
      (fderiv ℝ (phaseTwist (x (i + 1)) (x i) fun p ↦ e.cellL e (σ i p)) p u)‖ ≤ r * b i) :
    let S := phaseTwist (x j) (x 0) fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j)
    DifferentiableAt ℝ S p ∧ ‖PiLp.columnL (S p)‖ ≤ r ^ j ∧
      ‖PiLp.columnL (fderiv ℝ S p u)‖ ≤ r ^ j * ∑ i ∈ range j, b i := by
  have h := differentiableAt_and_norm_fderiv_seq_comp_le (𝕜 := ℝ) (𝕜' := ℂ) (r := r) (b := b)
    (C := fun i ↦ PiLp 1 fun _ : D i ↦ e.WithInner)
    (T := fun j p ↦ PiLp.columnL
      (phaseTwist (x j) (x 0) (fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j)) p))
    (τ := fun i p ↦ PiLp.columnL
      (phaseTwist (x (i + 1)) (x i) (fun p ↦ e.cellL e (σ i p)) p)) (p := p) (j := j)
    (by simp only [phaseTwist_cellL_seqComp_zero e, PiLp.columnL_id])
    (fun i ↦ by simp only [phaseTwist_cellL_seqComp_succ e i, PiLp.columnL_comp]) u
    h1 (fun i hi ↦ differentiableAt_columnL_iff.2 (h2 i hi))
    fun i hi ↦ by rw [fderiv_columnL_apply]; exact h3 i hi
  exact ⟨differentiableAt_columnL_iff.1 h.1, h.2.1, by rw [← fderiv_columnL_apply]; exact h.2.2⟩

end Bound

section Regularity

variable {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {D : ℕ → Type*}
  {σ : ∀ i, EuclideanSpace ℝ (Fin d) → (D i → V) →ₗ[ℂ] (D (i + 1) → V)}

/-- A composite of periodic symbols is periodic. -/
theorem MomentumPeriodic.seqComp (hσ : ∀ i, MomentumPeriodic (σ i)) :
    ∀ j, MomentumPeriodic fun p ↦ WilsonLoop.seqComp (fun i ↦ σ i p) j
  | 0 => fun _ _ _ ↦ rfl
  | j + 1 => fun ℓ hℓ p ↦ by
    have h := MomentumPeriodic.seqComp hσ j ℓ hℓ p
    simp only [seqComp_succ, hσ j ℓ hℓ p, h]

open scoped LinearMap.ModuleTopology in
/-- A composite of continuous symbols is continuous. -/
theorem _root_.Continuous.seqComp [Module.Finite ℂ V] [∀ i, Finite (D i)]
    (hσ : ∀ i, Continuous (σ i)) :
    ∀ j, Continuous fun p ↦ WilsonLoop.seqComp (fun i ↦ σ i p) j
  | 0 => continuous_const
  | j + 1 => (hσ j).linearMap_comp (Continuous.seqComp hσ j)

end Regularity

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ m, NeZero (K m)]
  {E₀ V₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [AddCommGroup V₀]
  [Module ℂ V₀] {D : ℕ → Type*}
  {X : α → ℕ → Type*} [∀ m i, AddAction (Fin d → ZMod (K m)) (X m i)]

/-- **The symbol of a composite of steps is the composite of their symbols**, `seqComp` of the
symbols (`exists_hasFibreSymbol_seqComp`, with the symbol). -/
theorem HasFibreSymbol.seqComp (e₀ : RealForm E₀ V₀) {k : ℕ}
    {c : ∀ m i, i ≤ k → FundamentalChart (Fin d → ZMod (K m)) (D i) (X m i)}
    {T : ∀ m i, (PiLp 2 fun _ : X m i ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : X m (i + 1) ↦ E₀)}
    (hT : ∀ᶠ m in l, ∀ i < k, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m i)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m (i + 1))) (T m i))
    {σ : ∀ i, EuclideanSpace ℝ (Fin d) → (D i → V₀) →ₗ[ℂ] (D (i + 1) → V₀)}
    (hσ : ∀ i (hi : i < k), HasFibreSymbol l (fun m ↦ c m i hi.le) (fun m ↦ c m (i + 1) hi)
      (fun m ↦ (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2) (T m i))
      (σ i)) : ∀ j (hj : j ≤ k),
      HasFibreSymbol l (fun m ↦ c m 0 (Nat.zero_le k)) (fun m ↦ c m j hj)
        (fun m ↦ (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2)
          (WilsonLoop.seqComp (T m) j)) fun p ↦ WilsonLoop.seqComp (fun i ↦ σ i p) j
  | 0, _ => by
    simpa only [seqComp_zero, RealForm.extendHom_self, RealForm.extend_id] using
      HasFibreSymbol.id l fun m ↦ c m 0 (Nat.zero_le k)
  | j + 1, hj => by
    have := (HasFibreSymbol.seqComp e₀ hT hσ j (Nat.le_of_succ_le hj)).comp (hσ j hj) <|
      hT.mono fun m hm ↦ (isIntertwiningMap_seqComp
        (ρ := fun i ↦ translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m i))
        fun i hi ↦ hm i (hi.trans_le (Nat.le_of_succ_le hj))).extendHom_translationL2 e₀ e₀
    simpa only [seqComp_succ, RealForm.extendHom_comp _ (RealForm.piLp (fun _ : X _ j ↦ e₀) 2)]
      using this

end CoreLean.WilsonLoop
