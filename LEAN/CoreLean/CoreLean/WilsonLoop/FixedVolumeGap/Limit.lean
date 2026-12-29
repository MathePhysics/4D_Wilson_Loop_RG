module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.Diagonal
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import CoreLean.WilsonLoop.FixedVolumeGap.Correlation
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.EReal.Basic

/-!
# The limiting Hamiltonian at fixed spatial volume, and convergence in `ℓ¹`

After the cutoff is removed, [FV] (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, after
`lem:trace`, fv:101–108) retains one basis vector `e_i` for each positive limiting singular value
and sets `H_R e_i = E_i e_i`, with the limiting energies `E_i`.  When all the limiting energies are
finite ([FV] `prop:squares`) this is the diagonal operator with the eigenvalues `E_0 ≤ E_1 ≤ ⋯` on
`ℓ²(ℕ)`, and its heat operators `e^{-t H_R}` are the diagonal operators with the eigenvalues
`e^{-t E_i}`.  The vacuum is `Ω = e_0` and `P = |Ω⟩⟨Ω|`.

## Main definitions

* `CoreLean.WilsonLoop.diagonalHeat E t`: `e^{-t H}` for `H e_i = E_i e_i`, `t ≥ 0`.
* `CoreLean.WilsonLoop.vacuumVector`: `Ω = e_0`.
* `CoreLean.WilsonLoop.TendstoL1 f l b`: the lists `f a` converge to `b` in `ℓ¹` along `l`.
* `CoreLean.WilsonLoop.IsGappedLimit e E`: the spectral clauses of [FV] `thm:main` for the limits
  `E` of the cutoff energies `e`.

## Main statements

* `CoreLean.WilsonLoop.correlationBound_diagonalHeat`: **the correlation bound** of [FV]
  `thm:main` for all bounded operators `A`, `B`: if `E_0 = 0` and `E_i ≥ m` for `i ≠ 0`, then
  `|ω(A* e^{-tH} B) - conj ω(A) ω(B)| ≤ e^{-m t} ‖(1 - P) A Ω‖ ‖(1 - P) B Ω‖`.
* `CoreLean.WilsonLoop.IsGappedLimit.mk'`: in this representation the gap and the correlation
  bound follow from the other spectral clauses.
-/

@[expose] public section

open Filter Topology

open scoped NNReal ENNReal InnerProductSpace

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- The eigenvalues `e^{-t E_i} ∈ (0, 1]` of the heat operator, as a bounded sequence. -/
def heatSymbol (E : ℕ → ℝ≥0) (t : ℝ≥0) : lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun i ↦ (Real.exp (-(t * E i)) : ℂ), memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨i, rfl⟩
    change ‖((Real.exp (-(t * E i)) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff,
      neg_nonpos]
    positivity⟩⟩

@[simp]
theorem heatSymbol_apply (E : ℕ → ℝ≥0) (t : ℝ≥0) (i : ℕ) :
    heatSymbol E t i = (Real.exp (-(t * E i)) : ℂ) :=
  rfl

/-- **The heat operator** `e^{-t H}` of the Hamiltonian `H e_i = E_i e_i` on `ℓ²(ℕ)`, for
`t ≥ 0`: the diagonal operator with the eigenvalues `e^{-t E_i}`. -/
def diagonalHeat (E : ℕ → ℝ≥0) (t : ℝ≥0) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonal 2 (heatSymbol E t)

/-- **The vacuum vector** `Ω = e_0`, the basis vector of the lowest energy. -/
def vacuumVector : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single 2 0 1

theorem inner_vacuumVector_left (f : lp (fun _ : ℕ ↦ ℂ) 2) : ⟪vacuumVector, f⟫_ℂ = f 0 := by
  simp [vacuumVector, lp.inner_single_left]

/-- `e^{-t H} Ω = Ω` when the vacuum has the energy `E_0 = 0`. -/
theorem diagonalHeat_vacuumVector {E : ℕ → ℝ≥0} (hE : E 0 = 0) (t : ℝ≥0) :
    diagonalHeat E t vacuumVector = vacuumVector := by
  simp [diagonalHeat, vacuumVector, lp.diagonal_single, hE]

/-- On the vectors orthogonal to the vacuum, `‖e^{-t H} f‖ ≤ e^{-m t} ‖f‖` if `E_i ≥ m` for
`i ≠ 0`. -/
theorem norm_diagonalHeat_le {E : ℕ → ℝ≥0} {m : ℝ≥0} (hm : ∀ i, i ≠ 0 → m ≤ E i) (t : ℝ≥0)
    {f : lp (fun _ : ℕ ↦ ℂ) 2} (hf : f 0 = 0) :
    ‖diagonalHeat E t f‖ ≤ Real.exp (-(m * t)) * ‖f‖ := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h := lp.norm_mono h2 (x := diagonalHeat E t f)
    (y := ((Real.exp (-(m * t)) : ℝ) : ℂ) • f) fun i ↦ by
      simp only [diagonalHeat, lp.diagonal_apply, heatSymbol_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rcases eq_or_ne i 0 with rfl | hi
      · simp [hf]
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm i hi) t.2
  rwa [lp.norm_const_smul h2, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h

theorem norm_vacuumVector : ‖vacuumVector‖ = 1 := by
  simp [vacuumVector, lp.norm_single]

/-- **The correlation bound** of [FV] `thm:main` (fv:61–64, proved at fv:845–847) for the heat
operator of the diagonal Hamiltonian, for all bounded operators: if the vacuum has the energy
`E_0 = 0` and every other level has `E_i ≥ m`, then `e^{-tH}` has the correlation bound with the
factor `e^{-mt}` in the vacuum.  [FV] states it for bounded interval operators; it holds for all
bounded operators. -/
theorem correlationBound_diagonalHeat {E : ℕ → ℝ≥0} (hE : E 0 = 0) {m : ℝ≥0}
    (hm : ∀ i, i ≠ 0 → m ≤ E i) (t : ℝ≥0) :
    CorrelationBound vacuumVector (diagonalHeat E t) (Real.exp (-(m * t))) :=
  correlationBound_of_apply_eq_self norm_vacuumVector (diagonalHeat_vacuumVector hE t)
    (fun f hf ↦ by
      rw [inner_vacuumVector_left] at hf ⊢
      simp [diagonalHeat, hf])
    fun f hf ↦ norm_diagonalHeat_le hm t (by rwa [← inner_vacuumVector_left])

/-! ### Convergence in `ℓ¹` -/

/-- **Convergence in `ℓ¹`** of the lists `f a : ι → ℝ≥0` to the summable list `b` along `l`:
`∑_i |f a i - b i| → 0`. -/
def TendstoL1 {α ι : Type*} (f : α → ι → ℝ≥0) (l : Filter α) (b : ι → ℝ≥0) : Prop :=
  Summable b ∧ Tendsto (fun a ↦ ∑' i, edist (f a i) (b i)) l (𝓝 0)

/-- Convergence in `ℓ¹` implies convergence of each entry. -/
theorem TendstoL1.tendsto_apply {α ι : Type*} {f : α → ι → ℝ≥0} {l : Filter α} {b : ι → ℝ≥0}
    (h : TendstoL1 f l b) (i : ι) : Tendsto (fun a ↦ f a i) l (𝓝 (b i)) :=
  (tendsto_iff_edist_tendsto_0).2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    h.2 (fun _ ↦ zero_le) fun a ↦ le_tsum (fun i ↦ edist (f a i) (b i)) i

/-- The limit in `ℓ¹` is the limit of the entries, `limUnder`. -/
theorem TendstoL1.limUnder_eq {α ι : Type*} {f : α → ι → ℝ≥0} {l : Filter α} [l.NeBot]
    {b : ι → ℝ≥0} (h : TendstoL1 f l b) : (fun i ↦ limUnder l fun a ↦ f a i) = b :=
  funext fun i ↦ (h.tendsto_apply i).limUnder_eq

/-! ### The spectral clauses of the limit -/

/-- **The spectral clauses of [FV] `thm:main`** for the energies `E` of the limiting Hamiltonian
`H e_i = E_i e_i` on `ℓ²(ℕ)`, as the limits of the cutoff energies `e K i` (fv:56–66): each
`e K i` tends to the finite `E i`, the levels are ordered, the heat operators are trace class at
all `t > 0`, `0` is a simple eigenvalue, `0 < m = E_1`, and the correlation bound holds with the
factor `e^{-m t}` in the vacuum `Ω = e_0`.  The last two clauses follow from the others in this
representation (`IsGappedLimit.mk'`). -/
structure IsGappedLimit (e : ℕ → ℕ → EReal) (E : ℕ → ℝ≥0) : Prop where
  /-- Each cutoff energy converges to a finite limit. -/
  tendsto_energies : ∀ i, Tendsto (fun K ↦ e K i) atTop (𝓝 ((E i : ℝ) : EReal))
  /-- The limiting energies are ordered: `E_0 ≤ E_1 ≤ ⋯`. -/
  monotone : Monotone E
  /-- The heat operators `e^{-tH}` are trace class for `t > 0`. -/
  isTraceClass_heat : ∀ t : ℝ≥0, 0 < t → (diagonalHeat E t).IsTraceClass
  /-- `0` is a simple eigenvalue: `E_i = 0` exactly for the vacuum `i = 0`. -/
  eq_zero_iff : ∀ i, E i = 0 ↔ i = 0
  /-- The mass gap `m = E_1` is positive. -/
  pos_one : 0 < E 1
  /-- The correlation bound with the factor `e^{-E_1 t}` in the vacuum. -/
  correlationBound : ∀ t : ℝ≥0,
    CorrelationBound vacuumVector (diagonalHeat E t) (Real.exp (-(E 1 * t)))

/-- **The spectral clauses from the convergence, the order, the trace class heat operators and the
simple vacuum**: the gap `0 < E_1` and the correlation bound (`correlationBound_diagonalHeat`)
follow. -/
theorem IsGappedLimit.mk' {e : ℕ → ℕ → EReal} {E : ℕ → ℝ≥0}
    (htend : ∀ i, Tendsto (fun K ↦ e K i) atTop (𝓝 ((E i : ℝ) : EReal))) (hmono : Monotone E)
    (htr : ∀ t : ℝ≥0, 0 < t → (diagonalHeat E t).IsTraceClass) (hzero : ∀ i, E i = 0 ↔ i = 0) :
    IsGappedLimit e E where
  tendsto_energies := htend
  monotone := hmono
  isTraceClass_heat := htr
  eq_zero_iff := hzero
  pos_one := pos_of_ne_zero fun h ↦ one_ne_zero ((hzero 1).1 h)
  correlationBound := correlationBound_diagonalHeat ((hzero 0).2 rfl)
    fun _ hi ↦ hmono (Nat.one_le_iff_ne_zero.2 hi)

end WilsonLoop

end CoreLean
