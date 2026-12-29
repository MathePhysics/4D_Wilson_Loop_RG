module

public import CoreLean.VanishingMoments
public import CoreLean.WilsonLoop.Core.Polarisation
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.HilbertSchmidt
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The symbols of decaying kernels at small momenta

A kernel `K` on the torus `(ℤ/n)^d` with exponential decay has the symbol
`K̂(p) = Σ_x K(x) e^{ip·x̃}`, where `x̃ ∈ (-n/2, n/2]^d` are the coordinates of the site `x`
(`ZMod.valMinAbs`) and `p` the momentum of a label (`momentum`, `planeWave`).  Expanding `e^{ip·x̃}`
to the second order expresses `K̂(p)` through the moments of the orders `0, 1, 2` of `K`, up to
`|p|_1³ C Σ_{v ∈ ℤ^d} |v|_∞³ e^{-δ|v|_∞} / 6`, uniformly in the size `n` of the torus.  This is the
computation of the third relation `S-eq:level-symbols` in the proof of Supplement
`S-prop:gaussian-total` ("The symbols"), for one entry of the matrix of symbols.

When the moments of the orders `0` and `1` vanish and those of the order `2` are those of the
tensor `β(δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} - 2δ_{μν}δ_{κλ})` (Core `eq:polarisation-moments`,
`polarisationTensor`), each up to `ε`, the symbol is `β(|p|² δ_{μν} - p_μ p_ν)` (`transverseSymbol`)
up to `(1 + |p|_1 + |p|_1²/2) ε + C|p|_1³ Σ_v |v|_∞³ e^{-δ|v|_∞} / 6`.

## Main definitions

* `CoreLean.WilsonLoop.expMoment d k δ`: `Σ_{v ∈ ℤ^d} |v|_∞^k e^{-δ|v|_∞}`.
* `CoreLean.WilsonLoop.IsExpDecay C δ K`: the decay `|K(x)| ≤ C e^{-δ|x̃|_∞}` of a kernel on the
  torus; `IsExpDecay.decay_liftKernel`, the bridge to upstream's `VanishingMoments.Decay`.
* `CoreLean.WilsonLoop.polarisationTensor μ ν κ λ`:
  `δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} - 2δ_{μν}δ_{κλ}` (Core `eq:polarisation-moments`).
* `CoreLean.WilsonLoop.transverseSymbol p`: the matrix `|p|² δ_{μν} - p_μ p_ν`, the symbol of the
  continuum form `|p ∧ c|²`.

## Main statements

* `summable_norm_pow_mul_exp_neg_norm`: `v ↦ |v|_∞^k e^{-δ|v|_∞}` is summable on `ℤ^d`.
* `sum_abs_mul_norm_pow_le_expMoment`: `Σ_x |K(x)| |x̃|_∞^k ≤ C Σ_v |v|_∞^k e^{-δ|v|_∞}` for a
  kernel with `|K(x)| ≤ C e^{-δ|x̃|_∞}`, uniformly in `n`.
* `abs_sum_mul_valMinAbs_mul_valMinAbs_le`: the second moments of such a kernel are at most
  `C Σ_v |v|_∞² e^{-δ|v|_∞}`.
* `norm_sum_mul_planeWave_sub_le`: the expansion of the symbol to the second order, with the
  remainder `Σ_x |K(x)| |p·x̃|³ / 6`.
* `norm_sum_mul_planeWave_sub_le_of_moments`: **the symbol of a decaying kernel with approximate
  moments**, the bound above.
* `neg_sum_polarisationTensor_div_two`: `-½ Σ_{κλ} p_κ p_λ T_{μνκλ} = |p|² δ_{μν} - p_μ p_ν`.
* `norm_transverseSymbol_le`: `‖|p|² - ppᵀ‖ ≤ 2d|p|²`.

## References

* Supplement, the proof of `S-prop:gaussian-total`, "The symbols".
* Core `prop:polarisation`(iv), `eq:polarisation-moments`.
-/

@[expose] public section

open Complex Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Exponential moments on `ℤ^d` -/

section Lattice

variable {d : ℕ}

/-- `|v|_∞ ≤ Π_i (1 + |v_i|)` on `ℤ^d`. -/
theorem norm_le_prod_one_add_abs (v : Fin d → ℤ) : ‖v‖ ≤ ∏ i, (1 + |(v i : ℝ)|) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Int.norm_eq_abs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc |(v i : ℝ)| ≤ (1 + |(v i : ℝ)|) * 1 := by linarith
    _ ≤ (1 + |(v i : ℝ)|) * ∏ j ∈ Finset.univ.erase i, (1 + |(v j : ℝ)|) :=
      mul_le_mul_of_nonneg_left (Finset.one_le_prod₀ fun j _ ↦ by simp) (by positivity)

/-- **The exponential moments on `ℤ^d` are finite**: `v ↦ |v|_∞^k e^{-δ|v|_∞}` is summable for
`δ > 0`.  It is at most `Π_i (1 + |v_i|)^k e^{-(δ/d)|v_i|}`, a product of summable functions of the
coordinates (upstream's `VanishingMoments.summable_pi_prod`,
`VanishingMoments.summable_abs_pow_exp`). -/
theorem summable_norm_pow_mul_exp_neg_norm (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun v : Fin d → ℤ ↦ ‖v‖ ^ k * Real.exp (-δ * ‖v‖) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Summable.of_finite
  set c := δ / d
  have hc : 0 < c := div_pos hδ (Nat.cast_pos.2 hd)
  have hg (t : ℤ) : (1 + |(t : ℝ)|) ^ k * Real.exp (-c * |(t : ℝ)|) ≤
      2 ^ k * (Real.exp (-c * |(t : ℝ)|) + |(t : ℝ)| ^ k * Real.exp (-c * |(t : ℝ)|)) := by
    rw [← one_add_mul, ← mul_assoc]
    gcongr
    rcases le_total |(t : ℝ)| 1 with h | h
    · calc (1 + |(t : ℝ)|) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ 2 ^ k * (1 + |(t : ℝ)| ^ k) := le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (by positivity))
    · calc (1 + |(t : ℝ)|) ^ k ≤ (2 * |(t : ℝ)|) ^ k := pow_le_pow_left₀ (by positivity)
            (by linarith) k
        _ ≤ 2 ^ k * (1 + |(t : ℝ)| ^ k) := by rw [mul_pow]; gcongr; linarith
  have hs : Summable fun t : ℤ ↦ (1 + |(t : ℝ)|) ^ k * Real.exp (-c * |(t : ℝ)|) :=
    Summable.of_nonneg_of_le (fun t ↦ by positivity) hg
      (((VanishingMoments.summable_exp_abs hc).add
        (VanishingMoments.summable_abs_pow_exp k hc)).mul_left _)
  refine Summable.of_nonneg_of_le (fun v ↦ by positivity) (fun v ↦ ?_)
    (VanishingMoments.summable_pi_prod d (fun _ t ↦ (1 + |(t : ℝ)|) ^ k *
      Real.exp (-c * |(t : ℝ)|)) (fun _ t ↦ by positivity) fun _ ↦ hs)
  rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Real.exp_sum]
  gcongr
  · exact norm_le_prod_one_add_abs v
  · rw [← Finset.mul_sum, neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div,
      div_le_iff₀ (Nat.cast_pos.2 hd), mul_assoc]
    gcongr
    calc ∑ i, |(v i : ℝ)| ≤ ∑ _i : Fin d, ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [← Int.norm_eq_abs]; exact norm_le_pi_norm v i
      _ = ‖v‖ * d := by simp [mul_comm]

variable (d) in
/-- **The exponential moment `Σ_{v ∈ ℤ^d} |v|_∞^k e^{-δ|v|_∞}`**, finite for `δ > 0`
(`summable_norm_pow_mul_exp_neg_norm`); for instance the sum `Σ_{n ∈ ℤ^4} |n|_∞³ e^{-δ_R|n|_∞}` of
the constant `C_R` in the proof of Supplement `S-prop:gaussian-total`, and the sum
`Σ_{n ∈ ℤ^4} |n|_∞² e^{-δ_4|n|_∞}` of the bound `C_b` of `S-lem:zero-order-family`. -/
def expMoment (k : ℕ) (δ : ℝ) : ℝ :=
  ∑' v : Fin d → ℤ, ‖v‖ ^ k * Real.exp (-δ * ‖v‖)

theorem expMoment_nonneg (k : ℕ) (δ : ℝ) : 0 ≤ expMoment d k δ :=
  tsum_nonneg fun _ ↦ by positivity

end Lattice

/-! ### Momenta -/

/-- **`|p|_1 ≤ √d |p|`** (Cauchy–Schwarz) on a finite index type. -/
theorem sum_abs_le_sqrt_card_mul_sqrt_sum_sq {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    ∑ i, |p i| ≤ √(Fintype.card ι) * √(∑ i, p i ^ 2) := by
  simpa [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ ↦ 1) fun i ↦ |p i|

/-- `|p|² ≤ dπ²` for `p ∈ [-π, π]^d`. -/
theorem sum_sq_le_of_abs_le_pi {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, |p i| ≤ Real.pi) :
    ∑ i, p i ^ 2 ≤ d * Real.pi ^ 2 := by
  calc ∑ i, p i ^ 2 ≤ ∑ _i : Fin d, Real.pi ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hp i) 2
    _ = d * Real.pi ^ 2 := by simp

/-! ### Kernels on the torus -/

section Torus

variable {d n : ℕ}

/-- **Exponential decay of a kernel on the torus** `(ℤ/n)^d`: `|K(x)| ≤ C e^{-δ|x̃|_∞}` at every
site, with the coordinates `x̃ ∈ (-n/2, n/2]^d` of `x` (`ZMod.valMinAbs`), the form of the decay of
the kernels of Core `prop:polarisation`(i) and `lem:action-coefficient`(ii).  The norm `|x̃|_∞` is
at most the distance of the torus, so this is the weakest of the usual forms.  On `ℤ^4` it gives
upstream's `VanishingMoments.Decay` of the kernel extended by zero
(`IsExpDecay.decay_liftKernel`). -/
def IsExpDecay (C δ : ℝ) (K : (Fin d → ZMod n) → ℝ) : Prop :=
  ∀ x, |K x| ≤ C * Real.exp (-δ * ‖fun i ↦ (x i).valMinAbs‖)

namespace IsExpDecay

variable {K : (Fin d → ZMod n) → ℝ} {C δ : ℝ}

/-- The constant of a decay bound is nonnegative. -/
theorem nonneg [NeZero n] (h : IsExpDecay C δ K) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h 0)) (Real.exp_pos _)

/-- A decay bound stays true with a larger constant and a smaller rate. -/
theorem mono [NeZero n] (h : IsExpDecay C δ K) {C' δ' : ℝ} (hC : C ≤ C') (hδ : δ' ≤ δ) :
    IsExpDecay C' δ' K := fun x ↦ by
  refine (h x).trans (mul_le_mul hC (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (h.nonneg.trans hC))
  exact mul_le_mul_of_nonneg_right (neg_le_neg hδ) (norm_nonneg _)

/-- **The bridge to upstream's decay on `ℤ^4`**: the kernel `Π_{μν}` of a function of the fields
of the torus, read at the integer points of `(-n/2, n/2]^4` and extended by zero (`liftKernel`),
has upstream's decay `VanishingMoments.Decay (δ/4) C`, in the norm `|z|_1 ≤ 4|z|_∞`. -/
theorem decay_liftKernel [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : (Fin 4 × (Fin 4 → ZMod n) → E) → ℝ} {μ ν : Fin 4}
    (h : IsExpDecay C δ (polarisationKernel F μ ν)) (hδ : 0 ≤ δ) :
    VanishingMoments.Decay (δ / 4) C (liftKernel F μ ν) := fun z ↦ by
  have hn1 : VanishingMoments.n1 z ≤ 4 * ‖z‖ := by
    calc VanishingMoments.n1 z ≤ ∑ _i : Fin 4, ‖z‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [← Int.norm_eq_abs]; exact norm_le_pi_norm z i
      _ = 4 * ‖z‖ := by simp
  have hexp : Real.exp (-δ * ‖z‖) ≤ Real.exp (-(δ / 4) * VanishingMoments.n1 z) :=
    Real.exp_le_exp.2 (by nlinarith)
  by_cases hz : z ∈ fundamentalBox 4 n
  · have hx : (fun i ↦ ((z i : ZMod n)).valMinAbs) = z :=
      funext fun i ↦ (ZMod.valMinAbs_spec _ _).2 ⟨rfl, mem_fundamentalBox.1 hz i⟩
    rw [Real.norm_eq_abs, liftKernel, Set.indicator_of_mem (Finset.mem_coe.2 hz)]
    refine (h _).trans ?_
    rw [hx]
    exact mul_le_mul_of_nonneg_left hexp h.nonneg
  · rw [liftKernel_eq_zero_of_notMem F μ ν hz, norm_zero]
    positivity [h.nonneg]

end IsExpDecay

variable [NeZero n]

/-- **A sum over the torus is at most the sum over `ℤ^d`** of a nonnegative summable function of the
coordinates `x̃ ∈ (-n/2, n/2]^d` (`fundamentalBox`). -/
theorem sum_le_tsum_valMinAbs {g : (Fin d → ℤ) → ℝ} (hg : ∀ v, 0 ≤ g v) (hs : Summable g) :
    ∑ x : Fin d → ZMod n, g (fun i ↦ (x i).valMinAbs) ≤ ∑' v, g v := by
  have h := hs.sum_le_tsum (fundamentalBox d n) fun v _ ↦ hg v
  rwa [fundamentalBox, Finset.sum_map] at h

/-- **The moments of a decaying kernel are bounded uniformly in the torus**: if
`|K(x)| ≤ C e^{-δ|x̃|_∞}`, then `Σ_x |K(x)| |x̃|_∞^k ≤ C Σ_{v ∈ ℤ^d} |v|_∞^k e^{-δ|v|_∞}`. -/
theorem sum_abs_mul_norm_pow_le_expMoment {K : (Fin d → ZMod n) → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hK : IsExpDecay C δ K) (k : ℕ) :
    ∑ x, |K x| * ‖fun i ↦ (x i).valMinAbs‖ ^ k ≤ C * expMoment d k δ := by
  have hC : 0 ≤ C := hK.nonneg
  calc ∑ x, |K x| * ‖fun i ↦ (x i).valMinAbs‖ ^ k
      ≤ ∑ x : Fin d → ZMod n, C * (‖fun i ↦ (x i).valMinAbs‖ ^ k *
          Real.exp (-δ * ‖fun i ↦ (x i).valMinAbs‖)) :=
        Finset.sum_le_sum fun x _ ↦ by
          calc |K x| * ‖fun i ↦ (x i).valMinAbs‖ ^ k ≤
              C * Real.exp (-δ * ‖fun i ↦ (x i).valMinAbs‖) * ‖fun i ↦ (x i).valMinAbs‖ ^ k :=
                mul_le_mul_of_nonneg_right (hK x) (by positivity)
            _ = _ := by ring
    _ = C * ∑ x : Fin d → ZMod n, ‖fun i ↦ (x i).valMinAbs‖ ^ k *
          Real.exp (-δ * ‖fun i ↦ (x i).valMinAbs‖) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * expMoment d k δ := mul_le_mul_of_nonneg_left
        (sum_le_tsum_valMinAbs (fun _ ↦ by positivity)
          (summable_norm_pow_mul_exp_neg_norm k hδ)) hC

/-- **The second moments of a decaying kernel are bounded uniformly in the torus**, for a kernel
with values in any normed space: if `‖K(x)‖ ≤ C e^{-δ|x̃|_∞}`, then
`‖Σ_x x̃_κ x̃_λ K(x)‖ ≤ C Σ_{v ∈ ℤ^d} |v|_∞² e^{-δ|v|_∞}` (for the coefficient `β`, the bound `C_b`
of Supplement `S-lem:zero-order-family` and the proof of [WL] `prop:coefficients`(i)). -/
theorem norm_sum_valMinAbs_mul_valMinAbs_smul_le {W : Type*} [SeminormedAddCommGroup W]
    [NormedSpace ℝ W] {K : (Fin d → ZMod n) → W} {C δ : ℝ} (hδ : 0 < δ)
    (hK : IsExpDecay C δ fun x ↦ ‖K x‖) (κ l : Fin d) :
    ‖∑ x, (((x κ).valMinAbs : ℝ) * (x l).valMinAbs) • K x‖ ≤ C * expMoment d 2 δ := by
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun x _ ↦ ?_).trans (sum_abs_mul_norm_pow_le_expMoment hδ hK 2))
  have h (i : Fin d) : |((x i).valMinAbs : ℝ)| ≤ ‖fun i ↦ (x i).valMinAbs‖ := by
    rw [← Int.norm_eq_abs]
    exact norm_le_pi_norm (fun i ↦ (x i).valMinAbs) i
  rw [norm_smul, Real.norm_eq_abs, abs_norm, abs_mul, mul_comm, sq]
  gcongr
  exacts [h κ, h l]

/-- **The second moments of a decaying kernel are bounded uniformly in the torus**: if
`|K(x)| ≤ C e^{-δ|x̃|_∞}`, then `|Σ_x K(x) x̃_κ x̃_λ| ≤ C Σ_{v ∈ ℤ^d} |v|_∞² e^{-δ|v|_∞}`, the real
case of `norm_sum_valMinAbs_mul_valMinAbs_smul_le`. -/
theorem abs_sum_mul_valMinAbs_mul_valMinAbs_le {K : (Fin d → ZMod n) → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hK : IsExpDecay C δ K) (κ l : Fin d) :
    |∑ x, K x * ((x κ).valMinAbs * (x l).valMinAbs)| ≤ C * expMoment d 2 δ := by
  simpa [mul_comm (K _)] using
    norm_sum_valMinAbs_mul_valMinAbs_smul_le hδ (fun x ↦ (abs_norm (K x)).trans_le (hK x)) κ l

/-- `|p|² ≤ dπ²` at the momenta of the torus, `|p_i| ≤ π` (`sum_sq_le_of_abs_le_pi`). -/
theorem sum_momentum_sq_le (q : Fin d → ZMod n) : ∑ i, momentum q i ^ 2 ≤ d * Real.pi ^ 2 :=
  sum_sq_le_of_abs_le_pi (abs_momentum_le q)

/-- The second moments `Σ_x Π_{μν}(x) x̃_κ x̃_λ` of a kernel (`polarisationMoment`), written as the
sums of `norm_sum_mul_planeWave_sub_le`. -/
theorem polarisationMoment_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : (Fin d × (Fin d → ZMod n) → E) → ℝ) (μ ν κ l : Fin d) :
    polarisationMoment F μ ν κ l =
      ∑ x, polarisationKernel F μ ν x * ((x κ).valMinAbs * (x l).valMinAbs) := by
  simp only [polarisationMoment, smul_eq_mul, mul_comm]

omit [NeZero n] in
/-- `|p·x̃| ≤ |p|_1 |x̃|_∞`. -/
theorem abs_sum_mul_valMinAbs_le (p : Fin d → ℝ) (x : Fin d → ZMod n) :
    |∑ i, p i * (x i).valMinAbs| ≤ (∑ i, |p i|) * ‖fun i ↦ (x i).valMinAbs‖ := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  gcongr
  rw [← Int.norm_eq_abs]
  exact norm_le_pi_norm (fun i ↦ (x i).valMinAbs) i

/-- **The expansion of the symbol of a kernel to the second order**: with the momentum `p` of the
label `q` and the moments `M_0 = Σ_x K(x)`, `M_κ = Σ_x K(x) x̃_κ`, `M_{κλ} = Σ_x K(x) x̃_κ x̃_λ`,
`|Σ_x K(x) e^{ip·x̃} - (M_0 + i Σ_κ p_κ M_κ - ½ Σ_{κλ} p_κ p_λ M_{κλ})| ≤ Σ_x |K(x)| |p·x̃|³ / 6`
(`Real.norm_exp_I_mul_ofReal_sub_quadratic_le`). -/
theorem norm_sum_mul_planeWave_sub_le (K : (Fin d → ZMod n) → ℝ) (q : Fin d → ZMod n) :
    ‖∑ x, (K x : ℂ) * planeWave q x -
        (((∑ x, K x : ℝ) : ℂ) + I * ((∑ κ, momentum q κ * ∑ x, K x * (x κ).valMinAbs : ℝ) : ℂ) -
          ((∑ κ, ∑ l, momentum q κ * momentum q l *
            ∑ x, K x * ((x κ).valMinAbs * (x l).valMinAbs) : ℝ) : ℂ) / 2)‖ ≤
      (∑ x, |K x| * |∑ i, momentum q i * (x i).valMinAbs| ^ 3) / 6 := by
  set t : (Fin d → ZMod n) → ℝ := fun x ↦ ∑ i, momentum q i * (x i).valMinAbs
  have hpw (x : Fin d → ZMod n) : planeWave q x = cexp (I * (t x : ℂ)) := by
    rw [planeWave_apply_eq_exp]
  have h1 : ∑ κ, momentum q κ * ∑ x, K x * (x κ).valMinAbs = ∑ x, K x * t x := by
    simp only [t, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
    ring
  have h2 : ∑ κ, ∑ l, momentum q κ * momentum q l *
      ∑ x, K x * ((x κ).valMinAbs * (x l).valMinAbs) = ∑ x, K x * t x ^ 2 := by
    have hx (x : Fin d → ZMod n) : K x * t x ^ 2 = ∑ κ, ∑ l, momentum q κ * momentum q l *
        (K x * ((x κ).valMinAbs * (x l).valMinAbs)) := by
      simp only [t]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp only [hx, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_comm
  rw [h1, h2]
  have e : ∑ x, (K x : ℂ) * planeWave q x - (((∑ x, K x : ℝ) : ℂ) +
      I * ((∑ x, K x * t x : ℝ) : ℂ) - ((∑ x, K x * t x ^ 2 : ℝ) : ℂ) / 2) =
      ∑ x, (K x : ℂ) * (cexp (I * (t x : ℂ)) - (1 + I * (t x : ℂ) - (t x : ℂ) ^ 2 / 2)) := by
    simp only [hpw, mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum,
      Finset.sum_div]
    congr 1
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    · exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [e, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_quadratic_le (t x))
    (abs_nonneg _)

/-- **The symbol of a decaying kernel with approximate moments** (the proof of Supplement
`S-prop:gaussian-total`, "The symbols", the third relation `S-eq:level-symbols`, for one entry):
if `|K(x)| ≤ C e^{-δ|x̃|_∞}` and the moments of the orders `0`, `1`, `2` of `K` are `0`, `0` and
`A_{κλ}` up to `ε`, then at the momentum `p` of every label
`|Σ_x K(x) e^{ip·x̃} + ½ Σ_{κλ} p_κ p_λ A_{κλ}| ≤ (1 + |p|_1 + |p|_1²/2) ε + C |p|_1³ S / 6`, with
`S = Σ_{v ∈ ℤ^d} |v|_∞³ e^{-δ|v|_∞}` (`expMoment`), uniformly in the size of the torus. -/
theorem norm_sum_mul_planeWave_sub_le_of_moments {K : (Fin d → ZMod n) → ℝ} {C δ ε : ℝ}
    {A : Fin d → Fin d → ℝ} (hδ : 0 < δ) (hK : IsExpDecay C δ K)
    (h0 : |∑ x, K x| ≤ ε) (h1 : ∀ κ, |∑ x, K x * (x κ).valMinAbs| ≤ ε)
    (h2 : ∀ κ l, |∑ x, K x * ((x κ).valMinAbs * (x l).valMinAbs) - A κ l| ≤ ε)
    (q : Fin d → ZMod n) :
    ‖∑ x, (K x : ℂ) * planeWave q x +
        ((∑ κ, ∑ l, momentum q κ * momentum q l * A κ l : ℝ) : ℂ) / 2‖ ≤
      (1 + ∑ i, |momentum q i| + (∑ i, |momentum q i|) ^ 2 / 2) * ε +
        C * (∑ i, |momentum q i|) ^ 3 * expMoment d 3 δ / 6 := by
  set p := momentum q
  set s := ∑ i, |p i|
  have hs : 0 ≤ s := by positivity
  have hε : 0 ≤ ε := (abs_nonneg _).trans h0
  -- the moments
  set M₀ := ∑ x, K x
  set M₁ : ℝ := ∑ κ, p κ * ∑ x, K x * (x κ).valMinAbs
  set M₂ : ℝ := ∑ κ, ∑ l, p κ * p l * ∑ x, K x * ((x κ).valMinAbs * (x l).valMinAbs)
  set A₂ : ℝ := ∑ κ, ∑ l, p κ * p l * A κ l
  have hM₁ : |M₁| ≤ s * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun κ _ ↦ by rw [abs_mul]; gcongr; exact h1 κ
  have hM₂ : |M₂ - A₂| ≤ s ^ 2 * ε := by
    have e : M₂ - A₂ = ∑ κ, ∑ l, p κ * p l *
        (∑ x, K x * ((x κ).valMinAbs * (x l).valMinAbs) - A κ l) := by
      simp only [M₂, A₂, ← Finset.sum_sub_distrib, mul_sub]
    calc |M₂ - A₂| ≤ ∑ κ, ∑ l, |p κ| * |p l| * ε := by
          rw [e]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun κ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
          rw [abs_mul, abs_mul]
          gcongr
          exact h2 κ l
      _ = s ^ 2 * ε := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun κ _ ↦ by rw [Finset.sum_mul]
  -- the remainder
  have hR : (∑ x, |K x| * |∑ i, p i * (x i).valMinAbs| ^ 3) / 6 ≤
      C * s ^ 3 * expMoment d 3 δ / 6 := by
    gcongr
    calc ∑ x, |K x| * |∑ i, p i * (x i).valMinAbs| ^ 3
        ≤ ∑ x, s ^ 3 * (|K x| * ‖fun i ↦ (x i).valMinAbs‖ ^ 3) :=
          Finset.sum_le_sum fun x _ ↦ by
            rw [mul_left_comm, ← mul_pow]
            gcongr
            exact abs_sum_mul_valMinAbs_le p x
      _ = s ^ 3 * ∑ x, |K x| * ‖fun i ↦ (x i).valMinAbs‖ ^ 3 := (Finset.mul_sum _ _ _).symm
      _ ≤ s ^ 3 * (C * expMoment d 3 δ) :=
          mul_le_mul_of_nonneg_left (sum_abs_mul_norm_pow_le_expMoment hδ hK 3) (by positivity)
      _ = C * s ^ 3 * expMoment d 3 δ := by ring
  have hT := (norm_sum_mul_planeWave_sub_le K q).trans hR
  have e : ∑ x, (K x : ℂ) * planeWave q x + (A₂ : ℂ) / 2 =
      (∑ x, (K x : ℂ) * planeWave q x - ((M₀ : ℂ) + I * (M₁ : ℂ) - (M₂ : ℂ) / 2)) +
        ((M₀ : ℂ) + I * (M₁ : ℂ) - ((M₂ - A₂ : ℝ) : ℂ) / 2) := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hlin : ‖(M₀ : ℂ) + I * (M₁ : ℂ) - ((M₂ - A₂ : ℝ) : ℂ) / 2‖ ≤ ε + s * ε + s ^ 2 * ε / 2 := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact h0
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hM₁
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      gcongr
  linarith

end Torus

/-! ### The tensor of the moments and its symbol -/

section Tensor

variable {d : ℕ}

/-- **The tensor of the second moments** `δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} - 2δ_{μν}δ_{κλ}` of Core
`eq:polarisation-moments` (the form of upstream's `Polarisation.polarisation_moments`). -/
def polarisationTensor (μ ν κ l : Fin d) : ℝ :=
  (if μ = κ ∧ ν = l then 1 else 0) + (if μ = l ∧ ν = κ then 1 else 0) -
    2 * (if μ = ν ∧ κ = l then 1 else 0)

/-- **The transverse symbol** `|p|² δ_{μν} - p_μ p_ν`: the symbol of the form `|p ∧ c|²` of the
continuum action, the matrix `-½ Σ_{κλ} p_κ p_λ T_{μνκλ}` of the tensor `polarisationTensor`
(`neg_sum_polarisationTensor_div_two`). -/
def transverseSymbol (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun μ ν ↦ (((if μ = ν then ∑ i, p i ^ 2 else 0) - p μ * p ν : ℝ) : ℂ)

@[simp]
theorem transverseSymbol_apply (p : Fin d → ℝ) (μ ν : Fin d) :
    transverseSymbol p μ ν = (((if μ = ν then ∑ i, p i ^ 2 else 0) - p μ * p ν : ℝ) : ℂ) :=
  rfl

@[simp]
theorem transverseSymbol_zero : transverseSymbol (0 : Fin d → ℝ) = 0 := by
  ext μ ν
  simp

/-- `-½ Σ_{κλ} p_κ p_λ T_{μνκλ} = |p|² δ_{μν} - p_μ p_ν`. -/
theorem neg_sum_polarisationTensor_div_two (p : Fin d → ℝ) (μ ν : Fin d) :
    -(∑ κ, ∑ l, p κ * p l * polarisationTensor μ ν κ l) / 2 =
      (if μ = ν then ∑ i, p i ^ 2 else 0) - p μ * p ν := by
  have hδ (a b : Fin d) : ∑ κ, ∑ l, p κ * p l * (if a = κ ∧ b = l then 1 else 0) = p a * p b := by
    simp only [mul_ite, mul_one, mul_zero, ite_and]
    rw [Finset.sum_eq_single a (fun κ _ h ↦ by simp [Ne.symm h]) (by simp)]
    simp
  have hδ' (a b : Fin d) : ∑ κ, ∑ l, p κ * p l * (if a = l ∧ b = κ then 1 else 0) = p a * p b := by
    rw [Finset.sum_comm, ← hδ a b]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [polarisationTensor, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hδ, hδ']
  split_ifs with h
  · subst h
    simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [sq, ← Finset.sum_mul]
    ring
  · simp [h]

/-- `|(|p|² δ_{μν} - p_μ p_ν)| ≤ 2|p|_∞^2 ≤ 2|p|²`, entrywise. -/
theorem norm_transverseSymbol_apply_le (p : Fin d → ℝ) (μ ν : Fin d) :
    ‖transverseSymbol p μ ν‖ ≤ 2 * ∑ i, p i ^ 2 := by
  have hμ : p μ ^ 2 ≤ ∑ i, p i ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (p i)) (Finset.mem_univ μ)
  have hν : p ν ^ 2 ≤ ∑ i, p i ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (p i)) (Finset.mem_univ ν)
  have hpq : |p μ * p ν| ≤ ∑ i, p i ^ 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (p μ), abs_nonneg (p ν), sq_abs (p μ), sq_abs (p ν),
      two_mul_le_add_sq |p μ| |p ν|]
  rw [transverseSymbol_apply, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    linarith
  · simp only [abs_zero, zero_add]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (p i)]

/-- `‖|p|² - ppᵀ‖ ≤ 2d|p|²` in the operator norm. -/
theorem norm_transverseSymbol_le (p : Fin d → ℝ) :
    ‖transverseSymbol p‖ ≤ 2 * d * ∑ i, p i ^ 2 := by
  refine (l2_opNorm_le_of_norm_apply_le _ (norm_transverseSymbol_apply_le p)).trans_eq ?_
  simp [Real.sqrt_mul_self (Nat.cast_nonneg d)]
  ring

end Tensor

end CoreLean.WilsonLoop
