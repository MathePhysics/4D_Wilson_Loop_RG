module

public import CoreLean.MeanTransports
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Exponential

@[expose] public section

/-!
# The mean of elements of the gauge group — `lem:group-mean`, the clause on `G`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:group-mean`(i)) sets
`ϱ_m = min{2^{-10}, r_G/8}`, with the number `r_G` of `lem:logarithm`(ii), and defines the mean
`m({𝐖_i}) = e^{iZ} 𝐖_1` of invertible matrices with `𝐖_i 𝐖_1⁻¹ = e^{iY_i}`, `‖Y_i‖ ≤ 2ϱ_m`, as the
solution of `∑_i log(𝐖_i 𝐖⁻¹) = 0` with `‖Z‖ ≤ 4ϱ_m`.  `lem:group-mean` says, among other things:
"If all `𝐖_i` lie in `G` and `‖𝐖_i 𝐖_1⁻¹ - id‖ ≤ ϱ_m`, then the condition holds with `Y_i ∈ 𝔤`,
and the mean lies in `G`."  This file proves that clause with the explicit radius `ϱ_m` of the
Core, for every number `r = r_G` as in `lem:logarithm`(ii) (`CoreLean.GaugeGroup.IsLogRadius`),
and also on the Core's whole domain `‖Y_i‖ ≤ 2ϱ_m` of the mean.

## Main definitions

* `CoreLean.GaugeGroup.meanRadiusOf r`: the Core's `ϱ_m = min{2^{-10}, r/8}` for `r_G = r`.

## Main statements

* `CoreLean.GaugeGroup.IsLogRadius.psi_mem_lie`: `Ψ(X, Y) ∈ 𝔤` for `X, Y ∈ 𝔤` with
  `‖X‖ + ‖Y‖ ≤ r_G` (the proof of `lem:group-mean`).
* `CoreLean.GaugeGroup.IsLogRadius.meanV_mem_lie`, `CoreLean.GaugeGroup.IsLogRadius.mean_mem`: for
  exponents `Y_i ∈ 𝔤` with `‖Y_i‖ ≤ M`, `512 M ≤ 1` and `3M ≤ r_G`, the exponent of the mean lies in
  `𝔤` and the mean of elements of `G` lies in `G`.
* `CoreLean.GaugeGroup.IsLogRadius.mean_mem_of_norm_logM_le`: the mean of elements of `G` lies in
  `G` on the Core's domain `‖Y_i‖ ≤ 2ϱ_m` of `def:group-mean`(i);
  `CoreLean.GaugeGroup.IsLogRadius.exps_mem_lie_of_norm_sub_one_le`,
  `CoreLean.GaugeGroup.IsLogRadius.mean_mem_of_norm_sub_one_le`: on `‖𝐖_i 𝐖_1⁻¹ - 1‖ ≤ ϱ_m` the
  exponents lie in `𝔤` and satisfy the condition, and the mean lies in `G`, the clause of
  `lem:group-mean`.

## Implementation notes

* **The constants.**  The Core bounds `‖e^{iY} e^{-iZ} - 1‖ ≤ e^{6ϱ_m} - 1 ≤ r_G` for
  `‖Y‖ + ‖Z‖ ≤ 6ϱ_m`; for `Y, Z ∈ 𝔤` the exponentials are unitary and
  `‖e^{iY} e^{-iZ} - 1‖ ≤ ‖Y‖ + ‖Z‖` (`NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint`), so
  that `3M ≤ r_G` (at `M = 2ϱ_m`: `6ϱ_m ≤ r_G`) suffices.
* **The mean** is upstream's `CoreLean.MeanTransports.mean Y 𝐖₁ = e^{i V(Y)} 𝐖₁`, with the
  exponent `CoreLean.MeanTransports.meanV` chosen in the ball `‖V‖ ≤ 1/256`, unique there for
  `‖Y_i‖ ≤ 1/512 = 2 · 2^{-10}`; the fixed point in `𝔤` is found by upstream's
  `CoreLean.GroupMean.fixed_exists` on the closed set `𝔤` (`CoreLean.GaugeGroup.LieInput`).
* **The reference element** `𝐖₁` of the family statements is any element of `G`, not necessarily
  one of the `𝐖_i` (the Core's `𝐖_1`).
* Upstream's `CoreLean.GroupMean.psi_mem_lie`, `CoreLean.GroupMean.group_mean_lie` and
  `CoreLean.RelativeAverage.G_radius` state the same with radii that exist but are not named.

## References

* Core, `def:group-mean`(i), `lem:group-mean`, `lem:logarithm`(i)–(iii), `lem:product`.
-/

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace GaugeGroup

variable {G : GaugeGroup N} {r : ℝ}

namespace IsLogRadius

/-- **`Ψ(X, Y) ∈ 𝔤` for small `X, Y ∈ 𝔤`** (Core, the proof of `lem:group-mean`, "Elements of
`G`"): `e^{iX} e^{iY}` is an element of `G` within `‖X‖ + ‖Y‖ ≤ r_G` of `1`, so that
`Ψ(X, Y) = (1/i) log(e^{iX} e^{iY}) ∈ 𝔤` (`lem:logarithm`(ii)). -/
theorem psi_mem_lie (hr : G.IsLogRadius r) {X Y : Mat} (hX : X ∈ G.lie) (hY : Y ∈ G.lie)
    (h : ‖X‖ + ‖Y‖ ≤ r) : psi X Y ∈ G.lie := by
  have hnorm {A : Mat} (hA : A ∈ G.lie) : ‖((expU (Complex.I • A) : GLN) : Mat) - 1‖ ≤ ‖A‖ := by
    rw [expU_val, ← CoreLean.norm_I_smul A]
    exact NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint
      (Complex.I_smul_mem_skewAdjoint_iff_isSelfAdjoint.2 hA.1)
  set W := expU (Complex.I • X) * expU (Complex.I • Y)
  have hW : W ∈ G.carrier := G.carrier.mul_mem (expU_I_smul_mem hX) (expU_I_smul_mem hY)
  have hW₁ : ‖(W : Mat) - 1‖ ≤ r :=
    (LatticePaths.norm_mul_sub_one_le (G.unitary _ (expU_I_smul_mem hX))).trans
      ((add_le_add (hnorm hX) (hnorm hY)).trans h)
  obtain ⟨A, hA, -, -, hlog, -⟩ := hr.chart W hW hW₁
  have e : psi X Y = A := by
    rw [psi_eq_Log, ← expU_val, ← expU_val, ← Units.val_mul, hlog, smul_smul,
      inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  exact e ▸ hA

/-- **The exponent of the mean of elements of `G` lies in `𝔤`** (Core, `lem:group-mean`, "Elements
of `G`"): if `Y_i ∈ 𝔤`, `‖Y_i‖ ≤ M`, `512 M ≤ 1` and `3M ≤ r_G`, then the map `T` of the proof
maps the ball `‖Z‖ ≤ 2M` of `𝔤` into itself (`psi_mem_lie`), its fixed point lies in `𝔤`, and it
is the exponent `MeanTransports.meanV Y` of the mean, by the uniqueness. -/
theorem meanV_mem_lie (hG : G.LieInput) (hr : G.IsLogRadius r) {n : ℕ} (hn : 0 < n)
    {Y : Fin n → Mat} {M : ℝ} (hY : ∀ i, Y i ∈ G.lie) (hYM : ∀ i, ‖Y i‖ ≤ M)
    (hM : 512 * M ≤ 1) (hMr : 3 * M ≤ r) : MeanTransports.meanV Y ∈ G.lie := by
  have hM₀ := GroupMean.M_nonneg hn Y M hYM
  have hTC : ∀ Z ∈ G.lie, ‖Z‖ ≤ 2 * M → GroupMean.T Y Z ∈ G.lie := fun Z hZ hZn ↦ by
    have hsum : ∑ i, (Y i + GroupMean.Phi (Y i) (-Z)) ∈ G.lie := by
      refine Finset.sum_induction _ (· ∈ G.lie) (fun _ _ ha hb ↦ hG.add_mem _ ha _ hb)
        G.zero_mem_lie fun i _ ↦ ?_
      have e : Y i + GroupMean.Phi (Y i) (-Z) = psi (Y i) (-Z) + Z := by
        unfold GroupMean.Phi
        abel
      rw [e]
      refine hG.add_mem _ (hr.psi_mem_lie (hY i) (G.neg_mem_lie hZ) ?_) _ hZ
      rw [norm_neg]
      linarith [hYM i]
    unfold GroupMean.T
    rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact G.smul_mem_lie hsum _
  obtain ⟨Z, hZ, hZn, hfix⟩ :=
    GroupMean.fixed_exists hn Y M hYM hM G.lie hG.isClosed_lie G.zero_mem_lie hTC
  rwa [← MeanTransports.meanV_unique hn (fun i ↦ (hYM i).trans (by linarith)) (by linarith)
    ((GroupMean.sum_psi_eq_zero_iff hn Y Z).2 hfix)]

/-- **The mean of elements of `G` lies in `G`** (Core, `lem:group-mean`): for exponents `Y_i ∈ 𝔤`
with `‖Y_i‖ ≤ M`, `512 M ≤ 1` and `3M ≤ r_G`, and `𝐖₁ ∈ G`, the mean `e^{iV(Y)} 𝐖₁` of the
`e^{iY_i} 𝐖₁` lies in `G`. -/
theorem mean_mem (hG : G.LieInput) (hr : G.IsLogRadius r) {n : ℕ} (hn : 0 < n)
    {Y : Fin n → Mat} {M : ℝ} (hY : ∀ i, Y i ∈ G.lie) (hYM : ∀ i, ‖Y i‖ ≤ M)
    (hM : 512 * M ≤ 1) (hMr : 3 * M ≤ r) {W₁ : GLN} (hW₁ : W₁ ∈ G.carrier) :
    MeanTransports.mean Y W₁ ∈ G.carrier :=
  G.carrier.mul_mem (expU_I_smul_mem (hr.meanV_mem_lie hG hn hY hYM hM hMr)) hW₁

end IsLogRadius

/-! ### The radius of the mean -/

/-- **The radius of the mean** of the Core, `ϱ_m = min{2^{-10}, r_G/8}` (`def:group-mean`(i)), for
the number `r_G = r` of `lem:logarithm`(ii). -/
def meanRadiusOf (r : ℝ) : ℝ := min (1 / 1024) (r / 8)

/-- The radius of the mean is at most `2^{-10}`. -/
theorem meanRadiusOf_le_inv_1024 (r : ℝ) : meanRadiusOf r ≤ 1 / 1024 := min_le_left _ _

/-- The radius of the mean is at most `r_G/8`. -/
theorem meanRadiusOf_le_div_eight (r : ℝ) : meanRadiusOf r ≤ r / 8 := min_le_right _ _

/-- The radius of the mean grows with `r_G`. -/
theorem meanRadiusOf_mono {r r' : ℝ} (h : r ≤ r') : meanRadiusOf r ≤ meanRadiusOf r' :=
  min_le_min_left _ (by linarith)

/-- The radius of the mean is positive. -/
theorem meanRadiusOf_pos (hr : 0 < r) : 0 < meanRadiusOf r :=
  lt_min (by norm_num) (by positivity)

namespace IsLogRadius

/-- **The mean of elements of `G` on the Core's domain of the mean** (Core, `def:group-mean`(i),
`lem:group-mean`): if `𝐖_i, 𝐖₁ ∈ G`, the quotients `𝐖_i 𝐖₁⁻¹` lie in the domain `‖· - 1‖ < 1` of
the logarithm series, and their exponents `Y_i = (1/i) log 𝐖_i 𝐖₁⁻¹` satisfy the condition
`‖Y_i‖ ≤ 2ϱ_m` of `def:group-mean`(i), `ϱ_m = min{2^{-10}, r_G/8}`, then `Y_i ∈ 𝔤` and the mean
lies in `G`. -/
theorem mean_mem_of_norm_logM_le (hG : G.LieInput) (hr : G.IsLogRadius r) {n : ℕ} (hn : 0 < n)
    {W : Fin n → GLN} {W₁ : GLN} (hW : ∀ i, W i ∈ G.carrier) (hW₁ : W₁ ∈ G.carrier)
    (hq : ∀ i, ‖((W i * W₁⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hY : ∀ i, ‖(1 / Complex.I : ℂ) • LogM ((W i * W₁⁻¹ : GLN) : Mat)‖ ≤ 2 * meanRadiusOf r) :
    MeanTransports.mean (fun i ↦ (1 / Complex.I : ℂ) • LogM ((W i * W₁⁻¹ : GLN) : Mat)) W₁ ∈
      G.carrier := by
  have hρ := meanRadiusOf_le_inv_1024 r
  have hρ₈ := meanRadiusOf_le_div_eight r
  have hr₀ := hr.pos
  refine hr.mean_mem hG hn (fun i ↦ ?_) hY (by linarith) (by linarith) hW₁
  refine hr.smul_logM_mem_lie_of_norm_le (G.carrier.mul_mem (hW i) (G.carrier.inv_mem hW₁))
    (hq i) ?_
  set y := ‖(1 / Complex.I : ℂ) • LogM ((W i * W₁⁻¹ : GLN) : Mat)‖
  have hy₀ : 0 ≤ y := norm_nonneg _
  have hy : y ≤ 2 * meanRadiusOf r := hY i
  have h := Real.abs_exp_sub_one_le (x := y) (by rw [abs_of_nonneg hy₀]; linarith)
  rw [abs_of_nonneg hy₀] at h
  linarith [le_abs_self (Real.exp y - 1)]

/-- **The exponent of a quotient within `ϱ_m` of `1`** (Core, `lem:group-mean`: "If all `𝐖_i` lie
in `G` and `‖𝐖_i 𝐖_1⁻¹ - id‖ ≤ ϱ_m`, then the condition holds with `Y_i ∈ 𝔤`"): for `W ∈ G` (the
quotient `𝐖_i 𝐖_1⁻¹`) with `‖W - 1‖ ≤ ϱ_m = min{2^{-10}, r_G/8}`, the exponent
`Y = (1/i) log W` lies in `𝔤`, satisfies the condition `‖Y‖ ≤ 2ϱ_m` of `def:group-mean`(i) (indeed
`‖Y‖ ≤ (π/2) ϱ_m`, `norm_smul_logM_le`), and `e^{iY} = W`. -/
theorem exps_mem_lie_of_norm_sub_one_le (hr : G.IsLogRadius r) {W : GLN} (hW : W ∈ G.carrier)
    (hq : ‖(W : Mat) - 1‖ ≤ meanRadiusOf r) :
    (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie ∧
      ‖(1 / Complex.I : ℂ) • LogM (W : Mat)‖ ≤ 2 * meanRadiusOf r ∧
      expU (Complex.I • (1 / Complex.I : ℂ) • LogM (W : Mat)) = W := by
  have hρ := meanRadiusOf_le_inv_1024 r
  have hρ₈ := meanRadiusOf_le_div_eight r
  have hr₀ := hr.pos
  have hq₀ := norm_nonneg ((W : Mat) - 1)
  have hWr : ‖(W : Mat) - 1‖ ≤ r := hq.trans (by linarith)
  refine ⟨hr.smul_logM_mem_lie hW hWr, (hr.norm_smul_logM_le hW hWr).trans ?_, Units.ext ?_⟩
  · nlinarith [Real.pi_le_four]
  · rw [expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul,
      exp_LogM (hq.trans_lt (by linarith))]

/-- **The mean of elements of `G` lies in `G`** (Core, `lem:group-mean`: "If all `𝐖_i` lie in `G`
and `‖𝐖_i 𝐖_1⁻¹ - id‖ ≤ ϱ_m`, then ... the mean lies in `G`"), with the Core's radius
`ϱ_m = min{2^{-10}, r_G/8}`: the exponents satisfy the condition of `def:group-mean`(i)
(`exps_mem_lie_of_norm_sub_one_le`), so that `mean_mem_of_norm_logM_le` applies. -/
theorem mean_mem_of_norm_sub_one_le (hG : G.LieInput) (hr : G.IsLogRadius r) {n : ℕ} (hn : 0 < n)
    {W : Fin n → GLN} {W₁ : GLN} (hW : ∀ i, W i ∈ G.carrier) (hW₁ : W₁ ∈ G.carrier)
    (hq : ∀ i, ‖((W i * W₁⁻¹ : GLN) : Mat) - 1‖ ≤ meanRadiusOf r) :
    MeanTransports.mean (fun i ↦ (1 / Complex.I : ℂ) • LogM ((W i * W₁⁻¹ : GLN) : Mat)) W₁ ∈
      G.carrier :=
  hr.mean_mem_of_norm_logM_le hG hn hW hW₁
    (fun i ↦ (hq i).trans_lt ((meanRadiusOf_le_inv_1024 r).trans_lt (by norm_num)))
    fun i ↦ (hr.exps_mem_lie_of_norm_sub_one_le
      (G.carrier.mul_mem (hW i) (G.carrier.inv_mem hW₁)) (hq i)).2.1

end IsLogRadius

end GaugeGroup

end CoreLean
