module

public import CoreLean.UnitLatticeIVIso

/-!
# The mean of group elements does not depend on its base — `lem:group-mean`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:group-mean`(i)) defines the mean
`m({𝐖_i}) = e^{iZ} 𝐖_1` of matrices with `𝐖_i 𝐖_1⁻¹ = e^{iY_i}`, `‖Y_i‖` small, by
`∑_i log(𝐖_i 𝐖⁻¹) = 0`, and `lem:group-mean` says that it "does not depend on the order of the
elements".  Its proof shows that the map `T` of the fixed-point equation is symmetric in the `Y_i`,
which covers the reorderings that keep the base `𝐖_1`.  Upstream's `MeanTransports.mean_family_eq`
covers the change of the base, under `‖Y_i‖ < 2^{-10}` relative to both bases.  This file proves
the change of the base on the Core's whole domain, and from the smallness at one base only.

**Both bases, `‖Y^a_i‖, ‖Y^b_i‖ ≤ 2ϱ_m = 2^{-9}`.**  The exponents relative to `𝐖_b` are
`Y^b_i = Ψ(Y^a_i, -Y^a_b)` (`MeanTransports.expsRel_eq_psi`).  The mean `e^{iV_a} 𝐖_a` relative
to `𝐖_a` is `e^{iZ} 𝐖_b` with `Z = Ψ(V_a, -Y^a_b)`, `‖Z‖ ≤ 2^{-7}`, which solves the equation of
the `Y^b_i` (`GroupMean.psi_psi_neg_psi`, the right invariance of `Ψ(·, -·)`); so does `V_b`; and
the map `T` of the `Y^b_i` contracts on the ball `‖Z‖ ≤ 1/32` with the constant
`256 · 2^{-9} = 1/2` (`GroupMean.fixed_unique_of_lt`).

**One base, `‖Y^a_i‖ ≤ ϱ_m = 2^{-10}`.**  Then `‖Y^b_i‖ ≤ 2^{-9} + 2^{-12}`
(`MeanTransports.norm_expsRel_le_of_base`), more than the `2^{-9}` of upstream's existence theorem
(`512 M ≤ 1`), but the existence is not needed: `‖Z‖ ≤ 7 · 2^{-11} < 2^{-8}`, so `Z` lies in the
ball of `meanV`, where the solution is unique as soon as `256 M < 1`
(`MeanTransports.meanV_unique_of_lt`), here `256 (2^{-9} + 2^{-12}) = 9/16`.

## Main statements

* `CoreLean.GroupMean.norm_T_sub_T_le`, `CoreLean.GroupMean.fixed_unique_of_lt`: the map `T` of
  the exponents `Y_i`, `‖Y_i‖ ≤ M ≤ 1/32`, is Lipschitz with the constant `256 M` on the ball
  `‖Z‖ ≤ 1/32`; for `256 M < 1` it has at most one fixed point there.
* `CoreLean.MeanTransports.meanV_unique_of_lt`, `CoreLean.MeanTransports.mean_unique_of_lt`: the
  uniqueness of the mean in the ball `‖Z‖ ≤ 1/256` for exponents `‖Y_i‖ ≤ M`, `256 M < 1`.
* `CoreLean.GroupMean.psi_neg_eq_of_expU_mul_right`, `CoreLean.GroupMean.psi_psi_neg_psi`:
  `Ψ(X, -Z)` depends only on `e^{iX} (e^{iZ})⁻¹`; hence
  `Ψ(Ψ(A, B), -Ψ(C, B)) = Ψ(A, -C)` for `‖A‖ + ‖B‖, ‖C‖ + ‖B‖ < log 2`.
* `CoreLean.MeanTransports.expsRel_eq_psi`, `CoreLean.MeanTransports.norm_expsRel_le_of_base`,
  `CoreLean.MeanTransports.norm_sub_one_lt_of_norm_expsRel_le`: the exponents and the quotients
  relative to another base.
* `CoreLean.MeanTransports.mean_base_change_of_norm_expsRel_le_both`,
  `CoreLean.MeanTransports.mean_family_eq_of_norm_expsRel_le_both`: the base change and the
  matching of two families on the Core's domain `‖Y_i‖ ≤ 2^{-9}` at both bases (generalising
  upstream's `mean_base_change`, `mean_family_eq`).
* `CoreLean.MeanTransports.mean_base_change_of_norm_expsRel_le`,
  `CoreLean.MeanTransports.mean_family_eq_of_norm_expsRel_le`: the same from the smallness
  `‖Y^a_i‖ ≤ 2^{-10}` relative to one base.
* `CoreLean.RelativeAverage.trans_eq_of_bij_of_norm_expsG_le`,
  `CoreLean.RelativeAverage.trans_eq_of_bij_of_goodAt`,
  `CoreLean.RetainedSmallField.SignedPerm.trans_config_of_goodAt`: the transports of
  `def:group-mean`(ii) of two matched families of paths, and the transports carried by the
  isometries of the torus, from `GoodAt` at the source only (upstream's `trans_eq_of_bij` and
  `trans_config` ask it at both sides).

## Implementation notes

* **The radii.**  The one-sided statements ask `‖Y^a_i‖ ≤ 2^{-10} = ϱ_m`, the radius of
  upstream's `GoodAt` (with `≤` in the place of its `<`).  From one base on the Core's whole
  domain `‖Y^a_i‖ ≤ 2ϱ_m = 2^{-9}` the argument does not close: `‖Z‖` is only bounded by `2^{-7}`,
  outside the ball `1/256` of `meanV`, and `256 max_i ‖Y^b_i‖` by `5/4`.  With the condition at
  both bases it closes there, since then `V_b` exists in the ball `1/256 ⊂ 1/32` and the
  contraction constant is `1/2`.
* **At `ϱ = 2^{-10}` from one base** the exponents relative to `𝐖_b` may exceed `2ϱ_m`, outside
  the domain of `def:group-mean`(i) at `𝐖_b`; there the mean relative to `𝐖_b` is upstream's
  `mean`, extended beyond that domain by the choice in `meanV`.
* **No condition of the logarithm at the second base.**  The quotients
  `𝐖_i 𝐖_b⁻¹ = e^{iY^a_i} e^{-iY^a_b}` lie in the domain of the logarithm series by themselves
  (`norm_sub_one_lt_of_norm_expsRel_le`), and `log(e^{iA} e^{-iB}) = iΨ(A, -B)` holds as an
  identity of the series (`log_quot`).
* `fixed_unique_of_lt` is upstream's `fixed_unique` with the contraction constant `256 M < 1` in the
  place of `512 M ≤ 1`, and on the ball of radius `1/32` in the place of `2M`.

## References

* Core, `def:group-mean`, `lem:group-mean` ("does not depend on the order"), `lem:product`, and the
  remark after `def:grid-maps` (the permuted grid maps carry the mean transports).
-/

@[expose] public section

open NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The uniqueness of the fixed point under the contraction `256 M < 1` -/

namespace GroupMean

variable {n : ℕ}

/-- **The map `T` is Lipschitz with the constant `C_Ψ M`** on the ball `‖Z‖ ≤ 1/32`, for exponents
`‖Y_i‖ ≤ M ≤ 1/32` (`eq:product-lipschitz`, the proof of `lem:group-mean`). -/
theorem norm_T_sub_T_le (hn : 0 < n) (Y : Fin n → Mat) {M : ℝ} (hYM : ∀ i, ‖Y i‖ ≤ M)
    (hM : M ≤ 1 / 32) {Z Z' : Mat} (hZ : ‖Z‖ ≤ 1 / 32) (hZ' : ‖Z'‖ ≤ 1 / 32) :
    ‖T Y Z - T Y Z'‖ ≤ 256 * M * ‖Z - Z'‖ := by
  have hterm : ∀ i, ‖Phi (Y i) (-Z) - Phi (Y i) (-Z')‖ ≤ 256 * M * ‖Z - Z'‖ := fun i => by
    have h := Phi_lip ((hYM i).trans hM) (Y := -Z') (Y' := -Z) (by rwa [norm_neg])
      (by rwa [norm_neg])
    rw [show -Z - -Z' = -(Z - Z') by abel, norm_neg] at h
    exact h.trans (by gcongr; exact hYM i)
  have e : T Y Z - T Y Z' = ((n : ℂ)⁻¹) • ∑ i, (Phi (Y i) (-Z) - Phi (Y i) (-Z')) := by
    rw [T, T, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ => by abel
  rw [e, norm_inv_smul hn]
  have hs : ‖∑ i, (Phi (Y i) (-Z) - Phi (Y i) (-Z'))‖ ≤ n * (256 * M * ‖Z - Z'‖) :=
    (norm_sum_le _ _).trans <| by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ)⁻¹ * ‖∑ i, (Phi (Y i) (-Z) - Phi (Y i) (-Z'))‖
      ≤ (n : ℝ)⁻¹ * (n * (256 * M * ‖Z - Z'‖)) := by gcongr
    _ = 256 * M * ‖Z - Z'‖ := by field_simp

/-- **The fixed point is unique under the contraction `C_Ψ M < 1`**: for exponents `‖Y_i‖ ≤ M`
with `256 M < 1`, the map `T` has at most one fixed point in the ball `‖Z‖ ≤ 1/32`
(`lem:group-mean`, uniqueness; upstream's `fixed_unique` asks `512 M ≤ 1` and the ball `2M`). -/
theorem fixed_unique_of_lt (hn : 0 < n) (Y : Fin n → Mat) {M : ℝ} (hYM : ∀ i, ‖Y i‖ ≤ M)
    (hM : 256 * M < 1) {Z Z' : Mat} (hZ : ‖Z‖ ≤ 1 / 32) (hZ' : ‖Z'‖ ≤ 1 / 32) (h : T Y Z = Z)
    (h' : T Y Z' = Z') : Z = Z' := by
  have hc := norm_T_sub_T_le hn Y hYM (by linarith) hZ hZ'
  rw [h, h'] at hc
  have h0 : ‖Z - Z'‖ = 0 := by nlinarith [norm_nonneg (Z - Z')]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-! ### The right invariance of `Ψ(·, -·)` -/

/-- **`Ψ(X, -Z)` depends only on `e^{iX} (e^{iZ})⁻¹`**: if `e^{iX'} = e^{iX} g` and
`e^{iZ'} = e^{iZ} g`, then `Ψ(X', -Z') = Ψ(X, -Z)`.  No smallness is needed: both sides are
`(1/i) log` of the same matrix (`log_quot`). -/
theorem psi_neg_eq_of_expU_mul_right {X Z X' Z' : Mat} (g : GLN)
    (hX : expU (Complex.I • X') = expU (Complex.I • X) * g)
    (hZ : expU (Complex.I • Z') = expU (Complex.I • Z) * g) : psi X' (-Z') = psi X (-Z) := by
  refine smul_right_injective Mat Complex.I_ne_zero ?_
  dsimp only
  rw [← MeanTransports.log_quot, ← MeanTransports.log_quot, MeanTransports.expU_I_neg,
    MeanTransports.expU_I_neg, hX, hZ, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- **The right invariance of `Ψ(·, -·)`**: `Ψ(Ψ(A, B), -Ψ(C, B)) = Ψ(A, -C)` for
`‖A‖ + ‖B‖ < log 2` and `‖C‖ + ‖B‖ < log 2` (`e^{iΨ(A, B)} = e^{iA} e^{iB}`, `lem:product`). -/
theorem psi_psi_neg_psi {A B C : Mat} (hA : ‖A‖ + ‖B‖ < Real.log 2)
    (hC : ‖C‖ + ‖B‖ < Real.log 2) : psi (psi A B) (-psi C B) = psi A (-C) :=
  psi_neg_eq_of_expU_mul_right (expU (Complex.I • B)) (LatticeKappa.expU_mul_expU hA).symm
    (LatticeKappa.expU_mul_expU hC).symm

end GroupMean

/-! ### The mean under the contraction `256 M < 1` -/

namespace MeanTransports

open GroupMean

variable {n : ℕ}

/-- **The exponent of the mean is unique in its ball under `C_Ψ M < 1`**: for exponents
`‖Y_i‖ ≤ M` with `256 M < 1`, every solution `V` of `∑_i Ψ(Y_i, -V) = 0` with `‖V‖ ≤ 1/256` is
`meanV Y` (`lem:group-mean`, uniqueness).  Upstream's `meanV_unique` asks `‖Y_i‖ ≤ 1/512`, under
which the solution also exists. -/
theorem meanV_unique_of_lt (hn : 0 < n) {Y : Fin n → Mat} {M : ℝ} (hYM : ∀ i, ‖Y i‖ ≤ M)
    (hM : 256 * M < 1) {V : Mat} (hV : ‖V‖ ≤ 1 / 256) (h : ∑ i, psi (Y i) (-V) = 0) :
    V = meanV Y := by
  have hfix := (sum_psi_eq_zero_iff hn Y V).1 h
  have hex : ∃ V : Mat, ‖V‖ ≤ 1 / 256 ∧ T Y V = V := ⟨V, hV, hfix⟩
  have e : meanV Y = hex.choose := by
    unfold meanV
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [e]
  exact fixed_unique_of_lt hn Y hYM hM (by linarith) (by linarith [hex.choose_spec.1]) hfix
    hex.choose_spec.2

/-- **The mean is unique among `e^{iZ} 𝐖_1`, `‖Z‖ ≤ 1/256`, under `C_Ψ M < 1`** (`lem:group-mean`,
uniqueness; upstream's `mean_unique` asks `‖Y_i‖ ≤ 1/512`). -/
theorem mean_unique_of_lt (hn : 0 < n) {Y : Fin n → Mat} {M : ℝ} (hYM : ∀ i, ‖Y i‖ ≤ M)
    (hM : 256 * M < 1) (W₁ : GLN) {Z : Mat} (hZ : ‖Z‖ ≤ 1 / 256)
    (h : ∑ i, LogM (((expU (Complex.I • Y i) * W₁) * (expU (Complex.I • Z) * W₁)⁻¹ : GLN) :
      Mat) = 0) :
    Z = meanV Y := by
  simp only [quotient, log_quot] at h
  rw [← Finset.smul_sum, smul_eq_zero] at h
  exact meanV_unique_of_lt hn hYM hM hZ (h.resolve_left Complex.I_ne_zero)

/-! ### The exponents relative to another base -/

/-- `e^{iY^a_i} 𝐖_a = 𝐖_i` when the quotient `𝐖_i 𝐖_a⁻¹` lies in the domain of the logarithm
series. -/
lemma expU_expsRel_mul {W : Fin n → GLN} {a i : Fin n}
    (h : ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    expU (Complex.I • expsRel W a i) * W a = W i := by
  rw [expsRel, expU_I_log h, inv_mul_cancel_right]

/-- **The exponents relative to another base**: if the quotients by `𝐖_a` of `𝐖_i` and `𝐖_b` lie in
the domain of the logarithm series, then `Y^b_i = Ψ(Y^a_i, -Y^a_b)`, since
`𝐖_i 𝐖_b⁻¹ = e^{iY^a_i} e^{-iY^a_b}` (`log_quot`; no smallness is needed). -/
theorem expsRel_eq_psi {W : Fin n → GLN} {a : Fin n} (b i : Fin n)
    (hi : ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1) (hb : ‖((W b * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    expsRel W b i = psi (expsRel W a i) (-expsRel W a b) := by
  have e : W i * (W b)⁻¹ =
      expU (Complex.I • expsRel W a i) * expU (Complex.I • -expsRel W a b) := by
    rw [← expU_expsRel_mul hi, ← expU_expsRel_mul hb, quotient]
  rw [expsRel, e, log_quot, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

/-- **The exponents relative to another base are small**: if the exponents relative to `𝐖_a` are
at most `ϱ ≤ 1/32`, those relative to any member `𝐖_b` are at most `2ϱ + C_Ψ ϱ²`
(`norm_psi_le'`); for `ϱ = 2^{-10}` this is `2^{-9} + 2^{-12}`. -/
theorem norm_expsRel_le_of_base {W : Fin n → GLN} {a : Fin n}
    (hWa : ∀ i, ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1) {ρ : ℝ}
    (hYa : ∀ i, ‖expsRel W a i‖ ≤ ρ) (hρ : ρ ≤ 1 / 32) (b i : Fin n) :
    ‖expsRel W b i‖ ≤ 2 * ρ + 256 * ρ ^ 2 := by
  rw [expsRel_eq_psi b i (hWa i) (hWa b)]
  refine (LatticeKappa.norm_psi_le' ((hYa i).trans hρ)
    (by rw [norm_neg]; exact (hYa b).trans hρ)).trans ?_
  rw [norm_neg]
  have := mul_le_mul (hYa i) (hYa b) (norm_nonneg _) ((norm_nonneg _).trans (hYa i))
  nlinarith [hYa i, hYa b]

/-- **The quotients by another base lie in the domain of the logarithm series**: if the exponents
relative to `𝐖_a` are at most `1/32`, then `‖𝐖_i 𝐖_b⁻¹ - 1‖ < 1` for every member `𝐖_b`
(`𝐖_i 𝐖_b⁻¹ = e^{iΨ(Y^a_i, -Y^a_b)}`, `lem:product`, `lem:chart`). -/
theorem norm_sub_one_lt_of_norm_expsRel_le {W : Fin n → GLN} {a : Fin n}
    (hWa : ∀ i, ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1) (hYa : ∀ i, ‖expsRel W a i‖ ≤ 1 / 32)
    (b i : Fin n) : ‖((W i * (W b)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
  have hl := Real.log_two_gt_d9
  have hab : ‖expsRel W a i‖ + ‖-expsRel W a b‖ < Real.log 2 := by
    rw [norm_neg]; linarith [hYa i, hYa b]
  have e : W i * (W b)⁻¹ = expU (Complex.I • psi (expsRel W a i) (-expsRel W a b)) := by
    rw [← LatticeKappa.expU_mul_expU hab, ← expU_expsRel_mul (hWa i),
      ← expU_expsRel_mul (hWa b), quotient]
  have hY := norm_expsRel_le_of_base hWa hYa le_rfl b i
  rw [expsRel_eq_psi b i (hWa i) (hWa b)] at hY
  rw [e, expU_val]
  exact norm_exp_sub_one_lt_one (by rw [CoreLean.norm_I_smul]; linarith)

/-! ### The base change of the mean -/

/-- **The transported exponent solves the equation relative to another base**: if the quotients
by `𝐖_a` lie in the domain of the logarithm series and the exponents relative to `𝐖_a` are at most
`2^{-9}`, then `Z = Ψ(V_a, -Y^a_b)`, with the exponent `V_a` of the mean relative to `𝐖_a`, solves
`∑_i Ψ(Y^b_i, -Z) = 0` (`expsRel_eq_psi`, `psi_psi_neg_psi`). -/
theorem sum_psi_expsRel_psi_meanV_eq_zero (hn : 0 < n) {W : Fin n → GLN} {a : Fin n}
    (hWa : ∀ i, ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hYa : ∀ i, ‖expsRel W a i‖ ≤ 1 / 512) (b : Fin n) :
    ∑ i, psi (expsRel W b i) (-psi (meanV (expsRel W a)) (-expsRel W a b)) = 0 := by
  have hl := Real.log_two_gt_d9
  have hV := norm_meanV_le hn hYa _ hYa
  rw [← (meanV_spec hn hYa).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expsRel_eq_psi b i (hWa i) (hWa b)]
  exact psi_psi_neg_psi (by rw [norm_neg]; linarith [hYa i, hYa b])
    (by rw [norm_neg]; linarith [hYa b])

/-- **The mean relative to `𝐖_b` is the mean relative to `𝐖_a`** once the exponent of the former is
the transported exponent `Ψ(V_a, -Y^a_b)`: then both are `e^{iV_a} e^{-iY^a_b} 𝐖_b = e^{iV_a} 𝐖_a`
(`lem:product`). -/
theorem mean_expsRel_eq_of_meanV_eq {W : Fin n → GLN} {a b : Fin n}
    (hb : ‖((W b * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hsmall : ‖meanV (expsRel W a)‖ + ‖expsRel W a b‖ < Real.log 2)
    (h : psi (meanV (expsRel W a)) (-expsRel W a b) = meanV (expsRel W b)) :
    mean (expsRel W b) (W b) = mean (expsRel W a) (W a) := by
  rw [← norm_neg (expsRel W a b)] at hsmall
  rw [mean, mean, ← h, ← LatticeKappa.expU_mul_expU hsmall, mul_assoc,
    MeanTransports.expU_I_neg, ← expU_expsRel_mul hb, inv_mul_cancel_left]

/-- **The base change of the mean on the Core's domain** (`lem:group-mean`: the mean "does not
depend on the order of the elements"): if the quotients by `𝐖_a` lie in the domain of the
logarithm series and the exponents relative to `𝐖_a` and to `𝐖_b` are at most `2ϱ_m = 2^{-9}`
(the condition of `def:group-mean`(i) at either base), then the means relative to `𝐖_a` and to
`𝐖_b` agree.  The transported exponent `Z = Ψ(V_a, -Y^a_b)`, `‖Z‖ ≤ 2^{-7}`, solves the equation
relative to `𝐖_b` (`sum_psi_expsRel_psi_meanV_eq_zero`), and so does `V_b`, `‖V_b‖ ≤ 2^{-8}`; the
map `T` of the `Y^b_i` contracts with the constant `256 · 2^{-9} = 1/2` on the ball `1/32`
(`fixed_unique_of_lt`).  This generalises upstream's `mean_base_change`, which asks
`‖Y_i‖ < 2^{-10}` relative to both bases and the domain of the logarithm series relative to `𝐖_b`.
-/
theorem mean_base_change_of_norm_expsRel_le_both (hn : 0 < n) (W : Fin n → GLN) (a b : Fin n)
    (hWa : ∀ i, ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hYa : ∀ i, ‖expsRel W a i‖ ≤ 1 / 512) (hYb : ∀ i, ‖expsRel W b i‖ ≤ 1 / 512) :
    mean (expsRel W b) (W b) = mean (expsRel W a) (W a) := by
  have hl := Real.log_two_gt_d9
  have hV : ‖meanV (expsRel W a)‖ ≤ 2 * (1 / 512) := norm_meanV_le hn hYa _ hYa
  have hYab := hYa b
  refine mean_expsRel_eq_of_meanV_eq (hWa b) (by linarith) ?_
  -- `‖Z‖ ≤ 2^{-7}`
  have hZ : ‖psi (meanV (expsRel W a)) (-expsRel W a b)‖ ≤ 1 / 32 := by
    refine (LatticeKappa.norm_psi_le' (by linarith) (by rw [norm_neg]; linarith)).trans ?_
    rw [norm_neg]
    have := mul_le_mul hV hYab (norm_nonneg _) (by norm_num)
    linarith
  obtain ⟨hVb, hVbs⟩ := meanV_spec hn hYb
  exact fixed_unique_of_lt hn _ hYb (by norm_num) hZ (by linarith)
    ((sum_psi_eq_zero_iff hn _ _).1 (sum_psi_expsRel_psi_meanV_eq_zero hn hWa hYa b))
    ((sum_psi_eq_zero_iff hn _ _).1 hVbs)

/-- **The base change of the mean from one base** (`lem:group-mean`: the mean "does not depend on
the order of the elements"): if the quotients by `𝐖_a` lie in the domain of the logarithm series and
the exponents relative to `𝐖_a` are at most `ϱ_m = 2^{-10}`, then the mean relative to any member
`𝐖_b` is the mean relative to `𝐖_a`.  Nothing is asked at `𝐖_b`: the exponents relative to `𝐖_b`
are at most `2^{-9} + 2^{-12}` (`norm_expsRel_le_of_base`), which may exceed the condition
`2ϱ_m = 2^{-9}` of `def:group-mean`(i) at `𝐖_b`, so that the left side is upstream's mean extended
by `meanV` beyond that domain; the transported exponent `Z = Ψ(V_a, -Y^a_b)`,
`‖Z‖ ≤ 7 · 2^{-11} < 2^{-8}`, solves the equation relative to `𝐖_b`
(`sum_psi_expsRel_psi_meanV_eq_zero`), and the solution is unique in the ball of `meanV`
(`meanV_unique_of_lt`, `256 · 9 · 2^{-12} < 1`). -/
theorem mean_base_change_of_norm_expsRel_le (hn : 0 < n) (W : Fin n → GLN) (a b : Fin n)
    (hWa : ∀ i, ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hYa : ∀ i, ‖expsRel W a i‖ ≤ 1 / 1024) :
    mean (expsRel W b) (W b) = mean (expsRel W a) (W a) := by
  have hl := Real.log_two_gt_d9
  have hY512 : ∀ i, ‖expsRel W a i‖ ≤ 1 / 512 := fun i => (hYa i).trans (by norm_num)
  have hV : ‖meanV (expsRel W a)‖ ≤ 2 * (1 / 1024) := norm_meanV_le hn hY512 _ hYa
  have hYab := hYa b
  refine mean_expsRel_eq_of_meanV_eq (hWa b) (by linarith) ?_
  -- `‖Z‖ ≤ 7 · 2^{-11}`
  have hZ : ‖psi (meanV (expsRel W a)) (-expsRel W a b)‖ ≤ 1 / 256 := by
    refine (LatticeKappa.norm_psi_le' (by linarith) (by rw [norm_neg]; linarith)).trans ?_
    rw [norm_neg]
    have := mul_le_mul hV hYab (norm_nonneg _) (by norm_num)
    linarith
  exact meanV_unique_of_lt hn (norm_expsRel_le_of_base hWa hYa (by norm_num) b) (by norm_num) hZ
    (sum_psi_expsRel_psi_meanV_eq_zero hn hWa hY512 b)

/-- The quotients of a reindexed family `𝐖'_{e(i)} = 𝐖_i` by its member `𝐖'_{e(a)}`. -/
lemma mul_inv_eq_of_reindex {n n' : ℕ} {W : Fin n → GLN} {W' : Fin n' → GLN} {e : Fin n ≃ Fin n'}
    (he : ∀ i, W' (e i) = W i) (a : Fin n) (i' : Fin n') :
    W' i' * (W' (e a))⁻¹ = W (e.symm i') * (W a)⁻¹ := by
  rw [← he, ← he, Equiv.apply_symm_apply]

/-- The exponents of a reindexed family `𝐖'_{e(i)} = 𝐖_i` relative to its member `𝐖'_{e(a)}`. -/
lemma expsRel_eq_of_reindex {n n' : ℕ} {W : Fin n → GLN} {W' : Fin n' → GLN} {e : Fin n ≃ Fin n'}
    (he : ∀ i, W' (e i) = W i) (a : Fin n) (i' : Fin n') :
    expsRel W' (e a) i' = expsRel W a (e.symm i') := by
  rw [expsRel, mul_inv_eq_of_reindex he, expsRel]

/-- **The means of two families matched by a bijection agree, on the Core's domain**: if
`𝐖'_{e(i)} = 𝐖_i`, the quotients by `𝐖_a` lie in the domain of the logarithm series, the exponents
of `𝐖` relative to `𝐖_a` and of `𝐖'` relative to `𝐖'_{b'}` are at most `2^{-9}`, then the means
agree (`mean_base_change_of_norm_expsRel_le_both`, `mean_reindex`).  This generalises upstream's
`mean_family_eq`. -/
theorem mean_family_eq_of_norm_expsRel_le_both {n n' : ℕ} (hn : 0 < n) (W : Fin n → GLN)
    (W' : Fin n' → GLN) (e : Fin n ≃ Fin n') (he : ∀ i, W' (e i) = W i) (a : Fin n) (b' : Fin n')
    (hWa : ∀ i, ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hYa : ∀ i, ‖expsRel W a i‖ ≤ 1 / 512) (hYb : ∀ i', ‖expsRel W' b' i'‖ ≤ 1 / 512) :
    mean (expsRel W' b') (W' b') = mean (expsRel W a) (W a) := by
  rw [mean_base_change_of_norm_expsRel_le_both (e ⟨0, hn⟩).pos W' (e a) b'
    (fun i' => by rw [mul_inv_eq_of_reindex he]; exact hWa _)
    (fun i' => by rw [expsRel_eq_of_reindex he]; exact hYa _) hYb]
  exact mean_reindex hn W W' e he a hWa hYa

/-- **The means of two families matched by a bijection agree, from one base**: if
`𝐖'_{e(i)} = 𝐖_i`, the quotients by `𝐖_a` lie in the domain of the logarithm series and the
exponents relative to `𝐖_a` are at most `2^{-10}`, then the mean of `𝐖'` relative to any of its
members is the mean of `𝐖` relative to `𝐖_a` (`mean_base_change_of_norm_expsRel_le`,
`mean_reindex`).  Upstream's `mean_family_eq` asks the smallness relative to the base of `𝐖'` as
well. -/
theorem mean_family_eq_of_norm_expsRel_le {n n' : ℕ} (hn : 0 < n) (W : Fin n → GLN)
    (W' : Fin n' → GLN) (e : Fin n ≃ Fin n') (he : ∀ i, W' (e i) = W i) (a : Fin n) (b' : Fin n')
    (hWa : ∀ i, ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hYa : ∀ i, ‖expsRel W a i‖ ≤ 1 / 1024) :
    mean (expsRel W' b') (W' b') = mean (expsRel W a) (W a) := by
  rw [mean_base_change_of_norm_expsRel_le (e ⟨0, hn⟩).pos W' (e a) b'
    (fun i' => by rw [mul_inv_eq_of_reindex he]; exact hWa _)
    (fun i' => by rw [expsRel_eq_of_reindex he]; exact hYa _)]
  exact mean_reindex hn W W' e he a hWa fun i => (hYa i).trans (by norm_num)

end MeanTransports

/-! ### The transports of two matched families of paths -/

namespace RelativeAverage

open BlockPaths MeanTransports

/-- **The transports agree, from one side** (`def:group-mean`(ii), `lem:group-mean`): if the paths
of `𝐆(y, x)` at `V` and of `𝐆(y', x')` at `V'` are matched by a bijection with the same values,
and the quotients of the paths of `𝐆(y, x)` by the first lie in the domain of the logarithm series
with exponents at most `2^{-10}`, then the transports agree
(`mean_family_eq_of_norm_expsRel_le`).  Nothing is asked at `V'`. -/
theorem trans_eq_of_bij_of_norm_expsG_le {n n' : ℕ} [NeZero n] [NeZero n'] (V : Config N n)
    (V' : Config N n') (y : Site n) (y' : Site n') (h : ℕ) (x x' : Pts h)
    (E : Ords (offP h x) ≃ Ords (offP h x')) (hE : ∀ Γ, holG V' y' h x' (E Γ) = holG V y h x Γ)
    (hq : ∀ i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1)
    (hY : ∀ i, ‖expsG V y h x i‖ ≤ 1 / 1024) :
    trans V' y' h x' = trans V y h x :=
  mean_family_eq_of_norm_expsRel_le (card_ords_pos _) (fun i => holG V y h x (enumG h x i))
    (fun i' => holG V' y' h x' (enumG h x' i')) ((enumG h x).trans (E.trans (enumG h x').symm))
    (fun i => by simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hE]) ⟨0, card_ords_pos _⟩
    ⟨0, card_ords_pos _⟩ hq hY

/-- **The transports agree when the source is good** (`trans_eq_of_bij_of_norm_expsG_le`):
upstream's `trans_eq_of_bij` without its condition `GoodAt V' y' h` at the image. -/
theorem trans_eq_of_bij_of_goodAt {n n' : ℕ} [NeZero n] [NeZero n'] (V : Config N n)
    (V' : Config N n') (y : Site n) (y' : Site n') (h : ℕ) (x x' : Pts h)
    (E : Ords (offP h x) ≃ Ords (offP h x')) (hE : ∀ Γ, holG V' y' h x' (E Γ) = holG V y h x Γ)
    (hg : GoodAt V y h) :
    trans V' y' h x' = trans V y h x :=
  trans_eq_of_bij_of_norm_expsG_le V V' y y' h x x' E hE (hg.1 x) (hg.expsG_le x)

end RelativeAverage

/-! ### The transports under the isometries of the torus -/

namespace RetainedSmallField.SignedPerm

open AverageHolo LatticePaths BlockPaths RelativeAverage

/-- **The transports are transported, from one side** (the remark after `def:grid-maps`: the
permuted grid maps carry the mean transports): `(rV)(ry, Px) = V(y, x)` when the transports from
`y` at `V` are good.  Upstream's `trans_config` asks `GoodAt` at `rV` as well. -/
theorem trans_config_of_goodAt (P : SignedPerm) {n : ℕ} [NeZero n] (t y : Site n)
    (V : Config N n) (h : ℕ) (x : Pts h) (hg : GoodAt V y h) :
    trans (P.config t V) (P.apply y + t) h (P.ptsP x) = trans V y h x :=
  trans_eq_of_bij_of_goodAt V (P.config t V) y (P.apply y + t) h x (P.ptsP x) (P.ordsP h x)
    (fun Γ => P.holG_config t y V h x Γ) hg

end RetainedSmallField.SignedPerm

end CoreLean

end
