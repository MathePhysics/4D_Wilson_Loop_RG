module

public import CoreLean.WilsonLoop.Core.BubbleIntegrand
public import CoreLean.WilsonLoop.Core.InfiniteVolume
public import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
public import CoreLean.WilsonLoop.Core.SecondDiffClass.ContDiff
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Lattice bubbles and their numerators

A lattice bubble (Supplement `S-eq:bubble-integral`) is the one-loop integral
`I(ξ) = ∫_{[-π, π]^4} N(ℓ, ξ) / (s(ℓ) s(ℓ + ξ)) d⁴ℓ/(2π)⁴` with the symbol
`s(ℓ) = Σ_μ 4 sin²(ℓ_μ/2)` of the lattice Laplacian and a numerator `N`, smooth, even and
vanishing to the second order at `0`, with quadratic part `N₂`.  This file sets up the bubble, its
integrand `G(ℓ, ξ) = N(ℓ, ξ) / (s(ℓ) s(ℓ + ξ))`, the hypotheses of the infrared lemma
`S-lem:infrared` on the numerator, and the first steps of the proof of that lemma: the bounds on
the numerator and on the integrand.

## Main definitions

* `CoreLean.WilsonLoop.latticeBubbleIntegrand N ℓ ξ`: the integrand `G(ℓ, ξ)`.
* `CoreLean.WilsonLoop.latticeBubble N ξ`: the lattice bubble `I(ξ)` of `S-eq:bubble-integral`.
* `CoreLean.WilsonLoop.IsLatticeBubbleNumerator N N₂`: the hypotheses of `S-lem:infrared` on the
  numerator `N`, with quadratic part `N₂`; closed under sums and multiples, and satisfied by
  `N₂` itself (`BubbleNumerator.isLatticeBubbleNumerator`).

## Main statements

* `latticeBubbleIntegrand_neg_neg`, `latticeBubble_neg`: the parity `G(-ℓ, -ξ) = G(ℓ, ξ)` and
  `I(-ξ) = I(ξ)` of an even numerator.
* `latticeBubble_smul`, `latticeBubble_eq_map`, `latticeBubble_eq_map_equiv`: the bubble of a
  multiple, or of the image by a linear map, of a numerator.
* `IsLatticeBubbleNumerator.secondDiffClass`, `IsLatticeBubbleNumerator.secondDiffClass_sub`:
  `N ∈ DC(2)` and `N_r = N - N₂ ∈ DC(3)` on every inner region `{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}`
  ("Bounds on N").
* `IsLatticeBubbleNumerator.exists_norm_latticeBubbleIntegrand_le`:
  `|G(ℓ, η)| ≤ C (|ℓ|⁻² + |ℓ + η|⁻²)` on the Brillouin zone for `|η| ≤ π/3` (the inner ball of
  the proof of `S-lem:infrared`), so that `G(·, η)` is integrable on the Brillouin zone
  (`IsLatticeBubbleNumerator.integrableOn_cube_latticeBubbleIntegrand`).

## Implementation notes

The source asks `N` to be a matrix-valued trigonometric polynomial in `(ℓ/2, ξ/2)` with
`N(0, 0) = 0`; its proof uses only that `N` is `C³` and even, with `N - N₂ = O(|(ℓ, ξ)|³)`, and
these are the hypotheses here, with values in any real normed space and the momenta in any real
inner product space (`IsLatticeBubbleNumerator`).  The source works with the norm
`max(|ℓ|, |ξ|)` on pairs, which is the norm of `E × E`.

## References

* Supplement `S-lem:infrared` (`S-eq:bubble-integral`) and its proof ("Bounds on N", the parity,
  the inner ball).
-/

@[expose] public section

open Filter Set Metric Asymptotics MeasureTheory EuclideanSpace CoreLean.MomentumSymbols
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The lattice bubble -/

section Bubble

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}

/-- **The integrand of a lattice bubble** (Supplement, proof of `S-lem:infrared`):
`G(ℓ, ξ) = N(ℓ, ξ) / (s(ℓ) s(ℓ + ξ))`, with the symbol `s(ℓ) = Σ_μ 4 sin²(ℓ_μ/2)` of the lattice
Laplacian (`Del0`); Lean's convention `0⁻¹ = 0` makes it `0` where `s(ℓ) s(ℓ + ξ) = 0`. -/
def latticeBubbleIntegrand (N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V)
    (ℓ ξ : EuclideanSpace ℝ (Fin 4)) : V :=
  (Del0 ℓ.ofLp * Del0 (ℓ + ξ).ofLp)⁻¹ • N ℓ ξ

/-- **The lattice bubble** (Supplement `S-eq:bubble-integral`):
`I(ξ) = ∫_{[-π, π]^4} N(ℓ, ξ) / (s(ℓ) s(ℓ + ξ)) d⁴ℓ/(2π)⁴`, with the symbol
`s(ℓ) = Σ_μ 4 sin²(ℓ_μ/2)` of the lattice Laplacian (`Del0`).  The integral is
`infiniteVolumeIntegral`, the limit of the momentum sums of the tori (`S-lem:infinite-volume`). -/
def latticeBubble (N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V)
    (ξ : EuclideanSpace ℝ (Fin 4)) : V :=
  infiniteVolumeIntegral (latticeBubbleIntegrand N) ξ

/-- The lattice bubble as an integral over the Brillouin zone. -/
theorem latticeBubble_eq (ξ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubble N ξ =
      ((2 * π) ^ 4)⁻¹ • ∫ ℓ in cube (Fin 4) π, latticeBubbleIntegrand N ℓ ξ := by
  rw [latticeBubble, infiniteVolumeIntegral, Fintype.card_fin]

/-- **The parity of the integrand**: `G(-ℓ, -ξ) = G(ℓ, ξ)` for an even numerator, `s` being
even. -/
theorem latticeBubbleIntegrand_neg_neg (hN : ∀ ℓ ξ, N (-ℓ) (-ξ) = N ℓ ξ)
    (ℓ ξ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubbleIntegrand N (-ℓ) (-ξ) = latticeBubbleIntegrand N ℓ ξ := by
  rw [latticeBubbleIntegrand, latticeBubbleIntegrand, hN, ← neg_add, WithLp.ofLp_neg,
    WithLp.ofLp_neg, Del0_neg, Del0_neg]

/-- **The parity of the bubble** (Supplement, proof of `S-lem:infrared`): `I(-ξ) = I(ξ)` for an
even numerator, by the substitution `ℓ ↦ -ℓ` on the Brillouin zone. -/
theorem latticeBubble_neg (hN : ∀ ℓ ξ, N (-ℓ) (-ξ) = N ℓ ξ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubble N (-ξ) = latticeBubble N ξ := by
  have hc : (fun ℓ : EuclideanSpace ℝ (Fin 4) ↦ -ℓ) ⁻¹' cube (Fin 4) π = cube (Fin 4) π := by
    ext ℓ
    simp [mem_cube]
  have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb measurableEmbedding_neg
    (fun ℓ ↦ latticeBubbleIntegrand N ℓ ξ) (cube (Fin 4) π)
  have h' (x : EuclideanSpace ℝ (Fin 4)) :
      latticeBubbleIntegrand N (-x) ξ = latticeBubbleIntegrand N x (-ξ) := by
    rw [← latticeBubbleIntegrand_neg_neg hN, neg_neg]
  simp only [hc, h'] at h
  rw [latticeBubble_eq, latticeBubble_eq, h]

/-- **A lattice bubble is homogeneous in its numerator**: `I_{cN}(ξ) = c I_N(ξ)`, with no
integrability needed. -/
theorem latticeBubble_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V]
    [SMulCommClass ℝ 𝕜 V] (c : 𝕜) (ξ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubble (fun ℓ ξ ↦ c • N ℓ ξ) ξ = c • latticeBubble N ξ := by
  simp only [latticeBubble_eq, latticeBubbleIntegrand, smul_comm _ c, integral_smul]

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V'} {ξ : EuclideanSpace ℝ (Fin 4)}

/-- The integrand of a numerator which is the image of another by a linear map is the image of
the other integrand. -/
theorem latticeBubbleIntegrand_eq_map {F : Type*} [FunLike F V V'] [LinearMapClass F ℝ V V']
    (L : F) (hM : ∀ ℓ, M ℓ ξ = L (N ℓ ξ)) (ℓ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubbleIntegrand M ℓ ξ = L (latticeBubbleIntegrand N ℓ ξ) := by
  rw [latticeBubbleIntegrand, latticeBubbleIntegrand, hM, map_smul]

/-- **A lattice bubble of the image of a numerator by a continuous linear map** is the image of
the bubble: if `M(ℓ, ξ) = L(N(ℓ, ξ))` for all `ℓ` and the integrand of `N` at `ξ` is integrable on
the Brillouin zone, then `I_M(ξ) = L(I_N(ξ))`.  For an equivalence `L` no integrability is needed
(`latticeBubble_eq_map_equiv`). -/
theorem latticeBubble_eq_map [CompleteSpace V] [CompleteSpace V'] (L : V →L[ℝ] V')
    (hN : IntegrableOn (latticeBubbleIntegrand N · ξ) (cube (Fin 4) π))
    (hM : ∀ ℓ, M ℓ ξ = L (N ℓ ξ)) :
    latticeBubble M ξ = L (latticeBubble N ξ) := by
  simp only [latticeBubble_eq, latticeBubbleIntegrand_eq_map L hM]
  rw [L.integral_comp_comm hN, map_smul]

/-- **A lattice bubble of the image of a numerator by a continuous linear equivalence** is the
image of the bubble: if `M(ℓ, ξ) = L(N(ℓ, ξ))` for all `ℓ`, then `I_M(ξ) = L(I_N(ξ))`. -/
theorem latticeBubble_eq_map_equiv (L : V ≃L[ℝ] V') (hM : ∀ ℓ, M ℓ ξ = L (N ℓ ξ)) :
    latticeBubble M ξ = L (latticeBubble N ξ) := by
  simp only [latticeBubble_eq, latticeBubbleIntegrand_eq_map L hM]
  rw [L.integral_comp_comm, map_smul]

end Bubble

/-! ### The numerators of the infrared lemma -/

section Numerator

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **The numerators of the infrared lemma** (Supplement `S-lem:infrared`): `N` is three times
continuously differentiable, even, `N(-ℓ, -ξ) = N(ℓ, ξ)`, and `N = N₂ + N_r` with the quadratic
part `N₂` (a `BubbleNumerator`, homogeneous of degree `2` in `(ℓ, ξ)`) and
`|N_r| ≤ C (|ℓ| + |ξ|)³` near `0`.  The source asks `N` to be a trigonometric polynomial in
`(ℓ/2, ξ/2)`; its proof uses bounds on the derivatives of order `2` and `3` only.  `N(0, 0) = 0`,
which the source also asks, follows (`IsLatticeBubbleNumerator.apply_zero_zero`). -/
structure IsLatticeBubbleNumerator (N : E → E → V) (N₂ : BubbleNumerator E V) : Prop where
  /-- `N` is `C³`. -/
  contDiff : ContDiff ℝ 3 (Function.uncurry N)
  /-- `N` is even. -/
  apply_neg_neg : ∀ ℓ ξ, N (-ℓ) (-ξ) = N ℓ ξ
  /-- `N - N₂ = O(|(ℓ, ξ)|³)` at `0`. -/
  isBigO_sub : (fun x : E × E ↦ N x.1 x.2 - N₂ x.1 x.2) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3

/-- **A quadratic numerator is a numerator of the infrared lemma**, with itself as quadratic
part. -/
theorem BubbleNumerator.isLatticeBubbleNumerator (N₂ : BubbleNumerator E V) :
    IsLatticeBubbleNumerator (⇑N₂) N₂ where
  contDiff := by
    simp only [Function.uncurry_def, BubbleNumerator.apply_eq]
    fun_prop
  apply_neg_neg ℓ ξ := by
    simp only [BubbleNumerator.apply_eq, map_neg, neg_apply, neg_neg]
  isBigO_sub := (isBigO_zero _ _).congr_left fun x ↦ (sub_self _).symm

namespace IsLatticeBubbleNumerator

variable {N : E → E → V} {N₂ : BubbleNumerator E V}

/-- A numerator of the infrared lemma vanishes at `(0, 0)`. -/
theorem apply_zero_zero (hN : IsLatticeBubbleNumerator N N₂) : N 0 0 = 0 := by
  have h := IsBigO.eq_zero_of_norm_pow (x₀ := (0 : E × E))
    (hN.isBigO_sub.congr_right fun x ↦ by rw [sub_zero]) three_ne_zero
  simpa [BubbleNumerator.apply_eq] using h

/-- The numerators of the infrared lemma are closed under sums. -/
theorem add {M : E → E → V} {M₂ : BubbleNumerator E V} (hN : IsLatticeBubbleNumerator N N₂)
    (hM : IsLatticeBubbleNumerator M M₂) : IsLatticeBubbleNumerator (N + M) (N₂ + M₂) where
  contDiff := hN.contDiff.add hM.contDiff
  apply_neg_neg ℓ ξ := by simp only [Pi.add_apply, hN.apply_neg_neg, hM.apply_neg_neg]
  isBigO_sub := (hN.isBigO_sub.add hM.isBigO_sub).congr_left fun x ↦ by
    simp only [BubbleNumerator.coe_add, Pi.add_apply]
    abel

/-- The numerators of the infrared lemma are closed under multiplication by scalars. -/
theorem smul (hN : IsLatticeBubbleNumerator N N₂) (r : ℝ) :
    IsLatticeBubbleNumerator (r • N) (r • N₂) where
  contDiff := hN.contDiff.const_smul r
  apply_neg_neg ℓ ξ := by simp only [Pi.smul_apply, hN.apply_neg_neg]
  isBigO_sub := (hN.isBigO_sub.const_smul_left r).congr_left fun x ↦ by
    simp only [BubbleNumerator.coe_smul, Pi.smul_apply, smul_sub]

/-- The remainder `N_r = N - N₂` is `C³`. -/
theorem contDiff_sub (hN : IsLatticeBubbleNumerator N N₂) :
    ContDiff ℝ 3 fun x : E × E ↦ N x.1 x.2 - N₂ x.1 x.2 :=
  hN.contDiff.sub N₂.isLatticeBubbleNumerator.contDiff

/-- **The remainder `N_r = N - N₂` vanishes to the third order at `0`**: its derivatives of
order `0`, `1` and `2` vanish there, as `N_r = O(|q|³)`. -/
theorem iteratedFDeriv_sub_eq_zero (hN : IsLatticeBubbleNumerator N N₂) {j : ℕ} (hj : j < 3) :
    iteratedFDeriv ℝ j (fun x : E × E ↦ N x.1 x.2 - N₂ x.1 x.2) 0 = 0 := by
  have hO := hN.isBigO_sub.congr_right (g₂ := fun x : E × E ↦ ‖x - 0‖ ^ 3) fun x ↦ by
    rw [sub_zero]
  rw [← norm_eq_zero]
  rcases j with _ | _ | _ | j
  · rw [norm_iteratedFDeriv_zero, hO.eq_zero_of_norm_pow three_ne_zero, norm_zero]
  · rw [norm_iteratedFDeriv_one, (hO.hasFDerivAt (by norm_num)).fderiv, norm_zero]
  · rw [norm_iteratedFDeriv_two, hO.fderiv_fderiv_eq_zero (by norm_num)
      (hN.contDiff_sub.contDiffAt.of_le (by norm_num)), norm_zero]
  · omega

/-- **A numerator of the infrared lemma vanishes to the second order at `0`**: `N(0) = 0`, and
`DN(0) = 0` (the source infers it from the evenness), as `N = N₂ + N_r` with `N₂` quadratic. -/
theorem iteratedFDeriv_eq_zero (hN : IsLatticeBubbleNumerator N N₂) {j : ℕ} (hj : j < 2) :
    iteratedFDeriv ℝ j (Function.uncurry N) 0 = 0 := by
  have h₂ : (fun x : E × E ↦ N₂ x.1 x.2) =O[𝓝 0] fun x ↦ ‖x - 0‖ ^ 2 := by
    refine IsBigO.of_bound (‖N₂.n₀‖ + ‖N₂.n₁‖ + ‖N₂.n₂‖) (.of_forall fun x ↦ ?_)
    rw [sub_zero, BubbleNumerator.apply_eq, norm_pow, norm_norm]
    have h₁ := norm_fst_le x
    have h₂ := norm_snd_le x
    refine (norm_add₃_le).trans ?_
    calc _ ≤ ‖N₂.n₀‖ * ‖x‖ * ‖x‖ + ‖N₂.n₁‖ * ‖x‖ * ‖x‖ + ‖N₂.n₂‖ * ‖x‖ * ‖x‖ := by
          gcongr
          · exact (N₂.n₀.le_opNorm₂ _ _).trans (by gcongr)
          · exact (N₂.n₁.le_opNorm₂ _ _).trans (by gcongr)
          · exact (N₂.n₂.le_opNorm₂ _ _).trans (by gcongr)
      _ = _ := by ring
  have h32 : (fun x : E × E ↦ ‖x‖ ^ 3) =O[𝓝 0] fun x ↦ ‖x - 0‖ ^ 2 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [closedBall_mem_nhds (0 : E × E) one_pos] with x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [sub_zero, norm_pow, norm_pow, norm_norm, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hx (by norm_num)
  have hO : Function.uncurry N =O[𝓝 0] fun x ↦ ‖x - 0‖ ^ 2 :=
    (h₂.add (hN.isBigO_sub.trans h32)).congr_left fun x ↦ add_sub_cancel _ _
  rw [← norm_eq_zero]
  rcases j with _ | _ | j
  · rw [norm_iteratedFDeriv_zero, hO.eq_zero_of_norm_pow two_ne_zero, norm_zero]
  · rw [norm_iteratedFDeriv_one, (hO.hasFDerivAt (by norm_num)).fderiv, norm_zero]
  · omega

variable [FiniteDimensional ℝ E]

/-- **`N ∈ DC(2)`** on every inner region `{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` (Supplement, proof of
`S-lem:infrared`, "Bounds on N" and "A calculus of second differences"). -/
theorem secondDiffClass (hN : IsLatticeBubbleNumerator N N₂) (R : ℝ) :
    SecondDiffClass 2 {p : E × E | 0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2} N := by
  exact_mod_cast SecondDiffClass.of_iteratedFDeriv_eq_zero le_rfl
    (hN.contDiff.of_le (by norm_num)) (fun j hj ↦ hN.iteratedFDeriv_eq_zero hj) R

/-- **`N_r = N - N₂ ∈ DC(3)`** on every inner region `{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` (Supplement,
proof of `S-lem:infrared`, "Bounds on N" and "A calculus of second differences"). -/
theorem secondDiffClass_sub (hN : IsLatticeBubbleNumerator N N₂) (R : ℝ) :
    SecondDiffClass 3 {p : E × E | 0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2}
      fun ℓ ξ ↦ N ℓ ξ - N₂ ℓ ξ := by
  exact_mod_cast SecondDiffClass.of_iteratedFDeriv_eq_zero (F := fun ℓ ξ ↦ N ℓ ξ - N₂ ℓ ξ)
    (by norm_num) hN.contDiff_sub (fun j hj ↦ hN.iteratedFDeriv_sub_eq_zero hj) R

/-- **`|N(q)| ≤ M |q|²` on every ball** (Supplement, proof of `S-lem:infrared`, "Bounds on N"),
`N` vanishing to the second order at `0`. -/
theorem exists_norm_le_mul_norm_sq (hN : IsLatticeBubbleNumerator N N₂) (r : ℝ) :
    ∃ M, ∀ q ∈ closedBall (0 : E × E) r, ‖N q.1 q.2‖ ≤ M * ‖q‖ ^ 2 := by
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_le_mul_norm_sub_pow
    (hN.contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 3))
    (fun j hj ↦ hN.iteratedFDeriv_eq_zero hj) r
  refine ⟨M, fun q hq ↦ ?_⟩
  have := hM 0 (Nat.zero_le _) q hq
  rwa [norm_iteratedFDeriv_zero, sub_zero] at this

end IsLatticeBubbleNumerator

end Numerator

/-! ### The integrand on the Brillouin zone -/

section Integrand

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}
  {N₂ : BubbleNumerator (EuclideanSpace ℝ (Fin 4)) V}

/-- **The bound of the integrand on the Brillouin zone** (Supplement, proof of
`S-lem:infrared`, the inner ball): `|G(ℓ, η)| ≤ C (|ℓ|⁻² + |ℓ + η|⁻²)` for `ℓ ∈ [-π, π]^4` and
`|η| ≤ π/3`, from `|N(ℓ, η)| ≤ M (|ℓ| + |η|)²`, `|η| ≤ |ℓ| + |ℓ + η|` and the lower bound
`s(p) ≥ |p|²/π²` on `[-4π/3, 4π/3]^4`.  The source states it for `|η| ≤ π/16`. -/
theorem IsLatticeBubbleNumerator.exists_norm_latticeBubbleIntegrand_le
    (hN : IsLatticeBubbleNumerator N N₂) :
    ∃ C, ∀ ℓ ∈ cube (Fin 4) π, ∀ η : EuclideanSpace ℝ (Fin 4), ‖η‖ ≤ π / 3 →
      ‖latticeBubbleIntegrand N ℓ η‖ ≤ C * (‖ℓ‖ ^ (-2 : ℝ) + ‖ℓ + η‖ ^ (-2 : ℝ)) := by
  obtain ⟨M₀, hM₀⟩ := hN.exists_norm_le_mul_norm_sq (2 * π)
  set M := max M₀ 0
  have hM (q) (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4) × _) (2 * π)) :
      ‖N q.1 q.2‖ ≤ M * ‖q‖ ^ 2 :=
    (hM₀ q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨2 * M * π ^ 4, fun ℓ hℓ η hη ↦ ?_⟩
  set a := ‖ℓ‖
  set b := ‖ℓ + η‖
  have hπ := Real.pi_pos
  have hℓ' : a ≤ 2 * π := by
    have := cube_subset_closedBall hℓ
    rw [mem_closedBall_zero_iff, Fintype.card_fin, Nat.cast_ofNat,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    linarith
  rcases (norm_nonneg ℓ).eq_or_lt with ha | ha
  · rw [latticeBubbleIntegrand, norm_eq_zero.1 ha.symm, WithLp.ofLp_zero, Del0_zero, zero_mul,
      inv_zero, zero_smul, norm_zero]
    positivity
  rcases (norm_nonneg (ℓ + η)).eq_or_lt with hb | hb
  · rw [latticeBubbleIntegrand, norm_eq_zero.1 hb.symm, WithLp.ofLp_zero, Del0_zero, mul_zero,
      inv_zero, zero_smul, norm_zero]
    positivity
  -- the numerator
  have hq : ((ℓ, η) : _ × _) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4) × _) (2 * π) := by
    rw [mem_closedBall_zero_iff, Prod.norm_mk]
    exact max_le hℓ' (hη.trans (by linarith))
  have hηb : ‖η‖ ≤ a + b := by
    have := norm_sub_le (ℓ + η) ℓ
    rw [add_sub_cancel_left] at this
    linarith
  have hNb : ‖N ℓ η‖ ≤ 2 * M * (a ^ 2 + b ^ 2) := by
    refine (hM _ hq).trans ?_
    rw [Prod.norm_mk]
    have h1 : max a ‖η‖ ≤ a + b := max_le (by linarith) hηb
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [sq_nonneg (a - b)]
  -- the denominators
  have hsa : a ^ 2 / π ^ 2 ≤ Del0 ℓ.ofLp :=
    norm_sq_div_pi_sq_le_Del0_ofLp fun μ ↦ (hℓ μ).trans (by linarith)
  have hsb : b ^ 2 / π ^ 2 ≤ Del0 (ℓ + η).ofLp := by
    refine norm_sq_div_pi_sq_le_Del0_ofLp fun μ ↦ ?_
    rw [PiLp.add_apply]
    have h₁ : |η μ| ≤ ‖η‖ := PiLp.norm_apply_le η μ
    refine (abs_add_le _ _).trans ?_
    linarith [hℓ μ]
  have hD : a ^ 2 / π ^ 2 * (b ^ 2 / π ^ 2) ≤ Del0 ℓ.ofLp * Del0 (ℓ + η).ofLp :=
    mul_le_mul hsa hsb (by positivity) (hsa.trans' (by positivity))
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  rw [latticeBubbleIntegrand, norm_smul, norm_inv, Real.norm_of_nonneg (hD.trans' (by positivity)),
    Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _), Real.rpow_two, Real.rpow_two]
  calc (Del0 ℓ.ofLp * Del0 (ℓ + η).ofLp)⁻¹ * ‖N ℓ η‖
      ≤ (a ^ 2 / π ^ 2 * (b ^ 2 / π ^ 2))⁻¹ * (2 * M * (a ^ 2 + b ^ 2)) := by
        gcongr
    _ = 2 * M * π ^ 4 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹) := by
        field_simp
        ring

/-- `G(·, η)` is almost everywhere strongly measurable. -/
theorem IsLatticeBubbleNumerator.aestronglyMeasurable_latticeBubbleIntegrand
    (hN : IsLatticeBubbleNumerator N N₂) (η : EuclideanSpace ℝ (Fin 4))
    {μ : Measure (EuclideanSpace ℝ (Fin 4))} :
    AEStronglyMeasurable (fun ℓ ↦ latticeBubbleIntegrand N ℓ η) μ := by
  have hs : Continuous fun ℓ : EuclideanSpace ℝ (Fin 4) ↦ Del0 ℓ.ofLp * Del0 (ℓ + η).ofLp :=
    (contDiff_Del0_ofLp (n := 0)).continuous.mul
      ((contDiff_Del0_ofLp (n := 0)).continuous.comp (continuous_id.add continuous_const))
  exact (hs.measurable.inv.aestronglyMeasurable).smul
    (hN.contDiff.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable

/-- **`G(·, η)` is integrable on the Brillouin zone** for `|η| ≤ π/3`
(`IsLatticeBubbleNumerator.exists_norm_latticeBubbleIntegrand_le`). -/
theorem IsLatticeBubbleNumerator.integrableOn_cube_latticeBubbleIntegrand
    (hN : IsLatticeBubbleNumerator N N₂) {η : EuclideanSpace ℝ (Fin 4)} (hη : ‖η‖ ≤ π / 3) :
    IntegrableOn (fun ℓ ↦ latticeBubbleIntegrand N ℓ η) (cube (Fin 4) π) := by
  obtain ⟨C, hC⟩ := hN.exists_norm_latticeBubbleIntegrand_le
  have hs : (2 : ℝ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp; norm_num
  have h₀ := (locallyIntegrable_rpow_neg_norm hs (μ := volume)).integrableOn_isCompact
    (isCompact_cube (a := π))
  have h₁ := (locallyIntegrable_rpow_neg_norm_add hs η (μ := volume)).integrableOn_isCompact
    (isCompact_cube (a := π))
  refine Integrable.mono' ((h₀.add h₁).const_mul C)
    (hN.aestronglyMeasurable_latticeBubbleIntegrand η) ?_
  filter_upwards [ae_restrict_mem measurableSet_cube] with ℓ hℓ
  exact hC ℓ hℓ η hη

end Integrand

end CoreLean.WilsonLoop
