module

public import CoreLean.WilsonLoop.Lattice.ComplexTransport
public import CoreLean.WilsonLoop.Proof.RunCauchyRadius

/-!
# A point of the neighbourhood of a step as one small move — [WL] `eq:space-of-step`

The transports of [WL] `lem:tensor-size` and `eq:group-product` are bounded for a configuration
which is presented by moves `e^{iB¹}⋯e^{iBᵐ}U` of a gauge field `U`, with a bound on the sum of the
operator norms of the moves at each fine bond (`UnitaryRep.norm_transportC_le_of_forall_le`). This
file gives the presentation by one move on the sets `𝒮_n(U)|_X` of `eq:space-of-step`: a pair of
`𝒮_n(U)|_X` is `e^{iB}U` on the bonds of `X`, with `‖B‖ ≤ 𝖺_n L^{-n}` on every fine bond. For small
`γ` the radius `𝖺_n` is at most `ĝ_n^{1/2}`.

## Main statements

* `IsStepNbhdRep.norm_spacing_smul_form_lt`: `‖α(b)‖ < 𝖺_n L^{-n}` for `α = a₀ A'`.
* `exists_transportMove_of_mem_stepNbhd`: the presentation by one move on the whole lattice.
* `exists_singleton_moves_of_mem_stepNbhd`: the same for the list `[B]`, in the form of the
  hypotheses of the transport estimates at the bonds of a path.
* `eventually_couplingThreshold_le_sqrt`: a threshold is at most `g^{1/2}` for small `g`.
* `PreCouplingConstants.eventually_stepRadius_le_sqrt_ref`: `𝖺_n ≤ ĝ_n^{1/2}` for small `γ`,
  uniformly in the tube settings, the histories and the orders.
* `sum_norm_singleton_le_sqrt_mul_div`: the bound of the list `[B]` from a bound of `B` in the
  normalised Hilbert–Schmidt norm.

## Implementation notes

* The presentation is not unique. The transports are bounded along the presentation given here;
  equality of the transports of two presentations of one configuration is not claimed.
* The set `stepNbhd` measures the form by the operator norm, so its presentation loses no factor.
  From a bound `|B| ≤ 𝔯 L^{-n}` in the norm of [WL] the operator norm is at most `√N 𝔯 L^{-n}`.
  This is the factor `√N` of `c'_π = 2 √N c_π`: it enters once, in the radius or in the
  constant.

## References

[WL] `def:dressed-loop`(iii), `eq:step-radius`, `eq:space-of-step`, `lem:tensor-size`,
`eq:group-product`, `lem:new-insertions`, `app:constants`.
-/

public section

open Filter

open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

/-! ### The presentation by one move -/

section Move

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {β cF : ℝ} {n : ℕ} {a r : ℝ}
  {X : Finset (Site S.size)} {q : PairOn N X}

/-- **The size of the exponent of a point of `𝒮_n(U)`** ([WL] `eq:space-of-step`):
`‖α(b)‖ < 𝖺_n L^{-n}` for `α = a₀ A'` on the bonds of `X`, in the operator norm. -/
theorem IsStepNbhdRep.norm_spacing_smul_form_lt {U : Config N S.size} {A' : Form1 N S.size}
    (h : IsStepNbhdRep G S β cF n a U q A') {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn X) :
    ‖(S.spacing 0 : ℂ) • A' b.1 b.2‖ < a / (S.L : ℝ) ^ n := by
  have hn := S.spacing_pos n
  have hratio : S.spacing 0 / S.spacing n = ((S.L : ℝ) ^ n)⁻¹ := by
    rw [S.spacing_div_spacing, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le, div_eq_mul_inv,
    ← hratio, mul_div_assoc', lt_div_iff₀ hn]
  calc S.spacing 0 * ‖A' b.1 b.2‖ * S.spacing n = S.spacing n * ‖A' b.1 b.2‖ * S.spacing 0 := by
        ring
    _ < a * S.spacing 0 := mul_lt_mul_of_pos_right (h.form_lt b hb) (S.spacing_pos 0)

/-- **A point of `𝒮_n(U)|_X` is one small move of `U`** ([WL] `eq:space-of-step`, the presentation
`𝐔 = e^{iα}U` of `lem:tensor-size` and `eq:group-product`): there is a form `B` with values in
`𝔤^c` and `‖B‖ ≤ r L^{-n}` on all fine bonds, `r ≥ 𝖺_n`, such that `𝐔 = e^{iB}U` on the bonds of
`X`. The bound off the bonds of `X` costs nothing: a form for `X` may be taken zero there. -/
theorem exists_transportMove_of_mem_stepNbhd {U : GField G S.size}
    (hq : q ∈ stepNbhd G S β cF n a U.toConfig X) (har : a ≤ r) :
    ∃ B : Form1 N S.size,
      (∀ μ x, B μ x ∈ G.lieC ∧ ‖B μ x‖ ≤ r / (S.L : ℝ) ^ n) ∧
      ∀ b : bondsIn X, q.U b = expU (Complex.I • B b.1.1 b.1.2) * U.toConfig b.1.1 b.1.2 := by
  obtain ⟨A', h⟩ := hq
  obtain ⟨γ, hγ, hγa, -⟩ := h.size
  have hr : 0 ≤ r := hγ.trans (hγa.le.trans har)
  refine ⟨fun μ x ↦ if (μ, x) ∈ bondsIn X then (S.spacing 0 : ℂ) • A' μ x else 0,
    fun μ x ↦ ?_, fun b ↦ ?_⟩
  · dsimp only
    split_ifs with hb
    · exact ⟨GaugeGroup.ofReal_smul_mem_lieC (h.form_mem _ hb) _,
        (h.norm_spacing_smul_form_lt hb).le.trans (by gcongr)⟩
    · exact ⟨⟨0, G.zero_mem_lie, 0, G.zero_mem_lie, by simp⟩, by rw [norm_zero]; positivity⟩
  · simp only [h.eq, Prod.mk.eta, b.2, ite_true, smul_smul]

/-- **The hypotheses of the transport estimates at a point of `𝒮_n(U)|_X`** ([WL]
`eq:group-product`: "the complex part of its points being less than `𝔯 L^{-(k+1)}` on a fine
bond"): `exists_transportMove_of_mem_stepNbhd` for the list `[B]`, at the positive bond of every
bond `t` of the lattice, as in `UnitaryRep.norm_transportC_le_of_forall_le` and
`InsertionGroup.norm_tprod_transportC_le`. -/
theorem exists_singleton_moves_of_mem_stepNbhd {U : GField G S.size}
    (hq : q ∈ stepNbhd G S β cF n a U.toConfig X) (har : a ≤ r) :
    ∃ B : Form1 N S.size,
      (∀ t : Bond S.size, ∀ B' ∈ [B], B' t.posCoord.1 t.posCoord.2 ∈ G.lieC) ∧
      (∀ t : Bond S.size,
        ([B].map fun B' ↦ ‖B' t.posCoord.1 t.posCoord.2‖).sum ≤ r / (S.L : ℝ) ^ n) ∧
      ∀ b : bondsIn X, q.U b = expU (Complex.I • B b.1.1 b.1.2) * U.toConfig b.1.1 b.1.2 := by
  obtain ⟨B, hB, hU⟩ := exists_transportMove_of_mem_stepNbhd hq har
  exact ⟨B, by simpa using fun t ↦ (hB _ _).1, by simpa using fun t ↦ (hB _ _).2, hU⟩

end Move

/-! ### The radius at the reference coupling -/

/-- **A threshold is at most the square root of the coupling** for small couplings:
`c g (log g⁻²)^p ≤ g^{1/2}`, since the quotient is `2^p c h (log h⁻²)^p` at `h = g^{1/2}`
(`tendsto_couplingThreshold`). -/
theorem eventually_couplingThreshold_le_sqrt (c p : ℝ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), couplingThreshold c p g ≤ √g := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨(Real.sqrt_zero ▸ Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ hg ↦ Real.sqrt_pos.2 hg⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hsqrt.eventually
    ((tendsto_couplingThreshold (c * 2 ^ p) p).eventually_le_const one_pos)] with g hg h
  have hlog : Real.log (g ^ (-2 : ℤ)) = 2 * Real.log (√g ^ (-2 : ℤ)) := by
    rw [Real.log_zpow_neg_two, Real.log_zpow_neg_two, Real.log_sqrt hg.1.le]
    ring
  have hg₁ : √g < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hg.2)
  have hlog₀ : 0 ≤ Real.log (√g ^ (-2 : ℤ)) :=
    (Real.log_zpow_neg_two_pos (Real.sqrt_pos.2 hg.1) hg₁).le
  calc couplingThreshold c p g = √g * couplingThreshold (c * 2 ^ p) p √g := by
        rw [couplingThreshold, couplingThreshold, hlog, Real.mul_rpow zero_le_two hlog₀]
        linear_combination
          (-(c * 2 ^ p * Real.log (√g ^ (-2 : ℤ)) ^ p)) * Real.mul_self_sqrt hg.1.le
    _ ≤ √g := mul_le_of_le_one_right (Real.sqrt_nonneg g) h

/-- **The radius of the step is at most the square root of the reference coupling** ([WL]
`eq:step-radius`, `app:constants`, stage 6): for `c_𝖿 ≥ 0` fixed before `γ`,
`𝖺_n ≤ ĝ_n^{1/2}` for all tube settings of the constants `C` at a small `γ`, all histories `x` and
all orders `n`. The bound reads no representation. -/
theorem PreCouplingConstants.eventually_stepRadius_le_sqrt_ref {L : ℕ}
    (C : PreCouplingConstants L) {cf : ℝ} (hcf : 0 ≤ cf) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (x : ℕ → ℝ) (n : ℕ),
      stepRadius cf ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n) ≤
        √(S.ref n) := by
  filter_upwards [ParameterConstants.TubeSetting.eventually_forall_ref
    (eventually_couplingThreshold_le_sqrt (cf / 2 * C.Cα₀) C.q₀)] with γ h hγ S x n
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
  exact (mul_couplingThreshold ..).trans_le (h (C.toParameterConstants γ hγ) le_rfl S n)

/-! ### The normalised Hilbert–Schmidt norm -/

/-- **The bound of one move from its Hilbert–Schmidt norm** ([WL] `app:constants`, "Norms":
`‖Y‖ ≤ √N |Y|`): if `|B(b)| ≤ r / s` at a bond, the sum of the operator norms of the list `[B]`
there is at most `√N r / s`. With `s = L^n` this is the hypothesis of the transport estimates at
the radius `√N r`. -/
theorem sum_norm_singleton_le_sqrt_mul_div {N n : ℕ} (B : Form1 N n) {s r : ℝ} {μ : Fin 4}
    {x : Site n} (h : hs (B μ x) ≤ r / s) :
    ([B].map fun A ↦ ‖A μ x‖).sum ≤ √N * r / s := by
  rw [List.map_singleton, List.sum_singleton, mul_div_assoc]
  exact (opNorm_le_sqrt_mul_hs _).trans (by gcongr)

end CoreLean.WilsonLoop
