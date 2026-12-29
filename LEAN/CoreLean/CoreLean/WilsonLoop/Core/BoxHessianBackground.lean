module

public import CoreLean.WilsonLoop.Core.BoxHessianPureGauge
public import CoreLean.WilsonLoop.Core.FreeHessianUpper

/-!
# The Hessian of the box at a field with small plaquettes

The proof of Core `prop:box-denominator` ("The exponent") compares the bracket `𝖰` of
`eq:data-expansion` at the base `U^r_0 = U_{n,X}(V^r_Λ)` with the bracket `𝖰₀` at a pure gauge, by
the comparison in the proof of `lem:free-hessian`, with the error `(16 ℓ⁵)⁻¹ ‖δ‖₂²`, `ℓ = 1600 M`,
and bounds `𝖰` from above by the test of Schur.

## Main statements

* `MinimiserConstants.exists_box_hessian_of_plaqSmallOn`: at every field with small plaquettes in a
  small and old component, `|𝖰(δ)| ≤ C ‖δ‖₂²`, and `Re 𝖰(δ) ≥ 3 (16 ℓ⁵)⁻¹ ‖δ‖₂²` for the variations
  `δ` on the bonds `Λ_X ∖ G_r`.

## Implementation notes

* **The gauge.** The Core transforms the extension `V^e` of `prop:box-background`(i) into the tree
  gauge of `X`, and bounds the distance of `V^r_Λ = e^{iB_r} V^e` to one by `C (M R_n + M⁶) ε_n`,
  with the bound of `B_r` in `prop:free-data`(ii). Here `V^r_Λ` itself is put into that gauge. Its
  plaquettes in `X` are at most `5 B₈ M⁶ ε_n` (`prop:box-background`(i)), so that its distance to
  one is at most `C M⁷ R_n ε_n` (`lem:box-gauges`(i)). With the factor `ℓ⁵` of the error this asks
  for `M^{12} R_n ε_n` small, which is the condition of the Core.
* **The powers of `M`.** The field here has plaquettes at most `ε`, and the condition is
  `M⁶ R_n ε ≤ κ`: the factor `M R_n` is the size of the box `X`, and `M⁵` that of `ℓ⁵`.

* **The inner domain** is given: the bounds hold for every block size `L^m` beyond a threshold and
  every setback `R₁` at which the comparison of `lem:free-hessian` holds. So they can be used with
  the numbers of `thm:support` at which the action is expanded (`lem:data-action`(iii)), and `𝖰` is
  then the second derivative of that expansion.

## References

Core, `prop:box-denominator` (the exponent), `lem:free-hessian` (the base and the comparison),
`eq:free-hessian-smallness`, `prop:box-background`(i), `eq:data-expansion`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit GaugeGroup Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The conditions `eq:free-hessian-smallness` for the box, with `2 ℓ⁵`, `ℓ = 1600 M`, in the place
of `ℓ⁴`, follow from the smallness of `M⁶ R_n ε` (Core `prop:box-denominator`, the exponent). -/
theorem FreeHessianNumbers.exists_box_smallness (c : FreeHessianNumbers) (L : ℕ) {r B₃ : ℝ}
    (hr : 0 < r) (hB₃ : 0 ≤ B₃) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M R ε : ℝ, 1 ≤ M → 1 ≤ R → 0 ≤ ε → M ^ 6 * R * ε ≤ κ →
      500 * Real.sqrt N * M * R * ε ≤ min (c.Cd * c.εs) r ∧ ε ≤ c.εs ∧
      16 * (8 * Real.sqrt N * c.B₁ * summationC1 L (1 / 2) c.δ₁) *
        (500 * Real.sqrt N * c.B₆ * M * R + B₃) * (2 * (1600 * M) ^ 5) * ε ≤ c.a₂ := by
  have hs := c.εs_pos
  have hd := one_pos.trans_le c.one_le_Cd
  have ha := c.a₂_pos
  have hB₁ := zero_le_one.trans c.one_le_B₁
  have hB₆ := c.B₆_nonneg
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N)
  have h₁ := summationC1_nonneg L (1 / 2) c.δ₁
  let A := 16 * (8 * Real.sqrt N * c.B₁ * summationC1 L (1 / 2) c.δ₁) *
    (500 * Real.sqrt N * c.B₆ + B₃) * (2 * 1600 ^ 5)
  have hA : 0 ≤ A := by positivity
  refine ⟨min (min (c.Cd * c.εs) r / (500 * Real.sqrt N)) (min c.εs (c.a₂ / (A + 1))),
    by positivity, fun M R ε hM hR hε hκ ↦ ?_⟩
  obtain ⟨hκ₁, hκ'⟩ := le_min_iff.mp hκ
  obtain ⟨hκ₂, hκ₃⟩ := le_min_iff.mp hκ'
  have hM₆ : M ≤ M ^ 6 := le_self_pow₀ hM (by norm_num)
  have hMR : M * R * ε ≤ M ^ 6 * R * ε := by gcongr
  have hε' : ε ≤ M * R * ε := le_mul_of_one_le_left hε (one_le_mul_of_one_le_of_one_le hM hR)
  refine ⟨?_, (hε'.trans hMR).trans hκ₂, ?_⟩
  · rw [le_div_iff₀' (by positivity)] at hκ₁
    exact (mul_le_mul_of_nonneg_left hMR (by positivity : 0 ≤ 500 * Real.sqrt N)).trans' (by
      rw [← mul_assoc, ← mul_assoc]) |>.trans hκ₁
  · rw [le_div_iff₀' (by positivity)] at hκ₃
    have h₃ : 500 * Real.sqrt N * c.B₆ * M * R + B₃ ≤
        (500 * Real.sqrt N * c.B₆ + B₃) * (M * R) := by
      nlinarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hM hR) hB₃]
    calc _ ≤ 16 * (8 * Real.sqrt N * c.B₁ * summationC1 L (1 / 2) c.δ₁) *
          ((500 * Real.sqrt N * c.B₆ + B₃) * (M * R)) * (2 * (1600 * M) ^ 5) * ε := by gcongr
      _ = A * (M ^ 6 * R * ε) := by unfold A; ring
      _ ≤ (A + 1) * (M ^ 6 * R * ε) := by gcongr; linarith
      _ ≤ c.a₂ := hκ₃

/-- **The Hessian of the box at a field with small plaquettes** (Core `prop:box-denominator`, the
exponent: `𝖰(δ) ≥ 𝖰₀(δ) - (16 ℓ⁵)⁻¹ ‖δ‖₂²`, `𝖰₀(δ) ≥ (4 ℓ⁵)⁻¹ ‖δ‖₂²`, `ℓ = 1600 M`, and the bound
above by the test of Schur). Here `X` is a small and old component, `V` a field whose plaquettes in
`X` are at most `ε`, with `M⁶ R_n ε` small, and `𝖰` the bracket of `eq:data-expansion` at
`U_{n,X}(V)` (`CubeTestParams.freeHessian`). The bound above holds for every real variation `δ`,
with a constant `C` which depends on `L` and `G` only; the bound below for `δ` on the bonds
`Λ_X ∖ G_r`, extended by zero. At `V = V^r_Λ` one has `ε = 5 B₈ M⁶ ε_n`.

The inner domain is given, with a block size `L^m` beyond a threshold and a setback `R₁` at which
the comparison of `lem:free-hessian` holds with numbers `c`, for the numbers `K` of `thm:minimiser`
and every large block size `M_c`. -/
theorem MinimiserConstants.exists_box_hessian_of_plaqSmallOn [ConnectedSpace G.carrier] {L : ℕ}
    (hL : 28 ≤ L) {r₀ : ℝ} (hr : G.IsLogRadius r₀) (hG : G.LieInput) :
    ∃ (M₀ : ℕ) (CQ : ℝ), 1 ≤ CQ ∧ ∀ m R₁ : ℕ, 1 ≤ m → M₀ ≤ L ^ m →
      ∀ (K : MinimiserConstants G r₀ L) (c : FreeHessianNumbers),
      (∀ᶠ eMc in Filter.atTop, K.IsHessianComparisonNumbers hr hG eMc m R₁ c) →
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ eMc in Filter.atTop,
      ∀ C : CubeSystem, C.L = L → ∀ heMc : eMc ≤ C.mT, eMc ≤ C.eM₂ →
      ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld P.toOperationParams X →
      ∀ (V : GField G (C.cellNum n)) (ε : ℝ),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      (C.M : ℝ) ^ 6 * C.R n * ε ≤ κ →
      (∀ δ : Fin 4 × Site (C.cellNum n) → LieSpace hG,
        ‖(K.cubeTestParams hr hG C eMc heMc).freeHessian 𝔱 n ℓ.ord_le
            ((C.pi n ℓ.ord_le).unionSites X) m R₁ V δ‖ ≤ CQ * ∑ b, ‖δ b‖ ^ 2) ∧
      ∀ (R : SignedPerm (Fin 4)) (δ : Fin 4 × Site (C.cellNum n) → LieSpace hG),
        (∀ b, δ b ≠ 0 → b ∈ ℓ.treatedBoxBonds P X ∧ b ∉ ℓ.boxGaugeTreeAt P X R) →
        3 * (16 * (1600 * (C.M : ℝ)) ^ 5)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
          ((K.cubeTestParams hr hG C eMc heMc).freeHessian 𝔱 n ℓ.ord_le
            ((C.pi n ℓ.ord_le).unionSites X) m R₁ V δ).re := by
  obtain ⟨M₁, hpure⟩ := exists_eventually_box_hessian_pure_gauge hL hr hG
  obtain ⟨M₂, CQ, hCQ, hupper⟩ := exists_norm_freeHessian_le hL hr hG
  refine ⟨max M₁ M₂, CQ, hCQ, fun m R₁ hm hM K c hc ↦ ?_⟩
  obtain ⟨hM₁, hM₂⟩ := max_le_iff.1 hM
  obtain ⟨κ, hκ, hsmall⟩ := c.exists_box_smallness (N := N) L hr.pos K.B₃_nonneg
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hc, hpure m R₁ hm hM₁ K, hupper m R₁ hm hM₂ K c hc] with eMc hc hpure hupper
  intro C hCL heMc hM₂ 𝔱 n ℓ P X hX V ε hV hVκ
  have hZ := hX.isFreeDataRegion
  have hM₁ : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  obtain ⟨hs₁, hε, hs₂⟩ := hsmall C.M (C.R n) ε hM₁ (by exact_mod_cast Nat.one_le_pow _ _ C.L_pos)
    (hZ.plaqSmallOn_nonneg hV) hVκ
  obtain ⟨w, hw, H⟩ := hc.exists_norm_sub_le C hCL heMc hM₂ 𝔱 n ℓ.ord_le _ _ hZ V ε hV hs₁ hε
  have hs : 1 ≤ 2 * (1600 * (C.M : ℝ)) ^ 5 :=
    one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (by linarith))
  refine ⟨hupper C hCL heMc hM₂ 𝔱 n ℓ.ord_le _ _ hZ V ε hV hs₁ hε _ hs hs₂, fun R δ hδ ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (Complex.sub_le_re_of_norm_sub_le (H _ hs hs₂ δ)
    (hpure C hCL heMc hM₂ n ℓ P X hX w hw R δ hδ))
  field_simp
  ring

end CoreLean.WilsonLoop
