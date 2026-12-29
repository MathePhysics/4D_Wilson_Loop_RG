module

public import CoreLean.WilsonLoop.Core.BackgroundFieldFirstOrder
public import CoreLean.WilsonLoop.Core.BoxShellWeight

/-!
# The action of the minimiser at moved data to the second order

Steps (3), (4), (5a) and (6) of the proof of `prop:wilson-terms` in the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`), at any base `(V₀, U₀)` of the background field.  The
minimiser for the data `V = e^{iB}V₀` is a gauge transform of `e^{ia₀𝓗}U₀`, `𝓗 = 𝓗(𝔟_B)`, and
`𝓗 = K + 𝓗₂` with the part `K` of the first order in `B` (`DomainSeq.supportBackgroundDeriv`).
The expansion of the action to the second order in `𝓗`, with `K` in the place of `𝓗` in its terms,
is

`A(ζ, e^{ia₀𝓗}U₀) = A(ζ, U₀) + d/dt|₀ A(ζ, e^{ia₀tK}U₀) + ½ Σ_p ζ(p) |a₀²(D_{U₀}K)(p)|² + O`,

and `O` is a multiple of the count `Σ_p |ζ(p)| (a₀/a_{j(p)})⁴` of step (0).  What is left of the
proof of the proposition is the comparison of `U₀` with the background of the box (step (2)) and the
bound of the term of the first order (step (5b)).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.norm_plaquetteActionOn_minimiser_sub_le`:
  the expansion for a weight of the plaquettes, at a base with small plaquettes.
* `CoreLean.WilsonLoop.Label.IsSmallOld.wilsonTerms_split`: the two sides of `eq:wilson-terms-split`
  differ by the same number as those of `eq:wilson-terms`.

## Implementation notes

* For the weight `ζ = ζ_X (1 - ζ₁)` and the sequence `{Ω^X_i}` of the last stage the sum on the
  right is at most `12 N (100 L² M R_{h+1})⁴`
  (`CoreLean.WilsonLoop.Label.IsSmallOld.sum_boxShellActionWeight_mul_le`).  With `r = 2 C_d a_⋆`
  and `δ = δ'_n` the terms without `α` belong to the first number of `η_W`, and those with
  `α = α_ζ` of `eq:wilson-base-plaquettes` to the third and the fourth.

## References

* Core, `prop:wilson-terms` (steps (3)--(6) of the proof), `eq:wilson-terms-split`,
  `thm:background-field`(ii), (iii),
  `lem:action`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The action of the minimiser at moved data to the second order** (Core, `prop:wilson-terms`,
steps (3), (4), (5a) and (6)): let `(V₀, U₀)` be a base of the background field on the polydisc of
radius `r` with the bound `B₆`, `V` data with the real rows `B` against `V₀`, `‖B‖_∞ ≤ δ < r`,
`B₆δ ≤ ρ ≤ 1/1024`, and let the plaquettes of `U₀` with `ζ(p) ≠ 0` be at most `α (a₀/a_{j(p)})²`.
Then
`A(ζ, U^{ax}(V)) - A(ζ, U₀) - d/dt|₀ A(ζ, e^{ia₀tK}U₀) - ½ Σ_p ζ(p) |a₀²(D_{U₀}K)(p)|²` is at most
`(2(512ρ)³ + 8ρ²α + 4B₆δ²α/r + 8ρB₆δ²/r) Σ_p |ζ(p)| (a₀/a_{j(p)})⁴`. -/
theorem DomainSeq.IsSupportBackgroundBase.norm_plaquetteActionOn_minimiser_sub_le {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
    {W : Finset (Site S.size)} {a₀v r B₆ : ℝ} {V₀ : Data G S} {U₀ : GField G S.size}
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆)
    {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hV : WilsonLoop.layerRows V (V₀.toLayer D) = B) (hB : ∀ c, B c ∈ G.lie) {δ ρ α : ℝ}
    (hBδ : ‖B‖ ≤ δ) (hδr : δ < r) (hB₆ : 0 ≤ B₆) (hρ : 0 < ρ) (hδρ : B₆ * δ ≤ ρ)
    (hρs : ρ ≤ 1 / 1024)
    (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512) {W' : Finset (Site S.size)}
    {ζ : Site S.size × Fin 4 × Fin 4 → ℝ}
    (hP : ∀ p ∈ plaquettesIn W', ζ p ≠ 0 →
      (plaqDev U₀ p : ℝ) ≤ α * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 2) :
    ‖plaquetteActionOn W' ζ (D.complexAxialMinimiser hG W V₀ U₀ r B₆ V) -
        plaquetteActionOn W' ζ U₀.toConfig -
        fderiv ℂ (fun X ↦ plaquetteActionOn W' ζ (expMul ((S.spacing 0 : ℝ) : ℂ) X U₀.toConfig)) 0
          (D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B) -
        ((1 / 2 * ∑ p ∈ plaquettesIn W', ζ p * (S.spacing 0 ^ 2 *
          hs (D1 ((S.spacing 0 : ℝ) : ℂ) U₀.toConfig (D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B)
            p.2.1 p.2.2 p.1)) ^ 2 : ℝ) : ℂ)‖ ≤
      (2 * (512 * ρ) ^ 3 + 8 * ρ ^ 2 * α + 4 * B₆ * δ ^ 2 * α / r + 8 * ρ * B₆ * δ ^ 2 / r) *
        ∑ p ∈ plaquettesIn W', |ζ p| * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 4 := by
  have hr : 0 < r := ((norm_nonneg B).trans hBδ).trans_lt hδr
  have hBC (c) : B c ∈ G.lieC := GaugeGroup.lie_subset_lieC (hB c)
  have hBr := hBδ.trans_lt hδr
  have hle : B₆ * ‖B‖ ≤ ρ := (mul_le_mul_of_nonneg_left hBδ hB₆).trans hδρ
  have key := norm_plaquetteActionOn_expMul_sub_le (G := G) (W := W') (ζ := ζ)
    (ρ := ρ) (ρ' := 2 * B₆ * δ ^ 2 / r) (GField.isGField_toConfig U₀) (S.spacing_pos 0) hα hαs
    hρ hρs (a := fun p ↦ S.spacing (D.plaqMinLayer p))
    (fun p _ _ ↦ S.spacing_monotone (Nat.zero_le _)) hP
    (fun p _ _ ↦ (h.isPlaquetteFormBound_complexAxialForm hV ⟨hBC, hBr.le⟩ p).mono hle)
    (fun p _ _ ↦ (h.isPlaquetteFormBound_supportBackgroundDeriv hr hBC p).mono hle)
    (fun p _ _ ↦ (h.isPlaquetteFormBound_sub hV hBC hBr p).mono (by gcongr))
    fun μ x ↦ (h.supportBackgroundDeriv_mem_lie hr hB μ x).1
  have hgauge : plaquetteActionOn W' ζ (D.complexAxialMinimiser hG W V₀ U₀ r B₆ V) =
      plaquetteActionOn W' ζ (expMul ((S.spacing 0 : ℝ) : ℂ)
        (D.complexAxialForm hG W V₀ U₀ r B₆ V) U₀.toConfig) := by
    rw [complexAxialMinimiser_eq_gauge, RetainedSmallField.SignedPerm.expMul_eq_moveC]
    exact plaquetteActionOn_eq_of_eqOnBondsIn_gauge fun _ _ ↦ rfl
  rw [hgauge]
  refine key.trans_eq (congrArg (· * _) ?_)
  ring

omit [NeZero N] in
/-- **`eq:wilson-terms-split` from `eq:wilson-terms`** (Core, the first lines of the proof of
`prop:wilson-terms`): for any couplings `w` of the plaquettes (the Core's `g''_n(·)^{-2}`), any
configurations `U'` and `U₀'` (the Core's `U''_{n,X}` and `U^r_0`), and any form `K`, with
`K_B = g^{-1}K`, the left side of `eq:wilson-terms-split` minus the terms on its right side other
than `𝓞_in` is the left side of `eq:wilson-terms` plus `(2g²)⁻¹ Σ_p ζ(p)|a₀²(D_{U₀}K)(p)|²`.  So the
two identities have the same `𝓞_in`. -/
theorem Label.IsSmallOld.wilsonTerms_split {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (W : Finset (Site C.size)) (w : Site C.size × Fin 4 × Fin 4 → ℝ) (g a : ℝ)
    (U' U₀' U₀ : Config N C.size) (K : Form1 N C.size) :
    -(plaquetteActionOn W (fun p ↦ w p * ℓ.boxActionWeight X p) U').re +
        g⁻¹ ^ 2 * (plaquetteActionOn W (ℓ.boxActionWeight X) U₀').re -
      (-(plaquetteActionOn W (fun p ↦ (w p - g⁻¹ ^ 2) * ℓ.boxShellActionWeight P X p) U').re -
          (plaquetteActionOn W (fun p ↦ w p * ℓ.boxOldActionWeight P X p) U').re -
        1 / 2 * ∑ p ∈ plaquettesIn W, a ^ 4 * ℓ.boxShellActionWeight P X p *
          hs (D1 (a : ℂ) U₀ (((g⁻¹ : ℝ) : ℂ) • K) p.2.1 p.2.2 p.1) ^ 2) =
      g⁻¹ ^ 2 * (plaquetteActionOn W (ℓ.boxActionWeight X) U₀').re -
        g⁻¹ ^ 2 * (plaquetteActionOn W (ℓ.boxShellActionWeight P X) U').re +
        g⁻¹ ^ 2 / 2 * ∑ p ∈ plaquettesIn W, ℓ.boxShellActionWeight P X p *
          (a ^ 2 * hs (D1 (a : ℂ) U₀ K p.2.1 p.2.2 p.1)) ^ 2 := by
  have h₁ : (plaquetteActionOn W (fun p ↦ w p * ℓ.boxActionWeight X p) U').re =
      (plaquetteActionOn W (fun p ↦ (w p - g⁻¹ ^ 2) * ℓ.boxShellActionWeight P X p) U').re +
        (plaquetteActionOn W (fun p ↦ w p * ℓ.boxOldActionWeight P X p) U').re +
        g⁻¹ ^ 2 * (plaquetteActionOn W (ℓ.boxShellActionWeight P X) U').re := by
    simp only [plaquetteActionOn, Complex.re_sum, Complex.re_ofReal_mul, mul_sum,
      ← sum_add_distrib, hX.boxActionWeight_eq_add]
    exact sum_congr rfl fun p _ ↦ by ring
  have h₂ : ∑ p ∈ plaquettesIn W, a ^ 4 * ℓ.boxShellActionWeight P X p *
        hs (D1 (a : ℂ) U₀ (((g⁻¹ : ℝ) : ℂ) • K) p.2.1 p.2.2 p.1) ^ 2 =
      g⁻¹ ^ 2 * ∑ p ∈ plaquettesIn W, ℓ.boxShellActionWeight P X p *
        (a ^ 2 * hs (D1 (a : ℂ) U₀ K p.2.1 p.2.2 p.1)) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [D1_smul, RegularAverages.hs_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [h₁, h₂]
  ring

end CoreLean.WilsonLoop
