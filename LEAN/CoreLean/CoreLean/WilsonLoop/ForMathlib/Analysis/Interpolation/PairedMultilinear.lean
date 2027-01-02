module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.PairedReadings
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Complex.ExpMulProd
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# The interpolation distance of a product of readings

A reading which is multilinear in finitely many others, such as the tensor product of the closed
tests of a family of groups, has an interpolation distance which is linear in those of its factors:
`D_θ(Φ(f)) ≤ e ‖Φ‖ m ∑ D_θ(f_i) / m_i` if `‖f_i‖ ≤ m_i` and `m = ∏ m_i`.  One approximant is chosen
for each factor, on the whole family of tests, and the approximant of the product is the product of
these.  This is the product case of the estimates after `eq:interpolation-distance` in the
Supplement; `pairedDist_integral_le` is the case of an integral.

## Main statements

* `ContinuousMultilinearMap.norm_image_sub_le_prod_mul_sum`: telescoping with a relative bound on
  each factor.
* `pairedDist_multilinear_le`: the distance of a product.

## Implementation notes

The number `m_i` bounds the factor in both runs.  All factors are readings on the tests `P` of the
product; a factor which depends on a part of the test only is pulled back first, which costs
nothing by `pairedDist_le_of_comp`.

If the relative errors `‖f_i - b_i‖ / m_i` of the approximants add up to more than one, the
approximant zero of the product is no worse.

## References

Supplement, `eq:interpolation-distance`, `eq:joint-mass` and `eq:attached-distance`.
-/

public section

open Finset

open scoped ENNReal

variable {𝕜 ι G : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- **Telescoping for a multilinear map**: arguments of norms at most `c_i` which differ by at most
`c_i d_i` have values which differ by at most `‖Φ‖ (∏ c_i) ∑ d_i`. -/
theorem ContinuousMultilinearMap.norm_image_sub_le_prod_mul_sum
    (Φ : ContinuousMultilinearMap 𝕜 E G) {x y : ∀ i, E i} {c d : ι → ℝ} (hx : ∀ i, ‖x i‖ ≤ c i)
    (hy : ∀ i, ‖y i‖ ≤ c i) (hxy : ∀ i, ‖x i - y i‖ ≤ c i * d i) :
    ‖Φ x - Φ y‖ ≤ ‖Φ‖ * ((∏ i, c i) * ∑ i, d i) := by
  classical
  refine (Φ.norm_image_sub_le' x y).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  calc ∏ j, (if j = i then ‖x i - y i‖ else max ‖x j‖ ‖y j‖)
      ≤ ∏ j, c j * (if j = i then d i else 1) := by
        refine prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
        · split_ifs
          exacts [norm_nonneg _, (norm_nonneg _).trans (le_max_left _ _)]
        · split_ifs with h
          · exact h ▸ hxy i
          · simpa using ⟨hx j, hy j⟩
    _ = (∏ j, c j) * d i := by rw [prod_mul_distrib, prod_ite_eq' univ i, ite_eq_left (mem_univ i)]

variable {P : Type*} {V : ∀ i, Submodule 𝕜 (lp (fun _ : P ↦ E i) ∞)}
  {W : Submodule 𝕜 (lp (fun _ : P ↦ G) ∞)} {Q : Set (P × P)} {θ t : ℝ} {m : ι → ℝ}
  {Φ : ContinuousMultilinearMap 𝕜 E G}

/-- One choice of approximants `b_i` of the factors, with the product `w`, bounds the K-functional
of the product. -/
private theorem kFunctional_multilinear_le_cost {f b : ∀ i, V i} {F w : W} (hm : ∀ i, 0 < m i)
    (hf : ∀ i, ‖f i‖ ≤ m i)
    (hF : ∀ p, (F : lp (fun _ : P ↦ G) ∞) p = Φ fun i ↦ (f i : lp (fun _ : P ↦ E i) ∞) p)
    (hw : ∀ p, (w : lp (fun _ : P ↦ G) ∞) p = Φ fun i ↦ (b i : lp (fun _ : P ↦ E i) ∞) p)
    (ht : 0 ≤ t) :
    kFunctional (normSeminorm 𝕜 W) (pairedOsc W Q) t F ≤
      Real.exp 1 * ‖Φ‖ * (∏ i, m i) *
        ∑ i, (m i)⁻¹ * (‖f i - b i‖ + t * pairedOsc (V i) Q (b i)) := by
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ (hm i).le
  have hu (i) : 0 ≤ (m i)⁻¹ * ‖f i - b i‖ := mul_nonneg (inv_nonneg.2 (hm i).le) (norm_nonneg _)
  have hv (i) : 0 ≤ (m i)⁻¹ * pairedOsc (V i) Q (b i) :=
    mul_nonneg (inv_nonneg.2 (hm i).le) (apply_nonneg _ _)
  have hV : 0 ≤ ∑ i, (m i)⁻¹ * pairedOsc (V i) Q (b i) := sum_nonneg fun i _ ↦ hv i
  have hcost : ∑ i, (m i)⁻¹ * (‖f i - b i‖ + t * pairedOsc (V i) Q (b i)) =
      ∑ i, (m i)⁻¹ * ‖f i - b i‖ + t * ∑ i, (m i)⁻¹ * pairedOsc (V i) Q (b i) := by
    simp only [mul_add, sum_add_distrib, mul_sum, mul_left_comm t]
  rw [hcost]
  rcases le_total (∑ i, (m i)⁻¹ * ‖f i - b i‖) 1 with h1 | h1
  · have hprod : ∏ i, m i * (1 + (m i)⁻¹ * ‖f i - b i‖) ≤ Real.exp 1 * ∏ i, m i := by
      simpa using Real.exp_mul_prod_mul_one_add_le (u₀ := 0) (fun i ↦ (hm i).le) hu
        (by rwa [zero_add])
    -- Telescoping, with the costs `D / m_i` of the changes of the factors.
    have key {x y : ∀ i, E i} {D : ι → ℝ} (hD : ∀ i, 0 ≤ (m i)⁻¹ * D i)
        (hx : ∀ i, ‖x i‖ ≤ m i * (1 + (m i)⁻¹ * ‖f i - b i‖))
        (hy : ∀ i, ‖y i‖ ≤ m i * (1 + (m i)⁻¹ * ‖f i - b i‖)) (hxy : ∀ i, ‖x i - y i‖ ≤ D i) :
        ‖Φ x - Φ y‖ ≤ Real.exp 1 * ‖Φ‖ * (∏ i, m i) * ∑ i, (m i)⁻¹ * D i := by
      have hS : 0 ≤ ∑ i, (m i)⁻¹ * D i := sum_nonneg fun i _ ↦ hD i
      refine (Φ.norm_image_sub_le_prod_mul_sum hx hy (d := fun i ↦ (m i)⁻¹ * D i)
        fun i ↦ (hxy i).trans ?_).trans ?_
      · calc D i = m i * ((m i)⁻¹ * D i) := (mul_inv_cancel_left₀ (hm i).ne' _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (hm i).le (le_add_of_nonneg_right (hu i))) (hD i)
      · calc _ ≤ ‖Φ‖ * ((Real.exp 1 * ∏ i, m i) * ∑ i, (m i)⁻¹ * D i) := by gcongr
          _ = _ := by ring
    have hb (p i) := lp.norm_coe_apply_le_mul_one_add (h := b i) (hm i) (hf i) p
    have hM : ‖F - w‖ ≤
        Real.exp 1 * ‖Φ‖ * (∏ i, m i) * ∑ i, (m i)⁻¹ * ‖f i - b i‖ := by
      refine lp.norm_le_of_forall_le
        (mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ hu i)) fun p ↦ ?_
      refine (congrArg norm (congrArg₂ (· - ·) (hF p) (hw p))).trans_le ?_
      exact key hu (fun i ↦ ((lp.norm_apply_le_norm ENNReal.top_ne_zero _ _).trans (hf i)).trans
        (le_mul_of_one_le_right (hm i).le (le_add_of_nonneg_right (hu i)))) (hb p)
        fun i ↦ lp.norm_coe_apply_sub_le (f i) (b i) p
    have hR : pairedOsc W Q w ≤
        Real.exp 1 * ‖Φ‖ * (∏ i, m i) * ∑ i, (m i)⁻¹ * pairedOsc (V i) Q (b i) := by
      refine (pairedOsc_le_iff (by positivity)).2 fun p p' hpp ↦ ?_
      rw [hw p, hw p']
      exact key hv (hb p) (hb p') fun i ↦ norm_sub_le_pairedOsc hpp (b i)
    refine (kFunctional_le ht F w).trans
      ((add_le_add hM (mul_le_mul_of_nonneg_left hR ht)).trans_eq ?_)
    ring
  · -- The approximant zero suffices.
    have hFn : ‖F‖ ≤ ‖Φ‖ * ∏ i, m i := lp.norm_le_of_forall_le (by positivity) fun p ↦
      (congrArg norm (hF p)).trans_le <| Φ.le_opNorm_mul_prod_of_le fun i ↦
        (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _).trans (hf i)
    refine (kFunctional_le_left ht F).trans (hFn.trans ?_)
    calc ‖Φ‖ * ∏ i, m i = 1 * ‖Φ‖ * (∏ i, m i) * 1 := by ring
      _ ≤ _ := by
        gcongr
        · exact Real.one_le_exp zero_le_one
        · exact h1.trans (le_add_of_nonneg_right (mul_nonneg ht hV))

/-- **The interpolation distance of a product** (Supplement, after `eq:interpolation-distance`, for
the tensor of a family in `eq:attached-distance`): if the reading `F` is `Φ(f)` at every test, with
`Φ` multilinear, and `‖f_i‖ ≤ m_i`, then
`D_θ(F) ≤ e ‖Φ‖ (∏ m_i) ∑ D_θ(f_i) / m_i`.  The hypothesis `hW` says that products of approximants
are admissible.  The number `m_i` bounds the factor in both runs. -/
theorem pairedDist_multilinear_le (Φ : ContinuousMultilinearMap 𝕜 E G)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hW : ∀ b : ∀ i, V i, ∃ w ∈ W, ∀ p, w p = Φ fun i ↦ (b i : lp (fun _ : P ↦ E i) ∞) p)
    (f : ∀ i, V i) (hf : ∀ i, ‖f i‖ ≤ m i) (F : W)
    (hF : ∀ p, (F : lp (fun _ : P ↦ G) ∞) p = Φ fun i ↦ (f i : lp (fun _ : P ↦ E i) ∞) p) :
    pairedDist W Q θ F ≤
      Real.exp 1 * ‖Φ‖ * (∏ i, m i) * ∑ i, pairedDist (V i) Q θ (f i) / m i := by
  have hm₀ (i) : 0 ≤ m i := (norm_nonneg _).trans (hf i)
  by_cases h0 : ∃ i, m i = 0
  · -- A factor which vanishes.
    obtain ⟨i, hi⟩ := h0
    have hfi : f i = 0 := norm_le_zero_iff.1 (hi ▸ hf i)
    have hF0 : F = 0 := Subtype.ext <| lp.ext <| funext fun p ↦ by
      rw [hF p]
      exact Φ.map_coord_zero i (by simp [hfi])
    rw [hF0, prod_eq_zero (mem_univ i) hi, mul_zero, zero_mul, pairedDist_zero]
  push Not at h0
  have hm (i) : 0 < m i := (hm₀ i).lt_of_ne' (h0 i)
  have hC : 0 ≤ Real.exp 1 * ‖Φ‖ * ∏ i, m i :=
    mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ hm₀ i)
  set C := Real.exp 1 * ‖Φ‖ * ∏ i, m i
  have hCm (i) : 0 ≤ C * (m i)⁻¹ := mul_nonneg hC (inv_nonneg.2 (hm₀ i))
  refine pairedDist_le fun t ht ↦ ?_
  -- The infima over the approximants, at fixed `t`.
  have hK : kFunctional (normSeminorm 𝕜 W) (pairedOsc W Q) t F ≤
      ∑ i, C * (m i)⁻¹ * kFunctional (normSeminorm 𝕜 (V i)) (pairedOsc (V i) Q) t (f i) := by
    refine le_sum_mul_kFunctional hCm fun b ↦ ?_
    obtain ⟨w, hwW, hw⟩ := hW b
    refine (kFunctional_multilinear_le_cost (w := ⟨w, hwW⟩) hm hf hF hw ht.le).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
  calc _ ≤ ∑ i, C * (m i)⁻¹ * (t ^ θ * pairedDist (V i) Q θ (f i)) :=
        hK.trans <| sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (kFunctional_le_rpow_mul_pairedDist hθ ht.le (f i)) (hCm i)
    _ = _ := by
        simp only [mul_sum, div_eq_mul_inv]
        exact sum_congr rfl fun i _ ↦ by ring
