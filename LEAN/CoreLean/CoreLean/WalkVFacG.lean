/-
The source `g = D^*(h_□v)` of the projection term of the factor `V_□` (BALABAN_CORE.tex, the proof of `thm:walks`
for `G`, the step "the factor `V_□`"): by `eq:unit-leibniz` with `𝒟 = D^*_ν`,
`D^*_ν(hv_ν) = h(· - e_ν)D^*_νv_ν + (h(· - e_ν) - h)v_ν`, and `D^*_νv_ν(x) = -Ad_{𝐔(x - e_ν, x)}^{-1}(D_νv_ν)(x - e_ν)`
(`Dbw_eq_Dfw`), so that with `|h| ≤ 1`, the first differences of `h` at most `m_h`, and the links with
`‖Ad^{-1}‖ ≤ 2`, `‖g(x)‖ ≤ Σ_ν(2‖(D_νv_ν)(x - e_ν)‖ + m_h‖v_ν(x)‖)`.

* `Ds1_hmul_le`, `Ds1_hmul_site` (with the bounds of `v` and `Dv` at the sites, decaying from `y'`, the neighbour
  `x - e_ν` at the weighted distance at most `1` (`dF_nbr_le`), its scale by `pow_sc_le_dF`).
-/
module

public import CoreLean.WalkVecLocalD
public import CoreLean.WalkDomDiffGlue
public import CoreLean.WalkUnitsL2WDD
public import CoreLean.WalkUnitsL2DD
public import CoreLean.SFInterchange

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The pointwise bound of `D^*(hv)`** by the forward differences of `v` at the neighbours and the values of `v`. -/
lemma Ds1_hmul_le (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (h : Site (SequenceAverages.N0 T) → ℝ)
    (v : Fin 4 → Site (SequenceAverages.N0 T) → Mat) {mh : ℝ} (hh : ∀ x, |h x| ≤ 1)
    (hm : ∀ μ z, |h (z - unit _ μ) - h z| ≤ mh) (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (x : Site (SequenceAverages.N0 T)) :
    ‖Ds1 1 U (fun ν => hmul h (v ν)) x‖ ≤
      ∑ ν, (2 * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖ + mh * ‖v ν x‖) := by
  show ‖∑ ν, Dbw 1 U ν (hmul h (v ν)) x‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  have e := Dd_hmul false U ν h (v ν) x
  rw [Dd_false, Dd_false] at e
  have es : x + sh (n := SequenceAverages.N0 T) false ν = x - unit _ ν := by
    simp only [sh]; simp [sub_eq_add_neg]
  rw [es, SFBounds.Dbw_eq_Dfw T U ν (v ν) x] at e
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg]
    calc |h (x - unit _ ν)| * ‖Ad (U ν (x - unit _ ν))⁻¹ (Dfw 1 U ν (v ν) (x - unit _ ν))‖
        ≤ 1 * (2 * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖) :=
          mul_le_mul (hh _) (hU _ _ _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hm ν x) (norm_nonneg _)

/-- **`D^*(hv)` at a site from the bounds of `v` and `D_νv_ν` at the sites**:
`‖g(x)‖ ≤ 4(2B_vLe^{ε+κ} + m_hA_va_x)a_xe^{-κd(x, y')}`, `ε = log L/(RM)`. -/
lemma Ds1_hmul_site (T : SeqDom) (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 T)) (h : Site (SequenceAverages.N0 T) → ℝ)
    (v : Fin 4 → Site (SequenceAverages.N0 T) → Mat) {mh Av Bv κ : ℝ} (y' : Site (SequenceAverages.N0 T))
    (hAv : 0 ≤ Av) (hBv : 0 ≤ Bv) (hκ : 0 ≤ κ) (hmh : 0 ≤ mh) (hh : ∀ x, |h x| ≤ 1)
    (hm : ∀ μ z, |h (z - unit _ μ) - h z| ≤ mh) (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hv : ∀ ν z, ‖v ν z‖ ≤ Av * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc z) * Real.exp (-(κ * T.dF z y')))
    (hDv : ∀ ν z, ‖Dfw 1 U ν (v ν) z‖ ≤ Bv * (T.L : ℝ) ^ (T.toDomSeq).sc z * Real.exp (-(κ * T.dF z y')))
    (x : Site (SequenceAverages.N0 T)) :
    ‖Ds1 1 U (fun ν => hmul h (v ν)) x‖ ≤
      4 * (2 * Bv * T.L * Real.exp (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) + κ) +
        mh * Av * (T.L : ℝ) ^ (T.toDomSeq).sc x) * (T.L : ℝ) ^ (T.toDomSeq).sc x * Real.exp (-(κ * T.dF x y')) := by
  set ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) with hεd
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hε0 : 0 ≤ ε := div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hLx : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc x := by positivity
  refine (Ds1_hmul_le T U h v hh hm hU x).trans ?_
  have hterm : ∀ ν : Fin 4, 2 * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖ + mh * ‖v ν x‖ ≤
      (2 * Bv * T.L * Real.exp (ε + κ) + mh * Av * (T.L : ℝ) ^ (T.toDomSeq).sc x) *
        (T.L : ℝ) ^ (T.toDomSeq).sc x * Real.exp (-(κ * T.dF x y')) := by
    intro ν
    have hd1 := (dF_nbr_le hRM x ν).2
    have hd0 := T.dF_nonneg x (x - unit _ ν)
    -- the scale of the neighbour
    have hsc : (T.L : ℝ) ^ (T.toDomSeq).sc (x - unit _ ν) ≤ T.L * (T.L : ℝ) ^ (T.toDomSeq).sc x * Real.exp ε := by
      refine (pow_sc_le_dF T x (x - unit _ ν)).1.trans ?_
      gcongr
      nlinarith
    -- the decay at the neighbour
    have hdec : Real.exp (-(κ * T.dF (x - unit _ ν) y')) ≤ Real.exp κ * Real.exp (-(κ * T.dF x y')) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have htri := T.dF_triangle x (x - unit _ ν) y'
      nlinarith
    have h1 : 2 * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖ ≤
        2 * Bv * T.L * Real.exp (ε + κ) * (T.L : ℝ) ^ (T.toDomSeq).sc x * Real.exp (-(κ * T.dF x y')) := by
      calc 2 * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖
          ≤ 2 * (Bv * (T.L : ℝ) ^ (T.toDomSeq).sc (x - unit _ ν) * Real.exp (-(κ * T.dF (x - unit _ ν) y'))) := by
            gcongr; exact hDv ν _
        _ ≤ 2 * (Bv * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc x * Real.exp ε) *
              (Real.exp κ * Real.exp (-(κ * T.dF x y')))) := by
            gcongr
        _ = _ := by rw [Real.exp_add]; ring
    have h2 : mh * ‖v ν x‖ ≤ mh * Av * (T.L : ℝ) ^ (T.toDomSeq).sc x * (T.L : ℝ) ^ (T.toDomSeq).sc x *
        Real.exp (-(κ * T.dF x y')) := by
      calc mh * ‖v ν x‖ ≤ mh * (Av * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc x) * Real.exp (-(κ * T.dF x y'))) := by
            gcongr; exact hv ν x
        _ = _ := by rw [show 2 * (T.toDomSeq).sc x = (T.toDomSeq).sc x + (T.toDomSeq).sc x by ring, pow_add]; ring
    calc 2 * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖ + mh * ‖v ν x‖ ≤ _ + _ := add_le_add h1 h2
      _ = _ := by ring
  refine (Finset.sum_le_sum fun ν _ => hterm ν).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end WalkLocal
end CoreLean

end
