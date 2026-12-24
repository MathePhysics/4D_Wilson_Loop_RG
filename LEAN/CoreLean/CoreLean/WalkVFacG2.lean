/-
The bounds `eq:vector-local-values` of `v = G_□h_□J` at the sites (BALABAN_CORE.tex, the proof of `thm:walks` for `G`):
from the bounds on the blocks (the form of `cube_vec_ops_U`, `cube_vec_grad_U`, in the Hilbert–Schmidt norm of the four
components), each component in the operator norm (`‖Z‖ ≤ √N|Z|`), at a site `z` of the block of `y`, with
`d(y, y') ≥ d(z, y') - 2` (`dF_bc_le`) and `j(y) = j(z)`; for the difference `D_ν` with the spacing `1`, the factor
`a₀` of `D_ν = a₀D_ν^{(a₀)}`.

* `hs_le_sqrt_nsq`, `Dfw_one_eq`; `vec_site_of`;
* `Ds1_hmul_le'`, `Ds1_hmul_site'`: the bounds of `D^*(hv)` with `|h(x - e_ν) - h(x)|a_x ≤ C_h` at every site in place of a
  global `m_h` (the differences of `h` vanish where the spacings are large).
-/
module

public import CoreLean.WalkVFacG
public import CoreLean.SFShellDecay
public import CoreLean.SFFarTerm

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

lemma hs_le_sqrt_nsq (w : Fin 4 → Mat) (k : Fin 4) : hs (w k) ≤ √(nsq w) := by
  unfold hs nsq
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => hs2_nonneg (w i)) (Finset.mem_univ k))

/-- **The difference of the spacing `1` from that of the spacing `a`.** -/
lemma Dfw_one_eq {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) (U : Config N n) (ν : Fin 4) (w : Site n → Mat) (z : Site n) :
    Dfw 1 U ν w z = a • Dfw a U ν w z := by
  simp only [Dfw, inv_one, one_smul, smul_smul, mul_inv_cancel₀ ha]

/-- **The vector bounds at the sites** from those on the blocks. -/
lemma vec_site_of [NeZero N] (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (v : Fin 4 → Site (SequenceAverages.N0 T) → Mat) {A B κ F : ℝ} (y' : Site (SequenceAverages.N0 T))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hF : 0 ≤ F)
    (hval : ∀ y z, y ∈ detB T.toDomSeq → z ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y →
      √(nsq fun k => v k z) ≤ A * Real.exp (-(κ * T.dF y y')) *
        ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * F + (T.L : ℝ) ^ (T.toDomSeq).sc y * 0))
    (hgrad : ∀ y z, y ∈ detB T.toDomSeq → z ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y → ∀ ν : Fin 4,
      √(nsq fun k => Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) U ν (v k) z) ≤
        B * Real.exp (-(κ * T.dF y y')) * ((T.L : ℝ) ^ (T.toDomSeq).sc y * F + 0)) :
    (∀ ν z, ‖v ν z‖ ≤
      Real.sqrt N * A * Real.exp (2 * κ) * F * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc z) * Real.exp (-(κ * T.dF z y'))) ∧
    (∀ ν z, ‖Dfw 1 U ν (v ν) z‖ ≤
      SequenceAverages.a0 T * Real.sqrt N * B * Real.exp (2 * κ) * F * (T.L : ℝ) ^ (T.toDomSeq).sc z *
        Real.exp (-(κ * T.dF z y'))) := by
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := SequenceAverages.a0_pos T
  -- the decay from the block centre
  have hdec : ∀ z, Real.exp (-(κ * T.dF (bc T.toDomSeq z) y')) ≤ Real.exp (2 * κ) * Real.exp (-(κ * T.dF z y')) :=
    fun z => by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 := T.dF_triangle z (bc T.toDomSeq z) y'
      have h2 := dF_bc_le T z
      nlinarith
  refine ⟨fun ν z => ?_, fun ν z => ?_⟩
  · have h := hval _ z (bc_mem_detB T z) (mem_blk_bc T z)
    rw [sc_bc] at h
    calc ‖v ν z‖ ≤ Real.sqrt N * hs (v ν z) := CoreLean.opNorm_le_sqrt_mul_hs _
      _ ≤ Real.sqrt N * √(nsq fun k => v k z) := by gcongr; exact hs_le_sqrt_nsq (fun k => v k z) ν
      _ ≤ Real.sqrt N * (A * Real.exp (-(κ * T.dF (bc T.toDomSeq z) y')) *
            ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc z) * F + (T.L : ℝ) ^ (T.toDomSeq).sc z * 0)) := by gcongr
      _ ≤ Real.sqrt N * (A * (Real.exp (2 * κ) * Real.exp (-(κ * T.dF z y'))) *
            ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc z) * F + (T.L : ℝ) ^ (T.toDomSeq).sc z * 0)) := by
          gcongr; exact hdec z
      _ = _ := by ring
  · have h := hgrad _ z (bc_mem_detB T z) (mem_blk_bc T z) ν
    rw [sc_bc] at h
    have ha : (((SequenceAverages.a0 T : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
    rw [Dfw_one_eq ha, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    calc SequenceAverages.a0 T * ‖Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) U ν (v ν) z‖
        ≤ SequenceAverages.a0 T * (Real.sqrt N * hs (Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) U ν (v ν) z)) := by
          gcongr; exact CoreLean.opNorm_le_sqrt_mul_hs _
      _ ≤ SequenceAverages.a0 T * (Real.sqrt N *
            √(nsq fun k => Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) U ν (v k) z)) := by
          gcongr; exact hs_le_sqrt_nsq (fun k => Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) U ν (v k) z) ν
      _ ≤ SequenceAverages.a0 T * (Real.sqrt N * (B * Real.exp (-(κ * T.dF (bc T.toDomSeq z) y')) *
            ((T.L : ℝ) ^ (T.toDomSeq).sc z * F + 0))) := by gcongr
      _ ≤ SequenceAverages.a0 T * (Real.sqrt N * (B * (Real.exp (2 * κ) * Real.exp (-(κ * T.dF z y'))) *
            ((T.L : ℝ) ^ (T.toDomSeq).sc z * F + 0))) := by
          gcongr; exact hdec z
      _ = _ := by ring

/-- **`D^*(hv)` at a site with the differences of `h` at that site.** -/
lemma Ds1_hmul_le' (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (h : Site (SequenceAverages.N0 T) → ℝ)
    (v : Fin 4 → Site (SequenceAverages.N0 T) → Mat) (hh : ∀ x, |h x| ≤ 1)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) (x : Site (SequenceAverages.N0 T)) :
    ‖Ds1 1 U (fun ν => hmul h (v ν)) x‖ ≤
      ∑ ν, (2 * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖ + |h (x - unit _ ν) - h x| * ‖v ν x‖) := by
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

/-- **`D^*(hv)` at a site** with `|h(x - e_ν) - h(x)|a_x ≤ C_h`:
`‖g(x)‖ ≤ 4(2B_vLe^{ε+κ} + C_hA_v)a_xe^{-κd(x, y')}`. -/
lemma Ds1_hmul_site' (T : SeqDom) (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 T)) (h : Site (SequenceAverages.N0 T) → ℝ)
    (v : Fin 4 → Site (SequenceAverages.N0 T) → Mat) {Ch Av Bv κ : ℝ} (y' : Site (SequenceAverages.N0 T))
    (hAv : 0 ≤ Av) (hBv : 0 ≤ Bv) (hκ : 0 ≤ κ) (hh : ∀ x, |h x| ≤ 1)
    (hmC : ∀ μ z, |h (z - unit _ μ) - h z| * (T.L : ℝ) ^ (T.toDomSeq).sc z ≤ Ch)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hv : ∀ ν z, ‖v ν z‖ ≤ Av * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc z) * Real.exp (-(κ * T.dF z y')))
    (hDv : ∀ ν z, ‖Dfw 1 U ν (v ν) z‖ ≤ Bv * (T.L : ℝ) ^ (T.toDomSeq).sc z * Real.exp (-(κ * T.dF z y')))
    (x : Site (SequenceAverages.N0 T)) :
    ‖Ds1 1 U (fun ν => hmul h (v ν)) x‖ ≤
      4 * (2 * Bv * T.L * Real.exp (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) + κ) + Ch * Av) *
        (T.L : ℝ) ^ (T.toDomSeq).sc x * Real.exp (-(κ * T.dF x y')) := by
  set ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) with hεd
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hε0 : 0 ≤ ε := div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hLx : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc x := by positivity
  refine (Ds1_hmul_le' T U h v hh hU x).trans ?_
  have hterm : ∀ ν : Fin 4, 2 * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖ + |h (x - unit _ ν) - h x| * ‖v ν x‖ ≤
      (2 * Bv * T.L * Real.exp (ε + κ) + Ch * Av) * (T.L : ℝ) ^ (T.toDomSeq).sc x *
        Real.exp (-(κ * T.dF x y')) := by
    intro ν
    have hd1 := (dF_nbr_le hRM x ν).2
    have hd0 := T.dF_nonneg x (x - unit _ ν)
    have hsc : (T.L : ℝ) ^ (T.toDomSeq).sc (x - unit _ ν) ≤ T.L * (T.L : ℝ) ^ (T.toDomSeq).sc x * Real.exp ε := by
      refine (pow_sc_le_dF T x (x - unit _ ν)).1.trans ?_
      gcongr
      nlinarith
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
    have h2 : |h (x - unit _ ν) - h x| * ‖v ν x‖ ≤ Ch * Av * (T.L : ℝ) ^ (T.toDomSeq).sc x *
        Real.exp (-(κ * T.dF x y')) := by
      have hE := (Real.exp_pos (-(κ * T.dF x y'))).le
      calc |h (x - unit _ ν) - h x| * ‖v ν x‖
          ≤ |h (x - unit _ ν) - h x| * (Av * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc x) * Real.exp (-(κ * T.dF x y'))) := by
            gcongr; exact hv ν x
        _ = (|h (x - unit _ ν) - h x| * (T.L : ℝ) ^ (T.toDomSeq).sc x) * (Av * (T.L : ℝ) ^ (T.toDomSeq).sc x *
              Real.exp (-(κ * T.dF x y'))) := by
            rw [show 2 * (T.toDomSeq).sc x = (T.toDomSeq).sc x + (T.toDomSeq).sc x by ring, pow_add]; ring
        _ ≤ Ch * (Av * (T.L : ℝ) ^ (T.toDomSeq).sc x * Real.exp (-(κ * T.dF x y'))) := by
            gcongr; exact hmC ν x
        _ = _ := by ring
    calc 2 * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖ + |h (x - unit _ ν) - h x| * ‖v ν x‖ ≤ _ + _ := add_le_add h1 h2
      _ = _ := by ring
  refine (Finset.sum_le_sum fun ν _ => hterm ν).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end WalkLocal
end CoreLean

end
