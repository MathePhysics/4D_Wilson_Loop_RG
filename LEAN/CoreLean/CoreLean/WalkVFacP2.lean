/-
The term `P_{□,1}(h_□)v` of the factor `V_□` at a site (BALABAN_CORE.tex, the proof of `thm:walks` for `G`: "for
`y ∈ □`, `(P_{□,1}(h_□)v)(x) = (DP_□D^*((h_□ - h_□(x))v))(x) = (DP_□g_x)(x)` … By the local block bound of `𝒟P_□` …
`(t + 7)e^{-δt/8} ≤ 8δ^{-1} + 7`, and `eq:chain-summation` for the local sequence"), on the fine model: the source
`g_x = D^*(φ_xv)`, `φ_x = h - h(x)`, is bounded on the blocks by the Leibniz rule (`Ds1_hmul_le_gen`) with
`|φ_x| ≤ K_he^{γd(x, ·)}` and `|Δh|a ≤ C_h`, so that it grows at most like `e^{γd(y, ·)}` from the block of `x`, and the
local block bound of the operator is applied by `BB_apply_growth`.

* `Ds1_hmul_le_gen`; `P1_site`; `hphi_of` (the bound `|h_□ - h_□(x)| ≤ K_he^{γd_□(x, ·)}` of `P1_site`, from `hW_diff_dF`,
  `re^{εr} ≤ e^{γr}/(γ - ε)`, and `d ≤ d_□`).
-/
module

public import CoreLean.WalkVFacG3
public import CoreLean.WalkVFacP1
public import CoreLean.BlockCalcSingle

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`D^*(φv)` at a site for any `φ`.** -/
lemma Ds1_hmul_le_gen (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (φ : Site (SequenceAverages.N0 T) → ℝ)
    (v : Fin 4 → Site (SequenceAverages.N0 T) → Mat) (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (x : Site (SequenceAverages.N0 T)) :
    ‖Ds1 1 U (fun ν => hmul φ (v ν)) x‖ ≤
      ∑ ν, (2 * |φ (x - unit _ ν)| * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖ + |φ (x - unit _ ν) - φ x| * ‖v ν x‖) := by
  show ‖∑ ν, Dbw 1 U ν (hmul φ (v ν)) x‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  have e := Dd_hmul false U ν φ (v ν) x
  rw [Dd_false, Dd_false] at e
  have es : x + sh (n := SequenceAverages.N0 T) false ν = x - unit _ ν := by
    simp only [sh]; simp [sub_eq_add_neg]
  rw [es, SFBounds.Dbw_eq_Dfw T U ν (v ν) x] at e
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg]
    calc |φ (x - unit _ ν)| * ‖Ad (U ν (x - unit _ ν))⁻¹ (Dfw 1 U ν (v ν) (x - unit _ ν))‖
        ≤ |φ (x - unit _ ν)| * (2 * ‖Dfw 1 U ν (v ν) (x - unit _ ν)‖) :=
          mul_le_mul_of_nonneg_left (hU _ _ _) (abs_nonneg _)
      _ = _ := by ring
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
/-- **`P_{□,1}(h)v` at a site** through the block bound of the operator `T_op = 𝒟P_□` on the local blocks:
`[T_op g_x]_y ≤ b_Pa(y)^{p_P}KcLa(y)e^{-(1 - α)(ρ/2)d(y, y')}` with
`K = 4(2K_he^{5γ}B_vLe^{ε+3κ} + C_hA_ve^{2κ})`. -/
theorem P1_site (T : SeqDom) [NeZero N] (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 T)) (h : Site (SequenceAverages.N0 T) → ℝ)
    (v : Fin 4 → Site (SequenceAverages.N0 T) → Mat) (Top : (Site (SequenceAverages.N0 T) → Mat) →
      (Site (SequenceAverages.N0 T) → Mat))
    {Ch Av Bv Kh κ γ bP ρ α c : ℝ} {pP : ℤ} (y y' : Bp T) (x : Site (SequenceAverages.N0 T))
    (hAv : 0 ≤ Av) (hBv : 0 ≤ Bv) (hKh : 0 ≤ Kh) (hκ : 0 ≤ κ) (hγ0 : 0 ≤ γ) (hCh : 0 ≤ Ch) (hbP : 0 ≤ bP)
    (hρ : 0 ≤ ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : γ ≤ ρ / 2) (hκρ : ρ / 2 ≤ κ)
    (hεs : (1 : ℤ).natAbs * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ α * (ρ / 2) / 2)
    (hsum : ∀ y, ∑ z, Real.exp (-(α * (ρ / 2) / 2 * dB T y z)) ≤ c)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y.1) y.1)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hφ : ∀ w, |h w - h x| ≤ Kh * Real.exp (γ * T.dF x w))
    (hmC : ∀ μ w, |h (w - unit _ μ) - h w| * (T.L : ℝ) ^ (T.toDomSeq).sc w ≤ Ch)
    (hv : ∀ ν w, ‖v ν w‖ ≤ Av * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc w) * Real.exp (-(κ * T.dF w y'.1)))
    (hDv : ∀ ν w, ‖Dfw 1 U ν (v ν) w‖ ≤ Bv * (T.L : ℝ) ^ (T.toDomSeq).sc w * Real.exp (-(κ * T.dF w y'.1)))
    (hT : BB (aB T) (dB T) Top (nrmB T) (nrmB T) Finset.univ Finset.univ bP pP ρ) :
    nrmB T (Top (Ds1 1 U (fun ν => hmul (fun w => h w - h x) (v ν)))) y ≤
      bP * aB T y ^ pP * (4 * (2 * Kh * Real.exp (5 * γ) * Bv * T.L *
          Real.exp (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) + 3 * κ) + Ch * Av * Real.exp (2 * κ)) *
        (c * (T.L : ℝ) ^ (1 : ℤ).natAbs * (1 * 1) * aB T y ^ (1 : ℤ) *
          Real.exp (-((1 - α) * (ρ / 2) * dB T y y')))) := by
  set ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) with hεd
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hε0 : 0 ≤ ε := div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hK : 0 ≤ 4 * (2 * Kh * Real.exp (5 * γ) * Bv * T.L * Real.exp (ε + 3 * κ) + Ch * Av * Real.exp (2 * κ)) := by
    positivity
  refine BB_apply_growth (aB_pos T) (fun y z => dB_nonneg T y z) (fun x y z => T.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up T) (aB_dn T) hbP hK hρ hα0 hα1 hγ hκρ hεs hsum hT _ y y' fun z => ?_
  -- the source on the block of `z`
  have hxy : T.dF x y.1 ≤ 2 := by
    have h1 := dF_bc_le T x
    rw [bc_of_mem_blk _ y.2 hx] at h1
    exact h1
  refine nrmB_le_of (by have := zpow_pos (aB_pos T z) (1 : ℤ); positivity) fun w hw => ?_
  have hwz : T.dF w z.1 ≤ 2 := by
    have h1 := dF_bc_le T w
    rw [bc_of_mem_blk _ z.2 hw] at h1
    exact h1
  have hscw : (T.toDomSeq).sc w = (T.toDomSeq).sc z.1 := by
    rw [← SmallFieldBlocks.sc_bc T.toDomSeq w, bc_of_mem_blk _ z.2 hw]
  have hdecw : Real.exp (-(κ * T.dF w y'.1)) ≤ Real.exp (2 * κ) * Real.exp (-(κ * dB T z y')) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have := T.dF_triangle z.1 w y'.1
    rw [T.dF_comm z.1 w] at this
    unfold dB; nlinarith
  refine (Ds1_hmul_le_gen T U _ v hU w).trans ?_
  have hterm : ∀ ν : Fin 4, 2 * |h (w - unit _ ν) - h x| * ‖Dfw 1 U ν (v ν) (w - unit _ ν)‖ +
      |(h (w - unit _ ν) - h x) - (h w - h x)| * ‖v ν w‖ ≤
      (2 * Kh * Real.exp (5 * γ) * Bv * T.L * Real.exp (ε + 3 * κ) + Ch * Av * Real.exp (2 * κ)) *
        Real.exp (γ * dB T y z) * (aB T z ^ (1 : ℤ) * Real.exp (-(κ * dB T z y'))) := by
    intro ν
    have hd1 := (dF_nbr_le hRM w ν).2
    have hd0 := T.dF_nonneg w (w - unit _ ν)
    have hEγ := (Real.exp_pos (γ * dB T y z)).le
    have hγ1 : 1 ≤ Real.exp (γ * dB T y z) := Real.one_le_exp (mul_nonneg hγ0 (dB_nonneg T y z))
    -- `|φ_x(w - e_ν)| ≤ K_he^{5γ}e^{γd(y, z)}`
    have hφw : |h (w - unit _ ν) - h x| ≤ Kh * Real.exp (5 * γ) * Real.exp (γ * dB T y z) := by
      refine (hφ _).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      have t1 := T.dF_triangle x y.1 z.1
      have t2 := T.dF_triangle x z.1 w
      have t3 := T.dF_triangle x w (w - unit _ ν)
      rw [T.dF_comm z.1 w] at t2
      unfold dB
      nlinarith
    -- `D_νv_ν(w - e_ν)`
    have hsc : (T.L : ℝ) ^ (T.toDomSeq).sc (w - unit _ ν) ≤ T.L * (T.L : ℝ) ^ (T.toDomSeq).sc w * Real.exp ε := by
      refine (pow_sc_le_dF T w (w - unit _ ν)).1.trans ?_
      gcongr; nlinarith
    have hdec : Real.exp (-(κ * T.dF (w - unit _ ν) y'.1)) ≤ Real.exp κ * Real.exp (-(κ * T.dF w y'.1)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have := T.dF_triangle w (w - unit _ ν) y'.1
      nlinarith
    have hDvw : ‖Dfw 1 U ν (v ν) (w - unit _ ν)‖ ≤
        Bv * T.L * Real.exp (ε + 3 * κ) * (aB T z ^ (1 : ℤ) * Real.exp (-(κ * dB T z y'))) := by
      refine (hDv ν _).trans ?_
      have hz1 : aB T z ^ (1 : ℤ) = (T.L : ℝ) ^ (T.toDomSeq).sc w := by rw [zpow_one, hscw]; rfl
      rw [hz1]
      calc Bv * (T.L : ℝ) ^ (T.toDomSeq).sc (w - unit _ ν) * Real.exp (-(κ * T.dF (w - unit _ ν) y'.1))
          ≤ Bv * (T.L * (T.L : ℝ) ^ (T.toDomSeq).sc w * Real.exp ε) *
            (Real.exp κ * (Real.exp (2 * κ) * Real.exp (-(κ * dB T z y')))) := by
            gcongr; exact hdec.trans (mul_le_mul_of_nonneg_left hdecw (Real.exp_pos _).le)
        _ = _ := by rw [show ε + 3 * κ = ε + κ + 2 * κ by ring, Real.exp_add, Real.exp_add]; ring
    -- `Δh·v`
    have hvw : |(h (w - unit _ ν) - h x) - (h w - h x)| * ‖v ν w‖ ≤
        Ch * Av * Real.exp (2 * κ) * (aB T z ^ (1 : ℤ) * Real.exp (-(κ * dB T z y'))) := by
      rw [show (h (w - unit _ ν) - h x) - (h w - h x) = h (w - unit _ ν) - h w by ring]
      have hz1 : aB T z ^ (1 : ℤ) = (T.L : ℝ) ^ (T.toDomSeq).sc w := by rw [zpow_one, hscw]; rfl
      rw [hz1]
      calc |h (w - unit _ ν) - h w| * ‖v ν w‖
          ≤ |h (w - unit _ ν) - h w| * (Av * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc w) * Real.exp (-(κ * T.dF w y'.1))) := by
            gcongr; exact hv ν w
        _ = (|h (w - unit _ ν) - h w| * (T.L : ℝ) ^ (T.toDomSeq).sc w) *
            (Av * (T.L : ℝ) ^ (T.toDomSeq).sc w * Real.exp (-(κ * T.dF w y'.1))) := by
            rw [show 2 * (T.toDomSeq).sc w = (T.toDomSeq).sc w + (T.toDomSeq).sc w by ring, pow_add]; ring
        _ ≤ Ch * (Av * (T.L : ℝ) ^ (T.toDomSeq).sc w * (Real.exp (2 * κ) * Real.exp (-(κ * dB T z y')))) := by
            gcongr
            · exact hmC ν w
        _ = _ := by ring
    have hX : 0 ≤ aB T z ^ (1 : ℤ) * Real.exp (-(κ * dB T z y')) := by
      have := zpow_pos (aB_pos T z) (1 : ℤ); positivity
    calc 2 * |h (w - unit _ ν) - h x| * ‖Dfw 1 U ν (v ν) (w - unit _ ν)‖ +
          |(h (w - unit _ ν) - h x) - (h w - h x)| * ‖v ν w‖
        ≤ 2 * (Kh * Real.exp (5 * γ) * Real.exp (γ * dB T y z)) *
            (Bv * T.L * Real.exp (ε + 3 * κ) * (aB T z ^ (1 : ℤ) * Real.exp (-(κ * dB T z y')))) +
          Ch * Av * Real.exp (2 * κ) * (aB T z ^ (1 : ℤ) * Real.exp (-(κ * dB T z y'))) := by
          gcongr
      _ ≤ 2 * (Kh * Real.exp (5 * γ) * Real.exp (γ * dB T y z)) *
            (Bv * T.L * Real.exp (ε + 3 * κ) * (aB T z ^ (1 : ℤ) * Real.exp (-(κ * dB T z y')))) +
          Ch * Av * Real.exp (2 * κ) * Real.exp (γ * dB T y z) *
            (aB T z ^ (1 : ℤ) * Real.exp (-(κ * dB T z y'))) := by
          have hc0 : 0 ≤ Ch * Av * Real.exp (2 * κ) := by positivity
          have h1 : Ch * Av * Real.exp (2 * κ) ≤ Ch * Av * Real.exp (2 * κ) * Real.exp (γ * dB T y z) :=
            le_mul_of_one_le_right hc0 hγ1
          have := mul_le_mul_of_nonneg_right h1 hX
          linarith
      _ = _ := by ring
  refine (Finset.sum_le_sum fun ν _ => hterm ν).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- The exponential bound for the variation of a Lipschitz cutoff on the local sequence. -/
theorem walk_cutoff_weighted_variation (hR1 : 1 ≤ S.R) {C : ℝ}
    (h : Site (SequenceAverages.N0 S) → ℝ)
    (hLip : ∀ z x, |h z - h x| ≤
      (776 * max C 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
        ((Blocks.dinf z x : ℝ) * eta S.L S.k))
    {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1) {γ : ℝ}
    (hγε : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ) (w : Site (SequenceAverages.N0 S)) :
    |h w - h x| ≤
      (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
        (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) *
        Real.exp (γ * (cubeT hM hR hq hme heM).dF x w) := by
  set ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hεd
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRM0 : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 0 < S.R * S.L ^ S.mM := Nat.mul_pos (by omega) (pow_pos S.Lpos _)
    exact_mod_cast this
  have hCh : 0 ≤ (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  set r := S.dF x w + 1 with hrd
  have hd0 := S.dF_nonneg x w
  have hr : S.dF x w < r := by linarith
  have hr0 : 0 ≤ r := by linarith
  have h1 := walk_cutoff_diff_dF hM hR hq hR1 h hLip hx hr
  have hpow : (S.L : ℝ) ^ (r / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) = Real.exp (ε * r) := by
    rw [Real.rpow_def_of_pos hL0, hεd]; ring_nf
  have hγ' : 0 < γ - ε := by linarith
  -- `re^{εr} ≤ e^{γr}/(γ - ε)`
  have hre : r * Real.exp (ε * r) ≤ Real.exp (γ * r) / (γ - ε) := by
    rw [le_div_iff₀ hγ']
    have h2 : (γ - ε) * r ≤ Real.exp ((γ - ε) * r) := by
      have := Real.add_one_le_exp ((γ - ε) * r); linarith
    calc r * Real.exp (ε * r) * (γ - ε) = ((γ - ε) * r) * Real.exp (ε * r) := by ring
      _ ≤ Real.exp ((γ - ε) * r) * Real.exp (ε * r) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (γ * r) := by rw [← Real.exp_add]; ring_nf
  have hdT : S.dF x w ≤ (cubeT hM hR hq hme heM).dF x w := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
  have hγ0 : 0 ≤ γ := by
    have : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) hRM0.le
    linarith
  have hEr : Real.exp (γ * r) ≤ Real.exp γ * Real.exp (γ * (cubeT hM hR hq hme heM).dF x w) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; rw [hrd]; nlinarith
  refine h1.trans ?_
  rw [hpow, mul_comm (Real.exp (ε * r)) r]
  calc (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM * (r * Real.exp (ε * r))
      ≤ (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM * (Real.exp (γ * r) / (γ - ε)) :=
        mul_le_mul_of_nonneg_left hre hCh
    _ ≤ (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
          ((Real.exp γ * Real.exp (γ * (cubeT hM hR hq hme heM).dF x w)) / (γ - ε)) := by
        gcongr
    _ = _ := by ring

include hq in
/-- **`|h_□(w) - h_□(x)| ≤ K_he^{γd_□(x, w)}`** for `x` near the centre, `γ > ε = log L/(RM)`. -/
theorem hphi_of (hR1 : 1 ≤ S.R) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1) {γ : ℝ}
    (hγε : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ) (w : Site (SequenceAverages.N0 S)) :
    |hW S hM hR q w - hW S hM hR q x| ≤
      (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
        (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) *
        Real.exp (γ * (cubeT hM hR hq hme heM).dF x w) :=
  walk_cutoff_weighted_variation hM hR hq hme heM hR1 (hW S hM hR q)
    (hW_lip S hM hR hC0 hC q) hx hγε w

end WalkLocal
end CoreLean

end
