/-
The block bound of the source `g = D^*(h_□G_□h_□J)` of the projection term of `V_□` (BALABAN_CORE.tex, the proof of
`thm:walks` for `G`, the step "the factor `V_□`": "a `0`-form supported in `□_h` with
`‖g‖_{∞,Δ(y'')} ≤ 4(1 + C_h)B_sf a_{j(y'')}e^{-δd(y'', y')}‖J‖_∞` on the blocks of the points `y'' ∈ □`"), on the fine
model, from the bounds of the local vector `G_□` on the local blocks (the form of `cube_vec_ops_U`, `cube_vec_grad_U`):
for a source in the block of a point `y'` near the centre the local block is the given one, `v = G_□h_□J` has the site
bounds of `vec_site_of`, `g` the bound of `Ds1_hmul_site'`, and near the centre the local spacings are the given ones
and `d ≤ d_□` (`dF_cube_ge`); where `h_□` and its translates vanish (off the blocks of the points within `¾Ma_j` of the
centre) the source `h_□J` and the form `g` vanish.

* `Ds1_hmul_zero`, `blk_near3`, `half_lt_pow`; `HL`, `gOp`; `g_BB`.
-/
module

public import CoreLean.WalkVFacG2
public import CoreLean.WalkBBSingle
public import CoreLean.WalkDomDiffInst
public import CoreLean.WalkProjIIIT5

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

/-- **`D^*(hv)` vanishes where `h` and its backward translates vanish.** -/
lemma Ds1_hmul_zero {n : ℕ} [NeZero n] (U : Config N n) (h : Site n → ℝ) (v : Fin 4 → Site n → Mat) {x : Site n}
    (h0 : h x = 0) (h1 : ∀ μ, h (x - unit n μ) = 0) : Ds1 1 U (fun ν => hmul h (v ν)) x = 0 := by
  show ∑ ν, Dbw 1 U ν (hmul h (v ν)) x = 0
  refine Finset.sum_eq_zero fun ν _ => ?_
  simp only [Dbw, hmul, h0, h1 ν, Complex.ofReal_zero, zero_smul, sub_zero]
  simp [Ad]

lemma half_lt_pow (L j : ℕ) (hL : 1 ≤ L) : (Blocks.half L j : ℝ) < (L : ℝ) ^ j := by
  have h1 : 1 ≤ L ^ j := Nat.one_le_pow _ _ hL
  have h2 : Blocks.half L j < L ^ j := by unfold Blocks.half; have := Nat.div_le_self (L ^ j - 1) 2; omega
  exact_mod_cast h2

/-- The componentwise multiplication of `1`-forms by `h`. -/
def HL {n : ℕ} (h : Site n → ℝ) : Module.End ℂ (Fin 4 → Site n → Mat) :=
  LinearMap.pi fun ν => hmulL h ∘ₗ LinearMap.proj ν

lemma HL_apply {n : ℕ} (h : Site n → ℝ) (J : Fin 4 → Site n → Mat) : HL h J = fun ν => hmul h (J ν) := rfl

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

include hq in
/-- **A block whose centre lies within `2Ma_j` of the centre of `□` lies within `3Ma_j` of it.** -/
lemma blk_near3 {y x : Site (SequenceAverages.N0 S)} (hyc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1)
    (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
  have heta := eta_pos (k := S.k) S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsMpos := sM_pos (S := S) q.1
  have hsc' : (S.toDomSeq).sc y ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by linarith)
  have hdx := dist_blk_le hx
  have hpow : (S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k ≤ sM S q.1 := by
    have h1 : (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
      pow_le_pow_right₀ (by linarith) hsc'
    have h2 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
      rw [pow_succ, mul_comm]
      have hm1 : 1 ≤ S.mM := by
        by_contra h0; push_neg at h0
        have : S.mM = 0 := by omega
        rw [this, pow_zero] at hM; omega
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega)) (by positivity)
    have e : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
      simp only [sM, sp]; push_cast; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (h1.trans h2) heta.le
  have := dist_triangle (S.ef x) (S.ef y) (cubeC hM hR (q := q))
  linarith

/-- **The operator `J ↦ g = D^*(h_□G_□h_□J)`** from `1`-forms to `0`-forms of the given sequence. -/
def gOpX (Ωq : Set (Site (SequenceAverages.N0 S))) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (h : Site (SequenceAverages.N0 S) → ℝ) :
    (Fin 4 → Site (SequenceAverages.N0 S) → Mat) →+ (Site (SequenceAverages.N0 S) → Mat) :=
  (Ds1L 1 U ∘ₗ HL h ∘ₗ GsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Ωq
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos TT).ne') ∘ₗ HL h).toAddMonoidHom

/-- `gOpX` for the cube of `□` as the Dirichlet set. -/
abbrev gOp [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (h : Site (SequenceAverages.N0 S) → ℝ) :
    (Fin 4 → Site (SequenceAverages.N0 S) → Mat) →+ (Site (SequenceAverages.N0 S) → Mat) :=
  gOpX hM hR hq hme heM (cubeD (S := S) hM hR hq hme heM) hG U h

lemma gOp_apply {Ωq : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (h : Site (SequenceAverages.N0 S) → ℝ) (J : Fin 4 → Site (SequenceAverages.N0 S) → Mat) :
    gOpX hM hR hq hme heM Ωq hG U h J = Ds1 1 U (fun ν => hmul h (GsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
      Ωq (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos TT).ne')
      (fun μ => hmul h (J μ)) ν)) := rfl

open scoped Classical in
include hq in
/-- **The block bound of `J ↦ g = D^*(h_□G_□h_□J)`** from all blocks to the blocks of the points within `¾Ma_j` of the
centre: `(4b, 1, κ)` with `b = 4(4a₀√NBe^{2κ}Le^{ε+κ} + 2C_h√NAe^{2κ})e^{2κ}`, from the bounds `(A, κ)`, `(B, κ)` of the
values and the forward differences of the local `G_□` on the local blocks. -/
theorem g_BB {Ωq : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (h : Site (SequenceAverages.N0 S) → ℝ) {Ch A B κ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hCh : 0 ≤ Ch)
    (hh : ∀ x, |h x| ≤ 1)
    (hmC : ∀ μ z, |h (z - unit _ μ) - h z| * ((TT).L : ℝ) ^ ((TT).toDomSeq).sc z ≤ Ch)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hRMT : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hfar : ∀ x, 3 / 4 * sM S q.1 < dist (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q)) →
      h x = 0 ∧ ∀ μ, h (x - unit _ μ) = 0)
    (hval : ∀ {y y' z : Site (SequenceAverages.N0 TT)}, y ∈ detB (TT).toDomSeq → y' ∈ detB (TT).toDomSeq →
      z ∈ Blk (TT).toDomSeq (((TT).toDomSeq).sc y) y →
      ∀ {J : Fin 4 → Site (SequenceAverages.N0 TT) → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, ((TT).L : ℝ) ^ ((TT).toDomSeq).sc y' ≤ (Blocks.dinf x y' : ℝ) → J k x = 0) →
        (∀ x, nsq (fun k => J k x) ≤ F ^ 2) →
        √(nsq fun k => GsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Ωq
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos TT).ne') J k z) ≤
          A * Real.exp (-(κ * (TT).dF y y')) *
            (((TT).L : ℝ) ^ (2 * ((TT).toDomSeq).sc y) * F + ((TT).L : ℝ) ^ ((TT).toDomSeq).sc y * 0))
    (hgrad : ∀ {y y' z : Site (SequenceAverages.N0 TT)}, y ∈ detB (TT).toDomSeq → y' ∈ detB (TT).toDomSeq →
      z ∈ Blk (TT).toDomSeq (((TT).toDomSeq).sc y) y →
      ∀ {J : Fin 4 → Site (SequenceAverages.N0 TT) → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, ((TT).L : ℝ) ^ ((TT).toDomSeq).sc y' ≤ (Blocks.dinf x y' : ℝ) → J k x = 0) →
        (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4,
        √(nsq fun k => Dfw (((SequenceAverages.a0 TT : ℝ) : ℂ)) U ν
          (GsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Ωq
            (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos TT).ne') J k) z) ≤
          B * Real.exp (-(κ * (TT).dF y y')) * (((TT).L : ℝ) ^ ((TT).toDomSeq).sc y * F + 0)) :
    BB (aB S) (dB S) (gOpX hM hR hq hme heM Ωq hG U h) (nrmB1 S) (nrmB S)
      (Finset.univ.filter fun y : Bp S => dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1) Finset.univ
      (4 * (4 * (2 * (SequenceAverages.a0 S * Real.sqrt N * B * Real.exp (2 * κ) * 2) * (TT).L *
          Real.exp (Real.log (TT).L / ((((TT).R * (TT).L ^ (TT).mM : ℕ)) : ℝ) + κ) +
        Ch * (Real.sqrt N * A * Real.exp (2 * κ) * 2)) * Real.exp (2 * κ))) 1 κ := by
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := SequenceAverages.a0_pos S
  have hsMpos := sM_pos (S := S) q.1
  have hL1 : (1 : ℝ) ≤ (TT).L := by exact_mod_cast (TT).Lpos
  have hb : 0 ≤ 4 * (2 * (SequenceAverages.a0 S * Real.sqrt N * B * Real.exp (2 * κ) * 2) * (TT).L *
      Real.exp (Real.log (TT).L / ((((TT).R * (TT).L ^ (TT).mM : ℕ)) : ℝ) + κ) +
        Ch * (Real.sqrt N * A * Real.exp (2 * κ) * 2)) * Real.exp (2 * κ) := by positivity
  refine BB_fine1_of_single S (gOpX hM hR hq hme heM Ωq hG U h) hb fun y' J gs hgs hJs hJb y => ?_
  -- `g` vanishes on the blocks of the points far from the centre
  have hzero : ∀ x, 3 / 4 * sM S q.1 < dist (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q)) →
      gOpX hM hR hq hme heM Ωq hG U h J x = 0 := fun x hx => by
    rw [gOp_apply]; exact Ds1_hmul_zero U h _ (hfar x hx).1 (hfar x hx).2
  have hRHS : 0 ≤ 4 * (2 * (SequenceAverages.a0 S * Real.sqrt N * B * Real.exp (2 * κ) * 2) * (TT).L *
      Real.exp (Real.log (TT).L / ((((TT).R * (TT).L ^ (TT).mM : ℕ)) : ℝ) + κ) +
        Ch * (Real.sqrt N * A * Real.exp (2 * κ) * 2)) * Real.exp (2 * κ) * aB S y ^ (1 : ℤ) *
      Real.exp (-(κ * dB S y y')) * gs := by
    have := zpow_pos (aB_pos S y) (1 : ℤ)
    positivity
  by_cases hy : y ∈ Finset.univ.filter fun y : Bp S => dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1
  · rw [if_pos hy]
    have hyc := (Finset.mem_filter.1 hy).2
    by_cases hy' : dist (S.ef y'.1) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1
    · -- the source near the centre: its local block is the given one
      have hy'n : dist (S.ef y'.1) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by linarith
      have hy'T : y'.1 ∈ detB (TT).toDomSeq := (detB_near_iff hM hR hq hme heM hy'n).2 y'.2
      have hscy' : ((TT).toDomSeq).sc y'.1 = (S.toDomSeq).sc y'.1 := sc_near_eq hM hR hq hme heM hy'n
      set J' : Fin 4 → Site (SequenceAverages.N0 S) → Mat := fun μ => hmul h (J μ) with hJ'd
      have hJ's : ∀ k (x : Site (SequenceAverages.N0 TT)),
          ((TT).L : ℝ) ^ ((TT).toDomSeq).sc y'.1 ≤ (Blocks.dinf x y'.1 : ℝ) → J' k x = 0 := by
        intro k x hx
        have hxB : x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 := fun hm => by
          have h1 := SFBounds.dinf_le_half S hm
          have h2 := half_lt_pow S.L ((S.toDomSeq).sc y'.1) (by have := S.Lpos; omega)
          rw [hscy'] at hx
          have h1' : (Blocks.dinf x y'.1 : ℝ) ≤ (Blocks.half S.L ((S.toDomSeq).sc y'.1) : ℝ) := by
            exact_mod_cast h1
          have hLL : ((TT).L : ℝ) = S.L := rfl
          rw [hLL] at hx
          linarith
        show ((h x : ℝ) : ℂ) • J k x = 0
        rw [hJs k x hxB, smul_zero]
      have hJ'b : ∀ x, nsq (fun k => J' k x) ≤ (2 * gs) ^ 2 := by
        intro x
        unfold nsq
        calc ∑ k, hs2 (J' k x) ≤ ∑ _k : Fin 4, gs ^ 2 := Finset.sum_le_sum fun k _ => by
              show hs2 (((h x : ℝ) : ℂ) • J k x) ≤ gs ^ 2
              rw [hs2_rsmul]
              have hh2 : h x ^ 2 ≤ 1 := by
                have := abs_le.1 (hh x)
                nlinarith
              have hJ2 : hs2 (J k x) ≤ gs ^ 2 := by
                rw [← hs_sq]
                have := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) (J k x)
                have := hJb k x
                have := hs_nonneg (J k x)
                nlinarith
              have := hs2_nonneg (J k x)
              nlinarith
          _ = (2 * gs) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      set v := GsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Ωq
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos TT).ne') J' with hvd
      have hvs := vec_site_of TT U v y'.1 hA hB hκ (by positivity : (0 : ℝ) ≤ 2 * gs)
        (fun y z hy hz => hval hy hy'T hz (by positivity) hJ's hJ'b)
        (fun y z hy hz ν => hgrad hy hy'T hz (by positivity) hJ's hJ'b ν)
      have hgx := Ds1_hmul_site' TT hRMT U h v y'.1 (Av := Real.sqrt N * A * Real.exp (2 * κ) * (2 * gs))
        (Bv := SequenceAverages.a0 S * Real.sqrt N * B * Real.exp (2 * κ) * (2 * gs)) (by positivity)
        (by positivity) hκ hh hmC hU (fun ν z => (hvs.1 ν z).trans (le_of_eq (by ring)))
        (fun ν z => (hvs.2 ν z).trans (le_of_eq (by rw [a0_cubeT])))
      refine nrmB_le_of hRHS fun x hx => ?_
      have hxn : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := blk_near3 hM hR hq (by linarith) hx
      have hbc := bc_of_mem_blk _ y.2 hx
      have hscx : ((TT).toDomSeq).sc x = (S.toDomSeq).sc y.1 := by
        rw [sc_near_eq hM hR hq hme heM hxn, ← SmallFieldBlocks.sc_bc S.toDomSeq x, hbc]
      have hdT : S.dF x y'.1 ≤ (TT).dF x y'.1 := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
      have hdb : S.dF y.1 y'.1 ≤ 2 + S.dF x y'.1 := by
        have h1 := S.dF_triangle y.1 x y'.1
        have h2 := dF_bc_le S x
        rw [hbc, S.dF_comm] at h2
        linarith
      have hE : Real.exp (-(κ * (TT).dF x y'.1)) ≤ Real.exp (2 * κ) * Real.exp (-(κ * dB S y y')) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        unfold dB
        nlinarith
      refine (hgx x).trans ?_
      rw [hscx, show ((TT).L : ℝ) ^ (S.toDomSeq).sc y.1 = aB S y ^ (1 : ℤ) by rw [zpow_one]; rfl]
      have hpos : 0 ≤ 4 * (2 * (SequenceAverages.a0 S * Real.sqrt N * B * Real.exp (2 * κ) * (2 * gs)) * (TT).L *
          Real.exp (Real.log (TT).L / ((((TT).R * (TT).L ^ (TT).mM : ℕ)) : ℝ) + κ) +
          Ch * (Real.sqrt N * A * Real.exp (2 * κ) * (2 * gs))) * aB S y ^ (1 : ℤ) := by
        have := zpow_pos (aB_pos S y) (1 : ℤ)
        positivity
      calc _ ≤ 4 * (2 * (SequenceAverages.a0 S * Real.sqrt N * B * Real.exp (2 * κ) * (2 * gs)) * (TT).L *
            Real.exp (Real.log (TT).L / ((((TT).R * (TT).L ^ (TT).mM : ℕ)) : ℝ) + κ) +
            Ch * (Real.sqrt N * A * Real.exp (2 * κ) * (2 * gs))) * aB S y ^ (1 : ℤ) *
            (Real.exp (2 * κ) * Real.exp (-(κ * dB S y y'))) := mul_le_mul_of_nonneg_left hE hpos
        _ = _ := by ring
    · -- the source `h_□J` vanishes
      have hJ0 : HL h J = 0 := by
        funext μ x
        by_cases hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1
        · have hbc := bc_of_mem_blk _ y'.2 hx
          have := (hfar x (by rw [hbc]; push_neg at hy'; exact hy')).1
          show ((h x : ℝ) : ℂ) • J μ x = 0
          rw [this, Complex.ofReal_zero, zero_smul]
        · show ((h x : ℝ) : ℂ) • J μ x = 0
          rw [hJs μ x hx, smul_zero]
      have hg0 : gOpX hM hR hq hme heM Ωq hG U h J = 0 := by
        have e1 : gOpX hM hR hq hme heM Ωq hG U h J = (Ds1L 1 U ∘ₗ HL h ∘ₗ GsD TT hG (fun _ => True)
            (fun W => LogM (W : Mat)) U 1 Ωq
            (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos TT).ne')) (HL h J) := rfl
        rw [e1, hJ0]
        exact map_zero _
      rw [hg0]
      exact (nrmB_le_of le_rfl fun x _ => by simp).trans hRHS
  · rw [if_neg hy]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy
    refine nrmB_le_of le_rfl fun x hx => ?_
    have hbc := bc_of_mem_blk _ y.2 hx
    rw [hzero x (by rw [hbc]; exact hy), norm_zero]

end WalkLocal
end CoreLean

end
