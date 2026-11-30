/-
`thm:small-field`(vi), the interchanged forms of `‖hG'∇^*∇^*λ‖₂`: `‖hG'∇∇^*λ‖₂`, `‖hG'∇^*∇λ‖₂`, `‖hG'∇∇λ‖₂`, by the
duality of `SFL2Dual` (`P0_Dbw'`, `P0_Dfw'`, `Gp'_symm`) from the second group with `∇^*` on the left
(`SFBHyp.l2_second_bw_f`), in the fine model and on the torus.
-/
import CoreLean.SFL2SecondShiftT

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  ConcretePairing SequenceOperators

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

lemma P0_comm' (f g : Site NF → Mat) : P0 f g = P0 g f := by
  rw [P0_apply', P0_apply']
  exact Finset.sum_congr rfl fun x _ => by simp only [ntr]; rw [Matrix.trace_mul_comm]

/-- The adjoint of `D_{𝐔,μ}` with respect to `P₀` is `D^*_{𝐔,μ}` (spacing `1`). -/
lemma P0_Dfw' (U : Config N NF) (μ : Fin 4) (v g : Site NF → Mat) :
    P0 v (Dfw 1 U μ g) = P0 (Dbw 1 U μ v) g := by
  rw [P0_comm', ← P0_Dbw', P0_comm']

namespace ScalarHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ : ℝ}
  (H : ScalarHyp S X α₁ W η ΩD δ)
include H

set_option maxHeartbeats 3200000 in
/-- **(vi), the interchanged form `‖hG'∇∇^*λ‖₂`, in the fine model**: for `λ = (λ_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, by duality from `SFBHyp.l2_second_bw_f` with `y` and `y'` exchanged. -/
theorem l2_dual_fwbw [NeZero N] {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
    {lam : Fin 4 → Fin 4 → Site NF → Mat} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq (jj y') y' → lam κ ν x = 0) :
    √(∑ x, h x ^ 2 * hs2 (Gp' S.toDomSeq (cfgX X) W ΩD
        (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (lam κ ν))) x)) ≤
      Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
        √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  set U := cfgX (N := N) X
  set G' := Gp' S.toDomSeq U W ΩD
  set F : Site NF → Mat := ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw 1 U κ (Dbw 1 U ν (lam κ ν))
  set u := G' F
  set w : Site NF → Mat := fun x => ((h x : ℝ) : ℂ) • u x
  set fs : Site NF → Mat := fun x => ((h x : ℝ) : ℂ) • (w x)ᴴ
  set K := K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)
  set E7 := Real.exp (-(7 / 8 * δ * S.dF y y'))
  set Λ := √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))
  have hK0 : 0 ≤ K := by
    unfold K K2Lb KddSh K2b
    have : 0 ≤ CF S δ := by
      unfold CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
      positivity
    have : 0 ≤ Csc S N := by unfold Csc; positivity
    positivity
  have hΛ : 0 ≤ Λ := Real.sqrt_nonneg _
  -- the left side is `‖w‖₂`
  have hLHS : ∑ x, h x ^ 2 * hs2 (u x) = ∑ x, hs2 (w x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [w]
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hLHS]
  set W2 := ∑ x, hs2 (w x)
  have hW0 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => hs2_nonneg _
  -- `‖w‖₂² = Re P₀(hw^*, u)`
  have hW2 : W2 = (P0 fs u).re := by
    rw [P0_apply', Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fs, w, hs2]
    rw [Matrix.smul_mul, Matrix.mul_smul]
  -- the symmetry of `G'` and the adjoints of the differences
  have hsym : P0 fs u = ∑ κ : Fin 4, ∑ ν : Fin 4, P0 (Dfw 1 U ν (Dbw 1 U κ (G' fs))) (lam κ ν) := by
    rw [show P0 fs u = P0 (G' fs) F from (Gp'_symm S.toDomSeq U W ΩD H.hK fs F).symm]
    simp only [F, map_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [P0_Dfw', P0_Dbw']
  -- the pointwise bound of the pairing
  have hpair : ∀ (A B : Site NF → Mat), ‖P0 A B‖ ≤ ∑ x, hs (A x) * hs (B x) := fun A B => by
    rw [P0_apply']
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_ntr_mul_le _ _)
  -- the second differences of `G'(hw^*)` on `Δ(y')`
  set Dv : Fin 4 → Fin 4 → Site NF → Mat := fun κ ν => Dfw 1 U ν (Dbw 1 U κ (G' fs))
  set χ : Site NF → ℝ := fun x => if x ∈ Blk S.toDomSeq (jj y') y' then 1 else 0
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχs : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → χ x = 0 := fun x hx => by simp only [χ, hx, ite_false]
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → x ∉ Blk S.toDomSeq (jj y) y :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have hfs0 : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → fs x = 0 := fun x hx => by
    simp only [fs, hhs x hx]; simp
  have Hb := H.sfbHyp hy (f := fs) (g := 0) (F := √(∑ x, hs2 (fs x))) (G := 0) (Real.sqrt_nonneg _) le_rfl
    (fun x hx => hfs0 x (hsuppΔ x hx)) (fun μ x _ => rfl)
    (fun x => by
      rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => hs2 (fs x)) (fun _ _ => hs2_nonneg _)
        (Finset.mem_univ x)))
    (fun μ x => by simp [hs, hs2, ntr])
  have b := (Hb.l2_second_bw_f (fun k μ x => rfl) hy' (fun k x hx => hfs0 x hx) zero_le_one hχs hχ1).2.1
  simp only [nsq_one, map_zero, add_zero, one_mul] at b
  rw [S.dF_comm y' y] at b
  -- `‖hw^*‖₂ ≤ ‖h‖_∞‖w‖₂`
  have hfsW : √(∑ x, hs2 (fs x)) ≤ Hh * √W2 := by
    rw [← Real.sqrt_sq hHh, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [fs]
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hs2_conjTranspose]
    have h2 : h x ^ 2 ≤ Hh ^ 2 := by
      have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_right h2 (hs2_nonneg _)
  -- the Cauchy–Schwarz step
  have hcs := cs3 S (fun κ ν x => χ x * hs (Dv κ ν x)) (fun κ ν x => hs (lam κ ν x))
  have e1 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, hs (Dv κ ν x) * hs (lam κ ν x) =
      ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (χ x * hs (Dv κ ν x)) * hs (lam κ ν x) := by
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Blk S.toDomSeq (jj y') y'
    · simp [χ, hx]
    · simp [hls κ ν x hx, hs, hs2, ntr]
  have e2 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (χ x * hs (Dv κ ν x)) ^ 2 =
      ∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw 1 U κ (Dbw 1 U ν (G' fs)) x) := by
    have step1 : ∀ κ ν, ∑ x, (χ x * hs (Dv κ ν x)) ^ 2 = ∑ x, χ x ^ 2 * hs2 (Dv κ ν x) :=
      fun κ ν => Finset.sum_congr rfl fun x _ => by rw [mul_pow, hs_sq]
    simp only [step1]
    rw [Finset.sum_comm (f := fun κ ν => ∑ x, χ x ^ 2 * hs2 (Dv κ ν x))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x κ => ∑ ν : Fin 4, χ x ^ 2 * hs2 (Dfw 1 U κ (Dbw 1 U ν (G' fs)) x))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm (f := fun κ x => χ x ^ 2 * hs2 (Dv κ a x))]
  have e3 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, hs (lam κ ν x) ^ 2 = ∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x) := by
    simp only [hs_sq]
    rw [Finset.sum_congr rfl fun κ _ => Finset.sum_comm (f := fun ν x => hs2 (lam κ ν x))]
    rw [Finset.sum_comm (f := fun κ x => ∑ ν : Fin 4, hs2 (lam κ ν x))]
  rw [← e1, e2, e3] at hcs
  -- the chain
  have hb' : √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw 1 U κ (Dbw 1 U ν (G' fs)) x)) ≤
      K * E7 * (Hh * √W2) := by
    refine b.trans ?_
    exact mul_le_mul_of_nonneg_left hfsW (by positivity)
  have hmain : W2 ≤ K * E7 * Hh * Λ * √W2 := by
    refine hW2.le.trans ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [hsym]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => hpair _ _).trans ?_
    refine hcs.trans ?_
    calc √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw 1 U κ (Dbw 1 U ν (G' fs)) x)) * Λ
        ≤ K * E7 * (Hh * √W2) * Λ := mul_le_mul_of_nonneg_right hb' hΛ
      _ = _ := by ring
  have hsq := Real.sq_sqrt hW0
  have hs0 := Real.sqrt_nonneg W2
  have hR : 0 ≤ K * E7 * Hh * Λ := by positivity
  have : √W2 ≤ K * E7 * Hh * Λ := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt hR hcon)]
  calc √W2 ≤ K * E7 * Hh * Λ := this
    _ = Hh * (K * E7 * Λ) := by ring


set_option maxHeartbeats 3200000 in
/-- **(vi), the interchanged form `‖hG'∇^*∇λ‖₂`, in the fine model**: for `λ = (λ_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, by duality from `SFBHyp.l2_second_bw_f` with `y` and `y'` exchanged. -/
theorem l2_dual_bwfw [NeZero N] {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
    {lam : Fin 4 → Fin 4 → Site NF → Mat} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq (jj y') y' → lam κ ν x = 0) :
    √(∑ x, h x ^ 2 * hs2 (Gp' S.toDomSeq (cfgX X) W ΩD
        (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (lam κ ν))) x)) ≤
      Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
        √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  set U := cfgX (N := N) X
  set G' := Gp' S.toDomSeq U W ΩD
  set F : Site NF → Mat := ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw 1 U κ (Dfw 1 U ν (lam κ ν))
  set u := G' F
  set w : Site NF → Mat := fun x => ((h x : ℝ) : ℂ) • u x
  set fs : Site NF → Mat := fun x => ((h x : ℝ) : ℂ) • (w x)ᴴ
  set K := K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)
  set E7 := Real.exp (-(7 / 8 * δ * S.dF y y'))
  set Λ := √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))
  have hK0 : 0 ≤ K := by
    unfold K K2Lb KddSh K2b
    have : 0 ≤ CF S δ := by
      unfold CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
      positivity
    have : 0 ≤ Csc S N := by unfold Csc; positivity
    positivity
  have hΛ : 0 ≤ Λ := Real.sqrt_nonneg _
  -- the left side is `‖w‖₂`
  have hLHS : ∑ x, h x ^ 2 * hs2 (u x) = ∑ x, hs2 (w x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [w]
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hLHS]
  set W2 := ∑ x, hs2 (w x)
  have hW0 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => hs2_nonneg _
  -- `‖w‖₂² = Re P₀(hw^*, u)`
  have hW2 : W2 = (P0 fs u).re := by
    rw [P0_apply', Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fs, w, hs2]
    rw [Matrix.smul_mul, Matrix.mul_smul]
  -- the symmetry of `G'` and the adjoints of the differences
  have hsym : P0 fs u = ∑ κ : Fin 4, ∑ ν : Fin 4, P0 (Dbw 1 U ν (Dfw 1 U κ (G' fs))) (lam κ ν) := by
    rw [show P0 fs u = P0 (G' fs) F from (Gp'_symm S.toDomSeq U W ΩD H.hK fs F).symm]
    simp only [F, map_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [P0_Dbw', P0_Dfw']
  -- the pointwise bound of the pairing
  have hpair : ∀ (A B : Site NF → Mat), ‖P0 A B‖ ≤ ∑ x, hs (A x) * hs (B x) := fun A B => by
    rw [P0_apply']
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_ntr_mul_le _ _)
  -- the second differences of `G'(hw^*)` on `Δ(y')`
  set Dv : Fin 4 → Fin 4 → Site NF → Mat := fun κ ν => Dbw 1 U ν (Dfw 1 U κ (G' fs))
  set χ : Site NF → ℝ := fun x => if x ∈ Blk S.toDomSeq (jj y') y' then 1 else 0
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχs : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → χ x = 0 := fun x hx => by simp only [χ, hx, ite_false]
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → x ∉ Blk S.toDomSeq (jj y) y :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have hfs0 : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → fs x = 0 := fun x hx => by
    simp only [fs, hhs x hx]; simp
  have Hb := H.sfbHyp hy (f := fs) (g := 0) (F := √(∑ x, hs2 (fs x))) (G := 0) (Real.sqrt_nonneg _) le_rfl
    (fun x hx => hfs0 x (hsuppΔ x hx)) (fun μ x _ => rfl)
    (fun x => by
      rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => hs2 (fs x)) (fun _ _ => hs2_nonneg _)
        (Finset.mem_univ x)))
    (fun μ x => by simp [hs, hs2, ntr])
  have b := (Hb.l2_second_bw_f (fun k μ x => rfl) hy' (fun k x hx => hfs0 x hx) zero_le_one hχs hχ1).1
  simp only [nsq_one, map_zero, add_zero, one_mul] at b
  rw [S.dF_comm y' y] at b
  -- `‖hw^*‖₂ ≤ ‖h‖_∞‖w‖₂`
  have hfsW : √(∑ x, hs2 (fs x)) ≤ Hh * √W2 := by
    rw [← Real.sqrt_sq hHh, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [fs]
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hs2_conjTranspose]
    have h2 : h x ^ 2 ≤ Hh ^ 2 := by
      have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_right h2 (hs2_nonneg _)
  -- the Cauchy–Schwarz step
  have hcs := cs3 S (fun κ ν x => χ x * hs (Dv κ ν x)) (fun κ ν x => hs (lam κ ν x))
  have e1 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, hs (Dv κ ν x) * hs (lam κ ν x) =
      ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (χ x * hs (Dv κ ν x)) * hs (lam κ ν x) := by
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Blk S.toDomSeq (jj y') y'
    · simp [χ, hx]
    · simp [hls κ ν x hx, hs, hs2, ntr]
  have e2 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (χ x * hs (Dv κ ν x)) ^ 2 =
      ∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw 1 U κ (Dfw 1 U ν (G' fs)) x) := by
    have step1 : ∀ κ ν, ∑ x, (χ x * hs (Dv κ ν x)) ^ 2 = ∑ x, χ x ^ 2 * hs2 (Dv κ ν x) :=
      fun κ ν => Finset.sum_congr rfl fun x _ => by rw [mul_pow, hs_sq]
    simp only [step1]
    rw [Finset.sum_comm (f := fun κ ν => ∑ x, χ x ^ 2 * hs2 (Dv κ ν x))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x κ => ∑ ν : Fin 4, χ x ^ 2 * hs2 (Dbw 1 U κ (Dfw 1 U ν (G' fs)) x))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm (f := fun κ x => χ x ^ 2 * hs2 (Dv κ a x))]
  have e3 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, hs (lam κ ν x) ^ 2 = ∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x) := by
    simp only [hs_sq]
    rw [Finset.sum_congr rfl fun κ _ => Finset.sum_comm (f := fun ν x => hs2 (lam κ ν x))]
    rw [Finset.sum_comm (f := fun κ x => ∑ ν : Fin 4, hs2 (lam κ ν x))]
  rw [← e1, e2, e3] at hcs
  -- the chain
  have hb' : √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw 1 U κ (Dfw 1 U ν (G' fs)) x)) ≤
      K * E7 * (Hh * √W2) := by
    refine b.trans ?_
    exact mul_le_mul_of_nonneg_left hfsW (by positivity)
  have hmain : W2 ≤ K * E7 * Hh * Λ * √W2 := by
    refine hW2.le.trans ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [hsym]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => hpair _ _).trans ?_
    refine hcs.trans ?_
    calc √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw 1 U κ (Dfw 1 U ν (G' fs)) x)) * Λ
        ≤ K * E7 * (Hh * √W2) * Λ := mul_le_mul_of_nonneg_right hb' hΛ
      _ = _ := by ring
  have hsq := Real.sq_sqrt hW0
  have hs0 := Real.sqrt_nonneg W2
  have hR : 0 ≤ K * E7 * Hh * Λ := by positivity
  have : √W2 ≤ K * E7 * Hh * Λ := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt hR hcon)]
  calc √W2 ≤ K * E7 * Hh * Λ := this
    _ = Hh * (K * E7 * Λ) := by ring


set_option maxHeartbeats 3200000 in
/-- **(vi), the interchanged form `‖hG'∇∇λ‖₂`, in the fine model**: for `λ = (λ_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, by duality from `SFBHyp.l2_second_bw_f` with `y` and `y'` exchanged. -/
theorem l2_dual_fwfw [NeZero N] {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
    {lam : Fin 4 → Fin 4 → Site NF → Mat} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq (jj y') y' → lam κ ν x = 0) :
    √(∑ x, h x ^ 2 * hs2 (Gp' S.toDomSeq (cfgX X) W ΩD
        (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (lam κ ν))) x)) ≤
      Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
        √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  set U := cfgX (N := N) X
  set G' := Gp' S.toDomSeq U W ΩD
  set F : Site NF → Mat := ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw 1 U κ (Dfw 1 U ν (lam κ ν))
  set u := G' F
  set w : Site NF → Mat := fun x => ((h x : ℝ) : ℂ) • u x
  set fs : Site NF → Mat := fun x => ((h x : ℝ) : ℂ) • (w x)ᴴ
  set K := K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)
  set E7 := Real.exp (-(7 / 8 * δ * S.dF y y'))
  set Λ := √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))
  have hK0 : 0 ≤ K := by
    unfold K K2Lb KddSh K2b
    have : 0 ≤ CF S δ := by
      unfold CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
      positivity
    have : 0 ≤ Csc S N := by unfold Csc; positivity
    positivity
  have hΛ : 0 ≤ Λ := Real.sqrt_nonneg _
  -- the left side is `‖w‖₂`
  have hLHS : ∑ x, h x ^ 2 * hs2 (u x) = ∑ x, hs2 (w x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [w]
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hLHS]
  set W2 := ∑ x, hs2 (w x)
  have hW0 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => hs2_nonneg _
  -- `‖w‖₂² = Re P₀(hw^*, u)`
  have hW2 : W2 = (P0 fs u).re := by
    rw [P0_apply', Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fs, w, hs2]
    rw [Matrix.smul_mul, Matrix.mul_smul]
  -- the symmetry of `G'` and the adjoints of the differences
  have hsym : P0 fs u = ∑ κ : Fin 4, ∑ ν : Fin 4, P0 (Dbw 1 U ν (Dbw 1 U κ (G' fs))) (lam κ ν) := by
    rw [show P0 fs u = P0 (G' fs) F from (Gp'_symm S.toDomSeq U W ΩD H.hK fs F).symm]
    simp only [F, map_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [P0_Dfw', P0_Dfw']
  -- the pointwise bound of the pairing
  have hpair : ∀ (A B : Site NF → Mat), ‖P0 A B‖ ≤ ∑ x, hs (A x) * hs (B x) := fun A B => by
    rw [P0_apply']
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_ntr_mul_le _ _)
  -- the second differences of `G'(hw^*)` on `Δ(y')`
  set Dv : Fin 4 → Fin 4 → Site NF → Mat := fun κ ν => Dbw 1 U ν (Dbw 1 U κ (G' fs))
  set χ : Site NF → ℝ := fun x => if x ∈ Blk S.toDomSeq (jj y') y' then 1 else 0
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχs : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → χ x = 0 := fun x hx => by simp only [χ, hx, ite_false]
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → x ∉ Blk S.toDomSeq (jj y) y :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have hfs0 : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → fs x = 0 := fun x hx => by
    simp only [fs, hhs x hx]; simp
  have Hb := H.sfbHyp hy (f := fs) (g := 0) (F := √(∑ x, hs2 (fs x))) (G := 0) (Real.sqrt_nonneg _) le_rfl
    (fun x hx => hfs0 x (hsuppΔ x hx)) (fun μ x _ => rfl)
    (fun x => by
      rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => hs2 (fs x)) (fun _ _ => hs2_nonneg _)
        (Finset.mem_univ x)))
    (fun μ x => by simp [hs, hs2, ntr])
  have b := (Hb.l2_second_bw_f (fun k μ x => rfl) hy' (fun k x hx => hfs0 x hx) zero_le_one hχs hχ1).2.2
  simp only [nsq_one, map_zero, add_zero, one_mul] at b
  rw [S.dF_comm y' y] at b
  -- `‖hw^*‖₂ ≤ ‖h‖_∞‖w‖₂`
  have hfsW : √(∑ x, hs2 (fs x)) ≤ Hh * √W2 := by
    rw [← Real.sqrt_sq hHh, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [fs]
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hs2_conjTranspose]
    have h2 : h x ^ 2 ≤ Hh ^ 2 := by
      have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_right h2 (hs2_nonneg _)
  -- the Cauchy–Schwarz step
  have hcs := cs3 S (fun κ ν x => χ x * hs (Dv κ ν x)) (fun κ ν x => hs (lam κ ν x))
  have e1 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, hs (Dv κ ν x) * hs (lam κ ν x) =
      ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (χ x * hs (Dv κ ν x)) * hs (lam κ ν x) := by
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Blk S.toDomSeq (jj y') y'
    · simp [χ, hx]
    · simp [hls κ ν x hx, hs, hs2, ntr]
  have e2 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (χ x * hs (Dv κ ν x)) ^ 2 =
      ∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw 1 U κ (Dbw 1 U ν (G' fs)) x) := by
    have step1 : ∀ κ ν, ∑ x, (χ x * hs (Dv κ ν x)) ^ 2 = ∑ x, χ x ^ 2 * hs2 (Dv κ ν x) :=
      fun κ ν => Finset.sum_congr rfl fun x _ => by rw [mul_pow, hs_sq]
    simp only [step1]
    rw [Finset.sum_comm (f := fun κ ν => ∑ x, χ x ^ 2 * hs2 (Dv κ ν x))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x κ => ∑ ν : Fin 4, χ x ^ 2 * hs2 (Dbw 1 U κ (Dbw 1 U ν (G' fs)) x))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm (f := fun κ x => χ x ^ 2 * hs2 (Dv κ a x))]
  have e3 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, hs (lam κ ν x) ^ 2 = ∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x) := by
    simp only [hs_sq]
    rw [Finset.sum_congr rfl fun κ _ => Finset.sum_comm (f := fun ν x => hs2 (lam κ ν x))]
    rw [Finset.sum_comm (f := fun κ x => ∑ ν : Fin 4, hs2 (lam κ ν x))]
  rw [← e1, e2, e3] at hcs
  -- the chain
  have hb' : √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw 1 U κ (Dbw 1 U ν (G' fs)) x)) ≤
      K * E7 * (Hh * √W2) := by
    refine b.trans ?_
    exact mul_le_mul_of_nonneg_left hfsW (by positivity)
  have hmain : W2 ≤ K * E7 * Hh * Λ * √W2 := by
    refine hW2.le.trans ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [hsym]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => hpair _ _).trans ?_
    refine hcs.trans ?_
    calc √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw 1 U κ (Dbw 1 U ν (G' fs)) x)) * Λ
        ≤ K * E7 * (Hh * √W2) * Λ := mul_le_mul_of_nonneg_right hb' hΛ
      _ = _ := by ring
  have hsq := Real.sq_sqrt hW0
  have hs0 := Real.sqrt_nonneg W2
  have hR : 0 ≤ K * E7 * Hh * Λ := by positivity
  have : √W2 ≤ K * E7 * Hh * Λ := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt hR hcon)]
  calc √W2 ≤ K * E7 * Hh * Λ := this
    _ = Hh * (K * E7 * Λ) := by ring

end ScalarHyp


section DualTorusB

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry SequenceOperators CompressedInverse

set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged form `‖hG'∇∇^*λ‖₂`, on the torus**: for `λ = (λ_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, the differences at the spacing `a₀`. -/
theorem Gp_l2_dual_fwbw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq (jj y') y' → lam κ ν x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
            (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have b := H.l2_dual_fwbw hy hy' hHh hhs hhb hls
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  set F1 : Site NF → Mat := ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (lam κ ν))
  have eF : (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • F1 := by
    simp only [F1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)),
      Dbw_one_smul, Dfw_one_smul, smul_smul]
    congr 1; field_simp
  have e : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      Set.univ (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x =
      piProj hG (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ F1 x) := fun x => by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
    rw [hπx]
    have h1 : ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ * (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 = 1 := by
      field_simp
    rw [h1, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b
  rw [e]
  exact mul_le_mul_of_nonneg_left (hproj2 _) (sq_nonneg _)


set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged form `‖hG'∇^*∇λ‖₂`, on the torus**: for `λ = (λ_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, the differences at the spacing `a₀`. -/
theorem Gp_l2_dual_bwfw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq (jj y') y' → lam κ ν x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
            (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have b := H.l2_dual_bwfw hy hy' hHh hhs hhb hls
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  set F1 : Site NF → Mat := ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (lam κ ν))
  have eF : (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • F1 := by
    simp only [F1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)),
      Dbw_one_smul, Dfw_one_smul, smul_smul]
    congr 1; field_simp
  have e : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      Set.univ (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x =
      piProj hG (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ F1 x) := fun x => by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
    rw [hπx]
    have h1 : ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ * (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 = 1 := by
      field_simp
    rw [h1, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b
  rw [e]
  exact mul_le_mul_of_nonneg_left (hproj2 _) (sq_nonneg _)


set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged form `‖hG'∇∇λ‖₂`, on the torus**: for `λ = (λ_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, the differences at the spacing `a₀`. -/
theorem Gp_l2_dual_fwfw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq (jj y') y' → lam κ ν x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
            (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x)) ≤
        Hh * (K2Lb S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have b := H.l2_dual_fwfw hy hy' hHh hhs hhb hls
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  set F1 : Site NF → Mat := ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (lam κ ν))
  have eF : (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • F1 := by
    simp only [F1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [Dbw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)),
      Dbw_one_smul, Dfw_one_smul, smul_smul]
    congr 1; field_simp
  have e : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      Set.univ (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (lam κ ν))) x =
      piProj hG (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ F1 x) := fun x => by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
    rw [hπx]
    have h1 : ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ * (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 = 1 := by
      field_simp
    rw [h1, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b
  rw [e]
  exact mul_le_mul_of_nonneg_left (hproj2 _) (sq_nonneg _)

end DualTorusB

end SFBounds
end CoreLean

end
