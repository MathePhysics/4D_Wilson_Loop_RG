/-
`prop:sf-vector` of BALABAN_CORE.tex, step (3) of the proof: the map `𝓕u = πD_𝐔P(𝐔)D^*_𝐔u` of (H2) in the fine
model (`a₀ = 1`) satisfies the hypothesis `hFu` of `prop:sf-bounds`:
`|𝓕u(z)| ≤ C_𝓕a_{j(z)}^{-2}Σ_{x'}a_{j(x')}^{-4}e^{-2δ₁d(z, x')}|u(x')|`, `C_𝓕 = 8Le^{(7/8)θ_B}C_{Pg}`, for
`δ₁ ≤ (7/128)θ_B` and `log L/(RM) ≤ (7/64)θ_B` (from `gradPDs_bound`, the kernel of `∇P∇^*`).

* `sqrt_nsq_le_sum`: `|v| ≤ Σ_k|v_k|`; `sum_hs_le_two_sqrt`: `Σ_μ|v_μ| ≤ 2|v|`;
* `pow_sc_le`: `a_{j(z)} ≤ a_{j(x')}Le^{(log L/RM)d(z, x')}` (`lem:distance`(ii));
* `hFu_G`: the bound.
-/
module

public import CoreLean.SFVectorH1

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators CompressedInverse SFLocal LocalLaplacian

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

omit S in
/-- `|v| ≤ Σ_k|v_k|`. -/
lemma sqrt_nsq_le_sum {m : ℕ} (w : Fin m → Mat) : √(nsq w) ≤ ∑ k, hs (w k) := by
  have h : nsq w ≤ (∑ k, hs (w k)) ^ 2 := by
    unfold nsq; simp only [← hs_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hs_nonneg _
  exact Real.sqrt_le_left (sum_nonneg fun k _ => hs_nonneg _) |>.mpr h |>.trans_eq' rfl |> fun h' =>
    (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq (sum_nonneg fun k _ => hs_nonneg _)).le

omit S in
/-- `Σ_μ|v_μ| ≤ 2|v|` for four members. -/
lemma sum_hs_le_two_sqrt (w : Fin 4 → Mat) : ∑ μ, hs (w μ) ≤ 2 * √(nsq w) := by
  have h := sq_sum4_le (fun μ => hs (w μ))
  have h2 : (∑ μ, hs (w μ)) ^ 2 ≤ (2 * √(nsq w)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (nsq_nonneg _)]
    unfold nsq; simp only [← hs_sq]
    linarith
  exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

/-- **`lem:distance`(ii)**: `L^{j(z)} ≤ L^{j(x')}·L·e^{(log L/RM)d(z, x')}`. -/
lemma pow_sc_le (z x' : Site NF) :
    (S.L : ℝ) ^ jj z ≤ (S.L : ℝ) ^ jj x' * S.L * Real.exp (Real.log S.L / RMS * S.dF z x') := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hlog : 0 ≤ Real.log S.L := Real.log_nonneg hL1
  have hRM : (0 : ℝ) < RMS := by
    have : 0 < S.R * S.L ^ S.mM := Nat.mul_pos (by have := S.one_le_R; omega) (pow_pos S.Lpos _)
    exact_mod_cast this
  have hpow : ∀ m : ℕ, (S.L : ℝ) ^ m = Real.exp (m * Real.log S.L) := fun m => by
    rw [← Real.log_pow, Real.exp_log (pow_pos hL m)]
  have hs := (abs_le.1 (S.sc_sub_le_dF z x')).2
  rw [hpow, hpow, ← Real.exp_log hL, ← Real.exp_add, ← Real.exp_add, Real.exp_log hL]
  refine Real.exp_le_exp.2 ?_
  have : ((jj z : ℝ) - jj x' - 1 - S.dF z x' / RMS) * Real.log S.L ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog
  have e : Real.log S.L / RMS * S.dF z x' = S.dF z x' / RMS * Real.log S.L := by ring
  rw [e]; nlinarith

namespace ScalarHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {δ : ℝ}
  (H : ScalarHyp S X α₁ W η Set.univ δ)
include H

lemma CPg_nonneg [NeZero N] : 0 ≤ CPg S N δ α₁ := by
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (thetaB S N δ) := by unfold Summation.ContSeq.c1; positivity
  have hc2 : 0 ≤ (S.toContSeq).c1 (1 / 2) (7 / 16 * thetaB S N δ) := by unfold Summation.ContSeq.c1; positivity
  have hγ : 0 < gammaB N := by unfold gammaB; positivity
  unfold CPg; positivity

/-- **The hypothesis `hFu` of `prop:sf-bounds` for `𝓕u = πD_𝐔P(𝐔)D^*_𝐔u`**. -/
theorem hFu_G [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ RMS)
    (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ gammaB N / 4)
    (hRMθs : 32 * Real.log S.L / (thetaB S N δ / 2) ≤ RMS)
    (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ) ≤ RMS)
    (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ) {δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hδθ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ)) (v : Fin 4 → Site NF → Mat) (z : Site NF) :
    √(nsq fun k => piProj hG (Dfw 1 (cfgX X) k (Pop S X W Set.univ (Ds1L a1 (cfgX X) v)) z)) ≤
      8 * S.L * Real.exp (7 / 8 * thetaB S N δ) * CPg S N δ α₁ * ((S.L : ℝ) ^ (2 * jj z))⁻¹ *
        ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF z x')) * √(nsq fun k => v k x') := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hθ := H.thetaB_pos (N := N)
  have hC := H.CPg_nonneg (N := N)
  set θ := thetaB S N δ
  set Cp := CPg S N δ α₁
  -- the bound of one component
  set B : ℝ := Cp * ((S.L : ℝ) ^ jj z)⁻¹ * ∑ x', ((S.L : ℝ) ^ jj x')⁻¹ * ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
    Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs (v μ x') with hB
  have hk : ∀ k, hs (piProj hG (Dfw 1 (cfgX X) k (Pop S X W Set.univ (Ds1L a1 (cfgX X) v)) z)) ≤ B := by
    intro k
    refine (hs_proj_le hG _).trans ?_
    have h := H.gradPDs_bound hRMb hRMs4 hsmallT hRMθs hRMθc k v z
    simp only [sc_bc] at h
    exact h
  refine (sqrt_nsq_le_sum _).trans ?_
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB]
  -- the comparison of the terms
  have hL' : ((4 : ℕ) : ℝ) * (Cp * ((S.L : ℝ) ^ jj z)⁻¹ * ∑ x', ((S.L : ℝ) ^ jj x')⁻¹ *
      ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) *
        ∑ μ : Fin 4, hs (v μ x')) =
      ∑ x', (4 : ℝ) * (Cp * (((S.L : ℝ) ^ jj z)⁻¹ * (((S.L : ℝ) ^ jj x')⁻¹ * ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
        Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs (v μ x')))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    push_cast; ring
  rw [hL', Finset.mul_sum]
  refine Finset.sum_le_sum fun x' _ => ?_
  set d := S.dF z x'
  have hd0 : 0 ≤ d := S.dF_nonneg _ _
  have hdd : d ≤ S.dF (bc S.toDomSeq z) (bc S.toDomSeq x') + 4 := by
    have e1 := dF_bc_le S z
    have e2 : S.dF (bc S.toDomSeq x') x' ≤ 2 := by rw [S.dF_comm]; exact dF_bc_le S x'
    have t1 := S.dF_triangle z (bc S.toDomSeq z) x'
    have t2 := S.dF_triangle (bc S.toDomSeq z) (bc S.toDomSeq x') x'
    linarith
  have hE1 : Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) ≤
      Real.exp (7 / 8 * θ) * Real.exp (-(7 / 32 * θ * d)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hP := pow_sc_le S z x'
  have hpz : (0 : ℝ) < (S.L : ℝ) ^ jj z := by positivity
  have hpx : (0 : ℝ) < (S.L : ℝ) ^ jj x' := by positivity
  -- `a_z⁻¹a_{x'}⁻¹ ≤ L e^{(log L/RM)d}a_z⁻²`
  have hA : ((S.L : ℝ) ^ jj z)⁻¹ * ((S.L : ℝ) ^ jj x')⁻¹ ≤
      S.L * Real.exp (Real.log S.L / RMS * d) * ((S.L : ℝ) ^ (2 * jj z))⁻¹ := by
    have h2 : (S.L : ℝ) ^ (2 * jj z) = (S.L : ℝ) ^ jj z * (S.L : ℝ) ^ jj z := by rw [pow_mul', sq]
    have e : ((S.L : ℝ) ^ jj z)⁻¹ * ((S.L : ℝ) ^ jj x')⁻¹ =
        ((S.L : ℝ) ^ jj z * (S.L : ℝ) ^ jj z)⁻¹ * ((S.L : ℝ) ^ jj z / (S.L : ℝ) ^ jj x') := by
      field_simp
    have hdiv : (S.L : ℝ) ^ jj z / (S.L : ℝ) ^ jj x' ≤ S.L * Real.exp (Real.log S.L / RMS * d) := by
      rw [div_le_iff₀ hpx]
      calc (S.L : ℝ) ^ jj z ≤ (S.L : ℝ) ^ jj x' * S.L * Real.exp (Real.log S.L / RMS * d) := hP
        _ = _ := by ring
    rw [h2, e, mul_comm (S.L * Real.exp (Real.log S.L / RMS * d))]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hE2 : Real.exp (Real.log S.L / RMS * d) * Real.exp (-(7 / 32 * θ * d)) ≤ Real.exp (-(2 * δ₁ * d)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hsum := sum_hs_le_two_sqrt (fun μ => v μ x')
  have hq0 : 0 ≤ ((S.L : ℝ) ^ (4 * jj x'))⁻¹ := by positivity
  have hs0 : 0 ≤ ∑ μ : Fin 4, hs (v μ x') := sum_nonneg fun _ _ => hs_nonneg _
  have hn0 : 0 ≤ √(nsq fun k => v k x') := Real.sqrt_nonneg _
  calc (4 : ℝ) * (Cp * (((S.L : ℝ) ^ jj z)⁻¹ * (((S.L : ℝ) ^ jj x')⁻¹ * ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
          Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs (v μ x'))))
      = 4 * Cp * (((S.L : ℝ) ^ jj z)⁻¹ * ((S.L : ℝ) ^ jj x')⁻¹) * ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
          Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs (v μ x') := by ring
    _ ≤ 4 * Cp * (S.L * Real.exp (Real.log S.L / RMS * d) * ((S.L : ℝ) ^ (2 * jj z))⁻¹) *
          ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * (Real.exp (7 / 8 * θ) * Real.exp (-(7 / 32 * θ * d))) *
            (2 * √(nsq fun k => v k x')) := by gcongr
    _ = 8 * S.L * Real.exp (7 / 8 * θ) * Cp * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * (((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
          (Real.exp (Real.log S.L / RMS * d) * Real.exp (-(7 / 32 * θ * d))) * √(nsq fun k => v k x')) := by ring
    _ ≤ 8 * S.L * Real.exp (7 / 8 * θ) * Cp * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * (((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
          Real.exp (-(2 * δ₁ * d)) * √(nsq fun k => v k x')) := by gcongr

end ScalarHyp

end SFBounds
end CoreLean

end
