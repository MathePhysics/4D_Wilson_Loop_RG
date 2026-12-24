/-
The kernel of an operator applied after the inverse from the walk expansion (BALABAN_CORE.tex, `lem:domain-difference`(i)
for `𝒟G'`): with `G' = G'_0Σ_n R'ⁿ` and a continuous linear `A`, `AG' = (AG'_0)Σ_n R'ⁿ`, and `AG'_0 = Σ_□AF_□`; given
the block bounds of the factors `AF_□` (in place of those of `F_□`), the kernel of `AG'` is that of `inverse_kernel`.

* `AG0_kernel`, `inverse_kernel_op`.
-/
module

public import CoreLean.WalksKer

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace CoreLean
namespace WalksG

section KerOp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Type*} [Fintype D] {β : Type*} [Fintype β] [DecidableEq β]
  {nrm : V → β → ℝ} {pts : D → Finset β} {d : β → β → ℝ} {δ : ℝ}

/-- **The kernel of `AG'_0 = Σ_□AF_□`**, a point in at most `48` cubes. -/
lemma AG0_kernel (A : V →L[ℂ] V) (hn : ∀ v y, 0 ≤ nrm v y)
    (hsub : ∀ (g : D → V) (y : β), nrm (∑ q, g q) y ≤ ∑ q, nrm (g q) y)
    (h G : D → V →L[ℂ] V) {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y)
    (hF : ∀ q, FBound nrm d δ (fun v => A (Ffac h G q v)) (pts q) bF)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48) :
    FBound nrm d δ (fun v => A (G0 h G v)) Finset.univ fun y => 48 * bF y := fun μ y => by
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
  have hG : A (G0 h G μ) = ∑ q, A (Ffac h G q μ) := by
    simp only [G0, ContinuousLinearMap.coe_sum', Finset.sum_apply, Ffac, map_sum]
  show nrm (A (G0 h G μ)) y ≤ 48 * bF y * ∑ z, Real.exp (-(δ * d y z)) * nrm μ z
  rw [hG]
  refine (hsub _ y).trans ?_
  set S := ∑ z, Real.exp (-(δ * d y z)) * nrm μ z
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)
  rw [← Finset.sum_filter_of_ne (p := fun q => y ∈ pts q) fun q _ hq => by
    by_contra h'; exact hq ((hF q μ y).1 h')]
  calc ∑ q ∈ Finset.univ.filter (fun q => y ∈ pts q), nrm (A (Ffac h G q μ)) y
      ≤ ∑ q ∈ Finset.univ.filter (fun q => y ∈ pts q), bF y * S := by
        refine Finset.sum_le_sum fun q hq => ((hF q μ y).2 (Finset.mem_filter.mp hq).2).trans ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)) (hbF y)
    _ = (Finset.univ.filter fun q => y ∈ pts q).card * (bF y * S) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 48 * (bF y * S) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y) (mul_nonneg (hbF y) hS)
    _ = 48 * bF y * S := by ring
/-- **The kernel of `AG'`**: `[AG'μ]_y ≤ 96·48b_F(y)Σ_{y'}e^{-(δ/2)d(y, y')}[μ]_{y'}` when `48bc ≤ ½`, with `b_F` the
bound of the factors `AF_□`. -/
theorem inverse_kernel_op (A : V →L[ℂ] V) (Δ : V →L[ℂ] V) (h G : D → V →L[ℂ] V)
    (hloc : ∀ q, h q * Δ * G q * h q = h q * h q)
    (hpart : ∑ q, h q * h q = 1) (hn : ∀ v y, 0 ≤ nrm v y)
    (hle : ∀ v y, nrm v y ≤ ‖v‖) (hsup : ∀ v C, 0 ≤ C → (∀ y, nrm v y ≤ C) → ‖v‖ ≤ C)
    (hsub : ∀ (g : D → V) (y : β), nrm (∑ q, g q) y ≤ ∑ q, nrm (g q) y)
    (hsub2 : ∀ v w y, nrm (v + w) y ≤ nrm v y + nrm w y) (hneg : ∀ v y, nrm (-v) y = nrm v y)
    (hd : ∀ y y', 0 ≤ d y y') (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (hδ : 0 < δ)
    {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hF : ∀ q, FBound nrm d δ (fun v => A (Ffac h G q v)) (pts q) bF)
    (hE : ∀ q, FBound nrm d δ (Efac Δ h G q) (pts q) fun _ => b)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48)
    (hsum : ∀ x, ∑ z, Real.exp (-(δ / 2 * d x z)) ≤ c) (hsmall : 48 * b * c ≤ 1 / 2) (μ : V) (y : β) :
    nrm (A (Ring.inverse Δ μ)) y ≤ 96 * (48 * bF y) * ∑ y', Real.exp (-(δ / 2 * d y y')) * nrm μ y' := by
  have hsumδ : ∀ y, ∑ y', Real.exp (-(δ * d y y')) ≤ c := fun y =>
    (Finset.sum_le_sum fun y' _ => Real.exp_le_exp.mpr (by nlinarith [hd y y'])).trans (hsum y)
  have hR := remainder_norm_le nrm hn hle hsup hsub pts d δ Δ h G hb hE hcount hsumδ hc
  have hR1 : ‖Rp Δ h G‖ < 1 := lt_of_le_of_lt hR (by linarith)
  rw [(series Δ h G hloc hpart hR1).2]
  have hsumR : Summable fun n : ℕ => Rp Δ h G ^ n := summable_geometric_of_norm_lt_one hR1
  -- the kernels of `AG'_0` and `R'`
  have hG0 := AG0_kernel (pts := pts) (d := d) (δ := δ) A hn hsub h G hbF hF hcount
  have hRk : FBound nrm d δ (⇑(Rp Δ h G)) Finset.univ fun _ => 48 * b := fun μ y => by
    refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
    have hRe : Rp Δ h G μ = ∑ q, Efac Δ h G q μ := by
      simp only [Rp, ContinuousLinearMap.coe_sum', Finset.sum_apply, Efac]
    rw [hRe]
    exact (hsub _ y).trans (remainder_kernel hn (Efac Δ h G) hb hE μ y (hcount y))
  set S := ∑ y', Real.exp (-(δ / 2 * d y y')) * nrm μ y' with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)
  -- each term of the series as a walk on one cube
  have hterm : ∀ n : ℕ, nrm (A ((G0 h G * Rp Δ h G ^ n) μ)) y ≤ 48 * bF y * (48 * b * c) ^ n * S := fun n => by
    have hw := walk_bound (nrm := nrm) (pts := fun (_ : Unit) => (Finset.univ : Finset β)) (d := d) hn hd hδ
      (fun (_ : Unit) => fun v => A (G0 h G v)) (fun (_ : Unit) => ⇑(Rp Δ h G))
      (fun y => by have := hbF y; positivity)
      (by positivity : (0 : ℝ) ≤ 48 * b) (fun _ => hG0) (fun _ => hRk) hsum () (List.replicate n ()) μ y
      (fun y' => d y y') (fun y' _ => IsLow_dist (fun _ => Finset.univ) hd_tri _ y y')
    rw [applyE_replicate] at hw
    simp only [List.length_replicate] at hw
    rw [ContinuousLinearMap.mul_apply]
    exact hw.trans (le_of_eq (by ring))
  have hq : 0 ≤ 48 * b * c := by positivity
  have hq1 : 48 * b * c < 1 := by linarith
  have hgeom : Summable fun n : ℕ => 48 * bF y * (48 * b * c) ^ n * S :=
    ((summable_geometric_of_lt_one hq hq1).mul_left (48 * bF y)).mul_right S
  have happ : (G0 h G * ∑' n : ℕ, Rp Δ h G ^ n) μ = ∑' n : ℕ, (G0 h G * Rp Δ h G ^ n) μ := by
    rw [← hsumR.tsum_mul_left]
    exact (ContinuousLinearMap.apply ℂ V μ).map_tsum (hsumR.mul_left _)
  have hsumv : Summable fun n : ℕ => (G0 h G * Rp Δ h G ^ n) μ :=
    ((hsumR.mul_left (G0 h G)).mapL (ContinuousLinearMap.apply ℂ V μ))
  have happA : A ((G0 h G * ∑' n : ℕ, Rp Δ h G ^ n) μ) = ∑' n : ℕ, A ((G0 h G * Rp Δ h G ^ n) μ) := by
    rw [happ]; exact A.map_tsum hsumv
  rw [happA]
  refine (nrm_tsum_le nrm hn hsub2 hneg hle _ (hsumv.mapL A) y _ hgeom hterm).trans ?_
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
  have h2 : (1 - 48 * b * c)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hbF0 := hbF y
  calc 48 * bF y * (1 - 48 * b * c)⁻¹ * S ≤ 48 * bF y * 2 * S := by gcongr
    _ ≤ 96 * (48 * bF y) * S := by nlinarith

end KerOp

end WalksG
end CoreLean

end
